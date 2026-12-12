"""Serial CPU-only reproduction, including process-tree RSS sampling on Linux."""
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import signal
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
LIMIT = 250 * 1024


class RssSamplingUnavailableError(RuntimeError):
    """Raised when Linux procfs process-tree RSS enumeration is unavailable for a live process."""

    def __init__(self, message, self_rss_kib=None):
        super().__init__(message)
        self.self_rss_kib = self_rss_kib


def _parse_status_fields(text):
    fields = {}
    for line in text.splitlines():
        if ":" not in line:
            continue
        key, value = line.split(":", 1)
        fields[key.strip()] = value.strip()
    return fields


def _read_status(pid, proc_root):
    status_path = Path(proc_root) / str(pid) / "status"
    try:
        return _parse_status_fields(status_path.read_text())
    except (ProcessLookupError, FileNotFoundError):
        return None
    except PermissionError as exc:
        raise RssSamplingUnavailableError(
            f"procfs status unreadable for pid {pid}: {exc}"
        ) from exc


def _extract_vmrss(pid, fields, proc_root, is_root):
    raw = fields.get("VmRSS")
    if raw is None:
        state = fields.get("State", "")
        if not is_root and (
            state.startswith(("Z", "X"))
            or "VmSize" not in fields
            or not (Path(proc_root) / str(pid) / "status").exists()
        ):
            return None
        raise RssSamplingUnavailableError(f"VmRSS missing from procfs status for live pid {pid}")
    try:
        return int(raw.split()[0])
    except (IndexError, ValueError) as exc:
        raise RssSamplingUnavailableError(
            f"malformed VmRSS {raw!r} for live pid {pid}"
        ) from exc


def _read_task_children(pid, proc_root):
    proc = Path(proc_root) / str(pid)
    task_dir = proc / "task"
    try:
        tids = list(task_dir.iterdir())
    except (ProcessLookupError, FileNotFoundError):
        if (proc / "status").exists():
            return None
        return []
    except PermissionError:
        return None
    if not tids:
        return None if (proc / "status").exists() else []
    children = []
    for tid_dir in tids:
        try:
            text = (tid_dir / "children").read_text()
        except (ProcessLookupError, FileNotFoundError):
            if tid_dir.exists() and (proc / "status").exists():
                return None
            continue
        except PermissionError:
            return None
        for token in text.split():
            if token.isdigit():
                children.append(int(token))
    return children


def _sample_via_task_children(root_pid, proc_root):
    visited = set()
    stack = [(int(root_pid), True)]
    total = 0
    root_rss = None
    while stack:
        pid, is_root = stack.pop()
        if pid in visited:
            continue
        fields = _read_status(pid, proc_root)
        if fields is None:
            if is_root:
                raise RssSamplingUnavailableError(
                    f"procfs status unavailable for live root pid {pid}"
                )
            visited.add(pid)
            continue
        kb = _extract_vmrss(pid, fields, proc_root, is_root)
        visited.add(pid)
        if kb is None:
            continue
        if is_root:
            root_rss = kb
        total += kb
        children = _read_task_children(pid, proc_root)
        if children is None:
            raise RssSamplingUnavailableError(
                f"procfs task children list unavailable for live pid {pid}",
                self_rss_kib=root_rss,
            )
        for child in children:
            if child not in visited:
                stack.append((child, False))
    return total, visited


def _sample_via_ppid_scan(root_pid, proc_root, root_rss):
    root_pid = int(root_pid)
    proc_path = Path(proc_root)
    try:
        entries = list(proc_path.iterdir())
    except OSError as exc:
        raise RssSamplingUnavailableError(
            f"procfs directory unreadable during PPid fallback: {exc}",
            self_rss_kib=root_rss,
        ) from exc
    children_map = {}
    rss_map = {}
    root_has_ppid = False
    for entry in entries:
        if not entry.name.isdigit():
            continue
        pid = int(entry.name)
        try:
            fields = _parse_status_fields((entry / "status").read_text())
        except (ProcessLookupError, FileNotFoundError, PermissionError, OSError):
            continue
        ppid_raw = fields.get("PPid")
        if ppid_raw is None:
            continue
        try:
            ppid = int(ppid_raw.split()[0])
        except (IndexError, ValueError):
            continue
        if pid == root_pid:
            root_has_ppid = True
        children_map.setdefault(ppid, []).append(pid)
        vmrss_raw = fields.get("VmRSS")
        if vmrss_raw is not None:
            try:
                rss_map[pid] = int(vmrss_raw.split()[0])
            except (IndexError, ValueError):
                pass
    if not root_has_ppid or root_pid not in rss_map:
        raise RssSamplingUnavailableError(
            f"procfs PPid fallback unavailable for live pid {root_pid}",
            self_rss_kib=root_rss,
        )
    visited = set()
    stack = [root_pid]
    total = 0
    while stack:
        pid = stack.pop()
        if pid in visited:
            continue
        visited.add(pid)
        total += rss_map.get(pid, 0)
        for child in children_map.get(pid, ()):
            if child not in visited:
                stack.append(child)
    return total, visited


def sample_tree_rss(pid, proc_root=Path("/proc"), allow_ppid_fallback=True, required_child_pid=None):
    """Sample live process-tree VmRSS in KiB, distinguishing exited children from unavailable procfs."""
    root_pid = int(pid)
    try:
        total, visited = _sample_via_task_children(root_pid, proc_root)
        method = "procfs_task_children"
    except RssSamplingUnavailableError as exc:
        if not allow_ppid_fallback or exc.self_rss_kib is None:
            raise
        total, visited = _sample_via_ppid_scan(root_pid, proc_root, exc.self_rss_kib)
        method = "procfs_ppid_scan"
    if required_child_pid is not None and int(required_child_pid) not in visited:
        child_status = _read_status(int(required_child_pid), proc_root)
        if (
            child_status is not None
            and "VmSize" in child_status
            and not child_status.get("State", "").startswith(("Z", "X"))
        ):
            root_fields = _read_status(root_pid, proc_root)
            root_kb = _extract_vmrss(root_pid, root_fields, proc_root, True) if root_fields else None
            raise RssSamplingUnavailableError(
                f"live child pid {required_child_pid} missing from procfs tree enumeration ({method})",
                self_rss_kib=root_kb,
            )
    return total, method


def rss(pid, proc_root=Path("/proc"), allow_ppid_fallback=True):
    """Return sampled process-tree VmRSS in KiB, failing closed if sampling is unavailable."""
    total, _ = sample_tree_rss(pid, proc_root=proc_root, allow_ppid_fallback=allow_ppid_fallback)
    return total


def monitored(cmd, log, allow_unverified_rss=False, proc_root=Path("/proc")):
    peak = None
    self_peak = 0
    verified = True
    methods = set()
    with log.open("wb") as stream, subprocess.Popen(
            cmd, stdout=stream, cwd=ROOT, start_new_session=True) as process:
        while process.poll() is None:
            try:
                sampled, method = sample_tree_rss(
                    os.getpid(),
                    proc_root=proc_root,
                    required_child_pid=process.pid,
                )
                peak = sampled if peak is None else max(peak, sampled)
                methods.add(method)
                observed_kib = sampled
            except RssSamplingUnavailableError as exc:
                if not allow_unverified_rss:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                    raise
                verified = False
                methods.add("self_only_unverified")
                if exc.self_rss_kib is not None:
                    self_peak = max(self_peak, exc.self_rss_kib)
                    observed_kib = exc.self_rss_kib
                else:
                    observed_kib = 0
            if observed_kib >= LIMIT:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                raise MemoryError("RSS budget exceeded")
            time.sleep(0.01)
        if process.returncode:
            raise subprocess.CalledProcessError(process.returncode, cmd)
    if verified and peak is None:
        try:
            sampled, method = sample_tree_rss(os.getpid(), proc_root=proc_root)
            peak = sampled
            methods.add(method)
        except RssSamplingUnavailableError as exc:
            if not allow_unverified_rss:
                raise
            verified = False
            methods.add("self_only_unverified")
            if exc.self_rss_kib is not None:
                self_peak = max(self_peak, exc.self_rss_kib)
    return {
        "tree_peak_KiB": peak if verified else None,
        "self_peak_KiB": self_peak if not verified else peak,
        "verified": verified,
        "methods": sorted(methods),
    }


def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n")


def main(dest, allow_unverified_rss=False):
    os.environ.update(CUDA_VISIBLE_DEVICES="", ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
                      UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1", LC_ALL="C")
    dest.mkdir(parents=True)
    logs, hashes, runs = [], [], []
    arguments = [*MODES, MODES[0]]
    for i, flags in enumerate(arguments):
        label = f"mode{i}" if i < 3 else "sanitized"
        log = dest / f"{label}.json"
        cmd = [sys.executable, *flags, "suite.py", dest / label]
        if i == 3:
            cmd.append("--sanitize")
        rec = monitored(cmd, log, allow_unverified_rss=allow_unverified_rss)
        runs.append(rec)
        output = log.read_bytes()
        if i < 3:
            if logs and logs[0] != output:
                raise RuntimeError(f"byte parity failed for {label}")
            logs.append(output)
            hashes.append(hashlib.sha256(output).hexdigest())
        else:
            baseline = json.loads(logs[0])
            replay = json.loads(output)
            keys = ("classical", "exact", "small", "dense_field")
            if replay != {k: baseline[k] for k in keys}:
                raise RuntimeError("sanitizer numerical mismatch")
        peak_desc = (
            f"sampled tree peak {rec['tree_peak_KiB']} KiB ({','.join(rec['methods'])})"
            if rec["verified"]
            else f"process-tree RSS UNVERIFIED (self peak {rec['self_peak_KiB']} KiB)"
        )
        print(f"{label} passed, {peak_desc}", file=sys.stderr, flush=True)
    timings, samples = {}, {}
    for name in ("exact", "small"):
        samples[name] = {"cayley": [], "rk4": []}
        for i in range(5):
            path = dest / f"{name}_clock_{i}.json"
            runs.append(
                monitored(
                    [dest / "mode0" / name / "benchmark", "--timing"],
                    path,
                    allow_unverified_rss=allow_unverified_rss,
                )
            )
            observed = json.loads(path.read_bytes())
            for k, series in samples[name].items():
                series.append(observed[k].pop("ns_step"))
            if observed != baseline[name]["benchmark"]:
                raise RuntimeError("timed run disagrees with verified trajectory")
        timings[name] = {k: statistics.median(v) for k, v in samples[name].items()}
    high_water = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if high_water >= LIMIT:
        raise MemoryError("child RSS exceeded budget")
    all_verified = all(r["verified"] for r in runs)
    all_methods = sorted({m for r in runs for m in r["methods"]})
    tree_peak = max(r["tree_peak_KiB"] for r in runs) if all_verified else None
    info = {"parity_flags": MODES, "stdout_sha256": hashes, "stdout_bytes": len(logs[0]),
            "mutations": baseline["r5"]["killed"], "median_cpu_ns_per_step": timings,
            "samples_cpu_ns_per_step": samples,
            "process_tree_rss_verified": all_verified,
            "rss_sampling_methods": all_methods,
            "linux_sampled_tree_peak_KiB": tree_peak,
            "sample_interval_ms": 10,
            "linux_child_high_water_KiB": high_water, "CUDA_VISIBLE_DEVICES": "",
            "sanitizers": ["address", "undefined"], "sanitized_numerical_parity": True,
            "machine": platform.machine(), "python": platform.python_version(),
            "gcc": subprocess.check_output(["gcc", "-dumpfullversion"], text=True).strip()}
    if not all_verified:
        info["linux_sampled_self_peak_KiB"] = max(r["self_peak_KiB"] for r in runs)
    write(dest / "verification.json", info)
    print(json.dumps(info, sort_keys=True))


if __name__ == "__main__":
    argv = sys.argv[1:]
    allow_unverified = False
    if "--allow-unverified-rss" in argv:
        argv = [arg for arg in argv if arg != "--allow-unverified-rss"]
        allow_unverified = True
    if len(argv) != 1:
        raise SystemExit(
            "usage: python3 -I -B reproduce.py [--allow-unverified-rss] FRESH_OUTPUT_DIRECTORY"
        )
    main(Path(argv[0]).resolve(), allow_unverified_rss=allow_unverified)
