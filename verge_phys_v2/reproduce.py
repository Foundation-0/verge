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


def rss(pid):
    proc = Path("/proc") / str(pid)
    try:
        kb = int((proc / "status").read_text().split("VmRSS:")[1].split()[0])
        children = (proc / f"task/{pid}/children").read_text().split()
    except (ProcessLookupError, FileNotFoundError, IndexError):
        return 0
    return kb + sum(rss(child) for child in children)


def monitored(cmd, log):
    peak = 0
    with log.open("wb") as stream, subprocess.Popen(
            cmd, stdout=stream, cwd=ROOT, start_new_session=True) as process:
        while process.poll() is None:
            peak = max(peak, rss(os.getpid()))
            if peak >= LIMIT:
                os.killpg(process.pid, signal.SIGKILL)
                raise MemoryError("RSS budget exceeded")
            time.sleep(0.01)
        if process.returncode:
            raise subprocess.CalledProcessError(process.returncode, cmd)
    return peak


def write(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n")


def main(dest):
    os.environ.update(CUDA_VISIBLE_DEVICES="", ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
                      UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1", LC_ALL="C")
    dest.mkdir(parents=True)
    logs, hashes, peaks = [], [], []
    arguments = [*MODES, MODES[0]]
    for i, flags in enumerate(arguments):
        label = f"mode{i}" if i < 3 else "sanitized"
        log = dest / f"{label}.json"
        cmd = [sys.executable, *flags, "suite.py", dest / label]
        if i == 3:
            cmd.append("--sanitize")
        peaks.append(monitored(cmd, log))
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
        print(f"{label} passed, sampled tree peak {peaks[-1]} KiB", file=sys.stderr, flush=True)
    timings, samples = {}, {}
    for name in ("exact", "small"):
        samples[name] = {"cayley": [], "rk4": []}
        for i in range(5):
            path = dest / f"{name}_clock_{i}.json"
            peaks.append(monitored([dest / "mode0" / name / "benchmark", "--timing"], path))
            observed = json.loads(path.read_bytes())
            for k, series in samples[name].items():
                series.append(observed[k].pop("ns_step"))
            if observed != baseline[name]["benchmark"]:
                raise RuntimeError("timed run disagrees with verified trajectory")
        timings[name] = {k: statistics.median(v) for k, v in samples[name].items()}
    high_water = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if high_water >= LIMIT:
        raise MemoryError("child RSS exceeded budget")
    info = {"parity_flags": MODES, "stdout_sha256": hashes, "stdout_bytes": len(logs[0]),
            "mutations": baseline["r5"]["killed"], "median_cpu_ns_per_step": timings,
            "samples_cpu_ns_per_step": samples,
            "linux_sampled_tree_peak_KiB": max(peaks), "sample_interval_ms": 10,
            "linux_child_high_water_KiB": high_water, "CUDA_VISIBLE_DEVICES": "",
            "sanitizers": ["address", "undefined"], "sanitized_numerical_parity": True,
            "machine": platform.machine(), "python": platform.python_version(),
            "gcc": subprocess.check_output(["gcc", "-dumpfullversion"], text=True).strip()}
    write(dest / "verification.json", info)
    print(json.dumps(info, sort_keys=True))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -I -B reproduce.py FRESH_OUTPUT_DIRECTORY")
    main(Path(sys.argv[1]).resolve())
