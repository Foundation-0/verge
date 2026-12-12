"""Regression tests for Linux procfs RSS sampling and missing child enumeration."""
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import reproduce


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def _write_proc_entry(proc_root, pid, vmrss_kib, ppid=None, children=None, create_task_dir=True):
    pdir = proc_root / str(pid)
    pdir.mkdir(parents=True, exist_ok=True)
    lines = [f"Name:\tproc_{pid}", "State:\tR (running)"]
    if ppid is not None:
        lines.append(f"PPid:\t{ppid}")
    if vmrss_kib is not None:
        lines.append(f"VmSize:\t   {vmrss_kib * 2} kB")
        lines.append(f"VmRSS:\t   {vmrss_kib} kB")
    (pdir / "status").write_text("\n".join(lines) + "\n")
    if create_task_dir:
        tdir = pdir / "task" / str(pid)
        tdir.mkdir(parents=True, exist_ok=True)
        if children is not None:
            (tdir / "children").write_text(" ".join(str(c) for c in children))


def run():
    with tempfile.TemporaryDirectory(prefix="verge_rss_reg_") as tmp:
        base = Path(tmp)

        # 1. Working procfs task/<tid>/children tree (root + live child + exited child + exiting mm-less child)
        p1 = base / "p_children_ok"
        _write_proc_entry(p1, 100, 12724, ppid=1, children=[101, 102, 103])
        _write_proc_entry(p1, 101, 4096, ppid=100, children=[])
        # pid 102 exited before its status could be read (no directory in procfs)
        # pid 103 is tearing down its mm during exit_mm() (no VmSize/VmRSS lines left)
        _write_proc_entry(p1, 103, None, ppid=100, children=[])
        total1, method1 = reproduce.sample_tree_rss(100, proc_root=p1)
        check(total1 == 12724 + 4096, f"expected 16820 KiB, got {total1}")
        check(method1 == "procfs_task_children", f"unexpected method {method1}")

        # 2. Missing task/<pid>/children on live process with valid VmRSS (12,724 KiB)
        #    and no PPid fallback -> must fail closed, never return 0.
        p2 = base / "p_no_children_no_ppid"
        _write_proc_entry(p2, 200, 12724, ppid=None, children=None, create_task_dir=True)
        caught_missing = None
        try:
            reproduce.rss(200, proc_root=p2)
        except reproduce.RssSamplingUnavailableError as exc:
            caught_missing = exc
        check(caught_missing is not None, "missing children must fail closed instead of returning 0")
        check(
            caught_missing.self_rss_kib == 12724,
            f"expected preserved self_rss_kib=12724, got {caught_missing.self_rss_kib}",
        )

        # 3. Missing task/<pid>/children with allow_ppid_fallback=False must also fail closed.
        p3 = base / "p_no_children_with_ppid"
        _write_proc_entry(p3, 300, 12724, ppid=1, children=None, create_task_dir=True)
        _write_proc_entry(p3, 301, 8000, ppid=300, children=None, create_task_dir=True)
        _write_proc_entry(p3, 302, 2000, ppid=301, children=None, create_task_dir=True)
        caught_disabled = None
        try:
            reproduce.sample_tree_rss(300, proc_root=p3, allow_ppid_fallback=False)
        except reproduce.RssSamplingUnavailableError as exc:
            caught_disabled = exc
        check(caught_disabled is not None and caught_disabled.self_rss_kib == 12724, "direct task-children failure check")

        # 4. Missing task/<pid>/children WITH PPid scan fallback recovers full live process tree.
        total3, method3 = reproduce.sample_tree_rss(300, proc_root=p3, allow_ppid_fallback=True, required_child_pid=301)
        check(total3 == 12724 + 8000 + 2000, f"expected 22724 KiB from PPid scan, got {total3}")
        check(method3 == "procfs_ppid_scan", f"unexpected fallback method {method3}")

        # 5. Live child whose status exists but is not linked under root (e.g. restricted procfs) fails closed.
        p4 = base / "p_hidden_child"
        _write_proc_entry(p4, 400, 12724, ppid=1, children=[], create_task_dir=True)
        _write_proc_entry(p4, 401, 5000, ppid=999, children=[], create_task_dir=True)
        caught_unseen = None
        try:
            reproduce.sample_tree_rss(400, proc_root=p4, required_child_pid=401)
        except reproduce.RssSamplingUnavailableError as exc:
            caught_unseen = exc
        check(caught_unseen is not None and caught_unseen.self_rss_kib == 12724, "unseen live child must fail closed")

        # 6. Missing status on live root fails closed (not silently 0).
        p5 = base / "p_empty"
        p5.mkdir()
        caught_root = None
        try:
            reproduce.rss(500, proc_root=p5)
        except reproduce.RssSamplingUnavailableError as exc:
            caught_root = exc
        check(caught_root is not None, "missing root status must fail closed")

        # 7. monitored() fails closed on unavailable procfs by default, and reports unverified when opted in.
        cmd = [sys.executable, "-I", "-B", "-c", "import time; time.sleep(0.05); print('ok')"]
        caught_mon = None
        try:
            reproduce.monitored(cmd, base / "mon_fail.log", allow_unverified_rss=False, proc_root=p5)
        except reproduce.RssSamplingUnavailableError as exc:
            caught_mon = exc
        check(caught_mon is not None, "monitored() must fail closed when procfs sampling is unavailable")

        unverified_rec = reproduce.monitored(cmd, base / "mon_optin.log", allow_unverified_rss=True, proc_root=p5)
        check(
            unverified_rec["verified"] is False and unverified_rec["tree_peak_KiB"] is None,
            f"expected unverified tree_peak_KiB=None, got {unverified_rec}",
        )

    return {
        "task_children_tree_kib": total1,
        "missing_children_fail_closed_self_kib": caught_missing.self_rss_kib,
        "ppid_fallback_tree_kib": total3,
        "unseen_live_child_fail_closed": True,
        "monitored_fail_closed_and_unverified_mode": True,
    }


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))
