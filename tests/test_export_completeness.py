#!/usr/bin/env python3
"""Export-completeness and negative-control tamper-rejection gate.

Verifies the registered export tree (`verge_phys_v2/` with its `SHA256SUMS`
manifest) in two stages, using only the stdlib and `require` (zero bare
asserts, so `-I`, `-I -O -B` and `-I -B -W error` behave identically):

  1. Export completeness: every manifest entry exists on disk, matches its
     recorded SHA-256 digest, every JSON artifact parses cleanly, and no
     unregistered orphan file is present.
  2. Negative-control tamper rejection: working strictly inside an isolated
     `tempfile.TemporaryDirectory()` copy (tracked files are never mutated),
     realistic tampering mutations are injected one at a time and the
     verifier must strictly reject every single one (100% mutant kill rate).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.exact import require

EXPORT_ROOT = Path(__file__).resolve().parents[1] / "verge_phys_v2"
MANIFEST_NAME = "SHA256SUMS"


def read_manifest(root: Path) -> dict[str, str]:
    manifest_path = root / MANIFEST_NAME
    require(manifest_path.is_file(), "manifest SHA256SUMS is missing")
    entries: dict[str, str] = {}
    for lineno, line in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        parts = line.split(None, 1)
        require(len(parts) == 2 and len(parts[0]) == 64, f"malformed manifest line {lineno}")
        name = parts[1].strip()
        require(name not in entries, f"duplicate manifest entry {name}")
        entries[name] = parts[0]
    require(entries, "manifest is empty")
    return entries


def verify_export(root: Path) -> list[str]:
    """Return the list of integrity problems; an empty list means the export is complete."""
    problems: list[str] = []
    try:
        entries = read_manifest(root)
    except RuntimeError as exc:
        return [f"manifest unreadable: {exc}"]
    for name, digest in sorted(entries.items()):
        path = root / name
        if not path.is_file():
            problems.append(f"missing exported file: {name}")
            continue
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != digest:
            problems.append(f"digest mismatch: {name}")
        if name.endswith(".json"):
            try:
                json.loads(path.read_text(encoding="utf-8"))
            except (ValueError, UnicodeDecodeError) as exc:
                problems.append(f"malformed JSON payload: {name} ({exc})")
    registered = set(entries) | {MANIFEST_NAME}
    for path in sorted(root.rglob("*")):
        if path.is_file() and str(path.relative_to(root)) not in registered:
            problems.append(f"unregistered orphan artifact: {path.relative_to(root)}")
    return problems


def fresh_copy(dest: Path) -> None:
    shutil.copytree(EXPORT_ROOT, dest)


def flip_byte(path: Path, offset: int = 0) -> None:
    data = bytearray(path.read_bytes())
    require(data, "cannot corrupt an empty file")
    data[offset % len(data)] ^= 0x01
    path.write_bytes(bytes(data))


def run_mutants() -> tuple[int, int]:
    killed = 0
    total = 0

    def check_mutant(label: str, mutate) -> None:
        nonlocal killed, total
        total += 1
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "export"
            fresh_copy(copy)
            mutate(copy)
            problems = verify_export(copy)
            require(problems, f"tamper not rejected: {label}")
            killed += 1

    check_mutant("single-byte corruption in certificate JSON",
                 lambda c: flip_byte(c / "evidence" / "verification.json"))
    check_mutant("single-byte corruption in exported artifact",
                 lambda c: flip_byte(c / "certificates.py"))
    check_mutant("digest mismatch in manifest",
                 lambda c: (c / MANIFEST_NAME).write_text(
                     (c / MANIFEST_NAME).read_text(encoding="utf-8").replace(
                         "5e4b444abf21fe39b9a891cb93801b20f89ed22b50d344fc419a3316e3bcfa63",
                         "0" * 64), encoding="utf-8"))
    check_mutant("missing required exported file",
                 lambda c: (c / "evidence" / "parity.json").unlink())
    check_mutant("truncated malformed JSON payload",
                 lambda c: (c / "evidence" / "verification.json").write_text(
                     (c / "evidence" / "verification.json").read_text(encoding="utf-8")[:37],
                     encoding="utf-8"))
    check_mutant("unregistered orphan artifact",
                 lambda c: (c / "evidence" / "rogue.json").write_text("{}", encoding="utf-8"))
    return killed, total


def main() -> None:
    problems = verify_export(EXPORT_ROOT)
    require(not problems, "export incomplete on pristine tree: " + "; ".join(problems))
    killed, total = run_mutants()
    require(killed == total, f"mutant kill rate {killed}/{total} below 100%")
    print(f"Export completeness verified; tamper rejection {killed}/{total} mutants killed.")


if __name__ == "__main__":
    main()
