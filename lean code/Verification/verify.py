"""Verify this release from the repository root, using Python 3.9+ and Lake."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCES = Path("Evidence/SourceDigest.sha256")
INPUTS = Path("Verification/Inputs.sha256")


def inputs():
    files = set()
    for manifest in (INPUTS, SOURCES):
        for line in manifest.read_text(encoding="utf-8").splitlines():
            expected, name = line.split("  ", 1)
            path = Path(name)
            if path.is_absolute() or ".." in path.parts or path in files:
                sys.exit(f"Unexpected path in {manifest}: {name}")
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
                sys.exit(f"Missing file or SHA-256 mismatch: {name}")
            files.add(path)
    sources = {path for path in files if path.suffix == ".lean"}
    actual = set(ROOT.glob("*.lean"))
    for directory in ("FLRW", "Vendor", "Manuscript", "Evidence"):
        actual.update((ROOT / directory).rglob("*.lean"))
    actual = {p.relative_to(ROOT) for p in actual}
    if actual != sources or len(sources) != 795:
        sys.exit(f"Lean source set differs from the audited release: {actual ^ sources}")
    print(f"SHA-256 OK: {len(files)} inputs, including {len(sources)} Lean files.", flush=True)
    return sources


def run(*cmd):
    print("+", *cmd[:4], "..." if len(cmd) > 4 else "", flush=True)
    subprocess.run(cmd, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--integrity-only", action="store_true", help="check bytes only, without Lean")
    group.add_argument("--skip-cache", action="store_true", help="skip the Mathlib binary cache download")
    args = parser.parse_args()
    os.chdir(ROOT)
    sources = inputs()
    if args.integrity_only:
        return
    # Use the selected project's environment, even if invoked inside another lake env.
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN"):
        os.environ.pop(key, None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    run("lake", "env", "lean", "--version")
    if not args.skip_cache:
        pattern = re.compile(r"^(?:public\s+)?import\s+(Mathlib(?:\.\w+)*)\b", re.MULTILINE)
        modules = {m for p in sources for m in pattern.findall(p.read_text(encoding="utf-8-sig"))}
        if not modules:
            sys.exit("No Mathlib imports found.")
        run("lake", "exe", "cache", "get", *sorted(modules))
    run("lake", "build", "+FLRW.Main")
    run("lake", "env", sys.executable, "Verification/check.py")
    inputs()
    print("PASS: 5 FLRW theorems and their conjunction verified.")


if __name__ == "__main__":
    main()
