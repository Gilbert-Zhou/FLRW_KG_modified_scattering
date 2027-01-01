"""Post-build checks. Run under lake env from the repository root."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "FLRW.edsScattering": "FLRW.EdSStatement",
    "FLRW.scattering": "FLRW.ScatteringStatement",
    "FLRW.longObstruction": "FLRW.LongObstructionStatement",
    "FLRW.terminalHomeomorph": "FLRW.TerminalStatement",
    "FLRW.growthLimits": "FLRW.GrowthStatement",
    "FLRW.main": "FLRW.MainStatement",
}


def lean(*args, cwd=ROOT, source=None):
    result = subprocess.run(["lean", *args], input=source, cwd=cwd, stdout=subprocess.PIPE)
    text = result.stdout.decode("utf-8").replace("\r\n", "\n")
    print(text, end="", flush=True)
    result.check_returncode()
    return text


def check_axioms(path):
    print(f"\nChecking {path}", flush=True)
    text = lean(path)
    expected = set(re.findall(r"^#print axioms (\S+)", Path(path).read_text(encoding="utf-8-sig"), re.M))
    if not expected or (path == "Audit.lean" and expected != TARGETS.keys()):
        sys.exit(f"Missing axiom queries in {path}")
    rows = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", text)
    if {name for name, _ in rows} != expected or len(rows) != len(expected):
        sys.exit(f"Unexpected set of axiom reports in {path}")
    for name, names in rows:
        if {a.strip() for a in names.split(",")} != AXIOMS:
            sys.exit(f"Unexpected axioms for {name}: {names}")


def check_graph():
    # Trace.lean writes a TSV relative to the current directory. Isolate that
    # output so that neither a saved graph nor an earlier run can affect this one.
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        folder = Path(tmp) / "Evidence"
        folder.mkdir()
        trace = Path("Evidence/Trace.lean").read_bytes()
        report = lean("--stdin", source=trace, cwd=tmp)
        for theorem, spec in TARGETS.items():
            if f"Closed root {theorem} : {spec}" not in report.splitlines():
                sys.exit(f"Missing exact type check for {theorem}")
        axioms = set()
        with (folder / "KernelGraph.tsv").open(encoding="utf-8") as graph:
            next(graph)
            for line in graph:
                _, name, _, kind, _, unsafe, partial, *_ = line.rstrip("\n").split("\t")
                if kind == "ax":
                    axioms.add(name)
                if unsafe != "false" or partial != "false":
                    sys.exit(f"Unsafe or partial declaration in proof graph: {name}")
        if axioms != AXIOMS:
            sys.exit(f"Unexpected axioms in proof graph: {axioms}")
    print("Exact types and dependency graph OK.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    os.chdir(ROOT)
    if not os.environ.get("LEAN_PATH"):
        sys.exit("Run this script using lake env after building +FLRW.Main.")
    os.environ["LEAN_PATH"] = os.pathsep.join(
        str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p
    )
    for file in ("Audit.lean", "Evidence/BackwardScope.lean", "Evidence/Agreement.lean",
                 "Evidence/Nonempty.lean"):
        check_axioms(file)
    check_graph()
