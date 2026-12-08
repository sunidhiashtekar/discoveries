"""Recheck Panurge's Boolean lower bound against the archived problem statement."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
STATEMENT = "inputs/629e1eeb25b4b38626615fe91fddb384087d3188/mo-233319.lean"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fc", type=Path, help="pinned formal-conjectures checkout with the mathlib cache")
    parser.add_argument("--archive", type=Path, default=HERE.parents[1] / "solves/left-to-solve")
    args = parser.parse_args()
    fc = args.fc.resolve()
    def output(*cmd):
        return subprocess.check_output(cmd, cwd=fc, text=True).strip()
    if output("git", "rev-parse", "HEAD") != PIN:
        parser.error("expected formal-conjectures at " + PIN)
    lean = output("lake", "env", "which", "lean")
    paths = output("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
    with tempfile.TemporaryDirectory(prefix="union-closed-") as temp:
        root = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *(str((fc / p).resolve()) for p in paths)]))
        statement = root / "OMAStatements/S_mo_233319.lean"
        statement.parent.mkdir()
        statement.write_bytes((args.archive / STATEMENT).read_bytes())
        subprocess.run([lean, "-o", statement.with_suffix(".olean"), statement], cwd=root, env=env, check=True)
        audit = root / "Lower.lean"
        name = "UnionClosedLower.lower_bound"
        audit.write_text((HERE / "Lower.lean").read_text() + "\n#print axioms " + name + "\n")
        report = subprocess.check_output([lean, audit], cwd=root, env=env, text=True)
        print(report, end="")
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report:
            raise RuntimeError("Unexpected axioms for the Boolean lower bound")

if __name__ == "__main__":
    main()
