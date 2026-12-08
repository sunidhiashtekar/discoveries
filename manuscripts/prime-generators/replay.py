"""Replay the exponent margins and the golden-ratio implication in a cached checkout."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fc", type=Path, help="pinned formal-conjectures checkout with mathlib cache")
    parser.add_argument("--archive", type=Path, default=HERE.parent.parent / "solves/left-to-solve")
    args = parser.parse_args()
    fc = args.fc.resolve()
    archive = args.archive.resolve()
    def output(*cmd):
        return subprocess.check_output(cmd, cwd=fc, text=True).strip()
    if output("git", "rev-parse", "HEAD") != PIN:
        parser.error("formal-conjectures must be checked out at " + PIN)
    lean = output("lake", "env", "which", "lean")
    search = output("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
    with tempfile.TemporaryDirectory(prefix="prime-generators-") as temp:
        root = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *(str((fc / p).resolve()) for p in search)]))
        def check(*opts):
            process = subprocess.run([lean, *map(str, opts)], cwd=root, env=env, text=True, stdout=subprocess.PIPE)
            if process.returncode:
                print(process.stdout, end="", flush=True)
                process.check_returncode()
            return process.stdout
        modules = [
            ("OMAStatements/S_oeis_a382261", "inputs/0d1a9a5e22ae7d3892d2f017909151d181312587/oeis-a382261.lean"),
            ("OMAReductions/R_oeis_a382261_R1", "reductions/oeis-a382261.R1.lean"),
        ]
        for name, input_path in modules:
            source = root / (name + ".lean")
            source.parent.mkdir()
            source.write_bytes((archive / input_path).read_bytes())
            print(check("-o", name + ".olean", name + ".lean"), end="", flush=True)
        audit = """
theorem generator_of_matomaki_lemma10 (h : GoldenExpansion.Matomaki10) :
    type_of% @OMA.S_oeis_a382261.main :=
  OMA.R_oeis_a382261_R1.main OMA.solution (GoldenExpansion.expansion_of_matomaki h)
#print axioms generator_of_matomaki_lemma10
"""
        seed = (archive / "proofs/oeis-a382261.R1.H1.lean").read_text()
        expansion = (HERE / "Expansion.lean").read_text().split("\n", 1)[1]
        for file, content, theorem in [
            ("Exponents.lean", (HERE / "Exponents.lean").read_text(), "band_exponents"),
            ("Implication.lean", seed + "\n" + expansion + "\n" + audit, "generator_of_matomaki_lemma10"),
        ]:
            if file == "Exponents.lean":
                content += "\n#print axioms band_exponents\n"
            (root / file).write_text(content)
            result = check(file)
            print(result, end="", flush=True)
            if f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result:
                raise RuntimeError("Unexpected axiom report for " + theorem)

if __name__ == "__main__":
    main()
