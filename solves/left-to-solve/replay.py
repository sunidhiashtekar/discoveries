"""Replay an archived file with the official checker and its recorded dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CHECKER = "b481bfb1fade6d6f103e8e657c743d0eeb7e37a4"
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("file", help="archive path such as proofs/mo-467765.lean")
parser.add_argument("--checker", required=True, type=Path, help="open-math-agents checkout")
parser.add_argument("--fc", required=True, type=Path, help="dedicated formal-conjectures checkout with Lake cache")
parser.add_argument("--omit-axiom-report", action="store_true",
                    help="omit the recorded trailing diagnostic when replaying the two Johnson genus proofs")
args = parser.parse_args()
entries = {row["path"]: row for row in json.loads((ROOT / "manifest.json").read_text())}
if args.file not in entries:
    parser.error("unknown file; see README.md")
checker = args.checker.resolve()
fc = args.fc.resolve()
for name, checkout, expected in [("checker", checker, CHECKER), ("formal-conjectures", fc, FORMAL_CONJECTURES)]:
    revision = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
    if revision != expected:
        parser.error(f"checkout the {name} revision {expected}")
entry = entries[args.file]
if args.omit_axiom_report:
    audit = ROOT / "diagnostic-replays" / (args.file + ".json")
    if not audit.is_file():
        parser.error("no diagnostic-only replay is recorded for this file")
    replay_record = json.loads(audit.read_text())

def place(source, destination, expected):
    data = source.read_bytes()
    header = f"blob {len(data)}".encode() + b"\0"
    if hashlib.sha1(header + data).hexdigest() != expected:
        raise SystemExit(f"Source hash mismatch for {source.name}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(data)

with tempfile.TemporaryDirectory(prefix="lts-replay-") as temp:
    stage = Path(temp)
    shutil.copytree(checker / "tools", stage / "tools")
    (stage / "data").symlink_to(checker / "data", target_is_directory=True)
    for name, digest in entry["inputs"].items():
        place(ROOT / "inputs" / digest / Path(name).name, stage / name, digest)
    place(ROOT / args.file, stage / args.file, entry["blob"])
    if args.omit_axiom_report:
        staged = stage / args.file
        data = staged.read_bytes()
        report = b"\n#print axioms OMA.solution\n"
        if not data.endswith(report):
            raise SystemExit("The recorded trailing diagnostic is absent")
        normalized = data[:-len(report)] + b"\n"
        if hashlib.sha256(normalized).hexdigest() != replay_record["checked_sha256"]:
            raise SystemExit("Diagnostic-only replay digest mismatch")
        staged.write_bytes(normalized)
    result = subprocess.run(["bash", "tools/check.sh", args.file, "verdict.json"],
                            cwd=stage, env={**os.environ, "OMA_FC": str(fc)})
    receipt = stage / "verdict.json"
    if receipt.exists():
        print(receipt.read_text(), end="")
    raise SystemExit(result.returncode)
