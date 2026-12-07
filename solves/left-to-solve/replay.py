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
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("file", help="archive path such as proofs/mo-467765.lean")
parser.add_argument("--checker", required=True, type=Path, help="open-math-agents checkout")
parser.add_argument("--fc", required=True, type=Path, help="dedicated formal-conjectures checkout with Lake cache")
args = parser.parse_args()
entries = {row["path"]: row for row in json.loads((ROOT / "manifest.json").read_text())}
if args.file not in entries:
    parser.error("unknown file; see README.md")
checker = args.checker.resolve()
fc = args.fc.resolve()
revision = subprocess.check_output(["git", "-C", checker, "rev-parse", "HEAD"], text=True).strip()
if revision != CHECKER:
    parser.error(f"checkout the checker revision {CHECKER}")
entry = entries[args.file]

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
    result = subprocess.run(["bash", "tools/check.sh", args.file, "verdict.json"],
                            cwd=stage, env={**os.environ, "OMA_FC": str(fc)})
    receipt = stage / "verdict.json"
    if receipt.exists():
        print(receipt.read_text(), end="")
    raise SystemExit(result.returncode)
