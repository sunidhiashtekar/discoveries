"""Check record relationships, evidence integrity, and generated catalog pages."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import urlsplit
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]


def read_json(name):
    return json.loads((ROOT / "data" / name).read_text())


def verify():
    records = read_json("records.json")
    submissions = read_json("submissions.json")
    by_slug = {row["slug"]: row for row in records}
    if len(by_slug) != len(records):
        raise ValueError("Duplicate record identifier")
    for row in records:
        assert re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", row["slug"]), row["slug"]
        assert all(row[k] for k in ("title", "summary", "status", "topic", "kind", "date", "links")), row["slug"]
        for label, url in row["links"]:
            assert label and urlsplit(url).scheme == "https" and urlsplit(url).netloc, (row["slug"], url)
        for path in row.get("artifacts", []):
            assert (ROOT / path).resolve().is_relative_to(ROOT) and (ROOT / path).is_file(), path
    urls = set()
    for row in submissions:
        assert row["slug"] in by_slug and row["url"] not in urls, row
        assert row["status"] == by_slug[row["slug"]]["status"], row
        urls.add(row["url"])
    manifest = ROOT / "data/artifacts.sha256"
    recorded = set()
    for line in manifest.read_text().splitlines():
        digest, path = line.split("  ", 1)
        assert path not in recorded and (ROOT / path).resolve().is_relative_to(ROOT)
        assert sha256((ROOT / path).read_bytes()).hexdigest() == digest, path
        recorded.add(path)
    actual = {p.relative_to(ROOT).as_posix() for folder in ("evidence", "solves") for p in (ROOT / folder).rglob("*") if p.is_file()}
    assert recorded == actual, sorted(recorded ^ actual)
    bundles = ROOT / "solves/circuits"
    index = json.loads((bundles / "artifact-index.json").read_text())["collections"]
    assert {entry["slug"] for entry in index} == {p.stem for p in bundles.glob("*.zip")}
    for entry in index:
        assert entry["slug"] in by_slug
        with ZipFile(bundles / (entry["slug"] + ".zip")) as bundle:
            members = {member["path"]: member for member in entry["files"]}
            assert len(bundle.namelist()) == len(members) and set(bundle.namelist()) == set(members)
            for name, member in members.items():
                assert not Path(name).is_absolute() and ".." not in Path(name).parts
                assert sha256(bundle.read(name)).hexdigest() == member["sha256"], (entry["slug"], name)
    for row in submissions:
        if row["project"] == "small-circuits":
            assert sha256((ROOT / row["archived_path"]).read_bytes()).hexdigest() == row["source_sha256"]
    subprocess.run([sys.executable, str(ROOT / "scripts/catalog.py"), "--check"], check=True)
    print(f"Verified {len(records)} records, {len(submissions)} submissions, and {len(recorded)} artifact hashes.")
    print(dict(Counter(r["status"] for r in submissions)))


if __name__ == "__main__":
    verify()
