"""Render browsable Markdown catalogs from the public research records."""

import argparse
import json
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
SITE = "https://sunidhiashtekar.com"


def read_data(name):
    return json.loads((ROOT / "data" / name).read_text())


def markdown_link(label, url):
    return f"[{label}]({url})"


def outputs():
    records = read_data("records.json")
    submissions = read_data("submissions.json")
    groups = {}
    out = {}
    for record in records:
        slug = record["slug"]
        groups.setdefault(record["topic"], []).append(record)
        lines = [f"# {record['title']}", "", f"{record['kind']} · {record['status']}", "", record["summary"]]
        if record.get("detail"):
            lines.extend(["", record["detail"]])
        if record.get("authors"):
            lines.extend(["", "Authors: " + ", ".join(record["authors"]) + "."])
        lines.extend(["", "## Evidence", ""])
        for label, url in record["links"]:
            lines.append("- " + markdown_link(label, url))
        for artifact in record.get("artifacts", []):
            lines.append("- " + markdown_link(Path(artifact).name, "../../" + quote(artifact)))
        lines.extend(["", markdown_link("Portfolio record", SITE + "/contributions/#" + slug)])
        out[f"catalog/records/{slug}.md"] = "\n".join(lines) + "\n"

    catalog = ["# Research catalog", "", "Results and research contributions grouped by subject. Each record links to the source of its claim.", ""]
    for topic, entries in groups.items():
        catalog.extend(["## " + topic, ""])
        catalog.extend("- " + markdown_link(r["title"], f"records/{r['slug']}.md") + " · " + r["status"] for r in entries)
        catalog.append("")
    out["catalog/README.md"] = "\n".join(catalog)
    for group in sorted({r["project"] for r in submissions}):
        entries = [r for r in submissions if r["project"] == group]
        lines = ["# " + entries[0]["projectName"], "", "Public submissions by Sunidhi Ashtekar. Each entry links to its upstream decision and evidence.", ""]
        if group == "small-circuits":
            lines.extend(["[What the 37 merged proofs establish](results.md) · December 6, 2026", ""])
        for r in entries:
            lines.append("- " + markdown_link(r["title"], r["url"]) + " · " + r["status"] + " · " + markdown_link("Evidence", "../../catalog/records/" + r["slug"] + ".md"))
        out[f"community/{group}/README.md"] = "\n".join(lines) + "\n"
    collections = json.loads((ROOT / "solves/circuits/artifact-index.json").read_text())["collections"]
    for item in collections:
        slug = item["slug"]
        files = sorted(item["files"], key=lambda file: file["path"])
        lines = ["# " + item["title"], "", markdown_link("Research record", "../records/" + slug + ".md") + " · " +
                 markdown_link("Download collection", "../../solves/circuits/" + slug + ".zip"), "",
                 "The archive includes the following files. Hashes refer to each file after extraction.", "",
                 "| File | Bytes | SHA-256 |", "| --- | ---: | --- |"]
        for file in files:
            lines.append(f"| `{file['path']}` | {file['bytes']:,} | `{file['sha256']}` |")
        out[f"catalog/bundles/{slug}.md"] = "\n".join(lines) + "\n"
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-data", type=Path, help="export the matching portfolio research-catalog.json")
    parser.add_argument("--check", action="store_true", help="report stale catalogs without writing")
    args = parser.parse_args()
    if args.site_data:
        as_of = json.loads((ROOT / "upstream.json").read_text())["as_of"]
        public = [{key: value for key, value in row.items() if key != "artifacts"} for row in read_data("records.json")]
        args.site_data.write_text(json.dumps({"asOf": as_of, "records": public}, indent=2, ensure_ascii=False) + "\n")
    for path, content in outputs().items():
        dest = ROOT / path
        if args.check:
            if not dest.is_file() or dest.read_text() != content:
                raise SystemExit("Catalog needs rebuilding: " + path)
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content)
