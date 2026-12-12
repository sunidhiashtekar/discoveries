"""Replay the modular Lean 4.33.1 proof using three existing pinned checkouts."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess


def run(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("project", "hatcher", "new-mathlib", "output"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    args = parser.parse_args()
    port = Path(__file__).resolve().parent
    research = port.parent
    record = json.loads((port / "verification.json").read_text())
    project = args.project.resolve()
    destination = args.output.resolve()
    if destination.exists() and any(destination.iterdir()):
        parser.error("Choose an empty output directory for a clean replay.")
    version = run("lake", "env", "lean", "--version", cwd=project)
    if "version 4.33.1," not in version:
        parser.error(f"Unexpected Lean version in {project}: {version.strip()}")
    if run("git", "rev-parse", "HEAD", cwd=project / ".lake/packages/mathlib").strip() != record["mathlib_commit"]:
        parser.error("The project's Mathlib checkout differs from the verified revision.")
    source = destination / "src"
    objects = destination / "lib"
    source.mkdir(parents=True)
    objects.mkdir()
    modules = (port / "modules.txt").read_text().splitlines()
    for module in modules:
        rel = Path(*module.split(".")).with_suffix(".lean")
        checkout, revision = ((args.hatcher, record["hatcher_commit"]) if module.startswith("Hatcher.")
                              else (args.new_mathlib, record["new_mathlib_source_commit"]))
        path = source / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(subprocess.check_output(["git", "show", f"{revision}:{rel.as_posix()}"], cwd=checkout))
    run("git", "apply", "--no-index", "--whitespace=nowarn", str(port / "lean-4.33.1.patch"), cwd=source)

    def body(name):
        return "\n".join(line for line in (research / name).read_text().splitlines()
                         if not line.startswith("import ")).strip()

    geometry = "\n\n".join([body("mo-220619.R1.lean"), body("mo-220619.R1.H2.lean").split("theorem OMA.solution :")[0],
                             body("CoincidenceHomotopy.lean"), body("FromOrientation.lean")])
    (source / "Geometry433.lean").write_text("import OMAStatements.S_mo_220619\n\n" + geometry + "\n")
    solution = "\n\n".join(body(n) for n in ["DegreeTransport.lean", "WithSphereDegree.lean"])
    (source / "Root433.lean").write_text("import Geometry433\nimport Hatcher.Sphere.AntipodalDegree\n\n" + solution +
                                        "\n\ntheorem OMA.solution : type_of% @OMA.S_mo_220619.main := "
                                        "TangentialOddSpheres.withSphereDegree\n#print axioms OMA.solution\n")
    statement = Path("OMAStatements/S_mo_220619.lean")
    (source / statement).parent.mkdir()
    shutil.copyfile(research / "standalone" / statement, source / statement)
    for name, path in {"statement": source / statement, "Root433.lean": source / "Root433.lean",
                       "Geometry433.lean": source / "Geometry433.lean", "modules.txt": port / "modules.txt",
                       "lean-4.33.1.patch": port / "lean-4.33.1.patch"}.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != record["sha256"][name]:
            raise ValueError(f"Source digest differs for {name}")

    # Lean resolves a package at its first directory on LEAN_PATH. The nine new
    # Mathlib files must see the rest of the pinned Mathlib in that directory.
    pinned = project / ".lake/packages/mathlib/.lake/build/lib/lean"
    for entry in pinned.glob("Mathlib.*"):
        (objects / entry.name).symlink_to(entry.resolve())
    for module in (m for m in modules if m.startswith("Mathlib.")):
        rel = Path(*module.split("."))
        if (pinned / rel.with_suffix(".olean")).exists():
            raise ValueError(f"Unexpected existing Mathlib module: {module}")
        (objects / rel).parent.mkdir(parents=True, exist_ok=True)
    for directory in [objects / "Mathlib", *list((objects / "Mathlib").rglob("*"))]:
        for entry in (pinned / directory.relative_to(objects)).iterdir():
            link = directory / entry.name
            if not link.exists():
                link.symlink_to(entry.resolve())
    lean_path = run("lake", "env", "printenv", "LEAN_PATH", cwd=project).strip().split(os.pathsep)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(objects), *(str((project / p).resolve()) for p in lean_path)]))
    compiler = run("lake", "env", "which", "lean", cwd=project).strip()
    for module in ["OMAStatements.S_mo_220619", *modules, "Geometry433", "Root433"]:
        rel = Path(*module.split("."))
        target = objects / rel.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print(module, flush=True)
        result = subprocess.run([compiler, "-o", str(target), str(rel.with_suffix(".lean"))],
                                cwd=source, env=env, stdout=subprocess.PIPE, text=True)
        if result.returncode:
            raise RuntimeError(f"{module} failed to compile.\n{result.stdout}")
    if record["axiom_report"] not in result.stdout.splitlines():
        raise RuntimeError(f"Unexpected axiom audit: {result.stdout}")
    print(record["axiom_report"])


if __name__ == "__main__":
    main()
