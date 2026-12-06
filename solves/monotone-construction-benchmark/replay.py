"""Rebuild and evaluate circuits for each of the 75 six-input truth tables."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from construct import baseline, monotone_cover

ROOT = Path(__file__).resolve().parent


def evaluate(gates, row):
    """Independent scalar evaluation (construct.py evaluates all rows in one word)."""
    wires = [bool(row & (1 << pin)) for pin in range(6)]
    for operation, left, right in gates:
        if operation not in (0, 1, 2) or min(left, right) < 0 or max(left, right) >= len(wires):
            raise ValueError(f"Invalid gate {operation, left, right}")
        a, b = wires[left], wires[right]
        wires.append((a and b) if operation == 0 else (a or b) if operation == 1 else not a)
    return wires[-1]


def verify_case(case, gates):
    expected = int(case["table_hex"], 16)
    if len(gates) > case["budget"]:
        raise ValueError(f"Circuit exceeds the budget for unit {case['unit']}")
    for row in range(64):
        if evaluate(gates, row) != bool(expected & (1 << row)):
            raise ValueError(f"Wrong output for unit {case['unit']} on row {row}")


def replay(cases):
    results = []
    with TemporaryDirectory() as directory:
        program = Path(directory) / "simplify"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", str(ROOT / "simplify.cpp"), "-o", str(program)], check=True)
        for case in cases:
            table, budget = int(case["table_hex"], 16), case["budget"]
            gates = baseline(table, budget, program)
            method = "baseline"
            if gates is None:
                gates = monotone_cover(table, budget)
                method = "additional" if gates is not None else "miss"
            if gates is not None:
                verify_case(case, gates)
            results.append({"unit": case["unit"], "method": method, "gates": gates})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses-only", action="store_true", help="validate the saved circuits without a C++ compiler")
    args = parser.parse_args()
    cases = json.loads((ROOT / "cases.json").read_text())["cases"]
    saved = json.loads((ROOT / "results.json").read_text())
    if len(cases) != 75 or len(cases) != len(saved) or len({x["unit"] for x in cases}) != len(cases):
        raise ValueError("Unexpected sample size or duplicated units")
    for case, result in zip(cases, saved):
        if result["unit"] != case["unit"] or (result["gates"] is None) != (result["method"] == "miss"):
            raise ValueError(f"Invalid record for unit {case['unit']}")
        if result["gates"] is not None:
            verify_case(case, result["gates"])
    if not args.witnesses_only and replay(cases) != saved:
        raise ValueError("The rerun disagreed with the archived results")
    counts = {name: sum(r["method"] == name for r in saved) for name in ("baseline", "additional", "miss")}
    print(f"{len(cases)} cases: {counts['baseline']} baseline matches, {counts['additional']} additional matches, {counts['miss']} misses.")


if __name__ == "__main__":
    main()
