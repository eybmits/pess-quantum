"""Run the finite checks for the four exploratory notes. No third-party packages."""

import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

# Keep the commands explicit. Each program runs in its own note's directory.
PROGRAMS = {
    "two-methods": (
        "certify.py", "barrier.py", "stress.py", "moments.py",
    ),
    "eight-rows": (
        "certificate.py", "short.py", "filters.py", "abundance.py",
        "simplex.py", "experiment.py",
    ),
    "sparse-lists": (
        "sixteen_check.py", "sixteen_trials.py", "seed_check.py",
        "average_check.py", "list_check.py", "signed_check.py",
        "signed_trials.py", "amplification_check.py", "quantum_check.py",
        "two_blocks.py", "SixteenBudget.lean", "RankBudget.lean", "QuantumBudget.lean",
    ),
    "ordinary-memory": (
        "bounds.py", "instances.py", "spectrum.py", "core.py", "Budget.lean",
    ),
}


def run(folder, name, compare):
    path = HERE / folder / name
    if path.suffix == ".lean":
        cmd = ["lean", "-j2", name]
    else:
        cmd = [sys.executable, "-B", name]
        if name in {"experiment.py", "list_check.py"}:
            cmd.append("--full")
    print(f"Checking {folder}/{name}", flush=True)
    result = subprocess.run(cmd, cwd=path.parent, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        raise SystemExit(f"{folder}/{name} failed with status {result.returncode}")
    if compare:
        reference = path.with_suffix(".txt")
        if name == "certify.py":
            reference = path.with_name("certificate.txt")
        if result.stdout.strip() != reference.read_text(encoding="utf-8").strip():
            print(result.stdout, file=sys.stderr)
            raise SystemExit(f"Output differs from {folder}/{reference.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--note", choices=PROGRAMS, help="run a single note")
    parser.add_argument("--compare", action="store_true", help="compare with saved text outputs")
    args = parser.parse_args()
    checked = 0
    for folder, files in PROGRAMS.items():
        if args.note and args.note != folder:
            continue
        for name in files:
            run(folder, name, args.compare)
            checked += 1
    print(f"PASS. {checked} finite checks" + (" matched saved outputs." if args.compare else "."))


if __name__ == "__main__":
    main()
