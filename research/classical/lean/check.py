"""Verify the separate classical average-case result with the pinned Lean and mathlib."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DRIVER = ROOT / "supplement" / "lean_without_qracm" / "KernelReplayClosure.lean"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TARGET = "PESS.ClassicalBridge.Matrices.Search.theorem_4_4"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify(source, dest, env):
    code = source.read_text()
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
        raise SystemExit(f"Review forbidden proof token in {source.name}")
    print(f"Checking {source.name}", flush=True)
    proc = subprocess.run(
        ["lean", "-j2", "-o", str(dest / (source.stem + ".olean")), source.name],
        cwd=HERE,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
    clean = proc.stdout.count("does not depend on any axioms")
    expected = len(re.findall(r"^#print axioms ", code, flags=re.M))
    if not expected or len(reports) + clean != expected:
        raise SystemExit(f"Incomplete axiom audit in {source.name}")
    for names in reports:
        extra = set(map(str.strip, names.split(","))) - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms {extra}")
    details = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        proc.stdout,
    )
    if len(details) != expected:
        raise SystemExit(f"Could not identify all audited declarations in {source.name}")
    return [{"name": name, "axioms": [a.strip() for a in names.split(",") if a.strip()]}
            for name, names in details]


def check_sources(modules, graph, dest, env, jobs):
    order = TopologicalSorter(graph)
    order.prepare()
    pending = {}
    audits = []
    with ThreadPoolExecutor(jobs) as pool:
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(verify, modules[name], dest, env)] = name
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                audits.extend(future.result())
                order.done(pending.pop(future))
    return sorted(audits, key=lambda a: a["name"])


def replay(modules, dest, env):
    driver = DRIVER
    listing = dest / "classical.modules"
    listing.write_text("".join(name + "\n" for name in sorted(modules)))
    result = subprocess.run(
        ["lean", "-j1", str(driver)], cwd=HERE, check=True,
        env=dict(env, PESS_REPLAY_CLOSURE=str(listing)),
        stdout=subprocess.PIPE, text=True,
    )
    print(result.stdout, end="", flush=True)
    observed = [line.removeprefix("replaying ") for line in result.stdout.splitlines()
                if line.startswith("replaying ")]
    if observed != sorted(modules) or "Kernel replay passed on" not in result.stdout:
        raise SystemExit("Incomplete kernel replay")
    counts = re.search(
        r"Kernel replay passed on (\d+) project declarations from (\d+) modules\.",
        result.stdout,
    )
    if not counts or int(counts[2]) != len(modules):
        raise SystemExit("Unexpected kernel replay counts")
    return {"declarations": int(counts[1]), "modules": int(counts[2])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1, help="concurrent Lean modules")
    parser.add_argument(
        "--replay-closure", action="store_true",
        help="recheck all local declarations in one kernel environment",
    )
    parser.add_argument("--report", type=Path, help="write the audit and source hashes after replay")
    args = parser.parse_args()
    if args.report and not args.replay_closure:
        parser.error("--report requires --replay-closure")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lib = args.mathlib.resolve()
    rev = subprocess.check_output(
        ["git", "-C", str(lib), "rev-parse", "HEAD"], text=True
    ).strip()
    if rev != MATHLIB:
        raise SystemExit(f"Expected mathlib {MATHLIB}, got {rev}")
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=HERE)
    if "version 4.35.0," not in version:
        raise SystemExit(f"Expected Lean 4.35.0, got {version}")
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory() as output:
        dest = Path(output)
        paths = [
            dest,
            lib / ".lake/build/lib/lean",
            *sorted(lib.glob(".lake/packages/*/.lake/build/lib/lean")),
        ]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        # Resolve local imports, so a fresh extraction needs no previously built files.
        modules = {f.stem: f for f in sorted(HERE.glob("*.lean"))}
        graph = {
            name: set(re.findall(r"^import (\w+)$", f.read_text(), re.M))
            & modules.keys()
            for name, f in modules.items()
        }
        audits = check_sources(modules, graph, dest, env, args.jobs)
        names = [entry["name"] for entry in audits]
        if names.count(TARGET) != 1:
            raise SystemExit(f"Expected one audit for {TARGET}")
        if args.replay_closure:
            counts = replay(modules, dest, env)
    for script in ("rates.py", "trials.py"):
        subprocess.run([sys.executable, "-B", str(HERE / script)], check=True)
    if args.report:
        sources = [*modules.values(), *HERE.glob("*.py"), HERE / "lean-toolchain", DRIVER]
        report = {
            "theorem": TARGET,
            "scope": "Uniform ordered legal inputs in the indexed record and integer arithmetic model.",
            "lean": version.strip(),
            "mathlib": rev,
            "kernel_replay": counts,
            "finite_checks": ["rates.py", "trials.py"],
            "lean_source_lines": sum(len(f.read_text().splitlines()) for f in modules.values()),
            "audit_count": len(audits),
            "axiom_audits": audits,
            "sha256": {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes()).hexdigest()
                       for f in sorted(sources)},
        }
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"PASS. {len(modules)} Lean files, {len(audits)} axiom audits and the finite checks."
    )
    print("See research/classical/README.md for the theorem statements and cost model.")


if __name__ == "__main__":
    main()
