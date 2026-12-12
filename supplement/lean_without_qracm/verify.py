#!/usr/bin/env python3
"""Rebuild the local proof modules with Lean, then check theorem axiom dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

ROOT = Path(__file__).resolve().parent
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
LOCAL = {"PESS", "QuantumAlg", "PESSProof", "Historical", "Analysis", "FullProof", "PaperResults", "Release", "FullResults", "IntegerHeadline", "IntegerWorstCase", "ModularWorstCase", "WorstCaseBranches", "QRACMComponents", "AllocatorComponents"}

def source(module):
    group = module.split(".")[0]
    directory = ROOT / "upstream" if group in {"PESS", "QuantumAlg"} else ROOT
    return directory, Path(*module.split(".")).with_suffix(".lean")

def closure(target):
    graph = {}
    def visit(module):
        if module in graph:
            return
        directory, relative = source(module)
        imports = IMPORT.findall((directory / relative).read_text())
        graph[module] = {item for item in imports if item.split(".")[0] in LOCAL}
        for item in graph[module]:
            visit(item)
    visit(target)
    return graph

def compiler():
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Lean 4.35.0 is required on PATH. See README.md.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.35\.0\b", version):
        raise SystemExit("This release requires Lean 4.35.0. Found " + version)
    return lean, version

def mathlib_paths(mathlib):
    actual = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    if actual != PIN:
        raise SystemExit(f"Wrong mathlib revision: {actual}")
    if not (mathlib / ".lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Build mathlib or fetch its pinned cache first. See README.md.")
    return [mathlib / ".lake/build/lib/lean",
            *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))]

def kernel_replay(lean, env, modules, jobs):
    """Replay declarations using LeanChecker's shipped replayFromImports."""
    chunks = [modules[i:i+12] for i in range(0, len(modules), 12)]
    def replay(chunk):
        local = dict(env, PESS_REPLAY_MODULES=" ".join(chunk))
        proc = subprocess.run([lean, "-j", "1", "KernelReplay.lean"], cwd=ROOT,
                              env=local, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        observed = [line.removeprefix("replaying ") for line in proc.stdout.splitlines()
                    if line.startswith("replaying ")]
        if proc.returncode or observed != chunk:
            raise RuntimeError(f"Kernel replay failed for {chunk}\n{proc.stdout}")
        return proc.stdout
    with ThreadPoolExecutor(max_workers=min(2, jobs)) as pool:
        return list(pool.map(replay, chunks))

def kernel_replay_closure(lean, env, modules, tmp):
    """Replay the entire local dependency closure in a single kernel environment."""
    listing = tmp / "replay.modules"
    listing.write_text("\n".join(modules) + "\n")
    local = dict(env, PESS_REPLAY_CLOSURE=str(listing))
    proc = subprocess.run([lean, "-j", "1", "KernelReplayClosure.lean"], cwd=ROOT, env=local,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    observed = [line.removeprefix("replaying ") for line in proc.stdout.splitlines()
                if line.startswith("replaying ")]
    if proc.returncode or observed != modules:
        raise RuntimeError(f"Kernel replay failed for the complete closure\n{proc.stdout}")
    return [proc.stdout]

def run(args, tmp, *, fresh=None, prepare_target=None):
    lean, version = compiler()
    paths = [tmp]
    if args.mathlib:
        paths.extend(mathlib_paths(args.mathlib.resolve()))
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}
    modular = getattr(args, "modular", False)
    branches = getattr(args, "branches", False)
    if getattr(args, "main_results", False):
        selected, focused_audit = "Analysis.Submission", "AuditSubmission.lean"
    elif modular:
        selected, focused_audit = "ModularWorstCase", "AuditModularWorstCase.lean"
    elif branches:
        selected, focused_audit = "WorstCaseBranches", "AuditWorstCaseBranches.lean"
    elif getattr(args, "allocator_components", False):
        selected, focused_audit = "AllocatorComponents", "AuditAllocatorComponents.lean"
    elif getattr(args, "qracm_components", False):
        selected, focused_audit = "QRACMComponents", "AuditQRACMComponents.lean"
    elif getattr(args, "finite_abelian", False):
        selected, focused_audit = "Analysis.FiniteAbelianImplementation", "AuditFiniteAbelianExcess.lean"
    elif getattr(args, "finite_collision", False):
        selected, focused_audit = "Analysis.FiniteAbelianCollisionPredicate", "AuditFiniteAbelianCollision.lean"
    elif getattr(args, "rational_rates", False):
        selected, focused_audit = "Analysis.RationalPessRates", "AuditRationalPessRates.lean"
    elif args.headline:
        selected, focused_audit = "IntegerWorstCase", "AuditIntegerHeadline.lean"
    else:
        selected, focused_audit = ("FullResults" if args.mathlib else "PESSProof"), None
    target = prepare_target or selected
    graph = closure(target)
    hashes = {}
    # A staged run can reuse modules compiled in the same empty temporary
    # directory. A key changes if any transitive local import changes.
    if fresh is None:
        fresh = {}
    build_keys = {}
    def compile_module(name):
        directory, relative = source(name)
        obj = (tmp / relative).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        fingerprint = hashlib.sha256((directory/relative).read_bytes()).hexdigest()
        key = (fingerprint, tuple((dep, build_keys[dep]) for dep in sorted(graph[name])))
        digest = hashlib.sha256(repr(key).encode()).hexdigest()
        if fresh.get((tmp, name)) == digest and obj.is_file():
            return name, str((directory/relative).relative_to(ROOT)), fingerprint, digest, False
        proc = subprocess.run([lean, "-j", "2", str(relative), "-o", str(obj)],
                              cwd=directory, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if proc.returncode:
            raise SystemExit(f"{name}\n{proc.stdout}")
        if "declaration uses 'sorry'" in proc.stdout:
            raise SystemExit(f"Proof placeholder in {name}\n{proc.stdout}")
        return name, str((directory/relative).relative_to(ROOT)), fingerprint, digest, True
    done = set()
    compiled = 0
    active = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done) < len(graph):
            ready = sorted(n for n, deps in graph.items()
                           if n not in done and n not in active.values() and deps <= done)
            for n in ready[:args.jobs-len(active)]:
                active[pool.submit(compile_module, n)] = n
            if not active:
                raise SystemExit("Cyclic dependency")
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in completed:
                name, relfile, fingerprint, digest, rebuilt = task.result()
                compiled += int(rebuilt)
                build_keys[name] = digest
                fresh[tmp, name] = digest
                done.add(name)
                hashes[relfile] = fingerprint
                del active[task]
            if len(done) % 50 == 0:
                print(f"{len(done)}/{len(graph)} local modules checked.", flush=True)
    if prepare_target is not None:
        return
    audit_logs = []
    audits = (["AuditCore.lean", "AuditFull.lean", "AuditRelease.lean", "AuditSampler.lean", "AuditAdvances.lean"]
              if args.mathlib else ["AuditCore.lean"])
    for audit in ([focused_audit] if focused_audit else audits):
        proc = subprocess.run([lean, audit], cwd=ROOT, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        if proc.returncode:
            raise SystemExit(proc.returncode)
        audit_logs.append(proc.stdout)
        hashes[audit] = hashlib.sha256((ROOT/audit).read_bytes()).hexdigest()
    for filename, digest in hashes.items():
        if hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source changed during verification: {filename}")
    replay_logs = []
    if getattr(args, "replay_closure", False):
        replay_logs = kernel_replay_closure(lean, env, sorted(graph), tmp)
        hashes["KernelReplayClosure.lean"] = hashlib.sha256((ROOT / "KernelReplayClosure.lean").read_bytes()).hexdigest()
    elif args.replay:
        modules = sorted(n for n in graph if n in {"IntegerHeadline", "IntegerWorstCase", "ModularWorstCase", "WorstCaseBranches", "AllocatorComponents"} or n.startswith(("Analysis.", "Historical.", "PESSProof.")))
        replay_logs = kernel_replay(lean, env, modules, args.jobs)
        hashes["KernelReplay.lean"] = hashlib.sha256((ROOT / "KernelReplay.lean").read_bytes()).hexdigest()
    print(f"PASS · {len(done)} local modules checked, {compiled} compiled from source in this run.", flush=True)
    if args.report:
        args.report.write_text(json.dumps({
            "target": target, "lean": version, "mathlib": PIN if args.mathlib else None,
            "local_modules_compiled_from_source": compiled, "local_modules_checked": len(done),
            "axiom_audits": audit_logs,
            "kernel_replay": replay_logs, "sha256": dict(sorted(hashes.items()))
        }, indent=2, ensure_ascii=False) + "\n")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Pinned mathlib checkout with compiled dependencies; selects full proof")
    parser.add_argument("--jobs", type=int, default=4)
    endpoints = parser.add_mutually_exclusive_group()
    endpoints.add_argument("--main-results", action="store_true", help="Check all main theorems together, including the original-input resource bounds")
    endpoints.add_argument("--allocator-components", action="store_true", help="Verify the ordinary word arena, reached frame reservations and arena-backed decoder")
    endpoints.add_argument("--branches", action="store_true", help="Check the proved components of the other three worst-case bounds")
    endpoints.add_argument("--qracm-components", action="store_true", help="Verify the recovery, draw, and exponent components of the QRACM bound")
    endpoints.add_argument("--modular", action="store_true", help="Verify the modular ordinary-RAM 9/25 bound")
    endpoints.add_argument("--headline", action="store_true", help="Verify the checked components of the ordinary-RAM 281/1000 integer bound")
    endpoints.add_argument("--rational-rates", action="store_true", help="Verify the rational parameter exponents for ordinary PESS")
    endpoints.add_argument("--finite-abelian", action="store_true", help="Verify the finite abelian sampler, rounded coefficients and coordinate measurements")
    endpoints.add_argument("--finite-collision", action="store_true", help="Verify the finite abelian collision solver, measured searches and resource bounds")
    replay_modes = parser.add_mutually_exclusive_group()
    replay_modes.add_argument("--replay", action="store_true", help="Also replay local Analysis, Historical and PESSProof declarations in the Lean kernel")
    replay_modes.add_argument("--replay-closure", action="store_true", help="Replay the entire local dependency closure together, including vendored project modules")
    parser.add_argument("--report", type=Path)
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    if (options.main_results or options.headline or options.modular or options.branches or options.qracm_components
            or options.rational_rates or options.finite_abelian or options.allocator_components
            or options.finite_collision) and not options.mathlib:
        parser.error("The selected endpoint requires --mathlib")
    with tempfile.TemporaryDirectory(prefix="pess-lean-") as tmp:
        run(options, Path(tmp))
