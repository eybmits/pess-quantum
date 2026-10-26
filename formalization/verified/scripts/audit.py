#!/usr/bin/env python3
"""Freshly build PESS and audit all PESS and vendored QuantumAlg declarations.

Run from any directory with the pinned `lake` available on PATH:
    python3 scripts/audit.py --jobs 3

The run removes only project-local generated PESS build products, disables
Lake artifact/system/download caches, then invokes Lean directly on every
project and vendor source in dependency order. Lake is used only to provide
the compiler environment; its build/replay machinery is never called.
External dependency build products are retained. Source changes during the
run are rejected. The mathematical scope of the formal statements must still
be read from the theorem statements and the accompanying documentation.
"""

from pathlib import Path
from datetime import datetime, timezone
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import heapq
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CACHE_SETTINGS = {
    "LAKE_ARTIFACT_CACHE": "false",
    "LAKE_CACHE_DIR": "",
    "LAKE_NO_CACHE": "true",
}


def without_comments(source):
    """Remove nested Lean block comments and line comments, retaining newlines."""
    out, depth, i = [], 0, 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if source[i] == "\n":
                out.append("\n")
            i += 1
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError("Unterminated block comment")
    return "".join(out)


def module_name(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def source_snapshot():
    """Include newly added modules as well as modifications to existing files."""
    paths = list((ROOT / "PESS").rglob("*.lean"))
    paths += list((ROOT / "QuantumAlg").rglob("*.lean"))
    paths += [ROOT / name for name in (
        "PESS.lean", "Audit.lean", "AuditEnvironment.lean", "lean-toolchain",
        "lakefile.toml", "lake-manifest.json", "scripts/audit.py")]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(paths) if p.is_file()}


def require_unchanged(before, stage):
    after = source_snapshot()
    changed = [name for name in sorted(before.keys() | after.keys())
               if before.get(name) != after.get(name)]
    if changed:
        raise RuntimeError(f"Sources changed during {stage}: {changed}")


def clean_project_artifacts():
    """Remove local PESS outputs, including archives that Lake can replay.

    Never traverse a generated-output symlink into a dependency or old project.
    QuantumAlg and .lake/packages are deliberately outside the cleanup scope.
    """
    build = ROOT / ".lake" / "build"
    targets = []
    for relative in ("lib/lean", "ir", "lib"):
        directory = build / relative
        if directory.exists() and not directory.resolve().is_relative_to(ROOT):
            raise RuntimeError(f"Build directory is outside this project: {directory}")
        if relative != "lib":
            targets.append(directory / "PESS")
        # Include optional module plugins and library outputs. Lake's mangled
        # module stems may include the package name and a platform lib prefix.
        for prefix in ("PESS.", "PESS_", "pess_PESS.", "pess_PESS_",
                       "libPESS.", "libPESS_", "libpess_PESS.", "libpess_PESS_"):
            targets += sorted(directory.glob(prefix + "*"))
    removed = []
    for path in dict.fromkeys(targets):
        if not path.exists() and not path.is_symlink():
            continue
        if not path.parent.resolve().is_relative_to(ROOT):
            raise RuntimeError(f"Refusing cleanup outside this project: {path}")
        removed.append(str(path.relative_to(ROOT)))
        if path.is_symlink() or path.is_file():
            path.unlink()
        else:
            shutil.rmtree(path)
    return removed


def run(command, log_path, *, echo=True):
    env = os.environ.copy()
    env.update(CACHE_SETTINGS)
    chunks = []
    with log_path.open("w") as log:
        process = subprocess.Popen(command, cwd=ROOT, env=env, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert process.stdout is not None
        for line in process.stdout:
            chunks.append(line)
            log.write(line)
            log.flush()
            if echo:
                print(line, end="", flush=True)
        code = process.wait()
    output = "".join(chunks)
    if code:
        raise RuntimeError(f"Command failed ({code}); see {log_path}: {command}")
    if re.search(r"declaration uses [\"‘’']?sorry|uses sorryAx", output, flags=re.I):
        raise RuntimeError(f"Proof-hole warning in {log_path.name}")
    return output


def imported_modules(source):
    """Read the ordinary Lean import headers used by this pinned project."""
    imports = set()
    for line in without_comments(source).splitlines():
        match = re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(.*?)\s*$", line)
        if not match:
            continue
        for name in match.group(1).split():
            if name == "all":
                continue
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", name):
                raise ValueError(f"Unsupported module import syntax: {line}")
            imports.add(name)
    return imports


def direct_build(sources, logs, record, before, jobs, lean_threads):
    """Compile each local module from source, never asking Lake to build it."""
    paths = {module_name(path): path for path in sources}
    paths["PESS"] = ROOT / "PESS.lean"
    dependencies, followers = {}, {name: set() for name in paths}
    for name, path in paths.items():
        imports = imported_modules(path.read_text())
        missing = {mod for mod in imports
                   if (mod == "PESS" or mod.startswith(("PESS.", "QuantumAlg.")))
                   and mod not in paths}
        if missing:
            raise ValueError(f"Missing local source imports in {name}: {sorted(missing)}")
        dependencies[name] = imports & paths.keys()
        for dep in dependencies[name]:
            followers[dep].add(name)
    outstanding = {name: len(deps) for name, deps in dependencies.items()}
    ready = [name for name, count in outstanding.items() if not count]
    heapq.heapify(ready)
    module_logs = logs / "modules"
    module_logs.mkdir(exist_ok=True)
    record.update({
        "build_mode": "direct Lean compilation in local import dependency order; no Lake build/replay",
        "direct_compile_workers": jobs,
        "lean_threads_per_worker": lean_threads,
        "local_import_dependencies": {name: sorted(deps) for name, deps in dependencies.items()},
        "compiled_modules": {},
    })

    def compile_module(name):
        path = paths[name]
        relative = str(path.relative_to(ROOT))
        if hashlib.sha256(path.read_bytes()).hexdigest() != before[relative]:
            raise RuntimeError(f"Source changed before compiling {name}")
        stem = Path(*name.split("."))
        output = ROOT / ".lake/build/lib/lean" / stem
        c_output = ROOT / ".lake/build/ir" / stem
        output.parent.mkdir(parents=True, exist_ok=True)
        c_output.parent.mkdir(parents=True, exist_ok=True)
        log = module_logs / (name + ".log")
        command = ["lake", "env", "lean", f"-j{lean_threads}", relative,
                   "-o", str(output.with_suffix(".olean").relative_to(ROOT)),
                   "-i", str(output.with_suffix(".ilean").relative_to(ROOT)),
                   "-c", str(c_output.with_suffix(".c").relative_to(ROOT))]
        started = time.monotonic()
        text = run(command, log, echo=False)
        if hashlib.sha256(path.read_bytes()).hexdigest() != before[relative]:
            raise RuntimeError(f"Source changed while compiling {name}")
        artifacts = [output.with_suffix(".olean"), output.with_suffix(".ilean"),
                     c_output.with_suffix(".c")]
        for artifact in artifacts:
            if not artifact.is_file():
                raise RuntimeError(f"Direct compiler did not emit {artifact}")
        return {"command": command, "seconds": round(time.monotonic() - started, 3),
                "source_sha256": before[relative],
                "olean_sha256": hashlib.sha256(output.with_suffix(".olean").read_bytes()).hexdigest(),
                "log": str(log.relative_to(ROOT))}, text

    outputs, completed, running = [], set(), {}
    with (logs / "build.log").open("w") as build_log, ThreadPoolExecutor(max_workers=jobs) as pool:
        def announce(message):
            print(message, flush=True)
            build_log.write(message + "\n")
            build_log.flush()

        announce(f"Direct source build: {len(paths)} modules; {jobs} workers; "
                 f"{lean_threads} Lean threads per worker; Lake build cache bypassed.")
        while ready or running:
            while ready and len(running) < jobs:
                name = heapq.heappop(ready)
                running[pool.submit(compile_module, name)] = name
            finished, _ = wait(running, timeout=30, return_when=FIRST_COMPLETED)
            if not finished:
                announce("Compiling: " + ", ".join(sorted(running.values())))
                continue
            for future in finished:
                name = running.pop(future)
                try:
                    metadata, text = future.result()
                except BaseException:
                    log = module_logs / (name + ".log")
                    if log.exists():
                        build_log.write(log.read_text())
                        build_log.flush()
                    announce(f"FAILED: {name}; see {log}")
                    for pending in running:
                        pending.cancel()
                    raise
                record["compiled_modules"][name] = metadata
                outputs.append(text)
                build_log.write(text)
                completed.add(name)
                announce(f"Compiled [{len(completed)}/{len(paths)}] {name} ({metadata['seconds']}s)")
                for follower in followers[name]:
                    outstanding[follower] -= 1
                    if outstanding[follower] == 0:
                        heapq.heappush(ready, follower)
        if len(completed) != len(paths):
            blocked = {name: sorted(dependencies[name] - completed)
                       for name in paths.keys() - completed}
            raise ValueError(f"Cyclic or unresolved local import dependencies: {blocked}")
    return "".join(outputs)


def audit(logs, record, jobs, lean_threads):
    proofs = sorted((ROOT / "PESS").rglob("*.lean"))
    vendor = sorted((ROOT / "QuantumAlg").rglob("*.lean"))
    all_sources = proofs + vendor
    source_counts, scanned_digests = {}, {}
    for path in all_sources:
        raw = path.read_bytes()
        source = without_comments(raw.decode())
        scanned_digests[str(path.relative_to(ROOT))] = hashlib.sha256(raw).hexdigest()
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
            raise ValueError(f"Unapproved proof shortcut or axiom declaration in {path}")
        source_counts[str(path.relative_to(ROOT))] = len(re.findall(
            r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected)\s+)*(?:theorem|lemma)\s+", source))
    modules = [module_name(path) for path in proofs]
    vendor_modules = [module_name(path) for path in vendor]
    (ROOT / "PESS.lean").write_text("module\n\n" + "\n".join("public import " + mod for mod in modules) + "\n")
    # Ordinary Lean 4.35 imports load only exported interfaces. Import every local
    # module with `all` so its .olean.private constants enter env.constants too.
    # The collector uses exported axiom data when present and traverses actual
    # private bodies otherwise; do not restrict the audit to isTheorem entries.
    audit_source = (ROOT / "AuditEnvironment.lean").read_text()
    if audit_source.count("\nimport PESS\n") != 1:
        raise ValueError("Expected one PESS import in AuditEnvironment.lean")
    audit_source = audit_source.replace("\nimport PESS\n", "\nimport PESS\n" +
        "".join("import all " + mod + "\n" for mod in modules + vendor_modules))
    (ROOT / "Audit.lean").write_text(audit_source)
    before = source_snapshot()
    proof_digests = {name: digest for name, digest in before.items()
                    if name.startswith(("PESS/", "QuantumAlg/"))}
    if proof_digests != scanned_digests:
        raise RuntimeError("Proof sources changed during the source scan/import generation")
    record.update({"source_snapshot": before, "lake_cache_settings": CACHE_SETTINGS})
    record["removed_project_build_paths"] = clean_project_artifacts()
    print(f"Freshly compiling {len(modules)} PESS modules and "
          f"{len(vendor_modules)} vendor modules directly from source.", flush=True)
    build_output = direct_build(all_sources, logs, record, before, jobs, lean_threads)
    require_unchanged(before, "the build")
    # PESS artifacts did not exist after cleanup, so each one must now have been
    # emitted by this build. Every vendor module was also directly recompiled.
    missing_artifacts = [mod for mod in ["PESS"] + modules + vendor_modules
                         if not (ROOT / ".lake/build/lib/lean" /
                                 Path(*mod.split("."))).with_suffix(".olean").is_file()]
    if missing_artifacts:
        raise RuntimeError(f"Missing compiled modules: {missing_artifacts}")
    build_warnings = [line for line in build_output.splitlines()
                      if re.search(r"\bwarning:", line, flags=re.I)]
    print("Checking transitive axioms for all imported project and vendor declarations.", flush=True)
    text = run(["lake", "env", "lean", "Audit.lean"], logs / "axioms.log", echo=False)
    require_unchanged(before, "the axiom audit")
    if re.search(r"\bwarning:", text, flags=re.I):
        raise RuntimeError("Warnings in axiom audit")
    checked, by_module = {}, {}
    for line in text.splitlines():
        if not line.startswith("AXIOM_AUDIT\t"):
            continue
        _, mod, name, raw = line.split("\t", 3)
        axioms = {s for s in raw.split(",") if s}
        if axioms - ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axioms for {name}: {axioms - ALLOWED_AXIOMS}")
        checked[name] = {"module": mod, "axioms": sorted(axioms)}
        by_module[mod] = by_module.get(mod, 0) + 1
    completed = re.findall(r"AXIOM_AUDIT_COMPLETE\t(\d+)", text)
    if len(completed) != 1 or int(completed[0]) != len(checked):
        raise ValueError("Incomplete or duplicate environment audit")
    imported = re.findall(r"^AXIOM_AUDIT_MODULE\t([^\n]+)$", text, flags=re.M)
    if len(imported) != len(set(imported)):
        raise ValueError("Duplicate imported-module audit markers")
    missing = (set(modules) | set(vendor_modules)) - set(imported)
    if missing:
        raise ValueError(f"Project or vendor modules absent from audit environment: {missing}")
    if not checked:
        raise ValueError("Environment audit did not inspect any declarations")
    files = [{"path": str(p.relative_to(ROOT)), "sha256": before[str(p.relative_to(ROOT))],
              "source_theorem_declarations": source_counts[str(p.relative_to(ROOT))]}
             for p in all_sources]
    record.update({
        "status": "PASS", "checked_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Every local PESS and vendored QuantumAlg module and all of their imported declarations, including private/generated definitions; theorem meaning and end-to-end scope are documented separately.",
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "project_module_count": len(proofs), "vendor_module_count": len(vendor),
        "source_project_theorem_count": sum(source_counts[str(p.relative_to(ROOT))] for p in proofs),
        "checked_declaration_count": len(checked), "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "unexpected_axioms": [], "build_warnings": build_warnings, "files": files,
        "source_digests_stable": True, "audited_modules": sorted(imported),
        "declaration_free_modules": sorted(set(imported) - set(by_module)),
        "declarations_by_module": by_module, "declaration_axioms": checked,
    })
    print(f"PASS: {len(checked)} imported declarations; {len(proofs)} project modules; no proof holes or nonstandard axiom dependencies; {len(build_warnings)} compiler warning summaries recorded.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3,
                        help="maximum concurrent direct compiler processes (default: 3)")
    parser.add_argument("--lean-threads", type=int, default=2,
                        help="Lean threads per compiler process (default: 2)")
    args = parser.parse_args()
    if args.jobs < 1 or args.lean_threads < 1:
        parser.error("worker and thread counts must be positive")
    logs = ROOT / "verification"
    logs.mkdir(exist_ok=True)
    record = {"status": "IN_PROGRESS", "started_utc": datetime.now(timezone.utc).isoformat()}
    report = logs / "audit.json"
    # An interrupted or failing run must not leave a previous PASS report current.
    report.write_text(json.dumps(record, indent=2) + "\n")
    try:
        audit(logs, record, args.jobs, args.lean_threads)
    except BaseException as exc:
        record.update({"status": "FAIL", "error": f"{type(exc).__name__}: {exc}",
                       "failed_utc": datetime.now(timezone.utc).isoformat()})
        raise
    finally:
        report.write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
