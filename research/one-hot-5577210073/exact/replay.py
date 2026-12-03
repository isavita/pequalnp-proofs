#!/usr/bin/env python3
"""Build the source archive and replay the exact size theorem against the fleet's pinned dependencies."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

arguments = argparse.ArgumentParser(description=__doc__)
arguments.add_argument("project", type=Path, help="pequalnp-proofs checkout with the pinned mathlib build")
arguments.add_argument("--jobs", type=int, default=1, help="maximum concurrent Lean compilations")
arguments.add_argument("--work", type=Path, help="keep build files here and resume a previous run")
arguments.add_argument("--fresh", action="store_true", help="also replay all imported declarations")
options = arguments.parse_args()
if options.jobs < 1:
    arguments.error("--jobs must be positive")
here = Path(__file__).resolve().parent
fleet = options.project.resolve() / "lean"
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

def lake(*command):
    return subprocess.check_output(["lake", "env", *command], cwd=fleet, text=True).strip()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def replay(work):
    with tarfile.open(here / "proof-sources.tar.gz", "r:gz") as archive:
        manifest_bytes = archive.extractfile("manifest.json").read()
        manifest = json.loads(manifest_bytes)
        build_id = digest(manifest_bytes)
        identity = work / ".source-manifest.sha256"
        if identity.exists():
            if identity.read_text().strip() != build_id:
                raise SystemExit("This work directory belongs to a different source archive")
        elif any(work.iterdir()):
            raise SystemExit("The selected work directory must initially be empty")
        identity.write_text(build_id + "\n")
        records = manifest["source_order"]
        by_name = {row["module"]: row for row in records}
        deps = {}
        for row in records:
            module = row["module"]
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", module):
                raise SystemExit("Invalid module name " + module)
            relative = Path(*module.split(".")).with_suffix(".lean")
            if str(relative) != row["path"]:
                raise SystemExit("Unexpected source path for " + module)
            data = archive.extractfile(row["path"]).read()
            if digest(data) != row["sha256"]:
                raise SystemExit("Source hash mismatch in " + row["path"])
            path = work / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.exists() or path.read_bytes() != data:
                path.write_bytes(data)
            names = re.findall(r"^(?:public\s+)?import\s+([\w.]+)", data.decode(), re.MULTILINE)
            deps[module] = {name for name in names if name in by_name}
    prefix = Path(lake("lean", "--print-prefix"))
    entries = [str((fleet / p).resolve()) for p in lake("printenv", "LEAN_PATH").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *entries]))
    ordered = [row["module"] for row in records]
    def check_module(name):
        src = Path(by_name[name]["path"])
        output = (work / src).with_suffix(".olean")
        stamp = output.with_suffix(".checked")
        if stamp.exists():
            stamp.unlink()
        log = output.with_suffix(".log")
        with log.open("w") as sink:
            result = subprocess.run([prefix / "bin/lean", "-j1", "-o", output, src],
                                    cwd=work, env=env, stdout=sink, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f"{name}\n{log.read_text()[-7000:]}")
        stamp.write_text(build_id + "\n")
        return name
    complete = set()
    for name in ordered:
        src = work / by_name[name]["path"]
        obj = src.with_suffix(".olean")
        if obj.exists() and obj.with_suffix(".checked").exists() and obj.stat().st_mtime_ns >= src.stat().st_mtime_ns and deps[name] <= complete:
            if all(obj.stat().st_mtime_ns >= (work / by_name[d]["path"]).with_suffix(".olean").stat().st_mtime_ns for d in deps[name]):
                complete.add(name)
    scheduled = set(complete)
    running = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=options.jobs) as pool:
        while len(complete) < len(ordered):
            for name in ordered:
                if len(running) >= options.jobs:
                    break
                if name not in scheduled and deps[name] <= complete:
                    running[pool.submit(check_module, name)] = name
                    scheduled.add(name)
            if not running:
                raise RuntimeError("No module is ready")
            for done in concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                del running[done]
                name = done.result()
                complete.add(name)
                print(f"{len(complete)}/{len(ordered)} {name}", flush=True)
    target = manifest["target"]
    log = (work / by_name[target]["path"]).with_suffix(".log").read_text()
    theorem = manifest["theorem"]
    audit = re.search("'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]+)\]", log)
    if not audit or set(a.strip() for a in audit[1].split(",")) - allowed_axioms:
        raise SystemExit("Unexpected final axiom report")
    print(audit[0], flush=True)
    subprocess.run([prefix / "bin/leanchecker", "-v", *(["--fresh"] if options.fresh else []), target],
                   cwd=work, env=env, check=True)

if options.work:
    directory = options.work.resolve()
    directory.mkdir(exist_ok=True, parents=True)
    replay(directory)
else:
    with tempfile.TemporaryDirectory(prefix="fleet-exact-circuit-") as temporary:
        replay(Path(temporary))
