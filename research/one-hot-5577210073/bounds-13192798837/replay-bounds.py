"""Rebuild the one-hot circuit proofs and replay the generated Lean modules."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path


def archive_sources(archive, manifest):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != manifest["bundle_sha256"]:
        raise ValueError("Source archive checksum differs from the manifest")
    names = manifest["modules"]
    with tarfile.open(archive) as tar:
        if tar.getnames() != [name + ".lean" for name in names]:
            raise ValueError("Source archive differs from the manifest")
        result = {}
        for name, member in zip(names, tar.getmembers()):
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or not member.isfile():
                raise ValueError(f"Invalid Lean source entry {member.name}")
            result[name] = tar.extractfile(member).read()
    return result


def sources(here, progress=False):
    manifest = json.loads((here / "bounds15-16.json").read_text())
    result = archive_sources(here / "bounds15-16-sources.tar.gz", manifest)
    for name in ("Certificate15", "Upper16"):
        if result[name] != (here / (name + ".lean")).read_bytes():
            raise ValueError(f"Published entry point differs from archive in {name}")
    for name in ("SharedSignal", "SharedHierarchy", "SharedLayers"):
        result[name] = (here / (name + ".lean")).read_bytes()
    if progress:
        extra = json.loads((here / "progress/progress.json").read_text())
        if extra["base_archive_sha256"] != manifest["bundle_sha256"]:
            raise ValueError("The progress proof requires a different base archive")
        supplement = archive_sources(here / "progress/progress-sources.tar.gz", extra)
        if result.keys() & supplement.keys():
            raise ValueError("The two source archives share a module")
        result.update(supplement)
        if result["VerifiedProgress"] != (here / "progress/VerifiedProgress.lean").read_bytes():
            raise ValueError("Progress entry point differs from archive")
        if dependency_order(result, ["VerifiedProgress"]) != extra["dependency_order"]:
            raise ValueError("The declared progress dependency order differs from the sources")
    return result


def dependency_order(files, roots):
    visited = set()
    order = []

    def visit(name):
        if name in visited:
            return
        visited.add(name)
        for dep in re.findall(rb"^import ([\w.]+)", files[name], re.MULTILINE):
            if dep.decode() in files:
                visit(dep.decode())
        order.append(name)

    for name in roots:
        visit(name)
    return order


def check_axioms(name, output):
    reports = re.findall(r"depends on axioms:\s*\[([^\]]+)\]", output)
    expected = {"Certificate15": 1, "Upper16": 1, "SharedSignal": 2, "SharedHierarchy": 1, "SharedLayers": 1,
                "VerifiedProgress": 3, "StrongFact1": 1}
    if name in expected and len(reports) + output.count("does not depend on any axioms") != expected[name]:
        raise ValueError(f"Missing axiom report for {name}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for row in reports:
        extra = {s.strip() for s in row.split(",")} - allowed
        if extra:
            raise ValueError(f"Unexpected axioms in {name}: {sorted(extra)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fleet", type=Path, help="pinned pequalnp-proofs checkout with its Lean dependencies")
    parser.add_argument("--module", choices=["Certificate15", "Upper16", "SharedSignal", "SharedHierarchy", "SharedLayers",
                                            "VerifiedProgress", "StrongFact1"],
                        action="append", help="compile and replay a selected root and all its local dependencies")
    args = parser.parse_args()
    fleet = args.fleet.resolve() / "lean"
    here = Path(__file__).resolve().parent
    roots = args.module or ["Certificate15", "Upper16", "SharedLayers"]
    files = sources(here, progress=any(m in {"VerifiedProgress", "StrongFact1"} for m in roots))
    order = dependency_order(files, roots)
    if not args.module and set(order) != set(files):
        raise ValueError("Archive contains an unreachable module")
    def lake(*args):
        return subprocess.check_output(["lake", "env", *args], cwd=fleet, text=True).strip()
    prefix = Path(lake("lean", "--print-prefix")) / "bin"
    paths = [str((fleet / p).resolve()) for p in lake("printenv", "LEAN_PATH").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="one-hot-bounds-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]))
        for name in order:
            source = work / (name + ".lean")
            source.write_bytes(files[name])
            print("Checking", name, flush=True)
            run = subprocess.run([prefix / "lean", "-j1", "-o", name + ".olean", source.name],
                                 cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            check_axioms(name, run.stdout)
            subprocess.run([prefix / "leanchecker", "-v", name], cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
