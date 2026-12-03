#!/usr/bin/env python3
"""Check the geometric certificates in a temporary directory using the fleet's pinned environment."""
import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("fleet", type=Path, help="the pequalnp-proofs research checkout")
parser.add_argument("paper", type=Path, help="the openai/math checkout")
parser.add_argument("--libraries", type=Path, help="optional second Lean source root for the fleet libraries")
parser.add_argument("--fresh", action="store_true", help="also replay all imported declarations for each certificate")
args = parser.parse_args()
fleet = args.fleet.resolve() / "lean"
paper = args.paper.resolve() / "lean"
here = Path(__file__).resolve().parent
libraries = args.libraries.resolve() if args.libraries else fleet
certificates = {"DiagonalRestrictionPrices": 4, "GeometricCircuitCertificate": 1,
                "SpectralPrice5577210073": 2, "GeodesicMeanWidth": 4, "GeodesicCircuitCertificate": 1}
roots = list(certificates)
imports = re.compile(r"^(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)
axioms = re.compile(r"depends on axioms:\s*\[([^\]]+)\]")
allowed = {"propext", "Classical.choice", "Quot.sound"}

def lake_output(*command):
    return subprocess.check_output(["lake", "env", *command], cwd=fleet, text=True).strip()

def source(name):
    relative = Path(*name.split(".")).with_suffix(".lean")
    if name.startswith("OAI."):
        return paper / relative
    if name.startswith("PEqualNP."):
        local = libraries / relative
        return local if local.exists() else fleet / relative
    return here / relative

def visit(name, visited, order):
    if name in visited:
        return
    visited.add(name)
    for dependency in imports.findall(source(name).read_text()):
        if dependency.startswith(("OAI.", "PEqualNP.")) or dependency in roots:
            visit(dependency, visited, order)
    order.append(name)

prefix = Path(lake_output("lean", "--print-prefix"))
paths = [str((fleet / value).resolve()) for value in lake_output("printenv", "LEAN_PATH").split(os.pathsep) if value]
order = []
visited = set()
for module in roots:
    visit(module, visited, order)

with tempfile.TemporaryDirectory(prefix="fleet-tensor-price-") as directory:
    work = Path(directory)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]))
    for name in order:
        relative = Path(*name.split(".")).with_suffix(".lean")
        path = work / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source(name), path)
        if name == "OAI.LinearAlgebra.SpectralBooks.NatSpectralExponent":
            with (here / "lean-4.36.patch").open("rb") as patch:
                subprocess.run(["git", "apply", "-p1", "-"], cwd=work, stdin=patch, check=True)
        print("Checking", name, flush=True)
        result = subprocess.run([prefix / "bin/lean", "-j1", "-o", relative.with_suffix(".olean"), relative],
                                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout or result.returncode)
        if name in roots:
            print(result.stdout, end="", flush=True)
            audited = axioms.findall(result.stdout)
            if len(audited) != certificates[name]:
                raise SystemExit("Missing axiom report for " + name)
            if any(set(a.strip() for a in row.split(",")) - allowed for row in audited):
                raise SystemExit("Unexpected axiom in " + name)
            subprocess.run([prefix / "bin/leanchecker", "-v", *(["--fresh"] if args.fresh else []), name], cwd=work, env=env, check=True)
