#!/usr/bin/env python3
"""Check the geometric certificates in a temporary directory using the fleet's pinned environment."""
import argparse
import functools
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("fleet", type=Path, help="the pequalnp-proofs research checkout")
parser.add_argument("paper", type=Path, help="the openai/math checkout")
parser.add_argument("--libraries", type=Path, help="optional second Lean source root for the fleet libraries")
parser.add_argument("--fresh", action="store_true", help="also replay all imported declarations for each certificate")
parser.add_argument("--module", action="append", help="replay one named certificate module, repeatable")
args = parser.parse_args()
fleet = args.fleet.resolve() / "lean"
paper = args.paper.resolve() / "lean"
here = Path(__file__).resolve().parent
libraries = args.libraries.resolve() if args.libraries else fleet
certificates = {"DiagonalRestrictionPrices": 4, "GeometricCircuitCertificate": 1,
                "SpectralPrice5577210073": 2, "GeodesicMeanWidth": 4, "GeodesicCircuitCertificate": 1,
                "EuclideanMeanWidthCircuit": 3, "SubsetSumPrices": 5,
                "OneNotDiagonal": 1, "DiagonalRecognition": 2,
                "MatrixPrice": 2, "IntegerMatrixPrice": 2, "SixTableCertificates": 2,
                "DeskTable13192798837": 1, "MatrixNetworkWidth": 2, "FleetSixTableCatalog": 3,
                "MatrixCircuitRank": 2, "CatalogCircuitRank": 4,
                "IntegralRankSpecialization": 3, "ScalarEncodingRank": 8, "BooleanNetworkPrices": 4,
                "RectangleCoverPrices": 7, "RectangleColoring": 1, "RectangleCoverCertificate": 1,
                "RectangleCoverAtlas": 5, "RectangleNetworkWidth": 3,
                "RectanglePartitionPrice": 4, "SharpPartitionPrice": 3,
                "PartitionColoring": 1, "PartitionCertificate": 1, "PartitionAtlas": 5,
                "PartitionComparison": 3, "FleetRectangleRestrictions": 4, "PartitionNetworkWidth": 4,
                "SymmetricDesignPrice": 3, "PlaneFivePrice": 3,
                "TriangularSupportPrice": 2, "PlaneSupportMinimum": 5,
                "FieldExtensionPrice": 1, "PlaneCharacteristicFive": 2,
                "RankMatching": 1, "CoverOverlapMatching": 1, "PlaneCoverOverlap": 2}
local_modules = (set(certificates) | {f"SixTableData{i:02}" for i in range(16)} |
                 {f"RectangleCoverData{i:02}" for i in range(8)} |
                 {f"PartitionData{i:02}" for i in range(8)})
roots = args.module or list(certificates)
if set(roots) - certificates.keys():
    parser.error("unknown certificate module")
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

@functools.lru_cache(maxsize=None)
def source_text(name):
    if name != "OAI.Probability.Perceptron.Sphere.GaussianPolar":
        return source(name).read_text()
    recipe = json.loads((here / "polar-sources.json").read_text())
    ingredients = {}
    for filename, expected in recipe["sources"].items():
        data = (paper / filename).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit("Paper source does not match the pinned revision: " + filename)
        ingredients[filename] = data.decode().splitlines(keepends=True)
    assembled = "".join(chunk["text"] if "text" in chunk else
                        "".join(ingredients[chunk["source"]][chunk["first"] - 1:chunk["last"]])
                        for chunk in recipe["chunks"])
    if hashlib.sha256(assembled.encode()).hexdigest() != recipe["sha256"]:
        raise SystemExit("Gaussian polar-coordinate source assembly failed")
    return assembled

def visit(name, visited, order):
    if name in visited:
        return
    visited.add(name)
    for dependency in imports.findall(source_text(name)):
        if dependency.startswith(("OAI.", "PEqualNP.")) or dependency in local_modules:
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
        path.write_text(source_text(name))
        patches = {"OAI.LinearAlgebra.SpectralBooks.NatSpectralExponent": "lean-4.36.patch",
                   "OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensor": "complex-tensor-4.36.patch"}
        if name in patches:
            with (here / patches[name]).open("rb") as patch:
                subprocess.run(["git", "apply", "-p1", "-"], cwd=work, stdin=patch, check=True)
        print("Checking", name, flush=True)
        result = subprocess.run([prefix / "bin/lean", "-j1", "-o", relative.with_suffix(".olean"), relative],
                                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout or result.returncode)
        if name in roots:
            print(result.stdout, end="", flush=True)
            audited = axioms.findall(result.stdout)
            empty_reports = result.stdout.count("does not depend on any axioms")
            if len(audited) + empty_reports != certificates[name]:
                raise SystemExit("Missing axiom report for " + name)
            if any(set(a.strip() for a in row.split(",")) - allowed for row in audited):
                raise SystemExit("Unexpected axiom in " + name)
            subprocess.run([prefix / "bin/leanchecker", "-v", *(["--fresh"] if args.fresh else []), name], cwd=work, env=env, check=True)
