#!/usr/bin/env python3
"""Find a restriction between finite promised Boolean tables."""

import argparse
import json
from pathlib import Path


def word(value):
    if isinstance(value, str):
        value = int(value, 0)
    if type(value) is not int or value < 0:
        raise ValueError("Table words must be nonnegative integers or integer strings")
    return value


def table(obj):
    mask = word(obj["mask"])
    return mask, word(obj["target"]) & mask, [word(w) & mask for w in obj["wires"]]


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bit_count(value):
    return bin(value).count("1")


def sample(cells, mask, value):
    return sum(((value >> cells[i]) & 1) << i for i in bits(mask))


def projection(source, destination, max_nodes=None):
    sm, st, sw = source
    dm, dt, dw = destination
    positions = list(bits(dm))
    allowed = tuple(dict.fromkeys([*dw, 0, dm]))
    initial = tuple(st if dt >> i & 1 else sm ^ st for i in positions)
    order = sorted(range(len(sw)), key=lambda j: min(bit_count(sw[j]), bit_count(sm ^ sw[j])), reverse=True)
    selected = [0] * len(sw)
    visited = 0
    limited = False

    def search(depth, candidates):
        nonlocal visited, limited
        if any(mask == 0 for mask in candidates):
            return None
        if max_nodes is not None and visited >= max_nodes:
            limited = True
            return None
        visited += 1
        if depth == len(order):
            cells = [0] * dm.bit_length()
            for i, possible in zip(positions, candidates):
                cells[i] = (possible & -possible).bit_length() - 1
            return cells, selected.copy()

        wire = order[depth]
        choices = []
        for image in allowed:
            narrowed = tuple(possible & (sw[wire] if image >> i & 1 else sm ^ sw[wire])
                             for i, possible in zip(positions, candidates))
            if all(narrowed):
                # Try images leaving the most choice at the most constrained observation.
                score = min((bit_count(part) for part in narrowed), default=0)
                choices.append((score, image, narrowed))
        for _, image, narrowed in sorted(choices, key=lambda item: -item[0]):
            selected[wire] = image
            result = search(depth + 1, narrowed)
            if result is not None or limited:
                return result
        return None

    result = search(0, initial)
    if result is None:
        return {"status": "search_limit" if limited else "no_projection", "nodes": visited}
    cells, images = result
    if (sample(cells, dm, sm) != dm or sample(cells, dm, st) != dt
            or any(image not in allowed or sample(cells, dm, w) != image for w, image in zip(sw, images))):
        raise RuntimeError("Invalid projection witness")
    return {"status": "found", "cells": cells, "wire_images": [hex(w) for w in images], "nodes": visited}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--max-nodes", type=int)
    args = parser.parse_args()
    if args.max_nodes is not None and args.max_nodes < 0:
        parser.error("--max-nodes must be nonnegative")
    with args.problem.open() as handle:
        data = json.load(handle)
    print(json.dumps(projection(table(data["source"]), table(data["destination"]), args.max_nodes)))


if __name__ == "__main__":
    main()
