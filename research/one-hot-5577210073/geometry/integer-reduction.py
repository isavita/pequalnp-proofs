"""Produce integer diagonal reductions for square Boolean tables."""
import argparse
import json
from pathlib import Path


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def multiply(left, right):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*right)]
            for row in left]


def add_row(matrix, dest, src, multiple):
    matrix[dest] = [a + multiple * b for a, b in zip(matrix[dest], matrix[src])]


def add_col(matrix, dest, src, multiple):
    for row in matrix:
        row[dest] += multiple * row[src]


def swap_rows(matrix, i, j):
    matrix[i], matrix[j] = matrix[j], matrix[i]


def swap_cols(matrix, i, j):
    for row in matrix:
        row[i], row[j] = row[j], row[i]


def reduce_table(size, bits):
    original = [[(bits >> (size * i + j)) & 1 for j in range(size)] for i in range(size)]
    matrix = [row[:] for row in original]
    left, right, undo_left, undo_right = (identity(size) for _ in range(4))

    def exchange_rows(i, j):
        swap_rows(matrix, i, j)
        swap_rows(left, i, j)
        swap_cols(undo_left, i, j)

    def exchange_cols(i, j):
        swap_cols(matrix, i, j)
        swap_cols(right, i, j)
        swap_rows(undo_right, i, j)

    def combine_rows(dest, source, multiple):
        add_row(matrix, dest, source, multiple)
        add_row(left, dest, source, multiple)
        add_col(undo_left, source, dest, -multiple)

    def combine_cols(dest, source, multiple):
        add_col(matrix, dest, source, multiple)
        add_col(right, dest, source, multiple)
        add_row(undo_right, source, dest, -multiple)

    for k in range(size):
        tail = range(k + 1, size)
        pivots = [(abs(matrix[i][j]), i, j) for i in range(k, size)
                  for j in range(k, size) if matrix[i][j]]
        if not pivots:
            break
        _, i, j = min(pivots)
        exchange_rows(k, i)
        exchange_cols(k, j)
        while True:
            for i in tail:
                if matrix[i][k]:
                    combine_rows(i, k, -(matrix[i][k] // matrix[k][k]))
                    if matrix[i][k]:
                        exchange_rows(k, i)
                    break
            else:
                for j in tail:
                    if matrix[k][j]:
                        combine_cols(j, k, -(matrix[k][j] // matrix[k][k]))
                        if matrix[k][j]:
                            exchange_cols(k, j)
                        break
                else:
                    bad = next((i for i in tail for j in tail
                                if matrix[i][j] % matrix[k][k]), None)
                    if bad is None:
                        break
                    combine_rows(k, bad, 1)
        if matrix[k][k] < 0:
            matrix[k] = [-x for x in matrix[k]]
            left[k] = [-x for x in left[k]]
            for row in undo_left:
                row[k] = -row[k]

    if any(matrix[i][j] for i in range(size) for j in range(size) if i != j):
        raise ValueError("The result is not diagonal")
    if multiply(multiply(left, original), right) != matrix:
        raise ValueError("The forward factorization failed")
    if multiply(multiply(undo_left, matrix), undo_right) != original:
        raise ValueError("The inverse factorization failed")
    diagonal = [matrix[i][i] for i in range(size)]
    return diagonal, left, right, undo_left, undo_right


def packed(values):
    result = 0
    for value in reversed(list(values)):
        digit = 2 * value if value >= 0 else -2 * value - 1
        if digit >= 256:
            raise ValueError("A coefficient exceeds the byte format")
        result = 256 * result + digit
    return result


def certificate(size, bits):
    diagonal, *matrices = reduce_table(size, bits)
    return [packed(diagonal), *[packed(v for row in m for v in row) for m in matrices]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    parser.add_argument("table", type=int, help="row-major truth table, least significant bit first")
    args = parser.parse_args()
    if args.size <= 0 or not 0 <= args.table < 1 << (args.size ** 2):
        parser.error("Table is outside the specified square format")
    print(json.dumps(dict(size=args.size, table=args.table,
                          positive=certificate(args.size, args.table),
                          negative=certificate(args.size, ((1 << args.size ** 2)-1) ^ args.table))))
