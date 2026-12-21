# SPDX-FileCopyrightText: 2026 Junho Yeo
# SPDX-License-Identifier: MIT
"""Exact first rank drop on a dyadic grid. Python 3.8+, standard library only.

Run "python3 small_dimension.py" for cross-checks and a table, or pass n b q
to print F = 2^(2b) E_1(n;b,q)^2. All comparisons use integers. The
connected search is exhaustive and intended only for small parameters.
"""
import argparse
from itertools import combinations_with_replacement, product
from math import isqrt


def two_squares(value):
    """Test x^2 + y^2 = value, taking 0 <= x <= y."""
    if value < 0:
        return False
    for x in range(isqrt(value // 2) + 1):
        y2 = value - x * x
        if isqrt(y2) ** 2 == y2:
            return True
    return False


def trace_skew(b, q):
    """Return F in dimension two for q>b, using O(sqrt(d)) two-square tests."""
    if not 0 < b < q:
        raise ValueError("trace_skew requires 0 < b < q")
    d = 1 << b
    best = d * d
    if q > b + 1:
        return best  # even the least positive determinant is too large

    # det C = 2d^2. T and h are the trace and C_12 - C_21. The search
    # window |T - sqrt(8)d| < 4, h^2 < 20d follows from the explicit
    # upper bound F < 2(sqrt(2)-1)^2 d^2 + 7d. Transpose to take h >= 0.
    center = isqrt(8 * d * d)
    for trace in range(center - 3, center + 5):
        for h in range(isqrt(20 * d - 1) + 1):
            cost = (trace - d) ** 2 + h * h - 3 * d * d
            if cost >= best:
                break
            norm = trace * trace + h * h
            # The parity condition is equivalent to the existence of a
            # reconstruction with an odd entry, given a two-square pair.
            if norm % 8 and two_squares(norm - 8 * d * d):
                best = cost
    return best


def minor(matrix, i, j):
    return [row[:j] + row[j + 1:] for k, row in enumerate(matrix) if k != i]


def determinant(matrix):
    """Laplace expansion, adequate for the small orders enumerated here."""
    if not matrix:
        return 1
    return sum((-1) ** j * entry * determinant(minor(matrix, 0, j))
               for j, entry in enumerate(matrix[0]) if entry)


def admits_lift(matrix, modulus):
    """Test a nonsingular matrix using its determinant and cofactors."""
    multiple, rem = divmod(determinant(matrix), modulus)
    if rem:
        return False
    # Largest Smith factor = determinant divided by the gcd of cofactors.
    # Thus at least one cofactor must have v_2 <= v_2(multiple).
    cutoff = 2 * (multiple & -multiple)
    indices = range(len(matrix))
    return any(determinant(minor(matrix, i, j)) % cutoff
               for i in indices for j in indices)


def connected(matrix):
    """Edges correspond to nonzero entries in either off-diagonal direction."""
    seen = {0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in range(len(matrix)):
            if j not in seen and (matrix[i][j] or matrix[j][i]):
                seen.add(j)
                stack.append(j)
    return len(seen) == len(matrix)


def connected_search(n, b, q):
    """Exact F for n <= ceil(q/b), enumerating only connected blocks.

    Search the integer ball ||C-dI||^2 < best. At each diagonal use
    ||C||^(2s) >= s^s det(C)^2 >= s^s (dM)^2 to skip impossible blocks.
    """
    if min(n, b, q) < 1 or b * (n - 1) >= q:
        raise ValueError("connected_search requires positive n,b,q and n <= ceil(q/b)")
    d = 1 << b
    best = d * d
    if q > b * (best - 1):
        return best  # ceil(q/b) >= d^2, by the dimension-free lower bound
    modulus = 1 << (q + b)
    for size in range(2, n + 1):  # a single entry cannot improve on deletion
        minimum = size ** size * modulus ** 2
        diag_budget = best - size  # connectivity costs at least size - 1
        if diag_budget < 0:
            break
        trace_max = min(diag_budget, isqrt(size * diag_budget))
        if (size * d * d + 2 * d * trace_max + best - 1) ** size < minimum:
            continue
        indices = range(size)
        positions = [(i, j) for i in indices for j in indices if i != j]
        matrix = [[0] * size for _ in indices]

        def complete(index, budget, nonzero):
            """Fill the off-diagonal positions at exactly the remaining cost."""
            left = len(positions) - index
            if nonzero + min(left, budget) < size - 1:
                return False
            if left == 0:
                return budget == 0 and connected(matrix) and admits_lift(matrix, modulus)
            i, j = positions[index]
            bound = isqrt(budget)
            if left == 1:
                if bound * bound != budget:
                    return False
                values = (bound, -bound) if bound else (0,)
            else:
                values = range(-bound, bound + 1)
            for value in values:
                matrix[i][j] = value
                if complete(index + 1, budget - value * value, nonzero + (value != 0)):
                    return True
            return False

        # Sorting the diagonal only relabels coordinates simultaneously.
        limit = isqrt(diag_budget)
        diagonals = []
        for diag in combinations_with_replacement(range(-limit, limit + 1), size):
            cost = sum(x * x for x in diag)
            base = size * d * d + 2 * d * sum(diag)
            if cost <= diag_budget and (base + best - 1) ** size >= minimum:
                diagonals.append((diag, cost, base))
        # Search shells in increasing order, stopping at the first success.
        for total in range(size - 1, best):
            for diag, cost, base in diagonals:
                if cost + size - 1 > total or (base + total) ** size < minimum:
                    continue
                for i, value in enumerate(diag):
                    matrix[i][i] = d + value
                if complete(0, total - cost, 0):
                    best = total
                    break
            if best == total:
                break
    return best


def direct_search(n, b, q):
    """Small independent check: enumerate normalized modular kernel vectors.

    A primitive integer kernel vector has an odd coordinate. Scale that
    coordinate to one modulo dM and permute it first. Conversely any such
    residue vector v, lifted with first entry 1, gives a singular lift by
    subtracting (Cv) from column one. For fixed v the row costs separate.
    """
    d = 1 << b
    best = d * d
    modulus = 1 << (b + q)
    tails = []
    for row in product(range(1 - d, d), repeat=n - 1):
        cost = sum(x * x for x in row)
        if cost < best:
            tails.append((row, cost))
    for tail in product(range(modulus), repeat=n - 1):
        vector = (1,) + tail
        row_min = [best] * n
        for row, cost in tails:
            # The first entry of the error row is determined modulo dM.
            offset = sum(x * y for x, y in zip(row, tail))
            for i, v in enumerate(vector):
                rem = (d * v + offset) % modulus
                row_min[i] = min(row_min[i], cost + min(rem, modulus - rem) ** 2)
        best = min(best, sum(row_min))
    return best


def first_drop(n, b, q):
    """Return the integer cost F; ordinary squared error is F / 2^(2b)."""
    if min(n, b, q) < 1:
        raise ValueError("n, b and q must all be positive")
    t = (q + b - 1) // b
    if n > t:
        return min(t, 1 << (2 * b))
    if n == 2:
        return trace_skew(b, q)
    return connected_search(n, b, q)


def reproduce():
    print("F = d^2 E_1^2; d = 2^b. All tests use integer arithmetic.")
    print("n  b  q   F   independent checks")
    cases = [(1, 2, 1), (2, 1, 3), (3, 1, 3), (3, 2, 5)]
    cases += [(2, b, b + 1) for b in range(1, 6)]
    for n, b, q in cases:
        values = {"direct": direct_search(n, b, q),
                  "connected": connected_search(n, b, q)}
        if n == 2:
            values["trace/skew"] = trace_skew(b, q)
        if len(set(values.values())) != 1:
            raise ArithmeticError((n, b, q, values))
        print(f"{n} {b:2} {q:2} {values['direct']:3}   " + " = ".join(values))
    print("Trace/skew only, n=2, q=b+1, b=1,...,12:")
    print([trace_skew(b, b + 1) for b in range(1, 13)])
    print("The direct and connected searches are exhaustive; use only tiny n,b,q.")
    print("The sieve makes O(sqrt(d)) two-square tests, not O(sqrt(d)) total time.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=int, metavar="N_B_Q",
                        help="three positive integers: n b q (omit for checks)")
    args = parser.parse_args()
    if not args.parameters:
        reproduce()
    elif len(args.parameters) != 3 or min(args.parameters) < 1:
        parser.error("expected three positive integers: n b q")
    else:
        print(first_drop(*args.parameters))
