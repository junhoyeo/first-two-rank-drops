# SPDX-FileCopyrightText: 2026 Junho Yeo
# SPDX-License-Identifier: MIT
"""Exact integer cost 4^b E_k(n;b,q)^2 via modular kernel frames.

Python 3.8+, standard library only. Run "python3 frame_cost.py n b q k"
for a cost, adding --witness to see the lift. With no parameters, run
small checks (including comparison with the companion small_dimension.py).
Exhaustive: there are binomial(N^k+n-k-1,n-k) frames, N=2^(b+q).

Write C=dI+A, d=2^b. A rank <= n-k lift C+NK has k integral kernel
vectors independent modulo 2 (take columns of a right Smith basis).
Permute coordinates so their first k rows form an odd-determinant minor.
Right multiplication by its inverse modulo N normalizes the frame X to
[I_k; T]. Simultaneous permutations of the other coordinates preserve
the cost, so only multisets of tail rows are needed. Conversely, for any
such X with CX=0 modulo N, subtracting CX from the first k columns of C
gives an integral lift killing X exactly. No invertibility of C is assumed.
"""
import argparse
from itertools import combinations_with_replacement, product
from math import isqrt
from typing import NamedTuple


class Witness(NamedTuple):
    cost: int
    frame: tuple  # X, with first k rows equal to I_k
    error: tuple  # A = d(B-I)
    raw: tuple    # dZ = dI+A+NK


def extend_minima(table, vectors, modulus, cap):
    """Extend a residue table by one coefficient for each new vector.

    After column j the key is the partial sum of a_l x_l modulo N.
    Later choices depend only on this residue. Costs add and never decrease.
    """
    for x in vectors:
        next_table = {}
        for residue, (cost, prefix) in table.items():
            bound = isqrt(cap - cost)
            for a in range(-bound, bound + 1):
                key = tuple((u + a * v) % modulus for u, v in zip(residue, x))
                new_cost = cost + a * a
                if key not in next_table or new_cost < next_table[key][0]:
                    next_table[key] = (new_cost, prefix + (a,))
        table = next_table
    return table


def lift(frame, error, d, modulus):
    """Return dZ and check its congruence and full k-column kernel."""
    k = len(frame[0])
    columns = tuple(zip(*frame))
    if any(frame[i][j] != (i == j) for i in range(k) for j in range(k)):
        raise ArithmeticError("kernel frame must begin with the identity")
    raw = []
    for i, row in enumerate(error):
        decoded = [a + d * (i == j) for j, a in enumerate(row)]
        correction = [sum(a * x for a, x in zip(decoded, col)) for col in columns]
        if any(c % modulus for c in correction):
            raise ArithmeticError("decoded matrix does not kill the frame modulo N")
        lifted = [a - correction[j] if j < k else a for j, a in enumerate(decoded)]
        if any(sum(a * x for a, x in zip(lifted, col)) for col in columns):
            raise ArithmeticError("lift does not kill the frame over the integers")
        raw.append(tuple(lifted))
    return tuple(raw)


def solve(n, b, q, k):
    """Return a minimizing witness for positive n,b,q and 1 <= k <= n."""
    if min(n, b, q, k) < 1 or k > n:
        raise ValueError("need positive n,b,q and 1 <= k <= n")
    d, modulus = 1 << b, 1 << (b + q)
    basis = tuple(tuple(int(i == j) for j in range(k)) for i in range(k))
    # The all-zero tail permits deletion of the first k diagonal entries.
    best = k * d * d
    best_frame = basis + ((0,) * k,) * (n - k)
    best_rows = tuple(tuple(-d if i == j and i < k else 0 for j in range(n))
                      for i in range(n))
    if n > k:
        # For any fixed frame, deleting entry (i,i) solves row i at cost d^2.
        # The first k columns of every row problem use the same basis.
        pivots = extend_minima({(0,) * k: (0, ())}, basis, modulus, d * d)
        vectors = product(range(modulus), repeat=k)
        tails = (((x,) for x in vectors) if n == k + 1
                 else combinations_with_replacement(vectors, n - k))
        for tail in tails:
            frame = basis + tail
            table = extend_minima(pivots, tail, modulus, d * d)
            rows = [table[tuple(-d * v % modulus for v in x)] for x in frame]
            cost = sum(score for score, _ in rows)
            if cost < best:
                best, best_frame = cost, frame
                best_rows = tuple(row for _, row in rows)
    raw = lift(best_frame, best_rows, d, modulus)
    if sum(a * a for row in best_rows for a in row) != best:
        raise ArithmeticError("wrong witness cost")
    return Witness(best, best_frame, best_rows, raw)


def frame_cost(n, b, q, k):
    return solve(n, b, q, k).cost


def rank_one_cost(n, b, q):
    """Independent check for k=n-1: enumerate rank-one outer products.

    Every integral matrix of rank at most one has the form u v^T with
    integral factors (choose a primitive generator of its row line).
    For fixed v, minimize each u_i independently using centered residues.
    """
    d, modulus = 1 << b, 1 << (b + q)

    def square(value):
        r = value % modulus
        return min(r, modulus - r) ** 2

    best = n * d * d
    for v in product(range(modulus), repeat=n):
        cost = sum(min(sum(square(a * x - d * (i == j)) for j, x in enumerate(v))
                       for a in range(modulus)) for i in range(n))
        best = min(best, cost)
    return best


def reproduce():
    from small_dimension import first_drop

    print("F = 4^b E_k^2. Each lift checked modulo N and over the integers.")
    print("n  b  q  k   F   independent check")
    cases = [(1, 1, 1, 1), (2, 1, 2, 1), (2, 2, 3, 1), (2, 3, 4, 1),
             (3, 1, 3, 1), (3, 2, 4, 1), (2, 1, 1, 2), (2, 2, 3, 2),
             (3, 1, 1, 2), (3, 1, 2, 2), (3, 2, 1, 2), (3, 2, 2, 2),
             (4, 1, 1, 2)]
    for n, b, q, k in cases:
        result = solve(n, b, q, k)
        if k == 1:
            expected, method = first_drop(n, b, q), "small_dimension.first_drop"
        elif k == n:
            expected, method = n * 4 ** b, "rank zero"
        elif k == n - 1:
            expected, method = rank_one_cost(n, b, q), "outer products"
        else:
            # Two disjoint 2x2 blocks attain two steps. Both pivot rows
            # need nonzero errors since -d e_i is nonzero modulo N.
            expected, method = 2, "two disjoint blocks and two pivot rows"
        if result.cost != expected:
            raise ArithmeticError((n, b, q, k, result.cost, expected))
        print(f"{n} {b:2} {q:2} {k:2} {result.cost:3}   {method}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=int, metavar="N_B_Q_K")
    parser.add_argument("--witness", action="store_true", help="print X, A and dZ")
    args = parser.parse_args()
    if not args.parameters and not args.witness:
        reproduce()
    elif (len(args.parameters) != 4 or min(args.parameters) < 1
          or args.parameters[3] > args.parameters[0]):
        parser.error("expected n b q k, all positive with k <= n")
    else:
        result = solve(*args.parameters)
        print(result.cost)
        if args.witness:
            print("X =", result.frame)
            print("A =", result.error)
            print("dZ =", result.raw)
