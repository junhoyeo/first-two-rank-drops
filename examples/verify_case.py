# SPDX-FileCopyrightText: 2026 Junho Yeo
# SPDX-License-Identifier: MIT
"""Reproduce the finite 6 x 6 check in Section 4 of the paper.

Run with Python 3.8 or newer; no third-party packages required.

Here b=2, q=3.  Write B=Z-8K for the corrected matrix. Theorem B proves
that if rank(Z) <= 4, the squared Frobenius error is at least 3/16.
On the quarter grid, equality requires exactly three errors of +/-1/4.
There are C(36,3) * 2^3 = 57,120 cases.  For each, the integer matrix
4B is congruent to 4Z modulo 32.  If 4Z has rank at most four, its
integer Smith normal form has at most four nonzero diagonal entries;
reducing the invertible row and column operations modulo 32 preserves
invertibility.  Thus the image modulo 32 can require at most four
generators.  The check below finds at least five in every case.

At 4/16 the witness consists of two copies of the opening block after
conjugation by diag(1,-1,1). Its corner -16 wraps to zero modulo 8.
Its upper-left 2 x 2
minor is one and the last row of each block depends on the first two.
This checks a finite example, not the general lower-bound proof.
"""
from itertools import combinations, product
from collections import Counter

def generators(a, modulus):
    """Number of nonzero Smith factors modulo a power of two.

    Find a unit pivot and clear its column and row by invertible operations.
    When the active block is even, halving it and the modulus preserves the
    image as an abelian group (rescale by 2 in the reverse direction).
    """
    count = 0
    while a and modulus > 1:
        pivot = next(((i,j) for i,row in enumerate(a)
                      for j,v in enumerate(row) if v % 2), None)
        if pivot is None:
            a = [[v // 2 for v in row] for row in a]
            modulus //= 2
            continue
        i,j = pivot
        row = a.pop(i)
        inv = pow(row[j], -1, modulus)
        a = [[(v - u[j] * inv * row[c]) % modulus
              for c,v in enumerate(u) if c != j] for u in a]
        count += 1
    return count

def case(errors):
    a = [[4 * (i == j) for j in range(6)] for i in range(6)]
    for pos,sign in errors:
        a[pos // 6][pos % 6] += sign
    return a

def main():
    seen = Counter()
    for positions in combinations(range(36), 3):
        for signs in product((-1,1), repeat=3):
            seen[generators(case(zip(positions,signs)),32)] += 1
    print('Three quarter-sized errors: generator count -> frequency:', dict(seen))
    if seen != {6: 36000, 5: 21120}:
        raise RuntimeError('Unexpected classification')
    # Two cycles on disjoint triples, each with two entries equal to 1/4.
    a = case([(1,1), (8,1), (22,1), (29,1)])
    if generators([r[:] for r in a],32) != 4:
        raise RuntimeError('Bad decoded witness')
    a[2][0] = a[5][3] = -64
    for i in (0,3):
        if a[i+2] != [-16*x+4*y for x,y in zip(a[i],a[i+1])]:
            raise RuntimeError('Bad raw witness')
    print('Four quarter-sized errors: verified the two rank-two blocks.')

if __name__ == '__main__':
    main()
