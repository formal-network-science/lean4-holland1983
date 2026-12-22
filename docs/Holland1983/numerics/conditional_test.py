"""The exact test of the stochastic blockmodel for Sampson's data: given the numbers of ties in the
pair-blocks, all arrangements of the ties are equally likely under the blockmodel, so the distribution
of the number M of mutual pairs has no unknown parameter."""
from fractions import Fraction
from math import comb

import numpy as np

from sampson import BLOCK, X


def within(n, k):
    """M for k ties at random on the 2 n ordered pairs of n dyads."""
    return {m: Fraction(comb(n, m) * comb(n - m, k - 2 * m) * 2 ** (k - 2 * m), comb(2 * n, k))
            for m in range(k // 2 + 1) if k - 2 * m <= n - m}


def between(n, k, l):
    """M for k ties one way and l ties the other way at random on n dyads."""
    return {m: Fraction(comb(k, m) * comb(n - k, l - m), comb(n, l)) for m in range(min(k, l) + 1)}


if __name__ == "__main__":
    sizes = [int((BLOCK == r).sum()) for r in range(3)]
    ties = [[int(X[np.ix_(BLOCK == r, BLOCK == s)].sum()) for s in range(3)] for r in range(3)]
    law = {0: Fraction(1)}
    for r in range(3):
        for s in range(r, 3):
            part = (within(sizes[r] * (sizes[r] - 1) // 2, ties[r][r]) if r == s
                    else between(sizes[r] * sizes[s], ties[r][s], ties[s][r]))
            assert sum(part.values()) == 1
            total = {}
            for k, a in law.items():
                for m, b in part.items():
                    total[k + m] = total.get(k + m, 0) + a * b
            law = total
    observed = int((X * X.T).sum()) // 2
    mean = sum(m * p for m, p in law.items())
    print(f"M = {observed}, given the ties of the pair-blocks: mean {float(mean):.3f},",
          f"variance {float(sum(m * m * p for m, p in law.items()) - mean ** 2):.3f}")
    print(f"probability of M >= {observed}: {float(sum(p for m, p in law.items() if m >= observed)):.4f}")
