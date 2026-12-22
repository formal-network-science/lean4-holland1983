"""Iterative proportional fitting of the table Y of Eqs. (42)-(45) for Sampson's data, with the margins
of Eqs. (46)-(48): the log odds ratios of the fitted table within a block and between two blocks, both
equal to the estimate of rho when the algorithm starts from a table of ones, and the likelihood ratio.
The table is that of the pairs of distinct nodes, or the one that Eq. (42) gives when the pairs i = j are
counted as null pairs. The last fit starts from the table of Eq. (31) of Fienberg and Wasserman's report
of 1979, with 2 for null and mutual pairs within a block, and does not give the maximum likelihood
estimates."""
import numpy as np

from sampson import BLOCK, X


def fit(diagonal=False, start=1):
    y = np.zeros((3, 3, 2, 2))
    for i in range(18):
        for j in range(18):
            if i != j or diagonal:
                y[BLOCK[i], BLOCK[j], X[i, j], X[j, i]] += 1
    t = np.ones_like(y)
    for r in range(3):
        t[r, r, 0, 0] = t[r, r, 1, 1] = start
    for _ in range(4000):
        for axes in ((0, 1), (3,), (2,)):
            seen, now = y.sum(axes, keepdims=True), t.sum(axes, keepdims=True)
            t = t * np.divide(seen, now, out=np.zeros_like(seen), where=now > 0)
    n = y.sum((2, 3), keepdims=True)
    independent = y.sum(3, keepdims=True) * y.sum(2, keepdims=True) / n
    seen = y > 0
    within, between = (np.log(t[r, s, 1, 1] * t[r, s, 0, 0] / (t[r, s, 1, 0] * t[r, s, 0, 1]))
                       for r, s in ((0, 0), (0, 2)))
    return within, between, (y[seen] * np.log(t[seen] / independent[seen])).sum()


if __name__ == "__main__":
    for name, options in (("distinct nodes", {}), ("with the diagonal", {"diagonal": True}),
                          ("distinct nodes, from the table of 1979", {"start": 2})):
        within, between, ratio = fit(**options)
        print(f"{name}: log odds ratio {within:.4f} within a block, {between:.4f} between blocks, "
              f"likelihood ratio {ratio:.4f}")
