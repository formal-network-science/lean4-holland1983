"""Iterative proportional fitting of the table Y of Eqs. (42)-(45) for Sampson's data, with the margins
of Eqs. (46)-(48): the estimate of rho and the likelihood ratio, for the table of the pairs of distinct
nodes and for the table that Eq. (42) gives when the pairs i = j are counted as null pairs."""
import numpy as np

from sampson import BLOCK, X


def fit(diagonal):
    y = np.zeros((3, 3, 2, 2))
    for i in range(18):
        for j in range(18):
            if i != j or diagonal:
                y[BLOCK[i], BLOCK[j], X[i, j], X[j, i]] += 1
    t = np.ones_like(y)
    for _ in range(4000):
        for axes in ((0, 1), (3,), (2,)):
            seen, now = y.sum(axes, keepdims=True), t.sum(axes, keepdims=True)
            t = t * np.divide(seen, now, out=np.zeros_like(seen), where=now > 0)
    n = y.sum((2, 3), keepdims=True)
    independent = y.sum(3, keepdims=True) * y.sum(2, keepdims=True) / n
    seen = y > 0
    rho = np.log(t[0, 0, 1, 1] * t[0, 0, 0, 0] / (t[0, 0, 1, 0] * t[0, 0, 0, 1]))
    return rho, (y[seen] * np.log(t[seen] / independent[seen])).sum()


if __name__ == "__main__":
    for diagonal, name in ((False, "distinct nodes"), (True, "with the diagonal")):
        rho, ratio = fit(diagonal)
        print(f"{name}: rho {rho:.4f}, likelihood ratio {ratio:.4f}")
