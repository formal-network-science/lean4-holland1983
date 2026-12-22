"""The p1 distribution of Holland and Leinhardt fitted to Sampson's data by Newton's method. The column of
node 0 is zero, so its attractiveness is -infinity and the ties into node 0 have probability 0."""
import numpy as np
from sampson import X

G = 18


def features():
    """For each dyad, the statistics of its possible values: null, i to j, j to i, mutual."""
    out = []
    for i in range(G):
        for j in range(i + 1, G):
            f = np.zeros((4, 2 * G))
            f[[1, 3], i] += 1          # productivity of i
            f[[1, 3], G + j - 1] += 1  # attractiveness of j, 1 <= j
            f[[2, 3], j] += 1
            if i:
                f[[2, 3], G + i - 1] += 1
            f[3, -1] = 1               # reciprocity
            out.append((f if i else f[:2], X[i, j] + 2 * X[j, i]))
    return out


def fit(reciprocity):
    data, par = features(), np.zeros(2 * G)
    free = slice(None) if reciprocity else slice(None, -1)

    def loglik(t):
        return sum(f[x] @ t - np.log(np.exp(f @ t).sum()) for f, x in data)

    for _ in range(100):
        grad, hess = np.zeros(2 * G), np.zeros((2 * G, 2 * G))
        for f, x in data:
            p = np.exp(f @ par)
            p /= p.sum()
            grad += f[x] - p @ f
            hess += (f.T * p) @ f - np.outer(p @ f, p @ f)
        step = np.zeros(2 * G)
        step[free] = np.linalg.lstsq(hess[free, free], grad[free], rcond=1e-10)[0]
        size = 1.0
        while loglik(par + size * step) < loglik(par) - 1e-12:
            size /= 2
        par += size * step
        if abs(size * step).max() < 1e-12:
            break
    return par, loglik(par)


if __name__ == "__main__":
    par, top = fit(True)
    _, null = fit(False)
    print(f"p1: rho {par[-1]:.6f} odds {np.exp(par[-1]):.3f} likelihood ratio {2 * (top - null):.6f}")
