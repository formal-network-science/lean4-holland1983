"""Figures 4 and 5 and Section 4 of the paper, recomputed: M, the block densities, delta_M, the statistic
with the plug-in estimate of the leading-order variance of M minus its fitted mean, and the fit of the
stochastic blockmodel with reciprocity."""
import numpy as np
from scipy.optimize import brentq
from scipy.stats import chi2, norm

CHOICES = [[1, 2, 4, 14], [2, 4, 5], [1, 6, 7], [1, 2, 4], [1, 3, 5], [1, 6, 10], [2, 3, 4], [8, 9, 12],
           [7, 10, 15], [7, 8, 12], [7, 8, 11], [7, 9, 12], [7, 9, 13], [9, 11, 12], [1, 12, 17],
           [8, 14, 16, 17], [9, 15, 17], [9, 15, 16]]  # Figure 4, nodes numbered from 0
X = np.array([[int(j in c) for j in range(18)] for c in CHOICES])
BLOCK = np.array([0] * 7 + [1] * 7 + [2] * 4)
PAIRS = [(r, s) for r in range(3) for s in range(r, 3)]


def mutual(p, q, u):
    """The mutual probability m with margins p, q and odds ratio m n / (a a') = u."""
    if abs(u - 1) < 1e-13:
        return p * q
    lo, hi = max(0, p + q - 1), min(p, q)
    roots = np.roots([1 - u, 1 - p - q + u * (p + q), -u * p * q])
    return [z.real for z in roots if lo - 1e-12 <= z.real <= hi + 1e-12][0]


def xlog(y, a):
    return y * np.log(a) if y else 0.0


if __name__ == "__main__":
    pairs = np.array([[(BLOCK == r).sum() * ((BLOCK == s).sum() - (r == s)) for s in range(3)]
                      for r in range(3)])
    ties = np.array([[X[np.ix_(BLOCK == r, BLOCK == s)].sum() for s in range(3)] for r in range(3)])
    pi = ties / pairs
    dyads = {(r, s): pairs[r, s] / 2 if r == s else pairs[r, s] for r, s in PAIRS}
    M = (X * X.T).sum() // 2
    print("out-degrees", X.sum(1), "in-degrees", X.sum(0), "ties", X.sum(), "M", M)
    print("b_rs", pairs.tolist(), "X_++(r,s)", ties.tolist())
    print("densities", pi.round(4).tolist())
    mean = sum(n * pi[r, s] * pi[s, r] for (r, s), n in dyads.items())
    var = sum(n * pi[r, s] * pi[s, r] * (1 - pi[r, s] * pi[s, r]) for (r, s), n in dyads.items())
    adj = sum(n * pi[r, s] * (1 - pi[r, s]) * pi[s, r] * (1 - pi[s, r]) for (r, s), n in dyads.items())
    z, w = (M - mean) / var ** .5, (M - mean) / adj ** .5
    print(f"mean {mean:.4f} variance {var:.4f} delta_M {z:.4f}")
    print(f"leading-order variance of M minus its fitted mean, plug-in estimate {adj:.4f}",
          f"statistic {w:.4f} square {w * w:.4f}")
    print(f"tails: one-sided {norm.sf(z):.4f}, {norm.sf(w):.4f}, two-sided {2 * norm.sf(w):.4f}")
    u = brentq(lambda u: sum(n * mutual(pi[r, s], pi[s, r], u) for (r, s), n in dyads.items()) - M,
               1.0001, 100)
    llr = 0.0
    for (r, s), n in dyads.items():
        p, q, m = pi[r, s], pi[s, r], mutual(pi[r, s], pi[s, r], u)
        count = {(k, l): 0 for k in (0, 1) for l in (0, 1)}
        for i in np.where(BLOCK == r)[0]:
            for j in np.where(BLOCK == s)[0]:
                if i != j:
                    count[X[i, j], X[j, i]] += 1 / 2 if r == s else 1
        fitted = {(1, 1): m, (1, 0): p - m, (0, 1): q - m, (0, 0): 1 - p - q + m}
        for (k, l), y in count.items():
            indep = (p if k else 1 - p) * (q if l else 1 - q)
            llr += 2 * xlog(y, fitted[k, l] / indep if y else 1)
    print(f"SBR: rho {np.log(u):.4f} odds {u:.4f} likelihood ratio {llr:.4f} tail {chi2.sf(llr, 1):.4f}")
