"""delta_M (Eq. (16)) and the adjusted statistic, with the plug-in estimate of the leading-order variance
of M minus its fitted mean in the denominator, in simulated stochastic blockmodels: their variances for
large blocks and for many blocks, and, for the blockmodel fitted to Sampson's data, how often they are at least as large as the values for the data."""
import numpy as np

from sampson import BLOCK, X

RNG = np.random.default_rng(1)


def statistics(sizes, density, reps):
    """The two statistics in `reps` simulated networks."""
    diff = var = adj = 0
    for r in range(len(sizes)):
        for s in range(r, len(sizes)):
            a, b = density[r][s], density[s][r]
            n = sizes[r] * (sizes[r] - 1) // 2 if r == s else sizes[r] * sizes[s]
            c = RNG.multinomial(n, [a * b, a * (1 - b), (1 - a) * b, (1 - a) * (1 - b)], size=reps)
            p, q = (c[:, 0] + c[:, 1]) / n, (c[:, 0] + c[:, 2]) / n
            if r == s:
                p = q = (p + q) / 2
            diff = diff + c[:, 0] - n * p * q
            var = var + n * p * q * (1 - p * q)
            adj = adj + n * p * q * (1 - p) * (1 - q)
    with np.errstate(divide="ignore", invalid="ignore"):
        return diff / var ** .5, diff / adj ** .5


def variances(sizes, density):
    delta, adjusted = statistics(sizes, density, 20000)
    name = sizes if len(sizes) < 5 else f"{len(sizes)} of {sizes[0]} nodes"
    print(f"blocks {name}: variance of delta_M {delta.var():.3f}, of the adjusted statistic",
          f"{adjusted.var():.3f} (mean {adjusted.mean():.3f})")


if __name__ == "__main__":
    variances([200], [[.5]])
    print("limit for one block of density 1/2:", (1 - .5) / (1 + .5))
    variances([400, 300], [[.3, .1], [.2, .4]])
    for size in (20, 3):
        variances([size] * 40, [[.5] * 40] * 40)
    sizes = [int((BLOCK == r).sum()) for r in range(3)]
    fitted = [[X[np.ix_(BLOCK == r, BLOCK == s)].sum() / (sizes[r] * (sizes[s] - (r == s)))
               for s in range(3)] for r in range(3)]
    delta, adjusted = statistics(sizes, fitted, 1000000)
    print(f"blockmodel fitted to Sampson's data {np.round(fitted, 3).tolist()}:")
    print(f"  variance of delta_M {delta.var():.3f}, adjusted {adjusted.var():.3f}")
    print(f"  delta_M >= 1.0458: {(delta >= 1.0458).mean():.4f}, >= 1.645: {(delta >= 1.645).mean():.5f}")
    print(f"  adjusted >= 1.7744: {(adjusted >= 1.7744).mean():.4f}, >= 1.645:",
          f"{(adjusted >= 1.645).mean():.4f}")
