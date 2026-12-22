"""The variances of delta_M (Eq. (16)) and of the statistic with the variance of M minus its fitted mean,
in simulated stochastic blockmodels."""
import numpy as np

RNG = np.random.default_rng(1)


def run(sizes, density, reps=20000):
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
    print(f"blocks {sizes}: variance of delta_M {(diff / var ** .5).var():.3f},",
          f"with the variance of M minus its fitted mean {(diff / adj ** .5).var():.3f}")


if __name__ == "__main__":
    run([200], [[.5]])
    print("limit for one block of density 1/2:", (1 - .5) / (1 + .5))
    run([400, 300], [[.3, .1], [.2, .4]])
