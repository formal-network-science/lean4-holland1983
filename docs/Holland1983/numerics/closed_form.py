"""The likelihood equations (40), (41) for the digraph of `no_closed_form`: two blocks {0, 1, 2}, {3, 4, 5},
mutual dyads 01, 34, 03, 04, 13, 14 and the tie 3 to 5. exp(rho) is a root of the septic."""
import numpy as np
from scipy.optimize import brentq
from sampson import mutual

DYADS = [(3, 1 / 3, 1 / 3), (9, 4 / 9, 4 / 9), (3, 1 / 2, 1 / 2)]  # number, density, reverse density
SEPTIC = [1, -275, 17611, -245617, -2701624, -55268368, 630825216, -1416167424]

if __name__ == "__main__":
    u = brentq(lambda u: sum(n * mutual(p, q, u) for n, p, q in DYADS) - 6, 1.001, 1000)
    print(f"exp(rho) {u:.6f}")
    print("real roots of the septic:", sorted(z.real for z in np.roots(SEPTIC) if abs(z.imag) < 1e-6))
