# Holland and Leinhardt 1981

P. W. Holland, S. Leinhardt, "An exponential family of probability distributions for directed
graphs", Journal of the American Statistical Association 76 (1981) 33–50,
<https://doi.org/10.1080/01621459.1981.10477598>.

| Module | Result | Place in the source | Use in the paper |
| --- | --- | --- | --- |
| `DyadFamily.lean` | the exponential family of directed graphs with independent dyads, as a product over the dyads (`dyadProb_eq_prod`) | p. 36, Eqs. (9)–(16) | p. 121: the pair-dependent stochastic blockmodel of one relation is a special case |
| `DyadFamily.lean` | the `p₁` distribution (`p1Prob`), the member with `ρ_ij = ρ` and `θ_ij = θ + α_i + β_j` (`p1Prob_eq_dyadProb`) | p. 36, Eq. (8); p. 37, Eqs. (19), (20) | p. 123 and Section 4 |
| `DyadFamily.lean` | `ρ_ij > 0` if and only if a tie is more likely when the reverse tie is present (`rho_pos_iff`) | p. 36, after Eq. (17) | p. 122 |
| `Moreno.lean` | the expected number of mutual pairs when each node chooses its `X_{i+}` others uniformly (`expected_mutualPairs`) | p. 35, Eq. (6) | Figure 1 |

The proofs are direct: sums over the four values of a dyad, and the count of the sets of a given size
that contain a given node.
