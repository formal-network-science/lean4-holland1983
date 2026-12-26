# Holland, Laskey, Leinhardt 1983, in Lean

A Lean 4 formalization of Paul W. Holland, Kathryn Blackmond Laskey and Samuel Leinhardt (1983),
"Stochastic blockmodels: First steps", Social Networks 5, 109–137,
<https://doi.org/10.1016/0378-8733(83)90021-7>. It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper introduces the stochastic blockmodel: a random directed graph, with one or several
relations, whose ties are independent and whose tie probabilities depend only on the blocks of the
two nodes. It estimates the model for given blocks, extends it to dependence between `X_ij` and
`X_ji` with one parameter `ρ` of reciprocity, tests `ρ = 0`, and applies both models to Sampson's
data on the monks of a monastery.

Every mathematical claim of the paper is formalized and proved, the results of other works that it
uses included, except one that is false: for fixed block densities, the statistic `δ_M` by which the
paper tests for reciprocity is not asymptotically standard normal. The formalization proves this,
and the limit theorem for the statistic whose denominator is a plug-in estimate of the leading-order
variance of the number of mutual ties minus its fitted mean. The interpretation of the data and the
suggestions without precise content are not formalized
([`REPORT.md`](docs/Holland1983/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: stochastic blockmodels, stochastic equivalence, closure (Theorem 1, Corollaries 1 and 2) | proved |
| Section 2: one relation, Eqs. (4)–(15), the maximum likelihood estimates | proved |
| Section 2: `δ_M`, Eq. (16), and its limit law | the claim is false (E2): proved in corrected form |
| Section 3: pair-dependent blockmodels, closure (Theorem 2, Corollaries 3–5), Eqs. (17)–(22), Figure 1 | proved |
| Section 3.1: the parameters `ρ` and `θ`, the blockmodel with reciprocity, Eqs. (23)–(37) | proved |
| Section 3.2: the likelihood equations, no closed form, iterative proportional fitting, Eqs. (38)–(48) | proved; Eqs. (42)–(45) with a wrong index corrected (E3) |
| Section 3.3: the likelihood ratio and its chi-square limit, Eqs. (49)–(54) | proved |
| Section 4: the numbers for Sampson's data, Figures 4 and 5 | proved, with the estimates read as limits where none is finite (E5) |
| Section 5.1: the binary product of two relations | proved, under conditions that the paper leaves out (E13) |
| Section 5.2: the Bayesian model of unknown blocks | proved |

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Holland1983/Challenge.lean`](palomar/Holland1983/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| p. 112 ★ | [`sb_equivalent`](Holland1983/Model.lean#L197) | nodes in the same block of a stochastic blockmodel are stochastically equivalent |
| Theorems 1, 2 ★ | [`theorem1`](Holland1983/Closure.lean#L24), [`theorem2`](Holland1983/Closure.lean#L185) | a function applied to every `X_ij`, or to every dyad `(X_ij, X_ji)`, gives a blockmodel of the same kind with the same blocks |
| Eq. (8) ★ | [`equation8`](Holland1983/SingleRelation.lean#L179) | the likelihood `∏_rs π_rs^X_{++}(r, s) (1 - π_rs)^(b_rs - X_{++}(r, s))` |
| Eq. (12) ★ | [`equation12`](Holland1983/DensityEstimation.lean#L102) | the observed block densities maximize it |
| p. 117 ★ | [`deltaM_not_tendsto_gaussian`](Holland1983/ReciprocityStatistic.lean#L913) | `δ_M` is not asymptotically standard normal |
| p. 117 ★ | [`adjustedDeltaM_tendsto`](Holland1983/ReciprocityStatistic.lean#L859) | with a plug-in estimate of the leading-order variance of `M - M̄` in the denominator, it is |
| Definition 6 ★ | [`isPairDependentBlockmodel_of_sbrProb`](Holland1983/Reciprocity.lean#L255) | the probability function of Eq. (35) is that of a pair-dependent blockmodel |
| Eqs. (40), (41) ★ | [`equation40_41`](Holland1983/ReciprocityEstimation.lean#L293) | the maximum likelihood estimates are the solutions of the likelihood equations |
| p. 124 ★ | [`no_closed_form`](Holland1983/ClosedForm.lean#L155) | they cannot be expressed by field operations and roots |
| p. 124 ★ | [`ipfTable_tendsto`](Holland1983/LogLinear.lean#L267) | iterative proportional fitting converges to the fitted table when the maximum likelihood estimates exist |
| Eqs. (51)–(54) ★ | [`equation51`](Holland1983/LikelihoodRatio.lean#L626) | the likelihood ratio statistic for `ρ = 0` |
| p. 126 ★ | [`logLikelihoodRatio_tendsto`](Holland1983/LikelihoodRatio.lean#L1034) | under `ρ = 0` it is asymptotically chi-square with one degree of freedom |
| Figure 5, p. 131 ★ | [`sampson_summary`](Holland1983/Sampson.lean#L412) | for Sampson's data, `M = 15`, `δ_M` is 1.046, `ρ̂` is 1.01 and the likelihood ratio 3.13 |
| p. 133 ★ | [`not_closed_under_product`](Holland1983/BinaryProduct.lean#L532) | blockmodels are not closed under the binary product of two relations |
| p. 136 ★ | [`posterior_eq_cond_of_generated`](Holland1983/Bayesian.lean#L581) | the posterior probabilities of the block memberships, by Bayes' theorem |

The claims in running text are listed with their labels in
[`docs/Holland1983/paper_routes.tsv`](docs/Holland1983/paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E2 | For fixed block densities `δ_M = (M - M̄) / √V̄` is not asymptotically standard normal. It divides by an estimate of the standard deviation of `M`, but `M̄` is estimated from the same data, and `M - M̄` varies less. For one block of density `π` the limit has variance `(1 - π) / (1 + π)`. For Sampson's data the statistic with a plug-in estimate of the leading-order variance of `M - M̄` in the denominator is 1.77, where `δ_M` is 1.05, and with it the paper's one-sided test rejects the blockmodel at the 5 % level, narrowly |
| E5 | The estimates for Sampson's data are on the boundary of the parameters, since one pair-block has no ties. The reported `ρ̂` and likelihood ratio are right as those of the suprema |
| E7 | "Cannot be solved in closed form" holds in a strong sense with two blocks, and fails with one |
| E11 | The posterior probabilities of block membership are the same for blocks that the prior does not distinguish, whatever the data |

The full list is in [`REPORT.md`](docs/Holland1983/REPORT.md), Section 3. The proofs follow the
paper's arguments where it gives them, except as listed in
[`REPORT.md`](docs/Holland1983/REPORT.md), Section 7.

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends
  only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results from
  which the paper derives the claim; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Holland1983/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements, the proofs and the findings were checked against the published pages by AI agents
  independent of their writers. No person has reviewed the proofs.

## Palomar

The submission is in [`palomar/Holland1983/`](palomar/Holland1983):
[`Challenge.lean`](palomar/Holland1983/Challenge.lean),
[`Solution.lean`](palomar/Holland1983/Solution.lean),
[`comparator.json`](palomar/Holland1983/comparator.json) and
[`formalization.yaml`](palomar/Holland1983/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Holland1983/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The repository requires
[NetworkScience](https://github.com/formal-network-science/lean4-netsci), from which the proofs take
sums over dyads, finite exponential families, generalized iterative scaling, numbers of maps with given
fibres, and moments of the binomial and chi-square laws;
[lean4-holland1981](https://github.com/formal-network-science/lean4-holland1981), the formalization of
Holland and Leinhardt (1981), for the bounds of the likelihood of the `p₁` distribution for Sampson's
data; and `NetSciCommunityDetection`. The main results in the Challenge use no definition of theirs.

## Layout

| Path | Contents |
| --- | --- |
| [`Holland1983/`](Holland1983) | the paper's library: `Defs` (the definitions of the Challenge), `Model`, `Closure`, `SingleRelation`, `DensityEstimation`, `ReciprocityStatistic` (Section 2); `MorenoExample`, `PairDependent`, `Reciprocity`, `ReciprocityEstimation`, `ClosedForm`, `LogLinear`, `LikelihoodRatio` (Section 3); `Sampson` (Section 4); `BinaryProduct`, `Bayesian` (Section 5) |
| [`Holland1983/Basic/`](Holland1983/Basic) | general mathematics: a central limit theorem, iterative proportional fitting, Bernoulli sums, a septic polynomial that is not solvable by radicals |
| [`Holland1983/External/`](Holland1983/External) | the cited results: Lorrain and White 1971, Holland and Leinhardt 1981, Fienberg and Wasserman 1981 |
| [`palomar/Holland1983/`](palomar/Holland1983) | the Palomar submission |
| [`docs/Holland1983/`](docs/Holland1983) | the report, the credits, the routes, the numerical checks |
| [`scripts/`](scripts) | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature: [`REPORT.md`](docs/Holland1983/REPORT.md), Section 10.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Holland1983/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
