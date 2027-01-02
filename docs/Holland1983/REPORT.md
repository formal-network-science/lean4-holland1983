# Audit of the paper and the formalization

Paper: P. W. Holland, K. B. Laskey, S. Leinhardt, *Stochastic blockmodels: First steps*, Social
Networks 5 (1983) 109–137, <https://doi.org/10.1016/0378-8733(83)90021-7>. No TeX source, preprint
or erratum of the paper was found, so the audit was made against the pages of the published article.
Theorem, corollary, definition and equation numbers are the paper's. Its claims in running text are
named by the labels of [`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the paper but one is stated and proved: its definitions, theorems,
  corollaries and equations (1)–(54), the claims of its running text, the numbers of its Figures 1,
  4 and 5, and the fits to Sampson's data. Section 9 lists what is not a mathematical claim.
- One claim is false and is replaced: for fixed block densities, the statistic `δ_M` of Eq. (16) is
  not asymptotically standard normal (E2). The formalization proves that it is not, and that the
  statistic with a plug-in estimate of the leading-order variance of `M - M̄` in the denominator is.
- The results of other works that the paper uses are proved, in
  [`Holland1983/External/`](../../Holland1983/External) and
  [`Holland1983/Basic/`](../../Holland1983/Basic) (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Holland1983/Challenge.lean`](../../palomar/Holland1983/Challenge.lean), restates the main results in Mathlib's
  vocabulary, so that the statements can be read without the library, and the Solution proves them
  from the library. Comparator, which checks that the two state the same theorems and checks the
  proofs again with two kernels, accepts the Solution.
- The proofs follow the paper's arguments where it gives them. Section 7 lists where they differ.
  Most claims of the paper have no proof in it, and there the arguments are standard or the
  formalization's own.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E2: for fixed block densities `δ_M` is not asymptotically standard normal, since its denominator estimates the variance of `M` and not that of `M - M̄`; with a plug-in estimate of the leading-order variance of `M - M̄`, the paper's one-sided test rejects the blockmodel for Sampson's data at the 5 % level, narrowly |
| Gaps | E5: the estimates for Sampson's data are on the boundary of the parameters. E10: stochastic equivalence needs the independence of requirement 1 too. E13: why the entries of a product are not independent |
| Imprecise claims | E4: Figure 5 computes with rounded densities. E6: the estimate 3.14 of the `p₁` fit, quoted from another paper, is 3.15. E7: the likelihood equations have a closed form with one block. E11: the posterior probabilities of Section 5.2 do not separate blocks that the prior does not distinguish. E12: the prior of type L is concentrated on low values only for `b > 1` |
| Notation and wording | E1: the independence in Definition 5. E3: an index in Eqs. (42)–(45), and the diagonal in Eq. (42). E8: `θ_rs` for `θ_rr`. E9: `ρ ≠ 0` for `ρ = 0`. E14: typos |
| Missing hypotheses | the dependence of the entries of a product (Section 4) |
| Redundant hypotheses | the positivity assumed before Eq. (28) (Section 5) |
| Use of cited results | correct; the source for iterative proportional fitting applies the method to other models of the same class (Section 2) |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Structural equivalence | p. 112, compared with stochastic equivalence | Lorrain and White 1971, p. 63 | `External.LorrainWhite1971.StructurallyEquivalent` (definition) | none needed |
| The exponential family with independent dyads | p. 121, of which Eq. (28) is a special case | Holland and Leinhardt 1981, p. 36 | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) | the sum over the four values of each dyad |
| The `p₁` distribution | p. 123 (Eq. (37)) and Section 4 | Holland and Leinhardt 1981, Eq. (8) | [`External.HollandLeinhardt1981.p1Prob_eq_dyadProb`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L80) | regrouping of the exponent |
| `ρ > 0` makes a tie more likely when the reverse tie is present | p. 122 | Holland and Leinhardt 1981, p. 36 | [`External.HollandLeinhardt1981.rho_pos_iff`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L107) | the source's: `exp ρ` is the odds ratio |
| The expected number of mutual pairs given the out-degrees | Figure 1, 8.86 | Holland and Leinhardt 1981, Eq. (6) | [`External.HollandLeinhardt1981.expected_mutualPairs`](../../Holland1983/External/HollandLeinhardt1981/Moreno.lean#L124) | the count of the subsets of a given size that contain a given node |
| Iterative proportional fitting converges to the fitted table when the maximum likelihood estimates exist | p. 124 | Fienberg and Wasserman 1981 | [`External.FienbergWasserman1981.tendsto_iterate_cycle`](../../Holland1983/External/FienbergWasserman1981/ProportionalFitting.lean#L95) | that of Csiszár (1975, Theorem 3.2), for finite tables, [`ProportionalFitting.tendsto_of_logLinear`](../../Holland1983/Basic/Analysis/ProportionalFitting.lean#L159) |

The paper uses only the statements of these results.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Functions of independent variables are independent | Theorems 1 and 2 | Mathlib's `ProbabilityTheory.iIndepFun.comp` |
| A sum of independent Bernoulli variables is binomial | Eqs. (9), (13) | [`BernoulliSum.hasLaw_sum_toNat`](../../Holland1983/Basic/Probability/BernoulliSum.lean#L90) |
| In an exponential family the sufficient statistics equal their expectations at the maximum likelihood estimates | Section 3.2 | [`FiniteExpFamily.forall_prob_linearCombination_le_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean#L256) |
| The central limit theorem | p. 117 | [`ProbabilityTheory.tendstoInDistribution_sum_div_sqrt_of_bounded`](../../Holland1983/Basic/Probability/BoundedCentralLimit.lean#L183), for triangular arrays of bounded variables, by characteristic functions |
| The chi-square limit of the likelihood ratio | p. 126 | [`logLikelihoodRatio_tendsto`](../../Holland1983/LikelihoodRatio.lean#L1034), proved directly (Section 6) |
| The square of a standard normal variable is chi-square | p. 126 | [`ProbabilityTheory.gaussianReal_map_sq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/ChiSquared.lean#L150) |
| A polynomial with the full symmetric group as its Galois group is not solvable by radicals | p. 124, "cannot be solved in closed form" | [`Septic.not_mem_solvableByRad`](../../Holland1983/Basic/FieldTheory/Septic.lean#L306), from Mathlib's Abel–Ruffini theorem |
| Bayes' theorem | Section 5.2 | [`posterior_eq_cond`](../../Holland1983/Bayesian.lean#L546), from the definition of the conditional probability |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Lorrain and White, structural equivalence | p. 112 | correct with the source's definition, in which `a` and `b` are compared also on themselves |
| Holland and Leinhardt, the exponential family, `p₁`, `ρ > 0` | pp. 121–123 | correct |
| Holland and Leinhardt, the expected number of mutual pairs | p. 118 | correct: 8.859, printed 8.86 |
| Holland and Leinhardt, the fit to Sampson's data | p. 131 | correct. The source's estimate 3.14 is 3.15 to two decimals; the source compares 30.41 with the same chi-square distribution, as an approximation supported by simulations (E6) |
| Fienberg and Wasserman, proportional fitting "for models of this type" | p. 124 | correct for the method: the table, and the fit of the margins that are the sufficient statistics. The chapter carries it out for `p₁`, its special cases and its extension with differential reciprocity (pp. 164–167), and for the version of `p₁` for groups, with the six two-way margins (p. 183). Of the other special cases of its class for groups it says only that "some" can be fitted so (p. 183), and the paper's model is one of those whose fit it does not discuss: the margins `[34]`, `[123]` and `[124]` are the paper's, and the convergence for them is proved here. The authors' article of 1980, which the paper also cites, was not read |

The other citations give context: the history and uses of blockmodels, the data, and related
statistical models.

## 3. Errors and gaps in the paper

### E1. Definition 5: which dyad vectors are independent

Definition 5 (p. 119) asks that "the random vectors `D_ij` are statistically independent", where
`D_ij = (X_ij, X_ji)`. `D_ij` and `D_ji` determine each other, so they are not independent unless
they are constant. The definition means one vector for each pair of nodes without order, as Eq.
(28), a product over `i < j`, confirms. [`IsPairDependentBlockmodel`](../../palomar/Holland1983/Challenge.lean#L83) states this.

### E2. The statistic `δ_M` is not asymptotically standard normal, for fixed block densities

P. 117, after Eq. (16): "The asymptotic distribution of `δ_M` is standard normal when the number of
blocks is small and the number of nodes is large." The denominator of Eq. (16) estimates the
standard deviation of `M`. The numerator is `M - M̄`, and `M̄` is computed from the same data. The
two are positively correlated, the more so the denser the blocks, and the variance of the difference
is smaller. For a pair-block with `N` dyads and densities `p`, `q`, with estimates `p̂`, `q̂`,

`M - N p̂ q̂ = ∑ (X_ij - p)(X_ji - q) - N (p̂ - p)(q̂ - q)`,

where the first sum, the leading term, has variance `N p (1 - p) q (1 - q)` and the last term is
bounded in probability. This is the variance of the difference to leading order, not exactly: between
two different blocks the exact variance is `(N - 1) p (1 - p) q (1 - q)`, and for one block of two
nodes with density 1/2 it is 1/64, where the leading term has 1/16. The variance of `M` is
`N p q (1 - p q)`, which is larger by a factor that does not depend on `N`. For one block of density
`π` the statistic `δ_M` is asymptotically normal with variance `(1 - π) / (1 + π)`, not 1. This is
close to 1 for a sparse block and far from it for a dense one.

- [`deltaM_not_tendsto_gaussian`](../../Holland1983/ReciprocityStatistic.lean#L913): for a fixed number of blocks and densities in `(0, 1)`, `δ_M` does
  not converge in distribution to a standard normal variable, for any sequence of partitions.
- [`deltaM_tendsto_of_one_block`](../../Holland1983/ReciprocityStatistic.lean#L877): the limit for one block.
- [`adjustedDeltaM_tendsto`](../../Holland1983/ReciprocityStatistic.lean#L859): with the plug-in estimate
  `W = ∑ N_rs π̂_rs (1 - π̂_rs) π̂_sr (1 - π̂_sr)` of the leading-order variance in the denominator, the
  statistic `(M - M̄) / √W` is asymptotically standard normal.

A test that refers `δ_M` to the normal table rejects too rarely. The paper's test is one-sided
(p. 131): "a sufficiently large value of `δ_M` would lead us to reject the proposed blockmodel". For
Sampson's data, where `W = 3.043` estimates the leading-order variance of `M - M̄` and `V̄ = 8.760`
the variance of `M`:

| | `δ_M = (M - M̄) / √V̄` | `(M - M̄) / √W` |
| --- | --- | --- |
| value | 1.046 ([`sampson_deltaM`](../../Holland1983/Sampson.lean#L123)), printed 1.048 | 1.774 ([`sampson_adjustedDeltaM`](../../Holland1983/Sampson.lean#L185)) |
| normal probability of a larger value | 0.148, above 0.05 ([`gaussian_tail_deltaM`](../../Holland1983/Sampson.lean#L153)) | 0.038, below 0.05 ([`gaussian_tail_adjustedDeltaM`](../../Holland1983/Sampson.lean#L195)) |
| probability of a larger value in simulations of the fitted blockmodel | 0.025 | 0.026 |

The simulations ([`delta_simulation.py`](numerics/delta_simulation.py)) do not rest on the normal
limit or on the leading-order variance, and eighteen nodes may be too few for either. Neither does an
exact test: given the numbers of ties in the pair-blocks, all arrangements of the ties are equally
likely under the blockmodel, and `M ≥ 15` has probability 0.045
([`conditional_test.py`](numerics/conditional_test.py)). So the inference from `δ_M` that "rejection
of the blockmodel is not warranted" (p. 131) comes from estimating the variance of `M` in place of
that of `M - M̄`: with `(M - M̄) / √W` the paper's one-sided test rejects the blockmodel at the 5 %
level, narrowly. The two-sided test does not (0.076), nor does the paper's likelihood ratio 3.13
(0.077), which is close to the square 3.148 of `(M - M̄) / √W`, as the limit theorem says it should
be. The square of `δ_M` is 1.09.

The search of Section 10 found no publication that points this out. Wang and Wong (1987), who fit
other blockmodels to Sampson's data and compare their `ρ̂` with the paper's (p. 17), do not mention
`δ_M`. Brune, Flossdorf and Jentsch (2024) describe the same effect of estimated moments for
triangle counts. Holland and Leinhardt (1981, p. 41) divide by the standard deviation of `M` given
the out-degrees, which is the right one for their statistic.

### E3. Eqs. (42)–(45): an index, and the diagonal in Eq. (42)

The summands contain `X_rs` where `X_ij` is meant. The sums are over all `i ∈ B_r`, `j ∈ B_s`. In
Eq. (42) with `r = s` this includes `i = j`, where `X_ii = 0` by convention, so `Y(r, r, 0, 0)`
would count the `b_r` nodes as null pairs; in Eqs. (43)–(45) these terms vanish. The paper's numbers
are those of the pairs of distinct nodes: with the diagonal the fit would give `ρ̂ = 1.46` and the
likelihood ratio 7.32 ([`loglinear_fit.py`](numerics/loglinear_fit.py)). In the source of the table
the entries of a pair-block sum to `b_r (b_s - δ_rs)` (Fienberg and Wasserman 1981, p. 180).
[`pairTable`](../../palomar/Holland1983/Challenge.lean#L143) counts pairs of distinct nodes, as Eqs. (6)
and (7) do.

### E4. Figure 5 computes with rounded densities

The worksheet starts from the densities rounded to three decimals. [`figure5_worksheet`](../../Holland1983/Sampson.lean#L75) checks it
cell by cell from the printed values. From the exact densities, `M̄ = 250/21 = 11.905` (printed
11.8975), `V̄ = 8.760` (printed 8.7544) and `δ_M = 1.046` (printed 1.048). Nothing depends on the
difference.

### E5. The estimates for Sampson's data are on the boundary

There are no ties from the second block to the first: Figure 5 prints the density 0.000. The
solution of Eqs. (40) and (41) then has `m̂_21 = â_21 = 0`, which no finite parameters give
([`sampson_not_isMLE`](../../Holland1983/Sampson.lean#L231)): the likelihood approaches its supremum as `θ_21 → -∞`. The paper's numbers
are right in this sense. The reported `ρ̂ = 1.01` is the maximizer of the likelihood maximized over
`θ`, which is unique ([`sampson_fit`](../../Holland1983/Sampson.lean#L318)), and the likelihood ratio 3.13 is that of the suprema
([`sampson_llr`](../../Holland1983/Sampson.lean#L327)). The paper assumes positive probabilities before Eq. (28) and does not say that the
fit leaves this case.

### E6. The fit of the `p₁` distribution

P. 131 quotes `ρ̂ = 3.14` from Holland and Leinhardt (1981), and footnote 1 says that this value,
and not the 3.10 of another page of that paper, is correct. The likelihood maximized over the other
parameters is largest at `ρ̂ = 3.153`, to within 0.002 ([`sampson_p1_fit`](../../Holland1983/Sampson/P1.lean#L84)): the source's value is
slightly off, which changes nothing that follows. The odds, "about 23 times higher", and the
likelihood ratio 30.41 ([`sampson_p1_llr`](../../Holland1983/Sampson/P1.lean#L104)) are right. As the column of node 1 is zero, this fit too
has no maximum at finite parameters; the source gives the estimate `-∞` for that node (p. 47). Wang
and Wong (1987, p. 17) also print 3.14.

The paper calls 30.41 "much larger than the conventional significance levels of the chi-square
distribution on 1 degree of freedom". Its probability under that distribution is below `10⁻⁶`
([`chiSquared_tail_p1_llr`](../../Holland1983/Sampson/P1.lean#L125)). The paper gives no limit theorem for this reference: the number of
parameters of `p₁` grows with the number of nodes, and Holland and Leinhardt (1981, p. 41) say that
the standard theory does not apply. Fienberg and Wasserman (1981, p. 168) suggest that a theorem of
Haberman (1977, on log-linear models) does, while Haberman (1981, pp. 60–61) doubts the chi-square
limit. Holland and Leinhardt's simulations (pp. 41–42) find the approximation "adequate for crude
evaluations", and 30.41 is far beyond any usual level. The formalization states the comparison of
numbers and no limit theorem for `p₁`.

### E7. "Cannot be solved in closed form"

P. 124: the likelihood equations (40) and (41) "cannot be solved in closed form". With one block
they can: with `g` nodes, `m̂ = 2M / (g (g - 1))` and `â = (X_{++} - 2M) / (g (g - 1))`, and `ρ̂`,
`θ̂` follow from Eqs. (29) and (30) ([`closed_form_of_one_block`](../../Holland1983/ReciprocityEstimation.lean#L316)). With two blocks the claim holds in
a strong sense ([`no_closed_form`](../../Holland1983/ClosedForm.lean#L155)): for a digraph on two blocks of three nodes, `exp ρ̂` is a root of
an irreducible polynomial of degree 7 over `ℚ` whose Galois group is the full symmetric group, so it
cannot be expressed by field operations and roots. The degree is the one known for log-linear
models: `m` two-by-two tables with a common odds ratio have maximum likelihood degree `2^m - 1`
(Brysiewicz and Maraj 2023, [arXiv:2310.13064](https://arxiv.org/abs/2310.13064), Corollary 38), and
two blocks give three pair-blocks.

### E8. P. 123: which parameter is larger

"When cliques are present, `θ_rs` is larger than would be predicted by an additive model": the
parameter is `θ_rr`, of the pair-blocks within a group, as the sentence before it, on the ties
within cliques, requires. [`cliquing_larger`](../../Holland1983/Reciprocity.lean#L157) states it for `θ_rr`.

### E9. P. 131: the hypothesis tested

"The likelihood ratio statistic for testing `ρ ≠ 0` is 30.41", and again "for testing `ρ ≠ 0` is
only 3.13". The hypothesis tested is `ρ = 0`, and `ρ ≠ 0` is the alternative, as Section 3.3 has it.

### E10. P. 112: what stochastic equivalence follows from

"Requirement 2 of Definition 3 implies that nodes in the same nodeblock are stochastically
equivalent in the following sense." Requirement 2 is that the `X_ij` of a pair-block are identically
distributed. It does not suffice: [`requirement2_not_sufficient`](../../Holland1983/Model.lean#L455) gives a random digraph on three
nodes that satisfies it with one block and whose nodes 0 and 1 are not stochastically equivalent.
With requirement 1, the independence, the claim holds ([`sb_equivalent`](../../Holland1983/Model.lean#L197)).

### E11. The posterior probabilities of block membership, for a symmetric prior

P. 136: "If the blockmodel 'works' then these probabilities should be near zero or one. If the
blockmodel does not work then the posterior probabilities will be near their *a priori* values",
with a table of values near zero or one for two blocks and ten nodes. This needs a prior that
distinguishes the blocks. If `λ` and the pattern of the types L and U are unchanged by a permutation
of the blocks, the posterior probabilities of the permuted blocks are equal, for all data
([`posterior_symmetric`](../../Holland1983/Bayesian.lean#L640)). With two blocks, equal `λ_j`, one type on the diagonal and one off it, as
for two cliques, every posterior probability is `1/2`, its a priori value, however well the model
fits ([`posterior_eq_half`](../../Holland1983/Bayesian.lean#L683)). This is the label switching of mixture models. The paper's "dominance"
pattern (p. 135) has no such symmetry. The probability that two nodes are in the same block does not
have this defect for any prior.

### E12. The prior of type L

P. 135: the prior `K (1 - π)^(b - 1)` "is concentrated on low values of `π`", and `b` "controls the
degree of this concentration". This holds for `b > 1` ([`densityPrior_low_concentrated`](../../Holland1983/Bayesian.lean#L281)). For `b = 1`
the prior is uniform, and for `b < 1` it favors high values.

### E13. P. 133: why the entries of a product are not independent

"Both `(X(1) * X(2))_ij` and `(X(1) * X(2))_ij'` are more likely to be 1 when `X_ik(1) = 1`. Thus,
the two entries cannot be independent." The premise holds ([`product_more_likely`](../../Holland1983/BinaryProduct.lean#L180)), but the
conclusion does not follow from it: two events can both be more likely given a third one and be
independent. This happens for a pair-dependent blockmodel on four nodes in one block. Let the ties
of the first relation be independent with probability `p`, and let the second relation have exactly
one tie in each dyad, in either direction with probability `1/2`. Neither entry is 1 with
probability
`(1 - p)(1 - 3p/4)`, and each is 0 with probability `(1 - p/2)²`. The covariance is positive for
`p = 0.2` and negative for `p = 0.9`, so for some `p` between them (about 0.4746) the entries are
independent. The paper calls the argument a heuristic explanation and leaves the proof to the
reader. [`product_correlated`](../../Holland1983/BinaryProduct.lean#L303) proves the dependence under the conditions of Section 4, and
[`not_closed_under_product`](../../Holland1983/BinaryProduct.lean#L532) the paper's conclusion, that the product can fail to be a blockmodel.

### E14. Typos

- Definition 5 (p. 119): the partition is `{B_1, …, B_t}`, then `{B_1, …, B_L}`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 133, the entries `(X(1) * X(2))_ij` and `(X(1) * X(2))_ij'` "cannot be independent" | at least four nodes | in a stochastic blockmodel on three nodes the two entries are `X_ij'(1) X_j'j(2)` and `X_ij(1) X_jj'(2)`, functions of different independent ties | [`product_correlated`](../../Holland1983/BinaryProduct.lean#L303), [`not_closed_under_product`](../../Holland1983/BinaryProduct.lean#L532) |
| the same | ties of positive probability in both relations, and not certain in the first | with an empty relation the product is constant | [`product_correlated`](../../Holland1983/BinaryProduct.lean#L303) |
| the same, with reciprocation | the second relation has no tendency away from reciprocation | the example of E13 | [`product_correlated`](../../Holland1983/BinaryProduct.lean#L303) |

The paper calls its argument "a heuristic explanation" and claims only that the product "can fail to
be" a blockmodel; these are conditions under which the entries are proved to be dependent.

The other conditions that the paper leaves implicit are the domains of its formulas; Section 6 lists
how they are read.

## 5. Redundant hypotheses

| Where | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| p. 121, before Eq. (28) | `m_rs`, `a_rs`, `a_sr`, `n_rs` are positive: Eq. (28) holds without it, and only the logarithms of Eqs. (29)–(31) need it | [`equation28`](../../Holland1983/PairDependent.lean#L360) leaves it out |

## 6. How the formalization reads the paper

- **Nodes, blocks, arrays.** The nodes are a finite type `V`, linearly ordered where the paper
  writes `i < j`, and the blocks are the fibres of a map `b : V → K`. Blocks may be empty. An
  adjacency array is a function of pairs of nodes with zero diagonal ([`AdjArray`](../../palomar/Holland1983/Challenge.lean#L66)), with values in
  `Bool` for one relation and in `Fin m → Bool` for `m` relations. Definitions 3 and 5 and the
  results on them allow values in any measurable space.
- **The models.** A stochastic blockmodel is a random array on a probability space with the two
  properties of Definition 3 ([`IsStochasticBlockmodel`](../../palomar/Holland1983/Challenge.lean#L73)), and likewise for Definition 5. The paper
  speaks of the distribution; [`isStochasticBlockmodel_iff_map`](../../Holland1983/Model.lean#L117) says that the properties depend only
  on it, and [`exists_isStochasticBlockmodel`](../../Holland1983/Model.lean#L130) that every family of pair-distributions occurs.
  Definition 6 is a pair-dependent blockmodel with the probability function of Eq. (35)
  ([`IsReciprocalBlockmodel`](../../palomar/Holland1983/Challenge.lean#L202)); the first condition follows from the second
  ([`isPairDependentBlockmodel_of_sbrProb`](../../Holland1983/Reciprocity.lean#L255)).
- **Stochastic equivalence.** The probability of every event is unchanged when the two nodes are
  interchanged, in rows and columns ([`StochasticallyEquivalent`](../../palomar/Holland1983/Challenge.lean#L104)).
- **Maximum likelihood estimates.** Eq. (12) is the inequality of the likelihoods for all
  `π ∈ [0, 1]`; `π̂_rs = 0` for a pair-block without pairs. For the blockmodel with reciprocity
  [`IsMLE`](../../palomar/Holland1983/Challenge.lean#L208) is the maximum over all real `ρ`, `θ`. "The maximum likelihood estimate of the expected
  value of any function of `X`" (p. 116) is the value at `π̂`, which maximizes the likelihood
  induced on the values of the parameter function ([`mle_functional`](../../Holland1983/DensityEstimation.lean#L130)).
- **The likelihood ratio.** The statistic is twice the difference of the suprema of the
  log-likelihoods ([`logLikelihoodRatio`](../../palomar/Holland1983/Challenge.lean#L214)), which exists for all data. Eqs. (51)–(54), and the limit
  of iterative proportional fitting, are stated when maximum likelihood estimates exist
  ([`equation51`](../../Holland1983/LikelihoodRatio.lean#L626), [`ipfTable_tendsto`](../../Holland1983/LogLinear.lean#L267)). They exist with probability tending to 1 when the numbers of
  pairs of the nonempty pair-blocks tend to infinity ([`tendsto_prob_exists_isMLE`](../../Holland1983/LikelihoodRatio.lean#L1088)), and the fitting
  converges for all data ([`ipfTable_converges`](../../Holland1983/LogLinear.lean#L288)).
- **"The number of blocks is small and the number of nodes is large"** (p. 117; p. 126 says
  only "asymptotically"). The blocks `K`
  and their densities, in `(0, 1)`, are fixed and the number of nodes tends to infinity. The
  partition is any sequence of partitions, also with blocks that stay small or empty.
- **Closed form** (p. 124). Expression by field operations and roots from rational numbers (E7).
- **Figure 1.** The digraph is the printed matrix ([`figure1`](../../Holland1983/MorenoExample.lean#L31)). The null model that the paper
  ascribes to Moreno (p. 118) is the uniform distribution on the adjacency matrices with the given
  out-degrees.
- **Significance.** That a value "is less than the usual significance levels" (p. 131) is read as
  the probability of larger values under the reference distribution, compared with 0.05.
- **The binary product** (p. 133) has zero diagonal, by the convention of Definition 1.
- **The Bayesian model** (Section 5.2). The memberships, the densities and the ties are generated by
  independent variables, the ties by uniform variables `U_ij ≤ p_kl`
  ([`posterior_eq_cond_of_generated`](../../Holland1983/Bayesian.lean#L581)). That equal `λ_j` "keep their sizes similar" (p. 134) is the
  concentration of the fractions of the nodes in the blocks around `1/t`, by Chebyshev's inequality
  ([`blockSizes_similar`](../../Holland1983/Bayesian.lean#L171)).
- **Logarithms** are natural, `Real.log 0 = 0`, and division by zero is zero.

Corrections of statements: E2 (the denominator of `δ_M`), E3 (the index and the diagonal of
Eqs. (42)–(45)), E8 (`θ_rr`), and the hypotheses of Section 4.

## 7. Departures from the paper's proofs

The paper proves its Theorems 1 and 2, derives the corollaries and the equations, and gives reasons
for some of its other claims. The formal proofs follow these arguments, except here:

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| The limit law of p. 117 | asserted for `δ_M` | the statistic with the plug-in estimate of the leading-order variance of `M - M̄`, by the identity of E2 and the central limit theorem | the claim is false | E2 |
| p. 133, the dependence of two entries of a product | both entries are more likely to be 1 when `X_ik(1) = 1` | the event that neither entry has an intermediary factorizes over the intermediaries, `j'` for the first entry paired with `j` for the second, and each factor is at least the product of its two marginal probabilities, for some strictly | the paper's inference does not hold | E13 |

[`route_differences.tsv`](route_differences.tsv) records where a proof uses a result of the paper
that the paper's derivation does not name, or the converse, each with its reason.

Where the paper asserts a claim without proof, the arguments are:

- **The likelihood equations** (Section 3.2): the paper refers to the property of exponential
  families; the proof shows that the reciprocal of the likelihood is a sum of exponentials of linear
  functions, convex in the parameters, whose derivatives vanish where the observed and expected
  statistics agree.
- **The likelihood ratio** (p. 126): with `S = M - M̄` and `W` the plug-in estimate of E2, the
  statistic differs from `S² / W` by at most `|S|³ / W²` when `|S| ≤ W / 2` ([`abs_logLikelihoodRatio_sub_le`](../../Holland1983/LikelihoodRatio.lean#L723)).
  The upper bound is Gibbs' inequality for an explicit distribution of each dyad, and the lower
  bound is the likelihood at `ρ = S / W`. With E2 this gives the chi-square limit without the
  general theory of the likelihood ratio.
- **Iterative proportional fitting** (p. 124): the convergence of generalized iterative scaling
  (Darroch and Ratcliff 1972), of which it is the case with coefficients 0 and 1, proved in the library
  NetworkScience by the decrease of the relative entropy, as in Csiszár's theorem (Section 2).
- **The fit of the `p₁` distribution** (p. 131): the bounds for the likelihood are those of the
  formalization of Holland and Leinhardt (1981),
  [lean4-holland1981](https://github.com/formal-network-science/lean4-holland1981)
  ([`Holland1981.Certificate.IsNearMax.exists_log_lik_sub_le`](https://github.com/formal-network-science/lean4-holland1981/blob/58e3a937159aef8765a1477b443643801ff92f58/Holland1981/Sampson/Fit.lean#L165)).

## 8. What each result depends on

The audit ([`scripts/Audit.lean`](../../scripts/Audit.lean)) checks that every declaration of the library, of its
packages in this collection and of the Solution depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
[`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and prints the results from prior work that each result uses. Those that use one:

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| delta-normal | [`adjustedDeltaM_tendsto`](../../Holland1983/ReciprocityStatistic.lean#L859) | [`ProbabilityTheory.tendstoInDistribution_sum_div_sqrt_of_bounded`](../../Holland1983/Basic/Probability/BoundedCentralLimit.lean#L183) |
| delta-normal | [`deltaM_not_tendsto_gaussian`](../../Holland1983/ReciprocityStatistic.lean#L913) | [`ProbabilityTheory.tendstoInDistribution_sum_div_sqrt_of_bounded`](../../Holland1983/Basic/Probability/BoundedCentralLimit.lean#L183) |
| fig:1 | [`figure1_expected`](../../Holland1983/MorenoExample.lean#L49) | [`External.HollandLeinhardt1981.expected_mutualPairs`](../../Holland1983/External/HollandLeinhardt1981/Moreno.lean#L124) |
| rho-positive | [`rho_pos_iff`](../../Holland1983/PairDependent.lean#L521) | [`External.HollandLeinhardt1981.rho_pos_iff`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L107) |
| p1-special-case | [`p1_special_case`](../../Holland1983/Reciprocity.lean#L366) | [`External.HollandLeinhardt1981.p1Prob_eq_dyadProb`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L80) |
| mle-moment | [`isMLE_iff_moments`](../../Holland1983/ReciprocityEstimation.lean#L67) | [`FiniteExpFamily.forall_prob_linearCombination_le_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean#L256) |
| tie-probability | [`prob_tie`](../../Holland1983/ReciprocityEstimation.lean#L209) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| mutual-probability | [`prob_mutual`](../../Holland1983/ReciprocityEstimation.lean#L219) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| eq:38 | [`equation38`](../../Holland1983/ReciprocityEstimation.lean#L260) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| eq:39 | [`equation39`](../../Holland1983/ReciprocityEstimation.lean#L282) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| eq:40 | [`equation40_41`](../../Holland1983/ReciprocityEstimation.lean#L293) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97), [`FiniteExpFamily.forall_prob_linearCombination_le_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean#L256) |
| no-closed-form | [`no_closed_form`](../../Holland1983/ClosedForm.lean#L155) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97), [`FiniteExpFamily.forall_prob_linearCombination_le_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean#L256), [`Septic.not_mem_solvableByRad`](../../Holland1983/Basic/FieldTheory/Septic.lean#L306) |
| loglinear-fit | [`isMLE_iff_margins`](../../Holland1983/LogLinear.lean#L193) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97), [`FiniteExpFamily.forall_prob_linearCombination_le_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean#L256) |
| ipf | [`ipfTable_tendsto`](../../Holland1983/LogLinear.lean#L267) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97), [`External.FienbergWasserman1981.tendsto_iterate_cycle`](../../Holland1983/External/FienbergWasserman1981/ProportionalFitting.lean#L95), [`FiniteExpFamily.forall_prob_linearCombination_le_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean#L256) |
| sb-mle-rho0 | [`isMaxOn_sbrProb_zero_iff`](../../Holland1983/LikelihoodRatio.lean#L578) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| eq:51 | [`equation51`](../../Holland1983/LikelihoodRatio.lean#L626) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| llr-chisq | [`logLikelihoodRatio_tendsto`](../../Holland1983/LikelihoodRatio.lean#L1034) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97), [`ProbabilityTheory.tendstoInDistribution_sum_div_sqrt_of_bounded`](../../Holland1983/Basic/Probability/BoundedCentralLimit.lean#L183), [`ProbabilityTheory.gaussianReal_map_sq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/ChiSquared.lean#L150) |
| sbr-fit | [`sampson_fit`](../../Holland1983/Sampson.lean#L318) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| sbr-llr | [`sampson_llr`](../../Holland1983/Sampson.lean#L327) | [`External.HollandLeinhardt1981.dyadProb_eq_prod`](../../Holland1983/External/HollandLeinhardt1981/DyadFamily.lean#L97) |
| p1-fit | [`sampson_p1_fit`](../../Holland1983/Sampson/P1.lean#L84) | [`Holland1981.Certificate.IsNearMax.exists_log_lik_sub_le`](https://github.com/formal-network-science/lean4-holland1981/blob/58e3a937159aef8765a1477b443643801ff92f58/Holland1981/Sampson/Fit.lean#L165) |
| p1-llr | [`sampson_p1_llr`](../../Holland1983/Sampson/P1.lean#L104) | [`Holland1981.Certificate.IsNearMax.exists_log_lik_sub_le`](https://github.com/formal-network-science/lean4-holland1981/blob/58e3a937159aef8765a1477b443643801ff92f58/Holland1981/Sampson/Fit.lean#L165) |

All the others use none.

The route check ([`route_check.py`](../../scripts/route_check.py)) finds that every proof uses the
results that the paper's derivation cites, except the differences recorded, each with its reason, in
[`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- The discussion of the merits and uses of blockmodels, their history, and the interpretation of the
  results for social structure.
- The sociological reading of Sampson's data, and the choice of the partition by White, Boorman and
  Breiger, which is taken as given.
- Figures 2 and 3, the raw data. The analysis uses the matrix of Figure 4, which is formalized as
  printed.
- P. 118: that a stochastic blockmodel has "no tendencies toward reciprocation of ties,
  transitivity, or any other type of structure, except those which can be explained by the block
  memberships". Its precise content is the independence of the ties in Definition 3.
- P. 136: that the posterior probabilities are near zero or one when the blockmodel "works", and
  near their a priori values when it does not (E11).
- The suggestions of Section 5 with no precise statement: algebraic structures on several relations
  beyond the binary product, and computational strategies for the posterior distribution.
- A limit law for the likelihood ratio of the `p₁` fit (E6): the paper compares the value with the
  chi-square distribution and states no limit, and the search of Section 10 found no proof of one.

## 10. The paper in the literature

The search was made on 2026-12-21, in Crossref, OpenAlex, Semantic Scholar, arXiv, GitHub, the
Palomar registry, the Archive of Formal Proofs, the archive of the Lean Zulip and the web. Works
marked † are known here only from their abstract or catalogue record.

### Before the paper

- Lorrain and White (1971), [doi](https://doi.org/10.1080/0022250X.1971.9989788), define structural equivalence. White, Boorman and Breiger (1976) †
  introduce blockmodels, without randomness, and the partition of Sampson's monks that the paper
  uses.
- Holland and Leinhardt (1981), [doi](https://doi.org/10.1080/01621459.1981.10477598), give the
  exponential family with independent dyads and the `p₁` distribution, with its fit to Sampson's
  data. Their rejoinder to the discussion (pp. 62–65) already contains the stochastic blockmodel
  with given blocks for one relation, its exponential form, and the expected number of mutual pairs
  for Sampson's data, 11.90 against 15 observed, without a variance or a test. In the
  discussion Haberman (1981, pp. 60–61) doubts that the likelihood ratio for `ρ = 0` in `p₁` has a
  chi-square limit, and allows that the approximation may hold tolerably well; the authors expect it
  to be correct under some conditions on the other parameters (p. 64).
- Fienberg and Wasserman (1981), [doi](https://doi.org/10.2307/270741), represent the graph as a
  four-way contingency table. For given groups of nodes they state the log-linear model with a choice
  parameter and a reciprocity parameter for each pair of groups (p. 179, Eqs. (18) and (19)), which is
  the paper's Eq. (28) in its natural parameters, and name a constant reciprocity parameter as a
  special case (p. 182, Eq. (32)). They fit that case with additive choice parameters, as `p₁` for
  groups, by iterative proportional fitting; the paper leaves the choice parameters free. For their
  tests within `p₁`, that of `ρ = 0` among them, they see "incomplete evidence" of chi-square
  distributions: a theorem of Haberman (1977, on log-linear models),
  [doi](https://doi.org/10.1214/aos/1176344001) †, whose conditions the test of `ρ = 0` "appears to
  satisfy", and the simulations of Holland and Leinhardt (p. 168). Their article of 1980, on several
  relations, was not read. The
  [report of 1979](https://conservancy.umn.edu/server/api/core/bitstreams/2dd80721-c7f2-4963-829a-1575d25e50be/content)
  that preceded the chapter starts the algorithm from a table with 2 for the null and mutual pairs
  within a group (p. 42, Eq. (31)). This does not lead to the maximum likelihood estimates: within a
  group the table to be fitted counts the asymmetric pairs in both orders too, and the start makes the
  fitted odds ratios within groups four times those between groups. The chapter does not mention
  starting values; its fitted values (p. 187) agree, apart from two misprints for the relation of
  money, with the fit from a table of ones, from which the formalization starts too.
- Csiszár (1975), [doi](https://doi.org/10.1214/aop/1176996454) †, proves the convergence of cyclic
  I-projections.

The paper adds the definition of the stochastic blockmodel for several relations, stochastic
equivalence, the closure under aggregation, the statistic `δ_M`, the estimation and the test of the
blockmodel with one `ρ` and a free `θ_rs` for each pair-block, and the Bayesian model of unknown
blocks.

### Concurrent work

- Fienberg, Meyer and Wasserman (1985), [doi](https://doi.org/10.1080/01621459.1985.10477129), first
  issued as a report in 1980, give the same family in log-linear form for several relations, with a
  reciprocity parameter for each pair of blocks.

### Since the paper

- **Models with block and node parameters.** Wang and Wong (1987), [doi](https://doi.org/10.1080/01621459.1987.10478385), add block parameters to
  `p₁`, for blocks whose nodes need not be alike. For Sampson's data one block parameter reduces
  `ρ̂` from 3.14 to 1.52, which they compare with the paper's 1.01 (p. 17). They place the paper's
  model within the class of Fienberg and Wasserman (1981) on p. 10, and use the chi-square
  distribution for likelihood ratios only as a rough guideline, since the number of parameters grows
  (p. 13). Anderson, Wasserman and Faust (1992), [doi](https://doi.org/10.1016/0378-8733(92)90017-2), define stochastic blockmodels as the paper's
  pair-dependent ones, with independent dyads, and discuss the fit by the likelihood ratio; they do
  not mention `δ_M`.
- **Unknown blocks**, the paper's question of p. 134. Snijders and Nowicki (1997),
  [doi](https://doi.org/10.1007/s003579900004) †, treat two latent blocks, and Nowicki and Snijders (2001),
  [doi](https://doi.org/10.1198/016214501753208735) †, any number for directed relations. They note that
  the model is not identified, because the labels are arbitrary, and use functions that do not
  depend on the labels. This answers E11.
- **Asymptotic theory with unknown blocks.** Bickel, Choi, Chang and Zhang (2013),
  [arXiv:1207.0865](https://arxiv.org/abs/1207.0865) †, prove the normal limit of the estimates with latent
  labels. Choi, Wolfe and Airoldi (2012), [doi](https://doi.org/10.1093/biomet/asr053), let the number of
  blocks grow.
- **The posterior of the blocks.** For undirected graphs, van der Pas and van der Vaart (2018),
  [doi](https://doi.org/10.1214/17-BA1078), prove that the posterior mode is a consistent estimate of the blocks, and Geng,
  Bhattacharya and Pati (2019), [doi](https://doi.org/10.1080/01621459.2018.1458618), that the
  posterior concentrates on the true partition when the blocks have equal sizes and there are two
  densities, within and between blocks.
- **Tests of fit.** Lei (2016), [doi](https://doi.org/10.1214/15-aos1370) †, gives a spectral test. Karwa
  et al. (2024), [doi](https://doi.org/10.1093/jrsssb/qkad084), give exact conditional tests. Majumdar
  (2025), [arXiv:2507.14464](https://arxiv.org/abs/2507.14464), gives them for the directed mixed
  membership blockmodel, and finds that three latent blocks do not explain the reciprocity in
  Sampson's network (mean p-value 0.040), in the direction of E2.
- **Estimated moments.** Brune, Flossdorf and Jentsch (2024), [arXiv:2305.10380](https://arxiv.org/abs/2305.10380), show for homogeneous
  Erdős–Rényi graphs that the triangle count standardized by estimated moments is not asymptotically
  standard normal, and give the variance of its limit: the effect of E2 for another statistic. Pierce
  (1982), [doi](https://doi.org/10.1214/aos/1176345788) †, treats the substitution of estimates in general.
- **Reciprocity.** The one-block case of the blockmodel with reciprocity, "the Bernoulli model with
  reciprocity", is studied by Krivitsky and Kolaczyk (2015), [arXiv:1112.0840](https://arxiv.org/abs/1112.0840). Safdari, Contisciani
  and De Bacco (2021), [arXiv:2012.08215](https://arxiv.org/abs/2012.08215), combine communities and reciprocity in a model of directed
  networks, and cite the paper for the remark that blocks can explain reciprocity. Feng, Jin, Tian
  and Yan (2026), [arXiv:2601.01325](https://arxiv.org/abs/2601.01325), test `ρ` in the `p₁` distribution by counts of cycles, and call
  the chi-square limit of its likelihood ratio conjectured. McDonald, Smith and Forster (2007), [doi](https://doi.org/10.1016/j.socnet.2006.04.003)
  †, test reciprocity by comparing
  the number of mutual ties with its exact conditional distribution, by Markov chain Monte Carlo.

No erratum, comment or later work that corrects the paper was found, and no proof of the claim of
p. 133 that the paper leaves to the reader.

### Formalizations

No other formalization of the paper or of its models was found. The `p₁` distribution is formalized in
[lean4-holland1981](https://github.com/formal-network-science/lean4-holland1981), of this collection,
whose bounds for the likelihood the fit to Sampson's data uses (Section 7).
Related, and neither used nor consulted for the proofs:

- [pwelliott/all-of-statistics-lean](https://github.com/pwelliott/all-of-statistics-lean) proves, in Lean 4, the
  likelihood equations of log-linear models for multinomial samples and the chi-square limit of the
  deviance, for one positive table. The paper's dyads have a law for each pair-block, and its test
  compares two unsaturated models.
- [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/pull/736) has the chi-square limit of
  the likelihood ratio for simple hypotheses on one parameter.
- Other papers on stochastic blockmodels in this collection treat other models:
  [Karrer and Newman 2011](https://github.com/formal-network-science/lean4-karrer2011) undirected
  multigraphs with Poisson numbers of edges, and
  [Peixoto 2012](https://github.com/formal-network-science/lean4-peixoto2012) the numbers of graphs and
  multigraphs, directed or not, with given numbers of edges between blocks. Neither has a parameter of
  reciprocity.

## 11. What's next

### Open directions

- **Sequences of densities.** The limit theorems fix the block densities. For a fixed number of
  blocks and densities that vary with the number of nodes, the same proofs should give the limits of
  the adjusted statistic and of the likelihood ratio whenever the leading-order variance `w` of E2,
  at the true densities, tends to infinity: the central limit theorem used is for triangular arrays, a
  pair-block whose part of `w` stays bounded does not matter in the limit, and in the others the
  estimate of that part has ratio 1 to it in the limit. If moreover all densities tend to 0, `δ_M` itself should be asymptotically
  standard normal, since the variance of `M` and `w` have ratio 1 in the limit.
- **A growing number of blocks.** The errors `N (p̂ - p)(q̂ - q)` of E2 are independent across
  pair-blocks, with mean 0 off the diagonal, so their sum has the order of the number of blocks. The
  adjusted statistic should be asymptotically normal as long as this number is small compared with
  `√w`. Simulations ([`delta_simulation.py`](numerics/delta_simulation.py)) agree: with density 1/2 and 40 blocks of 20 nodes the
  mean and the variance are -0.03 and 1.00, and with 40 blocks of 3 nodes -0.26 and 1.11.
- **The posterior of functions that do not depend on the labels.** For the model of Section 5.2, the
  probability that two nodes are in the same block is not subject to E11. The concentration theorem
  of Geng, Bhattacharya and Pati (Section 10) is for undirected graphs with two densities. The same
  for directed graphs, with a density for each pair-block and the priors of types L and U, is a
  precise form of the paper's expectation.
- **Products of blockmodels.** The product of two relations is not a blockmodel for any partition
  ([`product_not_blockmodel`](../../Holland1983/BinaryProduct.lean#L475)). For fixed positive densities it tends to the relation that holds for
  all pairs, as the number of possible intermediaries grows. When the expected number of
  intermediaries of a pair stays bounded, a limit theorem for the product would say in which sense
  it is close to a blockmodel.

### Simpler proofs

- **Eq. (12).** The maximum of each marginal likelihood (11) follows from `a ≤ exp (a - 1)` applied
  to the ratios `π / π̂` and `(1 - π) / (1 - π̂)`, without derivatives (`trials_likelihood_lt`, used
  in [`equation11`](../../Holland1983/DensityEstimation.lean#L72)).
- **The chi-square limit** without the general theory of the likelihood ratio, by the bound of
  Section 7 (used in [`logLikelihoodRatio_tendsto`](../../Holland1983/LikelihoodRatio.lean#L1034)).
- **Rational bounds on maximized likelihoods.** For the `p₁` fit, rational parameters that satisfy the
  likelihood equations up to `10⁻¹⁵`, with the attractiveness of node 1 equal to `-∞`, bound the
  likelihood for all parameters at once: other parameters lose the relative entropies of the dyads, which
  grow at least linearly with the change of a parameter
  ([`Holland1981.Certificate.IsNearMax.exists_log_lik_sub_le`](https://github.com/formal-network-science/lean4-holland1981/blob/58e3a937159aef8765a1477b443643801ff92f58/Holland1981/Sampson/Fit.lean#L165), used in [`sampson_p1_fit`](../../Holland1983/Sampson/P1.lean#L84) and
  [`sampson_p1_llr`](../../Holland1983/Sampson/P1.lean#L104)).

### The formalization

- [`Holland1983/Basic/`](../../Holland1983/Basic) holds general results that Mathlib could take: the central limit theorem for
  bounded triangular arrays (`Probability/BoundedCentralLimit`), the convergence of iterative proportional
  fitting (`Analysis/ProportionalFitting`), and sums of independent Bernoulli variables
  (`Probability/BernoulliSum`). The library NetworkScience holds others: the likelihood equations of finite
  exponential families ([`NetworkScience.ForMathlib.Probability.FiniteExponentialFamily`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean)) and the convergence
  of generalized iterative scaling ([`NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Analysis/GeneralizedIterativeScaling.lean)).
- [`Holland1983/External/HollandLeinhardt1981/`](../../Holland1983/External/HollandLeinhardt1981) holds the exponential family with independent dyads
  and the `p₁` distribution for any finite linear order of nodes. The formalization of that paper,
  [lean4-holland1981](https://github.com/formal-network-science/lean4-holland1981), has them for the nodes
  `1, …, g`.
- The definitions of Section 2 are those of the directed stochastic blockmodel with given blocks for
  any type of relation. The collection's other papers on blockmodels use other models (Section 10), and
  a bridge between them and these definitions does not exist yet.
