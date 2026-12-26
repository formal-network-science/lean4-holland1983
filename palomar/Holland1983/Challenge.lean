module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistribIndep

/-! # Holland, Laskey, Leinhardt 1983: the statements of record

P. W. Holland, K. B. Laskey, S. Leinhardt, *Stochastic blockmodels: First steps*, Social Networks 5
(1983) 109–137, <https://doi.org/10.1016/0378-8733(83)90021-7>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Holland1983Challenge`. This module imports only Lean and Mathlib.

## Conventions

The nodes are a finite linearly ordered type `V` and the blocks are the fibres of a map `b : V → K`.
An adjacency array has zero diagonal. Logarithms are natural, with `Real.log 0 = 0`, and division by
zero is zero, so `π̂_rs = 0` for a pair-block without pairs. Theorems 1 and 2 allow the entries of
the arrays any measurable space of values, and take a measurable `f`; on the patterns of `m`
relations every `f` is measurable.

## Where the statements differ from the paper's

- Definition 5 asks that the dyad vectors `D_ij` be independent. As `D_ij` and `D_ji` determine each
  other, this can only mean one vector for each pair of nodes `i < j`.
- The paper says that `δ_M` of Eq. (16) is asymptotically standard normal. This is false
  (`deltaM_not_tendsto_gaussian`). It is true of the statistic whose denominator is a plug-in
  estimate of the leading-order variance of `M - M̄`, instead of an estimate of the variance of `M`
  (`adjustedDeltaM_tendsto`). The leading-order variance, `adjustedVariance`, is that of the leading
  term of `M - M̄`, and differs from the exact variance of `M - M̄` in a finite network.
- In Eqs. (42)–(45) the sums are over `i ≠ j`, and `X_rs` is `X_ij`.
- Sampson's data have no ties from the second block to the first, so the likelihood has no maximum
  at finite parameters: `ρ̂` maximizes the likelihood maximized over `θ` (`sampson_fit`). `δ_M` is
  1.046 for the exact densities, and the printed 1.048 comes from rounded ones.

## How the paper's words are read

- "The number of blocks is small and the number of nodes is large": the blocks `K` and their
  densities, in `(0, 1)`, are fixed, the number of nodes tends to infinity, and the partition is any
  sequence of partitions, with blocks that may stay small or empty.
- The statistic for `H₀` against `H_A` is twice a difference of suprema (`logLikelihoodRatio`),
  which exists for all data. Its expression by the maximum likelihood estimates (`equation51`) and
  the limit of iterative proportional fitting (`ipfTable_tendsto`) are stated when estimates exist.
- "Cannot be solved in closed form" (p. 124) is read as: not by field operations and roots.
- The binary product has zero diagonal, by the convention of Definition 1. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

variable {V K α Ω : Type*}

/-- **Definitions 1 and 2** (`holland1983:def:2`). An adjacency array on the nodes `V`: `x.1 i j` is
the pattern of ties from node `i` to node `j`, and by convention the pattern `x.1 i i` is zero. For
`m` relations a pattern is a vector `Fin m → Bool`, whose entry `k` says whether `i R(k) j`; for a
single relation a pattern is a `Bool`, and the array is the adjacency matrix of a digraph. -/
abbrev AdjArray (V α : Type*) [Bot α] : Type _ :=
  {x : V → V → α // ∀ i, x i i = ⊥}

/-- **Definition 3** (`holland1983:def:3`). The random adjacency array `X` is a stochastic
blockmodel with respect to the partition of the nodes into the blocks `B_r = {i | b i = r}`: the
patterns `X_ij`, `i ≠ j`, are independent, and `X_ij` and `X_i'j'` are identically distributed when
`i, i'` are in one block and `j, j'` are in one block. -/
structure IsStochasticBlockmodel [Bot α] [MeasurableSpace α] [MeasurableSpace Ω]
    (X : Ω → AdjArray V α) (b : V → K) (P : Measure Ω) : Prop where
  indep : iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) ω ↦ (X ω).1 e.1.1 e.1.2) P
  identDistrib : ∀ i j i' j', i ≠ j → i' ≠ j' → b i = b i' → b j = b j' →
    IdentDistrib (fun ω ↦ (X ω).1 i j) (fun ω ↦ (X ω).1 i' j') P P

/-- **Definition 5** (`holland1983:def:5`). The random adjacency array `X` is a pair-dependent
stochastic blockmodel (PSB) with respect to the blocks `B_r = {i | b i = r}`: the dyad vectors
`D_ij = (X_ij, X_ji)`, one for each pair of nodes `i < j`, are independent, and `D_ij` and `D_i'j'`
are identically distributed when `(i, j)` and `(i', j')` are in one pair-block. -/
structure IsPairDependentBlockmodel [LT V] [Bot α] [MeasurableSpace α] [MeasurableSpace Ω]
    (X : Ω → AdjArray V α) (b : V → K) (P : Measure Ω) : Prop where
  indep : iIndepFun (fun (e : {e : V × V // e.1 < e.2}) ω ↦
    ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) P
  identDistrib : ∀ i j i' j', i ≠ j → i' ≠ j' → b i = b i' → b j = b j' →
    IdentDistrib (fun ω ↦ ((X ω).1 i j, (X ω).1 j i))
      (fun ω ↦ ((X ω).1 i' j', (X ω).1 j' i')) P P

/-- The numbers `π r s` are block densities of the random adjacency matrix `X`, Eq. (4)
(`holland1983:eq:4`): `π r s` is the probability of a tie from `i` to `j` for all `i ∈ B_r` and
`j ∈ B_s`, `i ≠ j`. -/
def HasBlockDensities [MeasurableSpace Ω] (X : Ω → AdjArray V Bool) (b : V → K) (P : Measure Ω)
    (π : K → K → ℝ) : Prop :=
  ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = true} = π (b i) (b j)

/-- The array with the nodes interchanged by `σ`. -/
def relabel [Bot α] (σ : Equiv.Perm V) (x : AdjArray V α) : AdjArray V α :=
  ⟨fun i j ↦ x.1 (σ i) (σ j), fun i ↦ x.2 (σ i)⟩

/-- **Definition 4** (`holland1983:def:4`). The nodes `i` and `i'` are stochastically equivalent:
the probability of any event about `X` is unchanged by interchanging them. -/
def StochasticallyEquivalent [DecidableEq V] [Bot α] [MeasurableSpace α] [MeasurableSpace Ω]
    (X : Ω → AdjArray V α) (P : Measure Ω) (i i' : V) : Prop :=
  ∀ E : Set (AdjArray V α), MeasurableSet E →
    P {ω | relabel (Equiv.swap i i') (X ω) ∈ E} = P {ω | X ω ∈ E}

section Counts

variable [Fintype V] [DecidableEq K]

/-- `B_r`, the nodes of block `r`. -/
def block (b : V → K) (r : K) : Finset V := {i | b i = r}

/-- `b_rs`, the number of (ordered) pairs of distinct nodes in the pair-block `B_r × B_s`, Eq. (6)
(`holland1983:eq:6`). -/
def numPairs (b : V → K) (r s : K) : ℕ :=
  if r = s then #(block b r) * (#(block b r) - 1) else #(block b r) * #(block b s)

/-- The number of dyads (pairs of distinct nodes without order) with a node in `B_r` and one in
`B_s`: `b_rr / 2` if `r = s`, and `b_rs` otherwise. -/
noncomputable def numDyads (b : V → K) (r s : K) : ℝ :=
  if r = s then (numPairs b r s : ℝ) / 2 else numPairs b r s

/-- `X_{++}(r, s)`, the number of ties from the nodes of `B_r` to those of `B_s`, Eq. (7)
(`holland1983:eq:7`). -/
def ties [DecidableEq V] (b : V → K) (x : AdjArray V Bool) (r s : K) : ℕ :=
  ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, (x.1 i j).toNat

/-- `M(r, s)`, the number of mutual dyads in the pair-block `B_r × B_s`, Eq. (13)
(`holland1983:eq:13`). -/
def mutuals [LinearOrder V] (b : V → K) (x : AdjArray V Bool) (r s : K) : ℕ :=
  if r = s then ∑ i ∈ block b r, ∑ j ∈ block b s with i < j, (x.1 i j).toNat * (x.1 j i).toNat
  else ∑ i ∈ block b r, ∑ j ∈ block b s, (x.1 i j).toNat * (x.1 j i).toNat

/-- `π̂_rs = X_{++}(r, s) / b_rs`, the observed block densities, Eq. (12) (`holland1983:eq:12`). -/
noncomputable def densityHat [DecidableEq V] (b : V → K) (x : AdjArray V Bool) (r s : K) : ℝ :=
  ties b x r s / numPairs b r s

/-- `Y(r, s, k, l)`, Eqs. (42)–(45) (`holland1983:eq:42`): the number of pairs of distinct nodes
`i ∈ B_r`, `j ∈ B_s` with `X_ij = k` and `X_ji = l`. -/
def pairTable [DecidableEq V] (b : V → K) (x : AdjArray V Bool) (r s : K) (k l : Bool) : ℕ :=
  ∑ i ∈ block b r, #{j ∈ block b s | j ≠ i ∧ x.1 i j = k ∧ x.1 j i = l}

end Counts

section Statistics

variable [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- `M`, the number of mutual dyads, Eq. (36) (`holland1983:eq:36`). -/
def numMutuals (b : V → K) (x : AdjArray V Bool) : ℕ :=
  ∑ r, ∑ s with r ≤ s, mutuals b x r s

/-- The likelihood of the block densities `π`, Eqs. (8) and (10) (`holland1983:eq:10`). -/
noncomputable def likelihood (b : V → K) (x : AdjArray V Bool) (π : K → K → ℝ) : ℝ :=
  ∏ r, ∏ s, π r s ^ ties b x r s * (1 - π r s) ^ (numPairs b r s - ties b x r s)

/-- The mean of `M(r, s)` in the stochastic blockmodel with block densities `π`, Eq. (14)
(`holland1983:eq:14`). -/
noncomputable def meanMutuals (b : V → K) (π : K → K → ℝ) (r s : K) : ℝ :=
  if r = s then 1 / 2 * numPairs b r r * π r r ^ 2 else numPairs b r s * π r s * π s r

/-- The variance of `M(r, s)` in the stochastic blockmodel with block densities `π`, Eq. (15)
(`holland1983:eq:15`). -/
noncomputable def varMutuals (b : V → K) (π : K → K → ℝ) (r s : K) : ℝ :=
  if r = s then 1 / 2 * numPairs b r r * π r r ^ 2 * (1 - π r r ^ 2)
  else numPairs b r s * π r s * π s r * (1 - π r s * π s r)

/-- The statistic `δ_M` of Eq. (16) (`holland1983:eq:16`). -/
noncomputable def deltaM (b : V → K) (x : AdjArray V Bool) : ℝ :=
  (numMutuals b x - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s) /
    √(∑ r, ∑ s with r ≤ s, varMutuals b (densityHat b x) r s)

/-- The leading-order variance of `M` minus its fitted mean, in the stochastic blockmodel with block
densities `π`: the sum over the dyads of `π_rs (1 - π_rs) π_sr (1 - π_sr)`, which is the variance of
the leading term `∑ (X_ij - π_rs) (X_ji - π_sr)` of the difference. The other term comes from the
estimation of the densities, and is bounded in probability as the number of nodes grows. -/
noncomputable def adjustedVariance (b : V → K) (π : K → K → ℝ) : ℝ :=
  ∑ r, ∑ s with r ≤ s, numDyads b r s * (π r s * (1 - π r s) * (π s r * (1 - π s r)))

/-- The statistic `δ_M` with another denominator: the square root of the plug-in estimate of the
leading-order variance of `M` minus its fitted mean, `adjustedVariance` at the observed block
densities, in place of that of the estimated variance of `M`. -/
noncomputable def adjustedDeltaM (b : V → K) (x : AdjArray V Bool) : ℝ :=
  (numMutuals b x - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s) /
    √(adjustedVariance b (densityHat b x))

/-- `exp (ρ M + ∑_rs θ_rs X_{++}(r, s))`, the weight of `x` in Eq. (35) (`holland1983:eq:35`). -/
noncomputable def sbrWeight (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) : ℝ :=
  Real.exp (ρ * numMutuals b x + ∑ r, ∑ s, θ r s * ties b x r s)

/-- The probability function of Eq. (35) (`holland1983:eq:35`), with its normalizing constant
`K(ρ, θ)`. -/
noncomputable def sbrProb (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) : ℝ :=
  sbrWeight b ρ θ x * (∑ y, sbrWeight b ρ θ y)⁻¹

/-- **Definition 6** (`holland1983:def:6`). The random adjacency matrix `X` is a stochastic
blockmodel with reciprocity (SBR): a pair-dependent stochastic blockmodel whose probability function
is that of Eq. (35) for some parameters `ρ` and `θ`. -/
structure IsReciprocalBlockmodel [MeasurableSpace Ω] (X : Ω → AdjArray V Bool) (b : V → K)
    (P : Measure Ω) : Prop extends IsPairDependentBlockmodel X b P where
  prob_eq : ∃ ρ θ, ∀ x, P.real {ω | X ω = x} = sbrProb b ρ θ x

/-- `(ρ, θ)` are maximum likelihood estimates of the parameters of the stochastic blockmodel with
reciprocity, for the data `x`. -/
def IsMLE (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) : Prop :=
  ∀ ρ' θ', sbrProb b ρ' θ' x ≤ sbrProb b ρ θ x

/-- The log-likelihood statistic for testing `H₀ : ρ = 0`, `θ` unconstrained, against
`H_A : ρ, θ` unconstrained, Eqs. (49) and (50) (`holland1983:eq:50`): twice the logarithm of the
ratio of the largest likelihoods. -/
noncomputable def logLikelihoodRatio (b : V → K) (x : AdjArray V Bool) : ℝ :=
  2 * ((⨆ p : ℝ × (K → K → ℝ), Real.log (sbrProb b p.1 p.2 x)) -
    ⨆ θ : K → K → ℝ, Real.log (sbrProb b 0 θ x))

end Statistics

section PairProbabilities

/-- `1 / n_rs` in the parameters `ρ`, `θ` of Eqs. (29), (30) and (34). -/
noncomputable def pairNormalizer (ρ : ℝ) (θ : K → K → ℝ) (r s : K) : ℝ :=
  1 + Real.exp (θ r s) + Real.exp (θ s r) + Real.exp (θ r s + θ s r + ρ)

/-- `m_rs`, the probability of a mutual pair in the pair-block `B_r × B_s`, Eq. (23)
(`holland1983:eq:23`), in the parameters `ρ`, `θ`. -/
noncomputable def mutualProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) : ℝ :=
  Real.exp (θ r s + θ s r + ρ) / pairNormalizer ρ θ r s

/-- `a_rs`, the probability of an asymmetric pair in the pair-block `B_r × B_s`, Eq. (24)
(`holland1983:eq:24`), in the parameters `ρ`, `θ`. -/
noncomputable def asymProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) : ℝ :=
  Real.exp (θ r s) / pairNormalizer ρ θ r s

/-- `n_rs`, the probability of a null pair in the pair-block `B_r × B_s`, Eq. (26)
(`holland1983:eq:26`), in the parameters `ρ`, `θ`. -/
noncomputable def nullProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) : ℝ :=
  1 / pairNormalizer ρ θ r s

/-- `p_rs(k, l)`, the probability that `(X_ij, X_ji) = (k, l)` for `i ∈ B_r`, `j ∈ B_s`, `i ≠ j`,
Eqs. (17) and (23)–(26), in the parameters `ρ`, `θ`. -/
noncomputable def pairProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) : Bool → Bool → ℝ
  | true, true => mutualProb ρ θ r s
  | true, false => asymProb ρ θ r s
  | false, true => asymProb ρ θ s r
  | false, false => nullProb ρ θ r s

end PairProbabilities

section ProportionalFitting

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- One step of iterative proportional fitting: the table `f` scaled so that its sums over the
fibres of `c` become those of the table `y`. -/
noncomputable def ipfStep (c : ι → κ) (y f : ι → ℝ) (i : ι) : ℝ :=
  f i * ((∑ j with c j = c i, y j) / ∑ j with c j = c i, f j)

/-- The tables that iterative proportional fitting computes from the `t × t × 2 × 2` table `y`,
starting from the table of ones: each cycle fits the margins `[34]`, `[123]` and `[124]`
(Section 3.2, `holland1983:ipf`). -/
noncomputable def ipfTable [Fintype K] [DecidableEq K] (y : K × K × Bool × Bool → ℝ) :
    ℕ → K × K × Bool × Bool → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => ipfStep (fun c ↦ (c.1, c.2.1, c.2.2.2)) y
      (ipfStep (fun c ↦ (c.1, c.2.1, c.2.2.1)) y (ipfStep (fun c ↦ c.2.2) y (ipfTable y n)))

end ProportionalFitting

section BinaryProduct

/-- The binary product `X(1) * X(2)` of the two relations of `x` (Section 5.1,
`holland1983:product-def`): a tie from `i` to `j ≠ i` when `X_ik(1) = X_kj(2) = 1` for some `k`. The
diagonal is zero by the convention of Definition 1. -/
def binaryProduct [Fintype V] [DecidableEq V] (x : AdjArray V (Fin 2 → Bool)) : AdjArray V Bool :=
  ⟨fun i j ↦ decide (i ≠ j ∧ ∃ k, x.1 i k 0 = true ∧ x.1 k j 1 = true), fun i ↦ by simp⟩

end BinaryProduct

section Bayesian

/-- The prior law of a block density (Section 5.2, `holland1983:beta-prior`): the beta law with
density `β (1 - π)^(β - 1)` on `[0, 1]` for a pair-block of type L, and the uniform law for one of
type U. The parameter `β` is the paper's `b`. -/
noncomputable def densityPrior (β : ℝ) (typeL : Bool) : Measure ℝ :=
  bif typeL then betaMeasure 1 β else volume.restrict (Set.Icc 0 1)

/-- The probability that the Bayesian stochastic blockmodel of Section 5.2
(`holland1983:bayes-model`) assigns the nodes to the blocks by `c` and generates `x`: node `i` is in
block `j` with probability `lam j`, the block densities are independent of law `densityPrior`, with
the pattern `L` of pair-blocks of type L, and `X` is the stochastic blockmodel given them. -/
noncomputable def bayesJoint [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]
    (lam : K → ℝ) (L : K → K → Bool) (β : ℝ) (c : V → K) (x : AdjArray V Bool) : ℝ :=
  (∏ i, lam (c i)) *
    ∫ π : K × K → ℝ, likelihood c x (fun r s ↦ π (r, s))
      ∂Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)

/-- `P(C_ij = 1 | X = x)`, the posterior probability that node `i` is in block `j`, by Bayes'
theorem (Section 5.2, `holland1983:posterior`). -/
noncomputable def posterior [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]
    (lam : K → ℝ) (L : K → K → Bool) (β : ℝ) (x : AdjArray V Bool) (i : V) (j : K) : ℝ :=
  (∑ c : V → K with c i = j, bayesJoint lam L β c x) / ∑ c : V → K, bayesJoint lam L β c x

end Bayesian

end Holland1983

-- END SHARED DEFINITIONS

namespace Holland1983Challenge

open MeasureTheory ProbabilityTheory Finset Filter Topology Holland1983

/-! ### Sections 2 and 3: the two models -/

section Models

variable {V K α β Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Bot α] [MeasurableSpace α]
  [Bot β] [MeasurableSpace β] {b : V → K}

/-- **p. 112**. Nodes in the same block of a stochastic blockmodel are stochastically equivalent. -/
theorem sb_equivalent [Finite V] [DecidableEq V] {X : Ω → AdjArray V α}
    (hX : IsStochasticBlockmodel X b P) {i i' : V} (h : b i = b i') :
    StochasticallyEquivalent X P i i' := by
  sorry

/-- **Theorem 1**. If `X` is a stochastic blockmodel and `Y_ij = f(X_ij)` for `i ≠ j`, then `Y` is a
stochastic blockmodel with the same node partition. -/
theorem theorem1 {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β} (hX : IsStochasticBlockmodel X b P)
    (f : α → β) (hf : Measurable f) (hY : ∀ ω i j, i ≠ j → (Y ω).1 i j = f ((X ω).1 i j)) :
    IsStochasticBlockmodel Y b P := by
  sorry

/-- **Theorem 2**. If `X` is a pair-dependent stochastic blockmodel and
`(Y_ij, Y_ji) = f(X_ij, X_ji)` for all `i ≠ j`, then `Y` is a pair-dependent stochastic blockmodel
with the same node partition. -/
theorem theorem2 [LinearOrder V] {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β}
    (hX : IsPairDependentBlockmodel X b P) (f : α × α → β × β) (hf : Measurable f)
    (hY : ∀ ω i j, i ≠ j → ((Y ω).1 i j, (Y ω).1 j i) = f ((X ω).1 i j, (X ω).1 j i)) :
    IsPairDependentBlockmodel Y b P := by
  sorry

end Models

section Estimation

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **Equation (8)**. The probability function of a stochastic blockmodel with block densities
`π`. -/
theorem equation8 {X : Ω → AdjArray V Bool} {b : V → K} {π : K → K → ℝ}
    (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = likelihood b x π := by
  sorry

/-- **Equation (12)**. The observed block densities are the maximum likelihood estimates of the
block densities. -/
theorem equation12 (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) : likelihood b x π ≤ likelihood b x (densityHat b x) := by
  sorry

/-- **Definition 6**. A random adjacency matrix with the probability function of Eq. (35) is a
pair-dependent stochastic blockmodel, in which `p_rs(k, l)` is the probability of
`(X_ij, X_ji) = (k, l)` for `i ∈ B_r`, `j ∈ B_s`, `i ≠ j`. -/
theorem isPairDependentBlockmodel_of_sbrProb {X : Ω → AdjArray V Bool} {b : V → K}
    (hX : AEMeasurable X P) {ρ : ℝ} {θ : K → K → ℝ}
    (h : ∀ x, P.real {ω | X ω = x} = sbrProb b ρ θ x) :
    IsPairDependentBlockmodel X b P ∧ ∀ i j, i ≠ j → ∀ k l,
      P.real {ω | (X ω).1 i j = k ∧ (X ω).1 j i = l} = pairProb ρ θ (b i) (b j) k l := by
  sorry

/-- **Equations (40) and (41)**. The likelihood equations of the stochastic blockmodel with
reciprocity. -/
theorem equation40_41 (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔
      (numMutuals b x : ℝ) = 1 / 2 * ∑ r, ∑ s, numPairs b r s * mutualProb ρ θ r s ∧
        ∀ r s, (ties b x r s : ℝ) =
          numPairs b r s * (mutualProb ρ θ r s + asymProb ρ θ r s) := by
  sorry

/-- **p. 124**. When maximum likelihood estimates exist, iterative proportional fitting converges
to the fitted table: each cell `(r, s, k, l)` tends to the fitted number of pairs of nodes,
`b_rs p̂_rs(k, l)`. -/
theorem ipfTable_tendsto {b : V → K} {x : AdjArray V Bool} {ρ : ℝ} {θ : K → K → ℝ}
    (h : IsMLE b x ρ θ) (r s : K) (k l : Bool) :
    Tendsto
      (fun n ↦ ipfTable (fun c ↦ (pairTable b x c.1 c.2.1 c.2.2.1 c.2.2.2 : ℝ)) n (r, s, k, l))
      atTop (𝓝 (numPairs b r s * pairProb ρ θ r s k l)) := by
  sorry

/-- **Equations (51)–(54)**. The log-likelihood statistic in terms of the maximum likelihood
estimates. -/
theorem equation51 {b : V → K} {x : AdjArray V Bool} {ρ : ℝ} {θ : K → K → ℝ}
    (h : IsMLE b x ρ θ) :
    logLikelihoodRatio b x =
      ∑ r, ∑ s, pairTable b x r s true true *
          Real.log (mutualProb ρ θ r s / (densityHat b x r s * densityHat b x s r)) +
        2 * ∑ r, ∑ s, pairTable b x r s true false *
          Real.log (asymProb ρ θ r s / (densityHat b x r s * (1 - densityHat b x s r))) +
        ∑ r, ∑ s, pairTable b x r s false false *
          Real.log (nullProb ρ θ r s / ((1 - densityHat b x r s) * (1 - densityHat b x s r))) := by
  sorry

/-- **p. 124**. The likelihood equations (40) and (41) cannot be solved in closed form: for some
adjacency matrix on two blocks of three nodes, whose maximum likelihood estimates exist, `exp ρ̂` is
not obtained from the rational numbers by the field operations and roots. -/
theorem no_closed_form :
    ∃ x : AdjArray (Fin 6) Bool, (∃ ρ θ, IsMLE (fun i : Fin 6 ↦ decide (3 ≤ i.1)) x ρ θ) ∧
      ∀ ρ θ, IsMLE (fun i : Fin 6 ↦ decide (3 ≤ i.1)) x ρ θ →
        (Real.exp ρ : ℂ) ∉ solvableByRad ℚ ℂ := by
  sorry

end Estimation

/-! ### The asymptotic distributions -/

section Limits

variable {K : Type*} [Fintype K] [LinearOrder K] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **p. 117**. The statistic of Eq. (16), with the plug-in estimate of the leading-order variance
of `M - M̄` in the denominator, is asymptotically standard normal when the number of blocks is fixed
and the number of nodes tends to infinity. -/
theorem adjustedDeltaM_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ adjustedDeltaM (b n) (X n ω)) atTop Z P P' := by
  sorry

/-- **p. 117**. The statistic `δ_M` of Eq. (16) is not asymptotically standard normal. -/
theorem deltaM_not_tendsto_gaussian (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ¬ TendstoInDistribution (fun n ω ↦ deltaM (b n) (X n ω)) atTop Z P P' := by
  sorry

/-- **p. 126**. Under `H₀`, the likelihood ratio statistic is asymptotically distributed as
chi-square with one degree of freedom, the gamma law of shape `1/2` and rate `1/2`, when the number
of blocks is fixed and the number of nodes tends to infinity. -/
theorem logLikelihoodRatio_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {W : Ω' → ℝ} (hW : HasLaw W (gammaMeasure (1 / 2) (1 / 2)) P') :
    TendstoInDistribution (fun n ω ↦ logLikelihoodRatio (b n) (X n ω)) atTop W P P' := by
  sorry

end Limits

/-! ### Section 4: Sampson's data -/

/-- **Figure 5 and p. 131**. For the adjacency matrix of Figure 4, given by the nodes that each node
chooses, with blocks of 7, 7 and 4 nodes: `M = 15`; `δ_M` is 1.046 (printed as 1.048, from rounded
densities); the likelihood maximized over `θ` has its only maximum in `ρ` at a `ρ̂` that is 1.01 to
two decimals; and the likelihood ratio statistic is 3.13. -/
theorem sampson_fit (x : AdjArray (Fin 18) Bool) (b : Fin 18 → Fin 3)
    (hx : ∀ i j, x.1 i j = decide (j ∈ (![[1, 2, 4, 14], [2, 4, 5], [1, 6, 7], [1, 2, 4], [1, 3, 5],
      [1, 6, 10], [2, 3, 4], [8, 9, 12], [7, 10, 15], [7, 8, 12], [7, 8, 11], [7, 9, 12],
      [7, 9, 13], [9, 11, 12], [1, 12, 17], [8, 14, 16, 17], [9, 15, 17], [9, 15, 16]] i :
        List (Fin 18))))
    (hb : ∀ i, b i = if i.1 < 7 then 0 else if i.1 < 14 then 1 else 2) :
    numMutuals b x = 15 ∧ |deltaM b x - 1.046| ≤ 0.0005 ∧
      (∃ ρ : ℝ, |ρ - 1.01| ≤ 0.005 ∧ ∀ ρ', ρ' ≠ ρ →
        ⨆ θ, Real.log (sbrProb b ρ' θ x) < ⨆ θ, Real.log (sbrProb b ρ θ x)) ∧
      |logLikelihoodRatio b x - 3.13| ≤ 0.005 := by
  sorry

/-! ### Section 5 -/

section Discussion

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V]

/-- **p. 133**. Stochastic blockmodels, with or without reciprocation, are not closed under the
binary product of two relations. -/
theorem not_closed_under_product (hV : 4 ≤ Fintype.card V) (b : V → K) :
    (∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsStochasticBlockmodel id b μ ∧ ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧
          ¬ IsPairDependentBlockmodel binaryProduct c μ) ∧
    ∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsPairDependentBlockmodel id b μ ∧ ¬ IsStochasticBlockmodel id b μ ∧
      ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧
          ¬ IsPairDependentBlockmodel binaryProduct c μ := by
  sorry

variable [Fintype K] [LinearOrder K]

/-- **p. 136**. The posterior probabilities of the block memberships in the Bayesian stochastic
blockmodel. The assignment `c` of the nodes to the blocks, the block densities `p` and the uniform
variables `U_ij` are independent, node `i` is in block `j` with probability `λ_j`, `p` has the
priors of type L or U, and `X_ij = 1` if `U_ij ≤ p_kl` for `i ∈ B_k`, `j ∈ B_l`, `i ≠ j`. -/
theorem posterior_eq_cond [MeasurableSpace K] [MeasurableSingletonClass K] {lam : K → ℝ}
    {L : K → K → Bool} {β : ℝ} {ν : Measure K} [IsProbabilityMeasure ν]
    (hν : ∀ j, ν.real {j} = lam j) (hβ : 0 < β) {c : Ω → V → K} {p : Ω → K × K → ℝ}
    {U : Ω → V × V → ℝ} {X : Ω → AdjArray V Bool}
    (h : HasLaw (fun ω ↦ (c ω, p ω, U ω))
      ((Measure.pi fun _ : V ↦ ν).prod
        ((Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)).prod
          (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc 0 1)))) P)
    (hX : ∀ ω i j, i ≠ j → ((X ω).1 i j = true ↔ U ω (i, j) ≤ p ω (c ω i, c ω j)))
    (x : AdjArray V Bool) (i : V) (j : K) :
    P[|{ω | X ω = x}].real {ω | c ω i = j} = posterior lam L β x i j := by
  sorry

end Discussion

end Holland1983Challenge
