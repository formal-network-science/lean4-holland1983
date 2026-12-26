module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistribIndep

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Holland1983/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project or from any other repository of the collection. -/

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

end
