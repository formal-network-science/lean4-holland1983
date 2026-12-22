module

public import Holland1983.DensityEstimation
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Uniform

/-! # Section 5.2: generating the blocks, a Bayesian problem

The Bayesian stochastic blockmodel: independent assignments of the nodes to the blocks with
probabilities `λ`, independent priors for the block densities, of type L (a beta law) or U (the
uniform law), and the posterior probabilities of the block memberships. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K] {lam : K → ℝ}

section BlockSizes

variable [MeasurableSpace K] [MeasurableSingletonClass K] {c : Ω → V → K}

/-- **p. 134** (`holland1983:multinomial`). If the nodes are assigned to the blocks independently,
node `i` to block `j` with probability `λ_j`, the block sizes are multinomially distributed with
parameters `g`, the number of nodes, and `λ`. -/
theorem blockSizes_multinomial (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = lam j) (k : K → ℕ) (hk : ∑ j, k j = Fintype.card V) :
    P.real {ω | ∀ j, #(block (c ω) j) = k j} = Nat.multinomial univ k * ∏ j, lam j ^ k j := by
  sorry

/-- **p. 134** (`holland1983:rows-iid`). The rows of the block-membership indicator matrix `C`,
`C_ij = 1` if `i ∈ B_j`, are independent and identically distributed, with `P(C_ij = 1) = λ_j`. -/
theorem membership_rows_iid (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = lam j) :
    iIndepFun (fun i ω (j : K) ↦ decide (c ω i = j)) P ∧
      (∀ i i', IdentDistrib (fun ω (j : K) ↦ decide (c ω i = j)) (fun ω j ↦ decide (c ω i' = j)) P P) ∧
      ∀ i j, P.real {ω | decide (c ω i = j) = true} = lam j := by
  sorry

/-- The mean and the variance of the size of block `j` are `g λ_j` and `g λ_j (1 - λ_j)`. -/
theorem blockSize_mean_var (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = lam j) (j : K) :
    P[fun ω ↦ (#(block (c ω) j) : ℝ)] = Fintype.card V * lam j ∧
      Var[fun ω ↦ (#(block (c ω) j) : ℝ); P] = Fintype.card V * lam j * (1 - lam j) := by
  sorry

/-- **p. 134** (`holland1983:similar-sizes`). Equal probabilities `λ_j = 1 / t` keep the block sizes
similar: the probability that the fraction of the nodes in a block differs from `1 / t` by `ε` or more
is at most `1 / (g ε²)`. -/
theorem blockSizes_similar (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = 1 / Fintype.card K) [Nonempty V] (j : K) {ε : ℝ}
    (hε : 0 < ε) :
    P.real {ω | ε ≤ |(#(block (c ω) j) : ℝ) / Fintype.card V - 1 / Fintype.card K|} ≤
      1 / (Fintype.card V * ε ^ 2) := by
  sorry

/-- **p. 134** (`holland1983:sizes-not-forced`). Equal probabilities `λ_j = 1 / t` do not force the
blocks to be equal: with two or more blocks, they have unequal sizes with positive probability. -/
theorem blockSizes_not_equal (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = 1 / Fintype.card K) [Nonempty V] [Nontrivial K] :
    0 < P.real {ω | ∃ j j', #(block (c ω) j) ≠ #(block (c ω) j')} := by
  sorry

end BlockSizes

section Priors

/-- **p. 135** (`holland1983:beta-prior`). The prior of the density of a pair-block of type L has the
density `K (1 - π)^(β - 1)` on `[0, 1]`, with the normalizing constant `K = β`. -/
theorem densityPrior_low {β : ℝ} (hβ : 0 < β) :
    densityPrior β true = volume.withDensity (fun p ↦ ENNReal.ofReal
      (if 0 < p ∧ p < 1 then β * (1 - p) ^ (β - 1) else 0)) ∧
      IsProbabilityMeasure (densityPrior β true) := by
  sorry

/-- **p. 135** (`holland1983:beta-prior-concentration`). The prior of type L is concentrated on low
values, to a degree that `β` controls: the density is at most `ε` with probability
`1 - (1 - ε)^β`. -/
theorem densityPrior_low_Iic {β ε : ℝ} (hβ : 0 < β) (hε : ε ∈ Set.Icc 0 1) :
    (densityPrior β true).real (Set.Iic ε) = 1 - (1 - ε) ^ β := by
  sorry

/-- **p. 135** (`holland1983:beta-prior-high`). If `β` is high, the block densities of the pair-blocks
of type L are assumed a priori to be very small: they are above any `ε > 0` with a probability that
tends to 0 as `β` tends to infinity. -/
theorem densityPrior_low_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β ↦ (densityPrior β true).real (Set.Ioi ε)) atTop (𝓝 0) := by
  sorry

/-- **p. 135** (`holland1983:uniform-prior`). The prior of type U is the uniform law on `[0, 1]`, of
density 1, which is the prior of type L with `β = 1`. -/
theorem densityPrior_uniform (β : ℝ) :
    IsProbabilityMeasure (densityPrior β false) ∧
      densityPrior β false = volume.withDensity (Set.indicator (Set.Icc 0 1) 1) ∧
      densityPrior β false = densityPrior 1 true := by
  sorry

end Priors

section Posterior

variable {L : K → K → Bool} {β : ℝ}

/-- **p. 136** (`holland1983:bayes-model`). The Bayesian stochastic blockmodel is generated by
assigning the nodes independently to the blocks according to `λ`, by generating the block densities
`π_kl` from the priors, and by generating `X` from them as in a stochastic blockmodel with these
blocks: from independent uniform variables `U_ij`, `X_ij = 1` if `U_ij ≤ π_kl`, for `i ∈ B_k`,
`j ∈ B_l`, `i ≠ j`. The probability of the assignment `d` and the matrix `x` is then
`bayesJoint lam L β d x`. -/
theorem bayesJoint_generates [MeasurableSpace K] [MeasurableSingletonClass K] {ν : Measure K}
    [IsProbabilityMeasure ν] (hν : ∀ j, ν.real {j} = lam j) (hβ : 0 < β) {c : Ω → V → K}
    {p : Ω → K × K → ℝ} {U : Ω → V × V → ℝ} {X : Ω → AdjArray V Bool}
    (h : HasLaw (fun ω ↦ (c ω, p ω, U ω))
      ((Measure.pi fun _ : V ↦ ν).prod
        ((Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)).prod
          (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc 0 1)))) P)
    (hX : ∀ ω i j, i ≠ j → ((X ω).1 i j = true ↔ U ω (i, j) ≤ p ω (c ω i, c ω j)))
    (d : V → K) (x : AdjArray V Bool) :
    P.real {ω | c ω = d ∧ X ω = x} = bayesJoint lam L β d x := by
  sorry

/-- The probabilities `bayesJoint lam L β c x` are nonnegative and add up to 1, and each matrix has
positive probability if the `λ_j` are positive. -/
theorem bayesJoint_sum (hl : ∀ j, 0 < lam j) (hl1 : ∑ j, lam j = 1) (hβ : 0 < β) :
    (∀ (c : V → K) (x : AdjArray V Bool), 0 < bayesJoint lam L β c x) ∧
      ∑ c : V → K, ∑ x : AdjArray V Bool, bayesJoint lam L β c x = 1 := by
  sorry

/-- **p. 136** (`holland1983:posterior`). Bayes' theorem: if `c` and `X` have the joint distribution of
the Bayesian stochastic blockmodel, the conditional probability of `C_ij = 1`, that is, of `i ∈ B_j`,
given `X = x`, is `posterior lam L β x i j`. -/
theorem posterior_eq_cond {c : Ω → V → K} {X : Ω → AdjArray V Bool}
    (hc : ∀ d x, P.real {ω | c ω = d ∧ X ω = x} = bayesJoint lam L β d x)
    (hm : ∀ d x, NullMeasurableSet {ω | c ω = d ∧ X ω = x} P) (x : AdjArray V Bool) (i : V) (j : K) :
    P[|{ω | X ω = x}].real {ω | c ω i = j} = posterior lam L β x i j := by
  sorry

/-- **p. 136** (`holland1983:posterior-generated`). The conditional probability of `i ∈ B_j` given
`X = x`, for a matrix `X` generated from the Bayesian stochastic blockmodel as in
`bayesJoint_generates`. -/
theorem posterior_eq_cond_of_generated [MeasurableSpace K] [MeasurableSingletonClass K]
    {ν : Measure K} [IsProbabilityMeasure ν] (hν : ∀ j, ν.real {j} = lam j) (hβ : 0 < β)
    {c : Ω → V → K} {p : Ω → K × K → ℝ} {U : Ω → V × V → ℝ} {X : Ω → AdjArray V Bool}
    (h : HasLaw (fun ω ↦ (c ω, p ω, U ω))
      ((Measure.pi fun _ : V ↦ ν).prod
        ((Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)).prod
          (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc 0 1)))) P)
    (hX : ∀ ω i j, i ≠ j → ((X ω).1 i j = true ↔ U ω (i, j) ≤ p ω (c ω i, c ω j)))
    (x : AdjArray V Bool) (i : V) (j : K) :
    P[|{ω | X ω = x}].real {ω | c ω i = j} = posterior lam L β x i j := by
  sorry

/-- **p. 136** (`holland1983:posterior-array`). The posterior probabilities of the block memberships
of a node are nonnegative and add up to 1. -/
theorem posterior_sum (hl : ∀ j, 0 < lam j) (hl1 : ∑ j, lam j = 1) (hβ : 0 < β)
    (x : AdjArray V Bool) (i : V) :
    (∀ j, 0 ≤ posterior lam L β x i j) ∧ ∑ j, posterior lam L β x i j = 1 := by
  sorry

/-- If `λ` and the pattern of the types L and U do not change under a permutation `σ` of the blocks, the
posterior probabilities of the blocks `j` and `σ j` are equal, for every node and all data. -/
theorem posterior_symmetric {σ : Equiv.Perm K} (hlσ : ∀ j, lam (σ j) = lam j)
    (hL : ∀ r s, L (σ r) (σ s) = L r s) (x : AdjArray V Bool) (i : V) (j : K) :
    posterior lam L β x i (σ j) = posterior lam L β x i j := by
  sorry

/-- For two blocks with equal `λ_j` and diagonal pair-blocks of one type and off-diagonal ones of one
type, the posterior probabilities are `1 / 2` for every node and all data, their a priori values, also
when the blockmodel fits the data. -/
theorem posterior_eq_half {lam : Fin 2 → ℝ} {L : Fin 2 → Fin 2 → Bool} (hl : lam 0 = lam 1)
    (hl0 : 0 < lam 0) (hl1 : lam 0 + lam 1 = 1) (hβ : 0 < β) (hd : L 0 0 = L 1 1) (ho : L 0 1 = L 1 0)
    (x : AdjArray V Bool) (i : V) (j : Fin 2) : posterior lam L β x i j = 1 / 2 := by
  sorry

end Posterior

end Holland1983
