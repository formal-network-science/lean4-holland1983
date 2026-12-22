module

public import Holland1983.SingleRelation

/-! # Section 2: maximum likelihood estimation of the block densities

The observed block densities are the maximum likelihood estimates (Eqs. (10)–(12)), and the number of
mutual dyads `M(r, s)` of a pair-block is binomial, which gives the estimates of its mean and
variance (Eqs. (13)–(15)). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

variable {V K Ω : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- The observed block densities are in `[0, 1]`. -/
theorem densityHat_mem_Icc (b : V → K) (x : AdjArray V Bool) (r s : K) :
    densityHat b x r s ∈ Set.Icc 0 1 := by
  sorry

/-- **Equation (11)** (`holland1983:eq:11`). The marginal likelihood
`L_rs(p) = p^X_{++}(r, s) (1 - p)^(b_rs - X_{++}(r, s))` is largest on `[0, 1]` at the sample
proportion `X_{++}(r, s) / b_rs`, and only there if `b_rs > 0`. -/
theorem equation11 (b : V → K) (x : AdjArray V Bool) (r s : K) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p ^ ties b x r s * (1 - p) ^ (numPairs b r s - ties b x r s) ≤
        densityHat b x r s ^ ties b x r s *
          (1 - densityHat b x r s) ^ (numPairs b r s - ties b x r s) ∧
      (numPairs b r s ≠ 0 →
        p ^ ties b x r s * (1 - p) ^ (numPairs b r s - ties b x r s) =
          densityHat b x r s ^ ties b x r s *
            (1 - densityHat b x r s) ^ (numPairs b r s - ties b x r s) →
        p = densityHat b x r s) := by
  sorry

/-- **Equation (12)** (`holland1983:eq:12`). The matrix of observed block densities is the maximum
likelihood estimate of the matrix of block densities. -/
theorem equation12 (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) : likelihood b x π ≤ likelihood b x (densityHat b x) := by
  sorry

/-- The maximum likelihood estimate of Eq. (12) is unique on the pair-blocks that have pairs. -/
theorem equation12_unique (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (h : likelihood b x π = likelihood b x (densityHat b x))
    {r s : K} (hrs : numPairs b r s ≠ 0) : π r s = densityHat b x r s := by
  sorry

/-- **p. 116** (`holland1983:mle-functional`). Given `π̂`, the maximum likelihood estimate of a
function `q` of the block densities, such as the expected value of a function of `X`, is `q(π̂)`: no
value `c` of `q` has a larger likelihood, the likelihood of `c` being the largest one among the
densities with `q(π) = c`. -/
theorem mle_functional (b : V → K) (x : AdjArray V Bool) {γ : Type*} (q : (K → K → ℝ) → γ) (c : γ) :
    sSup {l | ∃ π : K → K → ℝ, (∀ r s, π r s ∈ Set.Icc 0 1) ∧ q π = c ∧ l = likelihood b x π} ≤
      sSup {l | ∃ π : K → K → ℝ, (∀ r s, π r s ∈ Set.Icc 0 1) ∧ q π = q (densityHat b x) ∧
        l = likelihood b x π} := by
  sorry

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → AdjArray V Bool} {b : V → K} {π : K → K → ℝ}

/-- **p. 116** (`holland1983:mutual-bernoulli`). In a stochastic blockmodel the products
`X_ij X_ji`, one for each dyad `i < j`, are independent Bernoulli random variables of parameter
`π_rs π_sr`. -/
theorem mutual_bernoulli (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) :
    iIndepFun (fun (e : {e : V × V // e.1 < e.2}) ω ↦
        ((X ω).1 e.1.1 e.1.2 && (X ω).1 e.1.2 e.1.1)) P ∧
      ∀ i j, i ≠ j → P.real {ω | ((X ω).1 i j && (X ω).1 j i) = true} =
        π (b i) (b j) * π (b j) (b i) := by
  sorry

/-- **Equation (13)** (`holland1983:eq:13`). `M(r, s)` is a binomial random variable, the sum of
`b_rr / 2` (if `r = s`) or `b_rs` (if `r ≠ s`) independent Bernoulli variables of parameter
`π_rs π_sr`. -/
theorem equation13 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (r s : K) :
    HasLaw (fun ω ↦ mutuals b (X ω) r s)
      (binomial (if r = s then numPairs b r s / 2 else numPairs b r s)
        (⟨π r s, hπ r s⟩ * ⟨π s r, hπ s r⟩)) P := by
  sorry

/-- The numbers `M(r, s)`, `r ≤ s`, are independent. -/
theorem mutuals_iIndepFun (hX : IsStochasticBlockmodel X b P) :
    iIndepFun (fun (e : {e : K × K // e.1 ≤ e.2}) ω ↦ mutuals b (X ω) e.1.1 e.1.2) P := by
  sorry

/-- **Equation (14)** (`holland1983:eq:14`). The mean of `M(r, s)` in a stochastic blockmodel with
block densities `π`; at `π = π̂` it is the maximum likelihood estimate `M̄(r, s)`
(`mle_functional`). -/
theorem equation14 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) (r s : K) :
    P[fun ω ↦ (mutuals b (X ω) r s : ℝ)] = meanMutuals b π r s := by
  sorry

/-- **Equation (15)** (`holland1983:eq:15`). The variance of `M(r, s)` in a stochastic blockmodel
with block densities `π`; at `π = π̂` it is the maximum likelihood estimate `V̄_M(r, s)`
(`mle_functional`). -/
theorem equation15 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) (r s : K) :
    Var[fun ω ↦ (mutuals b (X ω) r s : ℝ); P] = varMutuals b π r s := by
  sorry

/-- The mean and the variance of the number `M` of mutual dyads: the sums of those of the `M(r, s)`,
`r ≤ s`, as in the definitions of `M̄` and `V̄` before Eq. (16) (`holland1983:mbar`). -/
theorem numMutuals_mean_var (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) :
    P[fun ω ↦ (numMutuals b (X ω) : ℝ)] = ∑ r, ∑ s with r ≤ s, meanMutuals b π r s ∧
      Var[fun ω ↦ (numMutuals b (X ω) : ℝ); P] = ∑ r, ∑ s with r ≤ s, varMutuals b π r s := by
  sorry

end Holland1983
