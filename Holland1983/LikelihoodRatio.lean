module

public import Holland1983.LogLinear
public import Holland1983.ReciprocityStatistic
public import Holland1983.Basic.Probability.ChiSquared

/-! # Section 3.3: testing the fit of a stochastic blockmodel

The likelihood ratio test of `H₀ : ρ = 0` (Eq. (49)) against `H_A` (Eq. (50)), its statistic in terms
of the maximum likelihood estimates, Eqs. (51)–(54), and its asymptotic distribution. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset Filter Topology

section Statistic

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **p. 125** (`holland1983:sb-mle-rho0`). The maximum likelihood estimates of the parameters of a
stochastic blockmodel are obtained by applying the constraint `ρ = 0` to the stochastic blockmodel
with reciprocity: `θ` maximizes the likelihood under this constraint if and only if the block
densities `exp θ_rs / (1 + exp θ_rs)` are `π̂_rs` for all the pair-blocks that have pairs. -/
theorem isMaxOn_sbrProb_zero_iff (b : V → K) (x : AdjArray V Bool) (θ : K → K → ℝ) :
    (∀ θ', sbrProb b 0 θ' x ≤ sbrProb b 0 θ x) ↔
      ∀ r s, numPairs b r s ≠ 0 →
        Real.exp (θ r s) / (1 + Real.exp (θ r s)) = densityHat b x r s := by
  sorry

/-- The largest log-likelihood under `H₀` is that of the observed block densities `π̂`, also when some
of them are 0 or 1. -/
theorem iSup_log_sbrProb_zero (b : V → K) (x : AdjArray V Bool) :
    ⨆ θ : K → K → ℝ, Real.log (sbrProb b 0 θ x) = Real.log (likelihood b x (densityHat b x)) := by
  sorry

/-- **Equations (51)–(54)** (`holland1983:eq:51`). The log-likelihood statistic for the test of `H₀`
against `H_A` in terms of the maximum likelihood estimates `m̂_rs`, `â_rs`, `n̂_rs` of the stochastic
blockmodel with reciprocity and `π̂_rs` of the stochastic blockmodel: `LLR = L_m + L_a + L_n`. -/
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

/-- The likelihood ratio statistic is close to the square of `adjustedDeltaM`: with
`S = M - M̄` and `W` the adjusted variance, `|LLR - S² / W| ≤ |S|³ / W²` as soon as `|S| ≤ W / 2`, if the
observed block densities are in `(0, 1)`. -/
theorem abs_logLikelihoodRatio_sub_le {b : V → K} {x : AdjArray V Bool}
    (hx : ∀ r s, numPairs b r s ≠ 0 → densityHat b x r s ∈ Set.Ioo 0 1) {S W : ℝ}
    (hS : S = numMutuals b x - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s)
    (hW : W = adjustedVariance b (densityHat b x)) (h0 : 0 < W) (h : |S| ≤ W / 2) :
    |logLikelihoodRatio b x - S ^ 2 / W| ≤ |S| ^ 3 / W ^ 2 := by
  sorry

/-- The maximum likelihood estimates of the parameters `ρ`, `θ` exist if the observed block densities
are in `(0, 1)` and `|M - M̄| ≤ W / 2`, with `W` the adjusted variance. -/
theorem exists_isMLE {b : V → K} {x : AdjArray V Bool}
    (hx : ∀ r s, numPairs b r s ≠ 0 → densityHat b x r s ∈ Set.Ioo 0 1)
    (h : |numMutuals b x - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s| ≤
      adjustedVariance b (densityHat b x) / 2) : ∃ ρ θ, IsMLE b x ρ θ := by
  sorry

end Statistic

section Limit

variable {K : Type*} [Fintype K] [LinearOrder K] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **p. 126** (`holland1983:llr-chisq`). For a stochastic blockmodel with block densities in
`(0, 1)`, that is, under `H₀`, the likelihood ratio statistic is asymptotically distributed as
chi-square with one degree of freedom (the gamma law of shape `1/2` and rate `1/2`) when the number
of blocks is fixed and the number of nodes tends to infinity. -/
theorem logLikelihoodRatio_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {W : Ω' → ℝ} (hW : HasLaw W (gammaMeasure (1 / 2) (1 / 2)) P') :
    TendstoInDistribution (fun n ω ↦ logLikelihoodRatio (b n) (X n ω)) atTop W P P' := by
  sorry

/-- For a stochastic blockmodel with block densities in `(0, 1)`, the probability that the maximum
likelihood estimates of Eqs. (51)–(54) exist tends to 1. -/
theorem tendsto_prob_exists_isMLE (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ (P n).real {ω | ∃ ρ θ, IsMLE (b n) (X n ω) ρ θ}) atTop (𝓝 1) := by
  sorry

end Limit

end Holland1983
