module

public import Holland1983.DensityEstimation
public import Holland1983.Basic.Probability.BoundedCentralLimit

/-! # Section 2: the measure `δ_M` of the tendency toward reciprocity, Eq. (16)

The statistic `δ_M = (M - M̄) / √V̄` divides `M - M̄` by the estimated standard deviation of `M`. As
`M̄` is estimated from the same data, `M - M̄` varies less than `M`: its variance is the sum over the
dyads of `π_rs (1 - π_rs) π_sr (1 - π_sr)`. The statistic with this variance, `adjustedDeltaM`, is
asymptotically standard normal; `δ_M` is not. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset Filter Topology

section Algebra

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- `M - M̄` is the sum over the dyads of the products of the centred ties,
`(X_ij - π̂_rs) (X_ji - π̂_sr)`. -/
theorem numMutuals_sub_mean (b : V → K) (x : AdjArray V Bool) :
    (numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s =
      ∑ i, ∑ j with i < j, (((x.1 i j).toNat : ℝ) - densityHat b x (b i) (b j)) *
        (((x.1 j i).toNat : ℝ) - densityHat b x (b j) (b i)) := by
  sorry

/-- The adjusted variance is at most the variance of `M`. -/
theorem adjustedVariance_le (b : V → K) {π : K → K → ℝ} (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    adjustedVariance b π ≤ ∑ r, ∑ s with r ≤ s, varMutuals b π r s := by
  sorry

end Algebra

section Limit

variable {K : Type*} [Fintype K] [LinearOrder K] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **p. 117** (`holland1983:delta-normal`), for the statistic with the variance of `M - M̄`. When the
number of blocks is fixed and the number of nodes tends to infinity, `adjustedDeltaM` is
asymptotically standard normal, for a stochastic blockmodel with block densities in `(0, 1)`. The
paper states this of `δ_M`, for which it is false (`deltaM_not_tendsto_gaussian`). -/
theorem adjustedDeltaM_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ adjustedDeltaM (b n) (X n ω)) atTop Z P P' := by
  sorry

/-- For a single block of density `p`, `δ_M` converges in distribution to the normal law with mean 0
and variance `(1 - p) / (1 + p)`. -/
theorem deltaM_tendsto_of_one_block (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    [Unique K] {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {p : ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) fun _ _ ↦ p) (hp : p ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ deltaM (b n) (X n ω)) atTop
      (fun ω ↦ √((1 - p) / (1 + p)) * Z ω) P P' := by
  sorry

/-- **p. 117** (`holland1983:delta-normal`): the claim that `δ_M` is asymptotically standard normal
when the number of blocks is fixed and the number of nodes tends to infinity is false, for all block
densities in `(0, 1)` and all partitions. -/
theorem deltaM_not_tendsto_gaussian (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ¬ TendstoInDistribution (fun n ω ↦ deltaM (b n) (X n ω)) atTop Z P P' := by
  sorry

end Limit

end Holland1983
