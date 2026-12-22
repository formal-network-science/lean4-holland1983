module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-! # The central limit theorem for bounded triangular arrays, and Slutsky's theorem

A sum of independent centred random variables, uniformly bounded, divided by its standard deviation,
converges in distribution to the standard normal law as soon as its variance tends to infinity. The
summands may change with `n`, and so may the probability space. Slutsky's theorem is stated for
variables on probability spaces that change with `n`. -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- **Central limit theorem** for bounded triangular arrays (Lindeberg's condition holds trivially
for summands bounded by a constant when the variance of the sum tends to infinity). -/
theorem tendstoInDistribution_sum_div_sqrt_of_bounded {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {Y : ∀ n, ι n → Ω n → ℝ} {C : ℝ} (hm : ∀ n i, AEMeasurable (Y n i) (P n))
    (hind : ∀ n, iIndepFun (Y n) (P n)) (hbd : ∀ n i, ∀ᵐ ω ∂P n, |Y n i ω| ≤ C)
    (hmean : ∀ n i, ∫ ω, Y n i ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ i, ∫ ω, Y n i ω ^ 2 ∂P n) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ (∑ i, Y n i ω) / √(∑ i, ∫ ω, Y n i ω ^ 2 ∂P n)) atTop Z
      P P' := by
  sorry

/-- **Slutsky's theorem** on varying probability spaces: if `X n` converges in distribution to `Z`
and `Y n - X n` converges to `0` in probability, then `Y n` converges in distribution to `Z`. -/
theorem tendstoInDistribution_of_sub_tendsto_zero {X Y : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') (hY : ∀ n, AEMeasurable (Y n) (P n))
    (h : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Y n ω - X n ω|}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z P P' := by
  sorry

/-- **Slutsky's theorem** for products on varying probability spaces: if `X n` converges in
distribution to `Z` and `R n` converges to the constant `c` in probability, then `R n * X n` converges
in distribution to `c * Z`. -/
theorem tendstoInDistribution_mul_of_tendsto_const {X R : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X atTop Z P P') (hR : ∀ n, AEMeasurable (R n) (P n))
    (h : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |R n ω - c|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ R n ω * X n ω) atTop (fun ω ↦ c * Z ω) P P' := by
  sorry

/-- A sequence that converges in distribution is bounded in probability. -/
theorem TendstoInDistribution.exists_bound {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (P n).real {ω | B ≤ |X n ω|} ≤ ε := by
  sorry

end ProbabilityTheory
