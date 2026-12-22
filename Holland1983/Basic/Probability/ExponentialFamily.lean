module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Finite exponential families

The probability functions `exp (∑_a η_a T_a(x)) / Z(η)` on a finite set. The maximum likelihood
estimates of `η` are the solutions of the likelihood equations, which equate the sufficient
statistics to their expected values. -/

@[expose] public section

namespace ExponentialFamily

open Finset

variable {ι A : Type*} [Fintype ι] [Fintype A]

/-- The probability function of the exponential family with sufficient statistics `T`. -/
noncomputable def prob (T : A → ι → ℝ) (η : A → ℝ) (x : ι) : ℝ :=
  Real.exp (∑ a, η a * T a x) / ∑ y, Real.exp (∑ a, η a * T a y)

/-- The expected value of a statistic. -/
noncomputable def mean (T : A → ι → ℝ) (η : A → ℝ) (S : ι → ℝ) : ℝ :=
  ∑ x, prob T η x * S x

/-- The likelihood equations: `η` maximizes the likelihood of the data `x` if and only if each
sufficient statistic equals its expected value. -/
theorem isMaxOn_iff (T : A → ι → ℝ) (η : A → ℝ) (x : ι) :
    (∀ η', prob T η' x ≤ prob T η x) ↔ ∀ a, T a x = mean T η (T a) := by
  sorry

/-- The likelihood equations determine the fitted distribution. -/
theorem prob_eq_of_mean_eq (T : A → ι → ℝ) {η η' : A → ℝ}
    (h : ∀ a, mean T η (T a) = mean T η' (T a)) : prob T η = prob T η' := by
  sorry

/-- The maximum of the likelihood is attained if the sufficient statistics of the data are the
expected values of `T` under some positive probability function. -/
theorem exists_forall_prob_le (T : A → ι → ℝ) (x : ι) {q : ι → ℝ} (hq : ∀ y, 0 < q y)
    (h1 : ∑ y, q y = 1) (hT : ∀ a, T a x = ∑ y, q y * T a y) :
    ∃ η, ∀ η', prob T η' x ≤ prob T η x := by
  sorry

end ExponentialFamily
