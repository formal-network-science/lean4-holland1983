module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The chi-square law with one degree of freedom -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-- The square of a standard normal variable has the gamma law of shape `1/2` and rate `1/2`, which
is the chi-square law with one degree of freedom. -/
theorem gaussianReal_map_sq :
    (gaussianReal 0 1).map (fun x ↦ x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  sorry

end ProbabilityTheory
