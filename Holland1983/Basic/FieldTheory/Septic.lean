module

public import Mathlib.Data.Complex.Basic
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Solvable

/-! # A septic polynomial that is not solvable by radicals -/

@[expose] public section

namespace Septic

open Polynomial

/-- The polynomial
`X⁷ - 275 X⁶ + 17611 X⁵ - 245617 X⁴ - 2701624 X³ - 55268368 X² + 630825216 X - 1416167424`. -/
noncomputable def septic : ℚ[X] :=
  X ^ 7 - 275 * X ^ 6 + 17611 * X ^ 5 - 245617 * X ^ 4 - 2701624 * X ^ 3 - 55268368 * X ^ 2 +
    630825216 * X - 1416167424

/-- The polynomial `septic` is irreducible over `ℚ`. -/
theorem irreducible_septic : Irreducible septic := by
  sorry

/-- The Galois group of `septic` is not solvable. -/
theorem not_isSolvable_gal_septic : ¬ Group.IsSolvable septic.Gal := by
  sorry

/-- No root of `septic` is solvable by radicals. -/
theorem not_mem_solvableByRad {z : ℂ} (hz : aeval z septic = 0) : z ∉ solvableByRad ℚ ℂ := by
  sorry

end Septic
