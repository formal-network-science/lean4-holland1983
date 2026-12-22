module

public import Holland1983.ReciprocityEstimation
public import Holland1983.Basic.FieldTheory.Septic

/-! # Section 3.2: the likelihood equations have no solution in closed form

For two blocks of three nodes with `X_{++} = (2, 4; 4, 3)` and `M = 6`, `exp ρ̂` is a root of an
irreducible polynomial of degree 7 with the symmetric group as Galois group. -/

@[expose] public section

namespace Holland1983

open Finset

/-- Two blocks of three nodes. -/
def twoBlocks (i : Fin 6) : Bool := decide (3 ≤ i.1)

/-- **p. 124** (`holland1983:no-closed-form`). The likelihood equations (40) and (41) cannot be
solved in closed form: for some adjacency matrix on two blocks of three nodes, whose maximum
likelihood estimates exist, `exp ρ̂`, the ratio `m̂_rs n̂_rs / (â_rs â_sr)`, cannot be obtained from
the rational numbers by the field operations and roots. -/
theorem no_closed_form :
    ∃ x : AdjArray (Fin 6) Bool, (∃ ρ θ, IsMLE twoBlocks x ρ θ) ∧
      ∀ ρ θ, IsMLE twoBlocks x ρ θ → (Real.exp ρ : ℂ) ∉ solvableByRad ℚ ℂ := by
  sorry

end Holland1983
