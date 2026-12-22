module

public import Mathlib.Probability.UniformOn

/-! # The expected number of mutual ties given the out-degrees (Holland and Leinhardt 1981)

When all the adjacency matrices with the given out-degrees are equally likely (Moreno's null model),
the expected number of mutual pairs is `∑_{i < j} d_i d_j / (g - 1)²`. -/

@[expose] public section

namespace External.HollandLeinhardt1981

open MeasureTheory ProbabilityTheory Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The adjacency matrices without loops whose row sums are the out-degrees `d`. -/
def withOutDegrees (d : V → ℕ) : Finset (V → V → Bool) :=
  {x | (∀ i, x i i = false) ∧ ∀ i, ∑ j, (x i j).toNat = d i}

/-- The number of unordered pairs `{i, j}` with `x_ij = x_ji = 1`. -/
def mutualPairs (x : V → V → Bool) : ℕ :=
  #{e : V × V | e.1 < e.2 ∧ x e.1 e.2 = true ∧ x e.2 e.1 = true}

/-- The expected number of mutual pairs when all the adjacency matrices with out-degrees `d` are
equally likely: each row is a uniform choice of `d_i` of the `g - 1` other nodes, and the rows are
independent. -/
theorem expected_mutualPairs {d : V → ℕ} (hd : ∀ i, d i ≤ Fintype.card V - 1) :
    (∑ x ∈ withOutDegrees d, (mutualPairs x : ℝ)) / #(withOutDegrees d) =
      ∑ i, ∑ j with i < j, (d i * d j : ℝ) / (Fintype.card V - 1) ^ 2 := by
  sorry

end External.HollandLeinhardt1981
