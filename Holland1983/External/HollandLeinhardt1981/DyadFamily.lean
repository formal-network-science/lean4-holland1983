module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The exponential family with independent dyads (Holland and Leinhardt 1981)

The family of distributions of directed graphs with pair-level dependence, whose dyads are
independent and have mutual, asymmetric and null probabilities `m_ij`, `a_ij`, `a_ji`, `n_ij`, in
its natural parameters `ρ_ij = log (m_ij n_ij / (a_ij a_ji))` and `θ_ij = log (a_ij / n_ij)`, and the
`p₁` distribution, in which `ρ_ij = ρ` and `θ_ij = θ + α_i + β_j`. -/

@[expose] public section

namespace External.HollandLeinhardt1981

open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `exp (∑_{i < j} ρ_ij x_ij x_ji + ∑_{i ≠ j} θ_ij x_ij)`, the weight of the directed graph `x` in
the exponential family with independent dyads. -/
noncomputable def dyadWeight (ρ θ : V → V → ℝ) (x : V → V → Bool) : ℝ :=
  Real.exp (∑ i, ∑ j with i < j, ρ i j * ((x i j).toNat * (x j i).toNat) +
    ∑ i, ∑ j with j ≠ i, θ i j * (x i j).toNat)

/-- The probability function of the exponential family with independent dyads. -/
noncomputable def dyadProb (ρ θ : V → V → ℝ) (x : V → V → Bool) : ℝ :=
  dyadWeight ρ θ x / ∑ y : V → V → Bool with ∀ i, y i i = false, dyadWeight ρ θ y

/-- The weight `exp (ρ m + θ x_{++} + ∑_i α_i x_{i+} + ∑_j β_j x_{+j})` of the `p₁` distribution,
where `m` is the number of mutual pairs. -/
noncomputable def p1Weight (ρ θ : ℝ) (α β : V → ℝ) (x : V → V → Bool) : ℝ :=
  Real.exp (ρ * (∑ i, ∑ j with i < j, (x i j).toNat * (x j i).toNat : ℕ) +
    θ * (∑ i, ∑ j, (x i j).toNat : ℕ) + ∑ i, α i * (∑ j, (x i j).toNat : ℕ) +
    ∑ j, β j * (∑ i, (x i j).toNat : ℕ))

/-- The probability function of the `p₁` distribution. -/
noncomputable def p1Prob (ρ θ : ℝ) (α β : V → ℝ) (x : V → V → Bool) : ℝ :=
  p1Weight ρ θ α β x / ∑ y : V → V → Bool with ∀ i, y i i = false, p1Weight ρ θ α β y

/-- The `p₁` distribution is the exponential family with independent dyads with `ρ_ij = ρ` and
`θ_ij = θ + α_i + β_j`. -/
theorem p1Prob_eq_dyadProb (ρ θ : ℝ) (α β : V → ℝ) {x : V → V → Bool} (hx : ∀ i, x i i = false) :
    p1Prob ρ θ α β x = dyadProb (fun _ _ ↦ ρ) (fun i j ↦ θ + α i + β j) x := by
  sorry

/-- The normalizing constant of the exponential family with independent dyads is the product over
the dyads of `1 + exp θ_ij + exp θ_ji + exp (ρ_ij + θ_ij + θ_ji)`. -/
theorem sum_dyadWeight (ρ θ : V → V → ℝ) :
    ∑ y : V → V → Bool with ∀ i, y i i = false, dyadWeight ρ θ y =
      ∏ i, ∏ j with i < j,
        (1 + Real.exp (θ i j) + Real.exp (θ j i) + Real.exp (ρ i j + θ i j + θ j i)) := by
  sorry

/-- For a dyad with probabilities `m`, `a`, `a'`, `n` of `(1, 1)`, `(1, 0)`, `(0, 1)`, `(0, 0)`, the
parameter `ρ = log (m n / (a a'))` is positive if and only if the conditional probability `m / (m + a)`
of a tie from `j` to `i`, given one from `i` to `j`, is larger than its probability `m + a'`. -/
theorem rho_pos_iff {m a a' n : ℝ} (hm : 0 < m) (ha : 0 < a) (ha' : 0 < a') (hn : 0 < n)
    (h : m + a + a' + n = 1) : 0 < Real.log (m * n / (a * a')) ↔ m + a' < m / (m + a) := by
  sorry

end External.HollandLeinhardt1981
