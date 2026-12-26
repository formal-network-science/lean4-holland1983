module

public import NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The exponential family with independent dyads (Holland and Leinhardt 1981)

The family of distributions of directed graphs with pair-level dependence, whose dyads are
independent and have mutual, asymmetric and null probabilities `m_ij`, `a_ij`, `a_ji`, `n_ij`, in
its natural parameters `ρ_ij = log (m_ij n_ij / (a_ij a_ji))` and `θ_ij = log (a_ij / n_ij)`, and
the `p₁` distribution, in which `ρ_ij = ρ` and `θ_ij = θ + α_i + β_j`. -/

@[expose] public section

namespace External.HollandLeinhardt1981

open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `exp (∑_{i < j} ρ_ij x_ij x_ji + ∑_{i ≠ j} θ_ij x_ij)`, the weight of the directed graph `x` in
the exponential family with independent dyads. -/
noncomputable def dyadWeight (ρ θ : V → V → ℝ) (x : V → V → Bool) : ℝ :=
  Real.exp (∑ i, ∑ j with i < j, ρ i j * ((x i j).toNat * (x j i).toNat) +
    ∑ i, ∑ j with j ≠ i, θ i j * (x i j).toNat)

/-- The factor of the dyad `i < j`, with `x_ij = k` and `x_ji = l`, in the weight of a directed
graph. -/
noncomputable def dyadFactor (ρ θ : V → V → ℝ) (i j : V) (k l : Bool) : ℝ :=
  Real.exp (ρ i j * (k.toNat * l.toNat) + θ i j * k.toNat + θ j i * l.toNat)

/-- The weight of a directed graph is a product over the dyads. -/
theorem dyadWeight_eq_prod (ρ θ : V → V → ℝ) (x : V → V → Bool) :
    dyadWeight ρ θ x = ∏ i, ∏ j with i < j, dyadFactor ρ θ i j (x i j) (x j i) := by
  simp only [dyadWeight, dyadFactor, Fintype.sum_ne_eq_sum_lt, ← sum_add_distrib, Real.exp_sum,
    add_assoc]

omit [Fintype V] [LinearOrder V] in
/-- The sum of the factors of a dyad over its four values. -/
theorem sum_dyadFactor (ρ θ : V → V → ℝ) (i j : V) :
    ∑ p : Bool × Bool, dyadFactor ρ θ i j p.1 p.2 =
      1 + Real.exp (θ i j) + Real.exp (θ j i) + Real.exp (ρ i j + θ i j + θ j i) := by
  simp only [dyadFactor, Fintype.sum_prod_type, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false,
    Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero, zero_add, Real.exp_zero]
  ring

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

/-- The `p₁` weight is the weight in the exponential family with independent dyads with `ρ_ij = ρ`
and `θ_ij = θ + α_i + β_j`. -/
theorem p1Weight_eq_dyadWeight (ρ θ : ℝ) (α β : V → ℝ) {x : V → V → Bool}
    (hx : ∀ i, x i i = false) :
    p1Weight ρ θ α β x = dyadWeight (fun _ _ ↦ ρ) (fun i j ↦ θ + α i + β j) x := by
  have h1 : ∀ i, ∑ j with j ≠ i, (θ + α i + β j) * ((x i j).toNat : ℝ) =
      ∑ j, (θ + α i + β j) * ((x i j).toNat : ℝ) := by
    intro i
    rw [sum_filter_of_ne]
    rintro j - hj rfl
    simp [hx] at hj
  rw [p1Weight, dyadWeight, sum_congr rfl fun i _ ↦ h1 i]
  simp only [add_mul, sum_add_distrib, mul_sum, Nat.cast_sum,
    Nat.cast_mul, add_assoc]
  rw [sum_comm (f := fun j i ↦ β j * ((x i j).toNat : ℝ))]

/-- The `p₁` distribution is the exponential family with independent dyads with `ρ_ij = ρ` and
`θ_ij = θ + α_i + β_j`. -/
theorem p1Prob_eq_dyadProb (ρ θ : ℝ) (α β : V → ℝ) {x : V → V → Bool} (hx : ∀ i, x i i = false) :
    p1Prob ρ θ α β x = dyadProb (fun _ _ ↦ ρ) (fun i j ↦ θ + α i + β j) x := by
  rw [p1Prob, dyadProb, p1Weight_eq_dyadWeight ρ θ α β hx]
  congr 1
  exact sum_congr rfl fun y hy ↦ p1Weight_eq_dyadWeight ρ θ α β (mem_filter_univ _ |>.1 hy)

/-- The normalizing constant of the exponential family with independent dyads is the product over
the dyads of `1 + exp θ_ij + exp θ_ji + exp (ρ_ij + θ_ij + θ_ji)`. -/
theorem sum_dyadWeight (ρ θ : V → V → ℝ) :
    ∑ y : V → V → Bool with ∀ i, y i i = false, dyadWeight ρ θ y =
      ∏ i, ∏ j with i < j,
        (1 + Real.exp (θ i j) + Real.exp (θ j i) + Real.exp (ρ i j + θ i j + θ j i)) := by
  rw [sum_subtype (p := fun y : V → V → Bool ↦ ∀ i, y i i = false) (F := inferInstance) _ (by simp)]
  simp only [dyadWeight_eq_prod, Fintype.sum_prod_dyads, sum_dyadFactor]

/-- In the exponential family with independent dyads the probability of a directed graph is the
product over the dyads of their probabilities. -/
theorem dyadProb_eq_prod (ρ θ : V → V → ℝ) (x : V → V → Bool) :
    dyadProb ρ θ x = ∏ i, ∏ j with i < j, dyadFactor ρ θ i j (x i j) (x j i) /
      (1 + Real.exp (θ i j) + Real.exp (θ j i) + Real.exp (ρ i j + θ i j + θ j i)) := by
  rw [dyadProb, sum_dyadWeight, dyadWeight_eq_prod]
  simp only [prod_div_distrib]

/-- For a dyad with probabilities `m`, `a`, `a'`, `n` of `(1, 1)`, `(1, 0)`, `(0, 1)`, `(0, 0)`, the
parameter `ρ = log (m n / (a a'))` is positive if and only if the conditional probability
`m / (m + a)` of a tie from `j` to `i`, given one from `i` to `j`, is larger than its
probability `m + a'`. -/
theorem rho_pos_iff {m a a' n : ℝ} (hm : 0 < m) (ha : 0 < a) (ha' : 0 < a') (hn : 0 < n)
    (h : m + a + a' + n = 1) : 0 < Real.log (m * n / (a * a')) ↔ m + a' < m / (m + a) := by
  have hn' : n = 1 - m - a - a' := by linarith
  rw [Real.log_pos_iff (by positivity), one_lt_div (by positivity), lt_div_iff₀ (by positivity),
    hn']
  constructor <;> intro h1 <;> nlinarith

end External.HollandLeinhardt1981
