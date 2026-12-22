module

public import Holland1983.Basic.Analysis.ProportionalFitting

/-! # Fitting log-linear models of directed graphs (Fienberg and Wasserman 1980, 1981)

Fienberg and Wasserman represent a directed graph whose nodes are divided into subgroups as a
`t × t × 2 × 2` contingency table, and find the maximum likelihood estimates of models with
independent dyads by iterative proportional fitting of the margins that are their sufficient
statistics. This file has the case of the margins `[34]`, `[123]` and `[124]`. -/

@[expose] public section

namespace External.FienbergWasserman1981

open Finset Filter Topology

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- One cycle of iterative proportional fitting of the margins `[34]`, `[123]` and `[124]` of the
table `y`. -/
noncomputable def cycle (y f : K × K × Bool × Bool → ℝ) : K × K × Bool × Bool → ℝ :=
  ProportionalFitting.step (fun c ↦ (c.1, c.2.1, c.2.2.2)) y
    (ProportionalFitting.step (fun c ↦ (c.1, c.2.1, c.2.2.1)) y
      (ProportionalFitting.step (fun c ↦ c.2.2) y f))

/-- Iterative proportional fitting, started from the table of ones, converges to the expected table
of the log-linear model with the margins `[34]`, `[123]` and `[124]`: the table
`A(k, l) B(r, s, k) C(r, s, l)` that has these margins of `y`. -/
theorem tendsto_iterate_cycle {y : K × K × Bool × Bool → ℝ} (hy : ∀ c, 0 ≤ y c)
    {A : Bool → Bool → ℝ} {B C : K → K → Bool → ℝ} (hA : ∀ k l, 0 < A k l)
    (hB : ∀ r s k, 0 ≤ B r s k) (hC : ∀ r s l, 0 ≤ C r s l)
    (h34 : ∀ k l, ∑ r, ∑ s, A k l * B r s k * C r s l = ∑ r, ∑ s, y (r, s, k, l))
    (h123 : ∀ r s k, ∑ l, A k l * B r s k * C r s l = ∑ l, y (r, s, k, l))
    (h124 : ∀ r s l, ∑ k, A k l * B r s k * C r s l = ∑ k, y (r, s, k, l)) (r s : K) (k l : Bool) :
    Tendsto (fun n ↦ (cycle y)^[n] (fun _ ↦ 1) (r, s, k, l)) atTop
      (𝓝 (A k l * B r s k * C r s l)) := by
  sorry

end External.FienbergWasserman1981
