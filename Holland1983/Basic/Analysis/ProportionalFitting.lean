module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Convergence of iterative proportional fitting

A table `y ≥ 0` on a finite set of cells has the margins `∑_{c j = v} y_j` over the fibres of a map
`c`. Iterative proportional fitting runs through the maps `c 0, c 1, …`, a sequence with a period, and
at each step scales the current table so that its margins over the fibres of the current map become
those of `y`. It converges, from any positive table, to a table that has all the margins of `y`; the
argument is that of Csiszár's I-projections (Ann. Probab. 3 (1975)): the divergence from any table with
the margins of `y` decreases by the divergence of the margins. -/

@[expose] public section

namespace ProportionalFitting

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] {κ : ℕ → Type*} [∀ n, DecidableEq (κ n)]

/-- One step of iterative proportional fitting: the table `f` scaled so that its sums over the fibres
of `c` become those of the table `y`. -/
noncomputable def step {ν : Type*} [DecidableEq ν] (c : ι → ν) (y f : ι → ℝ) (i : ι) : ℝ :=
  f i * ((∑ j with c j = c i, y j) / ∑ j with c j = c i, f j)

/-- **Convergence of iterative proportional fitting.** The tables `f n` converge to a nonnegative
table with the margins of `y` over the fibres of all the maps `c n`. -/
theorem exists_tendsto {c : ∀ n, ι → κ n} {m : ℕ} (hm : 0 < m)
    (hc : ∀ n i j, c (n + m) i = c (n + m) j ↔ c n i = c n j) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {f : ℕ → ι → ℝ} (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) :
    ∃ g : ι → ℝ, (∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) ∧ (∀ i, 0 ≤ g i) ∧
      ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j := by
  sorry

/-- The limit of iterative proportional fitting is the table with the margins of `y` in the
log-linear model, when there is one: a table `g`, zero on the cells of the margins of `y` that are zero
and otherwise `f 0` times a product of functions of the `c n`. -/
theorem tendsto_of_logLinear {c : ∀ n, ι → κ n} {m : ℕ} (hm : 0 < m)
    (hc : ∀ n i j, c (n + m) i = c (n + m) j ↔ c n i = c n j) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {f : ℕ → ι → ℝ} (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n))
    {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j)
    {u : ∀ n, κ n → ℝ} (hu : ∀ i, g i ≠ 0 → g i = f 0 i * Real.exp (∑ n ∈ range m, u n (c n i)))
    (hz : ∀ i, g i = 0 → ∃ n, ∑ j with c n j = c n i, y j = 0) (i : ι) :
    Tendsto (fun n ↦ f n i) atTop (𝓝 (g i)) := by
  sorry

end ProportionalFitting
