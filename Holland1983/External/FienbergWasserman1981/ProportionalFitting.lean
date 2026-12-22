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

/-- The maps of a cycle on the cells `(r, s, k, l)`: `(k, l)`, `(r, s, k)` and `(r, s, l)`, with
values in one type. -/
private def marginMap (n : ℕ) (c : K × K × Bool × Bool) :
    Option (K × K) × Option Bool × Option Bool :=
  if n % 3 = 0 then (none, some c.2.2.1, some c.2.2.2)
  else if n % 3 = 1 then (some (c.1, c.2.1), some c.2.2.1, none)
  else (some (c.1, c.2.1), none, some c.2.2.2)

omit [Fintype K] [DecidableEq K] in
private theorem marginMap_add_three (n : ℕ) :
    (marginMap (n + 3) : K × K × Bool × Bool → _) = marginMap n := by
  funext c
  simp only [marginMap, Nat.add_mod_right]

omit [Fintype K] [DecidableEq K] in
private theorem marginMap_zero_iff (n : ℕ) (i j : K × K × Bool × Bool) :
    marginMap (3 * n) i = marginMap (3 * n) j ↔ i.2.2 = j.2.2 := by
  simp [marginMap, Prod.ext_iff]

omit [Fintype K] [DecidableEq K] in
private theorem marginMap_one_iff (n : ℕ) (i j : K × K × Bool × Bool) :
    marginMap (3 * n + 1) i = marginMap (3 * n + 1) j ↔
      (i.1, i.2.1, i.2.2.1) = (j.1, j.2.1, j.2.2.1) := by
  simp [marginMap, Nat.add_mod, and_assoc]

omit [Fintype K] [DecidableEq K] in
private theorem marginMap_two_iff (n : ℕ) (i j : K × K × Bool × Bool) :
    marginMap (3 * n + 2) i = marginMap (3 * n + 2) j ↔
      (i.1, i.2.1, i.2.2.2) = (j.1, j.2.1, j.2.2.2) := by
  simp [marginMap, Nat.add_mod, and_assoc]

/-- The tables after each step, from the table of ones. -/
private noncomputable def stepSeq (y : K × K × Bool × Bool → ℝ) : ℕ → K × K × Bool × Bool → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => ProportionalFitting.step (marginMap n) y (stepSeq y n)

private theorem stepSeq_three_mul (y : K × K × Bool × Bool → ℝ) (n : ℕ) :
    stepSeq y (3 * n) = (cycle y)^[n] (fun _ ↦ 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, cycle,
      show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, stepSeq, stepSeq, stepSeq,
      ProportionalFitting.step_congr (marginMap_zero_iff n),
      ProportionalFitting.step_congr (marginMap_one_iff n),
      ProportionalFitting.step_congr (marginMap_two_iff n)]

private theorem tendsto_cycle_of_stepSeq {y : K × K × Bool × Bool → ℝ} {c : K × K × Bool × Bool}
    {a : ℝ} (h : Tendsto (fun n ↦ stepSeq y n c) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (cycle y)^[n] (fun _ ↦ 1) c) atTop (𝓝 a) := by
  simp only [← stepSeq_three_mul]
  exact h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 3))

private theorem sum_fibre_zero (n : ℕ) (t : K × K × Bool × Bool → ℝ) (r s : K) (k l : Bool) :
    ∑ j with marginMap (3 * n) j = marginMap (3 * n) (r, s, k, l), t j =
      ∑ r, ∑ s, t (r, s, k, l) := by
  simp only [sum_filter, marginMap_zero_iff, Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true]

private theorem sum_fibre_one (n : ℕ) (t : K × K × Bool × Bool → ℝ) (r s : K) (k l : Bool) :
    ∑ j with marginMap (3 * n + 1) j = marginMap (3 * n + 1) (r, s, k, l), t j =
      ∑ l, t (r, s, k, l) := by
  simp only [sum_filter, marginMap_one_iff, Fintype.sum_prod_type, Prod.mk.injEq, ite_and,
    sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

private theorem sum_fibre_two (n : ℕ) (t : K × K × Bool × Bool → ℝ) (r s : K) (k l : Bool) :
    ∑ j with marginMap (3 * n + 2) j = marginMap (3 * n + 2) (r, s, k, l), t j =
      ∑ k, t (r, s, k, l) := by
  simp only [sum_filter, marginMap_two_iff, Fintype.sum_prod_type, Prod.mk.injEq, ite_and,
    sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]

/-- Two tables have the same margins over the fibres of all the maps of a cycle when they have the
same margins `[34]`, `[123]` and `[124]`. -/
private theorem margins_eq {t y : K × K × Bool × Bool → ℝ}
    (h34 : ∀ k l, ∑ r, ∑ s, t (r, s, k, l) = ∑ r, ∑ s, y (r, s, k, l))
    (h123 : ∀ r s k, ∑ l, t (r, s, k, l) = ∑ l, y (r, s, k, l))
    (h124 : ∀ r s l, ∑ k, t (r, s, k, l) = ∑ k, y (r, s, k, l)) (n : ℕ)
    (i : K × K × Bool × Bool) :
    ∑ j with marginMap n j = marginMap n i, t j = ∑ j with marginMap n j = marginMap n i, y j := by
  obtain ⟨r, s, k, l⟩ := i
  obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 :=
    ⟨n / 3, by omega⟩
  · rw [sum_fibre_zero, sum_fibre_zero, h34]
  · rw [sum_fibre_one, sum_fibre_one, h123]
  · rw [sum_fibre_two, sum_fibre_two, h124]

/-- Iterative proportional fitting of the margins `[34]`, `[123]` and `[124]`, started from the
table of ones, converges to a table that has these margins of `y`. -/
theorem exists_tendsto_iterate_cycle {y : K × K × Bool × Bool → ℝ} (hy : ∀ c, 0 ≤ y c) :
    ∃ g : K × K × Bool × Bool → ℝ,
      (∀ c, Tendsto (fun n ↦ (cycle y)^[n] (fun _ ↦ 1) c) atTop (𝓝 (g c))) ∧ (∀ c, 0 ≤ g c) ∧
      (∀ k l, ∑ r, ∑ s, g (r, s, k, l) = ∑ r, ∑ s, y (r, s, k, l)) ∧
      (∀ r s k, ∑ l, g (r, s, k, l) = ∑ l, y (r, s, k, l)) ∧
      ∀ r s l, ∑ k, g (r, s, k, l) = ∑ k, y (r, s, k, l) := by
  obtain ⟨g, hg, hg0, hgy⟩ := ProportionalFitting.exists_tendsto (c := fun n ↦ marginMap n)
    (m := 3) (by norm_num) (fun n i j ↦ by rw [marginMap_add_three]) hy (f := stepSeq y)
    (fun _ ↦ one_pos) (fun _ ↦ rfl)
  refine ⟨g, fun c ↦ tendsto_cycle_of_stepSeq (hg c), hg0, fun k l ↦ ?_, fun r s k ↦ ?_,
    fun r s l ↦ ?_⟩
  · rcases isEmpty_or_nonempty K with hK | ⟨⟨r⟩⟩
    · simp
    have := hgy (3 * 0) (r, r, k, l)
    rwa [sum_fibre_zero, sum_fibre_zero] at this
  · have := hgy (3 * 0 + 1) (r, s, k, true)
    rwa [sum_fibre_one, sum_fibre_one] at this
  · have := hgy (3 * 0 + 2) (r, s, true, l)
    rwa [sum_fibre_two, sum_fibre_two] at this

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
  set g : K × K × Bool × Bool → ℝ :=
    fun c ↦ A c.2.2.1 c.2.2.2 * B c.1 c.2.1 c.2.2.1 * C c.1 c.2.1 c.2.2.2 with hgdef
  have hg0 (c : K × K × Bool × Bool) : 0 ≤ g c :=
    mul_nonneg (mul_nonneg (hA _ _).le (hB _ _ _)) (hC _ _ _)
  have hgy := margins_eq (t := g) (y := y) h34 h123 h124
  let u (n : ℕ) (v : Option (K × K) × Option Bool × Option Bool) : ℝ :=
    match n, v with
    | 0, (_, some k, some l) => Real.log (A k l)
    | 1, (some (r, s), some k, _) => Real.log (B r s k)
    | 2, (some (r, s), _, some l) => Real.log (C r s l)
    | _, _ => 0
  refine tendsto_cycle_of_stepSeq (c := (r, s, k, l)) (ProportionalFitting.tendsto_of_logLinear
    (c := fun n ↦ marginMap n) (m := 3) (by norm_num) (fun n i j ↦ by rw [marginMap_add_three]) hy
    (f := stepSeq y) (fun _ ↦ one_pos) (fun _ ↦ rfl) hg0 hgy (u := u) ?_ ?_ _)
  · rintro ⟨r, s, k, l⟩ h
    have hB' : B r s k ≠ 0 := fun h' ↦ h (by simp [hgdef, h'])
    have hC' : C r s l ≠ 0 := fun h' ↦ h (by simp [hgdef, h'])
    have h1 : ∑ n ∈ range 3, u n (marginMap n (r, s, k, l)) =
        Real.log (A k l) + Real.log (B r s k) + Real.log (C r s l) := by
      simp [sum_range_succ, marginMap, u]
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log (hA k l),
      Real.exp_log ((hB r s k).lt_of_ne hB'.symm), Real.exp_log ((hC r s l).lt_of_ne hC'.symm)]
    simp [hgdef, stepSeq]
  · rintro ⟨r, s, k, l⟩ h
    rcases mul_eq_zero.1 h with h | h
    · have h' : B r s k = 0 := (mul_eq_zero.1 h).resolve_left (hA k l).ne'
      refine ⟨3 * 0 + 1, ?_⟩
      rw [sum_fibre_one, ← h123, h']
      simp
    · have h' : C r s l = 0 := h
      refine ⟨3 * 0 + 2, ?_⟩
      rw [sum_fibre_two, ← h124, h']
      simp

end External.FienbergWasserman1981
