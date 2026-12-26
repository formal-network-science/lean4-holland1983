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
private def marginMap (m : Fin 3) (c : K × K × Bool × Bool) :
    Option (K × K) × Option Bool × Option Bool :=
  match m with
  | 0 => (none, some c.2.2.1, some c.2.2.2)
  | 1 => (some (c.1, c.2.1), some c.2.2.1, none)
  | 2 => (some (c.1, c.2.1), none, some c.2.2.2)

private theorem cycle_eq (y : K × K × Bool × Bool → ℝ) :
    cycle y = ProportionalFitting.cycle marginMap y := by
  funext f
  rw [cycle, ProportionalFitting.cycle, show List.finRange 3 = [0, 1, 2] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [ProportionalFitting.step_congr (c := fun c ↦ c.2.2) (c' := marginMap 0)
      (by simp [marginMap, Prod.ext_iff]),
    ProportionalFitting.step_congr (c := fun c ↦ (c.1, c.2.1, c.2.2.1)) (c' := marginMap 1)
      (by simp [marginMap, and_assoc]),
    ProportionalFitting.step_congr (c := fun c ↦ (c.1, c.2.1, c.2.2.2)) (c' := marginMap 2)
      (by simp [marginMap, and_assoc])]

private theorem sum_fibre_zero (t : K × K × Bool × Bool → ℝ) (r s : K) (k l : Bool) :
    ∑ j with marginMap 0 j = marginMap 0 (r, s, k, l), t j = ∑ r, ∑ s, t (r, s, k, l) := by
  simp [marginMap, sum_filter, Fintype.sum_prod_type, ite_and]

private theorem sum_fibre_one (t : K × K × Bool × Bool → ℝ) (r s : K) (k l : Bool) :
    ∑ j with marginMap 1 j = marginMap 1 (r, s, k, l), t j = ∑ l, t (r, s, k, l) := by
  cases k <;> simp [marginMap, sum_filter, Fintype.sum_prod_type, ite_and]

private theorem sum_fibre_two (t : K × K × Bool × Bool → ℝ) (r s : K) (k l : Bool) :
    ∑ j with marginMap 2 j = marginMap 2 (r, s, k, l), t j = ∑ k, t (r, s, k, l) := by
  simp [marginMap, sum_filter, Fintype.sum_prod_type, ite_and]

/-- Two tables have the same margins over the fibres of all the maps of a cycle when they have the
same margins `[34]`, `[123]` and `[124]`. -/
private theorem margins_eq {t y : K × K × Bool × Bool → ℝ}
    (h34 : ∀ k l, ∑ r, ∑ s, t (r, s, k, l) = ∑ r, ∑ s, y (r, s, k, l))
    (h123 : ∀ r s k, ∑ l, t (r, s, k, l) = ∑ l, y (r, s, k, l))
    (h124 : ∀ r s l, ∑ k, t (r, s, k, l) = ∑ k, y (r, s, k, l)) (m : Fin 3)
    (i : K × K × Bool × Bool) :
    ∑ j with marginMap m j = marginMap m i, t j = ∑ j with marginMap m j = marginMap m i, y j := by
  obtain ⟨r, s, k, l⟩ := i
  fin_cases m
  · exact (sum_fibre_zero t r s k l).trans ((h34 k l).trans (sum_fibre_zero y r s k l).symm)
  · exact (sum_fibre_one t r s k l).trans ((h123 r s k).trans (sum_fibre_one y r s k l).symm)
  · exact (sum_fibre_two t r s k l).trans ((h124 r s l).trans (sum_fibre_two y r s k l).symm)

/-- Iterative proportional fitting of the margins `[34]`, `[123]` and `[124]`, started from the
table of ones, converges to a table that has these margins of `y`. -/
theorem exists_tendsto_iterate_cycle {y : K × K × Bool × Bool → ℝ} (hy : ∀ c, 0 ≤ y c) :
    ∃ g : K × K × Bool × Bool → ℝ,
      (∀ c, Tendsto (fun n ↦ (cycle y)^[n] (fun _ ↦ 1) c) atTop (𝓝 (g c))) ∧ (∀ c, 0 ≤ g c) ∧
      (∀ k l, ∑ r, ∑ s, g (r, s, k, l) = ∑ r, ∑ s, y (r, s, k, l)) ∧
      (∀ r s k, ∑ l, g (r, s, k, l) = ∑ l, y (r, s, k, l)) ∧
      ∀ r s l, ∑ k, g (r, s, k, l) = ∑ k, y (r, s, k, l) := by
  obtain ⟨g, hg, hg0, hgy⟩ := ProportionalFitting.exists_tendsto (c := marginMap) hy
    fun _ ↦ one_pos
  rw [← cycle_eq] at hg
  refine ⟨g, tendsto_pi_nhds.1 hg, hg0, fun k l ↦ ?_, fun r s k ↦ ?_, fun r s l ↦ ?_⟩
  · rcases isEmpty_or_nonempty K with hK | ⟨⟨r⟩⟩
    · simp
    simpa only [sum_fibre_zero] using hgy 0 (r, r, k, l)
  · simpa only [sum_fibre_one] using hgy 1 (r, s, k, true)
  · simpa only [sum_fibre_two] using hgy 2 (r, s, true, l)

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
  let u (m : Fin 3) (v : Option (K × K) × Option Bool × Option Bool) : ℝ :=
    match m, v with
    | 0, (_, some k, some l) => Real.log (A k l)
    | 1, (some (r, s), some k, _) => Real.log (B r s k)
    | 2, (some (r, s), _, some l) => Real.log (C r s l)
    | _, _ => 0
  rw [cycle_eq]
  refine tendsto_pi_nhds.1 (ProportionalFitting.tendsto_of_logLinear hy (fun _ ↦ one_pos) hg0 hgy
    (u := u) ?_ ?_) (r, s, k, l)
  · rintro ⟨r, s, k, l⟩ h
    have hB' : B r s k ≠ 0 := fun h' ↦ h (by simp [hgdef, h'])
    have hC' : C r s l ≠ 0 := fun h' ↦ h (by simp [hgdef, h'])
    have h1 : ∑ m, u m (marginMap m (r, s, k, l)) =
        Real.log (A k l) + Real.log (B r s k) + Real.log (C r s l) := by
      simp [Fin.sum_univ_three, marginMap, u]
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log (hA k l),
      Real.exp_log ((hB r s k).lt_of_ne hB'.symm), Real.exp_log ((hC r s l).lt_of_ne hC'.symm)]
    simp [hgdef]
  · rintro ⟨r, s, k, l⟩ h
    rcases mul_eq_zero.1 h with h | h
    · have h' : B r s k = 0 := (mul_eq_zero.1 h).resolve_left (hA k l).ne'
      exact ⟨1, by rw [sum_fibre_one, ← h123, h']; simp⟩
    · have h' : C r s l = 0 := h
      exact ⟨2, by rw [sum_fibre_two, ← h124, h']; simp⟩

end External.FienbergWasserman1981
