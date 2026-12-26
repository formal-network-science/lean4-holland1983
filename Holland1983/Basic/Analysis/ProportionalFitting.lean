module

public import NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Convergence of iterative proportional fitting

A table `y ≥ 0` on a finite set of cells has the margins `∑_{c m j = v} y_j` over the fibres of the
maps `c m`, `m : Fin k`. Iterative proportional fitting runs through the maps in cycles, and at each
step scales the current table so that its margins over the fibres of the current map become those of
`y`. It converges, from any positive table, to a table that has all the margins of `y`.

This is generalized iterative scaling (`GeneralizedIterativeScaling`) for the constraints with the
coefficients `1` on a fibre and `0` elsewhere, whose convergence holds for tables `y` with zeros. -/

@[expose] public section

namespace ProportionalFitting

open Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- One step of iterative proportional fitting: the table `f` scaled so that its sums over the
fibres of `c` become those of the table `y`. -/
noncomputable def step {ν : Type*} [DecidableEq ν] (c : ι → ν) (y f : ι → ℝ) (i : ι) : ℝ :=
  f i * ((∑ j with c j = c i, y j) / ∑ j with c j = c i, f j)

/-- The step depends on the map only through its fibres. -/
theorem step_congr {ν ν' : Type*} [DecidableEq ν] [DecidableEq ν'] {c : ι → ν} {c' : ι → ν'}
    (h : ∀ i j, c i = c j ↔ c' i = c' j) (y f : ι → ℝ) : step c y f = step c' y f := by
  funext i
  simp only [step, h]

variable {k : ℕ} {κ : Fin k → Type*} [∀ m, DecidableEq (κ m)] {c : (m : Fin k) → ι → κ m}
  {y f : ι → ℝ}

/-- One cycle of iterative proportional fitting: the steps for the maps `c 0, …, c (k - 1)`, in this
order. -/
noncomputable def cycle (c : (m : Fin k) → ι → κ m) (y f : ι → ℝ) : ι → ℝ :=
  (List.finRange k).foldl (fun f m ↦ step (c m) y f) f

/-- A cycle does not change when the current table is multiplied by a constant. -/
private theorem cycle_smul [NeZero k] {a : ℝ} (ha : a ≠ 0) :
    cycle c y (fun i ↦ a * f i) = cycle c y f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  simp only [cycle, List.finRange_succ, List.foldl_cons]
  congr 1
  funext i
  simp only [step, ← mul_sum]
  field_simp

/-- A cycle for the table `y = 0` gives the table zero. -/
private theorem cycle_zero [NeZero k] : cycle c (fun _ ↦ 0) f = fun _ ↦ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have h (m) (f : ι → ℝ) : step (c m) (fun _ ↦ 0) f = fun _ ↦ 0 := by
    funext i
    simp [step]
  simp only [cycle, List.finRange_succ, List.foldl_cons, h]
  exact List.foldl_fixed' (fun _ ↦ rfl) _

variable [∀ m, Fintype (κ m)]

/-- The coefficients of the constraints: `1` on the fibre of `r`. -/
private def coef (c : (m : Fin k) → ι → κ m) (m : Fin k) (r : κ m) (i : ι) : ℝ :=
  if c m i = r then 1 else 0

omit [∀ m, Fintype (κ m)] in
private theorem sum_coef_mul (m : Fin k) (r : κ m) (z : ι → ℝ) :
    ∑ i, coef c m r i * z i = ∑ i with c m i = r, z i := by
  simp [coef, sum_filter]

/-- A cycle is one of generalized iterative scaling. -/
private theorem cycle_eq :
    cycle c y = GeneralizedIterativeScaling.cycle (coef c)
      (fun m q r ↦ ∑ i, coef c m r i * q i) y := by
  have h (m) (f : ι → ℝ) : step (c m) y f = GeneralizedIterativeScaling.step (coef c m)
      (fun q r ↦ ∑ i, coef c m r i * q i) y f := by
    funext i
    rw [step, GeneralizedIterativeScaling.step, prod_eq_single (c m i)]
    · simp only [sum_coef_mul]
      simp [coef]
    · intro r _ hr
      simp [coef, hr.symm]
    · simp
  funext f
  simp only [cycle, GeneralizedIterativeScaling.cycle, h]

private theorem isScheme (hy : ∀ i, 0 ≤ y i) (m₀ : Fin k) :
    GeneralizedIterativeScaling.IsScheme (coef c) (fun m q r ↦ ∑ i, coef c m r i * q i) y m₀ where
  nonneg m r i := by unfold coef; positivity
  sum_eq_one m i := by simp [coef]
  solution_nonneg := hy
  le_denominator _ _ _ _ _ := le_rfl
  sum_denominator_le m q _ hq := by
    simpa only [sum_coef_mul, sum_fiberwise] using hq
  denominator_eq _ _ := rfl

/-- A table whose margins over the fibres of `c m` are zero is orthogonal to the functions that are
constant on these fibres. -/
private theorem sum_mul_comp_eq_zero {m : Fin k} {w : ι → ℝ}
    (hw : ∀ r, ∑ i, coef c m r i * w i = 0) (φ : κ m → ℝ) : ∑ i, w i * φ (c m i) = 0 := by
  rw [← sum_fiberwise univ (c m)]
  refine sum_eq_zero fun r _ ↦ ?_
  rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], ← sum_mul, ← sum_coef_mul, hw, zero_mul]

/-- The convergence for a table `y` that is not zero, with positive tables of the log-linear family
of the start that tend to the limit: the logarithms of their ratios to `f` are orthogonal to the
tables whose margins are zero. -/
private theorem exists_tendsto_family [NeZero k] (hy : ∀ i, 0 ≤ y i) (hf : ∀ i, 0 < f i)
    (h0 : 0 < ∑ i, y i) :
    ∃ g : ι → ℝ, (∀ i, 0 ≤ g i) ∧ (∀ m r, ∑ i, coef c m r i * g i = ∑ i, coef c m r i * y i) ∧
      Tendsto (fun n ↦ (cycle c y)^[n] f) atTop (𝓝 g) ∧
      ∃ p : ℕ → ι → ℝ, (∀ n i, 0 < p n i) ∧ Tendsto p atTop (𝓝 g) ∧
        ∀ n (w : ι → ℝ), (∀ m r, ∑ i, coef c m r i * w i = 0) →
          ∑ i, w i * (Real.log (p n i) - Real.log (f i)) = 0 := by
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0.ne'
  have hs : 0 < ∑ i, f i := sum_pos (fun i _ ↦ hf i) ⟨i₀, mem_univ i₀⟩
  -- the start is scaled to the total of `y`
  set a : ℝ := (∑ i, y i) / ∑ i, f i with ha
  have ha0 : 0 < a := div_pos h0 hs
  obtain ⟨g, hg, hgy, hlim, p, hp, hpg, hpw, -⟩ := GeneralizedIterativeScaling.exists_tendsto
    (isScheme (c := c) hy 0) (q₀ := fun i ↦ a * f i) (fun i ↦ mul_pos ha0 (hf i))
    (by rw [← mul_sum, ha, div_mul_cancel₀ _ hs.ne'])
  refine ⟨g, hg, hgy, (tendsto_add_atTop_iff_nat 1).1 ?_, p, hp, hpg, fun n w hw ↦ ?_⟩
  · rw [← cycle_eq] at hlim
    simpa only [Function.iterate_succ_apply, cycle_smul ha0.ne'] using
      (tendsto_add_atTop_iff_nat 1).2 hlim
  · have h1 : ∑ i, w i * (Real.log (p n i) - Real.log (f i)) =
        ∑ i, w i * (Real.log (p n i) - Real.log (a * f i)) + ∑ i, w i * Real.log a := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_mul ha0.ne' (hf i).ne']
      ring
    rw [h1, hpw n w hw, sum_mul_comp_eq_zero (hw 0) fun _ ↦ Real.log a, add_zero]

omit [∀ m, Fintype (κ m)] in
/-- A nonnegative table whose margins over the fibres of one map are zero is zero. -/
private theorem eq_zero_of_margin {m : Fin k} {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {i : ι}
    (h : ∑ j with c m j = c m i, t j = 0) : t i = 0 :=
  (sum_eq_zero_iff_of_nonneg fun j _ ↦ ht j).1 h i (by simp)

/-- **Convergence of iterative proportional fitting.** The tables after each cycle converge to a
nonnegative table with the margins of `y` over the fibres of all the maps `c m`. -/
theorem exists_tendsto [NeZero k] (hy : ∀ i, 0 ≤ y i) (hf : ∀ i, 0 < f i) :
    ∃ g : ι → ℝ, Tendsto (fun n ↦ (cycle c y)^[n] f) atTop (𝓝 g) ∧ (∀ i, 0 ≤ g i) ∧
      ∀ m i, ∑ j with c m j = c m i, g j = ∑ j with c m j = c m i, y j := by
  rcases (sum_nonneg fun i _ ↦ hy i).eq_or_lt with h | h
  · obtain rfl : y = fun _ ↦ 0 :=
      funext fun i ↦ (sum_eq_zero_iff_of_nonneg fun i _ ↦ hy i).1 h.symm i (mem_univ i)
    refine ⟨fun _ ↦ 0, (tendsto_add_atTop_iff_nat 1).1 ?_, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
    simpa only [Function.iterate_succ_apply', cycle_zero] using tendsto_const_nhds
  · obtain ⟨g, hg, hgy, hlim, -⟩ := exists_tendsto_family (c := c) hy hf h
    exact ⟨g, hlim, hg, fun m i ↦ by simpa only [sum_coef_mul] using hgy m (c m i)⟩

/-- The limit of iterative proportional fitting is the table with the margins of `y` in the
log-linear model, when there is one: a table `g`, zero on the cells of the margins of `y` that are
zero and otherwise `f` times a product of functions of the `c m`. -/
theorem tendsto_of_logLinear [NeZero k] (hy : ∀ i, 0 ≤ y i) (hf : ∀ i, 0 < f i) {g : ι → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ m i, ∑ j with c m j = c m i, g j = ∑ j with c m j = c m i, y j)
    {u : (m : Fin k) → κ m → ℝ} (hu : ∀ i, g i ≠ 0 → g i = f i * Real.exp (∑ m, u m (c m i)))
    (hz : ∀ i, g i = 0 → ∃ m, ∑ j with c m j = c m i, y j = 0) :
    Tendsto (fun n ↦ (cycle c y)^[n] f) atTop (𝓝 g) := by
  rcases (sum_nonneg fun i _ ↦ hy i).eq_or_lt with h | h
  · obtain ⟨p, hp, hp0, hpy⟩ := exists_tendsto (c := c) hy hf
    have hy0 (i : ι) := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hy i).1 h.symm i (mem_univ i)
    simp only [hy0, sum_const_zero] at hg hpy
    rwa [show g = p from funext fun i ↦ (eq_zero_of_margin hg0 (hg 0 i)).trans
      (eq_zero_of_margin hp0 (hpy 0 i)).symm]
  obtain ⟨v, hv, hvy, hlim, p, hp, hpv, hpw⟩ := exists_tendsto_family (c := c) hy hf h
  -- `g` is the limit of tables `r n` of the log-linear family, small on the margins that are zero
  let Z (m : Fin k) (s : κ m) : ℝ := if ∑ j with c m j = s, y j = 0 then 1 else 0
  let r (n : ℕ) (i : ι) : ℝ := f i * Real.exp (∑ m, (u m (c m i) - n * Z m (c m i)))
  have hrg : Tendsto r atTop (𝓝 g) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    by_cases hi : g i = 0
    · have h1 : 0 < ∑ m, Z m (c m i) := by
        obtain ⟨m, hm⟩ := hz i hi
        exact sum_pos' (fun m _ ↦ by unfold Z; positivity) ⟨m, mem_univ m, by simp [Z, hm]⟩
      have h2 : Tendsto (fun n : ℕ ↦ ∑ m, u m (c m i) - n * ∑ m, Z m (c m i)) atTop atBot :=
        tendsto_atBot_add_const_left _ _
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h1))
      have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul (f i)
      simpa only [r, hi, mul_zero, sum_sub_distrib, mul_sum, Function.comp_def] using h3
    · have h1 (m) : Z m (c m i) = 0 :=
        ite_eq_right fun h' ↦ hi (eq_zero_of_margin hg0 ((hg m i).trans h'))
      simp only [r, h1, mul_zero, sub_zero, ← hu i hi]
      exact tendsto_const_nhds
  have hw : ∀ m s, ∑ i, coef c m s i * (g i - v i) = 0 := by
    intro m s
    simp only [mul_sub, sum_sub_distrib, hvy, sum_coef_mul, sub_eq_zero]
    by_cases hs : ∃ i, c m i = s
    · obtain ⟨i, rfl⟩ := hs
      exact hg m i
    · simp [filter_false_of_mem fun i _ h' ↦ hs ⟨i, h'⟩]
  rwa [GeneralizedIterativeScaling.eq_of_tendsto (q₀ := f) (r := p) (fun n i ↦ ?_) hp hrg hpv
    (fun n ↦ ?_) fun n ↦ hpw n _ hw]
  · exact mul_pos (hf i) (Real.exp_pos _)
  · have h1 (i : ι) : Real.log (r n i) - Real.log (f i) =
        ∑ m, (u m (c m i) - n * Z m (c m i)) := by
      rw [Real.log_mul (hf i).ne' (Real.exp_ne_zero _), Real.log_exp, add_sub_cancel_left]
    simp only [h1, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun m _ ↦ sum_mul_comp_eq_zero (hw m) fun s ↦ u m s - n * Z m s

end ProportionalFitting
