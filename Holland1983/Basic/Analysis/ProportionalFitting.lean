module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Convergence of iterative proportional fitting

A table `y ≥ 0` on a finite set of cells has the margins `∑_{c j = v} y_j` over the fibres of a map
`c`. Iterative proportional fitting runs through the maps `c 0, c 1, …`, a sequence with a period,
and at each step scales the current table so that its margins over the fibres of the current map
become those of `y`. It converges, from any positive table, to a table that has all the margins of
`y`; the argument is that of Csiszár's I-projections (Ann. Probab. 3 (1975)): the divergence from
any table with the margins of `y` decreases by the divergence of the margins. -/

@[expose] public section

namespace ProportionalFitting

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] {κ : ℕ → Type*} [∀ n, DecidableEq (κ n)]

/-- One step of iterative proportional fitting: the table `f` scaled so that its sums over the
fibres of `c` become those of the table `y`. -/
noncomputable def step {ν : Type*} [DecidableEq ν] (c : ι → ν) (y f : ι → ℝ) (i : ι) : ℝ :=
  f i * ((∑ j with c j = c i, y j) / ∑ j with c j = c i, f j)

/-- The step depends on the map only through its fibres. -/
theorem step_congr {ν ν' : Type*} [DecidableEq ν] [DecidableEq ν'] {c : ι → ν} {c' : ι → ν'}
    (h : ∀ i j, c i = c j ↔ c' i = c' j) (y f : ι → ℝ) : step c y f = step c' y f := by
  funext i
  simp only [step, h]

/-- Two tables with the same margins over the fibres of `c` have the same sums against a function
that is constant on these fibres. -/
private theorem sum_mul_eq_of_margins {ν : Type*} [DecidableEq ν] {c : ι → ν} {g h φ : ι → ℝ}
    (hgh : ∀ i, ∑ j with c j = c i, g j = ∑ j with c j = c i, h j)
    (hφ : ∀ i j, c i = c j → φ i = φ j) : ∑ i, g i * φ i = ∑ i, h i * φ i := by
  classical
  rw [← sum_fiberwise_of_maps_to (fun i _ ↦ mem_image_of_mem c (mem_univ i)) (fun i ↦ g i * φ i),
    ← sum_fiberwise_of_maps_to (fun i _ ↦ mem_image_of_mem c (mem_univ i)) (fun i ↦ h i * φ i)]
  refine sum_congr rfl fun v hv ↦ ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  have key (t : ι → ℝ) : ∑ j with c j = c i, t j * φ j = (∑ j with c j = c i, t j) * φ i := by
    rw [sum_mul]
    exact sum_congr rfl fun j hj ↦ by rw [hφ j i (mem_filter.1 hj).2]
  rw [key, key, hgh]

/-- The term of the divergence of the table `a` from the table `b` at one cell. -/
private noncomputable def divTerm (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

private theorem sq_sqrt_sub_sqrt_le_divTerm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b = 0 → a = 0) : (√a - √b) ^ 2 ≤ divTerm a b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [divTerm, Real.sq_sqrt hb]
  have hb : 0 < b := hb.lt_of_ne fun h ↦ ha.ne' (hab h.symm)
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have h1 : Real.log (b / a) = 2 * Real.log (√b / √a) := by
    rw [← Real.sqrt_div hb.le, Real.log_sqrt (by positivity)]
    ring
  have h2 : Real.log (√b / √a) ≤ √b / √a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : a * (√b / √a) = √a * √b := by
    rw [mul_div_assoc', div_eq_iff hsa.ne']
    linear_combination (-√b) * Real.mul_self_sqrt ha.le
  have h4 : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  have h5 : a * Real.log (√b / √a) ≤ √a * √b - a := by
    calc a * Real.log (√b / √a) ≤ a * (√b / √a - 1) := mul_le_mul_of_nonneg_left h2 ha.le
      _ = √a * √b - a := by rw [mul_sub, h3, mul_one]
  rw [divTerm, h4, h1]
  nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

private theorem tendsto_divTerm {l : Filter ℕ} {a : ℝ} {b : ℕ → ℝ} (h : Tendsto b l (𝓝 a)) :
    Tendsto (fun n ↦ divTerm a (b n)) l (𝓝 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [divTerm] using h
  · have h1 : Tendsto (fun n ↦ a / b n) l (𝓝 1) := by
      have := (tendsto_const_nhds (x := a)).div h ha
      rwa [div_self ha] at this
    have h2 := (((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul a).sub_const a
    simpa [divTerm] using h2.add h

private theorem tendsto_zero_of_sq {l : Filter ℕ} {a : ℕ → ℝ}
    (h : Tendsto (fun n ↦ a n ^ 2) l (𝓝 0)) : Tendsto a l (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h1

section Steps

variable {ν : Type*} [DecidableEq ν] {c : ι → ν} {y f g : ι → ℝ}

private theorem step_nonneg (hy : ∀ i, 0 ≤ y i) (hf : ∀ i, 0 ≤ f i) (i : ι) :
    0 ≤ step c y f i :=
  mul_nonneg (hf i) (div_nonneg (sum_nonneg fun j _ ↦ hy j) (sum_nonneg fun j _ ↦ hf j))

private theorem eq_zero_of_margin {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {i : ι}
    (h : ∑ j with c j = c i, t j = 0) : ∀ j, c j = c i → t j = 0 := fun j hj ↦
  (sum_eq_zero_iff_of_nonneg fun j _ ↦ ht j).1 h j (mem_filter.2 ⟨mem_univ j, hj⟩)

/-- A cell where the scaled table vanishes is a zero of every table with the margins of `y` that
vanishes where the current table does. -/
private theorem step_eq_zero (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hgy : ∀ i, ∑ j with c j = c i, g j = ∑ j with c j = c i, y j) (hfg : ∀ i, f i = 0 → g i = 0)
    (i : ι) (h : step c y f i = 0) : g i = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact hfg i h
  rcases div_eq_zero_iff.1 h with h | h
  · exact eq_zero_of_margin hg ((hgy i).trans h) i rfl
  · exact hfg i (eq_zero_of_margin hf h i rfl)

/-- The scaled table has the margins of `y`. -/
private theorem margin_step (hf : ∀ i, 0 ≤ f i) (hfy : ∀ i, f i = 0 → y i = 0) (i : ι) :
    ∑ j with c j = c i, step c y f j = ∑ j with c j = c i, y j := by
  have h1 : ∑ j with c j = c i, step c y f j =
      (∑ j with c j = c i, f j) * ((∑ j with c j = c i, y j) / ∑ j with c j = c i, f j) := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [step, (mem_filter.1 hj).2]
  rcases eq_or_ne (∑ j with c j = c i, f j) 0 with h | h
  · rw [h1, h, zero_mul]
    exact (sum_eq_zero fun j hj ↦
      hfy j (eq_zero_of_margin hf h j (mem_filter.1 hj).2)).symm
  · rw [h1, mul_div_cancel₀ _ h]

/-- One step decreases the divergence from a table `g` with the margins of `y` by the divergence of
the scaled table from the current one. -/
private theorem sum_divTerm_step (hf : ∀ i, 0 ≤ f i)
    (hfy : ∀ i, f i = 0 → y i = 0) (hg : ∀ i, 0 ≤ g i)
    (hgy : ∀ i, ∑ j with c j = c i, g j = ∑ j with c j = c i, y j)
    (hfg : ∀ i, f i = 0 → g i = 0) :
    ∑ i, divTerm (g i) (f i) =
      ∑ i, divTerm (g i) (step c y f i) + ∑ i, divTerm (step c y f i) (f i) := by
  set r : ι → ℝ := fun i ↦ (∑ j with c j = c i, y j) / ∑ j with c j = c i, f j with hr
  have hstep (i : ι) : step c y f i = f i * r i := rfl
  have h1 : ∑ i, g i * Real.log (r i) = ∑ i, step c y f i * Real.log (r i) :=
    sum_mul_eq_of_margins (c := c) (fun i ↦ (hgy i).trans (margin_step hf hfy i).symm)
      fun i j hij ↦ by simp only [hr, hij]
  have h2 (i : ι) : divTerm (g i) (f i) - divTerm (g i) (step c y f i) =
      g i * Real.log (r i) + (f i - step c y f i) := by
    rcases eq_or_ne (g i) 0 with h | h
    · simp [divTerm, h]
    have hfi : f i ≠ 0 := fun h' ↦ h (hfg i h')
    have hsi : step c y f i ≠ 0 := fun h' ↦ h (step_eq_zero hf hg hgy hfg i h')
    have hri : r i ≠ 0 := fun h' ↦ hsi (by rw [hstep, h', mul_zero])
    rw [divTerm, divTerm, Real.log_div h hfi, Real.log_div h hsi, hstep, Real.log_mul hfi hri]
    ring
  have h3 (i : ι) : divTerm (step c y f i) (f i) =
      step c y f i * Real.log (r i) + (f i - step c y f i) := by
    rcases eq_or_ne (f i) 0 with h | h
    · simp [divTerm, hstep, h]
    rw [divTerm, hstep, mul_div_cancel_left₀ _ h]
    ring
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_congr rfl fun i _ ↦ h2 i,
    sum_congr rfl fun i _ ↦ h3 i, sum_add_distrib, sum_add_distrib, h1]

end Steps

section Sequence

variable {c : ∀ n, ι → κ n} {y : ι → ℝ} {f : ℕ → ι → ℝ} {g : ι → ℝ}

private theorem seq_nonneg (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (n : ℕ) : ∀ i, 0 ≤ f n i := by
  induction n with
  | zero => exact fun i ↦ (h0 i).le
  | succ n ih => rw [hf]; exact step_nonneg hy ih

private theorem seq_eq_zero (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j) (n : ℕ) :
    ∀ i, f n i = 0 → g i = 0 := by
  induction n with
  | zero => exact fun i h ↦ absurd h (h0 i).ne'
  | succ n ih => rw [hf]; exact step_eq_zero (seq_nonneg hy h0 hf n) hg0 (hg n) ih

/-- The divergence from a table with the margins of `y` decreases along the sequence, by an amount
that does not depend on the table. -/
private theorem sum_divTerm_succ (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j) (n : ℕ) :
    ∑ i, divTerm (g i) (f n i) =
      ∑ i, divTerm (g i) (f (n + 1) i) + ∑ i, divTerm (f (n + 1) i) (f n i) := by
  rw [hf n]
  exact sum_divTerm_step (seq_nonneg hy h0 hf n)
    (seq_eq_zero hy h0 hf hy (fun _ _ ↦ rfl) n) hg0 (hg n) (seq_eq_zero hy h0 hf hg0 hg n)

private theorem sum_sq_le_divTerm (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j) (n : ℕ) :
    ∑ i, (√(g i) - √(f n i)) ^ 2 ≤ ∑ i, divTerm (g i) (f n i) :=
  sum_le_sum fun i _ ↦ sq_sqrt_sub_sqrt_le_divTerm (hg0 i) (seq_nonneg hy h0 hf n i)
    (seq_eq_zero hy h0 hf hg0 hg n i)

private theorem sum_sq_succ_le_divTerm (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (n : ℕ) :
    ∑ i, (√(f (n + 1) i) - √(f n i)) ^ 2 ≤ ∑ i, divTerm (f (n + 1) i) (f n i) :=
  sum_le_sum fun i _ ↦ sq_sqrt_sub_sqrt_le_divTerm (seq_nonneg hy h0 hf (n + 1) i)
    (seq_nonneg hy h0 hf n i) fun h ↦ by rw [hf, step, h, zero_mul]

private theorem antitone_sum_divTerm (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j) :
    Antitone fun n ↦ ∑ i, divTerm (g i) (f n i) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h1 := sum_divTerm_succ hy h0 hf hg0 hg n
  have h2 := (sum_nonneg fun i _ ↦ sq_nonneg _).trans (sum_sq_succ_le_divTerm hy h0 hf n)
  linarith

/-- Consecutive tables of the sequence become close. -/
private theorem tendsto_sqrt_succ_sub (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (i : ι) :
    Tendsto (fun n ↦ √(f (n + 1) i) - √(f n i)) atTop (𝓝 0) := by
  have hyy : ∀ n i, ∑ j with c n j = c n i, y j = ∑ j with c n j = c n i, y j := fun _ _ ↦ rfl
  have hbdd : BddBelow (Set.range fun n ↦ ∑ i, divTerm (y i) (f n i)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (sum_nonneg fun i _ ↦ sq_nonneg _).trans (sum_sq_le_divTerm hy h0 hf hy hyy n)⟩
  have h1 := tendsto_atTop_ciInf (antitone_sum_divTerm hy h0 hf hy hyy) hbdd
  have h2 := h1.sub (h1.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at h2
  have h3 : Tendsto (fun n ↦ (√(f (n + 1) i) - √(f n i)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) h2
    have h4 := single_le_sum (f := fun i ↦ (√(f (n + 1) i) - √(f n i)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (mem_univ i)
    have h5 := sum_sq_succ_le_divTerm hy h0 hf n
    have h6 := sum_divTerm_succ hy h0 hf hy hyy n
    simp only [Function.comp_apply] at h4 ⊢
    linarith
  exact tendsto_zero_of_sq h3

/-- A sequence of tables converges to a table with the margins of `y` when it does along a
subsequence. -/
private theorem tendsto_of_subseq (hy : ∀ i, 0 ≤ y i) (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : ∀ i, Tendsto (fun k ↦ f (φ k) i) atTop (𝓝 (g i))) (i : ι) :
    Tendsto (fun n ↦ f n i) atTop (𝓝 (g i)) := by
  have hanti := antitone_sum_divTerm hy h0 hf hg0 hg
  have hbdd : BddBelow (Set.range fun n ↦ ∑ i, divTerm (g i) (f n i)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (sum_nonneg fun i _ ↦ sq_nonneg _).trans (sum_sq_le_divTerm hy h0 hf hg0 hg n)⟩
  have h1 := tendsto_atTop_ciInf hanti hbdd
  have h2 : Tendsto (fun k ↦ ∑ i, divTerm (g i) (f (φ k) i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦ tendsto_divTerm (hlim i)
  rw [tendsto_nhds_unique (h1.comp hφ) h2] at h1
  have h3 : Tendsto (fun n ↦ √(g i) - √(f n i)) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) h1)
    exact (single_le_sum (f := fun i ↦ (√(g i) - √(f n i)) ^ 2)
      (fun i _ ↦ sq_nonneg _) (mem_univ i)).trans (sum_sq_le_divTerm hy h0 hf hg0 hg n)
  have h4 : Tendsto (fun n ↦ (√(g i) - (√(g i) - √(f n i))) ^ 2) atTop (𝓝 ((√(g i) - 0) ^ 2)) :=
    (h3.const_sub _).pow 2
  simpa [Real.sq_sqrt (hg0 i), Real.sq_sqrt (seq_nonneg hy h0 hf _ i)] using h4

end Sequence

/-- **Convergence of iterative proportional fitting.** The tables `f n` converge to a nonnegative
table with the margins of `y` over the fibres of all the maps `c n`. -/
theorem exists_tendsto {c : ∀ n, ι → κ n} {m : ℕ} (hm : 0 < m)
    (hc : ∀ n i j, c (n + m) i = c (n + m) j ↔ c n i = c n j) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {f : ℕ → ι → ℝ} (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n)) :
    ∃ g : ι → ℝ, (∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) ∧ (∀ i, 0 ≤ g i) ∧
      ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j := by
  have hyy : ∀ n i, ∑ j with c n j = c n i, y j = ∑ j with c n j = c n i, y j := fun _ _ ↦ rfl
  have hc' (k n : ℕ) (i j : ι) : c (m * k + n) i = c (m * k + n) j ↔ c n i = c n j := by
    induction k with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ k ih => rw [← ih, ← hc (m * k + n), show m * (k + 1) + n = m * k + n + m by ring]
  -- the square roots of the tables `f (m k)` are bounded, and a subsequence of them converges
  set R : ℝ := √(∑ i, divTerm (y i) (f 0 i))
  have hmem (n : ℕ) : (fun i ↦ √(f n i)) ∈ Set.Icc (fun i ↦ √(y i) - R) fun i ↦ √(y i) + R := by
    have h1 (i : ι) : |√(y i) - √(f n i)| ≤ R := by
      refine Real.abs_le_sqrt ?_
      exact ((single_le_sum (f := fun i ↦ (√(y i) - √(f n i)) ^ 2)
        (fun i _ ↦ sq_nonneg _) (mem_univ i)).trans (sum_sq_le_divTerm hy h0 hf hy hyy n)).trans
        (antitone_sum_divTerm hy h0 hf hy hyy (Nat.zero_le n))
    exact ⟨fun i ↦ by linarith [(abs_le.1 (h1 i)).2], fun i ↦ by linarith [(abs_le.1 (h1 i)).1]⟩
  obtain ⟨s, -, φ, hφ, hs⟩ := isCompact_Icc.tendsto_subseq fun k ↦ hmem (m * k)
  have hs0 (i : ι) : Tendsto (fun k ↦ √(f (m * φ k) i)) atTop (𝓝 (s i)) :=
    (tendsto_pi_nhds.1 hs) i
  have hmφ : Tendsto (fun k ↦ m * φ k) atTop atTop :=
    (tendsto_id.const_mul_atTop' hm).comp hφ.tendsto_atTop
  -- the tables `f (m k + n)` converge along the same subsequence to the same table
  have hs1 (n : ℕ) (i : ι) : Tendsto (fun k ↦ √(f (m * φ k + n) i)) atTop (𝓝 (s i)) := by
    induction n with
    | zero => exact hs0 i
    | succ n ih =>
      have h1 := (tendsto_sqrt_succ_sub hy h0 hf i).comp
        (tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ n) hmφ)
      simpa [Function.comp_def, ← add_assoc] using h1.add ih
  have hs2 (n : ℕ) (i : ι) : Tendsto (fun k ↦ f (m * φ k + n) i) atTop (𝓝 (s i ^ 2)) := by
    simpa [Real.sq_sqrt (seq_nonneg hy h0 hf _ i)] using (hs1 n i).pow 2
  have hg0 (i : ι) : 0 ≤ s i ^ 2 := sq_nonneg _
  have hg (n : ℕ) (i : ι) :
      ∑ j with c n j = c n i, s j ^ 2 = ∑ j with c n j = c n i, y j := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ ↦ hs2 (n + 1) j) ?_
    refine tendsto_const_nhds.congr fun k ↦ ?_
    have h1 := margin_step (c := c (m * φ k + n)) (seq_nonneg hy h0 hf (m * φ k + n))
      (seq_eq_zero hy h0 hf hy hyy (m * φ k + n)) i
    simp only [hc'] at h1
    rw [← h1, ← add_assoc, hf]
  exact ⟨fun i ↦ s i ^ 2, tendsto_of_subseq hy h0 hf hg0 hg hmφ (hs2 0), hg0, hg⟩

/-- The limit of iterative proportional fitting is the table with the margins of `y` in the
log-linear model, when there is one: a table `g`, zero on the cells of the margins of `y` that are
zero and otherwise `f 0` times a product of functions of the `c n`. -/
theorem tendsto_of_logLinear {c : ∀ n, ι → κ n} {m : ℕ} (hm : 0 < m)
    (hc : ∀ n i j, c (n + m) i = c (n + m) j ↔ c n i = c n j) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {f : ℕ → ι → ℝ} (h0 : ∀ i, 0 < f 0 i)
    (hf : ∀ n, f (n + 1) = step (c n) y (f n))
    {g : ι → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ n i, ∑ j with c n j = c n i, g j = ∑ j with c n j = c n i, y j)
    {u : ∀ n, κ n → ℝ} (hu : ∀ i, g i ≠ 0 → g i = f 0 i * Real.exp (∑ n ∈ range m, u n (c n i)))
    (hz : ∀ i, g i = 0 → ∃ n, ∑ j with c n j = c n i, y j = 0) (i : ι) :
    Tendsto (fun n ↦ f n i) atTop (𝓝 (g i)) := by
  obtain ⟨p, hp, hp0, hpy⟩ := exists_tendsto hm hc hy h0 hf
  -- the difference of the divergences from `g` and from `p` is constant along the sequence
  have hconst (n : ℕ) : ∑ i, divTerm (g i) (f n i) - ∑ i, divTerm (p i) (f n i) =
      ∑ i, divTerm (g i) (f 0 i) - ∑ i, divTerm (p i) (f 0 i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      linarith [sum_divTerm_succ hy h0 hf hg0 hg n, sum_divTerm_succ hy h0 hf hp0 hpy n]
  have h1 : ∑ i, (√(g i) - √(p i)) ^ 2 ≤
      ∑ i, divTerm (g i) (f 0 i) - ∑ i, divTerm (p i) (f 0 i) := by
    have h2 : Tendsto (fun n ↦ ∑ i, divTerm (p i) (f n i)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum univ fun i _ ↦ tendsto_divTerm (hp i)
    have h3 : Tendsto (fun n ↦ ∑ i, (√(g i) - √(f n i)) ^ 2 - ∑ i, divTerm (p i) (f n i)) atTop
        (𝓝 (∑ i, (√(g i) - √(p i)) ^ 2 - 0)) :=
      (tendsto_finsetSum univ fun i _ ↦ ((hp i).sqrt.const_sub _).pow 2).sub h2
    rw [sub_zero] at h3
    refine le_of_tendsto' h3 fun n ↦ ?_
    linarith [hconst n, sum_sq_le_divTerm hy h0 hf hg0 hg n]
  -- by the form of `g`, it is at most zero
  have hpg (i : ι) (h : g i = 0) : p i = 0 := by
    obtain ⟨n, hn⟩ := hz i h
    exact eq_zero_of_margin hp0 ((hpy n i).trans hn) i rfl
  have h4 : ∑ i, (p i - g i) * ∑ n ∈ range m, u n (c n i) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun n _ ↦ ?_
    simp only [sub_mul, sum_sub_distrib]
    rw [sub_eq_zero]
    exact sum_mul_eq_of_margins (c := c n) (fun i ↦ (hpy n i).trans (hg n i).symm)
      fun i j hij ↦ by rw [hij]
  have h5 : ∑ i, divTerm (p i) (f 0 i) - ∑ i, divTerm (g i) (f 0 i) =
      ∑ i, divTerm (p i) (g i) := by
    rw [← add_zero (∑ i, divTerm (p i) (g i)), ← h4, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (g i) 0 with h | h
    · simp [divTerm, h, hpg i h]
    have hfi := (h0 i).ne'
    have h6 : ∑ n ∈ range m, u n (c n i) = Real.log (g i) - Real.log (f 0 i) := by
      rw [hu i h, Real.log_mul hfi (Real.exp_ne_zero _), Real.log_exp]
      ring
    rw [h6, divTerm, divTerm, divTerm, Real.log_div h hfi]
    rcases eq_or_ne (p i) 0 with h' | h'
    · simp only [h']
      ring
    rw [Real.log_div h' hfi, Real.log_div h' h]
    ring
  have h6 : 0 ≤ ∑ i, divTerm (p i) (g i) := sum_nonneg fun i _ ↦
    (sq_nonneg _).trans (sq_sqrt_sub_sqrt_le_divTerm (hp0 i) (hg0 i) (hpg i))
  have h7 : (√(g i) - √(p i)) ^ 2 ≤ 0 := by
    have := single_le_sum (f := fun i ↦ (√(g i) - √(p i)) ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ i)
    linarith
  have h8 : g i = p i := (Real.sqrt_inj (hg0 i) (hp0 i)).1
    (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _))))
  rw [h8]
  exact hp i

end ProportionalFitting
