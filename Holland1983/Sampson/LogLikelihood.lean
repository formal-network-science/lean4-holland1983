module

public import Holland1983.Sampson.DyadLikelihood
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-! # The log-likelihood of the stochastic blockmodel with reciprocity for Sampson's data

`logLik` is the log-likelihood in terms of the counts of Figure 5: 15 mutual dyads, the numbers of
ties `X_{++}(r, s)`, and the numbers 21, 49, 28, 21, 28 and 6 of dyads in the pair-blocks. As there
are no ties from the second block to the first, the likelihood of the first off-diagonal pair-block
is not attained: its supremum `emptyPairBlockSup` is approached as `θ₂₁ → -∞`. The other pair-blocks
have the maxima over `θ` of `Holland1983.Sampson.dyadLogLik_tilted`, and the maximum over `ρ` is at
the value for which the fitted numbers of mutual dyads add up to 15, the likelihood equation (40).
-/

@[expose] public section

namespace Holland1983.Sampson

open Finset Filter Topology

/-- The log-likelihood of the stochastic blockmodel with reciprocity for Sampson's data, in terms of
the counts of Figure 5. -/
noncomputable def logLik (ρ : ℝ) (θ : Fin 3 → Fin 3 → ℝ) : ℝ :=
  15 * ρ + (19 * θ 0 0 + 2 * θ 0 1 + θ 0 2 + 20 * θ 1 1 + θ 1 2 + θ 2 0 + 4 * θ 2 1 + 8 * θ 2 2) -
    (21 * Real.log (1 + Real.exp (θ 0 0) + Real.exp (θ 0 0) + Real.exp (θ 0 0 + θ 0 0 + ρ)) +
      49 * Real.log (1 + Real.exp (θ 0 1) + Real.exp (θ 1 0) + Real.exp (θ 0 1 + θ 1 0 + ρ)) +
      28 * Real.log (1 + Real.exp (θ 0 2) + Real.exp (θ 2 0) + Real.exp (θ 0 2 + θ 2 0 + ρ)) +
      21 * Real.log (1 + Real.exp (θ 1 1) + Real.exp (θ 1 1) + Real.exp (θ 1 1 + θ 1 1 + ρ)) +
      28 * Real.log (1 + Real.exp (θ 1 2) + Real.exp (θ 2 1) + Real.exp (θ 1 2 + θ 2 1 + ρ)) +
      6 * Real.log (1 + Real.exp (θ 2 2) + Real.exp (θ 2 2) + Real.exp (θ 2 2 + θ 2 2 + ρ)))

section EmptyPairBlock

/-- The log-likelihood of the 49 dyads between the first two blocks, with 2 ties in one direction
and none in the other. -/
noncomputable def emptyPairBlock (ρ t t' : ℝ) : ℝ :=
  2 * t - 49 * Real.log (1 + Real.exp t + Real.exp t' + Real.exp (t + t' + ρ))

/-- The supremum of `emptyPairBlock ρ` for every `ρ`: the largest log-likelihood of 2 ties in 49
pairs. -/
noncomputable def emptyPairBlockSup : ℝ :=
  2 * Real.log (2 / 49) + 47 * Real.log (47 / 49)

private lemma emptyPairBlock_le (ρ t t' : ℝ) : emptyPairBlock ρ t t' ≤ emptyPairBlockSup := by
  set Z := 1 + Real.exp t + Real.exp t' + Real.exp (t + t' + ρ) with hZ
  have hZ0 : 0 < Z := by positivity
  have h1 := mul_sub_log_le t (q := 2 / 49) (by norm_num) hZ0 rfl
  have h2 := mul_sub_log_le 0 (q := 47 / 49) (by norm_num) hZ0 Real.exp_zero.symm
  have h3 : Real.exp t / Z + 1 / Z ≤ 1 := by
    rw [← add_div, div_le_one₀ hZ0, hZ]
    linarith [Real.exp_pos t', Real.exp_pos (t + t' + ρ)]
  rw [emptyPairBlock, emptyPairBlockSup, ← hZ]
  linarith

private lemma tendsto_emptyPairBlock (ρ : ℝ) :
    Tendsto (emptyPairBlock ρ (Real.log (2 / 47))) atBot (𝓝 emptyPairBlockSup) := by
  have h1 : Tendsto (fun t' ↦ Real.exp (Real.log (2 / 47) + t' + ρ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_left _ _ tendsto_id))
  have h2 : Tendsto (fun t' ↦ 1 + Real.exp (Real.log (2 / 47)) + Real.exp t' +
      Real.exp (Real.log (2 / 47) + t' + ρ)) atBot (𝓝 (49 / 47)) := by
    have h := (Real.tendsto_exp_atBot.const_add (1 + Real.exp (Real.log (2 / 47)))).add h1
    rw [Real.exp_log (by norm_num)] at h ⊢
    convert h using 2
    norm_num
  have h3 := ((h2.log (by norm_num)).const_mul 49).const_sub (2 * Real.log (2 / 47))
  have h4 : emptyPairBlockSup = 2 * Real.log (2 / 47) - 49 * Real.log (49 / 47) := by
    rw [emptyPairBlockSup, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [h4]
  exact h3

end EmptyPairBlock

/-- The log-likelihood as a sum over the pair-blocks, for any densities `m` of mutual dyads in the
other pair-blocks that add up to 15 mutual dyads. -/
private lemma logLik_eq {m₀₀ m₀₂ m₁₁ m₁₂ m₂₂ : ℝ}
    (h : 21 * m₀₀ + 28 * m₀₂ + 21 * m₁₁ + 28 * m₁₂ + 6 * m₂₂ = 15) (ρ : ℝ) (θ : Fin 3 → Fin 3 → ℝ) :
    logLik ρ θ = emptyPairBlock ρ (θ 0 1) (θ 1 0) +
      21 * dyadLogLik (19 / 42) (19 / 42) m₀₀ ρ (θ 0 0) (θ 0 0) +
      28 * dyadLogLik (1 / 28) (1 / 28) m₀₂ ρ (θ 0 2) (θ 2 0) +
      21 * dyadLogLik (10 / 21) (10 / 21) m₁₁ ρ (θ 1 1) (θ 1 1) +
      28 * dyadLogLik (1 / 28) (1 / 7) m₁₂ ρ (θ 1 2) (θ 2 1) +
      6 * dyadLogLik (2 / 3) (2 / 3) m₂₂ ρ (θ 2 2) (θ 2 2) := by
  simp only [logLik, emptyPairBlock, dyadLogLik]
  linear_combination (-ρ) * h

/-- A lower bound for the supremum of the log-likelihood over a family of parameters in which
`θ 0 1` and `θ 1 0` are free: at any `ρ` and `θ`, the pair-block of the first two blocks contributes
its supremum. -/
private lemma le_iSup_logLik {ι : Type*} (e : ι → ℝ × (Fin 3 → Fin 3 → ℝ))
    (hb : BddAbove (Set.range fun i ↦ logLik (e i).1 (e i).2)) {a ρ : ℝ} {θ : Fin 3 → Fin 3 → ℝ}
    (he : ∀ t t', ∃ i, e i = (ρ, !![θ 0 0, t, θ 0 2; t', θ 1 1, θ 1 2; θ 2 0, θ 2 1, θ 2 2]))
    (ha : a = logLik ρ θ - emptyPairBlock ρ (θ 0 1) (θ 1 0)) :
    emptyPairBlockSup + a ≤ ⨆ i, logLik (e i).1 (e i).2 := by
  refine le_of_tendsto' ((tendsto_emptyPairBlock ρ).add_const a) fun t' ↦ ?_
  obtain ⟨i, hi⟩ := he (Real.log (2 / 47)) t'
  refine le_trans (le_of_eq ?_) (le_ciSup hb i)
  rw [hi, ha]
  simp only [logLik, emptyPairBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
  ring

section Numerics

/-- A sum of multiples of logarithms is the logarithm of a product of powers. -/
private lemma sum_mul_log (l : List (ℕ × ℝ)) (h : ∀ p ∈ l, 0 < p.2) :
    (l.map fun p ↦ (p.1 : ℝ) * Real.log p.2).sum = Real.log (l.map fun p ↦ p.2 ^ p.1).prod ∧
      0 < (l.map fun p ↦ p.2 ^ p.1).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have h3 : 0 < p.2 ^ p.1 := pow_pos (h p List.mem_cons_self) _
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    refine ⟨?_, mul_pos h3 h2⟩
    rw [Real.log_mul h3.ne' h2.ne', Real.log_pow, h1]

/-- An inequality between sums of multiples of logarithms from one between products of powers. -/
private lemma add_sum_mul_log_le {c x : ℝ} (l l' : List (ℕ × ℝ)) (h : ∀ p ∈ l, 0 < p.2)
    (h' : ∀ p ∈ l', 0 < p.2) (hx : Real.exp x ≤ c)
    (hc : c * (l.map fun p ↦ p.2 ^ p.1).prod ≤ (l'.map fun p ↦ p.2 ^ p.1).prod) :
    x + (l.map fun p ↦ (p.1 : ℝ) * Real.log p.2).sum ≤
      (l'.map fun p ↦ (p.1 : ℝ) * Real.log p.2).sum := by
  obtain ⟨h1, h2⟩ := sum_mul_log l h
  obtain ⟨h1', h2'⟩ := sum_mul_log l' h'
  rw [h1, h1', ← Real.log_exp x, ← Real.log_mul (Real.exp_pos x).ne' h2.ne']
  exact Real.log_le_log (by positivity) ((mul_le_mul_of_nonneg_right hx h2.le).trans hc)

/-- The largest log-likelihood of the pair-blocks other than the first off-diagonal one under
`ρ = 0`. -/
noncomputable def nullLogLik : ℝ :=
  19 * Real.log (19 / 42) + 23 * Real.log (23 / 42) + 3 * Real.log (1 / 28) +
    81 * Real.log (27 / 28) + 20 * Real.log (10 / 21) + 22 * Real.log (11 / 21) +
    4 * Real.log (1 / 7) + 24 * Real.log (6 / 7) + 8 * Real.log (2 / 3) + 4 * Real.log (1 / 3)

/-- The parameters at which the likelihood is evaluated for a lower bound of its maximum: rational
odds near the maximum likelihood estimates. -/
private lemma nullLogLik_add_le :
    ∃ θ : Fin 3 → Fin 3 → ℝ, 1.5625 + nullLogLik ≤
      logLik (Real.log (11 / 4)) θ - emptyPairBlock (Real.log (11 / 4)) (θ 0 1) (θ 1 0) := by
  have he : Real.exp 1.5625 ≤ 4.77075 := by
    have h1 : Real.exp 1.5625 = Real.exp 0.78125 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h2 := Real.exp_bound' (x := 0.78125) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    have h3 : Real.exp 0.78125 ≤ 2.184202 :=
      h2.trans (by norm_num [sum_range_succ, Nat.factorial])
    rw [h1]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le h3 2).trans (by norm_num)
  have hk := add_sum_mul_log_le (x := 1.5625) (c := 4.77075)
    [(19, 19 / 42), (23, 23 / 42), (3, 1 / 28), (81, 27 / 28), (20, 10 / 21), (22, 11 / 21),
      (4, 1 / 7), (24, 6 / 7), (8, 2 / 3), (4, 1 / 3),
      (21, 1 + 0.517 + 0.517 + 0.517 * 0.517 * (11 / 4)),
      (28, 1 + 0.035 + 0.035 + 0.035 * 0.035 * (11 / 4)),
      (21, 1 + 0.559 + 0.559 + 0.559 * 0.559 * (11 / 4)),
      (28, 1 + 0.03 + 0.159 + 0.03 * 0.159 * (11 / 4)),
      (6, 1 + 1.054 + 1.054 + 1.054 * 1.054 * (11 / 4))]
    [(15, 11 / 4), (19, 0.517), (2, 0.035), (20, 0.559), (1, 0.03), (4, 0.159), (8, 1.054)]
    (by simp; norm_num) (by simp; norm_num) he (by simp; norm_num)
  refine ⟨!![Real.log 0.517, 0, Real.log 0.035; 0, Real.log 0.559, Real.log 0.03;
    Real.log 0.035, Real.log 0.159, Real.log 1.054], ?_⟩
  simp only [logLik, emptyPairBlock, nullLogLik, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val, Real.exp_add]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hk
  norm_num [Real.exp_log] at hk ⊢
  linarith

/-- The entropies of rational probability vectors near the maximum likelihood estimates, which bound
the maximum of the likelihood. -/
private lemma entropy_le_nullLogLik_add :
    21 * dyadEntropy (19 / 42) (19 / 42) (4 / 15) + 28 * dyadEntropy (1 / 28) (1 / 28) (1 / 280) +
      21 * dyadEntropy (10 / 21) (10 / 21) (2 / 7) + 28 * dyadEntropy (1 / 28) (1 / 7) (3 / 280) +
      6 * dyadEntropy (2 / 3) (2 / 3) (1 / 2) ≤ 1.5675 + nullLogLik := by
  have he : Real.exp (-15.675) ≤ (2.7182818283 ^ 15 * 1.9625)⁻¹ := by
    have h1 : Real.exp 15.675 = Real.exp 1 ^ 15 * Real.exp 0.675 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    have h2 := Real.sum_le_exp_of_nonneg (x := 0.675) (by norm_num) 5
    have h3 : 1.9625 ≤ Real.exp 0.675 :=
      le_trans (by norm_num [sum_range_succ, Nat.factorial]) h2
    rw [Real.exp_neg, h1]
    refine inv_anti₀ (by positivity) (mul_le_mul ?_ h3 (by norm_num) (by positivity))
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
  have hk := add_sum_mul_log_le (x := -15.675)
    [(56, 4 / 15), (78, 13 / 70), (76, 38 / 105), (1, 1 / 280), (18, 9 / 280), (200, 261 / 280),
      (61, 261 / 280), (60, 2 / 7), (80, 4 / 21), (70, 1 / 3), (3, 3 / 280), (7, 1 / 40),
      (37, 37 / 280), (233, 233 / 280), (30, 1 / 2), (30, 1 / 6)]
    [(190, 19 / 42), (230, 23 / 42), (30, 1 / 28), (205, 27 / 28), (205, 27 / 28), (200, 27 / 28),
      (200, 27 / 28), (200, 10 / 21), (220, 11 / 21), (40, 1 / 7), (240, 6 / 7), (80, 2 / 3),
      (40, 1 / 3)]
    (by simp) (by simp) he (by simp; norm_num)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hk
  norm_num [dyadEntropy, nullLogLik] at hk ⊢
  linarith

end Numerics

/-- The log-likelihood is bounded. -/
private lemma logLik_le (ρ : ℝ) (θ : Fin 3 → Fin 3 → ℝ) :
    logLik ρ θ ≤ emptyPairBlockSup + (1.5675 + nullLogLik) := by
  rw [logLik_eq (m₀₀ := 4 / 15) (m₀₂ := 1 / 280) (m₁₁ := 2 / 7) (m₁₂ := 3 / 280) (m₂₂ := 1 / 2)
    (by norm_num)]
  have h0 := emptyPairBlock_le ρ (θ 0 1) (θ 1 0)
  have h1 := dyadLogLik_le (p := 19 / 42) (p' := 19 / 42) (m := 4 / 15) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ρ (θ 0 0) (θ 0 0)
  have h2 := dyadLogLik_le (p := 1 / 28) (p' := 1 / 28) (m := 1 / 280) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ρ (θ 0 2) (θ 2 0)
  have h3 := dyadLogLik_le (p := 10 / 21) (p' := 10 / 21) (m := 2 / 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ρ (θ 1 1) (θ 1 1)
  have h4 := dyadLogLik_le (p := 1 / 28) (p' := 1 / 7) (m := 3 / 280) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ρ (θ 1 2) (θ 2 1)
  have h5 := dyadLogLik_le (p := 2 / 3) (p' := 2 / 3) (m := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ρ (θ 2 2) (θ 2 2)
  linarith [entropy_le_nullLogLik_add]

private lemma bddAbove_logLik {ι : Type*} (e : ι → ℝ × (Fin 3 → Fin 3 → ℝ)) :
    BddAbove (Set.range fun i ↦ logLik (e i).1 (e i).2) :=
  ⟨_, Set.forall_mem_range.2 fun i ↦ logLik_le (e i).1 (e i).2⟩

/-- The likelihood ratio statistic for `ρ = 0`, in terms of the counts of Figure 5. -/
theorem abs_two_mul_iSup_logLik_sub_le :
    |2 * ((⨆ p : ℝ × (Fin 3 → Fin 3 → ℝ), logLik p.1 p.2) - (emptyPairBlockSup + nullLogLik)) -
      3.13| ≤ 0.005 := by
  obtain ⟨θ, hθ⟩ := nullLogLik_add_le
  have h1 := le_iSup_logLik (fun p : ℝ × (Fin 3 → Fin 3 → ℝ) ↦ p) (bddAbove_logLik _)
    (ρ := Real.log (11 / 4)) (θ := θ) (fun _ _ ↦ ⟨_, rfl⟩) rfl
  have h2 : ⨆ p : ℝ × (Fin 3 → Fin 3 → ℝ), logLik p.1 p.2 ≤
      emptyPairBlockSup + (1.5675 + nullLogLik) := ciSup_le fun p ↦ logLik_le p.1 p.2
  rw [abs_le]
  constructor <;> linarith

section Fit

/-- The fitted number of mutual dyads: the expected value of `M` for the parameters `θ` that
maximize the likelihood for the given `ρ`. -/
noncomputable def fittedMutuals (ρ : ℝ) : ℝ :=
  21 * tiltedMutual (19 / 42) (19 / 42) (Real.exp ρ) +
    28 * tiltedMutual (1 / 28) (1 / 28) (Real.exp ρ) +
    21 * tiltedMutual (10 / 21) (10 / 21) (Real.exp ρ) +
    28 * tiltedMutual (1 / 28) (1 / 7) (Real.exp ρ) +
    6 * tiltedMutual (2 / 3) (2 / 3) (Real.exp ρ)

private lemma continuous_tiltedMutual_exp {p p' : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hp' : p' ∈ Set.Ioo 0 1) : Continuous fun ρ ↦ tiltedMutual p p' (Real.exp ρ) :=
  (continuousOn_tiltedMutual hp hp').comp_continuous Real.continuous_exp Real.exp_pos

private lemma continuous_fittedMutuals : Continuous fittedMutuals := by
  have h1 := continuous_tiltedMutual_exp (p := 19 / 42) (p' := 19 / 42) (by norm_num) (by norm_num)
  have h2 := continuous_tiltedMutual_exp (p := 1 / 28) (p' := 1 / 28) (by norm_num) (by norm_num)
  have h3 := continuous_tiltedMutual_exp (p := 10 / 21) (p' := 10 / 21) (by norm_num) (by norm_num)
  have h4 := continuous_tiltedMutual_exp (p := 1 / 28) (p' := 1 / 7) (by norm_num) (by norm_num)
  have h5 := continuous_tiltedMutual_exp (p := 2 / 3) (p' := 2 / 3) (by norm_num) (by norm_num)
  unfold fittedMutuals
  fun_prop

private lemma fittedMutuals_lt : fittedMutuals 1.005 < 15 := by
  have hR : Real.exp 1.005 < 2.7325 := by
    have h1 : Real.exp 1.005 = Real.exp 1 * Real.exp 0.005 := by
      rw [← Real.exp_add]
      norm_num
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 0.005) (by norm_num) (by norm_num)
    rw [h1]
    refine (mul_lt_mul Real.exp_one_lt_d9 h2 (Real.exp_pos _) (by norm_num)).trans ?_
    norm_num
  have h0 := Real.exp_pos 1.005
  have h1 := tiltedMutual_lt (p := 19 / 42) (p' := 19 / 42) (c := 0.2653) (by norm_num)
    (by norm_num) h0 (by norm_num) (by linarith)
  have h2 := tiltedMutual_lt (p := 1 / 28) (p' := 1 / 28) (c := 0.0032) (by norm_num)
    (by norm_num) h0 (by norm_num) (by linarith)
  have h3 := tiltedMutual_lt (p := 10 / 21) (p' := 10 / 21) (c := 0.2881) (by norm_num)
    (by norm_num) h0 (by norm_num) (by linarith)
  have h4 := tiltedMutual_lt (p := 1 / 28) (p' := 1 / 7) (c := 0.0109) (by norm_num)
    (by norm_num) h0 (by norm_num) (by linarith)
  have h5 := tiltedMutual_lt (p := 2 / 3) (p' := 2 / 3) (c := 0.4954) (by norm_num)
    (by norm_num) h0 (by norm_num) (by linarith)
  rw [fittedMutuals]
  linarith

private lemma lt_fittedMutuals : 15 < fittedMutuals 1.015 := by
  have hR : 2.7592 < Real.exp 1.015 := by
    have h1 : Real.exp 1.015 = Real.exp 1 * Real.exp 0.015 := by
      rw [← Real.exp_add]
      norm_num
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 0.015) (by norm_num)
    rw [h1]
    refine lt_of_lt_of_le ?_ (mul_le_mul Real.exp_one_gt_d9.le h2 (by norm_num) (by positivity))
    norm_num
  have h0 := Real.exp_pos 1.015
  have h1 := lt_tiltedMutual (p := 19 / 42) (p' := 19 / 42) (c := 0.2658) (by norm_num)
    (by norm_num) h0 (by norm_num) (by norm_num) (by linarith)
  have h2 := lt_tiltedMutual (p := 1 / 28) (p' := 1 / 28) (c := 0.0031) (by norm_num)
    (by norm_num) h0 (by norm_num) (by norm_num) (by linarith)
  have h3 := lt_tiltedMutual (p := 10 / 21) (p' := 10 / 21) (c := 0.2886) (by norm_num)
    (by norm_num) h0 (by norm_num) (by norm_num) (by linarith)
  have h4 := lt_tiltedMutual (p := 1 / 28) (p' := 1 / 7) (c := 0.0108) (by norm_num)
    (by norm_num) h0 (by norm_num) (by norm_num) (by linarith)
  have h5 := lt_tiltedMutual (p := 2 / 3) (p' := 2 / 3) (c := 0.4958) (by norm_num)
    (by norm_num) h0 (by norm_num) (by norm_num) (by linarith)
  rw [fittedMutuals]
  linarith

/-- The likelihood equation (40) for `ρ` has a solution between 1.005 and 1.015. -/
private lemma exists_fittedMutuals_eq : ∃ ρ ∈ Set.Icc (1.005 : ℝ) 1.015, fittedMutuals ρ = 15 :=
  intermediate_value_Icc (by norm_num) continuous_fittedMutuals.continuousOn
    ⟨fittedMutuals_lt.le, lt_fittedMutuals.le⟩

/-- The likelihood maximized over `θ` has its only maximum in `ρ` at a solution of the likelihood
equation. -/
private lemma iSup_logLik_lt {ρ : ℝ} (h : fittedMutuals ρ = 15) {ρ' : ℝ} (hρ : ρ' ≠ ρ) :
    ⨆ θ, logLik ρ' θ < ⨆ θ, logLik ρ θ := by
  rw [fittedMutuals] at h
  have hR := Real.exp_pos ρ
  have p0 : (19 / 42 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have p1 : (10 / 21 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have p2 : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have q0 : (1 / 28 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have q1 : (1 / 7 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  -- the value at `ρ`
  obtain ⟨θ, h00, h02, h11, h12, h20, h21, h22⟩ : ∃ θ : Fin 3 → Fin 3 → ℝ,
      θ 0 0 = Real.log (tiltedOdds (19 / 42) (19 / 42) (Real.exp ρ)) ∧
      θ 0 2 = Real.log (tiltedOdds (1 / 28) (1 / 28) (Real.exp ρ)) ∧
      θ 1 1 = Real.log (tiltedOdds (10 / 21) (10 / 21) (Real.exp ρ)) ∧
      θ 1 2 = Real.log (tiltedOdds (1 / 28) (1 / 7) (Real.exp ρ)) ∧
      θ 2 0 = Real.log (tiltedOdds' (1 / 28) (1 / 28) (Real.exp ρ)) ∧
      θ 2 1 = Real.log (tiltedOdds' (1 / 28) (1 / 7) (Real.exp ρ)) ∧
      θ 2 2 = Real.log (tiltedOdds (2 / 3) (2 / 3) (Real.exp ρ)) :=
    ⟨fun r s ↦ !![_, 0, _; 0, _, _; _, _, _] r s, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlow := le_iSup_logLik (fun θ : Fin 3 → Fin 3 → ℝ ↦ (ρ, θ)) (bddAbove_logLik _) (ρ := ρ)
    (θ := θ) (fun _ _ ↦ ⟨_, rfl⟩) rfl
  rw [logLik_eq h, h00, h02, h11, h12, h20, h21, h22] at hlow
  have e0 := dyadLogLik_tilted p0 p0 ρ
  have e1 := dyadLogLik_tilted p1 p1 ρ
  have e2 := dyadLogLik_tilted p2 p2 ρ
  rw [tiltedOdds'_self p0 p0 hR rfl] at e0
  rw [tiltedOdds'_self p1 p1 hR rfl] at e1
  rw [tiltedOdds'_self p2 p2 hR rfl] at e2
  rw [e0, e1, e2, dyadLogLik_tilted q0 q0 ρ, dyadLogLik_tilted q0 q1 ρ] at hlow
  -- the bound at `ρ'`, strict in the last pair-block
  obtain ⟨c, hc, hcle⟩ := exists_dyadLogLik_le p2 p2 hρ
  refine lt_of_le_of_lt (ciSup_le (c := emptyPairBlockSup +
    21 * dyadEntropy (19 / 42) (19 / 42) (tiltedMutual (19 / 42) (19 / 42) (Real.exp ρ)) +
    28 * dyadEntropy (1 / 28) (1 / 28) (tiltedMutual (1 / 28) (1 / 28) (Real.exp ρ)) +
    21 * dyadEntropy (10 / 21) (10 / 21) (tiltedMutual (10 / 21) (10 / 21) (Real.exp ρ)) +
    28 * dyadEntropy (1 / 28) (1 / 7) (tiltedMutual (1 / 28) (1 / 7) (Real.exp ρ)) + 6 * c)
    fun θ ↦ ?_) (lt_of_lt_of_le ?_ hlow)
  · obtain ⟨a1, a2, a3, a4⟩ := tiltedMutual_mem p0 p0 hR
    obtain ⟨b1, b2, b3, b4⟩ := tiltedMutual_mem q0 q0 hR
    obtain ⟨c1, c2, c3, c4⟩ := tiltedMutual_mem p1 p1 hR
    obtain ⟨d1, d2, d3, d4⟩ := tiltedMutual_mem q0 q1 hR
    have h0 := emptyPairBlock_le ρ' (θ 0 1) (θ 1 0)
    have h1 := dyadLogLik_le a1 a2 a3 a4 ρ' (θ 0 0) (θ 0 0)
    have h2 := dyadLogLik_le b1 b2 b3 b4 ρ' (θ 0 2) (θ 2 0)
    have h3 := dyadLogLik_le c1 c2 c3 c4 ρ' (θ 1 1) (θ 1 1)
    have h4 := dyadLogLik_le d1 d2 d3 d4 ρ' (θ 1 2) (θ 2 1)
    have h5 := hcle (θ 2 2) (θ 2 2)
    rw [logLik_eq h]
    linarith
  · linarith

/-- The maximum likelihood estimate of `ρ` is 1.01 to two decimals. -/
theorem exists_forall_iSup_logLik_lt :
    ∃ ρ : ℝ, |ρ - 1.01| ≤ 0.005 ∧ Real.exp ρ < 3 ∧ ∀ ρ', ρ' ≠ ρ →
      ⨆ θ, logLik ρ' θ < ⨆ θ, logLik ρ θ := by
  obtain ⟨ρ, hρ, h⟩ := exists_fittedMutuals_eq
  refine ⟨ρ, ?_, ?_, fun ρ' hρ' ↦ iSup_logLik_lt h hρ'⟩
  · rw [abs_le]
    constructor <;> linarith [hρ.1, hρ.2]
  · refine (Real.exp_le_exp.2 hρ.2).trans_lt ?_
    have h1 : Real.exp 1.015 = Real.exp 1 * Real.exp 0.015 := by
      rw [← Real.exp_add]
      norm_num
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 0.015) (by norm_num) (by norm_num)
    rw [h1]
    refine (mul_lt_mul Real.exp_one_lt_d9 h2 (Real.exp_pos _) (by norm_num)).trans ?_
    norm_num

end Fit

end Holland1983.Sampson
