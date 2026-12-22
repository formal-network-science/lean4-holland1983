module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The log-likelihood of the dyads of one pair-block

The dyads of a pair-block of the stochastic blockmodel with reciprocity have the four outcomes
mutual, asymmetric in either direction, and null, with weights `exp (θ + θ' + ρ)`, `exp θ`, `exp θ'`
and 1. `dyadLogLik` is their mean log-likelihood when the two densities of ties are `p` and `p'` and
the density of mutual dyads is `m`. Its maximum over `θ` and `θ'` is bounded by the negative entropy
`dyadEntropy` of the probability vector with these densities (Gibbs' inequality), with equality when
the odds ratio of the vector is `exp ρ`. The density of mutual dyads with this odds ratio is
`tiltedMutual`, a continuous function of `ρ` in closed form. -/

@[expose] public section

namespace Holland1983.Sampson

/-- The mean log-likelihood of dyads with densities of ties `p` and `p'` in the two directions and
density of mutual dyads `m`, in the parameters `ρ`, `θ`, `θ'`. -/
noncomputable def dyadLogLik (p p' m ρ θ θ' : ℝ) : ℝ :=
  p * θ + p' * θ' + m * ρ -
    Real.log (1 + Real.exp θ + Real.exp θ' + Real.exp (θ + θ' + ρ))

/-- The negative entropy of the outcome of a dyad with densities of ties `p` and `p'` and density of
mutual dyads `m`. -/
noncomputable def dyadEntropy (p p' m : ℝ) : ℝ :=
  m * Real.log m + (p - m) * Real.log (p - m) + (p' - m) * Real.log (p' - m) +
    (1 - p - p' + m) * Real.log (1 - p - p' + m)

/-- One term of Gibbs' inequality, for an outcome of probability `q` with weight `w = exp x`, where
the sum of the weights is `Z`. -/
theorem mul_sub_log_le {q w Z : ℝ} (x : ℝ) (hq : 0 < q) (hZ : 0 < Z) (hw : w = Real.exp x) :
    q * (x - Real.log Z - Real.log q) + q ≤ w / Z := by
  have h := Real.add_one_le_exp (x - Real.log Z - Real.log q)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hZ, Real.exp_log hq, ← hw, le_div_iff₀ hq] at h
  linarith

private lemma mul_sub_log_lt {q w Z : ℝ} {x : ℝ} (hq : 0 < q) (hZ : 0 < Z) (hw : w = Real.exp x)
    (hne : x - Real.log Z - Real.log q ≠ 0) :
    q * (x - Real.log Z - Real.log q) + q < w / Z := by
  have h := Real.add_one_lt_exp hne
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hZ, Real.exp_log hq, ← hw, lt_div_iff₀ hq] at h
  linarith

section Gibbs

variable {p p' m : ℝ} (hm : 0 < m) (hp : m < p) (hp' : m < p') (hn : 0 < 1 - p - p' + m)

include hm hp hp' hn

/-- Gibbs' inequality for the dyads of a pair-block. -/
theorem dyadLogLik_le (ρ θ θ' : ℝ) : dyadLogLik p p' m ρ θ θ' ≤ dyadEntropy p p' m := by
  set Z := 1 + Real.exp θ + Real.exp θ' + Real.exp (θ + θ' + ρ) with hZ
  have hZ0 : 0 < Z := by positivity
  have h1 := mul_sub_log_le (θ + θ' + ρ) hm hZ0 rfl
  have h2 := mul_sub_log_le θ (sub_pos.2 hp) hZ0 rfl
  have h3 := mul_sub_log_le θ' (sub_pos.2 hp') hZ0 rfl
  have h4 := mul_sub_log_le 0 hn hZ0 Real.exp_zero.symm
  have h5 : Real.exp (θ + θ' + ρ) / Z + Real.exp θ / Z + Real.exp θ' / Z + 1 / Z = 1 := by
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hZ0.ne', hZ]
    ring
  rw [dyadLogLik, dyadEntropy, ← hZ]
  linarith

/-- Gibbs' inequality is strict if the odds ratio of the probability vector is not `exp ρ`. -/
theorem dyadLogLik_lt {ρ : ℝ} (h : m * (1 - p - p' + m) ≠ Real.exp ρ * ((p - m) * (p' - m)))
    (θ θ' : ℝ) : dyadLogLik p p' m ρ θ θ' < dyadEntropy p p' m := by
  set Z := 1 + Real.exp θ + Real.exp θ' + Real.exp (θ + θ' + ρ) with hZ
  have hZ0 : 0 < Z := by positivity
  have hp0 := sub_pos.2 hp
  have hp0' := sub_pos.2 hp'
  have h1 := mul_sub_log_le (θ + θ' + ρ) hm hZ0 rfl
  have h2 := mul_sub_log_le θ hp0 hZ0 rfl
  have h3 := mul_sub_log_le θ' hp0' hZ0 rfl
  have h4 := mul_sub_log_le 0 hn hZ0 Real.exp_zero.symm
  have h5 : Real.exp (θ + θ' + ρ) / Z + Real.exp θ / Z + Real.exp θ' / Z + 1 / Z = 1 := by
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hZ0.ne', hZ]
    ring
  rw [dyadLogLik, dyadEntropy, ← hZ]
  by_cases e1 : θ + θ' + ρ - Real.log Z - Real.log m = 0
  · by_cases e2 : θ - Real.log Z - Real.log (p - m) = 0
    · by_cases e3 : θ' - Real.log Z - Real.log (p' - m) = 0
      · by_cases e4 : 0 - Real.log Z - Real.log (1 - p - p' + m) = 0
        · refine absurd ?_ h
          rw [← Real.exp_log (mul_pos hm hn), Real.log_mul hm.ne' hn.ne',
            ← Real.exp_log (mul_pos hp0 hp0'), Real.log_mul hp0.ne' hp0'.ne', ← Real.exp_add]
          congr 1
          linarith
        · have := mul_sub_log_lt hn hZ0 Real.exp_zero.symm e4
          linarith
      · have := mul_sub_log_lt hp0' hZ0 rfl e3
        linarith
    · have := mul_sub_log_lt hp0 hZ0 rfl e2
      linarith
  · have := mul_sub_log_lt hm hZ0 rfl e1
    linarith

end Gibbs

section Tilt

/-- The odds `exp θ'` of the best parameters for the densities `p`, `p'` and the odds ratio `R`: the
positive solution of a quadratic equation. -/
noncomputable def tiltedOdds' (p p' R : ℝ) : ℝ :=
  2 * p' / (1 - p - p' + R * (p - p') + √((1 - p - p' + R * (p - p')) ^ 2 + 4 * p' * (1 - p') * R))

/-- The odds `exp θ` of the best parameters for the densities `p`, `p'` and the odds ratio `R`. -/
noncomputable def tiltedOdds (p p' R : ℝ) : ℝ :=
  p * (1 + tiltedOdds' p p' R) / ((1 - p) * (1 + R * tiltedOdds' p p' R))

/-- The density of mutual dyads for the densities of ties `p`, `p'` and the odds ratio `R`. -/
noncomputable def tiltedMutual (p p' R : ℝ) : ℝ :=
  R * tiltedOdds p p' R * tiltedOdds' p p' R /
    (1 + tiltedOdds p p' R + tiltedOdds' p p' R + R * tiltedOdds p p' R * tiltedOdds' p p' R)

variable {p p' : ℝ} (hp : p ∈ Set.Ioo 0 1) (hp' : p' ∈ Set.Ioo 0 1)

include hp'

private lemma tiltedOdds'_denom_pos {R : ℝ} (hR : 0 < R) : 0 < 1 - p - p' + R * (p - p') +
    √((1 - p - p' + R * (p - p')) ^ 2 + 4 * p' * (1 - p') * R) := by
  have h : 0 < 4 * p' * (1 - p') * R :=
    mul_pos (mul_pos (mul_pos four_pos hp'.1) (sub_pos.2 hp'.2)) hR
  have h1 : |1 - p - p' + R * (p - p')| <
      √((1 - p - p' + R * (p - p')) ^ 2 + 4 * p' * (1 - p') * R) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [neg_abs_le (1 - p - p' + R * (p - p'))]

theorem tiltedOdds'_pos {R : ℝ} (hR : 0 < R) : 0 < tiltedOdds' p p' R :=
  div_pos (mul_pos two_pos hp'.1) (tiltedOdds'_denom_pos hp' hR)

private lemma tiltedOdds'_quadratic {R : ℝ} (hR : 0 < R) :
    (1 - p') * R * tiltedOdds' p p' R ^ 2 +
      (1 - p - p' + R * (p - p')) * tiltedOdds' p p' R - p' = 0 := by
  have h0 := tiltedOdds'_denom_pos (p := p) hp' hR
  have h : 0 < 4 * p' * (1 - p') * R :=
    mul_pos (mul_pos (mul_pos four_pos hp'.1) (sub_pos.2 hp'.2)) hR
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg (1 - p - p' + R * (p - p'))) h.le)
  rw [tiltedOdds']
  set b := 1 - p - p' + R * (p - p')
  set s := √(b ^ 2 + 4 * p' * (1 - p') * R)
  field_simp
  linear_combination (-p') * hs

include hp

theorem tiltedOdds_pos {R : ℝ} (hR : 0 < R) : 0 < tiltedOdds p p' R := by
  have h := tiltedOdds'_pos (p := p) hp' hR
  have h1 := hp.1
  have h2 := sub_pos.2 hp.2
  rw [tiltedOdds]
  positivity

/-- The densities of ties with the odds `tiltedOdds`, `tiltedOdds'` and the odds ratio `R` are `p`
and `p'`. -/
private lemma tilted_margins {R : ℝ} (hR : 0 < R) {u v Z : ℝ} (hu : u = tiltedOdds p p' R)
    (hv : v = tiltedOdds' p p' R) (hZ : Z = 1 + u + v + R * u * v) :
    0 < Z ∧ u + R * u * v = p * Z ∧ v + R * u * v = p' * Z := by
  have hu0 : 0 < u := hu ▸ tiltedOdds_pos hp hp' hR
  have hv0 : 0 < v := hv ▸ tiltedOdds'_pos hp' hR
  have h1 : 0 < 1 - p := sub_pos.2 hp.2
  have hq := tiltedOdds'_quadratic (p := p) hp' hR
  have hu' : u * ((1 - p) * (1 + R * v)) = p * (1 + v) := by
    rw [hu, tiltedOdds, ← hv, div_mul_cancel₀ _ (by positivity)]
  rw [← hv] at hq
  refine ⟨hZ ▸ by positivity, by rw [hZ]; linear_combination hu', ?_⟩
  have h2 : (1 - p) * (1 + R * v) ≠ 0 := by positivity
  apply mul_right_cancel₀ h2
  rw [hZ]
  linear_combination (R * v * (1 - p') - p') * hu' + hq

/-- The probabilities of the four outcomes in terms of the odds. -/
private lemma tilted_eq {R : ℝ} (hR : 0 < R) {u v Z : ℝ} (hu : u = tiltedOdds p p' R)
    (hv : v = tiltedOdds' p p' R) (hZ : Z = 1 + u + v + R * u * v) :
    tiltedMutual p p' R = R * u * v / Z ∧ p - tiltedMutual p p' R = u / Z ∧
      p' - tiltedMutual p p' R = v / Z ∧ 1 - p - p' + tiltedMutual p p' R = 1 / Z := by
  obtain ⟨h0, h1, h2⟩ := tilted_margins hp hp' hR hu hv hZ
  have h3 : tiltedMutual p p' R = R * u * v / Z := by rw [tiltedMutual, ← hu, ← hv, ← hZ]
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [h3]
    field_simp
    linarith
  · rw [h3]
    field_simp
    linarith
  · rw [h3]
    field_simp
    linarith

/-- The probabilities of the four outcomes are positive. -/
theorem tiltedMutual_mem {R : ℝ} (hR : 0 < R) :
    0 < tiltedMutual p p' R ∧ tiltedMutual p p' R < p ∧ tiltedMutual p p' R < p' ∧
      0 < 1 - p - p' + tiltedMutual p p' R := by
  obtain ⟨h1, h2, h3, h4⟩ := tilted_eq hp hp' hR rfl rfl rfl
  have hu := tiltedOdds_pos hp hp' hR
  have hv := tiltedOdds'_pos (p := p) hp' hR
  refine ⟨?_, sub_pos.1 ?_, sub_pos.1 ?_, ?_⟩
  · rw [h1]; positivity
  · rw [h2]; positivity
  · rw [h3]; positivity
  · rw [h4]; positivity

/-- The odds ratio of the probability vector with density of mutual dyads `tiltedMutual p p' R` is
`R`. -/
theorem tiltedMutual_oddsRatio {R : ℝ} (hR : 0 < R) :
    tiltedMutual p p' R * (1 - p - p' + tiltedMutual p p' R) =
      R * ((p - tiltedMutual p p' R) * (p' - tiltedMutual p p' R)) := by
  obtain ⟨h1, h2, h3, h4⟩ := tilted_eq hp hp' hR rfl rfl rfl
  rw [h4, h3, h2, h1]
  ring

/-- Equality in Gibbs' inequality: the maximum of the log-likelihood over `θ` and `θ'`. -/
theorem dyadLogLik_tilted (ρ : ℝ) :
    dyadLogLik p p' (tiltedMutual p p' (Real.exp ρ)) ρ (Real.log (tiltedOdds p p' (Real.exp ρ)))
        (Real.log (tiltedOdds' p p' (Real.exp ρ))) =
      dyadEntropy p p' (tiltedMutual p p' (Real.exp ρ)) := by
  have hR := Real.exp_pos ρ
  obtain ⟨h1, h2, h3, h4⟩ := tilted_eq hp hp' hR rfl rfl rfl
  have hu := tiltedOdds_pos hp hp' hR
  have hv := tiltedOdds'_pos (p := p) hp' hR
  rw [dyadLogLik, dyadEntropy, Real.exp_add, Real.exp_add, Real.exp_log hu, Real.exp_log hv]
  set u := tiltedOdds p p' (Real.exp ρ)
  set v := tiltedOdds' p p' (Real.exp ρ)
  set m := tiltedMutual p p' (Real.exp ρ)
  have e : 1 + u + v + u * v * Real.exp ρ = 1 + u + v + Real.exp ρ * u * v := by ring
  have hZ : 0 < 1 + u + v + Real.exp ρ * u * v := by positivity
  rw [e]
  set Z := 1 + u + v + Real.exp ρ * u * v
  have l1 : Real.log m = ρ + Real.log u + Real.log v - Real.log Z := by
    rw [h1, Real.log_div (by positivity) hZ.ne', Real.log_mul (by positivity) hv.ne',
      Real.log_mul (by positivity) hu.ne', Real.log_exp]
  have l2 : Real.log (p - m) = Real.log u - Real.log Z := by
    rw [h2, Real.log_div hu.ne' hZ.ne']
  have l3 : Real.log (p' - m) = Real.log v - Real.log Z := by
    rw [h3, Real.log_div hv.ne' hZ.ne']
  have l4 : Real.log (1 - p - p' + m) = -Real.log Z := by
    rw [h4, one_div, Real.log_inv]
  rw [l1, l2, l3, l4]
  ring

/-- For equal densities in the two directions the best parameters `θ` and `θ'` are equal. -/
theorem tiltedOdds'_self {R : ℝ} (hR : 0 < R) (h : p = p') :
    tiltedOdds' p p' R = tiltedOdds p p' R := by
  obtain ⟨_, h1, h2⟩ := tilted_margins hp hp' hR rfl rfl rfl
  rw [h] at h1 h2 ⊢
  linarith

/-- For another value `ρ'` of the parameter, the log-likelihood stays below its maximum for `ρ` by
an amount that does not depend on `θ` and `θ'`. -/
theorem exists_dyadLogLik_le {ρ ρ' : ℝ} (h : ρ' ≠ ρ) :
    ∃ c < dyadEntropy p p' (tiltedMutual p p' (Real.exp ρ)),
      ∀ θ θ', dyadLogLik p p' (tiltedMutual p p' (Real.exp ρ)) ρ' θ θ' ≤ c := by
  obtain ⟨h1, h2, h3, h4⟩ := tiltedMutual_mem hp hp' (Real.exp_pos ρ)
  obtain ⟨k1, k2, k3, k4⟩ := tiltedMutual_mem hp hp' (Real.exp_pos ρ')
  refine ⟨dyadLogLik p p' (tiltedMutual p p' (Real.exp ρ)) ρ'
    (Real.log (tiltedOdds p p' (Real.exp ρ'))) (Real.log (tiltedOdds' p p' (Real.exp ρ'))),
    dyadLogLik_lt h1 h2 h3 h4 ?_ _ _, fun θ θ' ↦ ?_⟩
  · rw [tiltedMutual_oddsRatio hp hp' (Real.exp_pos ρ)]
    refine fun he ↦ h (Real.exp_injective ?_).symm
    exact mul_right_cancel₀ (mul_pos (sub_pos.2 h2) (sub_pos.2 h3)).ne' he
  · have h5 := dyadLogLik_le k1 k2 k3 k4 ρ' θ θ'
    rw [← dyadLogLik_tilted hp hp' ρ'] at h5
    simp only [dyadLogLik] at h5 ⊢
    linarith

theorem continuousOn_tiltedMutual : ContinuousOn (tiltedMutual p p') (Set.Ioi 0) := by
  have h0 : ∀ R ∈ Set.Ioi (0 : ℝ), 1 - p - p' + R * (p - p') +
      √((1 - p - p' + R * (p - p')) ^ 2 + 4 * p' * (1 - p') * R) ≠ 0 :=
    fun R hR ↦ (tiltedOdds'_denom_pos hp' hR).ne'
  have h1 : ContinuousOn (tiltedOdds' p p') (Set.Ioi 0) := by
    unfold tiltedOdds'
    exact ContinuousOn.div (by fun_prop) (by fun_prop) h0
  have h2 : ContinuousOn (tiltedOdds p p') (Set.Ioi 0) := by
    unfold tiltedOdds
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun R hR ↦ ?_
    have hv := tiltedOdds'_pos (p := p) hp' hR
    have h1 := sub_pos.2 hp.2
    have hR' : 0 < R := hR
    positivity
  unfold tiltedMutual
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun R hR ↦ ?_
  have hu := tiltedOdds_pos hp hp' hR
  have hv := tiltedOdds'_pos (p := p) hp' hR
  have hR' : 0 < R := hR
  positivity

/-- An upper bound for the density of mutual dyads, from a probability vector with a larger odds
ratio. -/
theorem tiltedMutual_lt {R c : ℝ} (hR : 0 < R) (h0 : 0 < c)
    (h : R * ((p - c) * (p' - c)) < c * (1 - p - p' + c)) : tiltedMutual p p' R < c := by
  obtain ⟨h1, h2, h3, h4⟩ := tiltedMutual_mem hp hp' hR
  have h5 := tiltedMutual_oddsRatio hp hp' hR
  set m := tiltedMutual p p' R
  by_contra! hle
  have h6 : c * (1 - p - p' + c) ≤ m * (1 - p - p' + m) := by nlinarith
  have h7 : (p - m) * (p' - m) ≤ (p - c) * (p' - c) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h7 hR.le
  linarith

/-- A lower bound for the density of mutual dyads, from a probability vector with a smaller odds
ratio. -/
theorem lt_tiltedMutual {R c : ℝ} (hR : 0 < R) (h0 : 0 < c) (hc : c < p')
    (h : c * (1 - p - p' + c) < R * ((p - c) * (p' - c))) : c < tiltedMutual p p' R := by
  obtain ⟨h1, h2, h3, h4⟩ := tiltedMutual_mem hp hp' hR
  have h5 := tiltedMutual_oddsRatio hp hp' hR
  set m := tiltedMutual p p' R
  by_contra! hle
  have h6 : m * (1 - p - p' + m) ≤ c * (1 - p - p' + c) := by nlinarith
  have h7 : (p - c) * (p' - c) ≤ (p - m) * (p' - m) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h7 hR.le
  linarith

end Tilt

end Holland1983.Sampson
