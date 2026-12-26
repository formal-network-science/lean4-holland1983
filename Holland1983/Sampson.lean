module

public import Holland1983.LikelihoodRatio
public import Holland1983.Sampson.Data
public import Holland1983.Sampson.LogLikelihood
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Section 4: Sampson's monastery data

The adjacency matrix of Figure 4, the liking relation among 18 monks, with the blocks of White,
Boorman and Breiger, the worksheet of Figure 5 for `δ_M`, and the fit of the stochastic blockmodel
with reciprocity. The nodes `1, …, 18` and the blocks `1, 2, 3` of the paper are `0, …, 17` and
`0, 1, 2` here. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

/-- **Figure 4** (`holland1983:fig:4`): the marginal sums `X_{i+}` and `X_{+j}`, and the number of
ties, 56. -/
theorem figure4_margins :
    (fun i ↦ ∑ j, (sampson.1 i j).toNat) = ![4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3] ∧
      (fun j ↦ ∑ i, (sampson.1 i j).toNat) =
        ![0, 6, 4, 2, 4, 2, 2, 6, 4, 6, 2, 2, 5, 1, 2, 3, 2, 3] ∧
      ∑ i, ∑ j, (sampson.1 i j).toNat = 56 := by
  decide +kernel

/-- **Figure 5** (`holland1983:fig:5`): the numbers of pairs `b_rs` and of ties `X_{++}(r, s)`, and
the number of mutual dyads, `M = 15`. -/
theorem figure5_counts :
    (Matrix.of fun r s ↦ numPairs sampsonBlocks r s) = !![42, 49, 28; 49, 42, 28; 28, 28, 12] ∧
      (Matrix.of fun r s ↦ ties sampsonBlocks sampson r s) = !![19, 2, 1; 0, 20, 1; 1, 4, 8] ∧
      numMutuals sampsonBlocks sampson = 15 := by
  decide +kernel

private lemma sampson_numPairs (r s : Fin 3) :
    numPairs sampsonBlocks r s = !![42, 49, 28; 49, 42, 28; 28, 28, 12] r s :=
  congrFun (congrFun figure5_counts.1 r) s

private lemma sampson_ties (r s : Fin 3) :
    ties sampsonBlocks sampson r s = !![19, 2, 1; 0, 20, 1; 1, 4, 8] r s :=
  congrFun (congrFun figure5_counts.2.1 r) s

private lemma sampson_densityHat (r s : Fin 3) :
    densityHat sampsonBlocks sampson r s =
      !![19 / 42, 2 / 49, 1 / 28; 0, 10 / 21, 1 / 28; 1 / 28, 1 / 7, 2 / 3] r s := by
  rw [densityHat, sampson_numPairs, sampson_ties]
  fin_cases r <;> fin_cases s <;> norm_num

private lemma sum_sum_le_fin_three (f : Fin 3 → Fin 3 → ℝ) :
    ∑ r, ∑ s with r ≤ s, f r s = f 0 0 + f 0 1 + f 0 2 + f 1 1 + f 1 2 + f 2 2 := by
  have h0 : ({s | (0 : Fin 3) ≤ s} : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h1 : ({s | (1 : Fin 3) ≤ s} : Finset (Fin 3)) = {1, 2} := by decide
  have h2 : ({s | (2 : Fin 3) ≤ s} : Finset (Fin 3)) = {2} := by decide
  rw [Fin.sum_univ_three, h0, h1, h2, sum_insert (by decide), sum_pair (by decide),
    sum_pair (by decide), sum_singleton]
  ring

/-- **Figure 5** (`holland1983:fig:5-densities`): the block densities `π̂_rs`, to the three decimals
of the worksheet. -/
theorem figure5_densities (r s : Fin 3) :
    |densityHat sampsonBlocks sampson r s -
      !![0.452, 0.041, 0.036; 0.000, 0.476, 0.036; 0.036, 0.143, 0.667] r s| ≤ 0.0005 := by
  rw [sampson_densityHat, abs_le]
  fin_cases r <;> fin_cases s <;> norm_num

/-- **Figure 5** (`holland1983:fig:5-worksheet`), cell by cell, for the printed densities `π`,
products `p`, means `m` and variances `v`. Each step starts from the printed value of the one before
it and is rounded as printed: the products `π_rs π_sr`, the means `N_rs p_rs` with `N_rs` the number
of dyads of the pair-block (`½ b_rr` on the diagonal), the variances `m_rs (1 - p_rs)`, the sums `M̄
= 11.8975` and `V̄ = 8.7544`, the root `√V̄ = 2.959`, and `δ_M = 1.048`. -/
theorem figure5_worksheet (π p m v : Fin 3 → Fin 3 → ℝ)
    (hπ : π = !![0.452, 0.041, 0.036; 0.000, 0.476, 0.036; 0.036, 0.143, 0.667])
    (hp : p = !![0.2043, 0, 0.0013; 0, 0.2266, 0.0051; 0.0013, 0.0051, 0.4449])
    (hm : m = !![4.2903, 0, 0.0364; 0, 4.7586, 0.1428; 0.0364, 0.1428, 2.6694])
    (hv : v = !![3.4138, 0, 0.0364; 0, 3.6803, 0.1421; 0.0364, 0.1421, 1.4818]) :
    (∀ r s, |π r s * π s r - p r s| ≤ 0.00005) ∧
      (∀ r s, numDyads sampsonBlocks r s * p r s = m r s) ∧
      (∀ r s, |m r s * (1 - p r s) - v r s| ≤ 0.00005) ∧
      ∑ r, ∑ s with r ≤ s, m r s = 11.8975 ∧ ∑ r, ∑ s with r ≤ s, v r s = 8.7544 ∧
      |√8.7544 - 2.959| ≤ 0.0005 ∧ |((15 - 11.8975) / 2.959 : ℝ) - 1.048| ≤ 0.0005 := by
  rw [sum_sum_le_fin_three, sum_sum_le_fin_three]
  subst hπ hp hm hv
  refine ⟨fun r s ↦ ?_, fun r s ↦ ?_, fun r s ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    fin_cases r <;> fin_cases s <;> norm_num
  · rw [numDyads, sampson_numPairs]
    fin_cases r <;> fin_cases s <;> norm_num
  · rw [abs_le]
    fin_cases r <;> fin_cases s <;> norm_num
  · norm_num
  · norm_num
  · have h1 : (2.9585 : ℝ) < √8.7544 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : √8.7544 < (2.9595 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    norm_num

private lemma sampson_meanMutuals :
    ∑ r, ∑ s with r ≤ s, meanMutuals sampsonBlocks (densityHat sampsonBlocks sampson) r s =
      250 / 21 := by
  simp only [sum_sum_le_fin_three, meanMutuals, sampson_numPairs, sampson_densityHat]
  norm_num

private lemma sampson_varMutuals :
    ∑ r, ∑ s with r ≤ s, varMutuals sampsonBlocks (densityHat sampsonBlocks sampson) r s =
      5191793 / 592704 := by
  simp only [sum_sum_le_fin_three, varMutuals, sampson_numPairs, sampson_densityHat]
  norm_num

private lemma sampson_adjustedVariance :
    adjustedVariance sampsonBlocks (densityHat sampsonBlocks sampson) = 1803559 / 592704 := by
  simp only [adjustedVariance, sum_sum_le_fin_three, numDyads, sampson_numPairs,
    sampson_densityHat]
  norm_num

/-- **Figure 5** (`holland1983:fig:5-delta`): the value of `δ_M` for Sampson's data, printed as
1.048, which the worksheet computes from rounded densities, is 1.046 to three decimals. -/
theorem sampson_deltaM : |deltaM sampsonBlocks sampson - 1.046| ≤ 0.0005 := by
  have h1 : (2.9596 : ℝ) < √(5191793 / 592704) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(5191793 / 592704) < (2.9597 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h0 : (0 : ℝ) < √(5191793 / 592704) := by positivity
  rw [deltaM, sampson_meanMutuals, sampson_varMutuals, figure5_counts.2.2, abs_le,
    neg_le_sub_iff_le_add, sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> push_cast <;> linarith

/-- A lower bound for the upper tail of a law with a density: the integral over `[a, c]` of a lower
bound of the density. -/
private lemma integral_le_measureReal_Ici {μ : Measure ℝ} [IsFiniteMeasure μ] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) {a c : ℝ} (hac : a ≤ c)
    (hg : Continuous g) (hg0 : ∀ x ∈ Set.Ioc a c, 0 ≤ g x) (h : ∀ x ∈ Set.Ioc a c, g x ≤ f x) :
    ∫ x in a..c, g x ≤ μ.real (Set.Ici a) := by
  have hint : IntegrableOn g (Set.Ioc a c) := (hg.intervalIntegrable a c).1
  rw [intervalIntegral.integral_of_le hac, measureReal_def,
    ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall hg0))]
  calc ∫⁻ x in Set.Ioc a c, ENNReal.ofReal (g x)
      ≤ ∫⁻ x in Set.Ioc a c, ENNReal.ofReal (f x) :=
        setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal (h x hx)
    _ ≤ μ (Set.Ioc a c) := hμ ▸ withDensity_apply_le _ _
    _ ≤ μ (Set.Ici a) := measure_mono fun x hx ↦ hx.1.le

private lemma sqrt_two_mul_pi_lt : √(2 * Real.pi) < 2.51 :=
  (Real.sqrt_lt' (by norm_num)).2 (by nlinarith [Real.pi_lt_d2])

/-- **p. 131** (`holland1983:delta-not-significant`): referred to a table of the standard normal, a
value of 1.048 does not warrant rejection at the 5 % level. -/
theorem gaussian_tail_deltaM : 0.05 < (gaussianReal 0 1).real (Set.Ici 1.048) := by
  refine lt_of_lt_of_le ?_ (integral_le_measureReal_Ici (f := gaussianPDFReal 0 1)
    (g := fun _ ↦ 0.101) (c := 1.548) (gaussianReal_of_var_ne_zero 0 one_ne_zero) (by norm_num)
    continuous_const (fun _ _ ↦ by norm_num) fun x hx ↦ ?_)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · have he : Real.exp 1.2 < 3.35 := by
      have h1 := Real.exp_one_lt_d9
      have h2 := Real.exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      have h3 : Real.exp 1.2 = Real.exp 1 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
      rw [h3]
      refine (mul_lt_mul_of_pos_right h1 (Real.exp_pos _)).trans_le ?_
      refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
      norm_num [sum_range_succ, Nat.factorial]
    have h1 : Real.exp (-1.2) ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by
      refine Real.exp_le_exp.2 ?_
      have h0 := hx.1
      have h1 := hx.2
      rw [NNReal.coe_one]
      nlinarith
    have h2 : (3.35 : ℝ)⁻¹ ≤ Real.exp (-1.2) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) he.le
    have h3 : (2.51 : ℝ)⁻¹ ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by
      rw [NNReal.coe_one, mul_one]
      exact inv_anti₀ (by positivity) sqrt_two_mul_pi_lt.le
    rw [gaussianPDFReal]
    refine le_trans ?_ (mul_le_mul h3 (h2.trans h1) (by norm_num) (by positivity))
    norm_num

/-- For Sampson's data, the statistic with the plug-in estimate of the leading-order variance of
`M - M̄` is 1.774 to three decimals. -/
theorem sampson_adjustedDeltaM : |adjustedDeltaM sampsonBlocks sampson - 1.774| ≤ 0.0005 := by
  have h1 : (1.7443 : ℝ) < √(1803559 / 592704) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(1803559 / 592704) < (1.7445 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h0 : (0 : ℝ) < √(1803559 / 592704) := by positivity
  rw [adjustedDeltaM, sampson_meanMutuals, sampson_adjustedVariance, figure5_counts.2.2, abs_le,
    neg_le_sub_iff_le_add, sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> push_cast <;> linarith

/-- Referred to the standard normal, the value of `adjustedDeltaM` for Sampson's data is significant
at the 5 % level in the one-sided test. -/
theorem gaussian_tail_adjustedDeltaM : (gaussianReal 0 1).real (Set.Ici 1.774) < 0.05 := by
  -- the density at `x` is at most `φ(a) exp (-a (x - a))` with `a = 1.774`
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-1.774 * x)) (Set.Ioi 1.774) :=
    integrableOn_exp_mul_Ioi (by norm_num) _
  have h1 : (gaussianReal 0 1).real (Set.Ici 1.774) ≤
      ∫ x in Set.Ioi (1.774 : ℝ), 2.5⁻¹ * Real.exp (1.774 ^ 2 / 2) * Real.exp (-1.774 * x) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, integral_Ici_eq_integral_Ioi,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
        fun x _ ↦ gaussianPDFReal_nonneg _ _ _)]
    refine setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn (hint.const_mul _)
      fun x ↦ ?_
    have h2 : 2.5 ≤ √(2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
    rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (inv_anti₀ (by norm_num) h2) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (by norm_num)
    nlinarith [sq_nonneg (x - 1.774)]
  have he : 4.6 < Real.exp 1.573538 := by
    have h2 : Real.exp 1.573538 = Real.exp 1 * Real.exp 0.573538 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    refine lt_of_lt_of_le ?_ (mul_le_mul Real.exp_one_gt_d9.le
      (Real.quadratic_le_exp_of_nonneg (by norm_num)) (by norm_num) (by positivity))
    norm_num
  refine h1.trans_lt ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num), mul_assoc, ← mul_div_assoc, mul_neg,
    ← Real.exp_add, neg_div_neg_eq]
  have h3 : (1.774 : ℝ) ^ 2 / 2 + -1.774 * 1.774 = -1.573538 := by norm_num
  have h4 := inv_strictAnti₀ (by norm_num) he
  rw [h3, Real.exp_neg]
  norm_num at h4 ⊢
  linarith

/-- For Sampson's data the likelihood of the stochastic blockmodel with reciprocity has no maximum
at finite parameters, because there are no ties from the second block to the first. -/
theorem sampson_not_isMLE (ρ : ℝ) (θ : Fin 3 → Fin 3 → ℝ) : ¬ IsMLE sampsonBlocks sampson ρ θ := by
  intro h
  have h1 := ((equation40_41 _ _ _ _).1 h).2 1 0
  have h2 := pairProb_pos_sum ρ θ 1 0
  rw [sampson_ties, sampson_numPairs] at h1
  norm_num at h1
  linarith [h2.1, h2.2.1]

/-- The numbers of dyads in the pair-blocks, listed with the smaller node first. -/
private lemma sampson_card_dyads :
    (Matrix.of fun r s ↦ ∑ i, ∑ j with i < j,
      if sampsonBlocks i = r ∧ sampsonBlocks j = s then 1 else 0) =
        !![21, 49, 28; 0, 21, 28; 0, 0, 6] := by
  decide +kernel

private lemma sampson_sum_dyads (f : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j with i < j, f (sampsonBlocks i) (sampsonBlocks j) =
      21 * f 0 0 + 49 * f 0 1 + 28 * f 0 2 + 21 * f 1 1 + 28 * f 1 2 + 6 * f 2 2 := by
  have h1 (i j : Fin 18) : f (sampsonBlocks i) (sampsonBlocks j) =
      ∑ r, ∑ s, ((if sampsonBlocks i = r ∧ sampsonBlocks j = s then 1 else 0 : ℕ) : ℝ) * f r s := by
    simp [ite_and]
  have h2 (r s : Fin 3) := congrFun (congrFun sampson_card_dyads r) s
  simp only [Matrix.of_apply] at h2
  calc ∑ i, ∑ j with i < j, f (sampsonBlocks i) (sampsonBlocks j)
      = ∑ r, ∑ s, ((∑ i, ∑ j with i < j,
          if sampsonBlocks i = r ∧ sampsonBlocks j = s then 1 else 0 : ℕ) : ℝ) * f r s := by
        simp only [h1, Nat.cast_sum, sum_mul]
        exact (sum_congr rfl fun i _ ↦ sum_comm).trans (sum_comm.trans (sum_congr rfl fun r _ ↦
          (sum_congr rfl fun i _ ↦ sum_comm).trans sum_comm))
    _ = _ := by
        simp only [h2, Fin.sum_univ_three]
        simp
        ring

/-- The log-likelihood of the stochastic blockmodel with reciprocity. The normalizing constant of
Eq. (35) comes from the probability of the matrix without ties. -/
private lemma log_sbrProb_eq {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]
    (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    Real.log (sbrProb b ρ θ x) = ρ * numMutuals b x + ∑ r, ∑ s, θ r s * ties b x r s -
      ∑ i, ∑ j with i < j, Real.log (pairNormalizer ρ θ (b i) (b j)) := by
  have h0 : sbrProb b ρ θ (⟨fun _ _ ↦ false, fun _ ↦ rfl⟩ : AdjArray V Bool) =
      (∑ y, sbrWeight b ρ θ y)⁻¹ := by
    simp [sbrProb, sbrWeight, numMutuals, mutuals, ties]
  have h1 (r s : K) := (pairProb_pos_sum ρ θ r s).2.2.2.1
  have h2 : (∑ y, sbrWeight b ρ θ y)⁻¹ = ∏ i, ∏ j with i < j, nullProb ρ θ (b i) (b j) :=
    h0.symm.trans (sbrProb_eq_prod b ρ θ _)
  have h3 : 0 < ∏ i, ∏ j with i < j, nullProb ρ θ (b i) (b j) :=
    prod_pos fun i _ ↦ prod_pos fun j _ ↦ h1 _ _
  rw [sbrProb, h2, sbrWeight, Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp,
    Real.log_prod fun i _ ↦ (prod_pos fun j _ ↦ h1 _ _).ne', sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_prod fun j _ ↦ (h1 _ _).ne', ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [nullProb, one_div, Real.log_inv]

/-- The log-likelihood in terms of the counts of Figure 5. -/
private lemma log_sbrProb_sampson (ρ : ℝ) (θ : Fin 3 → Fin 3 → ℝ) :
    Real.log (sbrProb sampsonBlocks ρ θ sampson) = Sampson.logLik ρ θ := by
  rw [log_sbrProb_eq, sampson_sum_dyads fun r s ↦ Real.log (pairNormalizer ρ θ r s),
    figure5_counts.2.2]
  simp only [sampson_ties, Fin.sum_univ_three, pairNormalizer, Sampson.logLik,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
  push_cast
  ring

/-- The likelihood of the observed block densities. -/
private lemma log_likelihood_sampson :
    Real.log (likelihood sampsonBlocks sampson (densityHat sampsonBlocks sampson)) =
      Sampson.emptyPairBlockSup + Sampson.nullLogLik := by
  have h : likelihood sampsonBlocks sampson (densityHat sampsonBlocks sampson) =
      ((19 / 42) ^ 19 * (23 / 42) ^ 23) * ((2 / 49) ^ 2 * (47 / 49) ^ 47) *
        ((1 / 28) ^ 3 * (27 / 28) ^ 81) * ((10 / 21) ^ 20 * (11 / 21) ^ 22) *
        ((1 / 7) ^ 4 * (6 / 7) ^ 24) * ((2 / 3) ^ 8 * (1 / 3) ^ 4) := by
    simp only [likelihood, sampson_ties, sampson_numPairs, sampson_densityHat, Fin.prod_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val]
    norm_num
  rw [h]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Sampson.emptyPairBlockSup, Sampson.nullLogLik]
  push_cast
  ring

/-- **p. 131** (`holland1983:sbr-fit`). The fit of the stochastic blockmodel with reciprocity to
Sampson's data yields `ρ̂ = 1.01`: the likelihood maximized over `θ` has its only maximum in `ρ` at
a `ρ̂` that is 1.01 to two decimals, which corresponds to less than a three-fold increase in the
odds of `X_ij = 1` due to `X_ji = 1`. -/
theorem sampson_fit :
    ∃ ρ : ℝ, |ρ - 1.01| ≤ 0.005 ∧ Real.exp ρ < 3 ∧ ∀ ρ', ρ' ≠ ρ →
      ⨆ θ, Real.log (sbrProb sampsonBlocks ρ' θ sampson) <
        ⨆ θ, Real.log (sbrProb sampsonBlocks ρ θ sampson) := by
  simp only [log_sbrProb_sampson]
  exact Sampson.exists_forall_iSup_logLik_lt

/-- **p. 131** (`holland1983:sbr-llr`). The likelihood ratio statistic for testing `ρ = 0` in the
stochastic blockmodel with reciprocity is 3.13 for Sampson's data. -/
theorem sampson_llr : |logLikelihoodRatio sampsonBlocks sampson - 3.13| ≤ 0.005 := by
  rw [logLikelihoodRatio, iSup_log_sbrProb_zero, log_likelihood_sampson]
  simp only [log_sbrProb_sampson]
  exact Sampson.abs_two_mul_iSup_logLik_sub_le

/-- **p. 131** (`holland1983:llr-not-significant`). The value 3.13 is less than the usual
significance levels for the chi-square distribution on one degree of freedom: larger values have
probability more than 5 %. -/
theorem chiSquared_tail_llr : 0.05 < (gammaMeasure (1 / 2) (1 / 2)).real (Set.Ici 3.13) := by
  have hprob : IsProbabilityMeasure (gammaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ (integral_le_measureReal_Ici (μ := gammaMeasure (1 / 2) (1 / 2))
    (f := gammaPDFReal (1 / 2) (1 / 2)) (g := fun x ↦ 2.51⁻¹ * 2.65⁻¹ * Real.exp (-(1 / 2) * x))
    (c := 7) rfl (by norm_num) (by fun_prop) (fun x _ ↦ by positivity) fun x hx ↦ ?_)
  · have h1 : ∫ x in (3.13 : ℝ)..7, Real.exp (-(1 / 2) * x) =
        2 * Real.exp (-1.565) - 2 * Real.exp (-3.5) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.exp x) (by norm_num), integral_exp,
        smul_eq_mul]
      norm_num
      ring
    have h2 : 0.206 < Real.exp (-1.565) := by
      have h3 : Real.exp 1.565 = Real.exp 1 * Real.exp 0.565 := by
        rw [← Real.exp_add]; norm_num
      have h4 := Real.exp_bound' (x := 0.565) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      have h5 : Real.exp 0.565 ≤ 1.77 :=
        h4.trans (by norm_num [sum_range_succ, Nat.factorial])
      rw [Real.exp_neg, h3, lt_inv_comm₀ (by norm_num) (by positivity)]
      refine (mul_lt_mul Real.exp_one_lt_d9 h5 (Real.exp_pos _) (by norm_num)).trans ?_
      norm_num
    have h3 : Real.exp (-3.5) < 0.032 := by
      have h4 : Real.exp 3.5 = Real.exp 1 ^ 3 * Real.exp 0.5 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
      have h5 : 2.7182818283 ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr; exact Real.exp_one_gt_d9.le
      rw [Real.exp_neg, h4, inv_lt_comm₀ (by positivity) (by norm_num)]
      refine lt_of_lt_of_le ?_
        (mul_le_mul h5 (Real.quadratic_le_exp_of_nonneg (by norm_num)) (by norm_num)
          (by positivity))
      norm_num
    rw [intervalIntegral.integral_const_mul, h1]
    linarith
  · have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    have h7 : √x < 2.65 := (Real.sqrt_lt' (by norm_num)).2 (hx.2.trans_lt (by norm_num))
    have hpow : x ^ ((1 : ℝ) / 2 - 1) = (√x)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le]
      norm_num
    have hhalf : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) / √Real.pi = (√(2 * Real.pi))⁻¹ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two, one_div, Real.sqrt_inv, mul_inv,
        div_eq_mul_inv]
    rw [gammaPDFReal, ite_eq_left hx0.le, Real.Gamma_one_half_eq, hpow, hhalf, neg_mul]
    gcongr
    exact sqrt_two_mul_pi_lt.le

/-- **p. 131** (`holland1983:p1-odds`). For the value 3.14 of `ρ̂` that the paper quotes from
Holland and Leinhardt's fit of the `p₁` distribution, the odds of `X_ij = 1` are about 23 times
higher when `X_ji = 1` than when `X_ji = 0`. -/
theorem exp_p1_estimate : |Real.exp 3.14 - 23| ≤ 0.5 := by
  have h3 : Real.exp 3.14 = Real.exp 1 ^ 3 * Real.exp 0.14 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have h4 := Real.exp_bound' (x := 0.14) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  have h5 := Real.add_one_le_exp (0.14 : ℝ)
  have h6 : Real.exp 0.14 ≤ 1.152 := h4.trans (by norm_num [sum_range_succ, Nat.factorial])
  have h7 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
  have h8 : 2.7182818283 ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
  rw [h3, abs_le]
  constructor
  · nlinarith [mul_le_mul h8 h5 (by norm_num) (by positivity)]
  · nlinarith [mul_le_mul h7 h6 (by positivity) (by positivity)]

/-- **p. 132** (`holland1983:one-mutual-off-diagonal`). Except for the pair `(9, 16)`, the mutual
choices occur within the diagonal blocks. -/
theorem sampson_mutual_offDiagonal (i j : Fin 18) (hij : i < j) :
    (sampson.1 i j = true ∧ sampson.1 j i = true ∧ sampsonBlocks i ≠ sampsonBlocks j) ↔
      i = 8 ∧ j = 15 := by
  revert i j
  decide +kernel

/-- **p. 132** (`holland1983:zero-column`). The column of node 1 is zero, and it is the only one. -/
theorem sampson_zero_column (j : Fin 18) : (∀ i, sampson.1 i j = false) ↔ j = 0 := by
  revert j
  decide +kernel

/-- The results on Sampson's data for any adjacency matrix and blocks given by the choices and the
block sizes of Figure 4. -/
theorem sampson_summary (x : AdjArray (Fin 18) Bool) (b : Fin 18 → Fin 3)
    (hx : ∀ i j, x.1 i j = decide (j ∈ sampsonChoices i))
    (hb : ∀ i, b i = if i.1 < 7 then 0 else if i.1 < 14 then 1 else 2) :
    numMutuals b x = 15 ∧ |deltaM b x - 1.046| ≤ 0.0005 ∧
      (∃ ρ : ℝ, |ρ - 1.01| ≤ 0.005 ∧ ∀ ρ', ρ' ≠ ρ →
        ⨆ θ, Real.log (sbrProb b ρ' θ x) < ⨆ θ, Real.log (sbrProb b ρ θ x)) ∧
      |logLikelihoodRatio b x - 3.13| ≤ 0.005 := by
  obtain rfl : x = sampson := Subtype.ext (funext₂ hx)
  obtain rfl : b = sampsonBlocks := funext hb
  obtain ⟨ρ, h1, -, h2⟩ := sampson_fit
  exact ⟨figure5_counts.2.2, sampson_deltaM, ⟨ρ, h1, h2⟩, sampson_llr⟩

end Holland1983
