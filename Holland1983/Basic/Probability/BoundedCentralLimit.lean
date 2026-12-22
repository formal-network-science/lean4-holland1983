module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.ProductMeasure

/-! # The central limit theorem for bounded triangular arrays, and Slutsky's theorem

A sum of independent centred random variables, uniformly bounded, divided by its standard deviation,
converges in distribution to the standard normal law as soon as its variance tends to infinity. The
summands may change with `n`, and so may the probability space. Slutsky's theorem is stated for
variables on probability spaces that change with `n`. -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- The difference of two products of complex numbers of norm at most one is at most the sum of the
differences of the factors. -/
private lemma norm_prod_sub_prod_le_sum {κ : Type*} (s : Finset κ) {a b : κ → ℂ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : ‖∏ j ∈ s, a j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ha j
    calc ‖a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j‖
        = ‖(a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖ := by
          congr 1; ring
      _ ≤ ‖a i - b i‖ * ‖∏ j ∈ s, a j‖ + ‖b i‖ * ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖a i - b i‖ * 1 + 1 * ∑ j ∈ s, ‖a j - b j‖ := by
          gcongr
          exact hb i
      _ = ‖a i - b i‖ + ∑ j ∈ s, ‖a j - b j‖ := by ring

/-- The second order expansion of `exp (i x)` for `|x| ≤ 1`, with a cubic error. -/
private lemma norm_exp_mul_I_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - (x ^ 2 / 2 : ℝ))‖ ≤ |x| ^ 3 := by
  have hn : ‖(x * Complex.I : ℂ)‖ = |x| := by simp
  have h := Complex.exp_bound (x := x * Complex.I) (hn.trans_le hx) (n := 3) (by norm_num)
  rw [hn] at h
  have he : ∑ m ∈ Finset.range 3, (x * Complex.I : ℂ) ^ m / (m.factorial : ℂ) =
      1 + x * Complex.I - (x ^ 2 / 2 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [he] at h
  refine h.trans ?_
  have : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  norm_num [Nat.factorial]
  nlinarith

/-- The characteristic function of a centred variable bounded by `C`, at a point `u` with
`|u| C ≤ 1`, differs from that of the centred normal law of the same variance by at most
`2 C |u|³` times the variance. -/
private lemma norm_charFun_sub_exp_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {Y : Ω₀ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : AEMeasurable Y μ)
    (hbd : ∀ᵐ ω ∂μ, |Y ω| ≤ C) (hmean : ∫ ω, Y ω ∂μ = 0) {u : ℝ} (hu : |u| * C ≤ 1) :
    ‖charFun (μ.map Y) u - Complex.exp ((-(u ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / 2) : ℝ))‖ ≤
      2 * C * |u| ^ 3 * ∫ ω, Y ω ^ 2 ∂μ := by
  set v := ∫ ω, Y ω ^ 2 ∂μ with hv
  have hiY : Integrable Y μ := .of_bound hm.aestronglyMeasurable C hbd
  have hsq : ∀ᵐ ω ∂μ, Y ω ^ 2 ≤ C ^ 2 := by
    filter_upwards [hbd] with ω h
    exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have hiY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := by
    refine .of_bound (hm.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
    filter_upwards [hsq] with ω h
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hv0 : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hvC : v ≤ C ^ 2 := by
    refine (integral_mono_ae hiY2 (integrable_const (C ^ 2)) hsq).trans ?_
    simp
  have hexp : Integrable (fun ω ↦ Complex.exp ((u * Y ω : ℝ) * Complex.I)) μ := by
    refine .of_bound (C := 1) (by fun_prop) (.of_forall fun ω ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hchar : charFun (μ.map Y) u = ∫ ω, Complex.exp ((u * Y ω : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hm (by fun_prop)]
    simp
  have hi1 : Integrable (fun ω ↦ ((u * Y ω : ℝ) * Complex.I : ℂ)) μ :=
    (hiY.const_mul u).ofReal.mul_const _
  have hi2 : Integrable (fun ω ↦ (((u * Y ω) ^ 2 / 2 : ℝ) : ℂ)) μ := by
    have h : Integrable (fun ω ↦ (u * Y ω) ^ 2 / 2) μ :=
      (hiY2.const_mul (u ^ 2 / 2)).congr (.of_forall fun ω ↦ by ring)
    exact h.ofReal
  have hi3 : Integrable (fun ω ↦ (1 + (u * Y ω : ℝ) * Complex.I : ℂ)) μ :=
    (integrable_const _).add hi1
  have hpoly : ∫ ω, (1 + (u * Y ω : ℝ) * Complex.I - ((u * Y ω) ^ 2 / 2 : ℝ) : ℂ) ∂μ =
      ((1 - u ^ 2 * v / 2 : ℝ) : ℂ) := by
    rw [integral_sub hi3 hi2, integral_add (integrable_const _) hi1,
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_const_mul, hmean]
    have : ∫ ω, (u * Y ω) ^ 2 / 2 ∂μ = u ^ 2 * v / 2 := by
      rw [integral_div, hv, ← integral_const_mul]
      simp_rw [mul_pow]
    rw [this]
    simp
  have hi4 : Integrable (fun ω ↦
      (1 + (u * Y ω : ℝ) * Complex.I - ((u * Y ω) ^ 2 / 2 : ℝ) : ℂ)) μ := hi3.sub hi2
  have h1 : ‖charFun (μ.map Y) u - ((1 - u ^ 2 * v / 2 : ℝ) : ℂ)‖ ≤ C * |u| ^ 3 * v := by
    rw [hchar, ← hpoly, ← integral_sub hexp hi4, hv,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hiY2.const_mul _) ?_
    filter_upwards [hbd] with ω h
    have hx : |u * Y ω| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg u)).trans hu
    refine (norm_exp_mul_I_sub_le hx).trans ?_
    calc |u * Y ω| ^ 3 = |u| ^ 3 * (|Y ω| * Y ω ^ 2) := by
          rw [abs_mul, ← sq_abs (Y ω)]; ring
      _ ≤ |u| ^ 3 * (C * Y ω ^ 2) := by gcongr
      _ = C * |u| ^ 3 * Y ω ^ 2 := by ring
  have hw0 : 0 ≤ u ^ 2 * v / 2 := by positivity
  have huC : 0 ≤ |u| * C := by positivity
  have hw1 : u ^ 2 * v ≤ (|u| * C) ^ 2 := by
    rw [mul_pow, sq_abs]
    gcongr
  have hw2 : (|u| * C) ^ 2 ≤ |u| * C := by nlinarith
  have h2 : ‖((1 - u ^ 2 * v / 2 : ℝ) : ℂ) - Complex.exp ((-(u ^ 2 * v / 2) : ℝ))‖ ≤
      C * |u| ^ 3 * v := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -(u ^ 2 * v / 2)) (by
      rw [abs_neg, abs_of_nonneg hw0]; linarith)
    calc |Real.exp (-(u ^ 2 * v / 2)) - (1 - u ^ 2 * v / 2)|
        = |Real.exp (-(u ^ 2 * v / 2)) - 1 - -(u ^ 2 * v / 2)| := by congr 1; ring
      _ ≤ (-(u ^ 2 * v / 2)) ^ 2 := h
      _ = u ^ 2 * v / 4 * (u ^ 2 * v) := by ring
      _ ≤ u ^ 2 * v / 4 * (|u| * C) := mul_le_mul_of_nonneg_left (hw1.trans hw2) (by positivity)
      _ ≤ u ^ 2 * v * (|u| * C) := by gcongr; linarith
      _ = C * |u| ^ 3 * v := by rw [← sq_abs u]; ring
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ ((1 - u ^ 2 * v / 2 : ℝ) : ℂ) _
    _ ≤ C * |u| ^ 3 * v + C * |u| ^ 3 * v := add_le_add h1 h2
    _ = 2 * C * |u| ^ 3 * v := by ring

/-- Convergence in distribution depends only on the laws of the variables, so that variables on
spaces that change with `n` may be replaced by the coordinates on the product space. -/
private lemma tendstoInDistribution_eval_iff {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution (fun n (ω : ∀ n, Ω n) ↦ X n (ω n)) atTop Z
      (fun _ ↦ Measure.infinitePi P) P' ↔ TendstoInDistribution X atTop Z P P' := by
  have he n : (Measure.infinitePi P).map (fun ω ↦ X n (ω n)) = (P n).map (X n) :=
    (AEMeasurable.map_map_of_aemeasurable (by rw [Measure.infinitePi_map_eval]; exact hX n)
      (measurable_pi_apply n).aemeasurable).symm.trans (by rw [Measure.infinitePi_map_eval])
  have hm n : AEMeasurable (fun ω : ∀ n, Ω n ↦ X n (ω n)) (Measure.infinitePi P) :=
    (hX n).comp_quasiMeasurePreserving
      (measurePreserving_eval_infinitePi P n).quasiMeasurePreserving
  rw [tendstoInDistribution_iff_tendsto_charFun hm hZ,
    tendstoInDistribution_iff_tendsto_charFun hX hZ]
  simp_rw [he]

/-- Convergence in probability to a constant, for variables on spaces that change with `n`, seen on
the product space. -/
private lemma tendstoInMeasure_eval {R : ∀ n, Ω n → ℝ} {c : ℝ}
    (hR : ∀ n, AEMeasurable (R n) (P n))
    (h : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |R n ω - c|}) atTop (𝓝 0)) :
    TendstoInMeasure (Measure.infinitePi P) (fun n (ω : ∀ n, Ω n) ↦ R n (ω n)) atTop
      (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine (h ε hε).congr fun n ↦ ?_
  have hs : NullMeasurableSet {ω | ε ≤ |R n ω - c|} (P n) :=
    nullMeasurableSet_le aemeasurable_const ((hR n).sub_const c).norm
  exact ((measurePreserving_eval_infinitePi P n).measureReal_preimage hs).symm

/-- **Central limit theorem** for bounded triangular arrays (Lindeberg's condition holds trivially
for summands bounded by a constant when the variance of the sum tends to infinity). -/
theorem tendstoInDistribution_sum_div_sqrt_of_bounded {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {Y : ∀ n, ι n → Ω n → ℝ} {C : ℝ} (hm : ∀ n i, AEMeasurable (Y n i) (P n))
    (hind : ∀ n, iIndepFun (Y n) (P n)) (hbd : ∀ n i, ∀ᵐ ω ∂P n, |Y n i ω| ≤ C)
    (hmean : ∀ n i, ∫ ω, Y n i ω ∂P n = 0)
    (hvar : Tendsto (fun n ↦ ∑ i, ∫ ω, Y n i ω ^ 2 ∂P n) atTop atTop)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ (∑ i, Y n i ω) / √(∑ i, ∫ ω, Y n i ω ^ 2 ∂P n)) atTop Z
      P P' := by
  have hm' n : AEMeasurable (fun ω ↦ ∑ i, Y n i ω) (P n) :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hm n i
  refine .of_tendsto_charFun (fun n ↦ (hm' n).div_const _) hZ.aemeasurable fun t ↦ ?_
  set s : ℕ → ℝ := fun n ↦ √(∑ i, ∫ ω, Y n i ω ^ 2 ∂P n) with hs
  have hs_top : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hvar
  have hbd' n i : ∀ᵐ ω ∂P n, |Y n i ω| ≤ |C| := (hbd n i).mono fun _ h ↦ h.trans (le_abs_self C)
  have hchar n : charFun ((P n).map fun ω ↦ (∑ i, Y n i ω) / s n) t =
      ∏ i, charFun ((P n).map (Y n i)) ((s n)⁻¹ * t) := by
    simp_rw [div_eq_inv_mul]
    rw [charFun_map_mul_comp (hm' n), (hind n).charFun_map_fun_sum_eq_prod (hm n),
      Finset.prod_apply]
  have hbound : ∀ᶠ n in atTop, ‖charFun ((P n).map fun ω ↦ (∑ i, Y n i ω) / s n) t -
      charFun (P'.map Z) t‖ ≤ 2 * |C| * |t| ^ 3 * (s n)⁻¹ := by
    filter_upwards [hs_top.eventually_ge_atTop (|t| * |C|), hs_top.eventually_gt_atTop 0]
      with n h1 h0
    have hu : |(s n)⁻¹ * t| = (s n)⁻¹ * |t| := by rw [abs_mul, abs_of_pos (inv_pos.2 h0)]
    have hu1 : |(s n)⁻¹ * t| * |C| ≤ 1 := by
      rw [hu, mul_assoc, inv_mul_le_one₀ h0]
      exact h1
    have hsum : ∑ i, ∫ ω, Y n i ω ^ 2 ∂P n = s n ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm
    have hlim : charFun (P'.map Z) t =
        ∏ i, Complex.exp ((-(((s n)⁻¹ * t) ^ 2 * (∫ ω, Y n i ω ^ 2 ∂P n) / 2) : ℝ)) := by
      rw [← Complex.exp_sum, ← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, hsum, hZ.map_eq, charFun_gaussianReal]
      have : ((s n)⁻¹ * t) ^ 2 * s n ^ 2 = t ^ 2 := by field_simp
      rw [this]
      congr 1
      push_cast
      ring
    rw [hchar, hlim]
    refine (norm_prod_sub_prod_le_sum _ (fun i ↦ ?_) fun i ↦ ?_).trans ?_
    · have := (Measure.isProbabilityMeasure_map_iff (hm n i)).2 inferInstance
      exact norm_charFun_le_one _
    · rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.exp_le_one_iff, neg_nonpos]
      have : 0 ≤ ∫ ω, Y n i ω ^ 2 ∂P n := integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    · refine (Finset.sum_le_sum fun i _ ↦ norm_charFun_sub_exp_le (abs_nonneg C) (hm n i)
        (hbd' n i) (hmean n i) hu1).trans_eq ?_
      rw [← Finset.mul_sum, hsum, hu]
      field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  simpa using (tendsto_inv_atTop_zero.comp hs_top).const_mul (2 * |C| * |t| ^ 3)

/-- **Slutsky's theorem** on varying probability spaces: if `X n` converges in distribution to `Z`
and `Y n - X n` converges to `0` in probability, then `Y n` converges in distribution to `Z`. -/
theorem tendstoInDistribution_of_sub_tendsto_zero {X Y : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') (hY : ∀ n, AEMeasurable (Y n) (P n))
    (h : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Y n ω - X n ω|}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z P P' := by
  have hXm := hX.forall_aemeasurable
  rw [← tendstoInDistribution_eval_iff hY hX.aemeasurable_limit]
  rw [← tendstoInDistribution_eval_iff hXm hX.aemeasurable_limit] at hX
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hX ?_ fun n ↦
    (hY n).comp_quasiMeasurePreserving
      (measurePreserving_eval_infinitePi P n).quasiMeasurePreserving
  exact tendstoInMeasure_eval (R := fun n ω ↦ Y n ω - X n ω) (c := 0)
    (fun n ↦ (hY n).sub (hXm n)) (by simpa using h)

/-- **Slutsky's theorem** for products on varying probability spaces: if `X n` converges in
distribution to `Z` and `R n` converges to the constant `c` in probability, then `R n * X n`
converges in distribution to `c * Z`. -/
theorem tendstoInDistribution_mul_of_tendsto_const {X R : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X atTop Z P P') (hR : ∀ n, AEMeasurable (R n) (P n))
    (h : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |R n ω - c|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ R n ω * X n ω) atTop (fun ω ↦ c * Z ω) P P' := by
  have hXm := hX.forall_aemeasurable
  rw [← tendstoInDistribution_eval_iff (X := fun n ω ↦ R n ω * X n ω)
    (fun n ↦ (hR n).mul (hXm n)) (hX.aemeasurable_limit.const_mul c)]
  rw [← tendstoInDistribution_eval_iff hXm hX.aemeasurable_limit] at hX
  exact hX.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (by fun_prop) (tendstoInMeasure_eval hR h) fun n ↦
      (hR n).comp_quasiMeasurePreserving
        (measurePreserving_eval_infinitePi P n).quasiMeasurePreserving

/-- A sequence that converges in distribution is bounded in probability. -/
theorem TendstoInDistribution.exists_bound {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (P n).real {ω | B ≤ |X n ω|} ≤ ε := by
  have hZ := hX.aemeasurable_limit
  have hprob : IsProbabilityMeasure (P'.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have hF (k : ℕ) : IsClosed {x : ℝ | (k : ℝ) + 1 ≤ |x|} :=
    isClosed_le continuous_const continuous_abs
  -- the tails of the limit law tend to zero
  have htail : Tendsto (fun k : ℕ ↦ (P'.map Z) {x : ℝ | (k : ℝ) + 1 ≤ |x|}) atTop (𝓝 0) := by
    have hanti : Antitone fun k : ℕ ↦ {x : ℝ | (k : ℝ) + 1 ≤ |x|} := by
      intro k l hkl x hx
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      simp only [Set.mem_ofPred_eq] at hx ⊢
      linarith
    have hinter : ⋂ k : ℕ, {x : ℝ | (k : ℝ) + 1 ≤ |x|} = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      exact ⟨k, by linarith⟩
    have := tendsto_measure_iInter_atTop (μ := P'.map Z)
      (fun k ↦ (hF k).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rwa [hinter, measure_empty] at this
  obtain ⟨k, hk⟩ := (htail.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨k + 1, by positivity, ?_⟩
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hF k)
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hk)] with n hn
  have hn' : (P n).map (X n) {x : ℝ | (k : ℝ) + 1 ≤ |x|} < ENNReal.ofReal ε := hn
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) (hF k).measurableSet] at hn'
  exact ENNReal.toReal_le_of_le_ofReal hε.le hn'.le

end ProbabilityTheory
