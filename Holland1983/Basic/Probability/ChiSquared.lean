module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The chi-square law with one degree of freedom -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-- On the positive half-line, the gamma density of shape `1/2` and rate `1/2` pulled back along
`x ↦ x ^ 2` is twice the standard normal density. -/
private lemma chiSquared_pdf_comp_sq {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal |2 * x| * gammaPDF (1 / 2) (1 / 2) (x ^ 2) = 2 * gaussianPDF 0 1 x := by
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
  rw [gammaPDF_of_nonneg (sq_nonneg x), gaussianPDF, h2, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul zero_le_two, abs_of_pos (by positivity)]
  congr 1
  have hpow : (x ^ 2) ^ ((1 : ℝ) / 2 - 1) = x⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg_one]
    norm_num
  have hhalf : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) = (√2)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  have hexp : -(1 / 2 * x ^ 2) = -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by
    push_cast
    ring
  rw [hpow, hhalf, Real.Gamma_one_half_eq, gaussianPDFReal, hexp, NNReal.coe_one,
    mul_one (2 * Real.pi), Real.sqrt_mul zero_le_two, mul_inv]
  field_simp

/-- The square of a standard normal variable has the gamma law of shape `1/2` and rate `1/2`, which
is the chi-square law with one degree of freedom. -/
theorem gaussianReal_map_sq :
    (gaussianReal 0 1).map (fun x ↦ x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  have hsq : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  ext s hs
  have hT : MeasurableSet ((fun x : ℝ ↦ x ^ 2) ⁻¹' s) := hsq hs
  rw [Measure.map_apply hsq hs, gaussianReal_apply 0 one_ne_zero, gammaMeasure,
    withDensity_apply _ hs, ← lintegral_indicator hT, ← lintegral_indicator hs]
  set F : ℝ → ENNReal := ((fun x : ℝ ↦ x ^ 2) ⁻¹' s).indicator (gaussianPDF 0 1) with hF
  set G : ℝ → ENNReal := s.indicator (gammaPDF (1 / 2) (1 / 2)) with hG
  -- the normal density is even, so that the two half-lines contribute equally
  have hFeven x : F (-x) = F x := by
    have hφ : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by simp [gaussianPDF, gaussianPDFReal]
    by_cases h : x ^ 2 ∈ s
    · simp [hF, h, hφ]
    · simp [hF, h]
  have hFneg : ∫⁻ x in Set.Iic 0, F x = ∫⁻ x in Set.Ioi 0, F x := by
    rw [← setLIntegral_congr Iio_ae_eq_Iic,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding F (Set.Iio 0)]
    simp [hFeven]
  -- the gamma law has no mass on the negative half-line
  have hGneg : ∫⁻ x in Set.Iic 0, G x = 0 := by
    rw [← setLIntegral_congr Iio_ae_eq_Iic]
    refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
    simp [hG, gammaPDF_of_neg (Set.mem_Iio.1 hx)]
  -- the change of variables `y = x ^ 2` on the positive half-line
  have himage : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact pow_pos (Set.mem_Ioi.1 hx) 2
    · intro hy
      exact ⟨√y, Real.sqrt_pos.2 hy, Real.sq_sqrt (le_of_lt hy)⟩
  have hGpos : ∫⁻ x in Set.Ioi 0, G x = 2 * ∫⁻ x in Set.Ioi 0, F x := by
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
      (f := fun x ↦ x ^ 2) (f' := fun x ↦ 2 * x) measurableSet_Ioi
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
      (fun x hx y hy h ↦ (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 h) G
    rw [himage] at hcv
    rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    by_cases h : x ^ 2 ∈ s
    · simpa [hF, hG, h] using chiSquared_pdf_comp_sq (Set.mem_Ioi.1 hx)
    · simp [hF, hG, h]
  rw [← lintegral_add_compl F measurableSet_Ioi, ← lintegral_add_compl G measurableSet_Ioi,
    Set.compl_Ioi, hFneg, hGneg, hGpos, add_zero, two_mul]

end ProbabilityTheory
