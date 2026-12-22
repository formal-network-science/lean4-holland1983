module

public import Holland1983.DensityEstimation
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Uniform

/-! # Section 5.2: generating the blocks, a Bayesian problem

The Bayesian stochastic blockmodel: independent assignments of the nodes to the blocks with
probabilities `λ`, independent priors for the block densities, of type L (a beta law) or U (the
uniform law), and the posterior probabilities of the block memberships. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset Filter Topology

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K] {lam : K → ℝ}

section BlockSizes

variable [MeasurableSpace K] [MeasurableSingletonClass K] {c : Ω → V → K}

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- The number of assignments of the nodes to the blocks with the block sizes `k` is a multinomial
coefficient: it is the coefficient of `∏_j X_j ^ k_j` in `(∑_j X_j) ^ g`. -/
private theorem card_blockSizes (k : K → ℕ) (hk : ∑ j, k j = Fintype.card V) :
    #{d : V → K | ∀ j, #(block d j) = k j} = Nat.multinomial univ k := by
  classical
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) (Finsupp.equivFunOnFinite.symm k)
    (Fintype.card V)
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _), ite_eq_left (by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; exact hk)] at h
  have h2 : (∑ j : K, MvPolynomial.X j : MvPolynomial K ℕ) ^ Fintype.card V =
      ∑ d : V → K, ∏ j, MvPolynomial.X j ^ #(block d j) := by
    rw [← card_univ, ← prod_const, prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [← prod_fiberwise' univ d]
    exact prod_congr rfl fun j _ ↦ prod_const _
  rw [h2, MvPolynomial.coeff_sum] at h
  simp only [MvPolynomial.coeff_prod_X_pow, sum_boole, Nat.cast_id] at h
  rw [Finsupp.coe_equivFunOnFinite_symm] at h
  rw [← h]
  congr 1
  ext d
  simp only [mem_filter, mem_univ, true_and, Finsupp.ext_iff, Finsupp.indicator_apply, dite_true]
  exact forall_congr' fun j ↦ eq_comm

omit [IsProbabilityMeasure P] [LinearOrder V] [Fintype K] [LinearOrder K] in
/-- The probability of the assignment `d` of the nodes to the blocks. -/
private theorem measureReal_assignment (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = lam j) (d : V → K) :
    P.real {ω | c ω = d} = ∏ i, lam (d i) := by
  have h := hc.measure_inter_preimage_eq_mul univ (sets := fun i ↦ {d i})
    fun i _ ↦ measurableSet_singleton _
  have h1 : {ω | c ω = d} = ⋂ i ∈ univ, (fun ω ↦ c ω i) ⁻¹' {d i} := by
    ext ω
    simp [funext_iff]
  rw [h1, measureReal_def, h, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ ↦ hl i (d i)

omit [LinearOrder V] [Fintype V] [LinearOrder K] in
/-- If the outer probabilities of the blocks add up to 1, the block of a node is a random
variable. -/
private theorem aemeasurable_assignment (hl : ∀ i j, P.real {ω | c ω i = j} = lam j)
    (hl1 : ∑ j, lam j = 1) (i : V) : AEMeasurable (fun ω ↦ c ω i) P := by
  classical
  have : Nonempty K := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hl1
  have hs (j : K) : NullMeasurableSet {ω | c ω i = j} P := by
    set A := {ω | c ω i = j} with hA
    have hle : P.real A + P.real Aᶜ ≤ 1 := by
      have h1 : Aᶜ = ⋃ l ∈ univ.erase j, {ω | c ω i = l} := by
        ext ω; simp [hA]
      calc P.real A + P.real Aᶜ ≤ lam j + ∑ l ∈ univ.erase j, lam l := by
            rw [h1, hA, hl i j]
            refine add_le_add_right ((measureReal_biUnion_finset_le _ _).trans_eq ?_) _
            exact sum_congr rfl fun l _ ↦ hl i l
        _ = 1 := by rw [add_sum_erase _ _ (mem_univ j), hl1]
    have hu : toMeasurable P A ∪ toMeasurable P Aᶜ = Set.univ :=
      Set.eq_univ_of_univ_subset ((Set.union_compl_self A).ge.trans
        (Set.union_subset_union (subset_toMeasurable _ _) (subset_toMeasurable _ _)))
    have h0 : P.real (toMeasurable P A ∩ toMeasurable P Aᶜ) ≤ 0 := by
      have h := measureReal_union_add_inter (μ := P) (s := toMeasurable P A)
        (measurableSet_toMeasurable P Aᶜ)
      rw [hu, probReal_univ] at h
      simp only [measureReal_def, measure_toMeasurable] at h hle ⊢
      linarith
    have h0 : P (toMeasurable P A ∩ toMeasurable P Aᶜ) = 0 :=
      (measureReal_eq_zero_iff).1 (h0.antisymm measureReal_nonneg)
    refine (measurableSet_toMeasurable P A).nullMeasurableSet.congr ?_
    have h2 : toMeasurable P A \ A ⊆ toMeasurable P A ∩ toMeasurable P Aᶜ :=
      fun ω hω ↦ ⟨hω.1, subset_toMeasurable P Aᶜ hω.2⟩
    refine ae_eq_set.2 ⟨measure_mono_null h2 h0, ?_⟩
    rw [Set.sdiff_eq_empty.2 (subset_toMeasurable P A), measure_empty]
  refine NullMeasurable.aemeasurable fun s _ ↦ ?_
  have h1 : (fun ω ↦ c ω i) ⁻¹' s = ⋃ j ∈ s, {ω | c ω i = j} := by ext ω; simp
  rw [h1]
  exact NullMeasurableSet.biUnion (Set.to_countable s) fun j _ ↦ hs j

/-- **p. 134** (`holland1983:multinomial`). If the nodes are assigned to the blocks independently,
node `i` to block `j` with probability `λ_j`, `λ` a probability vector, the block sizes are
multinomially distributed with parameters `g`, the number of nodes, and `λ`. -/
theorem blockSizes_multinomial (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = lam j) (hl1 : ∑ j, lam j = 1) (k : K → ℕ)
    (hk : ∑ j, k j = Fintype.card V) :
    P.real {ω | ∀ j, #(block (c ω) j) = k j} = Nat.multinomial univ k * ∏ j, lam j ^ k j := by
  have hm : AEMeasurable c P := aemeasurable_pi_iff.2 (aemeasurable_assignment hl hl1)
  have h1 (p : (V → K) → Prop) [DecidablePred p] :
      P.real {ω | p (c ω)} = ∑ d with p d, P.real {ω | c ω = d} := by
    have h2 (q : (V → K) → Prop) : P.real {ω | q (c ω)} = (P.map c).real {d | q d} :=
      (map_measureReal_apply_of_aemeasurable hm (Set.toFinite _).measurableSet).symm
    rw [h2 p, sum_congr rfl fun d _ ↦ h2 (· = d)]
    have := Measure.isFiniteMeasure_map P c
    refine Eq.trans ?_ (sum_measureReal_singleton (μ := P.map c) {d | p d}).symm
    simp
  rw [h1 fun d ↦ ∀ j, #(block d j) = k j]
  simp only [measureReal_assignment hc hl]
  rw [← card_blockSizes k hk, ← nsmul_eq_mul]
  refine sum_eq_card_nsmul fun d hd ↦ ?_
  rw [← prod_fiberwise' univ d]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [prod_const, ← (mem_filter.1 hd).2 j]
  rfl

omit [Fintype V] [LinearOrder V] in
/-- **p. 134** (`holland1983:rows-iid`). The rows of the block-membership indicator matrix `C`,
`C_ij = 1` if `i ∈ B_j`, are independent and identically distributed, with `P(C_ij = 1) = λ_j`,
`λ` a probability vector. -/
theorem membership_rows_iid (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = lam j) (hl1 : ∑ j, lam j = 1) :
    iIndepFun (fun i ω (j : K) ↦ decide (c ω i = j)) P ∧
      (∀ i i', IdentDistrib (fun ω (j : K) ↦ decide (c ω i = j))
        (fun ω j ↦ decide (c ω i' = j)) P P) ∧
      ∀ i j, P.real {ω | decide (c ω i = j) = true} = lam j := by
  have hm := aemeasurable_assignment hl hl1
  have hg : Measurable fun (l j : K) ↦ decide (l = j) := measurable_of_countable _
  refine ⟨hc.comp (fun _ (l j : K) ↦ decide (l = j)) fun _ ↦ hg, fun i i' ↦ ?_, fun i j ↦ ?_⟩
  · refine IdentDistrib.comp (f := fun ω ↦ c ω i) (g := fun ω ↦ c ω i') ⟨hm i, hm i', ?_⟩ hg
    refine Measure.ext_of_singleton fun j ↦ ?_
    rw [Measure.map_apply_of_aemeasurable (hm i) (measurableSet_singleton j),
      Measure.map_apply_of_aemeasurable (hm i') (measurableSet_singleton j)]
    exact (measureReal_eq_measureReal_iff).1 ((hl i j).trans (hl i' j).symm)
  · simp only [decide_eq_true_eq]
    exact hl i j

omit [LinearOrder V] in
/-- The mean and the variance of the size of block `j` are `g λ_j` and `g λ_j (1 - λ_j)`, `λ` a
probability vector. -/
theorem blockSize_mean_var (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = lam j) (hl1 : ∑ j, lam j = 1) (j : K) :
    P[fun ω ↦ (#(block (c ω) j) : ℝ)] = Fintype.card V * lam j ∧
      Var[fun ω ↦ (#(block (c ω) j) : ℝ); P] = Fintype.card V * lam j * (1 - lam j) := by
  have hm := aemeasurable_assignment hl hl1
  let g : K → ℝ := fun l ↦ if l = j then 1 else 0
  have hg : Measurable g := measurable_of_countable _
  have hgm (i : V) : AEMeasurable (fun ω ↦ g (c ω i)) P := hg.comp_aemeasurable (hm i)
  have hL (i : V) : MemLp (fun ω ↦ g (c ω i)) 2 P :=
    MemLp.of_bound (hgm i).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      dsimp only [g]; split_ifs <;> simp)
  have hE (i : V) : ∫ ω, g (c ω i) ∂P = lam j := by
    have h1 : (fun ω ↦ g (c ω i)) = {ω | c ω i = j}.indicator fun _ ↦ 1 := by
      ext ω; simp [g, Set.indicator_apply]
    have h2 : NullMeasurableSet {ω | c ω i = j} P :=
      (hm i).nullMeasurableSet_preimage (measurableSet_singleton j)
    rw [h1, integral_indicator₀ h2, setIntegral_const, smul_eq_mul, mul_one, hl i j]
  have hV (i : V) : Var[fun ω ↦ g (c ω i); P] = lam j * (1 - lam j) := by
    have h1 : (fun ω ↦ g (c ω i)) ^ 2 = fun ω ↦ g (c ω i) := by
      ext ω; dsimp only [g, Pi.pow_apply]; split_ifs <;> simp
    rw [variance_eq_sub (hL i), h1, hE i]
    ring
  have hN : (fun ω ↦ (#(block (c ω) j) : ℝ)) = ∑ i, fun ω ↦ g (c ω i) := by
    ext ω
    rw [Finset.sum_apply]
    simp [g, block]
  constructor
  · rw [hN]
    change ∫ ω, (∑ i, fun ω ↦ g (c ω i)) ω ∂P = _
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hL i).integrable (by norm_num)]
    simp [hE]
  · rw [hN, IndepFun.variance_sum fun i _ ↦ hL i]
    · simp [hV, mul_assoc]
    · intro i _ i' _ hi
      exact (hc.indepFun hi).comp hg hg

omit [LinearOrder V] in
/-- **p. 134** (`holland1983:similar-sizes`). Equal probabilities `λ_j = 1 / t` keep the block sizes
similar: the probability that the fraction of the nodes in a block differs from `1 / t` by `ε` or
more is at most `1 / (g ε²)`. -/
theorem blockSizes_similar (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = 1 / Fintype.card K) [Nonempty V] (j : K) {ε : ℝ}
    (hε : 0 < ε) :
    P.real {ω | ε ≤ |(#(block (c ω) j) : ℝ) / Fintype.card V - 1 / Fintype.card K|} ≤
      1 / (Fintype.card V * ε ^ 2) := by
  have : Nonempty K := ⟨j⟩
  have hg : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have ht : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hl1 : ∑ _j : K, (1 : ℝ) / Fintype.card K = 1 := by simp
  have hm : AEMeasurable c P := aemeasurable_pi_iff.2 (aemeasurable_assignment hl hl1)
  obtain ⟨hE, hV⟩ := blockSize_mean_var hc hl hl1 j
  have hL : MemLp (fun ω ↦ (#(block (c ω) j) : ℝ)) 2 P := by
    refine MemLp.of_bound ((measurable_of_countable fun d : V → K ↦
      (#(block d j) : ℝ)).comp_aemeasurable hm).aestronglyMeasurable (Fintype.card V)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_natCast]
    exact_mod_cast card_le_univ _
  have h := meas_ge_le_variance_div_sq hL (mul_pos hg hε)
  rw [hE, hV] at h
  have hset : {ω | ε ≤ |(#(block (c ω) j) : ℝ) / Fintype.card V - 1 / Fintype.card K|} =
      {ω | Fintype.card V * ε ≤
        |(#(block (c ω) j) : ℝ) - Fintype.card V * (1 / Fintype.card K)|} := by
    ext ω
    have h1 : (#(block (c ω) j) : ℝ) - Fintype.card V * (1 / Fintype.card K) =
        Fintype.card V * ((#(block (c ω) j) : ℝ) / Fintype.card V - 1 / Fintype.card K) := by
      field_simp
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1, abs_mul, abs_of_pos hg, mul_le_mul_iff_right₀ hg]
  have hp0 : (0 : ℝ) ≤ 1 / Fintype.card K := by positivity
  have hp1 : (1 : ℝ) / Fintype.card K ≤ 1 := by
    rw [div_le_one ht]; exact_mod_cast Fintype.card_pos
  rw [hset]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg hg.le hp0) (by linarith))
    (sq_nonneg _)), div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (1 : ℝ) / Fintype.card K * (1 - 1 / Fintype.card K) ≤ 1 := by nlinarith
  calc (Fintype.card V : ℝ) * (1 / Fintype.card K) * (1 - 1 / Fintype.card K) *
        (Fintype.card V * ε ^ 2)
      = (1 / Fintype.card K * (1 - 1 / Fintype.card K)) * (Fintype.card V * ε) ^ 2 := by ring
    _ ≤ 1 * (Fintype.card V * ε) ^ 2 := by gcongr

omit [LinearOrder V] in
/-- **p. 134** (`holland1983:sizes-not-forced`). Equal probabilities `λ_j = 1 / t` do not force the
blocks to be equal: with two or more blocks, they have unequal sizes with positive probability. -/
theorem blockSizes_not_equal (hc : iIndepFun (fun i ω ↦ c ω i) P)
    (hl : ∀ i j, P.real {ω | c ω i = j} = 1 / Fintype.card K) [Nonempty V] [Nontrivial K] :
    0 < P.real {ω | ∃ j j', #(block (c ω) j) ≠ #(block (c ω) j')} := by
  obtain ⟨j, j', hj⟩ := exists_pair_ne K
  have h : P.real {ω | c ω = fun _ ↦ j} = ∏ _i : V, 1 / (Fintype.card K : ℝ) :=
    measureReal_assignment (lam := fun _ ↦ 1 / Fintype.card K) hc hl fun _ ↦ j
  refine (h ▸ prod_pos fun _ _ ↦ by positivity : 0 < P.real {ω | c ω = fun _ ↦ j}).trans_le
    (measureReal_mono fun ω hω ↦ ⟨j, j', ?_⟩)
  rw [Set.mem_ofPred_eq] at hω
  simp [hω, block, hj, Fintype.card_ne_zero]

end BlockSizes

section Priors

/-- **p. 135** (`holland1983:beta-prior`). The prior of the density of a pair-block of type L has
the density `K (1 - π)^(β - 1)` on `[0, 1]`, with the normalizing constant `K = β`. -/
theorem densityPrior_low {β : ℝ} (hβ : 0 < β) :
    densityPrior β true = volume.withDensity (fun p ↦ ENNReal.ofReal
      (if 0 < p ∧ p < 1 then β * (1 - p) ^ (β - 1) else 0)) ∧
      IsProbabilityMeasure (densityPrior β true) := by
  have hb : beta 1 β = 1 / β := by
    have h := (Real.Gamma_pos_of_pos hβ).ne'
    rw [beta, Real.Gamma_one, one_mul, add_comm, Real.Gamma_add_one hβ.ne']
    field_simp
  refine ⟨?_, isProbabilityMeasureBeta one_pos hβ⟩
  change volume.withDensity (betaPDF 1 β) = _
  congr 1
  funext p
  rw [betaPDF_eq, hb]
  simp

/-- The probability of a set under the prior of type L is an integral over a part of `(0, 1)`. -/
private theorem densityPrior_low_real {β : ℝ} (hβ : 0 < β) {s : Set ℝ} (hs : MeasurableSet s) :
    (densityPrior β true).real s = ∫ p in Set.Ioo 0 1 ∩ s, β * (1 - p) ^ (β - 1) := by
  have h1 (p : ℝ) : (if 0 < p ∧ p < 1 then β * (1 - p) ^ (β - 1) else 0) =
      (Set.Ioo 0 1).indicator (fun p ↦ β * (1 - p) ^ (β - 1)) p := by
    simp [Set.indicator_apply]
  have hm : Measurable fun p : ℝ ↦ β * (1 - p) ^ (β - 1) := by fun_prop
  simp only [measureReal_def, (densityPrior_low hβ).1, withDensity_apply _ hs, h1]
  rw [Set.inter_comm, ← setIntegral_indicator measurableSet_Ioo, integral_eq_lintegral_of_nonneg_ae]
  · refine .of_forall fun p ↦ Set.indicator_nonneg (fun p hp ↦ ?_) p
    exact mul_nonneg hβ.le (Real.rpow_nonneg (by linarith [hp.2]) _)
  · exact (hm.indicator measurableSet_Ioo).aestronglyMeasurable

/-- **p. 135** (`holland1983:beta-prior-concentration`). The distribution function of the prior of
type L: the density of the pair-block is at most `ε ∈ [0, 1]` with probability `1 - (1 - ε)^β`. -/
theorem densityPrior_low_Iic {β ε : ℝ} (hβ : 0 < β) (hε : ε ∈ Set.Icc 0 1) :
    (densityPrior β true).real (Set.Iic ε) = 1 - (1 - ε) ^ β := by
  have h1 : (Set.Ioo 0 1 ∩ Set.Iic ε : Set ℝ) =ᵐ[volume] Set.Ioc 0 ε := by
    have h2 : (Set.Ioc 0 1 ∩ Set.Iic ε : Set ℝ) = Set.Ioc 0 ε := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hε.2⟩, h.2⟩⟩
    rw [← h2]
    exact Ioo_ae_eq_Ioc.inter .rfl
  rw [densityPrior_low_real hβ measurableSet_Iic, setIntegral_congr_set h1,
    ← intervalIntegral.integral_of_le hε.1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun p ↦ p ^ (β - 1)) 1,
    integral_rpow (.inl (by linarith))]
  simp only [sub_add_cancel, sub_zero, Real.one_rpow]
  field_simp

/-- **p. 135** (`holland1983:beta-prior-low`). For `β > 1` the prior of type L is concentrated on
low values, to a degree that `β` controls: for every `ε ∈ (0, 1)` the density of the pair-block is
at most `ε` with a probability, `1 - (1 - ε)^β`, larger than its probability `ε` under the uniform
law. -/
theorem densityPrior_low_concentrated {β ε : ℝ} (hβ : 1 < β) (hε : ε ∈ Set.Ioo 0 1) :
    ε < (densityPrior β true).real (Set.Iic ε) := by
  rw [densityPrior_low_Iic (one_pos.trans hβ) (Set.Ioo_subset_Icc_self hε)]
  have h := Real.rpow_lt_self_of_lt_one (sub_pos.2 hε.2) (sub_lt_self 1 hε.1) hβ
  linarith

/-- **p. 135** (`holland1983:beta-prior-high`). If `β` is high, the block densities of the
pair-blocks of type L are assumed a priori to be very small: they are above any `ε > 0` with a
probability that tends to 0 as `β` tends to infinity. -/
theorem densityPrior_low_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β ↦ (densityPrior β true).real (Set.Ioi ε)) atTop (𝓝 0) := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  have h1 : min ε 1 ≤ 1 := min_le_right _ _
  refine squeeze_zero' (.of_forall fun β ↦ measureReal_nonneg)
    ((eventually_gt_atTop 0).mono fun β hβ ↦ ?_)
    (tendsto_rpow_atTop_of_base_lt_one (1 - min ε 1) (by linarith) (by linarith))
  have := (densityPrior_low hβ).2
  calc (densityPrior β true).real (Set.Ioi ε)
      ≤ (densityPrior β true).real (Set.Iic (min ε 1))ᶜ :=
        measureReal_mono fun p hp ↦ by
          rw [Set.compl_Iic]; exact (min_le_left ε 1).trans_lt hp
    _ = (1 - min ε 1) ^ β := by
        rw [probReal_compl_eq_one_sub measurableSet_Iic, densityPrior_low_Iic hβ ⟨h0.le, h1⟩]
        ring

/-- **p. 135** (`holland1983:uniform-prior`). The prior of type U is the uniform law on `[0, 1]`, of
density 1, which is the prior of type L with `β = 1`. -/
theorem densityPrior_uniform (β : ℝ) :
    IsProbabilityMeasure (densityPrior β false) ∧
      densityPrior β false = volume.withDensity (Set.indicator (Set.Icc 0 1) 1) ∧
      densityPrior β false = densityPrior 1 true := by
  have h1 : densityPrior β false = volume.restrict (Set.Icc 0 1) := rfl
  have h2 : densityPrior β false = densityPrior 1 true := by
    have h3 : (fun p : ℝ ↦ ENNReal.ofReal
        (if 0 < p ∧ p < 1 then 1 * (1 - p) ^ ((1 : ℝ) - 1) else 0)) =
          (Set.Ioo 0 1).indicator 1 := by
      ext p
      by_cases hp : 0 < p ∧ p < 1 <;> simp [hp]
    rw [(densityPrior_low one_pos).1, h3, withDensity_indicator_one measurableSet_Ioo, h1]
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  refine ⟨h2 ▸ (densityPrior_low one_pos).2, ?_, h2⟩
  rw [withDensity_indicator_one measurableSet_Icc, h1]

private theorem isProbabilityMeasure_densityPrior {β : ℝ} (hβ : 0 < β) (l : Bool) :
    IsProbabilityMeasure (densityPrior β l) := by
  cases l
  · exact (densityPrior_uniform β).1
  · exact (densityPrior_low hβ).2

private theorem sigmaFinite_densityPrior (β : ℝ) (l : Bool) : SigmaFinite (densityPrior β l) := by
  cases l
  · exact inferInstanceAs (SigmaFinite (volume.restrict (Set.Icc 0 1)))
  · exact SigmaFinite.withDensity_ofReal (betaPDFReal 1 β)

/-- The block densities are in `(0, 1)` almost surely. -/
private theorem ae_densityPrior {β : ℝ} (hβ : 0 < β) (l : Bool) :
    ∀ᵐ p ∂densityPrior β l, p ∈ Set.Ioo 0 1 := by
  have h {β : ℝ} (hβ : 0 < β) : ∀ᵐ p ∂densityPrior β true, p ∈ Set.Ioo 0 1 := by
    have := (densityPrior_low hβ).2
    have h1 : (densityPrior β true).real (Set.Ioo 0 1)ᶜ = 0 := by
      rw [densityPrior_low_real hβ measurableSet_Ioo.compl, Set.inter_compl_self,
        setIntegral_empty]
    exact (measureReal_eq_zero_iff).1 h1
  cases l
  · rw [(densityPrior_uniform β).2.2]
    exact h one_pos
  · exact h hβ

end Priors

section Posterior

variable {L : K → K → Bool} {β : ℝ}

/-! ### The likelihood as a function of the block densities -/

private theorem likelihood_measurable (d : V → K) (x : AdjArray V Bool) :
    Measurable fun π : K × K → ℝ ↦ likelihood d x fun r s ↦ π (r, s) := by
  unfold likelihood
  fun_prop

private theorem likelihood_pos (d : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) : 0 < likelihood d x π :=
  prod_pos fun r _ ↦ prod_pos fun s _ ↦
    mul_pos (pow_pos (hπ r s).1 _) (pow_pos (sub_pos.2 (hπ r s).2) _)

/-- The likelihoods of the matrices add up to 1. -/
private theorem likelihood_sum (d : V → K) {π : K → K → ℝ} (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    ∑ x : AdjArray V Bool, likelihood d x π = 1 := by
  obtain ⟨μ, hμ, hX, hd⟩ := exists_hasBlockDensities d hπ
  simp only [← equation8 hX hd]
  have h := sum_measureReal_singleton (μ := μ) (univ : Finset (AdjArray V Bool))
  rw [coe_univ, probReal_univ] at h
  exact h

omit [LinearOrder K] in
/-- All the block densities are in `(0, 1)` almost surely. -/
private theorem ae_pi_densityPrior (hβ : 0 < β) :
    ∀ᵐ π ∂Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2),
      ∀ e, π e ∈ Set.Ioo 0 1 :=
  have (e : K × K) := isProbabilityMeasure_densityPrior hβ (L e.1 e.2)
  eventually_all.2 fun e ↦ Measure.tendsto_eval_ae_ae.eventually (ae_densityPrior hβ (L e.1 e.2))

private theorem likelihood_integrable (hβ : 0 < β) (d : V → K) (x : AdjArray V Bool) :
    Integrable (fun π : K × K → ℝ ↦ likelihood d x fun r s ↦ π (r, s))
      (Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)) := by
  have (e : K × K) := isProbabilityMeasure_densityPrior hβ (L e.1 e.2)
  refine .of_bound (likelihood_measurable d x).aestronglyMeasurable 1 ?_
  filter_upwards [ae_pi_densityPrior hβ] with π hπ
  have hp (y : AdjArray V Bool) := (likelihood_pos d y fun r s ↦ hπ (r, s)).le
  rw [Real.norm_of_nonneg (hp x), ← likelihood_sum d fun r s ↦ Set.Ioo_subset_Icc_self (hπ (r, s))]
  exact single_le_sum (fun y _ ↦ hp y) (mem_univ x)

/-- The matrix with the entries `X_ij = 1` if `U_ij ≤ π_kl`, `i ∈ B_k`, `j ∈ B_l`, `i ≠ j`, for
independent uniform variables `U_ij`, is a stochastic blockmodel with the block densities `π`. -/
private theorem uniform_likelihood (d : V → K) (x : AdjArray V Bool) {π : K × K → ℝ}
    (hπ : ∀ e, π e ∈ Set.Icc 0 1) :
    (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {U | ∀ i j, i ≠ j → (x.1 i j = true ↔ U (i, j) ≤ π (d i, d j))} =
      likelihood d x fun r s ↦ π (r, s) := by
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (densityPrior_uniform 1).1
  let μ := Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  let X (U : V × V → ℝ) : AdjArray V Bool :=
    ⟨fun i j ↦ decide (i ≠ j ∧ U (i, j) ≤ π (d i, d j)), fun i ↦ by simp⟩
  have hg (q : ℝ) : Measurable fun u : ℝ ↦ decide (u ≤ q) :=
    measurable_to_bool (by convert measurableSet_Iic (a := q) using 1; ext u; simp)
  have hXe (i j : V) (hij : i ≠ j) :
      (fun U ↦ (X U).1 i j) = fun U ↦ decide (U (i, j) ≤ π (d i, d j)) := by
    simp [X, hij]
  have hmp (e : V × V) := measurePreserving_eval
    (fun _ : V × V ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) e
  have hX : IsStochasticBlockmodel X d μ := by
    refine ⟨?_, fun i j i' j' hij hij' hi hj ↦ ?_⟩
    · have h := iIndepFun_pi (μ := fun _ : V × V ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
        (X := fun e u ↦ decide (u ≤ π (d e.1, d e.2))) fun e ↦ (hg _).aemeasurable
      have h := h.precomp (g := fun e : {e : V × V // e.1 ≠ e.2} ↦ e.1) Subtype.val_injective
      convert h using 2 with e
      exact hXe _ _ e.2
    · rw [hXe i j hij, hXe i' j' hij', hi, hj]
      exact IdentDistrib.comp (f := fun U : V × V → ℝ ↦ U (i, j))
        (g := fun U : V × V → ℝ ↦ U (i', j'))
        ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
          (hmp (i, j)).map_eq.trans (hmp (i', j')).map_eq.symm⟩ (hg _)
  have hd : HasBlockDensities X d μ fun r s ↦ π (r, s) := by
    intro i j hij
    have hq := hπ (d i, d j)
    have h1 : {U | (X U).1 i j = true} = (fun U ↦ U (i, j)) ⁻¹' Set.Iic (π (d i, d j)) := by
      ext U
      simp [X, hij]
    have h2 : Set.Iic (π (d i, d j)) ∩ Set.Icc 0 1 = Set.Icc 0 (π (d i, d j)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hq.2⟩⟩
    rw [h1, measureReal_def, (hmp (i, j)).measure_preimage measurableSet_Iic.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Iic, h2, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hq.1]
  rw [← equation8 hX hd x]
  congr 1
  ext U
  simp only [Set.mem_ofPred_eq, Subtype.ext_iff, funext_iff]
  refine forall₂_congr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [ne_eq, not_true_eq_false, false_imp_iff, true_iff]
    rw [(X U).2, x.2]
  · cases hx : x.1 i j <;> simp [X, hij]

omit [IsProbabilityMeasure P] in
/-- **p. 136** (`holland1983:bayes-model`). The Bayesian stochastic blockmodel is generated by
assigning the nodes independently to the blocks according to `λ`, by generating the block densities
`π_kl` from the priors, and by generating `X` from them as in a stochastic blockmodel with these
blocks: from independent uniform variables `U_ij`, `X_ij = 1` if `U_ij ≤ π_kl`, for `i ∈ B_k`,
`j ∈ B_l`, `i ≠ j`. The probability of the assignment `d` and the matrix `x` is then
`bayesJoint lam L β d x`. -/
theorem bayesJoint_generates [MeasurableSpace K] [MeasurableSingletonClass K] {ν : Measure K}
    [IsProbabilityMeasure ν] (hν : ∀ j, ν.real {j} = lam j) (hβ : 0 < β) {c : Ω → V → K}
    {p : Ω → K × K → ℝ} {U : Ω → V × V → ℝ} {X : Ω → AdjArray V Bool}
    (h : HasLaw (fun ω ↦ (c ω, p ω, U ω))
      ((Measure.pi fun _ : V ↦ ν).prod
        ((Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)).prod
          (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc 0 1)))) P)
    (hX : ∀ ω i j, i ≠ j → ((X ω).1 i j = true ↔ U ω (i, j) ≤ p ω (c ω i, c ω j)))
    (d : V → K) (x : AdjArray V Bool) :
    P.real {ω | c ω = d ∧ X ω = x} = bayesJoint lam L β d x := by
  have (e : K × K) := isProbabilityMeasure_densityPrior hβ (L e.1 e.2)
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (densityPrior_uniform 1).1
  let S : Set ((K × K → ℝ) × (V × V → ℝ)) :=
    {q | ∀ i j, i ≠ j → (x.1 i j = true ↔ q.2 (i, j) ≤ q.1 (d i, d j))}
  have hS : MeasurableSet S := by
    have h1 (i j : V) : MeasurableSet {q : (K × K → ℝ) × (V × V → ℝ) |
        q.2 (i, j) ≤ q.1 (d i, d j)} := measurableSet_le (by fun_prop) (by fun_prop)
    simp only [S, Set.ofPred_forall]
    refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ ?_
    by_cases hx : x.1 i j = true
    · simpa [hx] using h1 i j
    · convert (h1 i j).compl using 1
      ext q
      simp [hx]
  have hset : {ω | c ω = d ∧ X ω = x} = (fun ω ↦ (c ω, p ω, U ω)) ⁻¹' ({d} ×ˢ S) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, S]
    refine and_congr_right fun hd ↦ ?_
    rw [Subtype.ext_iff, funext_iff]
    simp only [funext_iff]
    refine forall₂_congr fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, false_imp_iff, iff_true]
      rw [(X ω).2, x.2]
    · rw [Bool.eq_iff_iff, hX ω i j hij, hd]
      simp [hij, iff_comm]
  have hP : P.real {ω | c ω = d ∧ X ω = x} = (∏ i, lam (d i)) *
      ((Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)).prod
        (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).real S := by
    have hm : MeasurableSet (({d} : Set (V → K)) ×ˢ S) := (measurableSet_singleton d).prod hS
    rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable h.aemeasurable hm, h.map_eq,
      Measure.prod_prod, ENNReal.toReal_mul, Measure.pi_singleton, ENNReal.toReal_prod]
    congr 1
    exact prod_congr rfl fun i _ ↦ hν (d i)
  rw [hP, bayesJoint, measureReal_def, Measure.prod_apply hS]
  congr 1
  rw [← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (.of_forall fun π ↦ measure_lt_top _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_pi_densityPrior hβ] with π hπ
  exact uniform_likelihood d x fun e ↦ Set.Ioo_subset_Icc_self (hπ e)

/-- The probabilities `bayesJoint lam L β c x` are nonnegative and add up to 1, and each matrix has
positive probability if the `λ_j` are positive. -/
theorem bayesJoint_sum (hl : ∀ j, 0 < lam j) (hl1 : ∑ j, lam j = 1) (hβ : 0 < β) :
    (∀ (c : V → K) (x : AdjArray V Bool), 0 < bayesJoint lam L β c x) ∧
      ∑ c : V → K, ∑ x : AdjArray V Bool, bayesJoint lam L β c x = 1 := by
  have (e : K × K) := isProbabilityMeasure_densityPrior hβ (L e.1 e.2)
  constructor
  · intro c x
    refine mul_pos (prod_pos fun i _ ↦ hl _) ?_
    rw [integral_pos_iff_support_of_nonneg_ae ?_ (likelihood_integrable hβ c x)]
    · have h1 : ∀ᵐ π ∂Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2),
          π ∈ Function.support fun π : K × K → ℝ ↦ likelihood c x fun r s ↦ π (r, s) := by
        filter_upwards [ae_pi_densityPrior hβ] with π hπ
        exact (likelihood_pos c x fun r s ↦ hπ (r, s)).ne'
      refine pos_iff_ne_zero.2 fun h0 ↦ ?_
      obtain ⟨π, hπ, hπ'⟩ := (h1.and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
      exact hπ' hπ
    · filter_upwards [ae_pi_densityPrior hβ] with π hπ
      exact (likelihood_pos c x fun r s ↦ hπ (r, s)).le
  · have h1 (c : V → K) : ∑ x : AdjArray V Bool, bayesJoint lam L β c x = ∏ i, lam (c i) := by
      simp only [bayesJoint]
      rw [← mul_sum, ← integral_finsetSum _ fun x _ ↦ likelihood_integrable hβ c x]
      have h2 : ∫ π : K × K → ℝ, ∑ x : AdjArray V Bool, likelihood c x (fun r s ↦ π (r, s))
          ∂Measure.pi (fun e : K × K ↦ densityPrior β (L e.1 e.2)) = ∫ _π : K × K → ℝ, 1
            ∂Measure.pi (fun e : K × K ↦ densityPrior β (L e.1 e.2)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_pi_densityPrior hβ] with π hπ
        exact likelihood_sum c fun r s ↦ Set.Ioo_subset_Icc_self (hπ (r, s))
      rw [h2]
      simp
    simp only [h1]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum, hl1, prod_const_one]

/-- **p. 136** (`holland1983:posterior`). Bayes' theorem: if `c` and `X` have the joint distribution
of the Bayesian stochastic blockmodel, the conditional probability of `C_ij = 1`, that is, of
`i ∈ B_j`, given `X = x`, is `posterior lam L β x i j`. -/
theorem posterior_eq_cond {c : Ω → V → K} {X : Ω → AdjArray V Bool}
    (hc : ∀ d x, P.real {ω | c ω = d ∧ X ω = x} = bayesJoint lam L β d x)
    (hm : ∀ d x, NullMeasurableSet {ω | c ω = d ∧ X ω = x} P)
    (x : AdjArray V Bool) (i : V) (j : K) :
    P[|{ω | X ω = x}].real {ω | c ω i = j} = posterior lam L β x i j := by
  classical
  have h1 (p : (V → K) → Prop) [DecidablePred p] : P.real {ω | X ω = x ∧ p (c ω)} =
      ∑ d with p d, bayesJoint lam L β d x := by
    have h2 : {ω | X ω = x ∧ p (c ω)} = ⋃ d ∈ ({d | p d} : Finset (V → K)),
        {ω | c ω = d ∧ X ω = x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Set.mem_iUnion, exists_prop]
      exact ⟨fun h ↦ ⟨c ω, h.2, rfl, h.1⟩, fun ⟨d, h, h3, h4⟩ ↦ ⟨h4, h3 ▸ h⟩⟩
    rw [h2, measureReal_biUnion_finset₀ ?_ fun d _ ↦ hm d x]
    · exact sum_congr rfl fun d _ ↦ hc d x
    · intro d _ d' _ hd
      refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ω h h' ↦ hd (h.1.symm.trans h'.1))
  have h2 := h1 fun _ ↦ True
  simp only [and_true, filter_true] at h2
  have h3 := h1 fun d ↦ d i = j
  have hn : NullMeasurableSet {ω | X ω = x} P := by
    have : {ω | X ω = x} = ⋃ d : V → K, {ω | c ω = d ∧ X ω = x} := by
      ext ω; simp
    rw [this]
    exact .iUnion fun d ↦ hm d x
  rw [posterior, ← h2, ← h3, measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀' hn, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul,
    measureReal_def, measureReal_def]
  congr 3
  ext ω
  exact and_comm

/-- **p. 136** (`holland1983:posterior-generated`). The conditional probability of `i ∈ B_j` given
`X = x`, for a matrix `X` generated from the Bayesian stochastic blockmodel as in
`bayesJoint_generates`. -/
theorem posterior_eq_cond_of_generated [MeasurableSpace K] [MeasurableSingletonClass K]
    {ν : Measure K} [IsProbabilityMeasure ν] (hν : ∀ j, ν.real {j} = lam j) (hβ : 0 < β)
    {c : Ω → V → K} {p : Ω → K × K → ℝ} {U : Ω → V × V → ℝ} {X : Ω → AdjArray V Bool}
    (h : HasLaw (fun ω ↦ (c ω, p ω, U ω))
      ((Measure.pi fun _ : V ↦ ν).prod
        ((Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)).prod
          (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc 0 1)))) P)
    (hX : ∀ ω i j, i ≠ j → ((X ω).1 i j = true ↔ U ω (i, j) ≤ p ω (c ω i, c ω j)))
    (x : AdjArray V Bool) (i : V) (j : K) :
    P[|{ω | X ω = x}].real {ω | c ω i = j} = posterior lam L β x i j := by
  refine posterior_eq_cond (bayesJoint_generates hν hβ h hX) (fun d y ↦ ?_) x i j
  have hm := h.aemeasurable
  have hcm : AEMeasurable c P := hm.fst
  have hpm (e : K × K) : AEMeasurable (fun ω ↦ p ω e) P :=
    (measurable_pi_apply e).comp_aemeasurable hm.snd.fst
  have hUm (e : V × V) : AEMeasurable (fun ω ↦ U ω e) P :=
    (measurable_pi_apply e).comp_aemeasurable hm.snd.snd
  have hset : {ω | c ω = d ∧ X ω = y} = {ω | c ω = d} ∩ ⋂ i, ⋂ j, ⋂ _ : i ≠ j,
      {ω | y.1 i j = true ↔ U ω (i, j) ≤ p ω (d i, d j)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun hd ↦ ?_
    rw [Subtype.ext_iff, funext_iff]
    simp only [funext_iff]
    refine forall₂_congr fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, false_imp_iff, iff_true]
      rw [(X ω).2, y.2]
    · rw [Bool.eq_iff_iff, hX ω i j hij, hd]
      simp [hij, iff_comm]
  rw [hset]
  refine (hcm.nullMeasurableSet_preimage (measurableSet_singleton d)).inter
    (.iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ ?_)
  have h1 : NullMeasurableSet {ω | U ω (i, j) ≤ p ω (d i, d j)} P :=
    nullMeasurableSet_le (hUm _) (hpm _)
  by_cases hy : y.1 i j = true
  · simpa [hy] using h1
  · convert h1.compl using 1
    ext ω
    simp [hy]

/-- **p. 136** (`holland1983:posterior-array`). The posterior probabilities of the block memberships
of a node are nonnegative and add up to 1. -/
theorem posterior_sum (hl : ∀ j, 0 < lam j) (hl1 : ∑ j, lam j = 1) (hβ : 0 < β)
    (x : AdjArray V Bool) (i : V) :
    (∀ j, 0 ≤ posterior lam L β x i j) ∧ ∑ j, posterior lam L β x i j = 1 := by
  have h0 (c : V → K) : 0 < bayesJoint lam L β c x := (bayesJoint_sum hl hl1 hβ).1 c x
  have : Nonempty K := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hl1
  refine ⟨fun j ↦ div_nonneg (sum_nonneg fun c _ ↦ (h0 c).le) (sum_nonneg fun c _ ↦ (h0 c).le), ?_⟩
  simp only [posterior]
  rw [← sum_div, sum_fiberwise univ (fun c : V → K ↦ c i) fun c ↦ bayesJoint lam L β c x]
  exact div_self (sum_pos (fun c _ ↦ h0 c) univ_nonempty).ne'

/-- If `λ` and the pattern of the types L and U do not change under a permutation `σ` of the blocks,
the posterior probabilities of the blocks `j` and `σ j` are equal, for every node and all data. -/
theorem posterior_symmetric {σ : Equiv.Perm K} (hlσ : ∀ j, lam (σ j) = lam j)
    (hL : ∀ r s, L (σ r) (σ s) = L r s) (x : AdjArray V Bool) (i : V) (j : K) :
    posterior lam L β x i (σ j) = posterior lam L β x i j := by
  have hblock (c : V → K) (r : K) : block (fun i ↦ σ (c i)) (σ r) = block c r := by
    simp [block]
  have hlik (c : V → K) (π : K → K → ℝ) :
      likelihood (fun i ↦ σ (c i)) x π = likelihood c x fun r s ↦ π (σ r) (σ s) := by
    unfold likelihood
    rw [← Equiv.prod_comp σ]
    refine prod_congr rfl fun r _ ↦ ?_
    rw [← Equiv.prod_comp σ]
    refine prod_congr rfl fun s _ ↦ ?_
    simp only [ties, numPairs, hblock, σ.injective.eq_iff]
  have hJ (c : V → K) : bayesJoint lam L β (fun i ↦ σ (c i)) x = bayesJoint lam L β c x := by
    have (e : K × K) := sigmaFinite_densityPrior β (L e.1 e.2)
    unfold bayesJoint
    simp only [hlσ, hlik]
    congr 1
    have h := (measurePreserving_piCongrLeft (α := fun _ : K × K ↦ ℝ)
      (fun e : K × K ↦ densityPrior β (L e.1 e.2)) (σ.prodCongr σ)).integral_comp'
        fun π ↦ likelihood c x fun r s ↦ π (σ r, σ s)
    rw [← h]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hL]
    refine integral_congr_ae (.of_forall fun π ↦ ?_)
    dsimp only
    congr 1
    funext r s
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : K × K ↦ ℝ) (σ.prodCongr σ) π (r, s)
  have hsum (p : (V → K) → Prop) [DecidablePred p] :
      ∑ c : V → K with p c, bayesJoint lam L β c x =
        ∑ c : V → K with p (fun i ↦ σ (c i)), bayesJoint lam L β c x := by
    simp only [sum_filter]
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl V) σ)]
    refine sum_congr rfl fun c _ ↦ ?_
    have h : Equiv.arrowCongr (Equiv.refl V) σ c = fun i ↦ σ (c i) := rfl
    rw [h, hJ]
  unfold posterior
  rw [hsum fun c ↦ c i = σ j]
  simp only [σ.injective.eq_iff]

/-- For two blocks with equal `λ_j` and diagonal pair-blocks of one type and off-diagonal ones of
one type, the posterior probabilities are `1 / 2` for every node and all data, their a priori
values, also when the blockmodel fits the data. -/
theorem posterior_eq_half {lam : Fin 2 → ℝ} {L : Fin 2 → Fin 2 → Bool} (hl : lam 0 = lam 1)
    (hl0 : 0 < lam 0) (hl1 : lam 0 + lam 1 = 1) (hβ : 0 < β)
    (hd : L 0 0 = L 1 1) (ho : L 0 1 = L 1 0)
    (x : AdjArray V Bool) (i : V) (j : Fin 2) : posterior lam L β x i j = 1 / 2 := by
  have hs : posterior lam L β x i 1 = posterior lam L β x i 0 := by
    have h := posterior_symmetric (β := β) (σ := Equiv.swap 0 1) (lam := lam) (L := L)
      (by intro j; fin_cases j <;> simp [hl])
      (by intro r s; fin_cases r <;> fin_cases s <;> simp [hd, ho]) x i 0
    rwa [Equiv.swap_apply_left] at h
  have h := (posterior_sum (L := L) (lam := lam)
    (by intro j; fin_cases j <;> simp [hl0, ← hl]) (by simpa using hl1) hβ x i).2
  rw [Fin.sum_univ_two] at h
  fin_cases j
  · change posterior lam L β x i 0 = 1 / 2
    linarith
  · change posterior lam L β x i 1 = 1 / 2
    linarith

end Posterior

end Holland1983
