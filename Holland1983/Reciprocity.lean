module

public import Holland1983.PairDependent

/-! # Section 3.1: the stochastic blockmodel with reciprocity

The stochastic blockmodel with reciprocity (SBR) restricts the parameters `ρ_rs` of the
pair-dependent stochastic blockmodel to one number `ρ` (Eq. (34), Definition 6). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

section Parameters

variable {K : Type*}

/-- The normalizer `1 / n_rs` is symmetric in `r` and `s`. -/
theorem pairNormalizer_comm (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    pairNormalizer ρ θ r s = pairNormalizer ρ θ s r := by
  rw [pairNormalizer, pairNormalizer, add_comm (θ r s)]
  ring

/-- The normalizer `1 / n_rs` is positive. -/
theorem pairNormalizer_pos (ρ : ℝ) (θ : K → K → ℝ) (r s : K) : 0 < pairNormalizer ρ θ r s := by
  unfold pairNormalizer
  positivity

/-- The probabilities of Eqs. (23)–(26) in the parameters `ρ`, `θ` are positive and add up to 1. -/
theorem pairProb_pos_sum (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    0 < mutualProb ρ θ r s ∧ 0 < asymProb ρ θ r s ∧ 0 < asymProb ρ θ s r ∧ 0 < nullProb ρ θ r s ∧
      mutualProb ρ θ r s + asymProb ρ θ r s + asymProb ρ θ s r + nullProb ρ θ r s = 1 := by
  have h := pairNormalizer_pos ρ θ r s
  have h' := pairNormalizer_pos ρ θ s r
  refine ⟨div_pos (Real.exp_pos _) h, div_pos (Real.exp_pos _) h, div_pos (Real.exp_pos _) h',
    div_pos one_pos h, ?_⟩
  rw [mutualProb, asymProb, asymProb, nullProb, pairNormalizer_comm ρ θ s r, ← add_div, ← add_div,
    ← add_div, div_eq_one_iff_eq h.ne', pairNormalizer]
  ring

/-- The probabilities `mutualProb`, `asymProb` and `nullProb` have the parameters `ρ`, `θ` in the
sense of Eqs. (29) and (30). -/
theorem log_pairProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    Real.log (asymProb ρ θ r s / nullProb ρ θ r s) = θ r s ∧
      Real.log (mutualProb ρ θ r s * nullProb ρ θ r s / (asymProb ρ θ r s * asymProb ρ θ s r)) =
        ρ := by
  have h := (pairNormalizer_pos ρ θ r s).ne'
  constructor
  · rw [asymProb, nullProb, div_div_div_cancel_right₀ h, div_one, Real.log_exp]
  · have h1 : mutualProb ρ θ r s * nullProb ρ θ r s / (asymProb ρ θ r s * asymProb ρ θ s r) =
        Real.exp ρ := by
      rw [mutualProb, asymProb, asymProb, nullProb, pairNormalizer_comm ρ θ s r, Real.exp_add,
        Real.exp_add]
      field_simp
    rw [h1, Real.log_exp]

/-- Positive probabilities `m`, `a`, `a'`, `n` that satisfy Eqs. (23)–(27) and, with the parameters
of Eqs. (29) and (30), Eq. (34), are the ones with the parameters `ρ`, `θ`. -/
theorem eq_pairProb {m a n : K → K → ℝ} {ρ : ℝ}
    (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) (hn : ∀ r s, n r s = n s r)
    (h1 : ∀ r s, m r s + a r s + a s r + n r s = 1)
    (hρ : ∀ r s, Real.log (m r s * n r s / (a r s * a s r)) = ρ) (r s : K) :
    m r s = mutualProb ρ (fun r s ↦ Real.log (a r s / n r s)) r s ∧
      a r s = asymProb ρ (fun r s ↦ Real.log (a r s / n r s)) r s ∧
      n r s = nullProb ρ (fun r s ↦ Real.log (a r s / n r s)) r s := by
  obtain ⟨hm, ha, hn0⟩ := h0 r s
  obtain ⟨-, ha', -⟩ := h0 s r
  have e1 : Real.exp (Real.log (a r s / n r s)) = a r s / n r s := Real.exp_log (div_pos ha hn0)
  have e2 : Real.exp (Real.log (a s r / n s r)) = a s r / n r s := by
    rw [← hn r s, Real.exp_log (div_pos ha' hn0)]
  have e3 : Real.exp (Real.log (a r s / n r s) + Real.log (a s r / n s r) + ρ) =
      m r s / n r s := by
    rw [Real.exp_add, Real.exp_add, e1, e2, ← hρ r s, Real.exp_log (by positivity)]
    field_simp
  have e4 : pairNormalizer ρ (fun r s ↦ Real.log (a r s / n r s)) r s = 1 / n r s := by
    simp only [pairNormalizer]
    rw [e1, e2, e3]
    field_simp
    linarith [h1 r s]
  refine ⟨?_, ?_, ?_⟩
  · rw [mutualProb, e4, e3]
    field_simp
  · rw [asymProb, e4, e1]
    field_simp
  · rw [nullProb, e4, one_div_one_div]

/-- **p. 131** (`holland1983:odds-ratio`). The parameter `ρ` is a log-odds ratio: the odds of
`X_ij = 1` are `exp ρ` times higher when `X_ji = 1` than when `X_ji = 0`. This covers the `ρ` of
the `p₁` distribution, by `p1_special_case` with every node a block of its own. -/
theorem odds_ratio (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    mutualProb ρ θ r s / asymProb ρ θ s r =
      Real.exp ρ * (asymProb ρ θ r s / nullProb ρ θ r s) := by
  have h := (pairNormalizer_pos ρ θ r s).ne'
  rw [mutualProb, asymProb, asymProb, nullProb, pairNormalizer_comm ρ θ s r, Real.exp_add,
    Real.exp_add]
  field_simp

/-- The density `(A + c A B) / (1 + A + B + c A B)` of a pair-block with `A = exp θ_rs`,
`B = exp θ_sr`, `c = exp ρ` is at least that of a diagonal pair-block with `t = exp θ_tt`, if
`A ≥ B`, `A ≥ t` and `A B ≥ t²`. -/
private theorem density_le {A B c t : ℝ} (hB : 0 < B) (hc : 0 < c) (ht : 0 < t)
    (hAB : B ≤ A) (hA : t ≤ A) (h : t * t ≤ A * B) :
    (t + c * (t * t)) / (1 + t + t + c * (t * t)) ≤
      (A + c * (A * B)) / (1 + A + B + c * (A * B)) := by
  have hA0 : 0 < A := ht.trans_le hA
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hc.le (sub_nonneg.2 h), mul_nonneg ht.le (sub_nonneg.2 hAB),
    mul_nonneg (mul_pos (mul_pos hc ht) hB).le (sub_nonneg.2 hA)]

/-- The density `m_rs + a_rs` of a pair-block in the parameters `ρ`, `θ`. -/
theorem mutualProb_add_asymProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    mutualProb ρ θ r s + asymProb ρ θ r s =
      (Real.exp (θ r s) + Real.exp ρ * (Real.exp (θ r s) * Real.exp (θ s r))) /
        (1 + Real.exp (θ r s) + Real.exp (θ s r) +
          Real.exp ρ * (Real.exp (θ r s) * Real.exp (θ s r))) := by
  rw [mutualProb, asymProb, ← add_div, pairNormalizer, Real.exp_add, Real.exp_add]
  ring

/-- **p. 123** (`holland1983:cliquing`). Cliquing cannot be explained by the additive model of
Eq. (37). If the densities `m_rs + a_rs` of the diagonal pair-blocks of two blocks are higher than
those of the off-diagonal ones, then `θ_rr + θ_ss > θ_rs + θ_sr`, while the two sides are equal in
an additive model. -/
theorem cliquing (ρ : ℝ) (θ : K → K → ℝ) {r s : K} {d : ℝ}
    (hrr : d < mutualProb ρ θ r r + asymProb ρ θ r r)
    (hss : d < mutualProb ρ θ s s + asymProb ρ θ s s)
    (hrs : mutualProb ρ θ r s + asymProb ρ θ r s ≤ d)
    (hsr : mutualProb ρ θ s r + asymProb ρ θ s r ≤ d) :
    θ r s + θ s r < θ r r + θ s s ∧ ¬ ∃ (t : ℝ) (α β : K → ℝ), ∀ r s, θ r s = t + α r + β s := by
  have hlt : θ r s + θ s r < θ r r + θ s s := by
    by_contra! hle
    -- the smaller one of the two diagonal parameters
    obtain ⟨u, hu, hur, hus⟩ : ∃ u, d < mutualProb ρ θ u u + asymProb ρ θ u u ∧
        θ u u ≤ θ r r ∧ θ u u ≤ θ s s := by
      rcases le_total (θ r r) (θ s s) with h | h
      · exact ⟨r, hrr, le_rfl, h⟩
      · exact ⟨s, hss, h, le_rfl⟩
    have hprod : Real.exp (θ u u) * Real.exp (θ u u) ≤ Real.exp (θ r s) * Real.exp (θ s r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [mutualProb_add_asymProb] at hu hrs hsr
    rcases le_total (θ s r) (θ r s) with h | h
    · exact (hu.trans_le ((density_le (Real.exp_pos _) (Real.exp_pos ρ) (Real.exp_pos _)
        (Real.exp_le_exp.2 h) (Real.exp_le_exp.2 (by linarith)) hprod).trans hrs)).false
    · exact (hu.trans_le ((density_le (Real.exp_pos _) (Real.exp_pos ρ) (Real.exp_pos _)
        (Real.exp_le_exp.2 h) (Real.exp_le_exp.2 (by linarith))
        (hprod.trans_eq (mul_comm _ _))).trans hsr)).false
  refine ⟨hlt, ?_⟩
  rintro ⟨t, α, β, h⟩
  simp only [h] at hlt
  linarith

/-- **p. 123** (`holland1983:cliquing-larger`). When cliques are present, `θ_rr` is larger than
would be predicted by the additive model that agrees with `θ` on the other pair-blocks of `r` and
`s`. -/
theorem cliquing_larger (ρ : ℝ) (θ : K → K → ℝ) {r s : K} {d t : ℝ} {α β : K → ℝ}
    (hrr : d < mutualProb ρ θ r r + asymProb ρ θ r r)
    (hss : d < mutualProb ρ θ s s + asymProb ρ θ s s)
    (hrs : mutualProb ρ θ r s + asymProb ρ θ r s ≤ d)
    (hsr : mutualProb ρ θ s r + asymProb ρ θ s r ≤ d)
    (hs : θ s s = t + α s + β s) (h : θ r s = t + α r + β s) (h' : θ s r = t + α s + β r) :
    t + α r + β r < θ r r := by
  have h1 := (cliquing ρ θ hrr hss hrs hsr).1
  linarith

end Parameters

section Model

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K] {X : Ω → AdjArray V Bool} {b : V → K}

/-- **Equation (34)** (`holland1983:eq:34`). The probability function of Eq. (35) is that of Eq.
(31) with the parameters `ρ_rs` restricted to `ρ_rs = ρ`. -/
theorem equation34 (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    sbrProb b ρ θ x = psbProb b (fun _ _ ↦ ρ) θ x := by
  have h : ∀ y : AdjArray V Bool, sbrWeight b ρ θ y = psbWeight b (fun _ _ ↦ ρ) θ y := by
    intro y
    simp only [sbrWeight, psbWeight, numMutuals, Nat.cast_sum, mul_sum]
  simp only [sbrProb, psbProb, h]

/-- The function of Eq. (35) is a probability function. -/
theorem sbrProb_pos_sum (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    (∀ x, 0 < sbrProb b ρ θ x) ∧ ∑ x, sbrProb b ρ θ x = 1 := by
  have h : 0 < ∑ y, sbrWeight b ρ θ y :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨fun _ _ ↦ ⊥, fun _ ↦ rfl⟩, mem_univ _⟩
  refine ⟨fun x ↦ mul_pos (Real.exp_pos _) (inv_pos.2 h), ?_⟩
  simp only [sbrProb, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

/-- The probability function of Eq. (35) is a product over the dyads. -/
theorem sbrProb_eq_prod (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    sbrProb b ρ θ x = ∏ i, ∏ j with i < j, pairProb ρ θ (b i) (b j) (x.1 i j) (x.1 j i) := by
  rw [equation34, psbProb_eq_dyadProb b fun _ _ ↦ rfl,
    External.HollandLeinhardt1981.dyadProb_eq_prod]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  have h := pairNormalizer_comm ρ θ (b i) (b j)
  cases x.1 i j <;> cases x.1 j i <;>
    simp only [pairProb, mutualProb, asymProb, nullProb, ← h] <;>
    simp [External.HollandLeinhardt1981.dyadFactor, pairNormalizer, add_comm, add_left_comm]

omit [IsProbabilityMeasure P] [LinearOrder V] in
private theorem map_comp_eq {β : Type*} [MeasurableSpace β] (hX : AEMeasurable X P)
    (f : AdjArray V Bool → β) : P.map (fun ω ↦ f (X ω)) = (P.map X).map f :=
  (AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete (f := f)).aemeasurable hX).symm

omit [Fintype K] [LinearOrder K] in
/-- To be a pair-dependent stochastic blockmodel is a property of the probability distribution of
`X`. -/
private theorem isPairDependentBlockmodel_of_map (hX : AEMeasurable X P)
    (h : IsPairDependentBlockmodel id b (P.map X)) : IsPairDependentBlockmodel X b P := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  let D : {e : V × V // e.1 < e.2} → AdjArray V Bool → Bool × Bool := fun e x ↦
    (x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1)
  have hD : ∀ e, Measurable (D e) := fun e ↦ .of_discrete
  refine ⟨?_, fun i j i' j' hij hij' hi hj ↦ ⟨?_, ?_, ?_⟩⟩
  · have h1 : iIndepFun D (P.map X) := h.indep
    rw [iIndepFun_iff_map_fun_eq_pi_map fun e ↦ (hD e).aemeasurable] at h1
    have h2 : iIndepFun (fun e ↦ D e ∘ X) P := by
      rw [iIndepFun_iff_map_fun_eq_pi_map fun e ↦ (hD e).comp_aemeasurable hX]
      exact (map_comp_eq hX fun x e ↦ D e x).trans
        (h1.trans (congrArg Measure.pi (funext fun e ↦ (map_comp_eq hX (D e)).symm)))
    exact h2
  · exact (Measurable.of_discrete (f := fun x : AdjArray V Bool ↦
      (x.1 i j, x.1 j i))).comp_aemeasurable hX
  · exact (Measurable.of_discrete (f := fun x : AdjArray V Bool ↦
      (x.1 i' j', x.1 j' i'))).comp_aemeasurable hX
  · rw [map_comp_eq hX fun x ↦ (x.1 i j, x.1 j i), map_comp_eq hX fun x ↦ (x.1 i' j', x.1 j' i')]
    exact (h.identDistrib i j i' j' hij hij' hi hj).map_eq

/-- For all parameters `ρ`, `θ` there is a pair-dependent stochastic blockmodel with the pair
probabilities `mutualProb`, `asymProb` and `nullProb`, and its probability function is that of
Eq. (35). -/
private theorem exists_sbrProb (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    ∃ μ : Measure (AdjArray V Bool), IsProbabilityMeasure μ ∧ IsPairDependentBlockmodel id b μ ∧
      HasPairProbabilities id b μ (mutualProb ρ θ) (asymProb ρ θ) (nullProb ρ θ) ∧
      ∀ x, μ.real {x} = sbrProb b ρ θ x := by
  have h0 := pairProb_pos_sum ρ θ
  have hm : ∀ r s, mutualProb ρ θ r s = mutualProb ρ θ s r := fun r s ↦ by
    rw [mutualProb, mutualProb, pairNormalizer_comm ρ θ r s, add_comm (θ r s)]
  have hn : ∀ r s, nullProb ρ θ r s = nullProb ρ θ s r := fun r s ↦ by
    rw [nullProb, nullProb, pairNormalizer_comm ρ θ r s]
  obtain ⟨μ, hμ, hpd, hp⟩ := exists_hasPairProbabilities b hm hn
    (fun r s ↦ ⟨(h0 r s).1.le, (h0 r s).2.1.le, (h0 r s).2.2.2.1.le⟩) fun r s ↦ (h0 r s).2.2.2.2
  refine ⟨μ, hμ, hpd, hp, fun x ↦ ?_⟩
  have h1 := equation31 hpd hp hm hn (fun r s ↦ ⟨(h0 r s).1, (h0 r s).2.1, (h0 r s).2.2.2.1⟩) x
  simp only [(log_pairProb ρ θ _ _).1, (log_pairProb ρ θ _ _).2] at h1
  rw [equation34]
  exact h1

/-- A random adjacency matrix with the probability function of Eq. (35) is a pair-dependent
stochastic blockmodel, with the pair probabilities `mutualProb`, `asymProb` and `nullProb`. -/
theorem isPairDependentBlockmodel_of_sbrProb (hX : AEMeasurable X P) {ρ : ℝ} {θ : K → K → ℝ}
    (h : ∀ x, P.real {ω | X ω = x} = sbrProb b ρ θ x) :
    IsPairDependentBlockmodel X b P ∧
      HasPairProbabilities X b P (mutualProb ρ θ) (asymProb ρ θ) (nullProb ρ θ) := by
  obtain ⟨μ, hμ, hpd, hp, hx⟩ := exists_sbrProb b ρ θ
  have hmap : P.map X = μ := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal, hx, ← h x,
      map_measureReal_apply_of_aemeasurable hX (measurableSet_singleton x)]
    rfl
  subst hmap
  refine ⟨isPairDependentBlockmodel_of_map hX hpd, fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    fun i j hij ↦ ?_⟩
  · rw [← hp.mutual_eq i j hij,
      map_measureReal_apply_of_aemeasurable hX (Set.toFinite _).measurableSet]
    rfl
  · rw [← hp.asymmetric_eq i j hij,
      map_measureReal_apply_of_aemeasurable hX (Set.toFinite _).measurableSet]
    rfl
  · rw [← hp.null_eq i j hij,
      map_measureReal_apply_of_aemeasurable hX (Set.toFinite _).measurableSet]
    rfl

/-- A random adjacency matrix with the probability function of Eq. (35) is a pair-dependent
stochastic blockmodel, in which the probability of `(X_ij, X_ji) = (k, l)`, `i ∈ B_r`, `j ∈ B_s`,
`i ≠ j`, is `pairProb ρ θ r s k l`. -/
theorem isPairDependentBlockmodel_and_pairProb (hX : AEMeasurable X P) {ρ : ℝ} {θ : K → K → ℝ}
    (h : ∀ x, P.real {ω | X ω = x} = sbrProb b ρ θ x) :
    IsPairDependentBlockmodel X b P ∧ ∀ i j, i ≠ j → ∀ k l,
      P.real {ω | (X ω).1 i j = k ∧ (X ω).1 j i = l} = pairProb ρ θ (b i) (b j) k l := by
  obtain ⟨h1, h2⟩ := isPairDependentBlockmodel_of_sbrProb hX h
  refine ⟨h1, fun i j hij k l ↦ ?_⟩
  cases k <;> cases l
  · exact h2.null_eq i j hij
  · simp_rw [and_comm (a := (X _).1 i j = false)]
    exact h2.asymmetric_eq j i hij.symm
  · exact h2.asymmetric_eq i j hij
  · exact h2.mutual_eq i j hij

/-- For all parameters `ρ`, `θ` there is a stochastic blockmodel with reciprocity that has them. -/
theorem exists_isReciprocalBlockmodel (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    ∃ μ : Measure (AdjArray V Bool), IsProbabilityMeasure μ ∧ IsReciprocalBlockmodel id b μ ∧
      ∀ x, μ.real {x} = sbrProb b ρ θ x := by
  obtain ⟨μ, hμ, hpd, -, hx⟩ := exists_sbrProb b ρ θ
  exact ⟨μ, hμ, ⟨hpd, ρ, θ, hx⟩, hx⟩

/-- A pair-dependent stochastic blockmodel with positive pair probabilities that satisfies Eq. (34),
`ρ_rs = ρ` for all `r`, `s`, is a stochastic blockmodel with reciprocity. -/
theorem isReciprocalBlockmodel_of_pairProbabilities (hX : IsPairDependentBlockmodel X b P)
    {m a n : K → K → ℝ} (hp : HasPairProbabilities X b P m a n) (hm : ∀ r s, m r s = m s r)
    (hn : ∀ r s, n r s = n s r) (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) {ρ : ℝ}
    (hρ : ∀ r s, Real.log (m r s * n r s / (a r s * a s r)) = ρ) :
    IsReciprocalBlockmodel X b P := by
  refine ⟨hX, ρ, fun r s ↦ Real.log (a r s / n r s), fun x ↦ ?_⟩
  rw [equation34, equation31 hX hp hm hn h0 x]
  simp only [hρ]

/-- **p. 121** (`holland1983:one-more-parameter`). The stochastic blockmodel with reciprocity has
one parameter more than the stochastic blockmodel: its probability functions with `ρ = 0` are those
of the stochastic blockmodels with block densities in `(0, 1)`. -/
theorem sbrProb_zero (b : V → K) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    sbrProb b 0 θ x =
      likelihood b x fun r s ↦ Real.exp (θ r s) / (1 + Real.exp (θ r s)) := by
  have hπ : ∀ r s, Real.exp (θ r s) / (1 + Real.exp (θ r s)) ∈ Set.Ioo 0 1 := fun r s ↦
    ⟨by positivity, (div_lt_one (by positivity)).2 (lt_one_add _)⟩
  obtain ⟨μ, hμ, hsb, hd⟩ := exists_hasBlockDensities b fun r s ↦ Set.Ioo_subset_Icc_self (hπ r s)
  have hθ : ∀ r s, Real.log (Real.exp (θ r s) / (1 + Real.exp (θ r s)) /
      (1 - Real.exp (θ r s) / (1 + Real.exp (θ r s)))) = θ r s := by
    intro r s
    have h : Real.exp (θ r s) / (1 + Real.exp (θ r s)) /
        (1 - Real.exp (θ r s) / (1 + Real.exp (θ r s))) = Real.exp (θ r s) := by
      field_simp
      ring
    rw [h, Real.log_exp]
  rw [← equation8 hsb hd x, (equation33 hsb hd hπ x).1, equation34]
  simp only [hθ]

/-- The parameters of the stochastic blockmodel with reciprocity are determined by its probability
function: `ρ` if there are two nodes, and `θ_rs` for each pair-block that has pairs. So the "one
parameter more" of p. 121 (`sbrProb_zero`) is a parameter of the distribution. The paper does not
state this. -/
theorem sbrProb_injective (b : V → K) {ρ ρ' : ℝ} {θ θ' : K → K → ℝ}
    (h : sbrProb b ρ θ = sbrProb b ρ' θ') :
    (2 ≤ Fintype.card V → ρ = ρ') ∧ ∀ r s, numPairs b r s ≠ 0 → θ r s = θ' r s := by
  obtain ⟨μ, hμ, -, hp, hx⟩ := exists_sbrProb b ρ θ
  have hp' := (isPairDependentBlockmodel_of_sbrProb (X := id) (P := μ) aemeasurable_id
    fun x ↦ (hx x).trans (congrFun h x)).2
  -- the parameters are functions of the pair probabilities, Eqs. (29) and (30)
  have key : ∀ i j, i ≠ j → ρ = ρ' ∧ θ (b i) (b j) = θ' (b i) (b j) := by
    intro i j hij
    have hm := (hp.mutual_eq i j hij).symm.trans (hp'.mutual_eq i j hij)
    have ha := (hp.asymmetric_eq i j hij).symm.trans (hp'.asymmetric_eq i j hij)
    have ha' := (hp.asymmetric_eq j i hij.symm).symm.trans (hp'.asymmetric_eq j i hij.symm)
    have hn := (hp.null_eq i j hij).symm.trans (hp'.null_eq i j hij)
    constructor
    · rw [← (log_pairProb ρ θ (b i) (b j)).2, hm, ha, ha', hn, (log_pairProb ρ' θ' _ _).2]
    · rw [← (log_pairProb ρ θ (b i) (b j)).1, ha, hn, (log_pairProb ρ' θ' _ _).1]
  constructor
  · intro h2
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 h2
    exact (key i j hij).1
  · intro r s hrs
    rw [equation6] at hrs
    obtain ⟨⟨i, j⟩, he⟩ := card_pos.1 (Nat.pos_of_ne_zero hrs)
    obtain ⟨hij, rfl, rfl⟩ := mem_filter_univ _ |>.1 he
    exact (key i j hij).2

/-- **p. 123** (`holland1983:p1-special-case`). With the restriction `θ_rs = θ + α_r + β_s` of
Eq. (37) (`holland1983:eq:37`), the stochastic blockmodel with reciprocity is a special case of the
`p₁` distribution of Holland and Leinhardt, with the productivity `α` and the attractiveness `β` of
a node depending on its block alone. -/
theorem p1_special_case (b : V → K) (ρ t : ℝ) (α β : K → ℝ) (x : AdjArray V Bool) :
    sbrProb b ρ (fun r s ↦ t + α r + β s) x =
      External.HollandLeinhardt1981.p1Prob ρ t (fun i ↦ α (b i)) (fun j ↦ β (b j)) x.1 := by
  rw [equation34, psbProb_eq_dyadProb b fun _ _ ↦ rfl,
    External.HollandLeinhardt1981.p1Prob_eq_dyadProb _ _ _ _ x.2]

end Model

end Holland1983
