module

public import Holland1983.PairDependent

/-! # Section 5.1: the binary product of two relations

The binary product `X(1) * X(2)` of the two relations of a stochastic blockmodel is not a stochastic
blockmodel: the entries of a pair-block have the same distribution, but two entries of a row are
positively correlated. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V] {X : Ω → AdjArray V (Fin 2 → Bool)} {b : V → K}

/-- **p. 133** (`holland1983:product-def`). The entries of `X(1) * X(2)`: for `i ≠ j` there is a tie
from `i` to `j` if and only if `i` is related to some `k` in the first relation and `k` is related
to `j` in the second. -/
theorem binaryProduct_apply (x : AdjArray V (Fin 2 → Bool)) {i j : V} (hij : i ≠ j) :
    (binaryProduct x).1 i j = true ↔ ∃ k, x.1 i k 0 = true ∧ x.1 k j 1 = true := by
  simp [binaryProduct, hij]

/-- The product of a relabelled array is the relabelled product. -/
private theorem binaryProduct_relabel (σ : Equiv.Perm V) (x : AdjArray V (Fin 2 → Bool)) :
    binaryProduct (relabel σ x) = relabel σ (binaryProduct x) := by
  apply Subtype.ext
  funext i j
  refine Bool.decide_congr (and_congr σ.injective.ne_iff.symm ?_)
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa [relabel] using hk⟩⟩

omit [Fintype V] in
/-- Some permutation of the nodes within their blocks takes `i` to `i'` and `j` to `j'`. -/
private theorem exists_perm_pair {i j i' j' : V} (hij : i ≠ j) (hij' : i' ≠ j') (hi : b i = b i')
    (hj : b j = b j') : ∃ σ : Equiv.Perm V, (∀ k, b (σ k) = b k) ∧ σ i = i' ∧ σ j = j' := by
  have hs (u v : V) (h : b u = b v) (k : V) : b (Equiv.swap u v k) = b k := by
    rcases eq_or_ne k u with rfl | hu
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne k v with rfl | hv
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  have h1 : Equiv.swap i i' j ≠ i' := fun h ↦
    hij ((Equiv.swap i i').injective (by rw [h, Equiv.swap_apply_left]))
  refine ⟨Equiv.swap (Equiv.swap i i' j) j' * Equiv.swap i i', fun k ↦ ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hs _ _ ((hs _ _ hi j).trans hj), hs _ _ hi]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm hij']
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

omit [IsProbabilityMeasure P] in
/-- **p. 133** (`holland1983:product-same-distribution`). The entries of `X(1) * X(2)` in the same
pair-block have the same distribution. -/
theorem product_identDistrib (hX : IsPairDependentBlockmodel X b P) {i j i' j' : V} (hij : i ≠ j)
    (hij' : i' ≠ j') (hi : b i = b i') (hj : b j = b j') :
    IdentDistrib (fun ω ↦ (binaryProduct (X ω)).1 i j)
      (fun ω ↦ (binaryProduct (X ω)).1 i' j') P P := by
  have hm := hX.aemeasurable
  obtain ⟨σ, hσ, rfl, rfl⟩ := exists_perm_pair hij hij' hi hj
  have hf (u v : V) : Measurable fun x : AdjArray V (Fin 2 → Bool) ↦ (binaryProduct x).1 u v :=
    measurable_of_countable _
  have hr : Measurable (relabel σ : AdjArray V (Fin 2 → Bool) → AdjArray V (Fin 2 → Bool)) :=
    measurable_of_countable _
  have h : IdentDistrib (fun ω ↦ relabel σ (X ω)) X P P :=
    ⟨hr.comp_aemeasurable hm, hm, hX.map_relabel σ hσ⟩
  have h := (h.comp (hf i j)).symm
  simp only [Function.comp_def, binaryProduct_relabel] at h
  exact h

/-! ### The correlation of two entries of a row -/

/-- Events that depend on disjoint groups of independent random variables, the groups being the
fibres of `g`, are independent. -/
private theorem measureReal_iInter_groups {ι κ γ : Type*} [Finite ι] [Finite γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {f : ι → Ω → γ} (hf : iIndepFun f P)
    (hm : ∀ e, AEMeasurable (f e) P) (g : ι → κ) (A : κ → Set Ω) (T : Finset κ)
    (hA : ∀ k ∈ T, ∀ ω ω', (∀ e, g e = k → f e ω = f e ω') → ω ∈ A k → ω' ∈ A k) :
    P.real {ω | ∀ k ∈ T, ω ∈ A k} = ∏ k ∈ T, P.real (A k) := by
  classical
  have := Fintype.ofFinite ι
  induction T using Finset.induction_on with
  | empty => simp
  | insert k T hk ih =>
    have ih := ih fun l hl ↦ hA l (mem_insert_of_mem hl)
    let S₁ : Finset ι := {e | g e = k}
    let S₂ : Finset ι := {e | g e ∈ T}
    have hd : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [S₁, S₂, mem_filter, mem_univ, true_and] at h1 h2
      exact hk (h1 ▸ h2)
    have hind := hf.indepFun_finset₀ S₁ S₂ hd hm
    let F₁ : Ω → S₁ → γ := fun ω e ↦ f e ω
    let F₂ : Ω → S₂ → γ := fun ω e ↦ f e ω
    have h1 : A k = F₁ ⁻¹' (F₁ '' A k) := by
      refine (Set.subset_preimage_image _ _).antisymm ?_
      rintro ω ⟨ω', h, hω⟩
      refine hA k (mem_insert_self _ _) ω' ω (fun e he ↦ ?_) h
      exact congrFun hω ⟨e, by simp [S₁, he]⟩
    have h2 : {ω | ∀ l ∈ T, ω ∈ A l} = F₂ ⁻¹' (F₂ '' {ω | ∀ l ∈ T, ω ∈ A l}) := by
      refine (Set.subset_preimage_image _ _).antisymm ?_
      rintro ω ⟨ω', h, hω⟩ l hl
      refine hA l (mem_insert_of_mem hl) ω' ω (fun e he ↦ ?_) (h l hl)
      exact congrFun hω ⟨e, by simp [S₂, he, hl]⟩
    have h3 : {ω | ∀ l ∈ insert k T, ω ∈ A l} = A k ∩ {ω | ∀ l ∈ T, ω ∈ A l} := by
      ext ω; simp
    rw [prod_insert hk, ← ih, h3, h1, h2, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul]
    congr 1
    exact hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
      (Set.toFinite _).measurableSet

/-- The covariance of two events is that of their complements. -/
private theorem measureReal_compl_inter_compl_sub {A B : Set Ω} (hA : NullMeasurableSet A P)
    (hB : NullMeasurableSet B P) :
    P.real (Aᶜ ∩ Bᶜ) - P.real Aᶜ * P.real Bᶜ = P.real (A ∩ B) - P.real A * P.real B := by
  rw [← Set.compl_union, probReal_compl_eq_one_sub₀ (hA.union hB), probReal_compl_eq_one_sub₀ hA,
    probReal_compl_eq_one_sub₀ hB]
  linear_combination -(measureReal_union_add_inter₀ (μ := P) (s := A) hB)

omit [MeasurableSpace Ω] [Fintype V] in
/-- The vectors `(X_ij, X_ji)` of pairs of nodes from different dyads are functions of different
dyad vectors. -/
private theorem exists_dyad (X : Ω → AdjArray V (Fin 2 → Bool)) {i j : V} (hij : i ≠ j) :
    ∃ (e : {e : V × V // e.1 < e.2})
      (g : (Fin 2 → Bool) × (Fin 2 → Bool) → (Fin 2 → Bool) × (Fin 2 → Bool)),
      s(e.1.1, e.1.2) = s(i, j) ∧
        ∀ ω, ((X ω).1 i j, (X ω).1 j i) = g ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨⟨(i, j), h⟩, id, rfl, fun _ ↦ rfl⟩
  · exact ⟨⟨(j, i), h⟩, Prod.swap, Sym2.eq_swap, fun _ ↦ rfl⟩

omit [IsProbabilityMeasure P] [Fintype V] in
/-- Events about two different dyads are independent. -/
private theorem measureReal_two (hX : IsPairDependentBlockmodel X b P) {i₁ j₁ i₂ j₂ : V}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (h₁₂ : s(i₁, j₁) ≠ s(i₂, j₂))
    (p₁ p₂ : (Fin 2 → Bool) × (Fin 2 → Bool) → Prop) :
    P.real {ω | p₁ ((X ω).1 i₁ j₁, (X ω).1 j₁ i₁) ∧ p₂ ((X ω).1 i₂ j₂, (X ω).1 j₂ i₂)} =
      P.real {ω | p₁ ((X ω).1 i₁ j₁, (X ω).1 j₁ i₁)} *
        P.real {ω | p₂ ((X ω).1 i₂ j₂, (X ω).1 j₂ i₂)} := by
  obtain ⟨e₁, g₁, he₁, hg₁⟩ := exists_dyad X h₁
  obtain ⟨e₂, g₂, he₂, hg₂⟩ := exists_dyad X h₂
  have h12 : e₁ ≠ e₂ := by rintro rfl; exact h₁₂ (he₁.symm.trans he₂)
  have hB := (hX.indep.indepFun h12).measure_inter_preimage_eq_mul
    {y | p₁ (g₁ y)} {y | p₂ (g₂ y)} (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  simp only [hg₁, hg₂, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal hB

omit [IsProbabilityMeasure P] [Fintype V] in
/-- Events about three different dyads are independent. -/
private theorem measureReal_three (hX : IsPairDependentBlockmodel X b P) {i₁ j₁ i₂ j₂ i₃ j₃ : V}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (h₃ : i₃ ≠ j₃) (h₁₂ : s(i₁, j₁) ≠ s(i₂, j₂))
    (h₁₃ : s(i₁, j₁) ≠ s(i₃, j₃)) (h₂₃ : s(i₂, j₂) ≠ s(i₃, j₃))
    (p₁ p₂ p₃ : (Fin 2 → Bool) × (Fin 2 → Bool) → Prop) :
    P.real {ω | (p₁ ((X ω).1 i₁ j₁, (X ω).1 j₁ i₁) ∧ p₂ ((X ω).1 i₂ j₂, (X ω).1 j₂ i₂)) ∧
        p₃ ((X ω).1 i₃ j₃, (X ω).1 j₃ i₃)} =
      P.real {ω | p₁ ((X ω).1 i₁ j₁, (X ω).1 j₁ i₁)} *
        P.real {ω | p₂ ((X ω).1 i₂ j₂, (X ω).1 j₂ i₂)} *
          P.real {ω | p₃ ((X ω).1 i₃ j₃, (X ω).1 j₃ i₃)} := by
  have hm (e : {e : V × V // e.1 < e.2}) :
      AEMeasurable (fun ω ↦ ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) P :=
    (hX.aemeasurable_apply _ _).prodMk (hX.aemeasurable_apply _ _)
  rw [← measureReal_two hX h₁ h₂ h₁₂]
  obtain ⟨e₁, g₁, he₁, hg₁⟩ := exists_dyad X h₁
  obtain ⟨e₂, g₂, he₂, hg₂⟩ := exists_dyad X h₂
  obtain ⟨e₃, g₃, he₃, hg₃⟩ := exists_dyad X h₃
  have h13 : e₁ ≠ e₃ := by rintro rfl; exact h₁₃ (he₁.symm.trans he₃)
  have h23 : e₂ ≠ e₃ := by rintro rfl; exact h₂₃ (he₂.symm.trans he₃)
  have hA := (hX.indep.indepFun_prodMk₀ hm e₁ e₂ e₃ h13 h23).measure_inter_preimage_eq_mul
    {y | p₁ (g₁ y.1) ∧ p₂ (g₂ y.2)} {y | p₃ (g₃ y)} (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet
  simp only [hg₁, hg₂, hg₃, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal hA

/-- **p. 133** (`holland1983:product-more-likely`). The entry `(X(1) * X(2))_ij` is more likely to
be 1 when `X_ik(1) = 1`, `k ≠ i, j`. The relations are those of a pair-dependent stochastic
blockmodel whose ties have positive probability in both relations and are not certain in the first
one. -/
theorem product_more_likely (hX : IsPairDependentBlockmodel X b P)
    (h1 : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j 0 = true} ∈ Set.Ioo 0 1)
    (h2 : ∀ i j, i ≠ j → 0 < P.real {ω | (X ω).1 i j 1 = true})
    {i j k : V} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    P.real {ω | (binaryProduct (X ω)).1 i j = true} <
      P[|{ω | (X ω).1 i k 0 = true}].real {ω | (binaryProduct (X ω)).1 i j = true} := by
  set A : Set Ω := {ω | (X ω).1 i k 0 = true} with hA
  set E : Set Ω := {ω | (binaryProduct (X ω)).1 i j = true} with hE
  let W (l : V) : Set Ω := {ω | (X ω).1 i l 0 = true ∧ (X ω).1 l j 1 = true}
  let T : Finset V := {l | l ≠ i ∧ l ≠ j}
  have hT {l : V} (hl : l ∈ T) : l ≠ i ∧ l ≠ j := by simpa [T] using hl
  have hkT : k ∈ T := by simp [T, hki, hkj]
  have hdiag (ω : Ω) (l : V) (m : Fin 2) : (X ω).1 l l m = false := by rw [(X ω).2 l]; rfl
  have hnm (u v : V) (m : Fin 2) : NullMeasurableSet {ω | (X ω).1 u v m = true} P :=
    (hX.aemeasurable_apply u v).nullMeasurableSet_preimage
      (Set.toFinite {y : Fin 2 → Bool | y m = true}).measurableSet
  have hW (l : V) : NullMeasurableSet (W l) P := (hnm _ _ _).inter (hnm _ _ _)
  have hEm : NullMeasurableSet E P := hX.aemeasurable.nullMeasurableSet_preimage
    (Set.toFinite {x : AdjArray V (Fin 2 → Bool) | (binaryProduct x).1 i j = true}).measurableSet
  have hEc : Eᶜ = {ω | ∀ l ∈ T, ω ∈ (W l)ᶜ} := by
    ext ω
    simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, binaryProduct_apply _ hij, not_exists]
    refine ⟨fun h l _ ↦ h l, fun h l hl ↦ ?_⟩
    refine h l ?_ hl
    simp only [T, mem_filter, mem_univ, true_and]
    constructor <;> rintro rfl
    · exact absurd hl.1 (by simp [hdiag])
    · exact absurd hl.2 (by simp [hdiag])
  -- The groups of dyads: `g` gives the intermediary of a dyad.
  let g₀ (u v : V) : V := if u ≠ i ∧ u ≠ j then u else if v ≠ i ∧ v ≠ j then v else i
  let g (e : {e : V × V // e.1 < e.2}) : V := g₀ e.1.1 e.1.2
  have hm (e : {e : V × V // e.1 < e.2}) :
      AEMeasurable (fun ω ↦ ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) P :=
    (hX.aemeasurable_apply _ _).prodMk (hX.aemeasurable_apply _ _)
  have hdep (l : V) (hl : l ∈ T) (ω ω' : Ω)
      (h : ∀ e, g e = l → ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1) =
        ((X ω').1 e.1.1 e.1.2, (X ω').1 e.1.2 e.1.1)) :
      (X ω).1 i l = (X ω').1 i l ∧ (X ω).1 l j = (X ω').1 l j := by
    have hentry (u v : V) (huv : g₀ u v = l) (hvu : g₀ v u = l) :
        (X ω).1 u v = (X ω').1 u v := by
      rcases lt_trichotomy u v with h1 | rfl | h1
      · exact congrArg Prod.fst (h ⟨(u, v), h1⟩ huv)
      · rw [(X ω).2, (X ω').2]
      · exact congrArg Prod.snd (h ⟨(v, u), h1⟩ hvu)
    have hl := hT hl
    exact ⟨hentry i l (by simp [g₀, hl]) (by simp [g₀, hl]),
      hentry l j (by simp [g₀, hl]) (by simp [g₀, hl])⟩
  let R : ℝ := ∏ l ∈ T.erase k, P.real (W l)ᶜ
  have hP₁ : P.real Eᶜ = P.real (W k)ᶜ * R := by
    rw [hEc, measureReal_iInter_groups hX.indep hm g _ T fun l hl ω ω' h hω ↦ ?_,
      ← mul_prod_erase T _ hkT]
    simpa only [W, Set.mem_compl_iff, Set.mem_ofPred_eq, hdep l hl ω ω' h] using hω
  have hP₂ : P.real (Eᶜ ∩ A) = P.real ((W k)ᶜ ∩ A) * R := by
    have h3 : Eᶜ ∩ A = {ω | ∀ l ∈ T, ω ∈ {ω | ω ∈ (W l)ᶜ ∧ (l = k → (X ω).1 i l 0 = true)}} := by
      rw [hEc]
      ext ω
      refine ⟨fun h l hl ↦ ⟨h.1 l hl, fun hlk ↦ hlk ▸ h.2⟩, fun h ↦ ⟨fun l hl ↦ (h l hl).1, ?_⟩⟩
      exact (h k hkT).2 rfl
    rw [h3, measureReal_iInter_groups hX.indep hm g _ T fun l hl ω ω' h hω ↦ ?_,
      ← mul_prod_erase T _ hkT]
    · congr 1
      · congr 1
        ext ω
        simp [A]
      · refine prod_congr rfl fun l hl ↦ ?_
        congr 1
        ext ω
        simp [ne_of_mem_erase hl]
    · simpa only [W, Set.mem_compl_iff, Set.mem_ofPred_eq, hdep l hl ω ω' h] using hω
  have hWle (l : V) (hl : l ≠ i) : 0 < P.real (W l)ᶜ := by
    have h : P.real (W l) ≤ P.real {ω | (X ω).1 i l 0 = true} := measureReal_mono fun ω h ↦ h.1
    rw [probReal_compl_eq_one_sub₀ (hW l)]
    linarith [(h1 i l hl.symm).2]
  have hR : 0 < R := prod_pos fun l hl ↦ hWle l (hT (mem_of_mem_erase hl)).1
  have hWk : P.real (W k) = P.real A * P.real {ω | (X ω).1 k j 1 = true} := by
    refine measureReal_two hX hki.symm hkj ?_ (fun y ↦ y.1 0 = true) (fun y ↦ y.1 1 = true)
    rw [Ne, Sym2.eq_iff]
    tauto
  have hWA : P.real ((W k)ᶜ ∩ A) = P.real A - P.real (W k) := by
    have h := measureReal_union_add_inter₀ (μ := P) (s := (W k)ᶜ ∩ A) (hW k)
    have h3 : (W k)ᶜ ∩ A ∪ W k = A := by
      ext ω
      by_cases hω : ω ∈ W k
      · simp [hω, show ω ∈ A from hω.1]
      · simp [hω]
    have h4 : (W k)ᶜ ∩ A ∩ W k = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      tauto
    rw [h3, h4, measureReal_empty] at h
    linarith
  have hEA : P.real (E ∩ A) = P.real A - P.real (Eᶜ ∩ A) := by
    have h := measureReal_union_add_inter₀ (μ := P) (s := E ∩ A)
      (hEm.compl.inter (hnm i k 0))
    have h3 : E ∩ A ∪ Eᶜ ∩ A = A := by rw [← Set.union_inter_distrib_right]; simp
    have h4 : E ∩ A ∩ (Eᶜ ∩ A) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      tauto
    rw [h3, h4, measureReal_empty] at h
    linarith
  have hE1 : P.real E = 1 - P.real Eᶜ := by rw [probReal_compl_eq_one_sub₀ hEm]; ring
  have hp := h1 i k hki.symm
  have hcond : P[|A].real E = (P.real A)⁻¹ * P.real (E ∩ A) := by
    rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' (hnm i k 0), ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [hcond, lt_inv_mul_iff₀ hp.1, hEA, hE1, hP₁, hP₂, hWA, probReal_compl_eq_one_sub₀ (hW k), hWk]
  have hq := mul_pos (mul_pos (mul_pos hp.1 (sub_pos.2 hp.2)) (h2 k j hkj)) hR
  rw [← hA] at hq
  linarith

/-- **p. 133** (`holland1983:product-correlated`). Two entries `(X(1) * X(2))_ij` and
`(X(1) * X(2))_ij'`, `j ≠ j'`, of a row are positively correlated, so they are not independent. The
relations are those of a pair-dependent stochastic blockmodel on at least four nodes, whose ties
have positive probability in both relations and are not certain in the first one, and whose second
relation has no tendency away from reciprocation.

Departure from the paper: its reason, that both entries are more likely to be 1 when
`X_ik(1) = 1` (`product_more_likely`), does not imply dependence, since two events can both be more
likely given a third one and yet be independent. The proof factorizes the event that neither entry
has an intermediary over the intermediaries, with `j'` for the first entry paired with `j` for the
second, and compares each factor with the product of its two marginal probabilities. -/
theorem product_correlated (hX : IsPairDependentBlockmodel X b P)
    (h1 : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j 0 = true} ∈ Set.Ioo 0 1)
    (h2 : ∀ i j, i ≠ j → 0 < P.real {ω | (X ω).1 i j 1 = true})
    (hr : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j 1 = true} * P.real {ω | (X ω).1 j i 1 = true} ≤
      P.real {ω | (X ω).1 i j 1 = true ∧ (X ω).1 j i 1 = true})
    {i j j' k : V} (hij : i ≠ j) (hij' : i ≠ j') (hjj' : j ≠ j') (hki : k ≠ i) (hkj : k ≠ j)
    (hkj' : k ≠ j') :
    P.real {ω | (binaryProduct (X ω)).1 i j = true} *
        P.real {ω | (binaryProduct (X ω)).1 i j' = true} <
      P.real {ω | (binaryProduct (X ω)).1 i j = true ∧ (binaryProduct (X ω)).1 i j' = true} := by
  -- `τ` pairs the intermediary `j'` of the first entry with the intermediary `j` of the second.
  let τ := Equiv.swap j j'
  have hτj' : τ j' = j := Equiv.swap_apply_right _ _
  have hτ (l : V) (hl : l ≠ j) (hl' : l ≠ j') : τ l = l := Equiv.swap_apply_of_ne_of_ne hl hl'
  let V₁ (l : V) : Set Ω := {ω | (X ω).1 i l 0 = true ∧ (X ω).1 l j 1 = true}
  let V₂ (l : V) : Set Ω := {ω | (X ω).1 i (τ l) 0 = true ∧ (X ω).1 (τ l) j' 1 = true}
  let T : Finset V := {l | l ≠ i ∧ l ≠ j}
  have hT {l : V} (hl : l ∈ T) : l ≠ i ∧ l ≠ j := by simpa [T] using hl
  have hdiag (ω : Ω) (l : V) (m : Fin 2) : (X ω).1 l l m = false := by rw [(X ω).2 l]; rfl
  have hnm (u v : V) (m : Fin 2) : NullMeasurableSet {ω | (X ω).1 u v m = true} P :=
    (hX.aemeasurable_apply u v).nullMeasurableSet_preimage
      (Set.toFinite {y : Fin 2 → Bool | y m = true}).measurableSet
  have hV₁ (l : V) : NullMeasurableSet (V₁ l) P := (hnm _ _ _).inter (hnm _ _ _)
  have hV₂ (l : V) : NullMeasurableSet (V₂ l) P := (hnm _ _ _).inter (hnm _ _ _)
  have hE₁ : {ω | (binaryProduct (X ω)).1 i j = true}ᶜ = {ω | ∀ l ∈ T, ω ∈ (V₁ l)ᶜ} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, binaryProduct_apply _ hij, not_exists]
    refine ⟨fun h l _ ↦ h l, fun h l hl ↦ ?_⟩
    refine h l ?_ hl
    simp only [T, mem_filter, mem_univ, true_and]
    constructor <;> rintro rfl
    · exact absurd hl.1 (by simp [hdiag])
    · exact absurd hl.2 (by simp [hdiag])
  have hE₂ : {ω | (binaryProduct (X ω)).1 i j' = true}ᶜ = {ω | ∀ l ∈ T, ω ∈ (V₂ l)ᶜ} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, binaryProduct_apply _ hij', not_exists]
    refine ⟨fun h l _ ↦ h (τ l), fun h l hl ↦ ?_⟩
    have hl' : τ (τ l) = l := Equiv.swap_apply_self _ _ _
    refine h (τ l) ?_ (by simpa only [V₂, Set.mem_ofPred_eq, hl'] using hl)
    simp only [T, mem_filter, mem_univ, true_and]
    constructor
    · intro h0
      have : l = i := by rw [← hl', h0, hτ i hij hij']
      exact absurd hl.1 (by simp [this, hdiag])
    · intro h0
      have : l = j' := by rw [← hl', h0]; exact Equiv.swap_apply_left _ _
      exact absurd hl.2 (by simp [this, hdiag])
  -- The groups of dyads: `g` gives the intermediary of a dyad.
  let g₀ (u v : V) : V :=
    if u ≠ i ∧ u ≠ j ∧ u ≠ j' then u else if v ≠ i ∧ v ≠ j ∧ v ≠ j' then v else j'
  let g (e : {e : V × V // e.1 < e.2}) : V := g₀ e.1.1 e.1.2
  have hm (e : {e : V × V // e.1 < e.2}) :
      AEMeasurable (fun ω ↦ ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) P :=
    (hX.aemeasurable_apply _ _).prodMk (hX.aemeasurable_apply _ _)
  have hentry {l : V} {ω ω' : Ω}
      (h : ∀ e, g e = l → ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1) =
        ((X ω').1 e.1.1 e.1.2, (X ω').1 e.1.2 e.1.1)) (u v : V) (huv : g₀ u v = l)
      (hvu : g₀ v u = l) : (X ω).1 u v = (X ω').1 u v := by
    rcases lt_trichotomy u v with h1 | rfl | h1
    · exact congrArg Prod.fst (h ⟨(u, v), h1⟩ huv)
    · rw [(X ω).2, (X ω').2]
    · exact congrArg Prod.snd (h ⟨(v, u), h1⟩ hvu)
  have hdep₁ (l : V) (hl : l ∈ T) (ω ω' : Ω)
      (h : ∀ e, g e = l → ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1) =
        ((X ω').1 e.1.1 e.1.2, (X ω').1 e.1.2 e.1.1)) : ω ∈ V₁ l ↔ ω' ∈ V₁ l := by
    have hl := hT hl
    have h1 := hentry h i l (by by_cases hj : l = j' <;> simp [g₀, hl, hj])
      (by by_cases hj : l = j' <;> simp [g₀, hl, hj])
    have h2 := hentry h l j (by by_cases hj : l = j' <;> simp [g₀, hl, hj])
      (by by_cases hj : l = j' <;> simp [g₀, hl, hj])
    simp only [V₁, Set.mem_ofPred_eq, h1, h2]
  have hdep₂ (l : V) (hl : l ∈ T) (ω ω' : Ω)
      (h : ∀ e, g e = l → ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1) =
        ((X ω').1 e.1.1 e.1.2, (X ω').1 e.1.2 e.1.1)) : ω ∈ V₂ l ↔ ω' ∈ V₂ l := by
    have hl := hT hl
    have hc : l = j' ∧ τ l = j ∨ l ≠ j' ∧ τ l = l := by
      by_cases hj : l = j'
      · exact .inl ⟨hj, hj ▸ hτj'⟩
      · exact .inr ⟨hj, hτ l hl.2 hj⟩
    have hg : g₀ i (τ l) = l ∧ g₀ (τ l) i = l ∧ g₀ (τ l) j' = l ∧ g₀ j' (τ l) = l := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, h1]; simp [g₀]
      · rw [h2]; simp [g₀, hl, h1]
    have h1 := hentry h i (τ l) hg.1 hg.2.1
    have h2 := hentry h (τ l) j' hg.2.2.1 hg.2.2.2
    simp only [V₂, Set.mem_ofPred_eq, h1, h2]
  have hP₁ : P.real {ω | ∀ l ∈ T, ω ∈ (V₁ l)ᶜ} = ∏ l ∈ T, P.real (V₁ l)ᶜ :=
    measureReal_iInter_groups hX.indep hm g _ T fun l hl ω ω' h ↦
      mt (hdep₁ l hl ω ω' h).2
  have hP₂ : P.real {ω | ∀ l ∈ T, ω ∈ (V₂ l)ᶜ} = ∏ l ∈ T, P.real (V₂ l)ᶜ :=
    measureReal_iInter_groups hX.indep hm g _ T fun l hl ω ω' h ↦
      mt (hdep₂ l hl ω ω' h).2
  have hP₁₂ : P.real ({ω | ∀ l ∈ T, ω ∈ (V₁ l)ᶜ} ∩ {ω | ∀ l ∈ T, ω ∈ (V₂ l)ᶜ}) =
      ∏ l ∈ T, P.real ((V₁ l)ᶜ ∩ (V₂ l)ᶜ) := by
    rw [← measureReal_iInter_groups hX.indep hm g _ T fun l hl ω ω' h ↦
      And.imp (mt (hdep₁ l hl ω ω' h).2) (mt (hdep₂ l hl ω ω' h).2)]
    congr 1
    ext ω
    exact forall₂_and.symm
  -- Each intermediary contributes a nonnegative correlation, and a positive one if it is not `j'`.
  have hsym {u v w z : V} (h : ¬ (u = w ∧ v = z ∨ u = z ∧ v = w)) : s(u, v) ≠ s(w, z) := by
    rwa [Ne, Sym2.eq_iff]
  have hp (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
      P.real {ω | (X ω).1 u v 0 = true ∧ (X ω).1 v w 1 = true} =
        P.real {ω | (X ω).1 u v 0 = true} * P.real {ω | (X ω).1 v w 1 = true} :=
    measureReal_two hX huv hvw (hsym (by tauto)) (fun y ↦ y.1 0 = true) (fun y ↦ y.1 1 = true)
  have hstrict (l : V) (hl : l ∈ T) (hl' : l ≠ j') :
      P.real (V₁ l) * P.real (V₂ l) < P.real (V₁ l ∩ V₂ l) := by
    have hl := hT hl
    have h3 : P.real (V₁ l ∩ V₂ l) = P.real {ω | (X ω).1 i l 0 = true} *
        P.real {ω | (X ω).1 l j 1 = true} * P.real {ω | (X ω).1 l j' 1 = true} := by
      rw [← measureReal_three hX hl.1.symm hl.2 hl' (hsym (by tauto)) (hsym (by tauto))
        (hsym (by tauto)) (fun y ↦ y.1 0 = true) (fun y ↦ y.1 1 = true) (fun y ↦ y.1 1 = true)]
      congr 1
      ext ω
      simp only [V₁, V₂, hτ l hl.2 hl', Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [h3]
    simp only [V₁, V₂, hτ l hl.2 hl', hp i l j hl.1.symm hl.2 hij, hp i l j' hl.1.symm hl' hij']
    have hq := mul_pos (h2 l j hl.2) (h2 l j' hl')
    have hr := h1 i l hl.1.symm
    nlinarith [mul_pos (mul_pos hr.1 (sub_pos.2 hr.2)) hq]
  have hle (l : V) (hl : l ∈ T) : P.real (V₁ l) * P.real (V₂ l) ≤ P.real (V₁ l ∩ V₂ l) := by
    by_cases hl' : l = j'
    · have hτl : τ l = j := hl' ▸ hτj'
      rw [← hl'] at hij' hjj'
      have h3 : P.real (V₁ l ∩ V₂ l) = P.real {ω | (X ω).1 i l 0 = true} *
          P.real {ω | (X ω).1 i j 0 = true} *
            P.real {ω | (X ω).1 j l 1 = true ∧ (X ω).1 l j 1 = true} := by
        rw [← measureReal_three hX hij' hij hjj' (hsym (by tauto)) (hsym (by tauto))
          (hsym (by tauto)) (fun y ↦ y.1 0 = true) (fun y ↦ y.1 0 = true)
          (fun y ↦ y.1 1 = true ∧ y.2 1 = true)]
        congr 1
        ext ω
        simp only [V₁, V₂, hτl, ← hl', Set.mem_inter_iff, Set.mem_ofPred_eq]
        tauto
      rw [h3]
      simp only [V₁, V₂, hτl, ← hl', hp i l j hij' hjj'.symm hij, hp i j l hij hjj' hij']
      have hq := mul_le_mul_of_nonneg_left (hr j l hjj')
        (mul_nonneg (h1 i l hij').1.le (h1 i j hij).1.le)
      linarith
    · exact (hstrict l hl hl').le
  have hpos (u v w : V) (huv : u ≠ v) :
      0 < P.real {ω | (X ω).1 u v 0 = true ∧ (X ω).1 v w 1 = true}ᶜ := by
    have h : P.real {ω | (X ω).1 u v 0 = true ∧ (X ω).1 v w 1 = true} ≤
        P.real {ω | (X ω).1 u v 0 = true} := measureReal_mono fun ω h ↦ h.1
    have hn : NullMeasurableSet {ω | (X ω).1 u v 0 = true ∧ (X ω).1 v w 1 = true} P :=
      (hnm _ _ _).inter (hnm _ _ _)
    rw [probReal_compl_eq_one_sub₀ hn]
    linarith [(h1 u v huv).2]
  have hcov (l : V) := measureReal_compl_inter_compl_sub (hV₁ l) (hV₂ l)
  have hkT : k ∈ T := by simp [T, hki, hkj]
  have hfinal : (∏ l ∈ T, P.real (V₁ l)ᶜ) * ∏ l ∈ T, P.real (V₂ l)ᶜ <
      ∏ l ∈ T, P.real ((V₁ l)ᶜ ∩ (V₂ l)ᶜ) := by
    rw [← prod_mul_distrib]
    refine prod_lt_prod₀ (fun l hl ↦ mul_pos (hpos _ _ _ (hT hl).1.symm) (hpos _ _ _ ?_))
      (fun l hl ↦ by linarith [hcov l, hle l hl]) ⟨k, hkT, by linarith [hcov k, hstrict k hkT hkj']⟩
    intro h
    have : l = i := by
      rw [← Equiv.swap_apply_self j j' l]
      exact (congrArg τ h.symm).trans (hτ i hij hij')
    exact (hT hl).1 this
  have hB (v : V) : NullMeasurableSet {ω | (binaryProduct (X ω)).1 i v = true} P :=
    hX.aemeasurable.nullMeasurableSet_preimage
      (Set.toFinite {x : AdjArray V (Fin 2 → Bool) | (binaryProduct x).1 i v = true}).measurableSet
  have h := measureReal_compl_inter_compl_sub (hB j) (hB j')
  rw [hE₁, hE₂, hP₁₂, hP₁, hP₂] at h
  exact sub_pos.1 (h ▸ sub_pos.2 hfinal)

/-- **p. 133** (`holland1983:product-not-closed`). Under the conditions of `product_correlated`, the
binary product is not a stochastic blockmodel, pair-dependent or not, with respect to any partition
of the nodes into blocks. -/
theorem product_not_blockmodel (hX : IsPairDependentBlockmodel X b P)
    (h1 : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j 0 = true} ∈ Set.Ioo 0 1)
    (h2 : ∀ i j, i ≠ j → 0 < P.real {ω | (X ω).1 i j 1 = true})
    (hr : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j 1 = true} * P.real {ω | (X ω).1 j i 1 = true} ≤
      P.real {ω | (X ω).1 i j 1 = true ∧ (X ω).1 j i 1 = true})
    (hV : 4 ≤ Fintype.card V) {K' : Type*} (c : V → K') :
    ¬ IsStochasticBlockmodel (fun ω ↦ binaryProduct (X ω)) c P ∧
      ¬ IsPairDependentBlockmodel (fun ω ↦ binaryProduct (X ω)) c P := by
  have hpsb : ¬ IsPairDependentBlockmodel (fun ω ↦ binaryProduct (X ω)) c P := by
    intro hY
    obtain ⟨s, hs⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 4) (by simpa using hV)
    obtain ⟨i, j, j', k, hij, hij', hik, hjj', hjk, hj'k, -⟩ := card_eq_four.1 hs.2
    refine (product_correlated hX h1 h2 hr hij hij' hjj' hik.symm hjk.symm hj'k.symm).ne' ?_
    have hdy (u v : V) (huv : u ≠ v) : ∃ (e : {e : V × V // e.1 < e.2}) (g : Bool × Bool → Bool),
        s(e.1.1, e.1.2) = s(u, v) ∧ ∀ ω, (binaryProduct (X ω)).1 u v =
          g ((binaryProduct (X ω)).1 e.1.1 e.1.2, (binaryProduct (X ω)).1 e.1.2 e.1.1) := by
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨⟨(u, v), h⟩, Prod.fst, rfl, fun _ ↦ rfl⟩
      · exact ⟨⟨(v, u), h⟩, Prod.snd, Sym2.eq_swap, fun _ ↦ rfl⟩
    obtain ⟨e₁, g₁, he₁, hg₁⟩ := hdy i j hij
    obtain ⟨e₂, g₂, he₂, hg₂⟩ := hdy i j' hij'
    have h12 : e₁ ≠ e₂ := by
      rintro rfl
      have := he₁.symm.trans he₂
      rw [Sym2.eq_iff] at this
      tauto
    have hB := (hY.indep.indepFun h12).measure_inter_preimage_eq_mul {y | g₁ y = true}
      {y | g₂ y = true} (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    simp only [hg₁, hg₂, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hB
  exact ⟨fun h ↦ hpsb (sb_iff_psb.1 h).1, hpsb⟩

omit [IsProbabilityMeasure P] [Fintype V] in
/-- To be a pair-dependent stochastic blockmodel is a property of the probability distribution of
the array. -/
private theorem isPairDependentBlockmodel_map (hX : IsPairDependentBlockmodel X b P)
    (hm : Measurable X) : IsPairDependentBlockmodel id b (P.map X) := by
  have hd (i j : V) : Measurable fun x : AdjArray V (Fin 2 → Bool) ↦ (x.1 i j, x.1 j i) :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtypeVal)).prodMk
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_subtypeVal))
  refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hs ↦ ?_,
    fun i j i' j' hij hij' hi hj ↦ ⟨(hd i j).aemeasurable, (hd i' j').aemeasurable, ?_⟩⟩
  · have h1 (e : {e : V × V // e.1 < e.2}) (he : e ∈ S) :
        MeasurableSet ((fun x : AdjArray V (Fin 2 → Bool) ↦ (x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1)) ⁻¹'
          sets e) := hd _ _ (hs e he)
    refine (Measure.map_apply hm (S.measurableSet_biInter h1)).trans ?_
    refine Eq.trans ?_ ((hX.indep.measure_inter_preimage_eq_mul S hs).trans
      (prod_congr rfl fun e he ↦ (Measure.map_apply hm (h1 e he)).symm))
    simp only [Set.preimage_iInter]
    rfl
  · exact (Measure.map_map (hd i j) hm).trans
      ((hX.identDistrib i j i' j' hij hij' hi hj).map_eq.trans (Measure.map_map (hd i' j') hm).symm)

/-- **p. 133** (`holland1983:product-not-closed-example`). Stochastic blockmodels, with or without
reciprocation, are not closed under the binary product: for any partition of at least four nodes
there are a stochastic blockmodel and a pair-dependent stochastic blockmodel that is not a
stochastic blockmodel, whose binary products are neither, with respect to any partition. -/
theorem not_closed_under_product (hV : 4 ≤ Fintype.card V) (b : V → K) :
    (∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsStochasticBlockmodel id b μ ∧ ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧
          ¬ IsPairDependentBlockmodel binaryProduct c μ) ∧
    ∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsPairDependentBlockmodel id b μ ∧ ¬ IsStochasticBlockmodel id b μ ∧
      ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧
          ¬ IsPairDependentBlockmodel binaryProduct c μ := by
  constructor
  · let p : Measure (Fin 2 → Bool) := uniformOn Set.univ
    have hp (m : Fin 2) : p.real {y | y m = true} = 1 / 2 := by
      have h : Measure.count {y : Fin 2 → Bool | y m = true} = 2 := by
        rw [← coe_filter_univ, Measure.count_apply_finset]
        have h : ∀ m : Fin 2, #{y : Fin 2 → Bool | y m = true} = 2 := by decide +kernel
        rw [h m]
        rfl
      rw [measureReal_def, uniformOn_univ, h]
      norm_num [Fintype.card_pi]
    obtain ⟨μ, hμ, hsb, hpair⟩ := exists_isStochasticBlockmodel b fun _ _ ↦ p
    have hent (m : Fin 2) (i j : V) (hij : i ≠ j) :
        μ.real {x : AdjArray V (Fin 2 → Bool) | (id x).1 i j m = true} = 1 / 2 := by
      rw [← hp m, ← hpair i j hij, map_measureReal_apply (measurable_of_countable _)
        (Set.toFinite _).measurableSet]
      rfl
    have hpsb := sb_iff_psb.1 hsb
    refine ⟨μ, hμ, hsb, fun c ↦ product_not_blockmodel (X := id) hpsb.1 (fun i j hij ↦ ?_)
      (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) hV c⟩
    · rw [hent 0 i j hij]; norm_num
    · rw [hent 1 i j hij]; norm_num
    · have hne : (⟨(i, j), hij⟩ : {e : V × V // e.1 ≠ e.2}) ≠ ⟨(j, i), hij.symm⟩ :=
        fun h ↦ hij (congrArg (fun e ↦ e.1.1) h)
      have h := (hsb.indep.indepFun hne).measure_inter_preimage_eq_mul {y | y 1 = true}
        {y | y 1 = true} (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
      simp only [measureReal_def, ← ENNReal.toReal_mul]
      exact (congrArg ENNReal.toReal h).ge
  · -- The two relations are equal, and the dyads are mutual or null with probability `3 / 8` each.
    obtain ⟨μ, hμ, hX, hp⟩ := exists_hasPairProbabilities b (m := fun _ _ ↦ 3 / 8)
      (a := fun _ _ ↦ 1 / 8) (n := fun _ _ ↦ 3 / 8) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    let Y (x : AdjArray V Bool) : AdjArray V (Fin 2 → Bool) :=
      ⟨fun i j _ ↦ x.1 i j, fun i ↦ funext fun _ ↦ x.2 i⟩
    have hYm : Measurable Y := measurable_of_countable _
    have hY : IsPairDependentBlockmodel Y b μ :=
      theorem2 hX (fun q ↦ (fun _ ↦ q.1, fun _ ↦ q.2)) (measurable_of_countable _)
        fun _ _ _ _ ↦ rfl
    have hν := isPairDependentBlockmodel_map hY hYm
    have : IsProbabilityMeasure (μ.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 hμ
    have hreal (p : AdjArray V (Fin 2 → Bool) → Prop) :
        (μ.map Y).real {x | p x} = μ.real {x | p (Y x)} :=
      map_measureReal_apply hYm (Set.toFinite _).measurableSet
    have hent (m : Fin 2) (i j : V) (hij : i ≠ j) :
        (μ.map Y).real {x | (id x).1 i j m = true} = 1 / 2 := by
      rw [hreal]
      have h : {x : AdjArray V Bool | (id (Y x)).1 i j m = true} =
          {x | (id x).1 i j = true ∧ (id x).1 j i = true} ∪
            {x | (id x).1 i j = true ∧ (id x).1 j i = false} := by
        ext x
        cases h : x.1 j i <;> simp [Y, h]
      rw [h, measureReal_union _ (Set.toFinite _).measurableSet, hp.mutual_eq i j hij,
        hp.asymmetric_eq i j hij]
      · norm_num
      · rw [Set.disjoint_left]
        rintro x ⟨-, h1⟩ ⟨-, h2⟩
        exact Bool.noConfusion (h1.symm.trans h2)
    have hmut (i j : V) (hij : i ≠ j) :
        (μ.map Y).real {x | (id x).1 i j 1 = true ∧ (id x).1 j i 1 = true} = 3 / 8 := by
      rw [hreal]
      exact hp.mutual_eq i j hij
    refine ⟨μ.map Y, this, hν, fun hsb ↦ ?_, fun c ↦ product_not_blockmodel (X := id) hν
      (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) hV c⟩
    · obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card V)
      have hne : (⟨(i, j), hij⟩ : {e : V × V // e.1 ≠ e.2}) ≠ ⟨(j, i), hij.symm⟩ :=
        fun h ↦ hij (congrArg (fun e ↦ e.1.1) h)
      have h := congrArg ENNReal.toReal ((hsb.indep.indepFun hne).measure_inter_preimage_eq_mul
        {y | y 1 = true} {y | y 1 = true} (Set.toFinite _).measurableSet
        (Set.toFinite _).measurableSet)
      rw [ENNReal.toReal_mul] at h
      have h := (hmut i j hij).symm.trans (h.trans
        (congrArg₂ (· * ·) (hent 1 i j hij) (hent 1 j i hij.symm)))
      norm_num at h
    · rw [hent 0 i j hij]; norm_num
    · rw [hent 1 i j hij]; norm_num
    · rw [hent 1 i j hij, hent 1 j i hij.symm, hmut i j hij]; norm_num

end Holland1983
