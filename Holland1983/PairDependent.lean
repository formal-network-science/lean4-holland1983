module

public import Holland1983.DensityEstimation
public import Holland1983.DyadSums
public import Holland1983.External.HollandLeinhardt1981.DyadFamily

/-! # Section 3: the pair-dependent stochastic blockmodel

The pair-distributions of a pair-dependent stochastic blockmodel, Eqs. (17) and (18), and, for one
relation, its distribution in terms of the probabilities of mutual, asymmetric and null pairs,
Eqs. (23)–(28), and of the natural parameters, Eqs. (29)–(33). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

variable {V K α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section General

variable [LinearOrder V] [Bot α] [MeasurableSpace α] {X : Ω → AdjArray V α} {b : V → K}

/-- The adjacency array with given dyad vectors `D_ij`, `i < j`. -/
def AdjArray.ofDyads (f : {e : V × V // e.1 < e.2} → α × α) : AdjArray V α :=
  ⟨fun i j ↦ if h : i < j then (f ⟨(i, j), h⟩).1 else if h : j < i then (f ⟨(j, i), h⟩).2 else ⊥,
    fun i ↦ by simp⟩

omit [MeasurableSpace α] in
theorem AdjArray.ofDyads_apply (f : {e : V × V // e.1 < e.2} → α × α) {i j : V} (h : i < j) :
    ((AdjArray.ofDyads f).1 i j, (AdjArray.ofDyads f).1 j i) = f ⟨(i, j), h⟩ := by
  simp [AdjArray.ofDyads, h, h.not_gt]

omit [MeasurableSpace α] in
theorem AdjArray.ofDyads_apply_swap (f : {e : V × V // e.1 < e.2} → α × α) {i j : V}
    (h : i < j) : ((AdjArray.ofDyads f).1 j i, (AdjArray.ofDyads f).1 i j) =
      (f ⟨(i, j), h⟩).swap := by
  rw [← AdjArray.ofDyads_apply f h, Prod.swap_prod_mk]

omit [MeasurableSpace α] in
/-- An adjacency array is determined by its dyad vectors. -/
theorem AdjArray.ofDyads_dyads (x : AdjArray V α) :
    AdjArray.ofDyads (fun e ↦ (x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1)) = x := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [AdjArray.ofDyads, h]
  · simp [AdjArray.ofDyads, x.2 i]
  · simp [AdjArray.ofDyads, h, h.not_gt]

theorem AdjArray.measurable_ofDyads :
    Measurable (AdjArray.ofDyads : ({e : V × V // e.1 < e.2} → α × α) → AdjArray V α) := by
  refine AdjArray.measurable_of_apply fun i j h ↦ ?_
  rcases lt_or_gt_of_ne h with h | h
  · simp only [AdjArray.ofDyads, h, dite_true]
    exact measurable_fst.comp (measurable_pi_apply _)
  · simp only [AdjArray.ofDyads, h, h.not_gt, dite_true, dite_false]
    exact measurable_snd.comp (measurable_pi_apply _)

/-- The law of a random adjacency array with independent dyads is determined by the laws of the
dyad vectors. -/
theorem AdjArray.map_eq_of_dyads [Countable V] {X Y : Ω → AdjArray V α}
    (hX : iIndepFun (fun (e : {e : V × V // e.1 < e.2}) ω ↦
      ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) P)
    (hY : iIndepFun (fun (e : {e : V × V // e.1 < e.2}) ω ↦
      ((Y ω).1 e.1.1 e.1.2, (Y ω).1 e.1.2 e.1.1)) P)
    (h : ∀ i j, i < j → IdentDistrib (fun ω ↦ ((X ω).1 i j, (X ω).1 j i))
      (fun ω ↦ ((Y ω).1 i j, (Y ω).1 j i)) P P) :
    P.map X = P.map Y := by
  have h1 := ((IdentDistrib.pi (fun e : {e : V × V // e.1 < e.2} ↦ h _ _ e.2) hX hY).comp
    AdjArray.measurable_ofDyads).map_eq
  simpa only [Function.comp_def, AdjArray.ofDyads_dyads] using h1

/-- The entries of a pair-dependent stochastic blockmodel are measurable. -/
theorem IsPairDependentBlockmodel.aemeasurable_apply (hX : IsPairDependentBlockmodel X b P)
    (i j : V) : AEMeasurable (fun ω ↦ (X ω).1 i j) P := by
  by_cases h : i = j
  · subst h
    simp [(X _).2 i]
  · exact measurable_fst.comp_aemeasurable (hX.identDistrib i j i j h h rfl rfl).aemeasurable_fst

/-- A pair-dependent stochastic blockmodel is a random adjacency array. -/
theorem IsPairDependentBlockmodel.aemeasurable [Countable V]
    (hX : IsPairDependentBlockmodel X b P) : AEMeasurable X P := by
  have h : AEMeasurable (fun ω (e : {e : V × V // e.1 < e.2}) ↦
      ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) P :=
    aemeasurable_pi_iff.2 fun e ↦ (hX.aemeasurable_apply _ _).prodMk (hX.aemeasurable_apply _ _)
  simpa only [Function.comp_def, AdjArray.ofDyads_dyads] using
    AdjArray.measurable_ofDyads.comp_aemeasurable h

/-- The law of a pair-dependent stochastic blockmodel does not change when the nodes are permuted
within their blocks. -/
theorem IsPairDependentBlockmodel.map_relabel [Finite V] (hX : IsPairDependentBlockmodel X b P)
    (σ : Equiv.Perm V) (hσ : ∀ i, b (σ i) = b i) :
    P.map (fun ω ↦ relabel σ (X ω)) = P.map X := by
  refine AdjArray.map_eq_of_dyads ?_ hX.indep fun i j h ↦
    hX.identDistrib _ _ _ _ (σ.injective.ne h.ne) h.ne (hσ i) (hσ j)
  let g : {e : V × V // e.1 < e.2} → {e : V × V // e.1 < e.2} := fun e ↦
    if h : σ e.1.1 < σ e.1.2 then ⟨(σ e.1.1, σ e.1.2), h⟩
    else ⟨(σ e.1.2, σ e.1.1), lt_of_le_of_ne (not_lt.1 h) (σ.injective.ne e.2.ne')⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ he
    dsimp only at h h'
    simp only [g] at he
    split_ifs at he <;>
      simp only [Subtype.mk.injEq, Prod.mk.injEq, σ.injective.eq_iff] at he ⊢ <;>
      obtain ⟨rfl, rfl⟩ := he
    · exact ⟨rfl, rfl⟩
    · exact absurd h h'.asymm
    · exact absurd h h'.asymm
    · exact ⟨rfl, rfl⟩
  have h1 := (hX.indep.precomp hg).comp
    (fun e p ↦ if σ e.1.1 < σ e.1.2 then p else p.swap) fun e ↦ by
      split_ifs
      · exact measurable_id
      · exact measurable_swap
  refine h1.congr fun e ↦ ae_of_all _ fun ω ↦ ?_
  simp only [Function.comp_apply, g, relabel]
  split_ifs <;> rfl

/-- For all laws `p r s` of the dyad vectors, `p s r` being that of the interchanged vector, there
is a pair-dependent stochastic blockmodel that has them. -/
theorem exists_isPairDependentBlockmodel [Fintype V] (b : V → K) (p : K → K → Measure (α × α))
    [∀ r s, IsProbabilityMeasure (p r s)] (hp : ∀ r s, (p r s).map Prod.swap = p s r) :
    ∃ μ : Measure (AdjArray V α), IsProbabilityMeasure μ ∧ IsPairDependentBlockmodel id b μ ∧
      ∀ i j, i ≠ j → μ.map (fun x ↦ (x.1 i j, x.1 j i)) = p (b i) (b j) := by
  let q : {e : V × V // e.1 < e.2} → Measure (α × α) := fun e ↦ p (b e.1.1) (b e.1.2)
  let ν : Measure ({e : V × V // e.1 < e.2} → α × α) := Measure.pi q
  have hν : ∀ e, ν.map (fun f ↦ f e) = p (b e.1.1) (b e.1.2) := fun e ↦
    (measurePreserving_eval q e).map_eq
  have hm := (AdjArray.measurable_ofDyads (V := V) (α := α)).aemeasurable (μ := ν)
  have hpair : ∀ i j, Measurable fun x : AdjArray V α ↦ (x.1 i j, x.1 j i) := fun i j ↦
    (AdjArray.measurable_apply i j).prodMk (AdjArray.measurable_apply j i)
  have hlaw : ∀ i j, i ≠ j → (ν.map AdjArray.ofDyads).map (fun x ↦ (x.1 i j, x.1 j i)) =
      p (b i) (b j) := by
    intro i j hij
    rw [Measure.map_map (hpair i j) AdjArray.measurable_ofDyads, Function.comp_def]
    rcases lt_or_gt_of_ne hij with h | h
    · simp only [AdjArray.ofDyads_apply _ h, hν]
    · simp only [AdjArray.ofDyads_apply_swap _ h]
      rw [← hp, ← hν ⟨(j, i), h⟩, Measure.map_map measurable_swap (measurable_pi_apply _),
        Function.comp_def]
  refine ⟨ν.map AdjArray.ofDyads, (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance,
    ⟨?_, fun i j i' j' h h' hi hj ↦ ⟨(hpair i j).aemeasurable, (hpair i' j').aemeasurable, ?_⟩⟩,
    hlaw⟩
  · refine (AdjArray.iIndepFun_map_iff hm fun e ↦ hpair _ _).2 ?_
    have h1 := iIndepFun_pi (μ := q) (X := fun _ a ↦ a) fun _ ↦ aemeasurable_id
    exact h1.congr fun e ↦ ae_of_all _ fun f ↦ (AdjArray.ofDyads_apply f e.2).symm
  · exact (hlaw i j h).trans (hi ▸ hj ▸ (hlaw i' j' h').symm)

/-- **Equation (17)** (`holland1983:eq:17`). The pair-distribution of a pair-dependent stochastic
blockmodel: the probability that `D_ij = (z₁, z₂)` depends on the blocks of `i ≠ j` alone. -/
theorem equation17 [MeasurableSingletonClass α] (hX : IsPairDependentBlockmodel X b P) :
    ∃ p : K → K → α → α → ℝ, ∀ i j, i ≠ j → ∀ z₁ z₂,
      P.real {ω | ((X ω).1 i j, (X ω).1 j i) = (z₁, z₂)} = p (b i) (b j) z₁ z₂ := by
  classical
  refine ⟨fun r s z₁ z₂ ↦ if h : ∃ e : V × V, e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s then
    P.real {ω | ((X ω).1 h.choose.1 h.choose.2, (X ω).1 h.choose.2 h.choose.1) = (z₁, z₂)} else 0,
    fun i j hij z₁ z₂ ↦ ?_⟩
  have h : ∃ e : V × V, e.1 ≠ e.2 ∧ b e.1 = b i ∧ b e.2 = b j := ⟨(i, j), hij, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact congrArg ENNReal.toReal ((hX.identDistrib i j _ _ hij h.choose_spec.1
    h.choose_spec.2.1.symm h.choose_spec.2.2.symm).measure_mem_eq
      (measurableSet_singleton (z₁, z₂)))

end General

/-- **Equation (18)** (`holland1983:eq:18`). The marginal distribution of the dyad vector
`D_ij(k) = (X_ij(k), X_ji(k))` of the relation `k`. -/
theorem equation18 [LinearOrder V] {m : ℕ} {X : Ω → AdjArray V (Fin m → Bool)} {b : V → K}
    [IsFiniteMeasure P] (hX : IsPairDependentBlockmodel X b P) (i j : V) (k : Fin m)
    (z₁ z₂ : Bool) :
    P.real {ω | ((X ω).1 i j k, (X ω).1 j i k) = (z₁, z₂)} =
      ∑ y₁ : Fin m → Bool with y₁ k = z₁, ∑ y₂ : Fin m → Bool with y₂ k = z₂,
        P.real {ω | ((X ω).1 i j, (X ω).1 j i) = (y₁, y₂)} := by
  have hm := (hX.aemeasurable_apply i j).prodMk (hX.aemeasurable_apply j i)
  have h1 := sum_measureReal_singleton (μ := P.map fun ω ↦ ((X ω).1 i j, (X ω).1 j i))
    (({y₁ : Fin m → Bool | y₁ k = z₁} : Finset (Fin m → Bool)) ×ˢ
      ({y₂ : Fin m → Bool | y₂ k = z₂} : Finset (Fin m → Bool)))
  have h2 : ∀ y, (P.map fun ω ↦ ((X ω).1 i j, (X ω).1 j i)).real {y} =
      P.real {ω | ((X ω).1 i j, (X ω).1 j i) = y} := fun y ↦
    map_measureReal_apply_of_aemeasurable hm (measurableSet_singleton y)
  simp only [h2] at h1
  rw [← sum_product', h1, map_measureReal_apply_of_aemeasurable hm (Set.toFinite _).measurableSet]
  congr 1
  ext ω
  simp

/-! ### One relation -/

/-- The numbers `m r s`, `a r s`, `a s r` and `n r s` are the probabilities of the mutual, the two
asymmetric and the null pairs of the pair-block `B_r × B_s`, Eqs. (23)–(26)
(`holland1983:eq:23`). -/
structure HasPairProbabilities (X : Ω → AdjArray V Bool) (b : V → K) (P : Measure Ω)
    (m a n : K → K → ℝ) : Prop where
  mutual_eq : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = true} = m (b i) (b j)
  asymmetric_eq : ∀ i j, i ≠ j →
    P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = false} = a (b i) (b j)
  null_eq : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = false ∧ (X ω).1 j i = false} = n (b i) (b j)

variable {X : Ω → AdjArray V Bool} {b : V → K} {m a n : K → K → ℝ}

/-- The probabilities of the four values of a dyad add up to 1. -/
theorem sum_dyad_eq_one [IsProbabilityMeasure P] {i j : V}
    (h1 : AEMeasurable (fun ω ↦ (X ω).1 i j) P) (h2 : AEMeasurable (fun ω ↦ (X ω).1 j i) P) :
    P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = true} +
      P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = false} +
      P.real {ω | (X ω).1 j i = true ∧ (X ω).1 i j = false} +
      P.real {ω | (X ω).1 i j = false ∧ (X ω).1 j i = false} = 1 := by
  have hm := h1.prodMk h2
  have := (Measure.isProbabilityMeasure_map_iff hm).2 ‹_›
  have h3 := sum_measureReal_singleton (μ := P.map fun ω ↦ ((X ω).1 i j, (X ω).1 j i)) univ
  have h4 : ∀ y, (P.map fun ω ↦ ((X ω).1 i j, (X ω).1 j i)).real {y} =
      P.real {ω | ((X ω).1 i j, (X ω).1 j i) = y} := fun y ↦
    map_measureReal_apply_of_aemeasurable hm (measurableSet_singleton y)
  simp only [h4, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq, coe_univ,
    probReal_univ] at h3
  rw [← h3, ← add_assoc]
  simp only [and_comm (a := (X _).1 j i = true)]

/-- **Equations (23)–(27)** (`holland1983:eq:23`). The pair-distributions of a pair-dependent
stochastic blockmodel with one relation are given by `m_rs = m_sr`, `a_rs`, `a_sr` and
`n_rs = n_sr`, which add up to 1. -/
theorem equation23_27 [LinearOrder V] [IsProbabilityMeasure P]
    (hX : IsPairDependentBlockmodel X b P) :
    ∃ m a n : K → K → ℝ, HasPairProbabilities X b P m a n ∧ (∀ r s, m r s = m s r) ∧
      (∀ r s, n r s = n s r) ∧ (∀ r s, 0 ≤ m r s ∧ 0 ≤ a r s ∧ 0 ≤ n r s) ∧
      ∀ r s, m r s + a r s + a s r + n r s = 1 := by
  classical
  obtain ⟨p, hp⟩ := equation17 hX
  simp only [Prod.mk.injEq] at hp
  let R : K → K → Prop := fun r s ↦ ∃ i j, i ≠ j ∧ b i = r ∧ b j = s
  have hR : ∀ i j, i ≠ j → R (b i) (b j) := fun i j h ↦ ⟨i, j, h, rfl, rfl⟩
  have hsymm : ∀ r s, R r s → R s r := fun r s ⟨i, j, h, hi, hj⟩ ↦ ⟨j, i, h.symm, hj, hi⟩
  have hsymm' : ∀ r s, R r s ↔ R s r := fun r s ↦ ⟨hsymm r s, hsymm s r⟩
  refine ⟨fun r s ↦ if R r s then p r s true true else 0,
    fun r s ↦ if R r s then p r s true false else 0,
    fun r s ↦ if R r s then p r s false false else 1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j h
    rw [ite_eq_left (hR i j h), hp i j h]
  · intro i j h
    rw [ite_eq_left (hR i j h), hp i j h]
  · intro i j h
    rw [ite_eq_left (hR i j h), hp i j h]
  · intro r s
    by_cases h : R r s
    · dsimp only
      rw [ite_eq_left h, ite_eq_left (hsymm _ _ h)]
      obtain ⟨i, j, h, rfl, rfl⟩ := h
      simp only [← hp i j h, ← hp j i h.symm, and_comm]
    · dsimp only
      rw [ite_eq_right h, ite_eq_right ((hsymm' r s).not.1 h)]
  · intro r s
    by_cases h : R r s
    · dsimp only
      rw [ite_eq_left h, ite_eq_left (hsymm _ _ h)]
      obtain ⟨i, j, h, rfl, rfl⟩ := h
      simp only [← hp i j h, ← hp j i h.symm, and_comm]
    · dsimp only
      rw [ite_eq_right h, ite_eq_right ((hsymm' r s).not.1 h)]
  · intro r s
    by_cases h : R r s
    · simp only [ite_eq_left h]
      obtain ⟨i, j, h, rfl, rfl⟩ := h
      simp only [← hp i j h]
      exact ⟨measureReal_nonneg, measureReal_nonneg, measureReal_nonneg⟩
    · simp [ite_eq_right h]
  · intro r s
    by_cases h : R r s
    · simp only [ite_eq_left h, ite_eq_left (hsymm _ _ h)]
      obtain ⟨i, j, h, rfl, rfl⟩ := h
      simp only [← hp i j h, ← hp j i h.symm]
      exact sum_dyad_eq_one (hX.aemeasurable_apply i j) (hX.aemeasurable_apply j i)
    · simp [ite_eq_right h, ite_eq_right ((hsymm' r s).not.1 h)]

/-- For all probabilities of mutual, asymmetric and null pairs that satisfy Eqs. (23)–(27) there is
a pair-dependent stochastic blockmodel that has them. -/
theorem exists_hasPairProbabilities [Fintype V] [LinearOrder V] (b : V → K)
    (hm : ∀ r s, m r s = m s r) (hn : ∀ r s, n r s = n s r)
    (h0 : ∀ r s, 0 ≤ m r s ∧ 0 ≤ a r s ∧ 0 ≤ n r s)
    (h1 : ∀ r s, m r s + a r s + a s r + n r s = 1) :
    ∃ μ : Measure (AdjArray V Bool), IsProbabilityMeasure μ ∧ IsPairDependentBlockmodel id b μ ∧
      HasPairProbabilities id b μ m a n := by
  let q : K → K → Measure (Bool × Bool) := fun r s ↦
    ENNReal.ofReal (m r s) • Measure.dirac (true, true) +
      ENNReal.ofReal (a r s) • Measure.dirac (true, false) +
      ENNReal.ofReal (a s r) • Measure.dirac (false, true) +
      ENNReal.ofReal (n r s) • Measure.dirac (false, false)
  have hq : ∀ r s, IsProbabilityMeasure (q r s) := fun r s ↦ ⟨by
    simp only [q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (h0 r s).1 (h0 r s).2.1,
      ← ENNReal.ofReal_add (add_nonneg (h0 r s).1 (h0 r s).2.1) (h0 s r).2.1,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (h0 r s).1 (h0 r s).2.1) (h0 s r).2.1)
        (h0 r s).2.2, h1, ENNReal.ofReal_one]⟩
  have hswap : ∀ r s, (q r s).map Prod.swap = q s r := by
    intro r s
    simp only [q, Measure.map_add _ _ measurable_swap,
      Measure.map_smul _ measurable_swap.aemeasurable, Measure.map_dirac' measurable_swap,
      Prod.swap_prod_mk, hm r s, hn r s]
    rw [add_right_comm (ENNReal.ofReal (m s r) • Measure.dirac (true, true))]
  obtain ⟨μ, hμ, hX, hlaw⟩ := exists_isPairDependentBlockmodel b q hswap
  have key : ∀ i j, i ≠ j → ∀ z₁ z₂, μ.real {x | x.1 i j = z₁ ∧ x.1 j i = z₂} =
      (q (b i) (b j)).real {(z₁, z₂)} := by
    intro i j h z₁ z₂
    rw [← hlaw i j h, map_measureReal_apply ((AdjArray.measurable_apply i j).prodMk
      (AdjArray.measurable_apply j i)) (measurableSet_singleton _)]
    congr 1
    ext x
    simp
  refine ⟨μ, hμ, hX, ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_⟩⟩
  · refine (key i j h _ _).trans ?_
    simp [q, Measure.real, ENNReal.toReal_ofReal (h0 _ _).1]
  · refine (key i j h _ _).trans ?_
    simp [q, Measure.real, ENNReal.toReal_ofReal (h0 _ _).2.1]
  · refine (key i j h _ _).trans ?_
    simp [q, Measure.real, ENNReal.toReal_ofReal (h0 _ _).2.2]

section Fintype

variable [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

omit [Fintype K] [LinearOrder K] in
/-- The distribution of the adjacency matrix of a pair-dependent stochastic blockmodel is the
product over the dyads of their distributions. -/
theorem IsPairDependentBlockmodel.prob_eq_prod (hX : IsPairDependentBlockmodel X b P)
    (x : AdjArray V Bool) : P.real {ω | X ω = x} =
      ∏ i, ∏ j with i < j, P.real {ω | (X ω).1 i j = x.1 i j ∧ (X ω).1 j i = x.1 j i} := by
  have h1 : {ω | X ω = x} = ⋂ e ∈ (univ : Finset {e : V × V // e.1 < e.2}),
      (fun ω ↦ ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) ⁻¹'
        {(x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨fun h e ↦ by rw [h], fun h ↦ ?_⟩
    rw [← AdjArray.ofDyads_dyads (X ω), ← AdjArray.ofDyads_dyads x]
    exact congrArg _ (funext h)
  rw [h1, Measure.real, hX.indep.measure_inter_preimage_eq_mul univ
    fun e _ ↦ measurableSet_singleton _, ENNReal.toReal_prod, DyadSum.prod_lt_eq_prod_subtype]
  refine prod_congr rfl fun e _ ↦ congrArg (fun s ↦ (P s).toReal) ?_
  ext ω
  simp

omit [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K] in
/-- The probability of a value of a dyad, in the form of Eq. (28). -/
theorem HasPairProbabilities.prob_dyad (hp : HasPairProbabilities X b P m a n) {i j : V}
    (hij : i ≠ j) (c d : Bool) : P.real {ω | (X ω).1 i j = c ∧ (X ω).1 j i = d} =
      m (b i) (b j) ^ (c.toNat * d.toNat) * a (b i) (b j) ^ (c.toNat * (1 - d.toNat)) *
        a (b j) (b i) ^ ((1 - c.toNat) * d.toNat) *
        n (b i) (b j) ^ ((1 - c.toNat) * (1 - d.toNat)) := by
  cases c <;> cases d
  · simp [hp.null_eq i j hij]
  · simp [← hp.asymmetric_eq j i hij.symm, and_comm]
  · simp [hp.asymmetric_eq i j hij]
  · simp [hp.mutual_eq i j hij]

/-- **Equation (28)** (`holland1983:eq:28`). The distribution of the adjacency matrix of a
pair-dependent stochastic blockmodel with one relation. The paper assumes before it that `m_rs`,
`a_rs`, `n_rs` are positive, which only Eqs. (29)–(31) need. -/
theorem equation28 [IsProbabilityMeasure P] (hX : IsPairDependentBlockmodel X b P)
    (hp : HasPairProbabilities X b P m a n) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = ∏ r, ∏ s, ∏ i ∈ block b r, ∏ j ∈ block b s with i < j,
      m r s ^ ((x.1 i j).toNat * (x.1 j i).toNat) *
        a r s ^ ((x.1 i j).toNat * (1 - (x.1 j i).toNat)) *
        a s r ^ ((1 - (x.1 i j).toNat) * (x.1 j i).toNat) *
        n r s ^ ((1 - (x.1 i j).toNat) * (1 - (x.1 j i).toNat)) := by
  rw [hX.prob_eq_prod, prod_pairs_regroup b fun i j ↦ i < j]
  refine prod_congr rfl fun r _ ↦ prod_congr rfl fun s _ ↦ prod_congr rfl fun i hi ↦
    prod_congr rfl fun j hj ↦ ?_
  have h := mem_filter.1 hj
  rw [hp.prob_dyad h.2.ne, (mem_filter.1 hi).2, (mem_filter.1 h.1).2]

/-- `exp (∑_{r ≤ s} ρ_rs M(r, s) + ∑_rs θ_rs X_{++}(r, s))`, the weight of `x` in Eq. (31)
(`holland1983:eq:31`). -/
noncomputable def psbWeight (b : V → K) (ρ θ : K → K → ℝ) (x : AdjArray V Bool) : ℝ :=
  Real.exp (∑ r, ∑ s with r ≤ s, ρ r s * mutuals b x r s + ∑ r, ∑ s, θ r s * ties b x r s)

/-- The probability function of Eq. (31) (`holland1983:eq:31`), with its normalizing constant
`K({ρ_rs, θ_rs})`. -/
noncomputable def psbProb (b : V → K) (ρ θ : K → K → ℝ) (x : AdjArray V Bool) : ℝ :=
  psbWeight b ρ θ x * (∑ y, psbWeight b ρ θ y)⁻¹

omit [LinearOrder V] [Fintype K] [LinearOrder K] in
/-- If the probability function of `X` is a multiple of `w`, the factor is determined by the total
probability 1. -/
theorem prob_eq_mul_inv_sum [DecidableEq V] [IsProbabilityMeasure P] (hX : AEMeasurable X P) {C : ℝ}
    {w : AdjArray V Bool → ℝ} (h : ∀ x, P.real {ω | X ω = x} = C * w x) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = w x * (∑ y, w y)⁻¹ := by
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  have h1 := sum_measureReal_singleton (μ := P.map X) univ
  have h2 : ∀ y, (P.map X).real {y} = P.real {ω | X ω = y} := fun y ↦
    map_measureReal_apply_of_aemeasurable hX (measurableSet_singleton y)
  simp only [h2, h, ← mul_sum, coe_univ, probReal_univ] at h1
  rw [h, eq_inv_of_mul_eq_one_left h1, mul_comm]

/-- The weight of Eq. (31) is that of the exponential family of Holland and Leinhardt whose
parameters depend on the blocks alone. -/
theorem psbWeight_eq_dyadWeight (b : V → K) {ρ θ : K → K → ℝ} (hρ : ∀ r s, ρ r s = ρ s r)
    (x : AdjArray V Bool) :
    psbWeight b ρ θ x = External.HollandLeinhardt1981.dyadWeight (fun i j ↦ ρ (b i) (b j))
      (fun i j ↦ θ (b i) (b j)) x.1 := by
  rw [psbWeight, sum_mul_mutuals b hρ, sum_mul_ties]
  rfl

/-- The sum of the weights of the adjacency matrices is that over the matrices with zero
diagonal. -/
theorem sum_psbWeight_eq_sum_dyadWeight (b : V → K) {ρ θ : K → K → ℝ}
    (hρ : ∀ r s, ρ r s = ρ s r) :
    ∑ y, psbWeight b ρ θ y = ∑ y : V → V → Bool with ∀ i, y i i = false,
      External.HollandLeinhardt1981.dyadWeight (fun i j ↦ ρ (b i) (b j))
        (fun i j ↦ θ (b i) (b j)) y := by
  simp only [psbWeight_eq_dyadWeight b hρ]
  exact (sum_subtype _ (fun y ↦ by simp) _).symm

/-- **Equation (31)** (`holland1983:eq:31`). With `θ_rs = log (a_rs / n_rs)` (Eq. (29)) and
`ρ_rs = log (m_rs n_rs / (a_rs a_sr))` (Eq. (30)), the distribution of a pair-dependent stochastic
blockmodel with one relation, whose pair probabilities are positive, is an exponential family. -/
theorem equation31 [IsProbabilityMeasure P] (hX : IsPairDependentBlockmodel X b P)
    (hp : HasPairProbabilities X b P m a n) (hm : ∀ r s, m r s = m s r) (hn : ∀ r s, n r s = n s r)
    (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} =
      psbProb b (fun r s ↦ Real.log (m r s * n r s / (a r s * a s r)))
        (fun r s ↦ Real.log (a r s / n r s)) x := by
  refine prob_eq_mul_inv_sum hX.aemeasurable (C := ∏ i, ∏ j with i < j, n (b i) (b j))
    (fun x ↦ ?_) x
  -- Eq. (28), as a product over the dyads
  have h28 : P.real {ω | X ω = x} = ∏ i, ∏ j with i < j,
      m (b i) (b j) ^ ((x.1 i j).toNat * (x.1 j i).toNat) *
        a (b i) (b j) ^ ((x.1 i j).toNat * (1 - (x.1 j i).toNat)) *
        a (b j) (b i) ^ ((1 - (x.1 i j).toNat) * (x.1 j i).toNat) *
        n (b i) (b j) ^ ((1 - (x.1 i j).toNat) * (1 - (x.1 j i).toNat)) := by
    rw [equation28 hX hp, prod_pairs_regroup b fun i j ↦ i < j]
    refine prod_congr rfl fun r _ ↦ prod_congr rfl fun s _ ↦ prod_congr rfl fun i hi ↦
      prod_congr rfl fun j hj ↦ ?_
    rw [(mem_filter.1 hi).2, (mem_filter.1 (mem_filter.1 hj).1).2]
  rw [h28, psbWeight_eq_dyadWeight b fun r s ↦ by
    rw [hm r s, hn r s, mul_comm (a r s)], External.HollandLeinhardt1981.dyadWeight_eq_prod,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [External.HollandLeinhardt1981.dyadFactor]
  obtain ⟨h1, h2, h3⟩ := h0 (b i) (b j)
  obtain ⟨-, h2', -⟩ := h0 (b j) (b i)
  have hs : n (b j) (b i) = n (b i) (b j) := hn _ _
  cases x.1 i j <;> cases x.1 j i
  · simp
  · simp [hs, Real.exp_log (div_pos h2' h3), mul_div_cancel₀, h3.ne']
  · simp [Real.exp_log (div_pos h2 h3), mul_div_cancel₀, h3.ne']
  · simp only [Bool.toNat_true, hs, Nat.cast_one, mul_one, Nat.sub_self, mul_zero,
      pow_one, pow_zero, Real.exp_add, Real.exp_log (div_pos h2 h3), Real.exp_log (div_pos h2' h3),
      Real.exp_log (div_pos (mul_pos h1 h3) (mul_pos h2 h2'))]
    field_simp

/-- The normalizing constant of Eq. (31): `1 / K` is the product over the dyads of
`1 / n_rs = 1 + exp θ_rs + exp θ_sr + exp (θ_rs + θ_sr + ρ_rs)`. -/
theorem sum_psbWeight (b : V → K) {ρ θ : K → K → ℝ} (hρ : ∀ r s, ρ r s = ρ s r) :
    ∑ y, psbWeight b ρ θ y = ∏ i, ∏ j with i < j, pairNormalizer (ρ (b i) (b j)) θ (b i) (b j) := by
  rw [sum_psbWeight_eq_sum_dyadWeight b hρ, External.HollandLeinhardt1981.sum_dyadWeight]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  rw [pairNormalizer, add_assoc (ρ (b i) (b j)), add_comm (ρ (b i) (b j))]

/-- **p. 121** (`holland1983:hl-family`). The single-relation pair-dependent stochastic blockmodel
is a special case of the exponential family of Holland and Leinhardt for directed graphs with
pair-level correlations, the one in which the parameters of a dyad depend on the blocks of its
nodes alone. -/
theorem psbProb_eq_dyadProb (b : V → K) {ρ θ : K → K → ℝ} (hρ : ∀ r s, ρ r s = ρ s r)
    (x : AdjArray V Bool) :
    psbProb b ρ θ x = External.HollandLeinhardt1981.dyadProb (fun i j ↦ ρ (b i) (b j))
      (fun i j ↦ θ (b i) (b j)) x.1 := by
  rw [psbProb, sum_psbWeight_eq_sum_dyadWeight b hρ, psbWeight_eq_dyadWeight b hρ,
    External.HollandLeinhardt1981.dyadProb, div_eq_mul_inv]

/-- **Equation (33)** (`holland1983:eq:33`). A stochastic blockmodel with block densities
`π_rs ∈ (0, 1)` is the special case of Eq. (31) with `ρ_rs = 0` and `θ_rs = log (π_rs / (1 - π_rs))`
(Eq. (32)). -/
theorem equation33 [IsProbabilityMeasure P] {π : K → K → ℝ} (hX : IsStochasticBlockmodel X b P)
    (hd : HasBlockDensities X b P π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = psbProb b (fun _ _ ↦ 0) (fun r s ↦ Real.log (π r s / (1 - π r s))) x ∧
      P.real {ω | X ω = x} =
        Real.exp (∑ r, ∑ s, Real.log (π r s / (1 - π r s)) * ties b x r s) *
          ∏ r, ∏ s, (1 - π r s) ^ numPairs b r s := by
  have key : ∀ x : AdjArray V Bool, P.real {ω | X ω = x} =
      Real.exp (∑ r, ∑ s, Real.log (π r s / (1 - π r s)) * ties b x r s) *
        ∏ r, ∏ s, (1 - π r s) ^ numPairs b r s := by
    intro x
    rw [equation8 hX hd, likelihood, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ ↦ ?_
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun s _ ↦ ?_
    have h0 : 0 < π r s := (hπ r s).1
    have h1 : 0 < 1 - π r s := sub_pos.2 (hπ r s).2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (ties_le_numPairs b x r s)
    rw [mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log (div_pos h0 h1), div_pow, hk,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
  refine ⟨prob_eq_mul_inv_sum hX.aemeasurable (C := ∏ r, ∏ s, (1 - π r s) ^ numPairs b r s)
    (fun x ↦ ?_) x, key x⟩
  rw [key, mul_comm, psbWeight]
  simp

end Fintype

/-- **Equation (32)** (`holland1983:eq:32`). For the pair probabilities `m_rs = π_rs π_sr`,
`a_rs = π_rs (1 - π_sr)`, `n_rs = (1 - π_rs) (1 - π_sr)` of a stochastic blockmodel, the parameters
of Eqs. (29) and (30) are `ρ_rs = 0` and `θ_rs = log (π_rs / (1 - π_rs))`. -/
theorem equation32 {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    Real.log (p * q * ((1 - p) * (1 - q)) / (p * (1 - q) * (q * (1 - p)))) = 0 ∧
      Real.log (p * (1 - q) / ((1 - p) * (1 - q))) = Real.log (p / (1 - p)) := by
  have h1 : 0 < p := hp.1
  have h2 : 0 < 1 - p := sub_pos.2 hp.2
  have h3 : 0 < q := hq.1
  have h4 : 0 < 1 - q := sub_pos.2 hq.2
  constructor
  · rw [show p * q * ((1 - p) * (1 - q)) = p * (1 - q) * (q * (1 - p)) by ring,
      div_self (by positivity), Real.log_one]
  · rw [mul_div_mul_right _ _ h4.ne']

/-- **p. 122** (`holland1983:rho-positive`). When `ρ_rs` is positive, and only then, a tie
`X_ij = 1`, `(i, j) ∈ B_r × B_s`, increases the likelihood of observing `X_ji = 1`. -/
theorem rho_pos_iff [IsProbabilityMeasure P] (hp : HasPairProbabilities X b P m a n)
    (hX : ∀ i j, AEMeasurable (fun ω ↦ (X ω).1 i j) P)
    (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) {i j : V} (hij : i ≠ j) :
    0 < Real.log (m (b i) (b j) * n (b i) (b j) / (a (b i) (b j) * a (b j) (b i))) ↔
      P.real {ω | (X ω).1 j i = true} <
        P[|{ω | (X ω).1 i j = true}].real {ω | (X ω).1 j i = true} := by
  have hm : ∀ i j : V, ∀ c, NullMeasurableSet {ω | (X ω).1 i j = c} P := fun i j c ↦
    (hX i j).nullMeasurableSet_preimage (measurableSet_singleton c)
  have hsum := sum_dyad_eq_one (hX i j) (hX j i)
  rw [hp.mutual_eq i j hij, hp.asymmetric_eq i j hij, hp.asymmetric_eq j i hij.symm,
    hp.null_eq i j hij] at hsum
  rw [External.HollandLeinhardt1981.rho_pos_iff (h0 _ _).1 (h0 _ _).2.1 (h0 _ _).2.1 (h0 _ _).2.2
    hsum]
  have split : ∀ i j : V, P.real {ω | (X ω).1 i j = true} =
      P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = true} +
        P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = false} := by
    intro i j
    rw [← measureReal_inter_add_sdiff₀ (s := {ω | (X ω).1 i j = true}) (hm j i true)]
    congr 2
    ext ω
    simp
  have h1 : P.real {ω | (X ω).1 i j = true} = m (b i) (b j) + a (b i) (b j) := by
    rw [split i j, hp.mutual_eq i j hij, hp.asymmetric_eq i j hij]
  have h2 : P.real {ω | (X ω).1 j i = true} = m (b i) (b j) + a (b j) (b i) := by
    rw [split j i, hp.asymmetric_eq j i hij.symm, ← hp.mutual_eq i j hij]
    simp only [and_comm]
  have h3 : P[|{ω | (X ω).1 i j = true}].real {ω | (X ω).1 j i = true} =
      m (b i) (b j) / (m (b i) (b j) + a (b i) (b j)) := by
    rw [Measure.real, ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' (hm i j true),
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← h1, ← hp.mutual_eq i j hij,
      div_eq_inv_mul, Set.inter_comm]
    rfl
  rw [h2, h3]

/-- **p. 122** (`holland1983:theta-density`). When `ρ_rs = 0`, the parameter `θ_rs` governs the
density of the pair-block `B_r × B_s`, which is `exp θ_rs / (1 + exp θ_rs)`. -/
theorem density_of_rho_eq_zero (θ : K → K → ℝ) (r s : K) :
    mutualProb 0 θ r s + asymProb 0 θ r s = Real.exp (θ r s) / (1 + Real.exp (θ r s)) := by
  rw [mutualProb, asymProb, pairNormalizer, add_zero, Real.exp_add]
  have h1 := Real.exp_pos (θ r s)
  have h2 := Real.exp_pos (θ s r)
  field_simp
  ring

end Holland1983
