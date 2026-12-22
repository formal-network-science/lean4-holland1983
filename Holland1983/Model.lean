module

public import Holland1983.Defs
public import Holland1983.External.LorrainWhite1971.StructuralEquivalence

/-! # Section 2: stochastic blockmodels

The definition of a stochastic blockmodel, the stochastic equivalence of the nodes of a block, and
the pair-distributions, Eqs. (1) and (2). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset External.LorrainWhite1971

variable {V K α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section General

variable [Bot α] [MeasurableSpace α] {X : Ω → AdjArray V α} {b : V → K}

/-- The entries of an adjacency array are measurable functions of it. -/
theorem AdjArray.measurable_apply (i j : V) : Measurable fun x : AdjArray V α ↦ x.1 i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtypeVal)

/-- A map into the adjacency arrays is measurable when its entries off the diagonal are. -/
theorem AdjArray.measurable_of_apply {X : Ω → AdjArray V α}
    (h : ∀ i j, i ≠ j → Measurable fun ω ↦ (X ω).1 i j) : Measurable X := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_)
  by_cases hij : i = j
  · subst hij
    simp [(X _).2 i]
  · exact h i j hij

/-- The adjacency array with given entries off the diagonal. -/
noncomputable def AdjArray.ofEntries (f : {e : V × V // e.1 ≠ e.2} → α) : AdjArray V α :=
  open Classical in ⟨fun i j ↦ if h : i ≠ j then f ⟨(i, j), h⟩ else ⊥, fun i ↦ by simp⟩

omit [MeasurableSpace α] in
theorem AdjArray.ofEntries_apply (f : {e : V × V // e.1 ≠ e.2} → α) {i j : V} (h : i ≠ j) :
    (AdjArray.ofEntries f).1 i j = f ⟨(i, j), h⟩ := by
  simp [AdjArray.ofEntries, h]

omit [MeasurableSpace α] in
/-- An adjacency array is determined by its entries off the diagonal. -/
theorem AdjArray.ofEntries_entries (x : AdjArray V α) :
    AdjArray.ofEntries (fun e ↦ x.1 e.1.1 e.1.2) = x := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [AdjArray.ofEntries, x.2 i]
  · rw [AdjArray.ofEntries_apply _ h]

theorem AdjArray.measurable_ofEntries :
    Measurable (AdjArray.ofEntries : ({e : V × V // e.1 ≠ e.2} → α) → AdjArray V α) := by
  refine AdjArray.measurable_of_apply fun i j h ↦ ?_
  simp only [AdjArray.ofEntries_apply _ h]
  exact measurable_pi_apply _

/-- Measurable functions of a random element are independent if and only if they are independent
under its law. -/
theorem AdjArray.iIndepFun_map_iff {S ι : Type*} {κ : ι → Type*} [MeasurableSpace S]
    [∀ i, MeasurableSpace (κ i)] {X : Ω → S} (hX : AEMeasurable X P) {f : ∀ i, S → κ i}
    (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (P.map X) ↔ iIndepFun (fun i ω ↦ f i (X ω)) P := by
  simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
  refine forall_congr' fun S ↦ forall_congr' fun sets ↦ forall_congr' fun hs ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hX
    (Finset.measurableSet_biInter S fun i hi ↦ hf i (hs i hi)),
    Finset.prod_congr rfl fun i hi ↦ Measure.map_apply_of_aemeasurable hX (hf i (hs i hi))]
  simp only [Set.preimage_iInter]
  rfl

/-- Measurable functions of a random element are identically distributed if and only if they are
under its law. -/
theorem AdjArray.identDistrib_map_iff {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {X : Ω → S} (hX : AEMeasurable X P) {f g : S → T} (hf : Measurable f) (hg : Measurable g) :
    IdentDistrib f g (P.map X) (P.map X) ↔
      IdentDistrib (fun ω ↦ f (X ω)) (fun ω ↦ g (X ω)) P P := by
  have h1 : (P.map X).map f = P.map (fun ω ↦ f (X ω)) :=
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hX
  have h2 : (P.map X).map g = P.map (fun ω ↦ g (X ω)) :=
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX
  exact ⟨fun h ↦ ⟨hf.comp_aemeasurable hX, hg.comp_aemeasurable hX, by rw [← h1, ← h2, h.map_eq]⟩,
    fun h ↦ ⟨hf.aemeasurable, hg.aemeasurable, by rw [h1, h2, h.map_eq]⟩⟩

/-- The law of a random adjacency array with independent entries off the diagonal is determined by
the laws of these entries. -/
theorem AdjArray.map_eq_of_entries [Countable V] {X Y : Ω → AdjArray V α}
    (hX : iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) ω ↦ (X ω).1 e.1.1 e.1.2) P)
    (hY : iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) ω ↦ (Y ω).1 e.1.1 e.1.2) P)
    (h : ∀ i j, i ≠ j → IdentDistrib (fun ω ↦ (X ω).1 i j) (fun ω ↦ (Y ω).1 i j) P P) :
    P.map X = P.map Y := by
  have h1 := ((IdentDistrib.pi (fun e : {e : V × V // e.1 ≠ e.2} ↦ h _ _ e.2) hX hY).comp
    AdjArray.measurable_ofEntries).map_eq
  simpa only [Function.comp_def, AdjArray.ofEntries_entries] using h1

/-- The entries of a stochastic blockmodel are measurable, those of the diagonal included. -/
theorem IsStochasticBlockmodel.aemeasurable_apply (hX : IsStochasticBlockmodel X b P) (i j : V) :
    AEMeasurable (fun ω ↦ (X ω).1 i j) P := by
  by_cases h : i = j
  · subst h
    simp [(X _).2 i]
  · exact (hX.identDistrib i j i j h h rfl rfl).aemeasurable_fst

/-- A stochastic blockmodel is a random adjacency array. -/
theorem IsStochasticBlockmodel.aemeasurable [Countable V] (hX : IsStochasticBlockmodel X b P) :
    AEMeasurable X P := by
  have h : AEMeasurable (fun ω (e : {e : V × V // e.1 ≠ e.2}) ↦ (X ω).1 e.1.1 e.1.2) P :=
    aemeasurable_pi_iff.2 fun e ↦ hX.aemeasurable_apply _ _
  simpa only [Function.comp_def, AdjArray.ofEntries_entries] using
    AdjArray.measurable_ofEntries.comp_aemeasurable h

/-- To be a stochastic blockmodel is a property of the probability distribution of `X`, the
stochastic multigraph `p(x) = Pr(X = x)` (`holland1983:sb-of-law`). -/
theorem isStochasticBlockmodel_iff_map (hX : AEMeasurable X P) :
    IsStochasticBlockmodel X b P ↔ IsStochasticBlockmodel id b (P.map X) := by
  have hm := AdjArray.measurable_apply (V := V) (α := α)
  have h1 := AdjArray.iIndepFun_map_iff hX
    (f := fun (e : {e : V × V // e.1 ≠ e.2}) (x : AdjArray V α) ↦ x.1 e.1.1 e.1.2) fun e ↦ hm _ _
  have h2 := fun i j i' j' ↦ AdjArray.identDistrib_map_iff hX (hm i j) (hm i' j')
  exact ⟨fun h ↦ ⟨h1.2 h.indep, fun i j i' j' hij hij' hi hj ↦
      (h2 i j i' j').2 (h.identDistrib i j i' j' hij hij' hi hj)⟩,
    fun h ↦ ⟨h1.1 h.indep, fun i j i' j' hij hij' hi hj ↦
      (h2 i j i' j').1 (h.identDistrib i j i' j' hij hij' hi hj)⟩⟩

/-- For all pair-distributions there is a stochastic blockmodel that has them
(`holland1983:sb-exists`). -/
theorem exists_isStochasticBlockmodel [Fintype V] (b : V → K) (p : K → K → Measure α)
    [∀ r s, IsProbabilityMeasure (p r s)] :
    ∃ μ : Measure (AdjArray V α), IsProbabilityMeasure μ ∧ IsStochasticBlockmodel id b μ ∧
      ∀ i j, i ≠ j → μ.map (fun x ↦ x.1 i j) = p (b i) (b j) := by
  classical
  let ν : Measure ({e : V × V // e.1 ≠ e.2} → α) := Measure.pi fun e ↦ p (b e.1.1) (b e.1.2)
  have hν : ∀ e, ν.map (fun f ↦ f e) = p (b e.1.1) (b e.1.2) := fun e ↦
    (measurePreserving_eval (fun e : {e : V × V // e.1 ≠ e.2} ↦ p (b e.1.1) (b e.1.2)) e).map_eq
  have hm := (AdjArray.measurable_ofEntries (V := V) (α := α)).aemeasurable (μ := ν)
  have hid : ∀ i j (h : i ≠ j), (fun f : {e : V × V // e.1 ≠ e.2} → α ↦
      (AdjArray.ofEntries f).1 i j) = fun f ↦ f ⟨(i, j), h⟩ := fun i j h ↦
    funext fun f ↦ AdjArray.ofEntries_apply f h
  refine ⟨ν.map AdjArray.ofEntries, (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance,
    (isStochasticBlockmodel_iff_map hm).1 ⟨?_, ?_⟩, ?_⟩
  · have := iIndepFun_pi (μ := fun e : {e : V × V // e.1 ≠ e.2} ↦ p (b e.1.1) (b e.1.2))
      (X := fun _ a ↦ a) fun _ ↦ aemeasurable_id
    exact this.congr fun e ↦ ae_of_all _ fun f ↦ (AdjArray.ofEntries_apply f e.2).symm
  · intro i j i' j' h h' hi hj
    rw [hid i j h, hid i' j' h']
    refine ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable, ?_⟩
    rw [hν, hν, hi, hj]
  · intro i j h
    rw [Measure.map_map (AdjArray.measurable_apply i j) AdjArray.measurable_ofEntries,
      Function.comp_def, hid i j h, hν]

/-- The law of a stochastic blockmodel does not change when its entries off the diagonal are
permuted within the pair-blocks. -/
theorem IsStochasticBlockmodel.map_permute [Countable V] {Y : Ω → AdjArray V α}
    (hX : IsStochasticBlockmodel X b P) (τ : V × V → V × V) (hτ : Function.Injective τ)
    (hne : ∀ e, e.1 ≠ e.2 → (τ e).1 ≠ (τ e).2)
    (hb : ∀ e, e.1 ≠ e.2 → b (τ e).1 = b e.1 ∧ b (τ e).2 = b e.2)
    (hY : ∀ ω i j, i ≠ j → (Y ω).1 i j = (X ω).1 (τ (i, j)).1 (τ (i, j)).2) :
    P.map Y = P.map X := by
  refine AdjArray.map_eq_of_entries ?_ hX.indep fun i j h ↦ ?_
  · have h1 := hX.indep.precomp (g := fun e : {e : V × V // e.1 ≠ e.2} ↦
      (⟨τ e.1, hne _ e.2⟩ : {e : V × V // e.1 ≠ e.2}))
      fun e e' h ↦ Subtype.ext (hτ (congrArg Subtype.val h))
    exact h1.congr fun e ↦ ae_of_all _ fun ω ↦ (hY ω _ _ e.2).symm
  · simp only [hY _ i j h]
    exact hX.identDistrib _ _ _ _ (hne _ h) h (hb _ h).1 (hb _ h).2

/-- The law of a stochastic blockmodel does not change when the nodes are permuted within their
blocks. -/
theorem IsStochasticBlockmodel.map_relabel [Finite V] (hX : IsStochasticBlockmodel X b P)
    (σ : Equiv.Perm V) (hσ : ∀ i, b (σ i) = b i) :
    P.map (fun ω ↦ relabel σ (X ω)) = P.map X := by
  refine hX.map_permute (fun e ↦ (σ e.1, σ e.2)) (fun e e' h ↦ ?_)
    (fun e he h ↦ he (σ.injective h)) (fun e _ ↦ ⟨hσ _, hσ _⟩) fun ω i j _ ↦ rfl
  simpa [Prod.ext_iff] using h

/-- Interchanging the nodes of an adjacency array is measurable. -/
theorem AdjArray.measurable_relabel (σ : Equiv.Perm V) :
    Measurable (relabel σ : AdjArray V α → AdjArray V α) :=
  AdjArray.measurable_of_apply fun _ _ _ ↦ AdjArray.measurable_apply _ _

/-- Nodes whose interchange preserves the law of `X` are stochastically equivalent. -/
theorem AdjArray.stochasticallyEquivalent_of_map_eq [DecidableEq V] (hX : AEMeasurable X P)
    {i i' : V} (h : P.map (fun ω ↦ relabel (Equiv.swap i i') (X ω)) = P.map X) :
    StochasticallyEquivalent X P i i' := by
  intro E hE
  have h1 := Measure.map_apply_of_aemeasurable
    ((AdjArray.measurable_relabel (Equiv.swap i i')).comp_aemeasurable hX) hE
  have h2 := Measure.map_apply_of_aemeasurable hX hE
  exact h1.symm.trans ((congrArg (fun μ : Measure (AdjArray V α) ↦ μ E) h).trans h2)

/-- **p. 112** (`holland1983:sb-equivalent`). Nodes in the same block of a stochastic blockmodel are
stochastically equivalent. -/
theorem sb_equivalent [Finite V] [DecidableEq V] (hX : IsStochasticBlockmodel X b P) {i i' : V}
    (h : b i = b i') : StochasticallyEquivalent X P i i' := by
  refine AdjArray.stochasticallyEquivalent_of_map_eq hX.aemeasurable (hX.map_relabel _ fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | h1
  · rw [Equiv.swap_apply_left, h]
  rcases eq_or_ne j i' with rfl | h2
  · rw [Equiv.swap_apply_right, h]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **p. 112** (`holland1983:sb-same-pattern`). In a stochastic blockmodel, the likelihood of any
given pattern of ties with node `j` is the same for all the nodes `i ≠ j` of a block. -/
theorem sb_same_pattern (hX : IsStochasticBlockmodel X b P) {i i' j : V} (hi : i ≠ j) (hi' : i' ≠ j)
    (h : b i = b i') :
    IdentDistrib (fun ω ↦ ((X ω).1 i j, (X ω).1 j i))
      (fun ω ↦ ((X ω).1 i' j, (X ω).1 j i')) P P := by
  have := hX.indep.isProbabilityMeasure
  have hind : ∀ a, a ≠ j → IndepFun (fun ω ↦ (X ω).1 a j) (fun ω ↦ (X ω).1 j a) P := fun a ha ↦
    hX.indep.indepFun (i := ⟨(a, j), ha⟩) (j := ⟨(j, a), ha.symm⟩)
      fun h ↦ ha (congrArg (fun e ↦ e.1.1) h)
  exact (hX.identDistrib i j i' j hi hi' h rfl).prodMk
    (hX.identDistrib j i j i' hi.symm hi'.symm rfl h) (hind i hi) (hind i' hi')

/-- The array with the entries `x_ij` and `x_i'j` interchanged. -/
def interchangeRows [DecidableEq V] {i i' j : V} (hi : i ≠ j) (hi' : i' ≠ j) (x : AdjArray V α) :
    AdjArray V α :=
  ⟨fun a c ↦ if c = j then x.1 (Equiv.swap i i' a) c else x.1 a c, fun a ↦ by
    dsimp only
    split_ifs with h
    · subst h; rw [Equiv.swap_apply_of_ne_of_ne hi.symm hi'.symm]; exact x.2 a
    · exact x.2 a⟩

/-- The array with the entries `x_ji` and `x_ji'` interchanged. -/
def interchangeColumns [DecidableEq V] {i i' j : V} (hi : i ≠ j) (hi' : i' ≠ j)
    (x : AdjArray V α) : AdjArray V α :=
  ⟨fun a c ↦ if a = j then x.1 a (Equiv.swap i i' c) else x.1 a c, fun a ↦ by
    dsimp only
    split_ifs with h
    · subst h; rw [Equiv.swap_apply_of_ne_of_ne hi.symm hi'.symm]; exact x.2 a
    · exact x.2 a⟩

/-- **p. 112** (`holland1983:sb-interchange`). If `i` and `i'`, different from `j`, are in one block
of a stochastic blockmodel, any probability statement about `X` can be modified by interchanging
`X_ij` and `X_i'j`, or `X_ji` and `X_ji'`, without changing its probability. -/
theorem sb_interchange [Finite V] [DecidableEq V] (hX : IsStochasticBlockmodel X b P) {i i' j : V}
    (hi : i ≠ j) (hi' : i' ≠ j) (h : b i = b i') (E : Set (AdjArray V α)) (hE : MeasurableSet E) :
    P {ω | interchangeRows hi hi' (X ω) ∈ E} = P {ω | X ω ∈ E} ∧
      P {ω | interchangeColumns hi hi' (X ω) ∈ E} = P {ω | X ω ∈ E} := by
  have hswap : ∀ a, b (Equiv.swap i i' a) = b a := fun a ↦ by
    rcases eq_or_ne a i with rfl | h1
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne a i' with rfl | h2
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hj : ∀ a, a ≠ j → Equiv.swap i i' a ≠ j := fun a ha h' ↦ ha <| by
    rw [← Equiv.swap_apply_self i i' a, h', Equiv.swap_apply_of_ne_of_ne hi.symm hi'.symm]
  have key : ∀ g : AdjArray V α → AdjArray V α, Measurable g →
      P.map (fun ω ↦ g (X ω)) = P.map X → P {ω | g (X ω) ∈ E} = P {ω | X ω ∈ E} := by
    intro g hg h
    have h1 := Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hX.aemeasurable) hE
    have h2 := Measure.map_apply_of_aemeasurable hX.aemeasurable hE
    exact h1.symm.trans ((congrArg (fun μ : Measure (AdjArray V α) ↦ μ E) h).trans h2)
  constructor
  · refine key (interchangeRows hi hi') (AdjArray.measurable_of_apply fun a c _ ↦ ?_)
      (hX.map_permute (fun e ↦ (if e.2 = j then Equiv.swap i i' e.1 else e.1, e.2)) ?_ ?_ ?_ ?_)
    · simp only [interchangeRows]
      split_ifs
      · exact AdjArray.measurable_apply _ _
      · exact AdjArray.measurable_apply _ _
    · rintro ⟨a, c⟩ ⟨a', c'⟩ h'
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨h1, rfl⟩ := h'
      split_ifs at h1
      · exact ⟨(Equiv.swap i i').injective h1, rfl⟩
      · exact ⟨h1, rfl⟩
    · rintro ⟨a, c⟩ hac
      dsimp only at hac ⊢
      split_ifs with hc
      · subst hc; exact hj a hac
      · exact hac
    · rintro ⟨a, c⟩ _
      dsimp only
      split_ifs
      · exact ⟨hswap a, rfl⟩
      · exact ⟨rfl, rfl⟩
    · intro ω a c _
      simp only [interchangeRows]
      split_ifs <;> rfl
  · refine key (interchangeColumns hi hi') (AdjArray.measurable_of_apply fun a c _ ↦ ?_)
      (hX.map_permute (fun e ↦ (e.1, if e.1 = j then Equiv.swap i i' e.2 else e.2)) ?_ ?_ ?_ ?_)
    · simp only [interchangeColumns]
      split_ifs
      · exact AdjArray.measurable_apply _ _
      · exact AdjArray.measurable_apply _ _
    · rintro ⟨a, c⟩ ⟨a', c'⟩ h'
      simp only [Prod.mk.injEq] at h' ⊢
      obtain ⟨rfl, h1⟩ := h'
      split_ifs at h1
      · exact ⟨rfl, (Equiv.swap i i').injective h1⟩
      · exact ⟨rfl, h1⟩
    · rintro ⟨a, c⟩ hac
      dsimp only at hac ⊢
      split_ifs with hc
      · subst hc; exact (hj c hac.symm).symm
      · exact hac
    · rintro ⟨a, c⟩ _
      dsimp only
      split_ifs
      · exact ⟨rfl, hswap c⟩
      · exact ⟨rfl, rfl⟩
    · intro ω a c _
      simp only [interchangeColumns]
      split_ifs <;> rfl

/-- **p. 112** (`holland1983:structural-stochastic`). Structurally equivalent nodes are
stochastically equivalent. -/
theorem structural_stochastic [DecidableEq V] {i i' : V}
    (h : ∀ᵐ ω ∂P, StructurallyEquivalent (X ω).1 i i') : StochasticallyEquivalent X P i i' := by
  intro E _
  refine measure_congr ?_
  filter_upwards [h] with ω hω
  have h1 : ∀ a c, (X ω).1 (Equiv.swap i i' a) c = (X ω).1 a c := fun a c ↦ by
    rcases eq_or_ne a i with rfl | h1
    · rw [Equiv.swap_apply_left, (hω c).1]
    rcases eq_or_ne a i' with rfl | h2
    · rw [Equiv.swap_apply_right, (hω c).1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h2 : ∀ a c, (X ω).1 a (Equiv.swap i i' c) = (X ω).1 a c := fun a c ↦ by
    rcases eq_or_ne c i with rfl | h1
    · rw [Equiv.swap_apply_left, (hω a).2]
    rcases eq_or_ne c i' with rfl | h2
    · rw [Equiv.swap_apply_right, (hω a).2]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h3 : relabel (Equiv.swap i i') (X ω) = X ω :=
    Subtype.ext (funext fun a ↦ funext fun c ↦ (h1 _ _).trans (h2 _ _))
  exact Iff.of_eq (congrArg (· ∈ E) h3)

/-- **p. 113** (`holland1983:homogeneity`). Internal homogeneity: the patterns `X_ij` of a
pair-block, `i ∈ B_r`, `j ∈ B_s`, `i ≠ j`, are independent and identically distributed. -/
theorem homogeneity (hX : IsStochasticBlockmodel X b P) (r s : K) :
    iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s}) ω ↦
        (X ω).1 e.1.1 e.1.2) P ∧
      ∀ e e' : {e : V × V // e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s},
        IdentDistrib (fun ω ↦ (X ω).1 e.1.1 e.1.2) (fun ω ↦ (X ω).1 e'.1.1 e'.1.2) P P := by
  refine ⟨hX.indep.precomp (g := fun e : {e : V × V // e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s} ↦
    (⟨e.1, e.2.1⟩ : {e : V × V // e.1 ≠ e.2}))
      fun e e' h ↦ Subtype.ext (congrArg (fun e ↦ e.1) h), fun e e' ↦ ?_⟩
  exact hX.identDistrib _ _ _ _ e.2.1 e'.2.1 (e.2.2.1.trans e'.2.2.1.symm)
    (e.2.2.2.trans e'.2.2.2.symm)

/-- **Equation (1)** (`holland1983:eq:1`). The pair-distribution of a stochastic blockmodel: the
probability that `X_ij = z` depends on the blocks of `i ≠ j` alone. -/
theorem equation1 [MeasurableSingletonClass α] (hX : IsStochasticBlockmodel X b P) :
    ∃ p : K → K → α → ℝ, ∀ i j, i ≠ j → ∀ z, P.real {ω | (X ω).1 i j = z} = p (b i) (b j) z := by
  classical
  refine ⟨fun r s z ↦ if h : ∃ e : V × V, e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s then
    P.real {ω | (X ω).1 h.choose.1 h.choose.2 = z} else 0, fun i j hij z ↦ ?_⟩
  have h : ∃ e : V × V, e.1 ≠ e.2 ∧ b e.1 = b i ∧ b e.2 = b j := ⟨(i, j), hij, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact congrArg ENNReal.toReal ((hX.identDistrib i j _ _ hij h.choose_spec.1
    h.choose_spec.2.1.symm h.choose_spec.2.2.symm).measure_mem_eq (measurableSet_singleton z))

/-- **p. 113** (`holland1983:deterministic`). A deterministic blockmodel, whose pattern from `i` to
`j ≠ i` is a function of their blocks, is the special case of the stochastic blockmodel in which all
the `p_rs(z)` are 0 or 1. -/
theorem deterministic [Finite V] [Finite α] [MeasurableSingletonClass α] [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) :
    (IsStochasticBlockmodel X b P ∧
        ∀ i j, i ≠ j → ∀ z, P.real {ω | (X ω).1 i j = z} = 0 ∨ P.real {ω | (X ω).1 i j = z} = 1) ↔
      ∃ p : K → K → α, ∀ᵐ ω ∂P, ∀ i j, i ≠ j → (X ω).1 i j = p (b i) (b j) := by
  classical
  have hm : ∀ i j, AEMeasurable (fun ω ↦ (X ω).1 i j) P := fun i j ↦
    (AdjArray.measurable_apply i j).comp_aemeasurable hX
  constructor
  · rintro ⟨h, h01⟩
    obtain ⟨q, hq⟩ := equation1 h
    refine ⟨fun r s ↦ if hz : ∃ z, q r s z = 1 then hz.choose else ⊥, ?_⟩
    simp only [ae_all_iff]
    intro i j hij
    have hz : ∃ z, q (b i) (b j) z = 1 := by
      by_contra hcon
      push Not at hcon
      have h0 : ∀ z, (P.map fun ω ↦ (X ω).1 i j).real {z} = 0 := fun z ↦ by
        rw [map_measureReal_apply_of_aemeasurable (hm i j) (measurableSet_singleton z)]
        exact (h01 i j hij z).resolve_right fun h1 ↦ hcon z ((hq i j hij z).symm.trans h1)
      have := (Measure.isProbabilityMeasure_map_iff (hm i j)).2 ‹_›
      have := Fintype.ofFinite α
      have h1 := sum_measureReal_singleton (μ := P.map fun ω ↦ (X ω).1 i j) (Finset.univ)
      rw [Finset.sum_eq_zero fun z _ ↦ h0 z] at h1
      simp at h1
    rw [dite_eq_left hz]
    have h1 := (hq i j hij hz.choose).trans hz.choose_spec
    have h2 : NullMeasurableSet {ω | (X ω).1 i j = hz.choose} P :=
      (hm i j).nullMeasurableSet_preimage (measurableSet_singleton _)
    refine (mem_ae_iff_prob_eq_one₀ h2).2 ?_
    rwa [Measure.real, ENNReal.toReal_eq_one_iff] at h1
  · rintro ⟨p, hp⟩
    have hp' : ∀ i j, i ≠ j → (fun ω ↦ (X ω).1 i j) =ᵐ[P] fun _ ↦ p (b i) (b j) := fun i j hij ↦ by
      filter_upwards [hp] with ω hω using hω i j hij
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine iIndepFun.congr (fun e ↦ (hp' _ _ e.2).symm) ?_
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets _
      by_cases hS : ∀ e ∈ S, p (b e.1.1) (b e.1.2) ∈ sets e
      · rw [Finset.prod_eq_one fun e he ↦ by simp [hS e he]]
        rw [Set.iInter₂_congr (t := fun _ _ ↦ Set.univ) fun e he ↦ by
          simp [hS e he]]
        simp
      · push Not at hS
        obtain ⟨e, he, h0⟩ := hS
        rw [Finset.prod_eq_zero he (by simp [h0])]
        refine measure_mono_null (Set.iInter₂_subset e he) (by simp [h0])
    · intro i j i' j' hij hij' hi hj
      have h1 := IdentDistrib.of_ae_eq (hm i j) (hp' i j hij)
      have h2 := IdentDistrib.of_ae_eq (hm i' j') (hp' i' j' hij')
      rw [hi, hj] at h1
      exact h1.trans h2.symm
    · intro i j hij z
      have h1 : P.real {ω | (X ω).1 i j = z} = P.real {_ω | p (b i) (b j) = z} :=
        measureReal_congr (by
          filter_upwards [hp' i j hij] with ω hω
          exact Iff.of_eq (congrArg (· = z) hω))
      rw [h1]
      by_cases hz : p (b i) (b j) = z <;> simp [hz]

end General

/-- **p. 112** (`holland1983:stochastic-not-structural`). Stochastically equivalent nodes need not
be structurally equivalent: in some random adjacency matrix two stochastically equivalent nodes
almost surely differ in their ties to a third node. -/
theorem stochastic_not_structural :
    ∃ (μ : Measure (AdjArray (Fin 3) Bool)), IsProbabilityMeasure μ ∧
      StochasticallyEquivalent id μ 0 1 ∧ ∀ᵐ x ∂μ, x.1 0 2 ≠ x.1 1 2 := by
  let x : Bool → AdjArray (Fin 3) Bool := fun c ↦
    ⟨fun i j ↦ bif c then decide (i = 0 ∧ j = 2) else decide (i = 1 ∧ j = 2), by
      cases c <;> decide⟩
  have hx : ∀ c, relabel (Equiv.swap 0 1) (x c) = x !c := by
    intro c
    refine Subtype.ext ?_
    cases c <;> decide
  refine ⟨(2⁻¹ : ENNReal) • (Measure.dirac (x true) + Measure.dirac (x false)), ⟨?_⟩, ?_, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · intro E hE
    have h1 : ∀ c, Measure.dirac (x c) {y | relabel (Equiv.swap 0 1) (id y) ∈ E} =
        Measure.dirac (x !c) {y | id y ∈ E} := by
      intro c
      have h2 := Measure.dirac_apply' (x c) (AdjArray.measurable_relabel (Equiv.swap 0 1) hE)
      have h3 := Measure.dirac_apply' (x !c) hE
      refine h2.trans (Eq.trans ?_ h3.symm)
      rw [← hx c]
      rfl
    simp only [smul_apply, add_apply, h1, Bool.not_true, Bool.not_false]
    rw [add_comm]
  · refine Measure.ae_smul_measure (ae_add_measure_iff.2 ?_) _
    constructor <;> rw [ae_dirac_iff (Set.toFinite _).measurableSet] <;> simp [x]

/-- **p. 112** (`holland1983:requirement2`). Requirement (2) of Definition 3 alone does not make the
nodes of a block stochastically equivalent: the independence of requirement (1) is needed. -/
theorem requirement2_not_sufficient :
    ∃ (μ : Measure (AdjArray (Fin 3) Bool)), IsProbabilityMeasure μ ∧
      (∀ i j i' j', i ≠ j → i' ≠ j' →
        IdentDistrib (fun x : AdjArray (Fin 3) Bool ↦ x.1 i j) (fun x ↦ x.1 i' j') μ μ) ∧
      ¬ StochasticallyEquivalent id μ 0 1 := by
  let x : Bool → AdjArray (Fin 3) Bool := fun c ↦
    ⟨fun i j ↦ decide (i ≠ j) && (c ^^ decide (i < j)), by cases c <;> decide⟩
  have hx : ∀ c, relabel (Equiv.swap 0 1) (x c) ≠ x false := by
    intro c h
    have h1 := congrArg (fun y ↦ (y.1 0 1, y.1 0 2)) h
    revert h1
    cases c <;> decide
  refine ⟨(2⁻¹ : ENNReal) • (Measure.dirac (x true) + Measure.dirac (x false)), ⟨?_⟩, ?_, ?_⟩
  · simp [ENNReal.inv_two_add_inv_two]
  · have h1 : ∀ i j, i ≠ j → ((2⁻¹ : ENNReal) • (Measure.dirac (x true) +
        Measure.dirac (x false))).map (fun y ↦ y.1 i j) =
        (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false) := by
      intro i j hij
      have hm := AdjArray.measurable_apply (α := Bool) i j
      rw [Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
        Measure.map_dirac' hm, Measure.map_dirac' hm]
      by_cases h : i < j
      · simp [x, hij, h, add_comm]
      · simp [x, hij, h]
    intro i j i' j' h h'
    exact ⟨(AdjArray.measurable_apply _ _).aemeasurable,
      (AdjArray.measurable_apply _ _).aemeasurable, by rw [h1 i j h, h1 i' j' h']⟩
  · intro h
    have h1 := h {x false} (Set.toFinite _).measurableSet
    simp [hx] at h1
    exact absurd h1.symm (by simp)

/-- **Equation (2)** (`holland1983:eq:2`). The marginal pair-distribution of the relation `k`. -/
theorem equation2 {m : ℕ} {X : Ω → AdjArray V (Fin m → Bool)} {b : V → K}
    [IsFiniteMeasure P] (hX : IsStochasticBlockmodel X b P) (i j : V) (k : Fin m) (z : Bool) :
    P.real {ω | (X ω).1 i j k = z} =
      ∑ y : Fin m → Bool with y k = z, P.real {ω | (X ω).1 i j = y} := by
  have hm := hX.aemeasurable_apply i j
  have h1 := sum_measureReal_singleton (μ := P.map fun ω ↦ (X ω).1 i j)
    ({y : Fin m → Bool | y k = z} : Finset (Fin m → Bool))
  have h2 : ∀ y, (P.map fun ω ↦ (X ω).1 i j).real {y} = P.real {ω | (X ω).1 i j = y} := fun y ↦
    map_measureReal_apply_of_aemeasurable hm (measurableSet_singleton y)
  simp only [h2] at h1
  rw [h1, map_measureReal_apply_of_aemeasurable hm (Set.toFinite _).measurableSet]
  congr 1
  ext ω
  simp

end Holland1983
