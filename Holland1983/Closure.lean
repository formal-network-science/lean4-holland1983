module

public import Holland1983.Model
public import Mathlib.Probability.Independence.InfinitePi

/-! # Theorems 1 and 2: the stochastic multigraphs obtained from a blockmodel

A function of the patterns of ties of a stochastic blockmodel is a stochastic blockmodel with the
same blocks (Theorem 1, Corollaries 1 and 2), and so for the dyad vectors of a pair-dependent
stochastic blockmodel (Theorem 2, Corollaries 3–5). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory

variable {V K α β Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Bot α] [MeasurableSpace α]
  [Bot β] [MeasurableSpace β] {b : V → K} {m : ℕ}

/-- **Theorem 1** (`holland1983:thm:1`). If `X` is a stochastic blockmodel and `Y_ij = f(X_ij)` for
`i ≠ j`, then `Y` is a stochastic blockmodel with the same node partition. For the patterns of `m`
relations every `f` is measurable. -/
theorem theorem1 {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β} (hX : IsStochasticBlockmodel X b P)
    (f : α → β) (hf : Measurable f) (hY : ∀ ω i j, i ≠ j → (Y ω).1 i j = f ((X ω).1 i j)) :
    IsStochasticBlockmodel Y b P := by
  refine ⟨(hX.indep.comp (fun _ ↦ f) fun _ ↦ hf).congr fun e ↦
    ae_of_all _ fun ω ↦ (hY ω _ _ e.2).symm, fun i j i' j' h h' hi hj ↦ ?_⟩
  simp only [hY _ i j h, hY _ i' j' h']
  exact (hX.identDistrib i j i' j' h h' hi hj).comp hf

/-- **Corollary 1** (`holland1983:cor:1`). The multigraph of some of the relations of a stochastic
blockmodel, `R(k_1), …, R(k_r)`, is a stochastic blockmodel with the same node partition. -/
theorem corollary1 {r : ℕ} {X : Ω → AdjArray V (Fin m → Bool)}
    {Y : Ω → AdjArray V (Fin r → Bool)} (hX : IsStochasticBlockmodel X b P) (k : Fin r → Fin m)
    (hY : ∀ ω i j l, (Y ω).1 i j l = (X ω).1 i j (k l)) : IsStochasticBlockmodel Y b P := by
  exact theorem1 hX (fun z l ↦ z (k l)) .of_discrete fun ω i j _ ↦ funext (hY ω i j)

/-- **p. 114** (`holland1983:cor:1-single`). In particular, the adjacency matrix `X(k)` of a single
relation is a stochastic blockmodel. -/
theorem corollary1_single {X : Ω → AdjArray V (Fin m → Bool)} {Y : Ω → AdjArray V Bool}
    (hX : IsStochasticBlockmodel X b P) (k : Fin m) (hY : ∀ ω i j, (Y ω).1 i j = (X ω).1 i j k) :
    IsStochasticBlockmodel Y b P := by
  -- Corollary 1 with the one relation `R(k)`; the entry of a pattern of one relation is `z 0`
  have h := corollary1 hX (fun _ : Fin 1 ↦ k)
    (Y := fun ω ↦ ⟨fun i j _ ↦ (X ω).1 i j k, fun i ↦ funext fun _ ↦ congrFun ((X ω).2 i) k⟩)
    fun _ _ _ _ ↦ rfl
  exact theorem1 h (fun z ↦ z 0) .of_discrete fun ω i j _ ↦ hY ω i j

/-- **Corollary 2** (`holland1983:cor:2`). The aggregate of the relations of a stochastic
blockmodel, `Y_ij = 1` if `X_ij(k) = 1` for some `k` (Eq. (3)), is a stochastic blockmodel with the
same node partition. -/
theorem corollary2 {X : Ω → AdjArray V (Fin m → Bool)} {Y : Ω → AdjArray V Bool}
    (hX : IsStochasticBlockmodel X b P)
    (hY : ∀ ω i j, (Y ω).1 i j = decide (∃ k, (X ω).1 i j k = true)) :
    IsStochasticBlockmodel Y b P := by
  exact theorem1 hX (fun z ↦ decide (∃ k, z k = true)) .of_discrete fun ω i j _ ↦ hY ω i j

section PairDependent

variable [LinearOrder V]

/-- The ordered pairs of distinct nodes, as the dyads `i < j` together with an orientation. -/
private def orient (p : (_ : {e : V × V // e.1 < e.2}) × Bool) : {e : V × V // e.1 ≠ e.2} :=
  bif p.2 then ⟨p.1.1, p.1.2.ne⟩ else ⟨p.1.1.swap, p.1.2.ne'⟩

private theorem orient_bijective : Function.Bijective (orient (V := V)) := by
  constructor
  · rintro ⟨⟨⟨i, j⟩, h⟩, _ | _⟩ ⟨⟨⟨i', j'⟩, h'⟩, _ | _⟩ he <;>
      simp only [orient, Bool.cond_true, Bool.cond_false, Subtype.mk.injEq, Prod.swap_prod_mk,
        Prod.mk.injEq] at he <;> dsimp only at h h' <;> obtain ⟨rfl, rfl⟩ := he
    · rfl
    · exact absurd h h'.asymm
    · exact absurd h h'.asymm
    · rfl
  · rintro ⟨⟨i, j⟩, h⟩
    rcases lt_or_gt_of_ne h with h' | h'
    · exact ⟨⟨⟨(i, j), h'⟩, true⟩, rfl⟩
    · exact ⟨⟨⟨(j, i), h'⟩, false⟩, rfl⟩

omit [Bot α] in
/-- Two random variables, as a family indexed by `Bool`, are independent if and only if they are
independent as a pair. -/
private theorem iIndepFun_bool_iff [IsProbabilityMeasure P] {f : Bool → Ω → α} :
    iIndepFun f P ↔ IndepFun (f true) (f false) P := by
  refine ⟨fun h ↦ h.indepFun (by decide), fun h ↦ ?_⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  have h1 := h.measure_inter_preimage_eq_mul
  have h2 : ∀ S : Finset Bool, S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = {true, false} := by
    decide
  rcases h2 S with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [Finset.prod_pair (by decide), ← h1 _ _ (hs true (by simp)) (hs false (by simp))]
    congr 1
    ext ω
    simp [and_comm]

omit [Bot α] in
/-- Families of random variables that are independent altogether are independent as random
vectors. -/
private theorem iIndepFun_curry_bool {ι : Type*} {f : ι → Bool → Ω → α}
    (hf : ∀ i c, AEMeasurable (f i c) P)
    (h : iIndepFun (fun (p : (_ : ι) × Bool) ω ↦ f p.1 p.2 ω) P) :
    iIndepFun (fun i ω c ↦ f i c ω) P := by
  have := h.isProbabilityMeasure
  have h' : iIndepFun (fun (p : (_ : ι) × Bool) ↦ (hf p.1 p.2).mk _) P :=
    h.congr fun p ↦ (hf p.1 p.2).ae_eq_mk
  have hm : ∀ i c, Measurable ((hf i c).mk _) := fun i c ↦ (hf i c).measurable_mk
  suffices h1 : iIndepFun (fun i ω c ↦ (hf i c).mk _ ω) P by
    refine h1.congr fun i ↦ ?_
    have h2 := ae_all_iff.2 fun c ↦ (hf i c).ae_eq_mk
    filter_upwards [h2] with ω hω using funext fun c ↦ (hω c).symm
  have hcomp : (MeasurableEquiv.piCurry fun (_ : ι) (_ : Bool) ↦ α) ∘
      (fun ω (p : (_ : ι) × Bool) ↦ (hf p.1 p.2).mk _ ω) = fun ω i c ↦ (hf i c).mk _ ω := by
    ext; simp [Sigma.curry]
  have h3 : ∀ i, iIndepFun (fun c ↦ (hf i c).mk _) P := fun i ↦
    h'.precomp (g := fun c ↦ (⟨i, c⟩ : (_ : ι) × Bool)) fun c c' hc ↦ by simpa using hc
  have hp : ∀ i c, IsProbabilityMeasure (P.map ((hf i c).mk _)) := fun i c ↦
    (Measure.isProbabilityMeasure_map_iff (hm i c).aemeasurable).2 inferInstance
  have hpm : Measurable fun ω (p : (_ : ι) × Bool) ↦ (hf p.1 p.2).mk _ ω :=
    measurable_pi_iff.2 fun p ↦ hm p.1 p.2
  have hlaw : P.map (fun ω (p : (_ : ι) × Bool) ↦ (hf p.1 p.2).mk _ ω) =
      Measure.infinitePi fun p : (_ : ι) × Bool ↦ P.map ((hf p.1 p.2).mk _) :=
    h'.map_fun_eq_infinitePi_map₀ hpm.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ measurable_pi_iff.2 fun c ↦ hm i c, ← hcomp,
    ← Measure.map_map (MeasurableEquiv.measurable _) hpm, hlaw,
    Measure.infinitePi_map_piCurry fun i c ↦ P.map ((hf i c).mk _)]
  congr with i : 1
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (hm i)).1 (h3 i)]

/-- **p. 119** (`holland1983:sb-is-psb`). The stochastic blockmodel is the special case of the
pair-dependent stochastic blockmodel in which the dyad vectors `D_ij` are made up of two independent
random vectors `X_ij` and `X_ji`. -/
theorem sb_iff_psb {X : Ω → AdjArray V α} :
    IsStochasticBlockmodel X b P ↔ IsPairDependentBlockmodel X b P ∧
      ∀ i j, i < j → IndepFun (fun ω ↦ (X ω).1 i j) (fun ω ↦ (X ω).1 j i) P := by
  constructor
  · intro hX
    have hm := hX.aemeasurable_apply
    have := hX.indep.isProbabilityMeasure
    have hind : ∀ i j, i ≠ j → IndepFun (fun ω ↦ (X ω).1 i j) (fun ω ↦ (X ω).1 j i) P :=
      fun i j h ↦ hX.indep.indepFun (i := ⟨(i, j), h⟩) (j := ⟨(j, i), h.symm⟩)
        fun h' ↦ h (congrArg (fun e ↦ e.1.1) h')
    refine ⟨⟨?_, fun i j i' j' h h' hi hj ↦ ?_⟩, fun i j h ↦ hind i j h.ne⟩
    · have h1 := iIndepFun_curry_bool
        (f := fun (e : {e : V × V // e.1 < e.2}) c ω ↦
          (X ω).1 (orient ⟨e, c⟩).1.1 (orient ⟨e, c⟩).1.2) (fun e c ↦ hm _ _)
        (hX.indep.precomp orient_bijective.injective)
      exact h1.comp (fun _ g ↦ (g true, g false)) fun _ ↦ by fun_prop
    · exact (hX.identDistrib i j i' j' h h' hi hj).prodMk
        (hX.identDistrib j i j' i' h.symm h'.symm hj hi) (hind i j h) (hind i' j' h')
  · rintro ⟨hX, hind⟩
    have := hX.indep.isProbabilityMeasure
    have hid : ∀ i j i' j', i ≠ j → i' ≠ j' → b i = b i' → b j = b j' →
        IdentDistrib (fun ω ↦ (X ω).1 i j) (fun ω ↦ (X ω).1 i' j') P P := fun i j i' j' h h' hi hj ↦
      (hX.identDistrib i j i' j' h h' hi hj).comp measurable_fst
    have hm : ∀ i j, i ≠ j → AEMeasurable (fun ω ↦ (X ω).1 i j) P := fun i j h ↦
      (hid i j i j h h rfl rfl).aemeasurable_fst
    refine ⟨?_, hid⟩
    let f : {e : V × V // e.1 < e.2} → Bool → Ω → α := fun e c ω ↦
      (X ω).1 (orient ⟨e, c⟩).1.1 (orient ⟨e, c⟩).1.2
    have hf : ∀ e c, AEMeasurable (f e c) P := fun e c ↦ hm _ _ (orient ⟨e, c⟩).2
    refine (iIndepFun_precomp_of_bijective orient_bijective).1 ?_
    have h1 : iIndepFun (fun e ω c ↦ f e c ω) P := by
      refine (hX.indep.comp (fun _ (p : α × α) (c : Bool) ↦ bif c then p.1 else p.2) fun _ ↦
        measurable_pi_iff.2 fun c ↦ ?_).congr fun e ↦ ae_of_all _ fun ω ↦ funext fun c ↦ ?_
      · cases c
        · exact measurable_snd
        · exact measurable_fst
      · cases c <;> rfl
    have h2 : ∀ e, iIndepFun (f e) P := fun e ↦ iIndepFun_bool_iff.2 (hind _ _ e.2)
    have h3 : iIndepFun (fun (p : (_ : {e : V × V // e.1 < e.2}) × Bool) ω ↦
        (hf p.1 p.2).mk _ ω) P := by
      refine iIndepFun_uncurry (X := fun e c ↦ (hf e c).mk _) (fun e c ↦ (hf e c).measurable_mk)
        (h1.congr fun e ↦ ?_) fun e ↦ (h2 e).congr fun c ↦ (hf e c).ae_eq_mk
      filter_upwards [ae_all_iff.2 fun c ↦ (hf e c).ae_eq_mk] with ω hω using funext hω
    exact h3.congr fun p ↦ (hf p.1 p.2).ae_eq_mk.symm

/-- **Theorem 2** (`holland1983:thm:2`). If `X` is a pair-dependent stochastic blockmodel and
`(Y_ij, Y_ji) = f(X_ij, X_ji)` for all `i ≠ j`, then `Y` is a pair-dependent stochastic blockmodel
with the same node partition. For the patterns of `m` relations every `f` is measurable. -/
theorem theorem2 {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β}
    (hX : IsPairDependentBlockmodel X b P) (f : α × α → β × β) (hf : Measurable f)
    (hY : ∀ ω i j, i ≠ j → ((Y ω).1 i j, (Y ω).1 j i) = f ((X ω).1 i j, (X ω).1 j i)) :
    IsPairDependentBlockmodel Y b P := by
  refine ⟨(hX.indep.comp (fun _ ↦ f) fun _ ↦ hf).congr fun e ↦
    ae_of_all _ fun ω ↦ (hY ω _ _ e.2.ne).symm, fun i j i' j' h h' hi hj ↦ ?_⟩
  simp only [hY _ i j h, hY _ i' j' h']
  exact (hX.identDistrib i j i' j' h h' hi hj).comp hf

/-- **Corollary 3** (`holland1983:cor:3`). The multigraph of some of the relations of a
pair-dependent stochastic blockmodel is a pair-dependent stochastic blockmodel with the same node
partition. -/
theorem corollary3 {r : ℕ} {X : Ω → AdjArray V (Fin m → Bool)}
    {Y : Ω → AdjArray V (Fin r → Bool)} (hX : IsPairDependentBlockmodel X b P)
    (k : Fin r → Fin m) (hY : ∀ ω i j l, (Y ω).1 i j l = (X ω).1 i j (k l)) :
    IsPairDependentBlockmodel Y b P := by
  exact theorem2 hX (fun z ↦ (fun l ↦ z.1 (k l), fun l ↦ z.2 (k l))) .of_discrete
    fun ω i j _ ↦ Prod.ext (funext (hY ω i j)) (funext (hY ω j i))

/-- **Corollary 4** (`holland1983:cor:4`). The aggregate of the relations of a pair-dependent
stochastic blockmodel, Eq. (19), is a pair-dependent stochastic blockmodel with the same node
partition. -/
theorem corollary4 {X : Ω → AdjArray V (Fin m → Bool)} {Y : Ω → AdjArray V Bool}
    (hX : IsPairDependentBlockmodel X b P)
    (hY : ∀ ω i j, (Y ω).1 i j = decide (∃ k, (X ω).1 i j k = true)) :
    IsPairDependentBlockmodel Y b P := by
  exact theorem2 hX (fun z ↦ (decide (∃ k, z.1 k = true), decide (∃ k, z.2 k = true)))
    .of_discrete fun ω i j _ ↦ Prod.ext (hY ω i j) (hY ω j i)

/-- **Corollary 5** (`holland1983:cor:5`). The mutual, asymmetric and null multigraphs of a
pair-dependent stochastic blockmodel with one relation, `Y^(m)_ij = X_ij X_ji`,
`Y^(a)_ij = X_ij (1 - X_ji)` and `Y^(n)_ij = (1 - X_ij)(1 - X_ji)` for `i ≠ j` (Eqs. (20)–(22)),
form a pair-dependent stochastic blockmodel with the same node partition. -/
theorem corollary5 {X : Ω → AdjArray V Bool} {Y : Ω → AdjArray V (Fin 3 → Bool)}
    (hX : IsPairDependentBlockmodel X b P)
    (hm : ∀ ω i j, i ≠ j → (Y ω).1 i j 0 = ((X ω).1 i j && (X ω).1 j i))
    (ha : ∀ ω i j, i ≠ j → (Y ω).1 i j 1 = ((X ω).1 i j && !(X ω).1 j i))
    (hn : ∀ ω i j, i ≠ j → (Y ω).1 i j 2 = (!(X ω).1 i j && !(X ω).1 j i)) :
    IsPairDependentBlockmodel Y b P := by
  refine theorem2 hX (fun z ↦ (![z.1 && z.2, z.1 && !z.2, !z.1 && !z.2],
    ![z.2 && z.1, z.2 && !z.1, !z.2 && !z.1])) .of_discrete fun ω i j h ↦ ?_
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_) <;> fin_cases l
  · exact hm ω i j h
  · exact ha ω i j h
  · exact hn ω i j h
  · exact hm ω j i h.symm
  · exact ha ω j i h.symm
  · exact hn ω j i h.symm

end PairDependent

end Holland1983
