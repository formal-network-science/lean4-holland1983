module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance

/-! # Sums of independent Bernoulli variables

The number of successes among independent trials with the same probability of success is binomial,
and the mean and the variance of the number of successes for arbitrary probabilities. Families of
disjoint groups of independent variables are independent. -/

@[expose] public section

namespace BernoulliSum

open MeasureTheory ProbabilityTheory Finset

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent variables that are divided into groups, the fibres of `g`, are independent from
group to group. -/
theorem iIndepFun_fiberwise [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Y : ∀ i, Ω → β i} (h : iIndepFun Y P) (hY : ∀ i, AEMeasurable (Y i) P) (g : ι → κ) :
    iIndepFun (fun (k : κ) ω (i : {i // g i = k}) ↦ Y i ω) P := by
  have := h.isProbabilityMeasure
  let σ := Equiv.sigmaFiberEquiv g
  have h1 : iIndepFun (fun (p : (k : κ) × {i // g i = k}) ω ↦ Y p.2 ω) P :=
    h.precomp (g := fun p : (k : κ) × {i // g i = k} ↦ (p.2 : ι)) σ.injective
  have : Countable ((k : κ) × {i // g i = k}) := σ.countable_iff.2 inferInstance
  have h2 : AEMeasurable (fun ω (p : (k : κ) × {i // g i = k}) ↦ Y p.2 ω) P :=
    aemeasurable_pi_iff.2 fun p ↦ hY _
  have h3 := (MeasurableEquiv.piCurry fun (k : κ) (i : {i // g i = k}) ↦ β i).measurable
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map₀ (h3.comp_aemeasurable h2)).2 ?_
  have h4 := Measure.infinitePi_map_piCurry fun (k : κ) (i : {i // g i = k}) ↦ P.map (Y i)
  rw [← h1.map_fun_eq_infinitePi_map₀ h2, AEMeasurable.map_map_of_aemeasurable h3.aemeasurable h2]
    at h4
  refine h4.trans ?_
  congr 1
  funext k
  exact ((h.precomp Subtype.val_injective).map_fun_eq_infinitePi_map₀' fun i ↦ hY _).symm

/-- Functions of disjoint groups of independent variables, the fibres of `g`, are independent. -/
theorem iIndepFun_fiberwise_comp [Countable ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {γ : κ → Type*} [∀ k, MeasurableSpace (γ k)] {Y : ∀ i, Ω → β i} (h : iIndepFun Y P)
    (hY : ∀ i, AEMeasurable (Y i) P) (g : ι → κ) (φ : ∀ k, (∀ i : {i // g i = k}, β i) → γ k)
    (hφ : ∀ k, Measurable (φ k)) :
    iIndepFun (fun (k : κ) ω ↦ φ k fun i ↦ Y i ω) P :=
  (iIndepFun_fiberwise h hY g).comp φ hφ

private theorem nullMeasurableSet_eq_true {Z : Ω → Bool} (hZ : AEMeasurable Z P) :
    NullMeasurableSet {ω | Z ω = true} P :=
  hZ.nullMeasurable (measurableSet_singleton true)

/-- The law of a random variable with values in `Bool` in terms of the probability of `true`. -/
theorem measureReal_eq_bool [IsProbabilityMeasure P] {Z : Ω → Bool} (hZ : AEMeasurable Z P)
    (z : Bool) : P.real {ω | Z ω = z} =
      if z then P.real {ω | Z ω = true} else 1 - P.real {ω | Z ω = true} := by
  cases z with
  | true => rfl
  | false =>
    have h1 : {ω | Z ω = false} = {ω | Z ω = true}ᶜ := by ext; simp
    rw [h1, probReal_compl_eq_one_sub₀ (nullMeasurableSet_eq_true hZ)]
    rfl

/-- A random variable with values in `Bool` that is `true` with probability `p` is Bernoulli of
parameter `p`. -/
theorem hasLaw_bernoulliMeasure [IsProbabilityMeasure P] {Z : Ω → Bool} (hZ : AEMeasurable Z P)
    {p : unitInterval} (hp : P.real {ω | Z ω = true} = p) :
    HasLaw Z (bernoulliMeasure true false p) P := by
  refine ⟨hZ, Measure.ext_of_measureReal_singleton fun z ↦ ?_⟩
  rw [map_measureReal_apply_of_aemeasurable hZ (measurableSet_singleton z)]
  refine (measureReal_eq_bool hZ z).trans ?_
  rw [hp]
  cases z <;> simp

variable {Y : ι → Ω → Bool}

/-- The numbers of successes in disjoint groups of independent trials, the fibres of `g`, are
independent. -/
theorem iIndepFun_sum_toNat [Fintype ι] [DecidableEq κ] (h : iIndepFun Y P)
    (hY : ∀ i, AEMeasurable (Y i) P) (g : ι → κ) :
    iIndepFun (fun (k : κ) ω ↦ ∑ i with g i = k, (Y i ω).toNat) P := by
  have h1 := iIndepFun_fiberwise_comp h hY g (fun k y ↦ ∑ i, (y i).toNat) fun k ↦ .of_discrete
  refine h1.congr fun k ↦ .of_forall fun ω ↦ ?_
  exact (sum_subtype (univ.filter fun i ↦ g i = k) (by simp) fun i ↦ (Y i ω).toNat).symm

/-- The number of successes in independent trials that succeed with the same probability `p` is
binomial. -/
theorem hasLaw_sum_toNat (h : iIndepFun Y P) (hY : ∀ i, AEMeasurable (Y i) P) (s : Finset ι)
    {p : unitInterval} (hp : ∀ i ∈ s, P.real {ω | Y i ω = true} = p) :
    HasLaw (fun ω ↦ ∑ i ∈ s, (Y i ω).toNat) (binomial #s p) P := by
  have := h.isProbabilityMeasure
  have h1 (i : s) : HasLaw (fun ω ↦ Y i ω = true) (bernoulliMeasure (i ∈ Set.univ) False p) P := by
    refine HasLaw.comp (Y := fun b : Bool ↦ b = true) ⟨by fun_prop, ?_⟩
      (hasLaw_bernoulliMeasure (hY i) (hp i i.2))
    rw [map_bernoulliMeasure]
    simp
  have h2 : iIndepFun (fun (i : s) ω ↦ Y i ω = true) P :=
    (h.precomp (g := fun i : s ↦ (i : ι)) Subtype.val_injective).comp (fun _ b ↦ b = true)
      fun _ ↦ .of_discrete
  have h3 := h2.hasLaw_infinitePi h1 (aemeasurable_pi_iff.2 fun i ↦ (h1 i).aemeasurable)
  have h4 : HasLaw (fun ω ↦ {i : s | Y i ω = true}) (setBernoulli Set.univ p) P :=
    HasLaw.comp (Y := fun q : s → Prop ↦ {i | q i}) ⟨by fun_prop, (setBernoulli_eq_map _ _).symm⟩ h3
  have h5 : HasLaw Set.ncard (binomial #s p) (setBernoulli (Set.univ : Set s) p) := by
    refine ⟨by fun_prop, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [map_ncard_setBernoulli_real_singleton Set.finite_univ, binomial_real_singleton,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine (h5.comp h4).congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
  rw [← sum_coe_sort]
  exact sum_congr rfl fun i _ ↦ by cases Y i ω <;> rfl

private theorem memLp_toNat [IsFiniteMeasure P] {Z : Ω → Bool} (hZ : AEMeasurable Z P) :
    MemLp (fun ω ↦ ((Z ω).toNat : ℝ)) 2 P := by
  refine memLp_of_bounded (a := 0) (b := 1) (.of_forall fun ω ↦ ?_) ?_ 2
  · cases Z ω <;> simp
  · exact ((Measurable.of_discrete (f := fun b : Bool ↦ (b.toNat : ℝ))).comp_aemeasurable
      hZ).aestronglyMeasurable

private theorem integral_toNat {Z : Ω → Bool} (hZ : AEMeasurable Z P) :
    P[fun ω ↦ ((Z ω).toNat : ℝ)] = P.real {ω | Z ω = true} := by
  have h1 : (fun ω ↦ ((Z ω).toNat : ℝ)) = {ω | Z ω = true}.indicator 1 := by
    ext ω
    cases h : Z ω <;> simp [h]
  rw [h1, integral_indicator₀ (nullMeasurableSet_eq_true hZ)]
  simp

/-- The number of successes is square integrable. -/
theorem memLp_sum_toNat [IsFiniteMeasure P] (hY : ∀ i, AEMeasurable (Y i) P) (s : Finset ι) :
    MemLp (fun ω ↦ ((∑ i ∈ s, (Y i ω).toNat : ℕ) : ℝ)) 2 P := by
  simp only [Nat.cast_sum]
  exact memLp_finsetSum s fun i _ ↦ memLp_toNat (hY i)

/-- The expected number of successes. -/
theorem integral_sum_toNat [IsFiniteMeasure P] (hY : ∀ i, AEMeasurable (Y i) P) (s : Finset ι) :
    P[fun ω ↦ ((∑ i ∈ s, (Y i ω).toNat : ℕ) : ℝ)] = ∑ i ∈ s, P.real {ω | Y i ω = true} := by
  simp only [Nat.cast_sum]
  rw [integral_finsetSum s fun i _ ↦ (memLp_toNat (hY i)).integrable one_le_two]
  exact sum_congr rfl fun i _ ↦ integral_toNat (hY i)

/-- The variance of the number of successes in independent trials. -/
theorem variance_sum_toNat (h : iIndepFun Y P) (hY : ∀ i, AEMeasurable (Y i) P) (s : Finset ι) :
    Var[fun ω ↦ ((∑ i ∈ s, (Y i ω).toNat : ℕ) : ℝ); P] =
      ∑ i ∈ s, P.real {ω | Y i ω = true} * (1 - P.real {ω | Y i ω = true}) := by
  have := h.isProbabilityMeasure
  have h1 : (fun ω ↦ ((∑ i ∈ s, (Y i ω).toNat : ℕ) : ℝ)) =
      ∑ i ∈ s, fun ω ↦ ((Y i ω).toNat : ℝ) := by
    ext ω
    simp
  rw [h1, IndepFun.variance_sum fun i _ ↦ memLp_toNat (hY i)]
  · refine sum_congr rfl fun i _ ↦ ?_
    have h2 : (fun ω ↦ ((Y i ω).toNat : ℝ)) ^ 2 = fun ω ↦ ((Y i ω).toNat : ℝ) := by
      ext ω
      cases h : Y i ω <;> simp [h]
    rw [variance_eq_sub (memLp_toNat (hY i)), h2, integral_toNat (hY i)]
    ring
  · intro i _ j _ hij
    exact (h.indepFun hij).comp (φ := fun b : Bool ↦ (b.toNat : ℝ))
      (ψ := fun b : Bool ↦ (b.toNat : ℝ)) .of_discrete .of_discrete

end BernoulliSum
