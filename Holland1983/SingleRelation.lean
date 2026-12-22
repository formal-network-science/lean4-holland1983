module

public import Holland1983.Basic.Probability.BernoulliSum
public import Holland1983.Closure

/-! # Section 2: a single relation with blocks specified a priori

The distribution of the adjacency matrix of a stochastic blockmodel with one relation in terms of
its block densities, Eqs. (4)–(9). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → AdjArray V Bool} {b : V → K} {π : K → K → ℝ}

/-- **Equation (4)** (`holland1983:eq:4`). A stochastic blockmodel with a single relation has block
densities `π_rs`, which characterize its pair-distributions: `p_rs(1) = π_rs` and
`p_rs(0) = 1 - π_rs`. -/
theorem equation4 (hX : IsStochasticBlockmodel X b P) :
    ∃ π : K → K → ℝ, (∀ r s, π r s ∈ Set.Icc 0 1) ∧ HasBlockDensities X b P π ∧
      ∀ i j, i ≠ j → ∀ z, P.real {ω | (X ω).1 i j = z} =
        if z then π (b i) (b j) else 1 - π (b i) (b j) := by
  obtain ⟨p, hp⟩ := equation1 hX
  have h1 i j (h : i ≠ j) :
      P.real {ω | (X ω).1 i j = true} = max 0 (min 1 (p (b i) (b j) true)) := by
    rw [← hp i j h, min_eq_right measureReal_le_one, max_eq_right measureReal_nonneg]
  refine ⟨fun r s ↦ max 0 (min 1 (p r s true)), fun r s ↦ ⟨le_max_left _ _, ?_⟩, h1,
    fun i j h z ↦ ?_⟩
  · exact max_le zero_le_one (min_le_left _ _)
  · rw [BernoulliSum.measureReal_eq_bool (hX.aemeasurable_apply i j), h1 i j h]

/-- For all block densities in `[0, 1]` there is a stochastic blockmodel that has them. -/
theorem exists_hasBlockDensities [Fintype V] (b : V → K) (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    ∃ μ : Measure (AdjArray V Bool), IsProbabilityMeasure μ ∧ IsStochasticBlockmodel id b μ ∧
      HasBlockDensities id b μ π := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_isStochasticBlockmodel b
    fun r s ↦ bernoulliMeasure true false ⟨π r s, hπ r s⟩
  refine ⟨μ, h1, h2, fun i j h ↦ ?_⟩
  have h4 : HasLaw (fun x : AdjArray V Bool ↦ x.1 i j)
      (bernoulliMeasure true false ⟨π (b i) (b j), hπ _ _⟩) μ :=
    ⟨h2.aemeasurable_apply i j, h3 i j h⟩
  refine (h4.measureReal_eq (p := fun z ↦ z = true) (measurableSet_singleton true)).trans ?_
  simp

/-- **p. 115** (`holland1983:bernoulli`). The `X_ij`, `i ≠ j`, are independent Bernoulli random
variables, of parameter `π_rs` if `(i, j) ∈ B_r × B_s`. -/
theorem bernoulli (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) ω ↦ (X ω).1 e.1.1 e.1.2) P ∧
      ∀ i j, i ≠ j → HasLaw (fun ω ↦ (X ω).1 i j)
        (bernoulliMeasure true false ⟨π (b i) (b j), hπ _ _⟩) P :=
  ⟨hX.indep, fun i j h ↦
    BernoulliSum.hasLaw_bernoulliMeasure (hX.aemeasurable_apply i j) (hd i j h)⟩

variable [Fintype V] [DecidableEq V] [DecidableEq K]

/-- **Equation (6)** (`holland1983:eq:6`). `b_rs` is the number of pairs `(i, j)` of distinct nodes
with `i ∈ B_r` and `j ∈ B_s`. -/
theorem equation6 (b : V → K) (r s : K) :
    numPairs b r s = #{e : V × V | e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s} := by
  rw [numPairs]
  split_ifs with h
  · subst h
    rw [Nat.mul_sub_one, ← offDiag_card]
    congr 1
    ext e
    simp only [mem_offDiag, block, mem_filter_univ]
    tauto
  · rw [← card_product]
    congr 1
    ext e
    simp only [mem_product, block, mem_filter_univ]
    refine ⟨fun h' ↦ ⟨fun h1 ↦ h ?_, h'⟩, fun h' ↦ h'.2⟩
    rw [← h'.1, ← h'.2, h1]

/-- A product over the pairs `(i, j)` of distinct nodes with `i ∈ B_r` and `j ∈ B_s`, as a product
over a set of pairs of distinct nodes. -/
@[to_additive /-- A sum over the pairs `(i, j)` of distinct nodes with `i ∈ B_r` and
`j ∈ B_s`, as a sum over a set of pairs of distinct nodes. -/]
theorem pairBlock_prod {M : Type*} [CommMonoid M] (b : V → K) (r s : K) (f : V → V → M) :
    ∏ i ∈ block b r, ∏ j ∈ block b s with j ≠ i, f i j =
      ∏ e : {e : V × V // e.1 ≠ e.2} with (b e.1.1, b e.1.2) = (r, s), f e.1.1 e.1.2 := by
  have h1 : (univ.filter fun e : {e : V × V // e.1 ≠ e.2} ↦ (b e.1.1, b e.1.2) = (r, s)) =
      (univ.filter fun e : V × V ↦ (b e.1, b e.2) = (r, s)).subtype fun e ↦ e.1 ≠ e.2 := by
    ext e
    simp
  rw [h1, prod_subtype_eq_prod_filter (f := fun e : V × V ↦ f e.1 e.2)]
  refine (prod_finset_product' _ _ _ fun e ↦ ?_).symm
  simp only [mem_filter, mem_univ, true_and, block, Prod.mk.injEq]
  tauto

/-- `b_rs` as the number of elements of a set of pairs of distinct nodes. -/
theorem pairBlock_card (b : V → K) (r s : K) :
    #{e : {e : V × V // e.1 ≠ e.2} | (b e.1.1, b e.1.2) = (r, s)} = numPairs b r s := by
  rw [equation6, card_eq_sum_ones, ← pairBlock_sum b r s fun _ _ ↦ 1, card_eq_sum_ones]
  refine (sum_finset_product' _ _ _ fun e ↦ ?_).symm
  simp only [mem_filter, mem_univ, true_and, block]
  tauto

/-- The number of ties of a pair-block is at most its number of pairs. -/
theorem ties_le_numPairs (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ties b x r s ≤ numPairs b r s := by
  rw [ties, pairBlock_sum, ← pairBlock_card, card_eq_sum_ones]
  exact sum_le_sum fun e _ ↦ Bool.toNat_le _

/-- **Equation (5)** (`holland1983:eq:5`). The distribution of the adjacency matrix of a stochastic
blockmodel with block densities `π`. -/
theorem equation5 [Fintype K] (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = ∏ r, ∏ s, ∏ i ∈ block b r, ∏ j ∈ block b s with j ≠ i,
      π r s ^ (x.1 i j).toNat * (1 - π r s) ^ (1 - (x.1 i j).toNat) := by
  have h1 : {ω | X ω = x} =
      ⋂ e : {e : V × V // e.1 ≠ e.2}, {ω | (X ω).1 e.1.1 e.1.2 = x.1 e.1.1 e.1.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h e ↦ by rw [h], fun h ↦ Subtype.ext (funext₂ fun i j ↦ ?_)⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [(X ω).2, x.2]
    · exact h ⟨(i, j), hij⟩
  have h2 (e : {e : V × V // e.1 ≠ e.2}) :
      P.real {ω | (X ω).1 e.1.1 e.1.2 = x.1 e.1.1 e.1.2} =
        π (b e.1.1) (b e.1.2) ^ (x.1 e.1.1 e.1.2).toNat *
          (1 - π (b e.1.1) (b e.1.2)) ^ (1 - (x.1 e.1.1 e.1.2).toNat) := by
    rw [BernoulliSum.measureReal_eq_bool (hX.aemeasurable_apply _ _), hd _ _ e.2]
    cases x.1 e.1.1 e.1.2 <;> simp
  have h3 := hX.indep.meas_iInter (s := fun e ↦ {ω | (X ω).1 e.1.1 e.1.2 = x.1 e.1.1 e.1.2})
    fun e ↦ ⟨{x.1 e.1.1 e.1.2}, .singleton _, rfl⟩
  rw [h1, measureReal_def, h3, ENNReal.toReal_prod]
  simp only [← measureReal_def, h2, pairBlock_prod]
  rw [← prod_fiberwise univ fun e : {e : V × V // e.1 ≠ e.2} ↦ (b e.1.1, b e.1.2),
    Fintype.prod_prod_type]
  refine prod_congr rfl fun r _ ↦ prod_congr rfl fun s _ ↦ prod_congr rfl fun e he ↦ ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 he).2
  rfl

omit [IsProbabilityMeasure P] in
/-- **p. 115** (`holland1983:ties-independent`). The numbers of ties `X_{++}(r, s)` of the
pair-blocks are independent. -/
theorem ties_iIndepFun (hX : IsStochasticBlockmodel X b P) :
    iIndepFun (fun (e : K × K) ω ↦ ties b (X ω) e.1 e.2) P := by
  simp only [ties, pairBlock_sum]
  exact BernoulliSum.iIndepFun_sum_toNat hX.indep (fun e ↦ hX.aemeasurable_apply _ _)
    fun e ↦ (b e.1.1, b e.1.2)

omit [IsProbabilityMeasure P] in
/-- **p. 115** (`holland1983:ties-binomial`). `X_{++}(r, s)` is binomial `(b_rs, π_rs)`. -/
theorem ties_hasLaw (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (r s : K) :
    HasLaw (fun ω ↦ ties b (X ω) r s) (binomial (numPairs b r s) ⟨π r s, hπ r s⟩) P := by
  simp only [ties, pairBlock_sum, ← pairBlock_card]
  refine BernoulliSum.hasLaw_sum_toNat hX.indep (fun e ↦ hX.aemeasurable_apply _ _) _ fun e he ↦ ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.1 he).2
  exact hd _ _ e.2

omit [IsProbabilityMeasure P] in
/-- **Equation (9)** (`holland1983:eq:9`). The marginal distribution of `X_{++}(r, s)`. -/
theorem equation9 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (r s : K) (k : ℕ) :
    P.real {ω | ties b (X ω) r s = k} =
      (numPairs b r s).choose k * π r s ^ k * (1 - π r s) ^ (numPairs b r s - k) :=
  ((ties_hasLaw hX hd hπ r s).measureReal_eq (p := fun n ↦ n = k)
    (measurableSet_singleton k)).trans (binomial_real_singleton _ _ _)

end Holland1983

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → AdjArray V Bool} {b : V → K} {π : K → K → ℝ}
  [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **Equation (8)** (`holland1983:eq:8`). The probability function of a stochastic blockmodel in
terms of the numbers of ties `x_{++}(r, s)`. -/
theorem equation8 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (x : AdjArray V Bool) : P.real {ω | X ω = x} = likelihood b x π := by
  rw [equation5 hX hd, likelihood]
  refine prod_congr rfl fun r _ ↦ prod_congr rfl fun s _ ↦ ?_
  rw [pairBlock_prod b r s fun i j ↦
      π r s ^ (x.1 i j).toNat * (1 - π r s) ^ (1 - (x.1 i j).toNat), prod_mul_distrib,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, sum_tsub_distrib _ fun e _ ↦ Bool.toNat_le _,
    ← card_eq_sum_ones, pairBlock_card, ← pairBlock_sum b r s fun i j ↦ (x.1 i j).toNat, ties]

end Holland1983
