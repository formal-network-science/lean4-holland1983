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
from `i` to `j` if and only if `i` is related to some `k` in the first relation and `k` is related to
`j` in the second. -/
theorem binaryProduct_apply (x : AdjArray V (Fin 2 → Bool)) {i j : V} (hij : i ≠ j) :
    (binaryProduct x).1 i j = true ↔ ∃ k, x.1 i k 0 = true ∧ x.1 k j 1 = true := by
  sorry

/-- **p. 133** (`holland1983:product-same-distribution`). The entries of `X(1) * X(2)` in the same
pair-block have the same distribution. -/
theorem product_identDistrib (hX : IsPairDependentBlockmodel X b P) {i j i' j' : V} (hij : i ≠ j)
    (hij' : i' ≠ j') (hi : b i = b i') (hj : b j = b j') :
    IdentDistrib (fun ω ↦ (binaryProduct (X ω)).1 i j) (fun ω ↦ (binaryProduct (X ω)).1 i' j') P P := by
  sorry

/-- **p. 133** (`holland1983:product-correlated`). Two entries `(X(1) * X(2))_ij` and
`(X(1) * X(2))_ij'`, `j ≠ j'`, of a row are positively correlated, because both are more likely to be 1
when `X_ik(1) = 1`. The relations are those of a pair-dependent stochastic blockmodel on at least
four nodes, whose ties have positive probability in both relations and are not certain in the first
one, and whose second relation has no tendency away from reciprocation. -/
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
  sorry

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
  sorry

/-- **p. 133** (`holland1983:product-not-closed-example`). Stochastic blockmodels, with or without
reciprocation, are not closed under the binary product: for any partition of at least four nodes
there are a stochastic blockmodel and a pair-dependent stochastic blockmodel that is not a stochastic
blockmodel, whose binary products are neither, with respect to any partition. -/
theorem not_closed_under_product (hV : 4 ≤ Fintype.card V) (b : V → K) :
    (∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsStochasticBlockmodel id b μ ∧ ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧ ¬ IsPairDependentBlockmodel binaryProduct c μ) ∧
    ∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsPairDependentBlockmodel id b μ ∧ ¬ IsStochasticBlockmodel id b μ ∧
      ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧ ¬ IsPairDependentBlockmodel binaryProduct c μ := by
  sorry

end Holland1983
