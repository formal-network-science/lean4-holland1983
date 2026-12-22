module

public import Holland1983.Model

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
`i ≠ j`, then `Y` is a stochastic blockmodel with the same node partition. -/
theorem theorem1 {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β} (hX : IsStochasticBlockmodel X b P)
    (f : α → β) (hf : Measurable f) (hY : ∀ ω i j, i ≠ j → (Y ω).1 i j = f ((X ω).1 i j)) :
    IsStochasticBlockmodel Y b P := by
  sorry

/-- **Corollary 1** (`holland1983:cor:1`). The multigraph of some of the relations of a stochastic
blockmodel, `R(k_1), …, R(k_r)`, is a stochastic blockmodel with the same node partition. -/
theorem corollary1 {r : ℕ} {X : Ω → AdjArray V (Fin m → Bool)}
    {Y : Ω → AdjArray V (Fin r → Bool)} (hX : IsStochasticBlockmodel X b P) (k : Fin r → Fin m)
    (hY : ∀ ω i j l, (Y ω).1 i j l = (X ω).1 i j (k l)) : IsStochasticBlockmodel Y b P := by
  sorry

/-- **p. 114** (`holland1983:cor:1-single`). In particular, the adjacency matrix `X(k)` of a single
relation is a stochastic blockmodel. -/
theorem corollary1_single {X : Ω → AdjArray V (Fin m → Bool)} {Y : Ω → AdjArray V Bool}
    (hX : IsStochasticBlockmodel X b P) (k : Fin m) (hY : ∀ ω i j, (Y ω).1 i j = (X ω).1 i j k) :
    IsStochasticBlockmodel Y b P := by
  sorry

/-- **Corollary 2** (`holland1983:cor:2`). The aggregate of the relations of a stochastic
blockmodel, `Y_ij = 1` if `X_ij(k) = 1` for some `k` (Eq. (3)), is a stochastic blockmodel with the
same node partition. -/
theorem corollary2 {X : Ω → AdjArray V (Fin m → Bool)} {Y : Ω → AdjArray V Bool}
    (hX : IsStochasticBlockmodel X b P)
    (hY : ∀ ω i j, (Y ω).1 i j = decide (∃ k, (X ω).1 i j k = true)) :
    IsStochasticBlockmodel Y b P := by
  sorry

section PairDependent

variable [LinearOrder V]

/-- **p. 119** (`holland1983:sb-is-psb`). The stochastic blockmodel is the special case of the
pair-dependent stochastic blockmodel in which the dyad vectors `D_ij` are made up of two independent
random vectors `X_ij` and `X_ji`. -/
theorem sb_iff_psb [Finite V] {X : Ω → AdjArray V α} :
    IsStochasticBlockmodel X b P ↔ IsPairDependentBlockmodel X b P ∧
      ∀ i j, i < j → IndepFun (fun ω ↦ (X ω).1 i j) (fun ω ↦ (X ω).1 j i) P := by
  sorry

/-- **Theorem 2** (`holland1983:thm:2`). If `X` is a pair-dependent stochastic blockmodel and
`(Y_ij, Y_ji) = f(X_ij, X_ji)` for all `i ≠ j`, then `Y` is a pair-dependent stochastic blockmodel
with the same node partition. -/
theorem theorem2 {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β}
    (hX : IsPairDependentBlockmodel X b P) (f : α × α → β × β) (hf : Measurable f)
    (hY : ∀ ω i j, i ≠ j → ((Y ω).1 i j, (Y ω).1 j i) = f ((X ω).1 i j, (X ω).1 j i)) :
    IsPairDependentBlockmodel Y b P := by
  sorry

/-- **Corollary 3** (`holland1983:cor:3`). The multigraph of some of the relations of a
pair-dependent stochastic blockmodel is a pair-dependent stochastic blockmodel with the same node
partition. -/
theorem corollary3 {r : ℕ} {X : Ω → AdjArray V (Fin m → Bool)}
    {Y : Ω → AdjArray V (Fin r → Bool)} (hX : IsPairDependentBlockmodel X b P)
    (k : Fin r → Fin m) (hY : ∀ ω i j l, (Y ω).1 i j l = (X ω).1 i j (k l)) :
    IsPairDependentBlockmodel Y b P := by
  sorry

/-- **Corollary 4** (`holland1983:cor:4`). The aggregate of the relations of a pair-dependent
stochastic blockmodel, Eq. (19), is a pair-dependent stochastic blockmodel with the same node
partition. -/
theorem corollary4 {X : Ω → AdjArray V (Fin m → Bool)} {Y : Ω → AdjArray V Bool}
    (hX : IsPairDependentBlockmodel X b P)
    (hY : ∀ ω i j, (Y ω).1 i j = decide (∃ k, (X ω).1 i j k = true)) :
    IsPairDependentBlockmodel Y b P := by
  sorry

/-- **Corollary 5** (`holland1983:cor:5`). The mutual, asymmetric and null multigraphs of a
pair-dependent stochastic blockmodel with one relation, `Y^(m)_ij = X_ij X_ji`,
`Y^(a)_ij = X_ij (1 - X_ji)` and `Y^(n)_ij = (1 - X_ij)(1 - X_ji)` for `i ≠ j` (Eqs. (20)–(22)), form
a pair-dependent stochastic blockmodel with the same node partition. -/
theorem corollary5 {X : Ω → AdjArray V Bool} {Y : Ω → AdjArray V (Fin 3 → Bool)}
    (hX : IsPairDependentBlockmodel X b P)
    (hm : ∀ ω i j, i ≠ j → (Y ω).1 i j 0 = ((X ω).1 i j && (X ω).1 j i))
    (ha : ∀ ω i j, i ≠ j → (Y ω).1 i j 1 = ((X ω).1 i j && !(X ω).1 j i))
    (hn : ∀ ω i j, i ≠ j → (Y ω).1 i j 2 = (!(X ω).1 i j && !(X ω).1 j i)) :
    IsPairDependentBlockmodel Y b P := by
  sorry

end PairDependent

end Holland1983
