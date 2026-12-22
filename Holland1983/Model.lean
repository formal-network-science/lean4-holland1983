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

/-- The entries of a stochastic blockmodel are measurable, those of the diagonal included. -/
theorem IsStochasticBlockmodel.aemeasurable_apply (hX : IsStochasticBlockmodel X b P) (i j : V) :
    AEMeasurable (fun ω ↦ (X ω).1 i j) P := by
  sorry

/-- A stochastic blockmodel is a random adjacency array. -/
theorem IsStochasticBlockmodel.aemeasurable [Countable V] (hX : IsStochasticBlockmodel X b P) :
    AEMeasurable X P := by
  sorry

/-- To be a stochastic blockmodel is a property of the probability distribution of `X`, the
stochastic multigraph `p(x) = Pr(X = x)` (`holland1983:sb-of-law`). -/
theorem isStochasticBlockmodel_iff_map (hX : AEMeasurable X P) :
    IsStochasticBlockmodel X b P ↔ IsStochasticBlockmodel id b (P.map X) := by
  sorry

/-- For all pair-distributions there is a stochastic blockmodel that has them
(`holland1983:sb-exists`). -/
theorem exists_isStochasticBlockmodel [Fintype V] (b : V → K) (p : K → K → Measure α)
    [∀ r s, IsProbabilityMeasure (p r s)] :
    ∃ μ : Measure (AdjArray V α), IsProbabilityMeasure μ ∧ IsStochasticBlockmodel id b μ ∧
      ∀ i j, i ≠ j → μ.map (fun x ↦ x.1 i j) = p (b i) (b j) := by
  sorry

/-- The law of a stochastic blockmodel does not change when the nodes are permuted within their
blocks. -/
theorem IsStochasticBlockmodel.map_relabel [Finite V] (hX : IsStochasticBlockmodel X b P)
    (σ : Equiv.Perm V) (hσ : ∀ i, b (σ i) = b i) :
    P.map (fun ω ↦ relabel σ (X ω)) = P.map X := by
  sorry

/-- **p. 112** (`holland1983:sb-equivalent`). Nodes in the same block of a stochastic blockmodel are
stochastically equivalent. -/
theorem sb_equivalent [Finite V] [DecidableEq V] (hX : IsStochasticBlockmodel X b P) {i i' : V}
    (h : b i = b i') : StochasticallyEquivalent X P i i' := by
  sorry

/-- **p. 112** (`holland1983:sb-same-pattern`). In a stochastic blockmodel, the likelihood of any
given pattern of ties with node `j` is the same for all the nodes `i ≠ j` of a block. -/
theorem sb_same_pattern (hX : IsStochasticBlockmodel X b P) {i i' j : V} (hi : i ≠ j) (hi' : i' ≠ j)
    (h : b i = b i') :
    IdentDistrib (fun ω ↦ ((X ω).1 i j, (X ω).1 j i)) (fun ω ↦ ((X ω).1 i' j, (X ω).1 j i')) P P := by
  sorry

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
  sorry

/-- **p. 112** (`holland1983:structural-stochastic`). Structurally equivalent nodes are
stochastically equivalent. -/
theorem structural_stochastic [DecidableEq V] {i i' : V}
    (h : ∀ᵐ ω ∂P, StructurallyEquivalent (X ω).1 i i') : StochasticallyEquivalent X P i i' := by
  sorry

/-- **p. 113** (`holland1983:homogeneity`). Internal homogeneity: the patterns `X_ij` of a
pair-block, `i ∈ B_r`, `j ∈ B_s`, `i ≠ j`, are independent and identically distributed. -/
theorem homogeneity (hX : IsStochasticBlockmodel X b P) (r s : K) :
    iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s}) ω ↦
        (X ω).1 e.1.1 e.1.2) P ∧
      ∀ e e' : {e : V × V // e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s},
        IdentDistrib (fun ω ↦ (X ω).1 e.1.1 e.1.2) (fun ω ↦ (X ω).1 e'.1.1 e'.1.2) P P := by
  sorry

/-- **Equation (1)** (`holland1983:eq:1`). The pair-distribution of a stochastic blockmodel: the
probability that `X_ij = z` depends on the blocks of `i ≠ j` alone. -/
theorem equation1 [MeasurableSingletonClass α] (hX : IsStochasticBlockmodel X b P) :
    ∃ p : K → K → α → ℝ, ∀ i j, i ≠ j → ∀ z, P.real {ω | (X ω).1 i j = z} = p (b i) (b j) z := by
  sorry

/-- **p. 113** (`holland1983:deterministic`). A deterministic blockmodel, whose pattern from `i` to
`j ≠ i` is a function of their blocks, is the special case of the stochastic blockmodel in which all
the `p_rs(z)` are 0 or 1. -/
theorem deterministic [Finite V] [Finite α] [MeasurableSingletonClass α] [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) :
    (IsStochasticBlockmodel X b P ∧
        ∀ i j, i ≠ j → ∀ z, P.real {ω | (X ω).1 i j = z} = 0 ∨ P.real {ω | (X ω).1 i j = z} = 1) ↔
      ∃ p : K → K → α, ∀ᵐ ω ∂P, ∀ i j, i ≠ j → (X ω).1 i j = p (b i) (b j) := by
  sorry

end General

/-- **p. 112** (`holland1983:stochastic-not-structural`). Stochastically equivalent nodes need not be
structurally equivalent: in some random adjacency matrix two stochastically equivalent nodes almost
surely differ in their ties to a third node. -/
theorem stochastic_not_structural :
    ∃ (μ : Measure (AdjArray (Fin 3) Bool)), IsProbabilityMeasure μ ∧
      StochasticallyEquivalent id μ 0 1 ∧ ∀ᵐ x ∂μ, x.1 0 2 ≠ x.1 1 2 := by
  sorry

/-- **p. 112** (`holland1983:requirement2`). Requirement (2) of Definition 3 alone does not make the
nodes of a block stochastically equivalent: the independence of requirement (1) is needed. -/
theorem requirement2_not_sufficient :
    ∃ (μ : Measure (AdjArray (Fin 3) Bool)), IsProbabilityMeasure μ ∧
      (∀ i j i' j', i ≠ j → i' ≠ j' →
        IdentDistrib (fun x : AdjArray (Fin 3) Bool ↦ x.1 i j) (fun x ↦ x.1 i' j') μ μ) ∧
      ¬ StochasticallyEquivalent id μ 0 1 := by
  sorry

/-- **Equation (2)** (`holland1983:eq:2`). The marginal pair-distribution of the relation `k`. -/
theorem equation2 {m : ℕ} {X : Ω → AdjArray V (Fin m → Bool)} {b : V → K}
    [IsFiniteMeasure P] (hX : IsStochasticBlockmodel X b P) {i j : V} (hij : i ≠ j) (k : Fin m)
    (z : Bool) :
    P.real {ω | (X ω).1 i j k = z} =
      ∑ y : Fin m → Bool with y k = z, P.real {ω | (X ω).1 i j = y} := by
  sorry

end Holland1983
