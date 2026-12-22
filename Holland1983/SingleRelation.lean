module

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
  sorry

/-- For all block densities in `[0, 1]` there is a stochastic blockmodel that has them. -/
theorem exists_hasBlockDensities [Fintype V] (b : V → K) (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    ∃ μ : Measure (AdjArray V Bool), IsProbabilityMeasure μ ∧ IsStochasticBlockmodel id b μ ∧
      HasBlockDensities id b μ π := by
  sorry

/-- **p. 115** (`holland1983:bernoulli`). The `X_ij`, `i ≠ j`, are independent Bernoulli random
variables, of parameter `π_rs` if `(i, j) ∈ B_r × B_s`. -/
theorem bernoulli (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) ω ↦ (X ω).1 e.1.1 e.1.2) P ∧
      ∀ i j, i ≠ j → HasLaw (fun ω ↦ (X ω).1 i j)
        (bernoulliMeasure true false ⟨π (b i) (b j), hπ _ _⟩) P := by
  sorry

variable [Fintype V] [DecidableEq V] [DecidableEq K]

/-- **Equation (6)** (`holland1983:eq:6`). `b_rs` is the number of pairs `(i, j)` of distinct nodes
with `i ∈ B_r` and `j ∈ B_s`. -/
theorem equation6 (b : V → K) (r s : K) :
    numPairs b r s = #{e : V × V | e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = s} := by
  sorry

/-- The number of ties of a pair-block is at most its number of pairs. -/
theorem ties_le_numPairs (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ties b x r s ≤ numPairs b r s := by
  sorry

/-- **Equation (5)** (`holland1983:eq:5`). The distribution of the adjacency matrix of a stochastic
blockmodel with block densities `π`. -/
theorem equation5 [Fintype K] (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = ∏ r, ∏ s, ∏ i ∈ block b r, ∏ j ∈ block b s with j ≠ i,
      π r s ^ (x.1 i j).toNat * (1 - π r s) ^ (1 - (x.1 i j).toNat) := by
  sorry

/-- **p. 115** (`holland1983:ties-independent`). The numbers of ties `X_{++}(r, s)` of the
pair-blocks are independent. -/
theorem ties_iIndepFun (hX : IsStochasticBlockmodel X b P) :
    iIndepFun (fun (e : K × K) ω ↦ ties b (X ω) e.1 e.2) P := by
  sorry

/-- **p. 115** (`holland1983:ties-binomial`). `X_{++}(r, s)` is binomial `(b_rs, π_rs)`. -/
theorem ties_hasLaw (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (r s : K) :
    HasLaw (fun ω ↦ ties b (X ω) r s) (binomial (numPairs b r s) ⟨π r s, hπ r s⟩) P := by
  sorry

/-- **Equation (9)** (`holland1983:eq:9`). The marginal distribution of `X_{++}(r, s)`. -/
theorem equation9 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (r s : K) (k : ℕ) :
    P.real {ω | ties b (X ω) r s = k} =
      (numPairs b r s).choose k * π r s ^ k * (1 - π r s) ^ (numPairs b r s - k) := by
  sorry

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
  sorry

end Holland1983
