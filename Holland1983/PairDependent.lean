module

public import Holland1983.DensityEstimation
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

/-- The entries of a pair-dependent stochastic blockmodel are measurable. -/
theorem IsPairDependentBlockmodel.aemeasurable_apply (hX : IsPairDependentBlockmodel X b P)
    (i j : V) : AEMeasurable (fun ω ↦ (X ω).1 i j) P := by
  sorry

/-- A pair-dependent stochastic blockmodel is a random adjacency array. -/
theorem IsPairDependentBlockmodel.aemeasurable [Countable V]
    (hX : IsPairDependentBlockmodel X b P) : AEMeasurable X P := by
  sorry

/-- The law of a pair-dependent stochastic blockmodel does not change when the nodes are permuted
within their blocks. -/
theorem IsPairDependentBlockmodel.map_relabel [Finite V] (hX : IsPairDependentBlockmodel X b P)
    (σ : Equiv.Perm V) (hσ : ∀ i, b (σ i) = b i) :
    P.map (fun ω ↦ relabel σ (X ω)) = P.map X := by
  sorry

/-- **Equation (17)** (`holland1983:eq:17`). The pair-distribution of a pair-dependent stochastic
blockmodel: the probability that `D_ij = (z₁, z₂)` depends on the blocks of `i ≠ j` alone. -/
theorem equation17 [MeasurableSingletonClass α] (hX : IsPairDependentBlockmodel X b P) :
    ∃ p : K → K → α → α → ℝ, ∀ i j, i ≠ j → ∀ z₁ z₂,
      P.real {ω | ((X ω).1 i j, (X ω).1 j i) = (z₁, z₂)} = p (b i) (b j) z₁ z₂ := by
  sorry

end General

/-- **Equation (18)** (`holland1983:eq:18`). The marginal distribution of the dyad vector
`D_ij(k) = (X_ij(k), X_ji(k))` of the relation `k`. -/
theorem equation18 [LinearOrder V] {m : ℕ} {X : Ω → AdjArray V (Fin m → Bool)} {b : V → K}
    [IsFiniteMeasure P] (hX : IsPairDependentBlockmodel X b P) {i j : V} (hij : i ≠ j) (k : Fin m)
    (z₁ z₂ : Bool) :
    P.real {ω | ((X ω).1 i j k, (X ω).1 j i k) = (z₁, z₂)} =
      ∑ y₁ : Fin m → Bool with y₁ k = z₁, ∑ y₂ : Fin m → Bool with y₂ k = z₂,
        P.real {ω | ((X ω).1 i j, (X ω).1 j i) = (y₁, y₂)} := by
  sorry

/-! ### One relation -/

/-- The numbers `m r s`, `a r s`, `a s r` and `n r s` are the probabilities of the mutual, the two
asymmetric and the null pairs of the pair-block `B_r × B_s`, Eqs. (23)–(26)
(`holland1983:eq:23`). -/
structure HasPairProbabilities (X : Ω → AdjArray V Bool) (b : V → K) (P : Measure Ω)
    (m a n : K → K → ℝ) : Prop where
  mutual_eq : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = true} = m (b i) (b j)
  asymmetric_eq : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = false} = a (b i) (b j)
  null_eq : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = false ∧ (X ω).1 j i = false} = n (b i) (b j)

variable {X : Ω → AdjArray V Bool} {b : V → K} {m a n : K → K → ℝ}

/-- **Equations (23)–(27)** (`holland1983:eq:23`). The pair-distributions of a pair-dependent
stochastic blockmodel with one relation are given by `m_rs = m_sr`, `a_rs`, `a_sr` and
`n_rs = n_sr`, which add up to 1. -/
theorem equation23_27 [LinearOrder V] [IsProbabilityMeasure P]
    (hX : IsPairDependentBlockmodel X b P) :
    ∃ m a n : K → K → ℝ, HasPairProbabilities X b P m a n ∧ (∀ r s, m r s = m s r) ∧
      (∀ r s, n r s = n s r) ∧ (∀ r s, 0 ≤ m r s ∧ 0 ≤ a r s ∧ 0 ≤ n r s) ∧
      ∀ r s, m r s + a r s + a s r + n r s = 1 := by
  sorry

/-- For all probabilities of mutual, asymmetric and null pairs that satisfy Eqs. (23)–(27) there is a
pair-dependent stochastic blockmodel that has them. -/
theorem exists_hasPairProbabilities [Fintype V] [LinearOrder V] (b : V → K)
    (hm : ∀ r s, m r s = m s r) (hn : ∀ r s, n r s = n s r)
    (h0 : ∀ r s, 0 ≤ m r s ∧ 0 ≤ a r s ∧ 0 ≤ n r s) (h1 : ∀ r s, m r s + a r s + a s r + n r s = 1) :
    ∃ μ : Measure (AdjArray V Bool), IsProbabilityMeasure μ ∧ IsPairDependentBlockmodel id b μ ∧
      HasPairProbabilities id b μ m a n := by
  sorry

section Fintype

variable [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **Equation (28)** (`holland1983:eq:28`). The distribution of the adjacency matrix of a
pair-dependent stochastic blockmodel with one relation. -/
theorem equation28 [IsProbabilityMeasure P] (hX : IsPairDependentBlockmodel X b P)
    (hp : HasPairProbabilities X b P m a n) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = ∏ r, ∏ s, ∏ i ∈ block b r, ∏ j ∈ block b s with i < j,
      m r s ^ ((x.1 i j).toNat * (x.1 j i).toNat) *
        a r s ^ ((x.1 i j).toNat * (1 - (x.1 j i).toNat)) *
        a s r ^ ((1 - (x.1 i j).toNat) * (x.1 j i).toNat) *
        n r s ^ ((1 - (x.1 i j).toNat) * (1 - (x.1 j i).toNat)) := by
  sorry

/-- `exp (∑_{r ≤ s} ρ_rs M(r, s) + ∑_rs θ_rs X_{++}(r, s))`, the weight of `x` in Eq. (31)
(`holland1983:eq:31`). -/
noncomputable def psbWeight (b : V → K) (ρ θ : K → K → ℝ) (x : AdjArray V Bool) : ℝ :=
  Real.exp (∑ r, ∑ s with r ≤ s, ρ r s * mutuals b x r s + ∑ r, ∑ s, θ r s * ties b x r s)

/-- The probability function of Eq. (31) (`holland1983:eq:31`), with its normalizing constant
`K({ρ_rs, θ_rs})`. -/
noncomputable def psbProb (b : V → K) (ρ θ : K → K → ℝ) (x : AdjArray V Bool) : ℝ :=
  psbWeight b ρ θ x * (∑ y, psbWeight b ρ θ y)⁻¹

/-- **Equation (31)** (`holland1983:eq:31`). With `θ_rs = log (a_rs / n_rs)` (Eq. (29)) and
`ρ_rs = log (m_rs n_rs / (a_rs a_sr))` (Eq. (30)), the distribution of a pair-dependent stochastic
blockmodel with one relation, whose pair probabilities are positive, is an exponential family. -/
theorem equation31 [IsProbabilityMeasure P] (hX : IsPairDependentBlockmodel X b P)
    (hp : HasPairProbabilities X b P m a n) (hm : ∀ r s, m r s = m s r) (hn : ∀ r s, n r s = n s r)
    (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} =
      psbProb b (fun r s ↦ Real.log (m r s * n r s / (a r s * a s r)))
        (fun r s ↦ Real.log (a r s / n r s)) x := by
  sorry

/-- The normalizing constant of Eq. (31): `1 / K` is the product over the dyads of
`1 / n_rs = 1 + exp θ_rs + exp θ_sr + exp (θ_rs + θ_sr + ρ_rs)`. -/
theorem sum_psbWeight (b : V → K) {ρ θ : K → K → ℝ} (hρ : ∀ r s, ρ r s = ρ s r) :
    ∑ y, psbWeight b ρ θ y = ∏ i, ∏ j with i < j, pairNormalizer (ρ (b i) (b j)) θ (b i) (b j) := by
  sorry

/-- **p. 121** (`holland1983:hl-family`). The single-relation pair-dependent stochastic blockmodel is
a special case of the exponential family of Holland and Leinhardt for directed graphs with
pair-level correlations, the one in which the parameters of a dyad depend on the blocks of its
nodes alone. -/
theorem psbProb_eq_dyadProb (b : V → K) {ρ θ : K → K → ℝ} (hρ : ∀ r s, ρ r s = ρ s r)
    (x : AdjArray V Bool) :
    psbProb b ρ θ x = External.HollandLeinhardt1981.dyadProb (fun i j ↦ ρ (b i) (b j))
      (fun i j ↦ θ (b i) (b j)) x.1 := by
  sorry

/-- **Equation (33)** (`holland1983:eq:33`). A stochastic blockmodel with block densities
`π_rs ∈ (0, 1)` is the special case of Eq. (31) with `ρ_rs = 0` and `θ_rs = log (π_rs / (1 - π_rs))`
(Eq. (32)). -/
theorem equation33 [IsProbabilityMeasure P] {π : K → K → ℝ} (hX : IsStochasticBlockmodel X b P)
    (hd : HasBlockDensities X b P π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = psbProb b (fun _ _ ↦ 0) (fun r s ↦ Real.log (π r s / (1 - π r s))) x ∧
      P.real {ω | X ω = x} =
        Real.exp (∑ r, ∑ s, Real.log (π r s / (1 - π r s)) * ties b x r s) *
          ∏ r, ∏ s, (1 - π r s) ^ numPairs b r s := by
  sorry

end Fintype

/-- **Equation (32)** (`holland1983:eq:32`). For the pair probabilities `m_rs = π_rs π_sr`,
`a_rs = π_rs (1 - π_sr)`, `n_rs = (1 - π_rs) (1 - π_sr)` of a stochastic blockmodel, the parameters
of Eqs. (29) and (30) are `ρ_rs = 0` and `θ_rs = log (π_rs / (1 - π_rs))`. -/
theorem equation32 {p q : ℝ} (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    Real.log (p * q * ((1 - p) * (1 - q)) / (p * (1 - q) * (q * (1 - p)))) = 0 ∧
      Real.log (p * (1 - q) / ((1 - p) * (1 - q))) = Real.log (p / (1 - p)) := by
  sorry

/-- **p. 122** (`holland1983:rho-positive`). When `ρ_rs` is positive, and only then, a tie `X_ij = 1`,
`(i, j) ∈ B_r × B_s`, increases the likelihood of observing `X_ji = 1`. -/
theorem rho_pos_iff [IsProbabilityMeasure P] (hp : HasPairProbabilities X b P m a n)
    (hX : ∀ i j, AEMeasurable (fun ω ↦ (X ω).1 i j) P)
    (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) {i j : V} (hij : i ≠ j) :
    0 < Real.log (m (b i) (b j) * n (b i) (b j) / (a (b i) (b j) * a (b j) (b i))) ↔
      P.real {ω | (X ω).1 j i = true} <
        P[|{ω | (X ω).1 i j = true}].real {ω | (X ω).1 j i = true} := by
  sorry

/-- **p. 122** (`holland1983:theta-density`). When `ρ_rs = 0`, the parameter `θ_rs` governs the
density of the pair-block `B_r × B_s`, which is `exp θ_rs / (1 + exp θ_rs)`. -/
theorem density_of_rho_eq_zero (θ : K → K → ℝ) (r s : K) :
    mutualProb 0 θ r s + asymProb 0 θ r s = Real.exp (θ r s) / (1 + Real.exp (θ r s)) := by
  sorry

end Holland1983
