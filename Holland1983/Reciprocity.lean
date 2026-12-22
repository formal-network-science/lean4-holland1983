module

public import Holland1983.PairDependent

/-! # Section 3.1: the stochastic blockmodel with reciprocity

The stochastic blockmodel with reciprocity (SBR) restricts the parameters `ρ_rs` of the
pair-dependent stochastic blockmodel to one number `ρ` (Eq. (34), Definition 6). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

section Parameters

variable {K : Type*}

/-- The probabilities of Eqs. (23)–(26) in the parameters `ρ`, `θ` are positive and add up to 1. -/
theorem pairProb_pos_sum (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    0 < mutualProb ρ θ r s ∧ 0 < asymProb ρ θ r s ∧ 0 < asymProb ρ θ s r ∧ 0 < nullProb ρ θ r s ∧
      mutualProb ρ θ r s + asymProb ρ θ r s + asymProb ρ θ s r + nullProb ρ θ r s = 1 := by
  sorry

/-- The probabilities `mutualProb`, `asymProb` and `nullProb` have the parameters `ρ`, `θ` in the
sense of Eqs. (29) and (30). -/
theorem log_pairProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    Real.log (asymProb ρ θ r s / nullProb ρ θ r s) = θ r s ∧
      Real.log (mutualProb ρ θ r s * nullProb ρ θ r s / (asymProb ρ θ r s * asymProb ρ θ s r)) =
        ρ := by
  sorry

/-- Positive probabilities `m`, `a`, `a'`, `n` that satisfy Eqs. (23)–(27) and, with the parameters
of Eqs. (29) and (30), Eq. (34), are the ones with the parameters `ρ`, `θ`. -/
theorem eq_pairProb {m a n : K → K → ℝ} {ρ : ℝ}
    (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) (hn : ∀ r s, n r s = n s r)
    (h1 : ∀ r s, m r s + a r s + a s r + n r s = 1)
    (hρ : ∀ r s, Real.log (m r s * n r s / (a r s * a s r)) = ρ) (r s : K) :
    m r s = mutualProb ρ (fun r s ↦ Real.log (a r s / n r s)) r s ∧
      a r s = asymProb ρ (fun r s ↦ Real.log (a r s / n r s)) r s ∧
      n r s = nullProb ρ (fun r s ↦ Real.log (a r s / n r s)) r s := by
  sorry

/-- **p. 131** (`holland1983:odds-ratio`). The parameter `ρ` is a log-odds ratio: the odds of
`X_ij = 1` are `exp ρ` times higher when `X_ji = 1` than when `X_ji = 0`. -/
theorem odds_ratio (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    mutualProb ρ θ r s / asymProb ρ θ s r =
      Real.exp ρ * (asymProb ρ θ r s / nullProb ρ θ r s) := by
  sorry

/-- **p. 123** (`holland1983:cliquing`). Cliquing cannot be explained by the additive model of
Eq. (37). If the densities `m_rs + a_rs` of the diagonal pair-blocks of two blocks are higher than
those of the off-diagonal ones, then `θ_rr + θ_ss > θ_rs + θ_sr`, while the two sides are equal in
an additive model. -/
theorem cliquing (ρ : ℝ) (θ : K → K → ℝ) {r s : K} {d : ℝ}
    (hrr : d < mutualProb ρ θ r r + asymProb ρ θ r r)
    (hss : d < mutualProb ρ θ s s + asymProb ρ θ s s)
    (hrs : mutualProb ρ θ r s + asymProb ρ θ r s ≤ d)
    (hsr : mutualProb ρ θ s r + asymProb ρ θ s r ≤ d) :
    θ r s + θ s r < θ r r + θ s s ∧ ¬ ∃ (t : ℝ) (α β : K → ℝ), ∀ r s, θ r s = t + α r + β s := by
  sorry

/-- **p. 123** (`holland1983:cliquing-larger`). When cliques are present, `θ_rr` is larger than would
be predicted by the additive model that agrees with `θ` on the other pair-blocks of `r` and `s`. -/
theorem cliquing_larger (ρ : ℝ) (θ : K → K → ℝ) {r s : K} {d t : ℝ} {α β : K → ℝ}
    (hrr : d < mutualProb ρ θ r r + asymProb ρ θ r r)
    (hss : d < mutualProb ρ θ s s + asymProb ρ θ s s)
    (hrs : mutualProb ρ θ r s + asymProb ρ θ r s ≤ d)
    (hsr : mutualProb ρ θ s r + asymProb ρ θ s r ≤ d)
    (hs : θ s s = t + α s + β s) (h : θ r s = t + α r + β s) (h' : θ s r = t + α s + β r) :
    t + α r + β r < θ r r := by
  sorry

end Parameters

section Model

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K] {X : Ω → AdjArray V Bool} {b : V → K}

/-- **Equation (34)** (`holland1983:eq:34`). The probability function of Eq. (35) is that of Eq. (31)
with the parameters `ρ_rs` restricted to `ρ_rs = ρ`. -/
theorem equation34 (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    sbrProb b ρ θ x = psbProb b (fun _ _ ↦ ρ) θ x := by
  sorry

/-- The function of Eq. (35) is a probability function. -/
theorem sbrProb_pos_sum (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    (∀ x, 0 < sbrProb b ρ θ x) ∧ ∑ x, sbrProb b ρ θ x = 1 := by
  sorry

/-- The probability function of Eq. (35) is a product over the dyads. -/
theorem sbrProb_eq_prod (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    sbrProb b ρ θ x = ∏ i, ∏ j with i < j, pairProb ρ θ (b i) (b j) (x.1 i j) (x.1 j i) := by
  sorry

/-- A random adjacency matrix with the probability function of Eq. (35) is a pair-dependent
stochastic blockmodel, with the pair probabilities `mutualProb`, `asymProb` and `nullProb`. -/
theorem isPairDependentBlockmodel_of_sbrProb (hX : AEMeasurable X P) {ρ : ℝ} {θ : K → K → ℝ}
    (h : ∀ x, P.real {ω | X ω = x} = sbrProb b ρ θ x) :
    IsPairDependentBlockmodel X b P ∧
      HasPairProbabilities X b P (mutualProb ρ θ) (asymProb ρ θ) (nullProb ρ θ) := by
  sorry

/-- For all parameters `ρ`, `θ` there is a stochastic blockmodel with reciprocity that has them. -/
theorem exists_isReciprocalBlockmodel (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    ∃ μ : Measure (AdjArray V Bool), IsProbabilityMeasure μ ∧ IsReciprocalBlockmodel id b μ ∧
      ∀ x, μ.real {x} = sbrProb b ρ θ x := by
  sorry

/-- A pair-dependent stochastic blockmodel with positive pair probabilities that satisfies Eq. (34),
`ρ_rs = ρ` for all `r`, `s`, is a stochastic blockmodel with reciprocity. -/
theorem isReciprocalBlockmodel_of_pairProbabilities (hX : IsPairDependentBlockmodel X b P)
    {m a n : K → K → ℝ} (hp : HasPairProbabilities X b P m a n) (hm : ∀ r s, m r s = m s r)
    (hn : ∀ r s, n r s = n s r) (h0 : ∀ r s, 0 < m r s ∧ 0 < a r s ∧ 0 < n r s) {ρ : ℝ}
    (hρ : ∀ r s, Real.log (m r s * n r s / (a r s * a s r)) = ρ) :
    IsReciprocalBlockmodel X b P := by
  sorry

/-- **p. 121** (`holland1983:one-more-parameter`). The stochastic blockmodel with reciprocity has one
parameter more than the stochastic blockmodel: its probability functions with `ρ = 0` are those of
the stochastic blockmodels with block densities in `(0, 1)`. -/
theorem sbrProb_zero (b : V → K) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    sbrProb b 0 θ x =
      likelihood b x fun r s ↦ Real.exp (θ r s) / (1 + Real.exp (θ r s)) := by
  sorry

/-- **p. 121** (`holland1983:identifiable`). The parameters of the stochastic blockmodel with
reciprocity are determined by its probability function: `ρ` if there are two nodes, and `θ_rs` for
each pair-block that has pairs. -/
theorem sbrProb_injective (b : V → K) {ρ ρ' : ℝ} {θ θ' : K → K → ℝ}
    (h : sbrProb b ρ θ = sbrProb b ρ' θ') :
    (2 ≤ Fintype.card V → ρ = ρ') ∧ ∀ r s, numPairs b r s ≠ 0 → θ r s = θ' r s := by
  sorry

/-- **p. 123** (`holland1983:p1-special-case`). With the restriction `θ_rs = θ + α_r + β_s` of
Eq. (37) (`holland1983:eq:37`), the stochastic blockmodel with reciprocity is a special case of the
`p₁` distribution of Holland and Leinhardt, with the productivity `α` and the attractiveness `β` of a
node depending on its block alone. -/
theorem p1_special_case (b : V → K) (ρ t : ℝ) (α β : K → ℝ) (x : AdjArray V Bool) :
    sbrProb b ρ (fun r s ↦ t + α r + β s) x =
      External.HollandLeinhardt1981.p1Prob ρ t (fun i ↦ α (b i)) (fun j ↦ β (b j)) x.1 := by
  sorry

end Model

end Holland1983
