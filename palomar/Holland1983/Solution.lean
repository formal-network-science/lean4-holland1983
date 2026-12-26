module

public import Holland1983.Bayesian
public import Holland1983.BinaryProduct
public import Holland1983.ClosedForm
public import Holland1983.Sampson

/-! # Holland, Laskey, Leinhardt 1983: the proofs of the statements of record

Restates each theorem of `Holland1983.Challenge` word for word, in the namespace
`Holland1983Challenge`, and proves it from the library. -/

@[expose] public section

namespace Holland1983Challenge

open MeasureTheory ProbabilityTheory Finset Filter Topology Holland1983

/-! ### Sections 2 and 3: the two models -/

section Models

variable {V K α β Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Bot α] [MeasurableSpace α]
  [Bot β] [MeasurableSpace β] {b : V → K}

/-- **p. 112**. Nodes in the same block of a stochastic blockmodel are stochastically equivalent. -/
theorem sb_equivalent [Finite V] [DecidableEq V] {X : Ω → AdjArray V α}
    (hX : IsStochasticBlockmodel X b P) {i i' : V} (h : b i = b i') :
    StochasticallyEquivalent X P i i' :=
  Holland1983.sb_equivalent hX h

/-- **Theorem 1**. If `X` is a stochastic blockmodel and `Y_ij = f(X_ij)` for `i ≠ j`, then `Y` is a
stochastic blockmodel with the same node partition. -/
theorem theorem1 {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β} (hX : IsStochasticBlockmodel X b P)
    (f : α → β) (hf : Measurable f) (hY : ∀ ω i j, i ≠ j → (Y ω).1 i j = f ((X ω).1 i j)) :
    IsStochasticBlockmodel Y b P :=
  Holland1983.theorem1 hX f hf hY

/-- **Theorem 2**. If `X` is a pair-dependent stochastic blockmodel and
`(Y_ij, Y_ji) = f(X_ij, X_ji)` for all `i ≠ j`, then `Y` is a pair-dependent stochastic blockmodel
with the same node partition. -/
theorem theorem2 [LinearOrder V] {X : Ω → AdjArray V α} {Y : Ω → AdjArray V β}
    (hX : IsPairDependentBlockmodel X b P) (f : α × α → β × β) (hf : Measurable f)
    (hY : ∀ ω i j, i ≠ j → ((Y ω).1 i j, (Y ω).1 j i) = f ((X ω).1 i j, (X ω).1 j i)) :
    IsPairDependentBlockmodel Y b P :=
  Holland1983.theorem2 hX f hf hY

end Models

section Estimation

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **Equation (8)**. The probability function of a stochastic blockmodel with block densities
`π`. -/
theorem equation8 {X : Ω → AdjArray V Bool} {b : V → K} {π : K → K → ℝ}
    (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) (x : AdjArray V Bool) :
    P.real {ω | X ω = x} = likelihood b x π :=
  Holland1983.equation8 hX hd x

/-- **Equation (12)**. The observed block densities are the maximum likelihood estimates of the
block densities. -/
theorem equation12 (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) : likelihood b x π ≤ likelihood b x (densityHat b x) :=
  Holland1983.equation12 b x hπ

/-- **Definition 6**. A random adjacency matrix with the probability function of Eq. (35) is a
pair-dependent stochastic blockmodel, in which `p_rs(k, l)` is the probability of
`(X_ij, X_ji) = (k, l)` for `i ∈ B_r`, `j ∈ B_s`, `i ≠ j`. -/
theorem isPairDependentBlockmodel_of_sbrProb {X : Ω → AdjArray V Bool} {b : V → K}
    (hX : AEMeasurable X P) {ρ : ℝ} {θ : K → K → ℝ}
    (h : ∀ x, P.real {ω | X ω = x} = sbrProb b ρ θ x) :
    IsPairDependentBlockmodel X b P ∧ ∀ i j, i ≠ j → ∀ k l,
      P.real {ω | (X ω).1 i j = k ∧ (X ω).1 j i = l} = pairProb ρ θ (b i) (b j) k l :=
  Holland1983.isPairDependentBlockmodel_and_pairProb hX h

/-- **Equations (40) and (41)**. The likelihood equations of the stochastic blockmodel with
reciprocity. -/
theorem equation40_41 (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔
      (numMutuals b x : ℝ) = 1 / 2 * ∑ r, ∑ s, numPairs b r s * mutualProb ρ θ r s ∧
        ∀ r s, (ties b x r s : ℝ) =
          numPairs b r s * (mutualProb ρ θ r s + asymProb ρ θ r s) :=
  Holland1983.equation40_41 b x ρ θ

/-- **p. 124**. When maximum likelihood estimates exist, iterative proportional fitting converges
to the fitted table: each cell `(r, s, k, l)` tends to the fitted number of pairs of nodes,
`b_rs p̂_rs(k, l)`. -/
theorem ipfTable_tendsto {b : V → K} {x : AdjArray V Bool} {ρ : ℝ} {θ : K → K → ℝ}
    (h : IsMLE b x ρ θ) (r s : K) (k l : Bool) :
    Tendsto
      (fun n ↦ ipfTable (fun c ↦ (pairTable b x c.1 c.2.1 c.2.2.1 c.2.2.2 : ℝ)) n (r, s, k, l))
      atTop (𝓝 (numPairs b r s * pairProb ρ θ r s k l)) :=
  Holland1983.ipfTable_tendsto h r s k l

/-- **Equations (51)–(54)**. The log-likelihood statistic in terms of the maximum likelihood
estimates. -/
theorem equation51 {b : V → K} {x : AdjArray V Bool} {ρ : ℝ} {θ : K → K → ℝ}
    (h : IsMLE b x ρ θ) :
    logLikelihoodRatio b x =
      ∑ r, ∑ s, pairTable b x r s true true *
          Real.log (mutualProb ρ θ r s / (densityHat b x r s * densityHat b x s r)) +
        2 * ∑ r, ∑ s, pairTable b x r s true false *
          Real.log (asymProb ρ θ r s / (densityHat b x r s * (1 - densityHat b x s r))) +
        ∑ r, ∑ s, pairTable b x r s false false *
          Real.log (nullProb ρ θ r s / ((1 - densityHat b x r s) * (1 - densityHat b x s r))) :=
  Holland1983.equation51 h

/-- **p. 124**. The likelihood equations (40) and (41) cannot be solved in closed form: for some
adjacency matrix on two blocks of three nodes, whose maximum likelihood estimates exist, `exp ρ̂` is
not obtained from the rational numbers by the field operations and roots. -/
theorem no_closed_form :
    ∃ x : AdjArray (Fin 6) Bool, (∃ ρ θ, IsMLE (fun i : Fin 6 ↦ decide (3 ≤ i.1)) x ρ θ) ∧
      ∀ ρ θ, IsMLE (fun i : Fin 6 ↦ decide (3 ≤ i.1)) x ρ θ →
        (Real.exp ρ : ℂ) ∉ solvableByRad ℚ ℂ :=
  Holland1983.no_closed_form

end Estimation

/-! ### The asymptotic distributions -/

section Limits

variable {K : Type*} [Fintype K] [LinearOrder K] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **p. 117**. The statistic of Eq. (16), with the plug-in estimate of the leading-order variance
of `M - M̄` in the denominator, is asymptotically standard normal when the number of blocks is fixed
and the number of nodes tends to infinity. -/
theorem adjustedDeltaM_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ adjustedDeltaM (b n) (X n ω)) atTop Z P P' :=
  Holland1983.adjustedDeltaM_tendsto V hV hX hd hπ hZ

/-- **p. 117**. The statistic `δ_M` of Eq. (16) is not asymptotically standard normal. -/
theorem deltaM_not_tendsto_gaussian (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ¬ TendstoInDistribution (fun n ω ↦ deltaM (b n) (X n ω)) atTop Z P P' :=
  Holland1983.deltaM_not_tendsto_gaussian V hV hX hd hπ hZ

/-- **p. 126**. Under `H₀`, the likelihood ratio statistic is asymptotically distributed as
chi-square with one degree of freedom, the gamma law of shape `1/2` and rate `1/2`, when the number
of blocks is fixed and the number of nodes tends to infinity. -/
theorem logLikelihoodRatio_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {W : Ω' → ℝ} (hW : HasLaw W (gammaMeasure (1 / 2) (1 / 2)) P') :
    TendstoInDistribution (fun n ω ↦ logLikelihoodRatio (b n) (X n ω)) atTop W P P' :=
  Holland1983.logLikelihoodRatio_tendsto V hV hX hd hπ hW

end Limits

/-! ### Section 4: Sampson's data -/

/-- **Figure 5 and p. 131**. For the adjacency matrix of Figure 4, given by the nodes that each node
chooses, with blocks of 7, 7 and 4 nodes: `M = 15`; `δ_M` is 1.046 (printed as 1.048, from rounded
densities); the likelihood maximized over `θ` has its only maximum in `ρ` at a `ρ̂` that is 1.01 to
two decimals; and the likelihood ratio statistic is 3.13. -/
theorem sampson_fit (x : AdjArray (Fin 18) Bool) (b : Fin 18 → Fin 3)
    (hx : ∀ i j, x.1 i j = decide (j ∈ (![[1, 2, 4, 14], [2, 4, 5], [1, 6, 7], [1, 2, 4], [1, 3, 5],
      [1, 6, 10], [2, 3, 4], [8, 9, 12], [7, 10, 15], [7, 8, 12], [7, 8, 11], [7, 9, 12],
      [7, 9, 13], [9, 11, 12], [1, 12, 17], [8, 14, 16, 17], [9, 15, 17], [9, 15, 16]] i :
        List (Fin 18))))
    (hb : ∀ i, b i = if i.1 < 7 then 0 else if i.1 < 14 then 1 else 2) :
    numMutuals b x = 15 ∧ |deltaM b x - 1.046| ≤ 0.0005 ∧
      (∃ ρ : ℝ, |ρ - 1.01| ≤ 0.005 ∧ ∀ ρ', ρ' ≠ ρ →
        ⨆ θ, Real.log (sbrProb b ρ' θ x) < ⨆ θ, Real.log (sbrProb b ρ θ x)) ∧
      |logLikelihoodRatio b x - 3.13| ≤ 0.005 :=
  Holland1983.sampson_summary x b hx hb

/-! ### Section 5 -/

section Discussion

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [LinearOrder V]

/-- **p. 133**. Stochastic blockmodels, with or without reciprocation, are not closed under the
binary product of two relations. -/
theorem not_closed_under_product (hV : 4 ≤ Fintype.card V) (b : V → K) :
    (∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsStochasticBlockmodel id b μ ∧ ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧
          ¬ IsPairDependentBlockmodel binaryProduct c μ) ∧
    ∃ μ : Measure (AdjArray V (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      IsPairDependentBlockmodel id b μ ∧ ¬ IsStochasticBlockmodel id b μ ∧
      ∀ {K' : Type} (c : V → K'),
        ¬ IsStochasticBlockmodel binaryProduct c μ ∧
          ¬ IsPairDependentBlockmodel binaryProduct c μ :=
  Holland1983.not_closed_under_product hV b

variable [Fintype K] [LinearOrder K]

/-- **p. 136**. The posterior probabilities of the block memberships in the Bayesian stochastic
blockmodel. The assignment `c` of the nodes to the blocks, the block densities `p` and the uniform
variables `U_ij` are independent, node `i` is in block `j` with probability `λ_j`, `p` has the
priors of type L or U, and `X_ij = 1` if `U_ij ≤ p_kl` for `i ∈ B_k`, `j ∈ B_l`, `i ≠ j`. -/
theorem posterior_eq_cond [MeasurableSpace K] [MeasurableSingletonClass K] {lam : K → ℝ}
    {L : K → K → Bool} {β : ℝ} {ν : Measure K} [IsProbabilityMeasure ν]
    (hν : ∀ j, ν.real {j} = lam j) (hβ : 0 < β) {c : Ω → V → K} {p : Ω → K × K → ℝ}
    {U : Ω → V × V → ℝ} {X : Ω → AdjArray V Bool}
    (h : HasLaw (fun ω ↦ (c ω, p ω, U ω))
      ((Measure.pi fun _ : V ↦ ν).prod
        ((Measure.pi fun e : K × K ↦ densityPrior β (L e.1 e.2)).prod
          (Measure.pi fun _ : V × V ↦ volume.restrict (Set.Icc 0 1)))) P)
    (hX : ∀ ω i j, i ≠ j → ((X ω).1 i j = true ↔ U ω (i, j) ≤ p ω (c ω i, c ω j)))
    (x : AdjArray V Bool) (i : V) (j : K) :
    P[|{ω | X ω = x}].real {ω | c ω i = j} = posterior lam L β x i j :=
  Holland1983.posterior_eq_cond_of_generated hν hβ h hX x i j

end Discussion

end Holland1983Challenge
