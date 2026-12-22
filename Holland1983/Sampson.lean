module

public import Holland1983.LikelihoodRatio

/-! # Section 4: Sampson's monastery data

The adjacency matrix of Figure 4, the liking relation among 18 monks, with the blocks of White,
Boorman and Breiger, the worksheet of Figure 5 for `δ_M`, and the fit of the stochastic blockmodel
with reciprocity. The nodes `1, …, 18` and the blocks `1, 2, 3` of the paper are `0, …, 17` and
`0, 1, 2` here. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

/-- The nodes that each node chooses, by the rows of Figure 4. -/
def sampsonChoices : Fin 18 → List (Fin 18) :=
  ![[1, 2, 4, 14],
    [2, 4, 5],
    [1, 6, 7],
    [1, 2, 4],
    [1, 3, 5],
    [1, 6, 10],
    [2, 3, 4],
    [8, 9, 12],
    [7, 10, 15],
    [7, 8, 12],
    [7, 8, 11],
    [7, 9, 12],
    [7, 9, 13],
    [9, 11, 12],
    [1, 12, 17],
    [8, 14, 16, 17],
    [9, 15, 17],
    [9, 15, 16]]

/-- The adjacency matrix of Figure 4 (`holland1983:fig:4`): the positive responses of the monks to
the "like" criterion. -/
def sampson : AdjArray (Fin 18) Bool :=
  ⟨fun i j ↦ decide (j ∈ sampsonChoices i), by decide⟩

/-- The blocks of White, Boorman and Breiger, of 7, 7 and 4 nodes, shown by the dashed lines of
Figure 4. -/
def sampsonBlocks (i : Fin 18) : Fin 3 := if i.1 < 7 then 0 else if i.1 < 14 then 1 else 2

/-- **Figure 4** (`holland1983:fig:4`): the marginal sums `X_{i+}` and `X_{+j}`, and the number of ties,
56. -/
theorem figure4_margins :
    (fun i ↦ ∑ j, (sampson.1 i j).toNat) = ![4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3] ∧
      (fun j ↦ ∑ i, (sampson.1 i j).toNat) = ![0, 6, 4, 2, 4, 2, 2, 6, 4, 6, 2, 2, 5, 1, 2, 3, 2, 3] ∧
      ∑ i, ∑ j, (sampson.1 i j).toNat = 56 := by
  sorry

/-- **Figure 5** (`holland1983:fig:5`): the numbers of pairs `b_rs` and of ties `X_{++}(r, s)`, and the
number of mutual dyads, `M = 15`. -/
theorem figure5_counts :
    (Matrix.of fun r s ↦ numPairs sampsonBlocks r s) = !![42, 49, 28; 49, 42, 28; 28, 28, 12] ∧
      (Matrix.of fun r s ↦ ties sampsonBlocks sampson r s) = !![19, 2, 1; 0, 20, 1; 1, 4, 8] ∧
      numMutuals sampsonBlocks sampson = 15 := by
  sorry

/-- **Figure 5** (`holland1983:fig:5-densities`): the block densities `π̂_rs`, to the three decimals of
the worksheet. -/
theorem figure5_densities (r s : Fin 3) :
    |densityHat sampsonBlocks sampson r s -
      !![0.452, 0.041, 0.036; 0.000, 0.476, 0.036; 0.036, 0.143, 0.667] r s| ≤ 0.0005 := by
  sorry

/-- **Figure 5** (`holland1983:fig:5-worksheet`): with the densities rounded to three decimals, the
products and the sums of the worksheet are the printed ones to 4 decimals, up to the rounding of the
intermediate results: `M̄ = 11.8975` and `V̄ = 8.7544`. -/
theorem figure5_worksheet (π : Fin 3 → Fin 3 → ℝ)
    (hπ : π = !![0.452, 0.041, 0.036; 0.000, 0.476, 0.036; 0.036, 0.143, 0.667]) :
    |∑ r, ∑ s with r ≤ s, meanMutuals sampsonBlocks π r s - 11.8975| ≤ 0.002 ∧
      |∑ r, ∑ s with r ≤ s, varMutuals sampsonBlocks π r s - 8.7544| ≤ 0.002 := by
  sorry

/-- **Figure 5** (`holland1983:fig:5-delta`): the value of `δ_M` for Sampson's data, printed as 1.048,
which the worksheet computes from rounded densities, is 1.046 to three decimals. -/
theorem sampson_deltaM : |deltaM sampsonBlocks sampson - 1.046| ≤ 0.0005 := by
  sorry

/-- **p. 131** (`holland1983:delta-not-significant`): referred to a table of the standard normal, a
value of 1.048 does not warrant rejection at the 5 % level. -/
theorem gaussian_tail_deltaM : 0.05 < (gaussianReal 0 1).real (Set.Ici 1.048) := by
  sorry

/-- The value of the statistic with the variance of `M - M̄` for Sampson's data is 1.774 to three
decimals. -/
theorem sampson_adjustedDeltaM : |adjustedDeltaM sampsonBlocks sampson - 1.774| ≤ 0.0005 := by
  sorry

/-- For Sampson's data the likelihood of the stochastic blockmodel with reciprocity has no maximum at
finite parameters, because there are no ties from the second block to the first. -/
theorem sampson_not_isMLE (ρ : ℝ) (θ : Fin 3 → Fin 3 → ℝ) : ¬ IsMLE sampsonBlocks sampson ρ θ := by
  sorry

/-- **p. 131** (`holland1983:sbr-fit`). The fit of the stochastic blockmodel with reciprocity to
Sampson's data yields `ρ̂ = 1.01`: the likelihood maximized over `θ` has its only maximum in `ρ` at a
`ρ̂` that is 1.01 to two decimals, which corresponds to less than a three-fold increase in the odds
of `X_ij = 1` due to `X_ji = 1`. -/
theorem sampson_fit :
    ∃ ρ : ℝ, |ρ - 1.01| ≤ 0.005 ∧ Real.exp ρ < 3 ∧ ∀ ρ', ρ' ≠ ρ →
      ⨆ θ, Real.log (sbrProb sampsonBlocks ρ' θ sampson) <
        ⨆ θ, Real.log (sbrProb sampsonBlocks ρ θ sampson) := by
  sorry

/-- **p. 131** (`holland1983:sbr-llr`). The likelihood ratio statistic for testing `ρ = 0` in the
stochastic blockmodel with reciprocity is 3.13 for Sampson's data. -/
theorem sampson_llr : |logLikelihoodRatio sampsonBlocks sampson - 3.13| ≤ 0.005 := by
  sorry

/-- **p. 131** (`holland1983:llr-not-significant`). The value 3.13 is less than the usual significance
levels for the chi-square distribution on one degree of freedom: larger values have probability more
than 5 %. -/
theorem chiSquared_tail_llr : 0.05 < (gammaMeasure (1 / 2) (1 / 2)).real (Set.Ici 3.13) := by
  sorry

/-- **p. 131** (`holland1983:p1-odds`). For the value 3.14 of `ρ̂` that the paper quotes from Holland
and Leinhardt's fit of the `p₁` distribution, the odds of `X_ij = 1` are about 23 times higher when
`X_ji = 1` than when `X_ji = 0`. -/
theorem exp_p1_estimate : |Real.exp 3.14 - 23| ≤ 0.5 := by
  sorry

/-- **p. 132** (`holland1983:one-mutual-off-diagonal`). Except for the pair `(9, 16)`, the mutual
choices occur within the diagonal blocks. -/
theorem sampson_mutual_offDiagonal (i j : Fin 18) (hij : i < j) :
    (sampson.1 i j = true ∧ sampson.1 j i = true ∧ sampsonBlocks i ≠ sampsonBlocks j) ↔
      i = 8 ∧ j = 15 := by
  sorry

/-- **p. 132** (`holland1983:zero-column`). The column of node 1 is zero, and it is the only one. -/
theorem sampson_zero_column (j : Fin 18) : (∀ i, sampson.1 i j = false) ↔ j = 0 := by
  sorry

end Holland1983
