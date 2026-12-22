module

public import Holland1983.Reciprocity
public import Holland1983.Basic.Probability.ExponentialFamily

/-! # Section 3.2: estimation in the stochastic blockmodel with reciprocity

The maximum likelihood estimates are the values of the parameters for which the sufficient
statistics, the number `M` of mutual pairs and the numbers of ties `X_{++}(r, s)`, equal their
expected values, which gives the likelihood equations (40) and (41). -/

@[expose] public section

namespace Holland1983

open Finset

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **p. 123** (`holland1983:mle-moment`). The maximum likelihood estimates of the parameters `ρ` and
`θ` of a stochastic blockmodel with reciprocity are the values for which the sufficient statistics
`M` and `X_{++}(r, s)` equal their expected values. -/
theorem isMLE_iff_moments (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔ (numMutuals b x : ℝ) = ∑ y, sbrProb b ρ θ y * numMutuals b y ∧
      ∀ r s, (ties b x r s : ℝ) = ∑ y, sbrProb b ρ θ y * ties b y r s := by
  sorry

/-- **Equation (38)** (`holland1983:eq:38`). The expected value of `M`. The factor `1 / 2` enters
because each dyad is counted twice. -/
theorem equation38 (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    ∑ y, sbrProb b ρ θ y * numMutuals b y = 1 / 2 * ∑ r, ∑ s, numPairs b r s * mutualProb ρ θ r s := by
  sorry

/-- **Equation (39)** (`holland1983:eq:39`). The expected value of `X_{++}(r, s)`. -/
theorem equation39 (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    ∑ y, sbrProb b ρ θ y * ties b y r s =
      numPairs b r s * (mutualProb ρ θ r s + asymProb ρ θ r s) := by
  sorry

/-- **Equations (40) and (41)** (`holland1983:eq:40`). The likelihood equations: `ρ` and `θ` are
maximum likelihood estimates if and only if `M = ½ ∑_rs b_rs m_rs` and
`X_{++}(r, s) = b_rs (m_rs + a_rs)` for all `r`, `s`. -/
theorem equation40_41 (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔
      (numMutuals b x : ℝ) = 1 / 2 * ∑ r, ∑ s, numPairs b r s * mutualProb ρ θ r s ∧
        ∀ r s, (ties b x r s : ℝ) =
          numPairs b r s * (mutualProb ρ θ r s + asymProb ρ θ r s) := by
  sorry

/-- The maximum likelihood estimates are unique: `ρ̂` if there are two nodes, and `θ̂_rs`, and so
`m̂_rs`, `â_rs` and `n̂_rs`, for each pair-block that has pairs. -/
theorem isMLE_unique {b : V → K} {x : AdjArray V Bool} {ρ ρ' : ℝ} {θ θ' : K → K → ℝ}
    (h : IsMLE b x ρ θ) (h' : IsMLE b x ρ' θ') :
    (2 ≤ Fintype.card V → ρ = ρ') ∧ ∀ r s, numPairs b r s ≠ 0 → θ r s = θ' r s := by
  sorry

/-- If all the nodes are in one block, the likelihood equations (40) and (41) have a solution in
closed form: `m̂ = 2 M / b₁₁`, `â = (X_{++} - 2 M) / b₁₁` and `n̂ = 1 - m̂ - 2 â`. -/
theorem closed_form_of_one_block [Unique K] {b : V → K} {x : AdjArray V Bool} {ρ : ℝ}
    {θ : K → K → ℝ} (hb : numPairs b default default ≠ 0) (h : IsMLE b x ρ θ) :
    mutualProb ρ θ default default =
        2 * numMutuals b x / numPairs b default default ∧
      asymProb ρ θ default default =
        (ties b x default default - 2 * numMutuals b x) / numPairs b default default ∧
      nullProb ρ θ default default =
        1 - (2 * ties b x default default - 2 * numMutuals b x) / numPairs b default default := by
  sorry

end Holland1983
