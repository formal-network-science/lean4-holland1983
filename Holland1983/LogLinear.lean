module

public import Holland1983.ReciprocityEstimation
public import Holland1983.External.FienbergWasserman1981.ProportionalFitting

/-! # Section 3.2: the log-linear model of Fienberg and Wasserman

The directed graph as a `t × t × 2 × 2` contingency table `Y`, Eqs. (42)–(45), whose margins are the
sufficient statistics of the stochastic blockmodel with reciprocity, Eqs. (46)–(48), and the maximum
likelihood estimates as the limit of iterative proportional fitting. -/

@[expose] public section

namespace Holland1983

open Finset Filter Topology

section Table

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- **Equations (42)–(45)** (`holland1983:eq:42`). The entries of the table `Y` are the sums over the
pairs `i ∈ B_r`, `j ∈ B_s`, `i ≠ j`, of `(1 - X_ij)(1 - X_ji)`, `(1 - X_ij) X_ji`, `X_ij (1 - X_ji)` and
`X_ij X_ji`. -/
theorem equation42_45 (b : V → K) (x : AdjArray V Bool) (r s : K) :
    pairTable b x r s false false = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (1 - (x.1 i j).toNat) * (1 - (x.1 j i).toNat) ∧
      pairTable b x r s false true = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (1 - (x.1 i j).toNat) * (x.1 j i).toNat ∧
      pairTable b x r s true false = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (x.1 i j).toNat * (1 - (x.1 j i).toNat) ∧
      pairTable b x r s true true = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (x.1 i j).toNat * (x.1 j i).toNat := by
  sorry

/-- The entries of the table `Y` for the pair-block `B_r × B_s` add up to `b_rs`. -/
theorem sum_pairTable (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ∑ k, ∑ l, pairTable b x r s k l = numPairs b r s := by
  sorry

/-- The two ways in which `Y` counts a pair: `Y(r, s, k, l) = Y(s, r, l, k)`. -/
theorem pairTable_symm (b : V → K) (x : AdjArray V Bool) (r s : K) (k l : Bool) :
    pairTable b x r s k l = pairTable b x s r l k := by
  sorry

/-- **Equation (47)** (`holland1983:eq:47`). The ties `X_{++}(r, s)` are the margin `Y(r, s, 1, +)`. -/
theorem equation47 (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ties b x r s = ∑ k, pairTable b x r s true k := by
  sorry

/-- **Equation (48)** (`holland1983:eq:48`). The ties `X_{++}(s, r)` are the margin `Y(r, s, +, 1)`. -/
theorem equation48 (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ties b x s r = ∑ k, pairTable b x r s k true := by
  sorry

end Table

section Fit

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **Equation (46)** (`holland1983:eq:46`). Twice the number of mutual dyads is the margin
`Y(+, +, 1, 1)`. -/
theorem equation46 (b : V → K) (x : AdjArray V Bool) :
    2 * numMutuals b x = ∑ r, ∑ s, pairTable b x r s true true := by
  sorry

/-- The expected table `b_rs p_rs(k, l)` for the parameters `ρ`, `θ`: `b_rs m_rs`, `b_rs a_rs`,
`b_rs a_sr` and `b_rs n_rs`. -/
noncomputable def expectedTable (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) (k l : Bool) : ℝ :=
  numPairs b r s * pairProb ρ θ r s k l

/-- The expected table is log-linear, without the interaction of the dimensions 3 and 4 with the
dimensions 1 and 2: it is a product of functions of the margins `[34]`, `[123]` and `[124]`. -/
theorem expectedTable_logLinear (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) (k l : Bool) :
    expectedTable b ρ θ r s k l =
      Real.exp (ρ * (k.toNat * l.toNat)) *
        (numPairs b r s / pairNormalizer ρ θ r s * Real.exp (θ r s * k.toNat)) *
        Real.exp (θ s r * l.toNat) := by
  sorry

/-- **p. 125** (`holland1983:loglinear-fit`). The maximum likelihood estimates `m̂_rs`, `â_rs`, `â_sr`
and `n̂_rs` are found by fitting the log-linear model that satisfies Eqs. (46)–(48): `ρ` and `θ` are
maximum likelihood estimates if and only if the expected table has the margins `[34]`, `[123]` and
`[124]` of `Y`. -/
theorem isMLE_iff_margins (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔
      (∀ k l, ∑ r, ∑ s, expectedTable b ρ θ r s k l = ∑ r, ∑ s, (pairTable b x r s k l : ℝ)) ∧
      (∀ r s k, ∑ l, expectedTable b ρ θ r s k l = ∑ l, (pairTable b x r s k l : ℝ)) ∧
      ∀ r s l, ∑ k, expectedTable b ρ θ r s k l = ∑ k, (pairTable b x r s k l : ℝ) := by
  sorry

/-- **p. 124** (`holland1983:ipf`). The maximum likelihood estimates of a stochastic blockmodel with
reciprocity are found by iterative proportional fitting of the margins `[34]`, `[123]` and `[124]` of
the table `Y`: the fitted tables converge to `b_rs m̂_rs`, `b_rs â_rs`, `b_rs â_sr` and
`b_rs n̂_rs`. -/
theorem ipfTable_tendsto {b : V → K} {x : AdjArray V Bool} {ρ : ℝ} {θ : K → K → ℝ}
    (h : IsMLE b x ρ θ) (r s : K) (k l : Bool) :
    Tendsto (fun n ↦ ipfTable (fun c ↦ (pairTable b x c.1 c.2.1 c.2.2.1 c.2.2.2 : ℝ)) n (r, s, k, l))
      atTop (𝓝 (numPairs b r s * pairProb ρ θ r s k l)) := by
  sorry

/-- Iterative proportional fitting of the margins `[34]`, `[123]` and `[124]` of the table `Y`
converges, to a table with the margins of `Y`, whether or not the maximum likelihood estimates
exist. -/
theorem ipfTable_converges (b : V → K) (x : AdjArray V Bool) :
    ∃ f : K → K → Bool → Bool → ℝ,
      (∀ r s k l, Tendsto
        (fun n ↦ ipfTable (fun c ↦ (pairTable b x c.1 c.2.1 c.2.2.1 c.2.2.2 : ℝ)) n (r, s, k, l))
        atTop (𝓝 (f r s k l))) ∧
      (∑ r, ∑ s, f r s true true = 2 * numMutuals b x) ∧
      (∀ r s, ∑ l, f r s true l = ties b x r s) ∧ ∀ r s, ∑ k, f r s k true = ties b x s r := by
  sorry

end Fit

end Holland1983
