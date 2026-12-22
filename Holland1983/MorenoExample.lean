module

public import Holland1983.DensityEstimation
public import Holland1983.DyadSums
public import Holland1983.External.HollandLeinhardt1981.Moreno

/-! # Section 3, Figure 1: reciprocity explained by a blockmodel -/

@[expose] public section

namespace Holland1983

open Finset External.HollandLeinhardt1981

/-- **p. 118** (`holland1983:unordered-pairs`). The number `M` of mutual dyads, the sum of the
`M(r, s)` (Eq. (36)), is the number of unordered pairs `{i, j}` such that `X_ij = X_ji = 1`,
whatever the blocks. -/
theorem numMutuals_eq_mutualPairs {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K]
    [LinearOrder K] (b : V → K) (x : AdjArray V Bool) : numMutuals b x = mutualPairs x.1 := by
  rw [numMutuals_eq_sum, mutualPairs, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  cases x.1 i j <;> cases x.1 j i <;> simp

/-- The two subgroups of Figure 1: the first three nodes, and the other six. -/
def figure1Blocks (i : Fin 9) : Fin 2 := if i.1 < 3 then 0 else 1

/-- The adjacency matrix of Figure 1 (`holland1983:fig:1`): the members of each subgroup choose the
members of the other subgroup, and only them. -/
def figure1 : AdjArray (Fin 9) Bool :=
  ⟨fun i j ↦ decide (figure1Blocks i ≠ figure1Blocks j), fun i ↦ by simp⟩

/-- **Figure 1** (`holland1983:fig:1`): the out-degrees `X_{i+}` are 6 in the first subgroup and 3
in the second. -/
theorem figure1_outDegree (i : Fin 9) :
    ∑ j, (figure1.1 i j).toNat = if figure1Blocks i = 0 then 6 else 3 := by
  revert i
  decide +kernel

/-- **Figure 1** (`holland1983:fig:1`): `M = 18`, and all the mutual ties are between the two
subgroups. -/
theorem figure1_mutuals :
    numMutuals figure1Blocks figure1 = 18 ∧ mutuals figure1Blocks figure1 0 1 = 18 := by
  decide +kernel

/-- **Figure 1** (`holland1983:fig:1`): the expected number of mutual ties given the out-degrees is
`E(M | X_{i+}) = 567 / 64`, 8.86 to two decimals, about 9. -/
theorem figure1_expected :
    (∑ x ∈ withOutDegrees fun i ↦ ∑ j, (figure1.1 i j).toNat, (mutualPairs x : ℝ)) /
        #(withOutDegrees fun i ↦ ∑ j, (figure1.1 i j).toNat) = 567 / 64 ∧
      |(567 / 64 : ℝ) - 8.86| ≤ 0.005 := by
  refine ⟨?_, by rw [abs_le]; norm_num⟩
  have hd : ∀ i, ∑ j, (figure1.1 i j).toNat ≤ Fintype.card (Fin 9) - 1 := by decide +kernel
  have hs : ∑ i, ∑ j with i < j, (∑ k, (figure1.1 i k).toNat) * ∑ k, (figure1.1 j k).toNat =
      567 := by decide +kernel
  rw [expected_mutualPairs hd]
  simp only [← sum_div, ← Nat.cast_mul, ← Nat.cast_sum, hs, Fintype.card_fin]
  norm_num

/-- **p. 118** (`holland1983:fig:1-explained`): the blockmodel explains all the mutual ties of
Figure 1. In the stochastic blockmodel fitted to it, `M` has mean 18 and variance 0. -/
theorem figure1_explained :
    ∑ r, ∑ s with r ≤ s, meanMutuals figure1Blocks (densityHat figure1Blocks figure1) r s = 18 ∧
      ∑ r, ∑ s with r ≤ s, varMutuals figure1Blocks (densityHat figure1Blocks figure1) r s = 0 := by
  have h1 : densityHat figure1Blocks figure1 0 0 = 0 := by
    rw [densityHat, show ties figure1Blocks figure1 0 0 = 0 by decide +kernel]
    simp
  have h2 : densityHat figure1Blocks figure1 1 1 = 0 := by
    rw [densityHat, show ties figure1Blocks figure1 1 1 = 0 by decide +kernel]
    simp
  have h3 : densityHat figure1Blocks figure1 0 1 = 1 := by
    rw [densityHat, show ties figure1Blocks figure1 0 1 = 18 by decide +kernel,
      show numPairs figure1Blocks 0 1 = 18 by decide +kernel]
    simp
  have h4 : densityHat figure1Blocks figure1 1 0 = 1 := by
    rw [densityHat, show ties figure1Blocks figure1 1 0 = 18 by decide +kernel,
      show numPairs figure1Blocks 1 0 = 18 by decide +kernel]
    simp
  have h5 : numPairs figure1Blocks 0 1 = 18 := by decide +kernel
  simp [sum_filter, Fin.sum_univ_two, meanMutuals, varMutuals, h1, h2, h3, h4, h5]

end Holland1983
