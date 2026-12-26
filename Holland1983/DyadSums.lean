module

public import NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
public import Holland1983.Defs

/-! # Sums over the pairs and the dyads of a blocked set of nodes

Sums and products over the ordered pairs `i ≠ j` and over the dyads `i < j` of nodes, regrouped by
the blocks of the two nodes: over all `(r, s)`, or, for a symmetric summand, over `r ≤ s`. The
statistics `X_{++}(r, s)`, `M(r, s)` and `M` and the numbers `b_rs` arise in this way. -/

@[expose] public section

namespace Holland1983

open Finset

section General

variable {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M]

/-- A product over all ordered pairs is a product over the pairs `i ≤ j`. -/
@[to_additive /-- A sum over all ordered pairs is a sum over the pairs `i ≤ j`. -/]
theorem prod_eq_prod_le (f : ι → ι → M) :
    ∏ i, ∏ j, f i j = ∏ i, ∏ j with i ≤ j, if i = j then f i j else f i j * f j i := by
  have h1 : ∀ i, ∏ j, f i j = f i i * ∏ j with j ≠ i, f i j := by
    intro i
    rw [filter_ne', mul_prod_erase _ _ (mem_univ i)]
  have h2 : ∀ i, (∏ j with i ≤ j, if i = j then f i j else f i j * f j i) =
      f i i * ∏ j with i < j, f i j * f j i := by
    intro i
    have h3 : (univ.filter fun j ↦ i ≤ j) = insert i (univ.filter fun j ↦ i < j) := by
      ext j
      simp [le_iff_eq_or_lt, eq_comm]
    rw [h3, prod_insert (by simp), ite_eq_left rfl]
    congr 1
    exact prod_congr rfl fun j hj ↦ ite_eq_right (mem_filter.1 hj).2.ne
  simp only [h1, h2, prod_mul_distrib, Fintype.prod_ne_eq_prod_lt]

end General

section Blocks

variable {V K M : Type*} [Fintype V] [Fintype K] [CommMonoid M]

/-- A product over the pairs of nodes with the property `p`, regrouped by the blocks of the two
nodes. -/
@[to_additive /-- A sum over the pairs of nodes with the property `p`, regrouped by the blocks of
the two nodes. -/]
theorem prod_pairs_regroup [DecidableEq K] (b : V → K) (p : V → V → Prop)
    [∀ i, DecidablePred (p i)] (f : V → V → M) :
    ∏ i, ∏ j with p i j, f i j =
      ∏ r, ∏ s, ∏ i ∈ block b r, ∏ j ∈ block b s with p i j, f i j := by
  rw [← prod_fiberwise univ b]
  refine prod_congr rfl fun r _ ↦ ?_
  rw [prod_comm (s := univ) (t := block b r)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_fiberwise _ b]
  exact prod_congr rfl fun s _ ↦ prod_congr (by simp only [block, filter_filter, and_comm])
    fun _ _ ↦ rfl

variable [LinearOrder V]

omit [Fintype K] in
/-- For a symmetric factor, the dyads between two different blocks, taken once from each of the
blocks, make up all the pairs between them. -/
@[to_additive /-- For a symmetric summand, the dyads between two different blocks, taken once from
each of the blocks, make up all the pairs between them. -/]
theorem prod_dyads_mixed [DecidableEq K] (b : V → K) {r s : K} (hrs : r ≠ s) {f : V → V → M}
    (hf : ∀ i j, f i j = f j i) :
    (∏ i ∈ block b r, ∏ j ∈ block b s with i < j, f i j) *
        ∏ i ∈ block b s, ∏ j ∈ block b r with i < j, f i j =
      ∏ i ∈ block b r, ∏ j ∈ block b s, f i j := by
  have h1 : ∏ i ∈ block b s, ∏ j ∈ block b r with i < j, f i j =
      ∏ i ∈ block b r, ∏ j ∈ block b s with ¬ i < j, f i j := by
    simp only [prod_filter]
    rw [prod_comm]
    refine prod_congr rfl fun i hi ↦ prod_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := by
      rintro rfl
      exact hrs ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)
    rw [hf j i]
    exact if_congr (by rw [not_lt, hij.symm.le_iff_lt]) rfl rfl
  rw [h1, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ prod_filter_mul_prod_filter_not _ _ _

/-- A product over the dyads of a symmetric factor, regrouped by the pairs `r ≤ s` of blocks: the
dyads `i < j` within a block, and all the pairs between two different blocks. -/
@[to_additive /-- A sum over the dyads of a symmetric summand, regrouped by the pairs `r ≤ s` of
blocks: the dyads `i < j` within a block, and all the pairs between two different blocks. -/]
theorem prod_dyads_regroup [LinearOrder K] (b : V → K) {f : V → V → M}
    (hf : ∀ i j, f i j = f j i) :
    ∏ i, ∏ j with i < j, f i j = ∏ r, ∏ s with r ≤ s,
      if r = s then ∏ i ∈ block b r, ∏ j ∈ block b s with i < j, f i j
      else ∏ i ∈ block b r, ∏ j ∈ block b s, f i j := by
  rw [prod_pairs_regroup b (fun i j ↦ i < j), prod_eq_prod_le]
  refine prod_congr rfl fun r _ ↦ prod_congr rfl fun s _ ↦ ?_
  split_ifs with h
  · rfl
  · exact prod_dyads_mixed b h hf

end Blocks

section Counts

variable {V K : Type*} [Fintype V]

/-- `b_rs` is the number of pairs of distinct nodes in `B_r × B_s`. -/
theorem numPairs_eq_sum_card [DecidableEq V] [DecidableEq K] (b : V → K) (r s : K) :
    numPairs b r s = ∑ i ∈ block b r, #{j ∈ block b s | j ≠ i} := by
  unfold numPairs
  split_ifs with h
  · subst h
    rw [sum_congr rfl fun i hi ↦ show #{j ∈ block b r | j ≠ i} = #(block b r) - 1 by
      rw [filter_ne', card_erase_of_mem hi], sum_const, smul_eq_mul]
  · rw [sum_congr rfl fun i hi ↦ show #{j ∈ block b s | j ≠ i} = #(block b s) by
      rw [filter_true_of_mem]
      rintro j hj rfl
      exact h ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2), sum_const, smul_eq_mul]

theorem numPairs_comm [DecidableEq K] (b : V → K) (r s : K) : numPairs b r s = numPairs b s r := by
  unfold numPairs
  by_cases h : r = s
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_comm]

theorem numDyads_comm [DecidableEq K] (b : V → K) (r s : K) : numDyads b r s = numDyads b s r := by
  unfold numDyads
  by_cases h : r = s
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), numPairs_comm]

variable [LinearOrder V]

/-- `M(r, s) = M(s, r)`. -/
theorem mutuals_comm [DecidableEq K] (b : V → K) (x : AdjArray V Bool) (r s : K) :
    mutuals b x r s = mutuals b x s r := by
  unfold mutuals
  by_cases h : r = s
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sum_comm]
    simp only [mul_comm]

/-- The number of dyads within `B_r` is half the number of its ordered pairs. -/
theorem sum_card_dyads_eq [DecidableEq K] (b : V → K) (r : K) :
    2 * ∑ i ∈ block b r, #{j ∈ block b r | i < j} = numPairs b r r := by
  have h : ∑ i ∈ block b r, #{j ∈ block b r | j < i} =
      ∑ i ∈ block b r, #{j ∈ block b r | i < j} := by
    simp only [card_filter]
    exact sum_comm
  rw [numPairs_eq_sum_card, two_mul]
  nth_rewrite 2 [← h]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← card_union_of_disjoint (disjoint_filter.2 fun j _ h h' ↦ h.asymm h'), ← filter_or]
  exact congrArg card (filter_congr fun j _ ↦ by rw [ne_iff_lt_or_gt, or_comm])

variable [Fintype K] [LinearOrder K]

/-- The number `M` of mutual dyads is the sum of `X_ij X_ji` over the dyads. -/
theorem numMutuals_eq_sum (b : V → K) (x : AdjArray V Bool) :
    numMutuals b x = ∑ i, ∑ j with i < j, (x.1 i j).toNat * (x.1 j i).toNat :=
  (sum_dyads_regroup b fun _ _ ↦ mul_comm _ _).symm

/-- `∑_{r ≤ s} ρ_rs M(r, s)` is the sum of `ρ_rs X_ij X_ji` over the dyads. -/
theorem sum_mul_mutuals (b : V → K) {ρ : K → K → ℝ} (hρ : ∀ r s, ρ r s = ρ s r)
    (x : AdjArray V Bool) :
    ∑ r, ∑ s with r ≤ s, ρ r s * mutuals b x r s =
      ∑ i, ∑ j with i < j, ρ (b i) (b j) * ((x.1 i j).toNat * (x.1 j i).toNat) := by
  rw [sum_dyads_regroup b fun i j ↦ by rw [hρ, mul_comm ((x.1 i j).toNat : ℝ)]]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  unfold mutuals
  split_ifs with h
  · push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [(mem_filter.1 hi).2, (mem_filter.1 (mem_filter.1 hj).1).2]
  · push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]

omit [LinearOrder V] [LinearOrder K] in
/-- `∑_rs θ_rs X_{++}(r, s)` is the sum of `θ_rs X_ij` over the ordered pairs of distinct nodes. -/
theorem sum_mul_ties [DecidableEq V] [DecidableEq K] (b : V → K) (θ : K → K → ℝ)
    (x : AdjArray V Bool) :
    ∑ r, ∑ s, θ r s * ties b x r s =
      ∑ i, ∑ j with j ≠ i, θ (b i) (b j) * (x.1 i j).toNat := by
  rw [sum_pairs_regroup b fun i j ↦ j ≠ i]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  unfold ties
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [(mem_filter.1 hi).2, (mem_filter.1 (mem_filter.1 hj).1).2]

omit [LinearOrder V] [LinearOrder K] in
/-- A product over the ordered pairs of distinct nodes of a factor that depends on their blocks
alone. -/
theorem prod_pairs_blocks [DecidableEq V] [DecidableEq K] (b : V → K) (c : K → K → ℝ) :
    ∏ i, ∏ j with j ≠ i, c (b i) (b j) = ∏ r, ∏ s, c r s ^ numPairs b r s := by
  rw [prod_pairs_regroup b fun i j ↦ j ≠ i]
  refine prod_congr rfl fun r _ ↦ prod_congr rfl fun s _ ↦ ?_
  rw [numPairs_eq_sum_card, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [← prod_const]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [(mem_filter.1 hi).2, (mem_filter.1 (mem_filter.1 hj).1).2]

omit [LinearOrder V] [LinearOrder K] in
/-- A sum over the ordered pairs of distinct nodes of a summand that depends on their blocks
alone. -/
theorem sum_pairs_blocks [DecidableEq V] [DecidableEq K] (b : V → K) (c : K → K → ℝ) :
    ∑ i, ∑ j with j ≠ i, c (b i) (b j) = ∑ r, ∑ s, numPairs b r s * c r s := by
  rw [sum_pairs_regroup b fun i j ↦ j ≠ i]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [numPairs_eq_sum_card, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [(mem_filter.1 hi).2, (mem_filter.1 (mem_filter.1 hj).1).2]

/-- A sum over the dyads of a summand that is symmetric and depends on the blocks of the two nodes
alone. -/
theorem sum_dyads_blocks (b : V → K) {c : K → K → ℝ} (hc : ∀ r s, c r s = c s r) :
    ∑ i, ∑ j with i < j, c (b i) (b j) = ∑ r, ∑ s with r ≤ s, numDyads b r s * c r s := by
  rw [sum_dyads_regroup b fun i j ↦ hc (b i) (b j)]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  unfold numDyads
  split_ifs with h
  · subst h
    rw [← sum_card_dyads_eq, Nat.cast_mul, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero,
      Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [(mem_filter.1 hi).2, (mem_filter.1 (mem_filter.1 hj).1).2]
  · rw [numPairs, ite_eq_right h, sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ show
      c (b i) (b j) = c r s by rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]]
    simp only [sum_const, nsmul_eq_mul]
    push_cast
    ring

end Counts

end Holland1983
