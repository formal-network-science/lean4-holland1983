module

public import Holland1983.DensityEstimation
public import Holland1983.Basic.Probability.BoundedCentralLimit

import Mathlib.Probability.Independence.Integration

/-! # Section 2: the measure `δ_M` of the tendency toward reciprocity, Eq. (16)

The statistic `δ_M = (M - M̄) / √V̄` divides `M - M̄` by the estimated standard deviation of `M`. As
`M̄` is estimated from the same data, `M - M̄` varies less than `M`: its variance is the sum over
the dyads of `π_rs (1 - π_rs) π_sr (1 - π_sr)`. The statistic with this variance, `adjustedDeltaM`,
is asymptotically standard normal; `δ_M` is not. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace ReciprocityStatistic

section Dyads

/-- The sum of a symmetric function over the pairs `i < j` is half its sum over the pairs
`j ≠ i`. -/
theorem sum_lt_eq_half {ι : Type*} [LinearOrder ι] (A : Finset ι) {G : ι → ι → ℝ}
    (hG : ∀ i j, G i j = G j i) :
    ∑ i ∈ A, ∑ j ∈ A with i < j, G i j = 1 / 2 * ∑ i ∈ A, ∑ j ∈ A with j ≠ i, G i j := by
  have h1 : ∑ i ∈ A, ∑ j ∈ A with j ≠ i, G i j =
      ∑ i ∈ A, ∑ j ∈ A with i < j, G i j + ∑ i ∈ A, ∑ j ∈ A with j < i, G i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', h.not_gt]
    · simp [h]
    · simp [h, h.ne, h.not_gt]
  have h2 : ∑ i ∈ A, ∑ j ∈ A with j < i, G i j = ∑ i ∈ A, ∑ j ∈ A with i < j, G i j := by
    simp only [sum_filter]
    rw [sum_comm]
    simp only [hG]
  rw [h1, h2]
  ring

/-- A sum over `r ≤ s` in which the terms with `r = s` count one half is half the sum over all
`r`, `s`. -/
theorem sum_le_eq_half {K : Type*} [Fintype K] [LinearOrder K] {H : K → K → ℝ}
    (hH : ∀ r s, H r s = H s r) :
    ∑ r, ∑ s with r ≤ s, (if r = s then 1 / 2 * H r s else H r s) =
      1 / 2 * ∑ r, ∑ s, H r s := by
  have h1 : ∑ r, ∑ s with r ≤ s, (if r = s then 1 / 2 * H r s else H r s) =
      ∑ r, ∑ s with r < s, H r s + ∑ r, 1 / 2 * H r r := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    have : (univ.filter fun s ↦ r ≤ s) = insert r (univ.filter fun s ↦ r < s) := by
      ext s; simp [le_iff_eq_or_lt, eq_comm]
    rw [this, sum_insert (by simp), ite_eq_left rfl, add_comm]
    congr 1
    refine sum_congr rfl fun s hs ↦ ite_eq_right (by simpa using (mem_filter.1 hs).2.ne)
  have h2 : ∑ r, ∑ s, H r s = ∑ r, ∑ s with s ≠ r, H r s + ∑ r, H r r := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_filter_add_sum_filter_not univ (fun s ↦ s ≠ r)]
    congr 1
    simp [filter_eq']
  rw [h1, h2, sum_lt_eq_half univ hH, ← mul_sum]
  ring

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- A sum over the ordered pairs of distinct nodes, by pair-blocks. -/
theorem sum_pairs (b : V → K) (F : K → K → V → V → ℝ) :
    ∑ i, ∑ j with j ≠ i, F (b i) (b j) i j =
      ∑ r, ∑ s, ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, F r s i j := by
  rw [← sum_fiberwise univ b]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← sum_fiberwise (univ.filter fun j ↦ j ≠ i) b]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [block, filter_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [(mem_filter.1 hi).2, (mem_filter.1 (mem_filter.1 hj).1).2]

/-- A sum over the dyads, by pair-blocks: every dyad is in the two sums of the pair-blocks `(r, s)`
and `(s, r)`. -/
theorem sum_dyads (b : V → K) {F : K → K → V → V → ℝ} (hF : ∀ r s i j, F r s i j = F s r j i) :
    ∑ i, ∑ j with i < j, F (b i) (b j) i j =
      1 / 2 * ∑ r, ∑ s, ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, F r s i j := by
  rw [sum_lt_eq_half univ fun i j ↦ hF (b i) (b j) i j, sum_pairs]

omit [Fintype K] in
/-- `b_rs` as a sum over the pairs of the pair-block. -/
theorem numPairs_eq_sum (b : V → K) (r s : K) :
    (numPairs b r s : ℝ) = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, 1 := by
  simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [numPairs]
  split_ifs with h
  · subst h
    have : ∀ i ∈ block b r, (#{j ∈ block b r | j ≠ i} : ℝ) = ((#(block b r) - 1 : ℕ) : ℝ) := by
      intro i hi
      rw [filter_ne', card_erase_of_mem hi]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    push_cast
    rfl
  · have : ∀ i ∈ block b r, (#{j ∈ block b s | j ≠ i} : ℝ) = #(block b s) := by
      intro i hi
      rw [filter_true_of_mem]
      rintro j hj rfl
      simp only [block, mem_filter, mem_univ, true_and] at hi hj
      exact h (hi.symm.trans hj)
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    push_cast
    rfl

omit [LinearOrder V] [Fintype K] in
/-- `b_rs = b_sr`. -/
theorem numPairs_symm (b : V → K) (r s : K) : numPairs b r s = numPairs b s r := by
  by_cases h : r = s
  · rw [h]
  · rw [numPairs, numPairs, ite_eq_right h, ite_eq_right (Ne.symm h), mul_comm]

omit [Fintype K] in
/-- `X_{++}(r, s) = b_rs π̂_rs`, also for a pair-block without pairs. -/
theorem numPairs_mul_densityHat (b : V → K) (x : AdjArray V Bool) (r s : K) :
    numPairs b r s * densityHat b x r s = ties b x r s := by
  by_cases h : numPairs b r s = 0
  · have := ties_le_numPairs b x r s
    rw [h] at this
    simp [h, Nat.le_zero.1 this]
  · rw [densityHat, mul_div_cancel₀]
    exact Nat.cast_ne_zero.2 h

omit [Fintype K] in
/-- The ties of a pair-block, as a sum over its pairs `(j, i)` in the order `i ∈ B_s`, `j ∈ B_r`. -/
theorem ties_eq_sum_swap (b : V → K) (x : AdjArray V Bool) (r s : K) :
    (ties b x s r : ℝ) = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, ((x.1 j i).toNat : ℝ) := by
  rw [ties]
  push_cast
  simp only [sum_filter]
  rw [sum_comm]
  simp only [ne_comm]

/-- `M` as a sum over the pair-blocks. -/
theorem numMutuals_eq (b : V → K) (x : AdjArray V Bool) :
    (numMutuals b x : ℝ) = 1 / 2 * ∑ r, ∑ s, ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
      ((x.1 i j).toNat : ℝ) * (x.1 j i).toNat := by
  rw [← sum_le_eq_half, numMutuals]
  · push_cast
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [mutuals]
    split_ifs with h
    · subst h
      rw [← sum_lt_eq_half (block b r)
        (G := fun i j ↦ ((x.1 i j).toNat : ℝ) * (x.1 j i).toNat) fun i j ↦ mul_comm _ _]
      push_cast
      rfl
    · push_cast
      refine sum_congr rfl fun i hi ↦ ?_
      rw [filter_true_of_mem]
      rintro j hj rfl
      simp only [block, mem_filter, mem_univ, true_and] at hi hj
      exact h (hi.symm.trans hj)
  · intro r s
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [ne_comm, mul_comm]

omit [LinearOrder V] in
/-- The mean of `M`, as a sum over all the pair-blocks. -/
theorem sum_meanMutuals (b : V → K) (π : K → K → ℝ) :
    ∑ r, ∑ s with r ≤ s, meanMutuals b π r s =
      1 / 2 * ∑ r, ∑ s, numPairs b r s * (π r s * π s r) := by
  rw [← sum_le_eq_half fun r s ↦ by rw [numPairs_symm, mul_comm (π r s)]]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [meanMutuals]
  split_ifs with h
  · subst h; ring
  · ring

omit [LinearOrder V] in
/-- The variance of `M`, as a sum over all the pair-blocks. -/
theorem sum_varMutuals (b : V → K) (π : K → K → ℝ) :
    ∑ r, ∑ s with r ≤ s, varMutuals b π r s =
      1 / 2 * ∑ r, ∑ s, numPairs b r s * (π r s * π s r * (1 - π r s * π s r)) := by
  rw [← sum_le_eq_half fun r s ↦ by rw [numPairs_symm, mul_comm (π r s)]]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [varMutuals]
  split_ifs with h
  · subst h; ring
  · ring

omit [LinearOrder V] in
/-- The adjusted variance, as a sum over all the pair-blocks. -/
theorem adjustedVariance_eq (b : V → K) (π : K → K → ℝ) :
    adjustedVariance b π =
      1 / 2 * ∑ r, ∑ s, numPairs b r s * (π r s * (1 - π r s) * (π s r * (1 - π s r))) := by
  rw [← sum_le_eq_half fun r s ↦ by rw [numPairs_symm, mul_comm (π r s * _)], adjustedVariance]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [numDyads]
  split_ifs with h
  · subst h; ring
  · ring

/-- The sum over the dyads of the products of the ties centred at the numbers `π`. -/
theorem sum_centred (b : V → K) (x : AdjArray V Bool) (π : K → K → ℝ) :
    ∑ i, ∑ j with i < j, (((x.1 i j).toNat : ℝ) - π (b i) (b j)) *
        (((x.1 j i).toNat : ℝ) - π (b j) (b i)) =
      numMutuals b x - 1 / 2 * ∑ r, ∑ s, numPairs b r s *
        (densityHat b x r s * π s r + π r s * densityHat b x s r - π r s * π s r) := by
  rw [sum_dyads b (F := fun r s i j ↦ (((x.1 i j).toNat : ℝ) - π r s) *
    (((x.1 j i).toNat : ℝ) - π s r)) fun r s i j ↦ mul_comm _ _, numMutuals_eq, ← mul_sub,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  have h1 : (numPairs b r s : ℝ) * (densityHat b x r s * π s r + π r s * densityHat b x s r -
      π r s * π s r) = ties b x r s * π s r + π r s * ties b x s r -
        numPairs b r s * (π r s * π s r) := by
    rw [← numPairs_mul_densityHat, ← numPairs_mul_densityHat, numPairs_symm b s r]
    ring
  rw [h1, ties_eq_sum_swap b x r s, numPairs_eq_sum, ties]
  push_cast
  simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

end Dyads


section Deviation

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- `∑_rs b_rs (π̂_rs - π_rs)²`, the squared distance of the observed block densities to `π`. -/
noncomputable def deviation (b : V → K) (x : AdjArray V Bool) (π : K → K → ℝ) : ℝ :=
  ∑ r, ∑ s, numPairs b r s * (densityHat b x r s - π r s) ^ 2

/-- Replacing the observed block densities by the numbers `π` changes `M - M̄` by at most half the
squared distance. -/
theorem abs_sub_sum_centred_le (b : V → K) (x : AdjArray V Bool) (π : K → K → ℝ) :
    |((numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s) -
      ∑ i, ∑ j with i < j, (((x.1 i j).toNat : ℝ) - π (b i) (b j)) *
        (((x.1 j i).toNat : ℝ) - π (b j) (b i))| ≤ 1 / 2 * deviation b x π := by
  have h : ((numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s) -
      ∑ i, ∑ j with i < j, (((x.1 i j).toNat : ℝ) - π (b i) (b j)) *
        (((x.1 j i).toNat : ℝ) - π (b j) (b i)) =
      -(1 / 2 * ∑ r, ∑ s, numPairs b r s *
        ((densityHat b x r s - π r s) * (densityHat b x s r - π s r))) := by
    rw [sum_centred, sum_meanMutuals, sub_sub_sub_cancel_left, ← mul_sub, ← mul_neg,
      ← sum_sub_distrib, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    ring
  have hsymm : ∑ r, ∑ s, (numPairs b r s : ℝ) * (densityHat b x s r - π s r) ^ 2 =
      deviation b x π := by
    rw [sum_comm, deviation]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [numPairs_symm]
  rw [h, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |∑ r, ∑ s, (numPairs b r s : ℝ) *
        ((densityHat b x r s - π r s) * (densityHat b x s r - π s r))|
      ≤ ∑ r, ∑ s, (1 / 2 * (numPairs b r s * (densityHat b x r s - π r s) ^ 2) +
          1 / 2 * (numPairs b r s * (densityHat b x s r - π s r) ^ 2)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, Nat.abs_cast, mul_left_comm (1 / 2 : ℝ), mul_left_comm (1 / 2 : ℝ), ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        generalize densityHat b x r s - π r s = u
        generalize densityHat b x s r - π s r = v
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
    _ = deviation b x π := by
        simp only [sum_add_distrib, ← mul_sum]
        rw [hsymm, deviation]
        ring

/-- The number of ordered pairs of distinct nodes. -/
theorem sum_numPairs (b : V → K) :
    ∑ r, ∑ s, (numPairs b r s : ℝ) = Fintype.card V * (Fintype.card V - 1) := by
  simp only [numPairs_eq_sum]
  rw [← sum_pairs b fun _ _ _ _ ↦ (1 : ℝ)]
  simp only [sum_const, nsmul_eq_mul, mul_one, filter_ne', card_erase_of_mem (mem_univ _),
    card_univ]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · simp [h]
  · rw [Nat.cast_pred h]

/-- When `π` is replaced by the observed block densities, a sum `½ ∑_rs b_rs v(π_rs, π_sr)`, with
`v` of Lipschitz constant 1 in each variable, changes by at most the square root of the product of
the number of ordered pairs and the squared distance. -/
theorem sq_half_sum_sub_le (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) {v : ℝ → ℝ → ℝ}
    (hv : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ p' ∈ Set.Icc (0 : ℝ) 1,
      ∀ q' ∈ Set.Icc (0 : ℝ) 1, |v p q - v p' q'| ≤ |p - p'| + |q - q'|) :
    (1 / 2 * ∑ r, ∑ s, numPairs b r s * v (densityHat b x r s) (densityHat b x s r) -
      1 / 2 * ∑ r, ∑ s, numPairs b r s * v (π r s) (π s r)) ^ 2 ≤
      (∑ r, ∑ s, (numPairs b r s : ℝ)) * deviation b x π := by
  have h1 : |1 / 2 * ∑ r, ∑ s, numPairs b r s * v (densityHat b x r s) (densityHat b x s r) -
      1 / 2 * ∑ r, ∑ s, numPairs b r s * v (π r s) (π s r)| ≤
      ∑ r, ∑ s, numPairs b r s * |densityHat b x r s - π r s| := by
    have hsymm : ∑ r, ∑ s, (numPairs b r s : ℝ) * |densityHat b x s r - π s r| =
        ∑ r, ∑ s, numPairs b r s * |densityHat b x r s - π r s| := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
      rw [numPairs_symm]
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : |∑ r, (∑ s, numPairs b r s * v (densityHat b x r s) (densityHat b x s r) -
        ∑ s, numPairs b r s * v (π r s) (π s r))| ≤
        ∑ r, ∑ s, (numPairs b r s * |densityHat b x r s - π r s| +
          numPairs b r s * |densityHat b x s r - π s r|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
      rw [← mul_sub, abs_mul, Nat.abs_cast, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hv _ (densityHat_mem_Icc b x r s) _
        (densityHat_mem_Icc b x s r) _ (hπ r s) _ (hπ s r)) (Nat.cast_nonneg _)
    simp only [sum_add_distrib, hsymm] at h2
    linarith
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
  rw [deviation]
  simp only [← Fintype.sum_prod_type']
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ ↦ by positivity) fun e _ ↦ le_of_eq ?_
  rw [mul_pow, sq_abs]
  ring

private lemma abs_mul_one_sub_sub_le {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : |p * (1 - p) - q * (1 - q)| ≤ |p - q| := by
  have h : p * (1 - p) - q * (1 - q) = (p - q) * (1 - p - q) := by ring
  rw [h, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [hp.2, hq.2]
  · linarith [hp.1, hq.1]

private lemma abs_mul_sub_mul_le {p q p' q' : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) : |p * q - p' * q'| ≤ |p - p'| + |q - q'| := by
  have h : p * q - p' * q' = (p - p') * q + p' * (q - q') := by ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hq.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hq.2
  · rw [abs_mul, abs_of_nonneg hp'.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hp'.2

private lemma mul_one_sub_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * (1 - p) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hp.1 (sub_nonneg.2 hp.2), by nlinarith [hp.1, hp.2]⟩

/-- The distance of the fitted adjusted variance to the adjusted variance. -/
theorem sq_adjustedVariance_sub_le (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    (adjustedVariance b (densityHat b x) - adjustedVariance b π) ^ 2 ≤
      (∑ r, ∑ s, (numPairs b r s : ℝ)) * deviation b x π := by
  rw [adjustedVariance_eq, adjustedVariance_eq]
  exact sq_half_sum_sub_le b x hπ (v := fun p q ↦ p * (1 - p) * (q * (1 - q)))
    fun p hp q hq p' hp' q' hq' ↦ (abs_mul_sub_mul_le (mul_one_sub_mem_Icc hq)
      (mul_one_sub_mem_Icc hp')).trans
        (add_le_add (abs_mul_one_sub_sub_le hp hp') (abs_mul_one_sub_sub_le hq hq'))

/-- The distance of the fitted variance of `M` to the variance of `M`. -/
theorem sq_sum_varMutuals_sub_le (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    (∑ r, ∑ s with r ≤ s, varMutuals b (densityHat b x) r s -
      ∑ r, ∑ s with r ≤ s, varMutuals b π r s) ^ 2 ≤
      (∑ r, ∑ s, (numPairs b r s : ℝ)) * deviation b x π := by
  rw [sum_varMutuals, sum_varMutuals]
  exact sq_half_sum_sub_le b x hπ (v := fun p q ↦ p * q * (1 - p * q))
    fun p hp q hq p' hp' q' hq' ↦ (abs_mul_one_sub_sub_le
      ⟨mul_nonneg hp.1 hq.1, (mul_le_of_le_one_left hq.1 hp.2).trans hq.2⟩
      ⟨mul_nonneg hp'.1 hq'.1, (mul_le_of_le_one_left hq'.1 hp'.2).trans hq'.2⟩).trans
        (abs_mul_sub_mul_le hq hp')

end Deviation

section Moments

variable {V K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → AdjArray V Bool} {b : V → K} {π : K → K → ℝ}

/-- The mean of a function of a tie. -/
theorem integral_tie (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) {i j : V}
    (hij : i ≠ j) (f : Bool → ℝ) :
    ∫ ω, f ((X ω).1 i j) ∂P = π (b i) (b j) * f true + (1 - π (b i) (b j)) * f false := by
  obtain ⟨π', -, hd', h⟩ := equation4 hX
  have h1 : π' (b i) (b j) = π (b i) (b j) := (hd' i j hij).symm.trans (hd i j hij)
  have hm := hX.aemeasurable_apply i j
  have hz : ∀ z, (P.map fun ω ↦ (X ω).1 i j).real {z} =
      if z then π (b i) (b j) else 1 - π (b i) (b j) := by
    intro z
    rw [map_measureReal_apply_of_aemeasurable hm (measurableSet_singleton z), ← h1]
    exact h i j hij z
  rw [← integral_map (f := f) hm (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype (.of_finite), Fintype.sum_bool, hz, hz]
  simp

/-- The tie from `i` to `j` minus its mean. -/
noncomputable def centredTie (X : Ω → AdjArray V Bool) (b : V → K) (π : K → K → ℝ) (i j : V)
    (ω : Ω) : ℝ :=
  (((X ω).1 i j).toNat : ℝ) - π (b i) (b j)

omit [IsProbabilityMeasure P] in
/-- The centred ties are measurable. -/
theorem aemeasurable_centredTie (hX : IsStochasticBlockmodel X b P) (i j : V) :
    AEMeasurable (centredTie X b π i j) P :=
  (measurable_of_finite fun z : Bool ↦ (z.toNat : ℝ) - π (b i) (b j)).comp_aemeasurable
    (hX.aemeasurable_apply i j)

omit [MeasurableSpace Ω] in
/-- The centred ties are at most 1 in absolute value. -/
theorem abs_centredTie_le (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (i j : V) (ω : Ω) :
    |centredTie X b π i j ω| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hπ (b i) (b j)
  rw [centredTie, abs_le]
  cases (X ω).1 i j <;> simp <;> constructor <;> linarith

/-- The centred ties have mean 0. -/
theorem integral_centredTie (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    {i j : V} (hij : i ≠ j) : ∫ ω, centredTie X b π i j ω ∂P = 0 := by
  refine (integral_tie hX hd hij fun z ↦ (z.toNat : ℝ) - π (b i) (b j)).trans ?_
  simp
  ring

/-- The variance of a tie. -/
theorem integral_centredTie_sq (hX : IsStochasticBlockmodel X b P)
    (hd : HasBlockDensities X b P π) {i j : V} (hij : i ≠ j) :
    ∫ ω, centredTie X b π i j ω ^ 2 ∂P = π (b i) (b j) * (1 - π (b i) (b j)) := by
  refine (integral_tie hX hd hij fun z ↦ ((z.toNat : ℝ) - π (b i) (b j)) ^ 2).trans ?_
  simp
  ring

variable [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

omit [MeasurableSpace Ω] [LinearOrder K] [Fintype K] in
/-- A sum over the dyads as a sum over a type. -/
theorem sum_dyads_subtype (f : V → V → ℝ) :
    ∑ i, ∑ j with i < j, f i j = ∑ e : {e : V × V // e.1 < e.2}, f e.1.1 e.1.2 := by
  rw [← Finset.sum_subtype (univ.filter fun e : V × V ↦ e.1 < e.2) (by simp)
    fun e : V × V ↦ f e.1 e.2]
  simp only [sum_filter]
  rw [← Fintype.sum_prod_type']

omit [Fintype K] in
/-- A sum over the pairs of a pair-block as a sum over a type. -/
theorem sum_pairBlock_subtype (b : V → K) (r s : K) (f : V → V → ℝ) :
    ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, f i j =
      ∑ e : {e : V × V // e.1 ≠ e.2} with b e.1.1 = r ∧ b e.1.2 = s, f e.1.1 e.1.2 := by
  rw [sum_filter, ← Finset.sum_subtype (univ.filter fun e : V × V ↦ e.1 ≠ e.2) (by simp)
    fun e : V × V ↦ if b e.1 = r ∧ b e.2 = s then f e.1 e.2 else 0]
  simp only [sum_filter, block]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with h1
  · refine sum_congr rfl fun j _ ↦ ?_
    by_cases h2 : b j = s <;> by_cases h3 : i = j <;> simp [h1, h2, h3, eq_comm]
  · simp [h1]

omit [Fintype K] in
/-- The mean squared error of an observed block density. -/
theorem integral_densityHat_sub_sq (hX : IsStochasticBlockmodel X b P)
    (hd : HasBlockDensities X b P π) (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (r s : K) :
    numPairs b r s * ∫ ω, (densityHat b (X ω) r s - π r s) ^ 2 ∂P ≤ 1 / 4 := by
  have hmem : ∀ e : {e : V × V // e.1 ≠ e.2}, MemLp (centredTie X b π e.1.1 e.1.2) 2 P := fun e ↦
    .of_bound (aemeasurable_centredTie hX _ _).aestronglyMeasurable 1
      (.of_forall fun ω ↦ abs_centredTie_le hπ _ _ ω)
  -- the number of ties minus its mean is the sum of the centred ties
  have hsum : ∀ ω, numPairs b r s * (densityHat b (X ω) r s - π r s) =
      ∑ e : {e : V × V // e.1 ≠ e.2} with b e.1.1 = r ∧ b e.1.2 = s,
        centredTie X b π e.1.1 e.1.2 ω := by
    intro ω
    rw [mul_sub, numPairs_mul_densityHat, numPairs_eq_sum, sum_mul, ties]
    push_cast
    simp only [sum_mul, one_mul]
    simp only [← sum_sub_distrib]
    rw [sum_pairBlock_subtype b r s fun i j ↦ (((X ω).1 i j).toNat : ℝ) - π r s]
    refine sum_congr rfl fun e he ↦ ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 he
    rw [centredTie, h1, h2]
  have hvar : Var[∑ e : {e : V × V // e.1 ≠ e.2} with b e.1.1 = r ∧ b e.1.2 = s,
      centredTie X b π e.1.1 e.1.2; P] = numPairs b r s * (π r s * (1 - π r s)) := by
    rw [IndepFun.variance_sum fun e _ ↦ hmem e]
    · have h1 : ∀ e ∈ univ.filter fun e : {e : V × V // e.1 ≠ e.2} ↦ b e.1.1 = r ∧ b e.1.2 = s,
          Var[centredTie X b π e.1.1 e.1.2; P] = π r s * (1 - π r s) := by
        intro e he
        obtain ⟨-, h1, h2⟩ := mem_filter.1 he
        rw [variance_of_integral_eq_zero (aemeasurable_centredTie hX _ _)
          (integral_centredTie hX hd e.2)]
        refine (integral_centredTie_sq hX hd e.2).trans ?_
        rw [h1, h2]
      rw [sum_congr rfl h1, numPairs_eq_sum, sum_mul]
      simp only [sum_mul, one_mul]
      rw [sum_pairBlock_subtype b r s fun _ _ ↦ π r s * (1 - π r s)]
    · intro e _ e' _ hne
      exact (hX.indep.indepFun hne).comp
        (measurable_of_finite fun z : Bool ↦ (z.toNat : ℝ) - π (b e.1.1) (b e.1.2))
        (measurable_of_finite fun z : Bool ↦ (z.toNat : ℝ) - π (b e'.1.1) (b e'.1.2))
  rw [variance_of_integral_eq_zero] at hvar
  · have h2 : ∫ ω, ((numPairs b r s : ℝ) * (densityHat b (X ω) r s - π r s)) ^ 2 ∂P =
        numPairs b r s * (π r s * (1 - π r s)) := by
      rw [← hvar]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [hsum, Finset.sum_apply]
    simp only [mul_pow, integral_const_mul] at h2
    rcases Nat.eq_zero_or_pos (numPairs b r s) with h0 | h0
    · rw [h0]; norm_num
    · have h0' : (0 : ℝ) < numPairs b r s := Nat.cast_pos.2 h0
      have h3 : numPairs b r s * ∫ ω, (densityHat b (X ω) r s - π r s) ^ 2 ∂P =
          π r s * (1 - π r s) := by
        refine mul_left_cancel₀ h0'.ne' ?_
        rw [← h2]; ring
      rw [h3]
      nlinarith [sq_nonneg (π r s - 1 / 2)]
  · exact Finset.aemeasurable_sum _ fun e _ ↦ aemeasurable_centredTie hX _ _
  · simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun e _ ↦ (hmem e).integrable one_le_two]
    exact sum_eq_zero fun e _ ↦ integral_centredTie hX hd e.2

omit [IsProbabilityMeasure P] [LinearOrder V] [Fintype K] [LinearOrder K] in
/-- Every statistic of the random adjacency matrix is measurable. -/
theorem aemeasurable_comp (hX : IsStochasticBlockmodel X b P) (f : AdjArray V Bool → ℝ) :
    AEMeasurable (fun ω ↦ f (X ω)) P :=
  (measurable_of_finite f).comp_aemeasurable hX.aemeasurable

omit [LinearOrder V] [Fintype K] [LinearOrder K] in
/-- Every statistic of the random adjacency matrix is integrable. -/
theorem integrable_comp (hX : IsStochasticBlockmodel X b P) (f : AdjArray V Bool → ℝ) :
    Integrable (fun ω ↦ f (X ω)) P := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun x ↦ |f x|).bddAbove
  exact .of_bound (aemeasurable_comp hX f).aestronglyMeasurable C
    (.of_forall fun ω ↦ hC ⟨X ω, rfl⟩)

/-- The mean of the squared distance of the observed block densities to the block densities is at
most a constant that depends on the number of blocks alone. -/
theorem integral_deviation_le (hX : IsStochasticBlockmodel X b P)
    (hd : HasBlockDensities X b P π) (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    ∫ ω, deviation b (X ω) π ∂P ≤ Fintype.card K ^ 2 / 4 := by
  simp only [deviation]
  rw [integral_finsetSum _ fun r _ ↦ integrable_comp hX fun x ↦
    ∑ s, numPairs b r s * (densityHat b x r s - π r s) ^ 2]
  have : ∀ r, ∫ ω, ∑ s, numPairs b r s * (densityHat b (X ω) r s - π r s) ^ 2 ∂P =
      ∑ s, numPairs b r s * ∫ ω, (densityHat b (X ω) r s - π r s) ^ 2 ∂P := by
    intro r
    rw [integral_finsetSum _ fun s _ ↦ integrable_comp hX fun x ↦
      numPairs b r s * (densityHat b x r s - π r s) ^ 2]
    simp only [integral_const_mul]
  simp only [this]
  refine (sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦
    integral_densityHat_sub_sq hX hd hπ r s).trans_eq ?_
  simp
  ring

end Moments

end ReciprocityStatistic

section Algebra

open ReciprocityStatistic

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- `M - M̄` is the sum over the dyads of the products of the centred ties,
`(X_ij - π̂_rs) (X_ji - π̂_sr)`. -/
theorem numMutuals_sub_mean (b : V → K) (x : AdjArray V Bool) :
    (numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s =
      ∑ i, ∑ j with i < j, (((x.1 i j).toNat : ℝ) - densityHat b x (b i) (b j)) *
        (((x.1 j i).toNat : ℝ) - densityHat b x (b j) (b i)) := by
  rw [sum_centred, sum_meanMutuals]
  congr 2
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  ring

omit [LinearOrder V] in
/-- The adjusted variance is at most the variance of `M`. -/
theorem adjustedVariance_le (b : V → K) {π : K → K → ℝ} (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) :
    adjustedVariance b π ≤ ∑ r, ∑ s with r ≤ s, varMutuals b π r s := by
  rw [adjustedVariance_eq, sum_varMutuals]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by norm_num)
  obtain ⟨h1, h2⟩ := hπ r s
  obtain ⟨h3, h4⟩ := hπ s r
  have h5 := mul_nonneg h1 h3
  have h6 : (1 - π r s) * (1 - π s r) ≤ 1 - π r s * π s r := by
    nlinarith [mul_nonneg h1 (sub_nonneg.2 h4), mul_nonneg h3 (sub_nonneg.2 h2)]
  calc π r s * (1 - π r s) * (π s r * (1 - π s r)) =
        π r s * π s r * ((1 - π r s) * (1 - π s r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 h5

end Algebra

namespace ReciprocityStatistic

section Asymptotics

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']

/-- Events contained in events whose probability tends to 0 have a probability that tends to 0. -/
theorem tendsto_prob_zero_mono {A B : ∀ n, Set (Ω n)}
    (hB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 0)) (h : ∀ᶠ n in atTop, A n ⊆ B n) :
    Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    (h.mono fun _ hn ↦ measureReal_mono hn) hB

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- The probability that one of two events occurs tends to 0 if their probabilities do. -/
theorem tendsto_prob_zero_union {A B : ∀ n, Set (Ω n)}
    (hA : Tendsto (fun n ↦ (P n).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (P n).real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (A n ∪ B n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_union_le _ _)
    (by simpa using hA.add hB)

/-- A sequence that converges in distribution is eventually below every sequence that tends to
infinity, with probability tending to 1. -/
theorem tendsto_prob_le_abs {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ (P n).real {ω | g n ≤ |X n ω|}) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨B, -, hB⟩ :=
    ProbabilityTheory.TendstoInDistribution.exists_bound hX (half_pos hε)
  filter_upwards [hB, hg.eventually_ge_atTop B] with n h1 h2
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  have : (P n).real {ω | g n ≤ |X n ω|} ≤ (P n).real {ω | B ≤ |X n ω|} :=
    measureReal_mono fun ω hω ↦ h2.trans hω
  linarith

/-- If `S / √w` converges in distribution to `Z`, `A / a` to 1 in probability and `w / a` to `κ`,
for numbers `w` and `a` that are eventually positive, then `S / √A` converges in distribution to
`√κ Z`. -/
theorem tendsto_div_sqrt {S A : ∀ n, Ω n → ℝ} {w a : ℕ → ℝ} {κ : ℝ} {Z : Ω' → ℝ}
    (hS : TendstoInDistribution (fun n ω ↦ S n ω / √(w n)) atTop Z P P')
    (hSm : ∀ n, AEMeasurable (S n) (P n)) (hAm : ∀ n, AEMeasurable (A n) (P n))
    (hA : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω / a n - 1|}) atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, 0 < w n) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hκ : Tendsto (fun n ↦ w n / a n) atTop (𝓝 κ)) :
    TendstoInDistribution (fun n ω ↦ S n ω / √(A n ω)) atTop (fun ω ↦ √κ * Z ω) P P' := by
  have hR := tendstoInDistribution_mul_of_tendsto_const
    (R := fun n ω ↦ √(w n / a n) * (√(A n ω / a n))⁻¹) (c := √κ) hS
    (fun n ↦ (((hAm n).div_const _).sqrt.inv).const_mul _) fun ε hε ↦ by
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ √p.1 * (√p.2)⁻¹) (κ, 1) := by
        refine (Real.continuous_sqrt.comp continuous_fst).continuousAt.mul
          (ContinuousAt.inv₀ (Real.continuous_sqrt.comp continuous_snd).continuousAt ?_)
        simp
      obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε hε
      refine tendsto_prob_zero_mono (hA δ hδ) ?_
      filter_upwards [Metric.tendsto_nhds.1 hκ δ hδ] with n hn ω hω
      by_contra hlt
      have h1 := @h (w n / a n, A n ω / a n) (by
        rw [Prod.dist_eq]
        exact max_lt hn (by simpa [Real.dist_eq] using hlt))
      simp only [Real.dist_eq, Real.sqrt_one, inv_one, mul_one] at h1
      exact absurd hω (not_le.2 h1)
  refine tendstoInDistribution_of_sub_tendsto_zero hR (fun n ↦ (hSm n).div (hAm n).sqrt)
    fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hw, ha] with n hwn han
  have : {ω | ε ≤ |S n ω / √(A n ω) -
      √(w n / a n) * (√(A n ω / a n))⁻¹ * (S n ω / √(w n))|} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    have h1 : √(w n) ≠ 0 := (Real.sqrt_pos.2 hwn).ne'
    have h2 : √(a n) ≠ 0 := (Real.sqrt_pos.2 han).ne'
    have h3 : √(w n / a n) * (√(A n ω / a n))⁻¹ * (S n ω / √(w n)) = S n ω / √(A n ω) := by
      rw [Real.sqrt_div hwn.le, Real.sqrt_div' _ han.le, inv_div, div_mul_div_cancel₀ h2,
        div_mul_div_comm, mul_comm (√(A n ω)), mul_div_mul_left _ _ h1]
    rw [Set.mem_ofPred_eq, h3, sub_self, abs_zero] at hω
    exact absurd hω (not_le.2 hε)
  rw [this, measureReal_empty]

variable {K : Type*} [Fintype K] [LinearOrder K] {V : ℕ → Type*} [∀ n, Fintype (V n)]
  [∀ n, LinearOrder (V n)] {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}

omit [∀ n, LinearOrder (V n)] in
/-- The adjusted variance is at least a constant times the number of ordered pairs of nodes. -/
theorem exists_mul_le_adjustedVariance (b : ∀ n, V n → K) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) :
    ∃ c > 0, ∀ n, c * ∑ r, ∑ s, (numPairs (b n) r s : ℝ) ≤ adjustedVariance (b n) π := by
  obtain ⟨c, hc, h⟩ := exists_pos_forall_le
    (f := fun e : K × K ↦ π e.1 e.2 * (1 - π e.1 e.2) * (π e.2 e.1 * (1 - π e.2 e.1))) fun e ↦
      mul_pos (mul_pos (hπ _ _).1 (sub_pos.2 (hπ _ _).2))
        (mul_pos (hπ _ _).1 (sub_pos.2 (hπ _ _).2))
  refine ⟨1 / 2 * c, by positivity, fun n ↦ ?_⟩
  rw [adjustedVariance_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [mul_sum]
  refine sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h (r, s)) (Nat.cast_nonneg _)

/-- The adjusted variance tends to infinity with the number of nodes. -/
theorem tendsto_adjustedVariance (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ adjustedVariance (b n) π) atTop atTop := by
  obtain ⟨c, hc, h⟩ := exists_mul_le_adjustedVariance b hπ
  refine tendsto_atTop_mono h ?_
  simp only [sum_numPairs]
  have hV' : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hV
  exact (hV'.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ hV')).const_mul_atTop hc

/-- The squared distance of the observed block densities to the block densities is below every
sequence that tends to infinity, with probability tending to 1. -/
theorem tendsto_prob_le_deviation (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ (P n).real {ω | g n ≤ deviation (b n) (X n ω) π}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((tendsto_inv_atTop_zero.comp hg).const_mul (Fintype.card K ^ 2 / 4 : ℝ) |>.trans_eq
      (by rw [mul_zero]))
  filter_upwards [hg.eventually_gt_atTop 0] with n hn
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P n) (f := fun ω ↦ deviation (b n) (X n ω) π)
    (.of_forall fun ω ↦ sum_nonneg fun r _ ↦ sum_nonneg fun s _ ↦ by positivity)
    (integrable_comp (hX n) fun x ↦ deviation (b n) x π) (g n)
  have h' := h.trans
    (integral_deviation_le (hX n) (hd n) fun r s ↦ Set.Ioo_subset_Icc_self (hπ r s))
  rw [Function.comp_apply, ← div_eq_mul_inv, le_div_iff₀ hn, mul_comm]
  exact h'

/-- A statistic `A` whose squared distance to a number `a` is at most the number of ordered pairs
times the squared distance of the observed block densities to the block densities satisfies
`A / a → 1` in probability, if `a` is at least the adjusted variance. -/
theorem tendsto_prob_div_sub_one (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {A : ∀ n, Ω n → ℝ} {a : ℕ → ℝ} (ha : ∀ n, adjustedVariance (b n) π ≤ a n)
    (hA : ∀ n ω, (A n ω - a n) ^ 2 ≤
      (∑ r, ∑ s, (numPairs (b n) r s : ℝ)) * deviation (b n) (X n ω) π) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω / a n - 1|}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := exists_mul_le_adjustedVariance b hπ
  have hatop : Tendsto a atTop atTop := tendsto_atTop_mono ha (tendsto_adjustedVariance hV hπ)
  have hg : Tendsto (fun n ↦ c * ε ^ 2 * a n) atTop atTop := hatop.const_mul_atTop (by positivity)
  refine tendsto_prob_zero_mono (tendsto_prob_le_deviation hX hd hπ hg) ?_
  filter_upwards [hatop.eventually_gt_atTop 0] with n hn ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  have h0 : 0 ≤ deviation (b n) (X n ω) π :=
    sum_nonneg fun r _ ↦ sum_nonneg fun s _ ↦ by positivity
  have h1 : ε * a n ≤ |A n ω - a n| := by
    rw [div_sub_one hn.ne', abs_div, abs_of_pos hn, le_div_iff₀ hn] at hω
    exact hω
  have h2 : (ε * a n) ^ 2 ≤ (A n ω - a n) ^ 2 := by
    rw [← sq_abs (A n ω - a n)]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : c * (ε * a n) ^ 2 ≤ a n * deviation (b n) (X n ω) π :=
    calc c * (ε * a n) ^ 2 ≤ c * ((∑ r, ∑ s, (numPairs (b n) r s : ℝ)) *
          deviation (b n) (X n ω) π) := mul_le_mul_of_nonneg_left (h2.trans (hA n ω)) hc.le
      _ = c * (∑ r, ∑ s, (numPairs (b n) r s : ℝ)) * deviation (b n) (X n ω) π := by ring
      _ ≤ a n * deviation (b n) (X n ω) π :=
          mul_le_mul_of_nonneg_right ((h n).trans (ha n)) h0
  refine le_of_mul_le_mul_left ?_ hn
  calc a n * (c * ε ^ 2 * a n) = c * (ε * a n) ^ 2 := by ring
    _ ≤ _ := h3

/-- `W / w → 1` in probability for the fitted adjusted variance `W` and the adjusted variance
`w`. -/
theorem tendsto_prob_adjustedVariance (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |adjustedVariance (b n) (densityHat (b n) (X n ω)) /
      adjustedVariance (b n) π - 1|}) atTop (𝓝 0) :=
  tendsto_prob_div_sub_one hV hX hd hπ (fun _ ↦ le_rfl)
    (fun n ω ↦ sq_adjustedVariance_sub_le (b n) (X n ω) fun r s ↦ Set.Ioo_subset_Icc_self (hπ r s))
    hε

/-- `V̄ / v → 1` in probability for the fitted variance `V̄` of `M` and the variance `v` of `M`. -/
theorem tendsto_prob_sum_varMutuals (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |(∑ r, ∑ s with r ≤ s, varMutuals (b n) (densityHat (b n) (X n ω)) r s) /
        (∑ r, ∑ s with r ≤ s, varMutuals (b n) π r s) - 1|}) atTop (𝓝 0) :=
  tendsto_prob_div_sub_one hV hX hd hπ
    (fun n ↦ adjustedVariance_le (b n) fun r s ↦ Set.Ioo_subset_Icc_self (hπ r s))
    (fun n ω ↦ sq_sum_varMutuals_sub_le (b n) (X n ω) fun r s ↦ Set.Ioo_subset_Icc_self (hπ r s))
    hε

/-- `M - M̄` divided by the square root of the adjusted variance of the block densities is
asymptotically standard normal. -/
theorem tendsto_sub_mean_div_sqrt (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ ((numMutuals (b n) (X n ω) : ℝ) -
      ∑ r, ∑ s with r ≤ s, meanMutuals (b n) (densityHat (b n) (X n ω)) r s) /
        √(adjustedVariance (b n) π)) atTop Z P P' := by
  have hπ' : ∀ r s, π r s ∈ Set.Icc 0 1 := fun r s ↦ Set.Ioo_subset_Icc_self (hπ r s)
  let Y : ∀ n, {e : V n × V n // e.1 < e.2} → Ω n → ℝ := fun n e ω ↦
    centredTie (X n) (b n) π e.1.1 e.1.2 ω * centredTie (X n) (b n) π e.1.2 e.1.1 ω
  have hY : ∀ n e, Y n e = fun ω ↦ centredTie (X n) (b n) π e.1.1 e.1.2 ω *
      centredTie (X n) (b n) π e.1.2 e.1.1 ω := fun _ _ ↦ rfl
  have hpsb := fun n ↦ sb_iff_psb.1 (hX n)
  have hsq : ∀ n e, ∫ ω, Y n e ω ^ 2 ∂P n = π (b n e.1.1) (b n e.1.2) *
      (1 - π (b n e.1.1) (b n e.1.2)) *
        (π (b n e.1.2) (b n e.1.1) * (1 - π (b n e.1.2) (b n e.1.1))) := by
    intro n e
    simp only [hY, mul_pow]
    rw [← integral_centredTie_sq (hX n) (hd n) e.2.ne,
      ← integral_centredTie_sq (hX n) (hd n) e.2.ne']
    exact IndepFun.integral_fun_mul_eq_mul_integral (((hpsb n).2 _ _ e.2).comp
      (measurable_of_finite fun z : Bool ↦ ((z.toNat : ℝ) - π (b n e.1.1) (b n e.1.2)) ^ 2)
      (measurable_of_finite fun z : Bool ↦ ((z.toNat : ℝ) - π (b n e.1.2) (b n e.1.1)) ^ 2))
      ((aemeasurable_centredTie (hX n) _ _).pow_const 2).aestronglyMeasurable
      ((aemeasurable_centredTie (hX n) _ _).pow_const 2).aestronglyMeasurable
  have hvar : ∀ n, ∑ e, ∫ ω, Y n e ω ^ 2 ∂P n = adjustedVariance (b n) π := by
    intro n
    simp only [hsq]
    rw [← sum_dyads_subtype fun i j ↦ π (b n i) (b n j) * (1 - π (b n i) (b n j)) *
      (π (b n j) (b n i) * (1 - π (b n j) (b n i))),
      sum_dyads (b n) (F := fun r s _ _ ↦ π r s * (1 - π r s) * (π s r * (1 - π s r)))
        fun r s _ _ ↦ mul_comm _ _, adjustedVariance_eq]
    simp only [numPairs_eq_sum, sum_mul, one_mul]
  have hclt := tendstoInDistribution_sum_div_sqrt_of_bounded (Y := Y) (P := P) (C := 1)
    (fun n e ↦ (aemeasurable_centredTie (hX n) _ _).mul (aemeasurable_centredTie (hX n) _ _))
    (fun n ↦ (hpsb n).1.indep.comp
      (fun e z ↦ ((z.1.toNat : ℝ) - π (b n e.1.1) (b n e.1.2)) *
        ((z.2.toNat : ℝ) - π (b n e.1.2) (b n e.1.1))) fun e ↦ measurable_of_finite _)
    (fun n e ↦ .of_forall fun ω ↦ by
      rw [hY, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_centredTie_le hπ' _ _ ω)).trans
        (abs_centredTie_le hπ' _ _ ω))
    (fun n e ↦ by
      have h := ((hpsb n).2 _ _ e.2).comp
        (measurable_of_finite fun z : Bool ↦ (z.toNat : ℝ) - π (b n e.1.1) (b n e.1.2))
        (measurable_of_finite fun z : Bool ↦ (z.toNat : ℝ) - π (b n e.1.2) (b n e.1.1))
      refine (IndepFun.integral_fun_mul_eq_mul_integral h
        (aemeasurable_centredTie (hX n) _ _).aestronglyMeasurable
        (aemeasurable_centredTie (hX n) _ _).aestronglyMeasurable).trans ?_
      exact mul_eq_zero_of_left (integral_centredTie (hX n) (hd n) e.2.ne) _)
    (by simp only [hvar]; exact tendsto_adjustedVariance hV hπ) hZ
  simp only [hvar] at hclt
  refine tendstoInDistribution_of_sub_tendsto_zero hclt
    (fun n ↦ aemeasurable_comp (hX n) fun x ↦ ((numMutuals (b n) x : ℝ) -
      ∑ r, ∑ s with r ≤ s, meanMutuals (b n) (densityHat (b n) x) r s) /
        √(adjustedVariance (b n) π)) fun ε hε ↦ ?_
  have hw := tendsto_adjustedVariance (b := b) hV hπ
  have hg : Tendsto (fun n ↦ 2 * ε * √(adjustedVariance (b n) π)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hw).const_mul_atTop (by positivity)
  refine tendsto_prob_zero_mono (tendsto_prob_le_deviation hX hd hπ hg) ?_
  filter_upwards [hw.eventually_gt_atTop 0] with n hn ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  have h0 : 0 < √(adjustedVariance (b n) π) := Real.sqrt_pos.2 hn
  have h1 : ∑ e, Y n e ω = ∑ i, ∑ j with i < j, ((((X n ω).1 i j).toNat : ℝ) - π (b n i) (b n j)) *
      ((((X n ω).1 j i).toNat : ℝ) - π (b n j) (b n i)) :=
    (sum_dyads_subtype fun i j ↦ (((X n ω).1 i j).toNat - π (b n i) (b n j)) *
      (((X n ω).1 j i).toNat - π (b n j) (b n i))).symm
  rw [← sub_div, abs_div, abs_of_pos h0, le_div_iff₀ h0, h1] at hω
  have := hω.trans (abs_sub_sum_centred_le (b n) (X n ω) π)
  linarith

end Asymptotics

end ReciprocityStatistic

section Limit

open ReciprocityStatistic

variable {K : Type*} [Fintype K] [LinearOrder K] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **p. 117** (`holland1983:delta-normal`), for the statistic with the variance of `M - M̄`. When
the number of blocks is fixed and the number of nodes tends to infinity, `adjustedDeltaM` is
asymptotically standard normal, for a stochastic blockmodel with block densities in `(0, 1)`. The
paper states this of `δ_M`, for which it is false (`deltaM_not_tendsto_gaussian`). -/
theorem adjustedDeltaM_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ adjustedDeltaM (b n) (X n ω)) atTop Z P P' := by
  have hw := (tendsto_adjustedVariance (b := b) hV hπ).eventually_gt_atTop 0
  have h := tendsto_div_sqrt (κ := 1) (tendsto_sub_mean_div_sqrt hV hX hd hπ hZ)
    (fun n ↦ aemeasurable_comp (hX n) fun x ↦ (numMutuals (b n) x : ℝ) -
      ∑ r, ∑ s with r ≤ s, meanMutuals (b n) (densityHat (b n) x) r s)
    (fun n ↦ aemeasurable_comp (hX n) fun x ↦ adjustedVariance (b n) (densityHat (b n) x))
    (fun ε hε ↦ tendsto_prob_adjustedVariance hV hX hd hπ hε) hw hw
    (tendsto_const_nhds.congr' (hw.mono fun n hn ↦ (div_self hn.ne').symm))
  simpa only [adjustedDeltaM, Real.sqrt_one, one_mul] using h

/-- For a single block of density `p`, `δ_M` converges in distribution to the normal law with mean 0
and variance `(1 - p) / (1 + p)`. -/
theorem deltaM_tendsto_of_one_block (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    [Unique K] {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {p : ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) fun _ _ ↦ p) (hp : p ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ deltaM (b n) (X n ω)) atTop
      (fun ω ↦ √((1 - p) / (1 + p)) * Z ω) P P' := by
  have hπ : ∀ _ _ : K, p ∈ Set.Ioo 0 1 := fun _ _ ↦ hp
  have hw := (tendsto_adjustedVariance (b := b) hV hπ).eventually_gt_atTop 0
  refine tendsto_div_sqrt (tendsto_sub_mean_div_sqrt hV hX hd hπ hZ)
    (fun n ↦ aemeasurable_comp (hX n) fun x ↦ (numMutuals (b n) x : ℝ) -
      ∑ r, ∑ s with r ≤ s, meanMutuals (b n) (densityHat (b n) x) r s)
    (fun n ↦ aemeasurable_comp (hX n) fun x ↦
      ∑ r, ∑ s with r ≤ s, varMutuals (b n) (densityHat (b n) x) r s)
    (fun ε hε ↦ tendsto_prob_sum_varMutuals hV hX hd hπ hε) hw
    (hw.mono fun n hn ↦ hn.trans_le (adjustedVariance_le (b n) fun _ _ ↦
      Set.Ioo_subset_Icc_self hp)) (tendsto_const_nhds.congr' (hw.mono fun n hn ↦ ?_))
  dsimp only
  rw [adjustedVariance_eq] at hn ⊢
  rw [sum_varMutuals]
  simp only [← sum_mul] at hn ⊢
  have h1 : (0 : ℝ) < 1 - p := sub_pos.2 hp.2
  have h2 : (0 : ℝ) < 1 + p := by linarith [hp.1]
  have h3 : ∑ r, ∑ s, (numPairs (b n) r s : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul, mul_zero] at hn
    exact hn.false
  have h4 : 1 - p * p = (1 - p) * (1 + p) := by ring
  have h5 := hp.1.ne'
  rw [h4]
  field_simp

/-- **p. 117** (`holland1983:delta-normal`): the claim that `δ_M` is asymptotically standard normal
when the number of blocks is fixed and the number of nodes tends to infinity is false, for all block
densities in `(0, 1)` and all partitions. -/
theorem deltaM_not_tendsto_gaussian (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ¬ TendstoInDistribution (fun n ω ↦ deltaM (b n) (X n ω)) atTop Z P P' := by
  intro hZ'
  have hπ' : ∀ r s, π r s ∈ Set.Icc 0 1 := fun r s ↦ Set.Ioo_subset_Icc_self (hπ r s)
  set w : ℕ → ℝ := fun n ↦ adjustedVariance (b n) π with hw_def
  set a : ℕ → ℝ := fun n ↦ ∑ r, ∑ s with r ≤ s, varMutuals (b n) π r s with ha_def
  have hwtop : Tendsto w atTop atTop := tendsto_adjustedVariance hV hπ
  have hwa : ∀ n, w n ≤ a n := fun n ↦ adjustedVariance_le (b n) hπ'
  have hatop : Tendsto a atTop atTop := tendsto_atTop_mono hwa hwtop
  -- the adjusted variance is smaller than the variance of `M` by a constant factor
  obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le
    (f := fun e : K × K ↦ π e.1 e.2 * (1 - π e.2 e.1) + π e.2 e.1 * (1 - π e.1 e.2)) fun e ↦
      add_pos (mul_pos (hπ _ _).1 (sub_pos.2 (hπ _ _).2))
        (mul_pos (hπ _ _).1 (sub_pos.2 (hπ _ _).2))
  have hlt : ∀ n, w n ≤ (1 - c) * a n := by
    intro n
    simp only [hw_def, ha_def]
    rw [adjustedVariance_eq, sum_varMutuals, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only [mul_sum]
    refine sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ ?_
    rw [mul_left_comm (1 - c)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := hcle (r, s)
    simp only at h1
    have h2 := mul_pos (hπ r s).1 (hπ s r).1
    calc π r s * (1 - π r s) * (π s r * (1 - π s r)) =
          π r s * π s r * ((1 - π r s) * (1 - π s r)) := by ring
      _ ≤ π r s * π s r * ((1 - c) * (1 - π r s * π s r)) := by
          refine mul_le_mul_of_nonneg_left ?_ h2.le
          nlinarith [mul_pos hc h2]
      _ = _ := by ring
  -- along a subsequence the ratio of the two variances converges, to a number less than 1
  have hmem : ∀ᶠ n in atTop, w n / a n ∈ Set.Icc 0 (1 - c) := by
    filter_upwards [hwtop.eventually_gt_atTop 0, hatop.eventually_gt_atTop 0] with n h1 h2
    exact ⟨(div_pos h1 h2).le, (div_le_iff₀ h2).2 (hlt n)⟩
  obtain ⟨κ, hκ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hmem.frequently
  have hφt := hφ.tendsto_atTop
  have hsub : ∀ {f : ∀ n, Ω n → ℝ}, TendstoInDistribution f atTop Z P P' →
      TendstoInDistribution (fun n ↦ f (φ n)) atTop Z (fun n ↦ P (φ n)) P' := fun h ↦
    ⟨fun n ↦ h.forall_aemeasurable (φ n), h.aemeasurable_limit, h.tendsto.comp hφt⟩
  have h := tendsto_div_sqrt (P := fun n ↦ P (φ n)) (w := fun n ↦ w (φ n)) (a := fun n ↦ a (φ n))
    (hsub (tendsto_sub_mean_div_sqrt hV hX hd hπ hZ))
    (fun n ↦ aemeasurable_comp (hX (φ n)) fun x ↦ (numMutuals (b (φ n)) x : ℝ) -
      ∑ r, ∑ s with r ≤ s, meanMutuals (b (φ n)) (densityHat (b (φ n)) x) r s)
    (fun n ↦ aemeasurable_comp (hX (φ n)) fun x ↦
      ∑ r, ∑ s with r ≤ s, varMutuals (b (φ n)) (densityHat (b (φ n)) x) r s)
    (fun ε hε ↦ (tendsto_prob_sum_varMutuals hV hX hd hπ hε).comp hφt)
    (hφt.eventually (hwtop.eventually_gt_atTop 0)) (hφt.eventually (hatop.eventually_gt_atTop 0))
    hlim
  have hmap := tendstoInDistribution_unique _ h (hsub hZ')
  rw [(gaussianReal_const_mul hZ √κ).map_eq, hZ.map_eq, gaussianReal_ext_iff] at hmap
  have h1 : (√κ) ^ 2 * 1 = 1 := by simpa using congrArg NNReal.toReal hmap.2
  rw [Real.sq_sqrt hκ.1, mul_one] at h1
  linarith [hκ.2]

end Limit

end Holland1983
