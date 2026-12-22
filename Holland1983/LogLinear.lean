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

/-- The entries of `Y` as sums over the pairs. -/
private theorem pairTable_eq_sum (b : V → K) (x : AdjArray V Bool) (r s : K) (k l : Bool) :
    pairTable b x r s k l = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
      if x.1 i j = k ∧ x.1 j i = l then 1 else 0 :=
  sum_congr rfl fun i _ ↦ by rw [← filter_filter, card_filter]

/-- **Equations (42)–(45)** (`holland1983:eq:42`). The entries of the table `Y` are the sums over
the pairs `i ∈ B_r`, `j ∈ B_s`, `i ≠ j`, of `(1 - X_ij)(1 - X_ji)`, `(1 - X_ij) X_ji`,
`X_ij (1 - X_ji)` and `X_ij X_ji`. -/
theorem equation42_45 (b : V → K) (x : AdjArray V Bool) (r s : K) :
    pairTable b x r s false false = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (1 - (x.1 i j).toNat) * (1 - (x.1 j i).toNat) ∧
      pairTable b x r s false true = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (1 - (x.1 i j).toNat) * (x.1 j i).toNat ∧
      pairTable b x r s true false = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (x.1 i j).toNat * (1 - (x.1 j i).toNat) ∧
      pairTable b x r s true true = ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        (x.1 i j).toNat * (x.1 j i).toNat := by
  simp only [pairTable_eq_sum]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_ <;>
    cases x.1 i j <;> cases x.1 j i <;> rfl

/-- The entries of the table `Y` for the pair-block `B_r × B_s` add up to `b_rs`. -/
theorem sum_pairTable (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ∑ k, ∑ l, pairTable b x r s k l = numPairs b r s := by
  have h1 : ∑ k, ∑ l, pairTable b x r s k l = ∑ i ∈ block b r, #{j ∈ block b s | j ≠ i} := by
    simp only [Fintype.sum_bool, pairTable_eq_sum, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    cases x.1 i j <;> cases x.1 j i <;> rfl
  rw [h1, numPairs]
  split_ifs with h
  · subst h
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [filter_ne', card_erase_of_mem hi]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [filter_true_of_mem]
    rintro j hj rfl
    exact h ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)

/-- The two ways in which `Y` counts a pair: `Y(r, s, k, l) = Y(s, r, l, k)`. -/
theorem pairTable_symm (b : V → K) (x : AdjArray V Bool) (r s : K) (k l : Bool) :
    pairTable b x r s k l = pairTable b x s r l k := by
  simp only [pairTable_eq_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [ne_comm (a := i), and_comm (a := x.1 j i = k)]

/-- **Equation (47)** (`holland1983:eq:47`). The ties `X_{++}(r, s)` are the margin
`Y(r, s, 1, +)`. -/
theorem equation47 (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ties b x r s = ∑ k, pairTable b x r s true k := by
  simp only [ties, Fintype.sum_bool, pairTable_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  cases x.1 i j <;> cases x.1 j i <;> rfl

/-- **Equation (48)** (`holland1983:eq:48`). The ties `X_{++}(s, r)` are the margin
`Y(r, s, +, 1)`. -/
theorem equation48 (b : V → K) (x : AdjArray V Bool) (r s : K) :
    ties b x s r = ∑ k, pairTable b x r s k true := by
  rw [equation47]
  exact sum_congr rfl fun k _ ↦ pairTable_symm b x s r true k

end Table

section Fit

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- The sum of a symmetric function over the pairs, by the order of the two elements. -/
private theorem sum_sum_of_symm {α : Type*} [LinearOrder α] (S : Finset α) (f : α → α → ℕ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i ∈ S, ∑ j ∈ S, f i j =
      ∑ i ∈ S, ∑ j ∈ S, ((if i ≤ j then f i j else 0) + if i < j then f i j else 0) := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S, (if i < j then f i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if j < i then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hf]
  simp only [sum_add_distrib]
  rw [h1]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rcases le_or_gt i j with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_ge]

omit [Fintype K] in
private theorem two_mul_mutuals_self (b : V → K) (x : AdjArray V Bool) (r : K) :
    2 * mutuals b x r r = pairTable b x r r true true := by
  have h1 := (equation42_45 b x r r).2.2.2
  simp only [sum_filter] at h1
  rw [h1, sum_sum_of_symm _ _ fun i j ↦ by simp only [ne_comm (a := i), mul_comm], mutuals,
    ite_eq_left rfl, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le, h.ne', two_mul]
  · simp
  · simp [h.not_ge, h.not_gt]

omit [Fintype K] in
private theorem mutuals_of_ne (b : V → K) (x : AdjArray V Bool) {r s : K} (h : r ≠ s) :
    mutuals b x r s = pairTable b x r s true true := by
  rw [(equation42_45 b x r s).2.2.2, mutuals, ite_eq_right h]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [filter_true_of_mem]
  rintro j hj rfl
  exact h ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)

/-- **Equation (46)** (`holland1983:eq:46`). Twice the number of mutual dyads is the margin
`Y(+, +, 1, 1)`. -/
theorem equation46 (b : V → K) (x : AdjArray V Bool) :
    2 * numMutuals b x = ∑ r, ∑ s, pairTable b x r s true true := by
  rw [sum_sum_of_symm _ _ fun r s ↦ pairTable_symm b x r s true true, numMutuals, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun s _ ↦ ?_
  rcases lt_trichotomy r s with h | rfl | h
  · simp [h, h.le, mutuals_of_ne b x h.ne, two_mul]
  · simp [two_mul_mutuals_self]
  · simp [h.not_ge, h.not_gt]

/-- The expected table `b_rs p_rs(k, l)` for the parameters `ρ`, `θ`: `b_rs m_rs`, `b_rs a_rs`,
`b_rs a_sr` and `b_rs n_rs`. -/
noncomputable def expectedTable (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) (k l : Bool) : ℝ :=
  numPairs b r s * pairProb ρ θ r s k l

omit [Fintype K] [LinearOrder K] in
private theorem pairNormalizer_symm (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    pairNormalizer ρ θ r s = pairNormalizer ρ θ s r := by
  rw [pairNormalizer, pairNormalizer, add_comm (θ r s) (θ s r)]
  ring

omit [Fintype K] [LinearOrder K] in
private theorem pairNormalizer_pos (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    0 < pairNormalizer ρ θ r s := by
  rw [pairNormalizer]
  positivity

omit [LinearOrder V] [Fintype K] in
private theorem expectedTable_symm (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) (k l : Bool) :
    expectedTable b ρ θ r s k l = expectedTable b ρ θ s r l k := by
  have h1 : numPairs b r s = numPairs b s r := by
    simp only [numPairs, eq_comm (a := r)]
    split_ifs with h
    · rw [h]
    · rw [mul_comm]
  have h2 := pairNormalizer_symm ρ θ r s
  rw [expectedTable, expectedTable, h1]
  cases k <;> cases l <;>
    simp only [pairProb, mutualProb, nullProb, h2, add_comm (θ r s) (θ s r)]

omit [LinearOrder V] [Fintype K] in
private theorem sum_expectedTable (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    ∑ k, ∑ l, expectedTable b ρ θ r s k l = numPairs b r s := by
  have h1 := (pairProb_pos_sum ρ θ r s).2.2.2.2
  simp only [Fintype.sum_bool, expectedTable, pairProb]
  linear_combination (numPairs b r s : ℝ) * h1

omit [LinearOrder V] [Fintype K] in
/-- The expected table is log-linear, without the interaction of the dimensions 3 and 4 with the
dimensions 1 and 2: it is a product of functions of the margins `[34]`, `[123]` and `[124]`. -/
theorem expectedTable_logLinear (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) (k l : Bool) :
    expectedTable b ρ θ r s k l =
      Real.exp (ρ * (k.toNat * l.toNat)) *
        (numPairs b r s / pairNormalizer ρ θ r s * Real.exp (θ r s * k.toNat)) *
        Real.exp (θ s r * l.toNat) := by
  have h1 : pairNormalizer ρ θ s r = pairNormalizer ρ θ r s := pairNormalizer_symm ρ θ s r
  cases k <;> cases l <;>
    simp only [expectedTable, pairProb, mutualProb, asymProb, nullProb, h1, Bool.toNat_true,
      Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, Real.exp_zero,
      Real.exp_add] <;> ring

/-- **p. 125** (`holland1983:loglinear-fit`). The maximum likelihood estimates `m̂_rs`, `â_rs`,
`â_sr` and `n̂_rs` are found by fitting the log-linear model that satisfies Eqs. (46)–(48): `ρ`
and `θ` are maximum likelihood estimates if and only if the expected table has the margins `[34]`,
`[123]` and `[124]` of `Y`. -/
theorem isMLE_iff_margins (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔
      (∀ k l, ∑ r, ∑ s, expectedTable b ρ θ r s k l = ∑ r, ∑ s, (pairTable b x r s k l : ℝ)) ∧
      (∀ r s k, ∑ l, expectedTable b ρ θ r s k l = ∑ l, (pairTable b x r s k l : ℝ)) ∧
      ∀ r s l, ∑ k, expectedTable b ρ θ r s k l = ∑ k, (pairTable b x r s k l : ℝ) := by
  have h46 : 2 * (numMutuals b x : ℝ) = ∑ r, ∑ s, (pairTable b x r s true true : ℝ) := by
    exact_mod_cast equation46 b x
  have h47 (r s : K) : (ties b x r s : ℝ) = ∑ l, (pairTable b x r s true l : ℝ) := by
    exact_mod_cast equation47 b x r s
  have h48 (r s : K) : (ties b x s r : ℝ) = ∑ k, (pairTable b x r s k true : ℝ) := by
    exact_mod_cast equation48 b x r s
  have hE (r s : K) : (numPairs b r s : ℝ) * (mutualProb ρ θ r s + asymProb ρ θ r s) =
      ∑ l, expectedTable b ρ θ r s true l := by
    rw [Fintype.sum_bool, mul_add]
    rfl
  have hM : ∑ r, ∑ s, (numPairs b r s : ℝ) * mutualProb ρ θ r s =
      ∑ r, ∑ s, expectedTable b ρ θ r s true true := rfl
  rw [equation40_41, hM]
  simp only [hE]
  constructor
  · rintro ⟨h1, h2⟩
    have htot (r s : K) : ∑ k, ∑ l, expectedTable b ρ θ r s k l =
        ∑ k, ∑ l, (pairTable b x r s k l : ℝ) := by
      rw [sum_expectedTable]
      exact_mod_cast (sum_pairTable b x r s).symm
    -- the margins `[123]` and `[124]`
    have h123 (r s : K) (k : Bool) :
        ∑ l, expectedTable b ρ θ r s k l = ∑ l, (pairTable b x r s k l : ℝ) := by
      have h3 := (h2 r s).symm.trans (h47 r s)
      cases k
      · have h4 := htot r s
        rw [Fintype.sum_bool, Fintype.sum_bool (fun k ↦ ∑ l, (pairTable b x r s k l : ℝ))] at h4
        linarith
      · exact h3
    have h124 (r s : K) (l : Bool) :
        ∑ k, expectedTable b ρ θ r s k l = ∑ k, (pairTable b x r s k l : ℝ) := by
      have h3 := h123 s r l
      simp only [expectedTable_symm b ρ θ s r, pairTable_symm b x s r] at h3
      exact h3
    -- the margin `[34]`, from its entry `(1, 1)` and the other two
    have h34 : ∑ r, ∑ s, expectedTable b ρ θ r s true true =
        ∑ r, ∑ s, (pairTable b x r s true true : ℝ) := by linarith
    have h34' (k : Bool) : ∑ r, ∑ s, expectedTable b ρ θ r s k true +
        ∑ r, ∑ s, expectedTable b ρ θ r s k false =
        ∑ r, ∑ s, (pairTable b x r s k true : ℝ) + ∑ r, ∑ s, (pairTable b x r s k false : ℝ) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
      simpa only [Fintype.sum_bool] using h123 r s k
    have h34'' : ∑ r, ∑ s, expectedTable b ρ θ r s true true +
        ∑ r, ∑ s, expectedTable b ρ θ r s false true =
        ∑ r, ∑ s, (pairTable b x r s true true : ℝ) +
          ∑ r, ∑ s, (pairTable b x r s false true : ℝ) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
      simpa only [Fintype.sum_bool] using h124 r s true
    have h3 := h34' true
    have h4 := h34' false
    refine ⟨fun k l ↦ ?_, h123, h124⟩
    cases k <;> cases l <;> linarith
  · rintro ⟨h34, h123, -⟩
    exact ⟨by linarith [h34 true true], fun r s ↦ (h47 r s).trans (h123 r s true).symm⟩

private theorem ipfTable_eq_iterate (y : K × K × Bool × Bool → ℝ) (n : ℕ) :
    ipfTable y n = (External.FienbergWasserman1981.cycle y)^[n] (fun _ ↦ 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- **p. 124** (`holland1983:ipf`). The maximum likelihood estimates of a stochastic blockmodel
with reciprocity are found by iterative proportional fitting of the margins `[34]`, `[123]` and
`[124]` of the table `Y`: the fitted tables converge to `b_rs m̂_rs`, `b_rs â_rs`, `b_rs â_sr` and
`b_rs n̂_rs`. -/
theorem ipfTable_tendsto {b : V → K} {x : AdjArray V Bool} {ρ : ℝ} {θ : K → K → ℝ}
    (h : IsMLE b x ρ θ) (r s : K) (k l : Bool) :
    Tendsto
      (fun n ↦ ipfTable (fun c ↦ (pairTable b x c.1 c.2.1 c.2.2.1 c.2.2.2 : ℝ)) n (r, s, k, l))
      atTop (𝓝 (numPairs b r s * pairProb ρ θ r s k l)) := by
  obtain ⟨h34, h123, h124⟩ := (isMLE_iff_margins b x ρ θ).1 h
  simp only [expectedTable_logLinear] at h34 h123 h124
  simp only [ipfTable_eq_iterate]
  rw [show numPairs b r s * pairProb ρ θ r s k l = _ from expectedTable_logLinear b ρ θ r s k l]
  exact External.FienbergWasserman1981.tendsto_iterate_cycle
    (y := fun c ↦ (pairTable b x c.1 c.2.1 c.2.2.1 c.2.2.2 : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (A := fun k l ↦ Real.exp (ρ * (k.toNat * l.toNat)))
    (B := fun r s k ↦ numPairs b r s / pairNormalizer ρ θ r s * Real.exp (θ r s * k.toNat))
    (C := fun r s l ↦ Real.exp (θ s r * l.toNat)) (fun _ _ ↦ Real.exp_pos _)
    (fun r s _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pairNormalizer_pos ρ θ r s).le)
      (Real.exp_pos _).le)
    (fun _ _ _ ↦ (Real.exp_pos _).le) h34 h123 h124 r s k l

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
  obtain ⟨g, hg, -, h34, h123, h124⟩ := External.FienbergWasserman1981.exists_tendsto_iterate_cycle
    (y := fun c : K × K × Bool × Bool ↦ (pairTable b x c.1 c.2.1 c.2.2.1 c.2.2.2 : ℝ))
    fun _ ↦ Nat.cast_nonneg _
  refine ⟨fun r s k l ↦ g (r, s, k, l), fun r s k l ↦ ?_, ?_, fun r s ↦ ?_, fun r s ↦ ?_⟩
  · simp only [ipfTable_eq_iterate]
    exact hg _
  · refine (h34 true true).trans ?_
    exact_mod_cast (equation46 b x).symm
  · refine (h123 r s true).trans ?_
    exact_mod_cast (equation47 b x r s).symm
  · refine (h124 r s true).trans ?_
    exact_mod_cast (equation48 b x r s).symm

end Fit

end Holland1983
