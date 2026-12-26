module

public import Holland1983.Reciprocity
public import NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
public import NetworkScience.ForMathlib.Probability.FiniteExponentialFamily

/-! # Section 3.2: estimation in the stochastic blockmodel with reciprocity

The maximum likelihood estimates are the values of the parameters for which the sufficient
statistics, the number `M` of mutual pairs and the numbers of ties `X_{++}(r, s)`, equal their
expected values, which gives the likelihood equations (40) and (41). -/

@[expose] public section

namespace Holland1983

open Finset

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- The sufficient statistics of the stochastic blockmodel with reciprocity: the number `M` of
mutual pairs, and the numbers of ties `X_{++}(r, s)`. -/
def sbrStatistic (b : V → K) : Option (K × K) → AdjArray V Bool → ℝ
  | none, x => numMutuals b x
  | some (r, s), x => ties b x r s

/-- The probability function of Eq. (35) is that of the exponential family with the sufficient
statistics `M` and `X_{++}(r, s)`. -/
theorem sbrProb_eq_exponentialFamily (b : V → K) (η : Option (K × K) → ℝ) (x : AdjArray V Bool) :
    sbrProb b (η none) (fun r s ↦ η (some (r, s))) x =
      FiniteExpFamily.prob (Fintype.linearCombination ℝ (sbrStatistic b)) η x := by
  simp only [sbrProb, sbrWeight, FiniteExpFamily.prob_linearCombination, sbrStatistic,
    Fintype.sum_option, Fintype.sum_prod_type, div_eq_mul_inv]

/-- The parameters `ρ`, `θ` as one family of natural parameters. -/
private def natural (ρ : ℝ) (θ : K → K → ℝ) : Option (K × K) → ℝ
  | none => ρ
  | some (r, s) => θ r s

private theorem sbrProb_eq_prob_natural (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    sbrProb b ρ θ =
      FiniteExpFamily.prob (Fintype.linearCombination ℝ (sbrStatistic b)) (natural ρ θ) :=
  funext fun x ↦ sbrProb_eq_exponentialFamily b (natural ρ θ) x

/-- **p. 123** (`holland1983:sufficient-statistics`). The number `M` of mutual pairs and the numbers
of ties `X_{++}(r, s)` are sufficient statistics of the stochastic blockmodel with reciprocity:
given their values, the adjacency matrix is uniformly distributed, whatever the parameters `ρ`,
`θ`. -/
theorem sufficient_statistics (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    sbrProb b ρ θ x /
        ∑ y with numMutuals b y = numMutuals b x ∧ ∀ r s, ties b y r s = ties b x r s,
          sbrProb b ρ θ y =
      1 / #{y : AdjArray V Bool | numMutuals b y = numMutuals b x ∧
        ∀ r s, ties b y r s = ties b x r s} := by
  have h : ∀ y ∈ ({y | numMutuals b y = numMutuals b x ∧ ∀ r s, ties b y r s = ties b x r s} :
      Finset (AdjArray V Bool)), sbrProb b ρ θ y = sbrProb b ρ θ x := by
    intro y hy
    obtain ⟨h1, h2⟩ := (mem_filter_univ y).1 hy
    simp only [sbrProb, sbrWeight, h1, h2]
  have hx := (sbrProb_pos_sum b ρ θ).1 x
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  field_simp

/-- **p. 123** (`holland1983:mle-moment`). The maximum likelihood estimates of the parameters `ρ`
and `θ` of a stochastic blockmodel with reciprocity are the values for which the sufficient
statistics `M` and `X_{++}(r, s)` equal their expected values. -/
theorem isMLE_iff_moments (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔ (numMutuals b x : ℝ) = ∑ y, sbrProb b ρ θ y * numMutuals b y ∧
      ∀ r s, (ties b x r s : ℝ) = ∑ y, sbrProb b ρ θ y * ties b y r s := by
  have h1 : IsMLE b x ρ θ ↔
      ∀ η', FiniteExpFamily.prob (Fintype.linearCombination ℝ (sbrStatistic b)) η' x ≤
        FiniteExpFamily.prob (Fintype.linearCombination ℝ (sbrStatistic b)) (natural ρ θ) x := by
    rw [IsMLE, sbrProb_eq_prob_natural b ρ θ]
    constructor
    · intro h η'
      rw [← sbrProb_eq_exponentialFamily]
      exact h _ _
    · intro h ρ' θ'
      rw [sbrProb_eq_prob_natural]
      exact h _
  rw [h1, FiniteExpFamily.forall_prob_linearCombination_le_iff, Option.forall, Prod.forall,
    sbrProb_eq_prob_natural b ρ θ]
  rfl

/-- The expected value of a function `g` of the dyad vector `D_ij` is the sum of the values of `g`
weighted by the pair-distribution of `D_ij`. -/
theorem sum_sbrProb_mul_dyad (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) {i j : V} (hij : i ≠ j)
    (g : Bool → Bool → ℝ) :
    ∑ y, sbrProb b ρ θ y * g (y.1 i j) (y.1 j i) =
      ∑ p : Bool × Bool, pairProb ρ θ (b i) (b j) p.1 p.2 * g p.1 p.2 := by
  have h1 : ∀ r s, ∑ p : Bool × Bool, pairProb ρ θ r s p.1 p.2 = 1 := by
    intro r s
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairProb]
    linarith [(pairProb_pos_sum ρ θ r s).2.2.2.2]
  have hlt : ∀ {i j : V}, i < j → ∀ g : Bool → Bool → ℝ,
      ∑ y, sbrProb b ρ θ y * g (y.1 i j) (y.1 j i) =
        ∑ p : Bool × Bool, pairProb ρ θ (b i) (b j) p.1 p.2 * g p.1 p.2 := by
    intro i j h g
    simp only [sbrProb_eq_prod]
    exact Fintype.sum_prod_dyads_mul (⊥ : Bool) (f := fun i j ↦ pairProb ρ θ (b i) (b j))
      (fun i j _ ↦ h1 _ _) h g
  rcases hij.lt_or_gt with h | h
  · exact hlt h g
  · rw [hlt h fun k l ↦ g l k]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, pairProb, mutualProb, nullProb,
      pairNormalizer_comm ρ θ (b j) (b i), add_comm (θ (b j) (b i))]
    ring

omit [LinearOrder V] [Fintype K] [LinearOrder K] in
private theorem eq_of_mem_block [DecidableEq K] {b : V → K} {r : K} {i : V} (h : i ∈ block b r) :
    b i = r :=
  (mem_filter_univ i).1 h

omit [LinearOrder V] [Fintype K] [LinearOrder K] in
private theorem sum_pairs [DecidableEq V] [DecidableEq K] (b : V → K) (r s : K) {F : V → V → ℝ}
    {c : ℝ} (h : ∀ i j, i ≠ j → b i = r → b j = s → F i j = c) :
    ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, F i j = numPairs b r s * c := by
  have h1 : ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, F i j =
      ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, c := by
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
    rw [mem_filter] at hj
    exact h i j hj.2.symm (eq_of_mem_block hi) (eq_of_mem_block hj.1)
  rw [h1, equation6, ← nsmul_eq_mul, ← sum_const, sum_filter, Fintype.sum_prod_type, block,
    sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [block, filter_filter, sum_filter]
    refine sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl
    simp only [hi, true_and, ne_comm (a := i)]
    exact and_comm
  · exact (sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi h.2.1).symm

/-- The sum over all the pair-blocks of the numbers of mutual pairs counts each mutual dyad
twice. -/
theorem two_mul_numMutuals (b : V → K) (x : AdjArray V Bool) :
    2 * numMutuals b x = ∑ r, ∑ s, ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
      (x.1 i j).toNat * (x.1 j i).toNat := by
  let S : K → K → ℕ := fun r s ↦ ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
    (x.1 i j).toNat * (x.1 j i).toNat
  have hS : ∀ r s, S r s = S s r := by
    intro r s
    simp only [S, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
      if_congr ne_comm (mul_comm _ _) rfl
  have hdiag : ∀ r, 2 * mutuals b x r r = S r r := by
    intro r
    have h1 := Fintype.sum_ne_eq_sum_lt fun i j ↦
      if b i = r ∧ b j = r then (x.1 i j).toNat * (x.1 j i).toNat else 0
    have h2 : S r r = ∑ i, ∑ j with j ≠ i,
        if b i = r ∧ b j = r then (x.1 i j).toNat * (x.1 j i).toNat else 0 := by
      simp only [S, block, sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · refine sum_congr rfl fun j _ ↦ ?_
        by_cases hj : b j = r <;> simp [hi, hj]
      · simp [hi]
    have h3 : mutuals b x r r = ∑ i, ∑ j with i < j,
        if b i = r ∧ b j = r then (x.1 i j).toNat * (x.1 j i).toNat else 0 := by
      simp only [mutuals, ite_true, block, sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · refine sum_congr rfl fun j _ ↦ ?_
        by_cases hj : b j = r <;> simp [hi, hj]
      · simp [hi]
    rw [h2, h1, h3, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hi : b i = r <;> by_cases hj : b j = r <;> simp [hi, hj, two_mul, mul_comm]
  have hoff : ∀ {r s}, r ≠ s → mutuals b x r s = S r s := by
    intro r s hrs
    simp only [mutuals, ite_eq_right hrs, S]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [filter_true_of_mem]
    rintro j hj rfl
    exact hrs ((eq_of_mem_block hi).symm.trans (eq_of_mem_block hj))
  have hle : ∀ r, ∑ s with r ≤ s, mutuals b x r s =
      mutuals b x r r + ∑ s with r < s, mutuals b x r s := by
    intro r
    have h1 : ({s | r ≤ s} : Finset K) = insert r ({s | r < s} : Finset K) := by
      ext s
      simp [le_iff_eq_or_lt, eq_comm]
    rw [h1, sum_insert (by simp)]
  have hne : ∀ r, ∑ s, S r s = S r r + ∑ s with s ≠ r, S r s := by
    intro r
    rw [filter_ne', add_sum_erase _ _ (mem_univ r)]
  change _ = ∑ r, ∑ s, S r s
  simp only [numMutuals, hle, hne, sum_add_distrib, Fintype.sum_ne_eq_sum_lt, mul_add, mul_sum,
    hdiag]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [hoff (mem_filter_univ _ |>.1 hs).ne, hS s r, two_mul]

omit [Fintype K] in
private theorem sum_mul_sum_pairs (p : AdjArray V Bool → ℝ) (b : V → K) (r s : K)
    (f : AdjArray V Bool → V → V → ℝ) :
    ∑ y, p y * ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, f y i j =
      ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, ∑ y, p y * f y i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

/-- **p. 124** (`holland1983:tie-probability`). `m_rs + a_rs` is the probability that `X_ij = 1` for
`(i, j) ∈ B_r × B_s`. -/
theorem prob_tie {b : V → K} (ρ : ℝ) (θ : K → K → ℝ) {i j : V} (hij : i ≠ j) :
    ∑ y with y.1 i j = true, sbrProb b ρ θ y =
      mutualProb ρ θ (b i) (b j) + asymProb ρ θ (b i) (b j) := by
  have h := sum_sbrProb_mul_dyad b ρ θ hij fun k _ ↦ if k = true then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  rw [h, sum_filter]
  simp [Fintype.sum_prod_type, pairProb]

/-- **p. 124** (`holland1983:mutual-probability`). `m_rs` is the probability of a mutual tie,
`D_ij = (1, 1)`, for any pair in the pair-block `B_r × B_s`. -/
theorem prob_mutual {b : V → K} (ρ : ℝ) (θ : K → K → ℝ) {i j : V} (hij : i ≠ j) :
    ∑ y with y.1 i j = true ∧ y.1 j i = true, sbrProb b ρ θ y = mutualProb ρ θ (b i) (b j) := by
  have h := sum_sbrProb_mul_dyad b ρ θ hij fun k l ↦ if k = true ∧ l = true then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  rw [h, sum_filter]
  simp [Fintype.sum_prod_type, pairProb]

/-- The first equality of **Equation (38)** (`holland1983:eq:38`): the expected value of `M` is half
the sum over the pairs of the probabilities of `D_ij = (1, 1)`. The factor `1 / 2` enters because
each dyad is counted twice. -/
theorem equation38_sum (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    ∑ y, sbrProb b ρ θ y * numMutuals b y =
      1 / 2 * ∑ r, ∑ s, ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        ∑ y with y.1 i j = true ∧ y.1 j i = true, sbrProb b ρ θ y := by
  have h1 : ∀ y : AdjArray V Bool, (numMutuals b y : ℝ) = 1 / 2 * ∑ r, ∑ s,
      ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, ((y.1 i j).toNat : ℝ) * (y.1 j i).toNat := by
    intro y
    have h := congrArg (Nat.cast (R := ℝ)) (two_mul_numMutuals b y)
    push_cast at h
    rw [← h]
    ring
  have h2 : ∑ y, sbrProb b ρ θ y * numMutuals b y =
      1 / 2 * ∑ y, ∑ r, ∑ s, sbrProb b ρ θ y * ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
        ((y.1 i j).toNat : ℝ) * (y.1 j i).toNat := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [h1, mul_left_comm, mul_sum]
    simp only [mul_sum univ]
  rw [h2, sum_comm]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_mul_sum_pairs]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  cases y.1 i j <;> cases y.1 j i <;> simp

/-- **Equation (38)** (`holland1983:eq:38`). The expected value of `M`, as every pair in the
pair-block `B_r × B_s` has probability `m_rs` of a mutual tie. -/
theorem equation38 (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) :
    ∑ y, sbrProb b ρ θ y * numMutuals b y
      = 1 / 2 * ∑ r, ∑ s, numPairs b r s * mutualProb ρ θ r s := by
  rw [equation38_sum]
  refine congrArg _ (sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ sum_pairs b r s ?_)
  rintro i j hij rfl rfl
  exact prob_mutual ρ θ hij

/-- The first equality of **Equation (39)** (`holland1983:eq:39`): the expected value of
`X_{++}(r, s)` is the sum over the pairs of the probabilities of `X_ij = 1`. -/
theorem equation39_sum (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    ∑ y, sbrProb b ρ θ y * ties b y r s =
      ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, ∑ y with y.1 i j = true, sbrProb b ρ θ y := by
  simp only [ties, Nat.cast_sum]
  rw [sum_mul_sum_pairs]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  cases y.1 i j <;> simp

/-- **Equation (39)** (`holland1983:eq:39`). The expected value of `X_{++}(r, s)`, as every pair in
the pair-block `B_r × B_s` has probability `m_rs + a_rs` of a tie. -/
theorem equation39 (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    ∑ y, sbrProb b ρ θ y * ties b y r s =
      numPairs b r s * (mutualProb ρ θ r s + asymProb ρ θ r s) := by
  rw [equation39_sum]
  refine sum_pairs b r s ?_
  rintro i j hij rfl rfl
  exact prob_tie ρ θ hij

/-- **Equations (40) and (41)** (`holland1983:eq:40`). The likelihood equations: `ρ` and `θ` are
maximum likelihood estimates if and only if `M = ½ ∑_rs b_rs m_rs` and
`X_{++}(r, s) = b_rs (m_rs + a_rs)` for all `r`, `s`. -/
theorem equation40_41 (b : V → K) (x : AdjArray V Bool) (ρ : ℝ) (θ : K → K → ℝ) :
    IsMLE b x ρ θ ↔
      (numMutuals b x : ℝ) = 1 / 2 * ∑ r, ∑ s, numPairs b r s * mutualProb ρ θ r s ∧
        ∀ r s, (ties b x r s : ℝ) =
          numPairs b r s * (mutualProb ρ θ r s + asymProb ρ θ r s) := by
  rw [isMLE_iff_moments, equation38]
  simp only [equation39]

/-- The maximum likelihood estimates are unique: `ρ̂` if there are two nodes, and `θ̂_rs`, and so
`m̂_rs`, `â_rs` and `n̂_rs`, for each pair-block that has pairs. -/
theorem isMLE_unique {b : V → K} {x : AdjArray V Bool} {ρ ρ' : ℝ} {θ θ' : K → K → ℝ}
    (h : IsMLE b x ρ θ) (h' : IsMLE b x ρ' θ') :
    (2 ≤ Fintype.card V → ρ = ρ') ∧ ∀ r s, numPairs b r s ≠ 0 → θ r s = θ' r s := by
  rw [isMLE_iff_moments, sbrProb_eq_prob_natural] at h h'
  refine sbrProb_injective b ?_
  rw [sbrProb_eq_prob_natural, sbrProb_eq_prob_natural]
  refine FiniteExpFamily.prob_linearCombination_eq_of_mean_eq _ ?_
  rintro (_ | ⟨r, s⟩)
  · exact h.1.symm.trans h'.1
  · exact (h.2 r s).symm.trans (h'.2 r s)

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
  obtain ⟨h1, h2⟩ := (equation40_41 b x ρ θ).1 h
  simp only [univ_unique, sum_singleton] at h1
  have h2 := h2 default default
  have hb' : (numPairs b default default : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hm : mutualProb ρ θ default default =
      2 * numMutuals b x / numPairs b default default := by
    rw [h1]
    field_simp
  have ha : asymProb ρ θ default default =
      (ties b x default default - 2 * numMutuals b x) / numPairs b default default := by
    rw [h1, h2]
    field_simp
    ring
  refine ⟨hm, ha, ?_⟩
  have h3 := (pairProb_pos_sum ρ θ default default).2.2.2.2
  rw [hm, ha] at h3
  rw [← sub_eq_zero, ← sub_eq_zero.2 h3]
  ring

end Holland1983
