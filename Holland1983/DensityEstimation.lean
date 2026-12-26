module

public import Holland1983.DyadSums
public import NetworkScience.ForMathlib.Probability.Binomial
public import Holland1983.SingleRelation

/-! # Section 2: maximum likelihood estimation of the block densities

The observed block densities are the maximum likelihood estimates (Eqs. (10)–(12)), and the number
of mutual dyads `M(r, s)` of a pair-block is binomial, which gives the estimates of its mean and
variance (Eqs. (13)–(15)). -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset

variable {V K Ω : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

omit [Fintype K] in
/-- The observed block densities are in `[0, 1]`. -/
theorem densityHat_mem_Icc (b : V → K) (x : AdjArray V Bool) (r s : K) :
    densityHat b x r s ∈ Set.Icc 0 1 :=
  ⟨by unfold densityHat; positivity, div_le_one_of_le₀ (mod_cast ties_le_numPairs b x r s)
    (Nat.cast_nonneg _)⟩

/-- The likelihood of `n` Bernoulli trials with `k` successes is smaller at `p` than at the sample
proportion `k / n ≠ p`: with `q = k / n`, the ratio of the likelihoods
`(p / q) ^ k * ((1 - p) / (1 - q)) ^ (n - k)` is less than
`exp (k * (p / q - 1) + (n - k) * ((1 - p) / (1 - q) - 1)) = 1`. -/
private theorem trials_likelihood_lt {n k : ℕ} (hk : k ≤ n) (hn : n ≠ 0) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hne : p ≠ k / n) :
    p ^ k * (1 - p) ^ (n - k) < (k / n : ℝ) ^ k * (1 - k / n) ^ (n - k) := by
  have hn' : (0 : ℝ) < n := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h1 : 0 < p := lt_of_le_of_ne hp.1 (by simpa using hne.symm)
    simpa using pow_lt_one₀ (sub_nonneg.2 hp.2) (sub_lt_self 1 h1) hn
  rcases hk.eq_or_lt with rfl | hkn
  · rw [div_self hn'.ne'] at hne ⊢
    simpa using pow_lt_one₀ hp.1 (lt_of_le_of_ne hp.2 hne) hn
  have hk' : (0 : ℝ) < k := by positivity
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = k / n := ⟨_, rfl⟩
  rw [← hq] at hne ⊢
  have hq0 : 0 < q := hq ▸ div_pos hk' hn'
  have hq1 : 0 < 1 - q := by rw [hq, sub_pos, div_lt_one hn']; exact hkn'
  have h1 (a : ℝ) (ha : 0 ≤ a) (ha' : a ≠ 1) (m : ℕ) (hm : m ≠ 0) :
      a ^ m < Real.exp (m * (a - 1)) := by
    rw [Real.exp_natCast_mul]
    refine pow_lt_pow_left₀ ?_ ha hm
    simpa using Real.add_one_lt_exp (sub_ne_zero.2 ha')
  have h2 := h1 (p / q) (div_nonneg hp.1 hq0.le) (by rwa [ne_eq, div_eq_one_iff_eq hq0.ne']) k
    hk0.ne'
  have h3 := h1 ((1 - p) / (1 - q)) (div_nonneg (sub_nonneg.2 hp.2) hq1.le)
    (by rwa [ne_eq, div_eq_one_iff_eq hq1.ne', sub_right_inj]) (n - k) (Nat.sub_ne_zero_of_lt hkn)
  have h4 := mul_lt_mul'' h2 h3 (by have := hp.1; positivity)
    (pow_nonneg (div_nonneg (sub_nonneg.2 hp.2) hq1.le) _)
  have h5 : (k : ℝ) * (p / q - 1) + ((n - k : ℕ) : ℝ) * ((1 - p) / (1 - q) - 1) = 0 := by
    have hk1 : (k : ℝ) = n * q := by rw [hq]; field_simp
    rw [Nat.cast_sub hk, hk1]
    field_simp
    ring
  rw [← Real.exp_add, h5, Real.exp_zero, div_pow, div_pow, div_mul_div_comm,
    div_lt_one (by positivity)] at h4
  exact h4

omit [Fintype K] in
/-- **Equation (11)** (`holland1983:eq:11`). The marginal likelihood
`L_rs(p) = p^X_{++}(r, s) (1 - p)^(b_rs - X_{++}(r, s))` is largest on `[0, 1]` at the sample
proportion `X_{++}(r, s) / b_rs`, and only there if `b_rs > 0`. -/
theorem equation11 (b : V → K) (x : AdjArray V Bool) (r s : K) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p ^ ties b x r s * (1 - p) ^ (numPairs b r s - ties b x r s) ≤
        densityHat b x r s ^ ties b x r s *
          (1 - densityHat b x r s) ^ (numPairs b r s - ties b x r s) ∧
      (numPairs b r s ≠ 0 →
        p ^ ties b x r s * (1 - p) ^ (numPairs b r s - ties b x r s) =
          densityHat b x r s ^ ties b x r s *
            (1 - densityHat b x r s) ^ (numPairs b r s - ties b x r s) →
        p = densityHat b x r s) := by
  have h1 := ties_le_numPairs b x r s
  rcases eq_or_ne (numPairs b r s) 0 with hn | hn
  · have h2 : ties b x r s = 0 := by omega
    simp [hn, h2]
  rcases eq_or_ne p (densityHat b x r s) with h2 | h2
  · subst h2
    exact ⟨le_rfl, fun _ _ ↦ rfl⟩
  · have h3 := trials_likelihood_lt h1 hn hp h2
    exact ⟨h3.le, fun _ h ↦ absurd h h3.ne⟩

private theorem likelihood_eq_prod (b : V → K) (x : AdjArray V Bool) (π : K → K → ℝ) :
    likelihood b x π = ∏ e : K × K, π e.1 e.2 ^ ties b x e.1 e.2 *
      (1 - π e.1 e.2) ^ (numPairs b e.1 e.2 - ties b x e.1 e.2) := by
  rw [likelihood, Fintype.prod_prod_type]

private theorem factor_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (m n : ℕ) :
    0 ≤ p ^ m * (1 - p) ^ n :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.2 hp.2) _)

/-- **Equation (12)** (`holland1983:eq:12`). The matrix of observed block densities is the maximum
likelihood estimate of the matrix of block densities. -/
theorem equation12 (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) : likelihood b x π ≤ likelihood b x (densityHat b x) := by
  rw [likelihood_eq_prod, likelihood_eq_prod]
  exact prod_le_prod₀ (fun e _ ↦ factor_nonneg (hπ _ _) _ _)
    fun e _ ↦ (equation11 b x e.1 e.2 (hπ _ _)).1

/-- The maximum likelihood estimate of Eq. (12) is unique on the pair-blocks that have pairs. -/
theorem equation12_unique (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (h : likelihood b x π = likelihood b x (densityHat b x))
    {r s : K} (hrs : numPairs b r s ≠ 0) : π r s = densityHat b x r s := by
  have hpos (e : K × K) : 0 < densityHat b x e.1 e.2 ^ ties b x e.1 e.2 *
      (1 - densityHat b x e.1 e.2) ^ (numPairs b e.1 e.2 - ties b x e.1 e.2) :=
    lt_of_lt_of_le (by norm_num)
      (equation11 b x e.1 e.2 (p := 1 / 2) ⟨by norm_num, by norm_num⟩).1
  refine (equation11 b x r s (hπ r s)).2 hrs (by_contra fun hne ↦ h.not_lt ?_)
  rw [likelihood_eq_prod, likelihood_eq_prod]
  by_cases h0 : ∀ e : K × K, 0 < π e.1 e.2 ^ ties b x e.1 e.2 *
      (1 - π e.1 e.2) ^ (numPairs b e.1 e.2 - ties b x e.1 e.2)
  · exact prod_lt_prod₀ (fun e _ ↦ h0 e) (fun e _ ↦ (equation11 b x e.1 e.2 (hπ _ _)).1)
      ⟨(r, s), mem_univ _, lt_of_le_of_ne (equation11 b x r s (hπ r s)).1 hne⟩
  · obtain ⟨e, he⟩ := not_forall.1 h0
    rw [prod_eq_zero (mem_univ e) (le_antisymm (not_lt.1 he) (factor_nonneg (hπ _ _) _ _))]
    exact prod_pos fun e _ ↦ hpos e

/-- **p. 116** (`holland1983:mle-functional`). Given `π̂`, the maximum likelihood estimate of a
function `q` of the block densities, such as the expected value of a function of `X`, is `q(π̂)`: no
value `c` of `q` has a larger likelihood, the likelihood of `c` being the largest one among the
densities with `q(π) = c`. -/
theorem mle_functional (b : V → K) (x : AdjArray V Bool) {γ : Type*} (q : (K → K → ℝ) → γ) (c : γ) :
    sSup {l | ∃ π : K → K → ℝ, (∀ r s, π r s ∈ Set.Icc 0 1) ∧ q π = c ∧ l = likelihood b x π} ≤
      sSup {l | ∃ π : K → K → ℝ, (∀ r s, π r s ∈ Set.Icc 0 1) ∧ q π = q (densityHat b x) ∧
        l = likelihood b x π} := by
  have hhat (r s : K) := densityHat_mem_Icc b x r s
  have h1 : likelihood b x (densityHat b x) ≤ sSup {l | ∃ π : K → K → ℝ,
      (∀ r s, π r s ∈ Set.Icc 0 1) ∧ q π = q (densityHat b x) ∧ l = likelihood b x π} := by
    refine le_csSup ⟨likelihood b x (densityHat b x), ?_⟩ ⟨_, hhat, rfl, rfl⟩
    rintro _ ⟨π, hπ, -, rfl⟩
    exact equation12 b x hπ
  refine (Real.sSup_le ?_ ?_).trans h1
  · rintro _ ⟨π, hπ, -, rfl⟩
    exact equation12 b x hπ
  · rw [likelihood_eq_prod]
    exact prod_nonneg fun e _ ↦ factor_nonneg (hhat _ _) _ _

omit [Fintype K] in
/-- A sum of a symmetric function over the pairs `i ∈ B_r`, `j ∈ B_s` (with `i < j` if `r = s`), as
a sum over the dyads whose nodes are in the blocks `r` and `s`. -/
theorem dyadBlock_sum {M : Type*} [AddCommMonoid M] (b : V → K) (r s : K) (f : V → V → M)
    (hf : ∀ i j, f i j = f j i) :
    (if r = s then ∑ i ∈ block b r, ∑ j ∈ block b s with i < j, f i j
      else ∑ i ∈ block b r, ∑ j ∈ block b s, f i j) =
      ∑ e : {e : V × V // e.1 < e.2} with s(b e.1.1, b e.1.2) = s(r, s), f e.1.1 e.1.2 := by
  have h1 : (univ.filter fun e : {e : V × V // e.1 < e.2} ↦ s(b e.1.1, b e.1.2) = s(r, s)) =
      (univ.filter fun e : V × V ↦ s(b e.1, b e.2) = s(r, s)).subtype fun e ↦ e.1 < e.2 := by
    ext e
    simp
  rw [h1, sum_subtype_eq_sum_filter (f := fun e : V × V ↦ f e.1 e.2)]
  split_ifs with h
  · subst h
    refine (sum_finset_product' _ _ _ fun e ↦ ?_).symm
    simp only [mem_filter, mem_univ, true_and, block, Sym2.eq_iff]
    tauto
  · rw [← sum_product']
    refine sum_nbij' (fun e ↦ if e.1 < e.2 then e else e.swap)
      (fun e ↦ if b e.1 = r then e else e.swap) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ he
      simp only [mem_product, block, mem_filter, mem_univ, true_and] at he ⊢
      obtain ⟨rfl, rfl⟩ := he
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij]
      · exact absurd rfl h
      · simp [hij, hij.not_gt, Sym2.eq_swap]
    · rintro ⟨i, j⟩ he
      simp only [mem_product, block, mem_filter, mem_univ, true_and, Sym2.eq_iff] at he ⊢
      rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h]
    · rintro ⟨i, j⟩ he
      simp only [mem_product, block, mem_filter, mem_univ, true_and] at he
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd he.1 h2
      · exact absurd (h2.symm.trans he.2) h
      · rfl
    · rintro ⟨i, j⟩ he
      simp only [mem_filter] at he
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd he.2 h2
      · exact absurd he.2 h2.not_gt
      · rfl
    · rintro ⟨i, j⟩ _
      split_ifs
      · rfl
      · exact hf i j

omit [Fintype K] in
/-- The number of mutual dyads of a pair-block, as a sum over dyads. -/
theorem dyadBlock_mutuals (b : V → K) (x : AdjArray V Bool) (r s : K) :
    mutuals b x r s = ∑ e : {e : V × V // e.1 < e.2} with s(b e.1.1, b e.1.2) = s(r, s),
      (x.1 e.1.1 e.1.2 && x.1 e.1.2 e.1.1).toNat := by
  have h1 (y z : Bool) : (y && z).toNat = y.toNat * z.toNat := by cases y <;> cases z <;> rfl
  simp only [h1]
  exact dyadBlock_sum b r s (fun i j ↦ (x.1 i j).toNat * (x.1 j i).toNat) fun i j ↦ mul_comm _ _

omit [Fintype K] in
/-- The number of ordered pairs of distinct nodes of a block is twice its number of dyads. -/
theorem dyadBlock_two_mul_card (b : V → K) (r : K) :
    2 * #{e : {e : V × V // e.1 < e.2} | s(b e.1.1, b e.1.2) = s(r, r)} = numPairs b r r := by
  have h1 : #{e : {e : V × V // e.1 < e.2} | s(b e.1.1, b e.1.2) = s(r, r)} =
      #{e : V × V | (e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = r) ∧ e.1 < e.2} := by
    rw [card_eq_sum_ones, ← dyadBlock_sum b r r (fun _ _ ↦ 1) fun _ _ ↦ rfl, ite_eq_left rfl,
      card_eq_sum_ones]
    refine (sum_finset_product' _ _ _ fun e ↦ ?_).symm
    simp only [mem_filter, mem_univ, true_and, block]
    exact ⟨fun h ↦ ⟨h.1.2.1, h.1.2.2, h.2⟩, fun h ↦ ⟨⟨h.2.2.ne, h.1, h.2.1⟩, h.2.2⟩⟩
  have h2 : #{e : V × V | (e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = r) ∧ e.1 < e.2} =
      #{e : V × V | (e.1 ≠ e.2 ∧ b e.1 = r ∧ b e.2 = r) ∧ ¬ e.1 < e.2} := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    · rintro ⟨i, j⟩ he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.swap] at he ⊢
      exact ⟨⟨he.1.1.symm, he.1.2.2, he.1.2.1⟩, he.2.not_gt⟩
    · rintro ⟨i, j⟩ he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.swap] at he ⊢
      exact ⟨⟨he.1.1.symm, he.1.2.2, he.1.2.1⟩, lt_of_le_of_ne (not_lt.1 he.2) he.1.1.symm⟩
  rw [equation6, ← card_filter_add_card_filter_not fun e : V × V ↦ e.1 < e.2, filter_filter,
    filter_filter, ← h2, h1, two_mul]

omit [Fintype K] in
/-- The number of dyads with a node in `B_r` and one in `B_s ≠ B_r`. -/
theorem dyadBlock_card_of_ne (b : V → K) {r s : K} (h : r ≠ s) :
    #{e : {e : V × V // e.1 < e.2} | s(b e.1.1, b e.1.2) = s(r, s)} = numPairs b r s := by
  rw [card_eq_sum_ones, ← dyadBlock_sum b r s (fun _ _ ↦ 1) fun _ _ ↦ rfl]
  simp [h, numPairs]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → AdjArray V Bool} {b : V → K} {π : K → K → ℝ}

omit [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K] [IsProbabilityMeasure P] in
private theorem aemeasurable_mutual (hX : IsStochasticBlockmodel X b P) (i j : V) :
    AEMeasurable (fun ω ↦ ((X ω).1 i j && (X ω).1 j i)) P :=
  (Measurable.of_discrete (f := fun z : Bool × Bool ↦ (z.1 && z.2))).comp_aemeasurable
    ((hX.aemeasurable_apply i j).prodMk (hX.aemeasurable_apply j i))

omit [Fintype V] [Fintype K] [LinearOrder K] [IsProbabilityMeasure P] in
private theorem mutual_iIndepFun (hX : IsStochasticBlockmodel X b P) :
    iIndepFun (fun (e : {e : V × V // e.1 < e.2}) ω ↦
      ((X ω).1 e.1.1 e.1.2 && (X ω).1 e.1.2 e.1.1)) P :=
  (sb_iff_psb.1 hX).1.indep.comp (fun _ z ↦ (z.1 && z.2)) fun _ ↦ .of_discrete

omit [Fintype V] [Fintype K] [LinearOrder K] [IsProbabilityMeasure P] in
/-- **p. 116** (`holland1983:mutual-bernoulli`). In a stochastic blockmodel the products
`X_ij X_ji`, one for each dyad `i < j`, are independent Bernoulli random variables of parameter
`π_rs π_sr`. -/
theorem mutual_bernoulli (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) :
    iIndepFun (fun (e : {e : V × V // e.1 < e.2}) ω ↦
        ((X ω).1 e.1.1 e.1.2 && (X ω).1 e.1.2 e.1.1)) P ∧
      ∀ i j, i ≠ j → P.real {ω | ((X ω).1 i j && (X ω).1 j i) = true} =
        π (b i) (b j) * π (b j) (b i) := by
  refine ⟨mutual_iIndepFun hX, fun i j h ↦ ?_⟩
  have h1 : {ω | ((X ω).1 i j && (X ω).1 j i) = true} =
      (fun ω ↦ (X ω).1 i j) ⁻¹' {true} ∩ (fun ω ↦ (X ω).1 j i) ⁻¹' {true} := by
    ext ω
    simp
  have h2 : IndepFun (fun ω ↦ (X ω).1 i j) (fun ω ↦ (X ω).1 j i) P :=
    hX.indep.indepFun (i := ⟨(i, j), h⟩) (j := ⟨(j, i), h.symm⟩) (by simp [h])
  rw [h1, measureReal_def,
    h2.measure_inter_preimage_eq_mul _ _ (.singleton _) (.singleton _), ENNReal.toReal_mul]
  exact congrArg₂ _ (hd i j h) (hd j i h.symm)

omit [Fintype V] [Fintype K] [LinearOrder K] [IsProbabilityMeasure P] in
private theorem mutual_real (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    {r s : K} {e : {e : V × V // e.1 < e.2}} (he : s(b e.1.1, b e.1.2) = s(r, s)) :
    P.real {ω | ((X ω).1 e.1.1 e.1.2 && (X ω).1 e.1.2 e.1.1) = true} = π r s * π s r := by
  rw [(mutual_bernoulli hX hd).2 _ _ e.2.ne]
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

omit [Fintype K] [IsProbabilityMeasure P] in
/-- **Equation (13)** (`holland1983:eq:13`). `M(r, s)` is a binomial random variable, the sum of
`b_rr / 2` (if `r = s`) or `b_rs` (if `r ≠ s`) independent Bernoulli variables of parameter
`π_rs π_sr`. -/
theorem equation13 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π)
    (hπ : ∀ r s, π r s ∈ Set.Icc 0 1) (r s : K) :
    HasLaw (fun ω ↦ mutuals b (X ω) r s)
      (binomial (if r = s then numPairs b r s / 2 else numPairs b r s)
        (⟨π r s, hπ r s⟩ * ⟨π s r, hπ s r⟩)) P := by
  have h1 : (if r = s then numPairs b r s / 2 else numPairs b r s) =
      #{e : {e : V × V // e.1 < e.2} | s(b e.1.1, b e.1.2) = s(r, s)} := by
    split_ifs with h
    · subst h
      rw [← dyadBlock_two_mul_card, Nat.mul_div_cancel_left _ two_pos]
    · rw [dyadBlock_card_of_ne b h]
  simp only [dyadBlock_mutuals]
  rw [h1]
  exact BernoulliSum.hasLaw_sum_toNat (mutual_iIndepFun hX) (fun e ↦ aemeasurable_mutual hX _ _) _
    fun e he ↦ mutual_real hX hd (mem_filter.1 he).2

omit [Fintype K] [IsProbabilityMeasure P] in
/-- The numbers `M(r, s)`, `r ≤ s`, are independent. -/
theorem mutuals_iIndepFun (hX : IsStochasticBlockmodel X b P) :
    iIndepFun (fun (e : {e : K × K // e.1 ≤ e.2}) ω ↦ mutuals b (X ω) e.1.1 e.1.2) P := by
  simp only [dyadBlock_mutuals]
  refine (BernoulliSum.iIndepFun_sum_toNat (mutual_iIndepFun hX)
    (fun e ↦ aemeasurable_mutual hX _ _) fun e ↦ s(b e.1.1, b e.1.2)).precomp
    (g := fun e : {e : K × K // e.1 ≤ e.2} ↦ s(e.1.1, e.1.2)) ?_
  rintro ⟨⟨r, s⟩, h⟩ ⟨⟨r', s'⟩, h'⟩ he
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · dsimp only at h h' h1 h2
    subst h1 h2
    have h3 := le_antisymm h h'
    subst h3
    rfl

omit [Fintype K] [IsProbabilityMeasure P] in
/-- Only the block densities of the pair-blocks that have pairs matter: with the others set to 0,
all are probabilities. -/
private theorem exists_densities (hX : IsStochasticBlockmodel X b P)
    (hd : HasBlockDensities X b P π) :
    ∃ π' : K → K → ℝ, HasBlockDensities X b P π' ∧ (∀ r s, π' r s ∈ Set.Icc 0 1) ∧
      ∀ r s, numPairs b r s ≠ 0 → π' r s = π r s := by
  have := hX.indep.isProbabilityMeasure
  refine ⟨fun r s ↦ if numPairs b r s = 0 then 0 else π r s, fun i j hij ↦ ?_, fun r s ↦ ?_,
    fun r s h ↦ ite_eq_right h⟩
  · have h : numPairs b (b i) (b j) ≠ 0 := by
      rw [numPairs_eq_sum_card]
      refine (sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, by simp [block], card_pos.2 ⟨j, ?_⟩⟩).ne'
      simp [block, hij.symm]
    dsimp only
    rw [ite_eq_right h, hd i j hij]
  · dsimp only
    split_ifs with h
    · simp
    · obtain ⟨i, hi, h1⟩ := exists_ne_zero_of_sum_ne_zero (numPairs_eq_sum_card b r s ▸ h)
      obtain ⟨j, hj⟩ := card_ne_zero.1 h1
      simp only [block, mem_filter, mem_univ, true_and] at hi hj
      rw [← hi, ← hj.1, ← hd i j hj.2.symm]
      exact ⟨measureReal_nonneg, measureReal_le_one⟩

omit [LinearOrder V] [Fintype K] in
private theorem meanMutuals_congr {b : V → K} {π π' : K → K → ℝ}
    (h : ∀ r s, numPairs b r s ≠ 0 → π' r s = π r s) (r s : K) :
    meanMutuals b π' r s = meanMutuals b π r s ∧ varMutuals b π' r s = varMutuals b π r s := by
  by_cases h0 : numPairs b r s = 0
  · have h1 : numPairs b r r = 0 ∨ r ≠ s := by
      by_cases hrs : r = s
      · exact .inl (hrs ▸ h0)
      · exact .inr hrs
    unfold varMutuals meanMutuals
    split_ifs with hrs
    · subst hrs
      simp [h0]
    · simp [h0]
  · unfold varMutuals meanMutuals
    rw [h r s h0, h s r (numPairs_comm b r s ▸ h0)]
    split_ifs with hrs
    · subst hrs
      rw [h r r h0]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

omit [Fintype K] [IsProbabilityMeasure P] in
/-- **Equation (14)** (`holland1983:eq:14`). The mean of `M(r, s)` in a stochastic blockmodel with
block densities `π`, the mean of the binomial law of Eq. (13); at `π = π̂` it is the maximum
likelihood estimate `M̄(r, s)` (`mle_functional`). -/
theorem equation14 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) (r s : K) :
    P[fun ω ↦ (mutuals b (X ω) r s : ℝ)] = meanMutuals b π r s := by
  obtain ⟨π', hd', hπ', h⟩ := exists_densities hX hd
  rw [← (meanMutuals_congr h r s).1, (equation13 hX hd' hπ' r s).integral_binomial, meanMutuals]
  split_ifs with hrs
  · subst hrs
    rw [← dyadBlock_two_mul_card, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    ring
  · push_cast
    ring

omit [Fintype K] [IsProbabilityMeasure P] in
/-- **Equation (15)** (`holland1983:eq:15`). The variance of `M(r, s)` in a stochastic blockmodel
with block densities `π`, the variance of the binomial law of Eq. (13); at `π = π̂` it is the
maximum likelihood estimate `V̄_M(r, s)` (`mle_functional`). -/
theorem equation15 (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) (r s : K) :
    Var[fun ω ↦ (mutuals b (X ω) r s : ℝ); P] = varMutuals b π r s := by
  obtain ⟨π', hd', hπ', h⟩ := exists_densities hX hd
  rw [← (meanMutuals_congr h r s).2, (equation13 hX hd' hπ' r s).variance_binomial, varMutuals]
  split_ifs with hrs
  · subst hrs
    rw [← dyadBlock_two_mul_card, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    ring
  · push_cast
    ring

private theorem sum_le_eq_sum_subtype {M : Type*} [AddCommMonoid M] (f : K → K → M) :
    ∑ r, ∑ s with r ≤ s, f r s = ∑ e : {e : K × K // e.1 ≤ e.2}, f e.1.1 e.1.2 := by
  rw [← sum_subtype (univ.filter fun e : K × K ↦ e.1 ≤ e.2) (by simp) fun e : K × K ↦ f e.1 e.2,
    sum_filter, Fintype.sum_prod_type]
  simp only [sum_filter]

/-- The mean and the variance of the number `M` of mutual dyads: the sums of those of the `M(r, s)`,
`r ≤ s`, as in the definitions of `M̄` and `V̄` before Eq. (16) (`holland1983:mbar`). -/
theorem numMutuals_mean_var (hX : IsStochasticBlockmodel X b P) (hd : HasBlockDensities X b P π) :
    P[fun ω ↦ (numMutuals b (X ω) : ℝ)] = ∑ r, ∑ s with r ≤ s, meanMutuals b π r s ∧
      Var[fun ω ↦ (numMutuals b (X ω) : ℝ); P] = ∑ r, ∑ s with r ≤ s, varMutuals b π r s := by
  have h1 (r s : K) : MemLp (fun ω ↦ (mutuals b (X ω) r s : ℝ)) 2 P := by
    simp only [dyadBlock_mutuals]
    exact BernoulliSum.memLp_sum_toNat (fun e ↦ aemeasurable_mutual hX _ _) _
  have h2 : (fun ω ↦ (numMutuals b (X ω) : ℝ)) =
      ∑ e : {e : K × K // e.1 ≤ e.2}, fun ω ↦ (mutuals b (X ω) e.1.1 e.1.2 : ℝ) := by
    ext ω
    rw [numMutuals, sum_le_eq_sum_subtype, Finset.sum_apply, Nat.cast_sum]
  constructor
  · rw [h2, sum_le_eq_sum_subtype, ← sum_congr rfl fun e _ ↦ equation14 hX hd _ _,
      ← integral_finsetSum _ fun e _ ↦ (h1 _ _).integrable one_le_two]
    exact congrArg (integral P) (funext fun ω ↦ Finset.sum_apply ω _ _)
  · rw [h2, sum_le_eq_sum_subtype, IndepFun.variance_sum fun e _ ↦ h1 _ _]
    · exact sum_congr rfl fun e _ ↦ equation15 hX hd _ _
    · intro e _ e' _ hne
      exact ((mutuals_iIndepFun hX).indepFun hne).comp (φ := fun n : ℕ ↦ (n : ℝ))
        (ψ := fun n : ℕ ↦ (n : ℝ)) .of_discrete .of_discrete

end Holland1983
