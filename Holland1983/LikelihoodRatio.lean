module

public import Holland1983.LogLinear
public import Holland1983.ReciprocityStatistic
public import NetworkScience.ForMathlib.Probability.ChiSquared

/-! # Section 3.3: testing the fit of a stochastic blockmodel

The likelihood ratio test of `H₀ : ρ = 0` (Eq. (49)) against `H_A` (Eq. (50)), its statistic in
terms of the maximum likelihood estimates, Eqs. (51)–(54), and its asymptotic distribution. -/

@[expose] public section

namespace Holland1983

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace LikelihoodRatio

open ReciprocityStatistic

section DyadLaw

/-- The probability that a tie of probability `p` has the value `k`. -/
noncomputable def tieProb (p : ℝ) (k : Bool) : ℝ := bif k then p else 1 - p

/-- The product `(k - p) (l - q)` of the centred values of the two ties of a dyad. -/
noncomputable def centred (p q : ℝ) (k l : Bool) : ℝ := ((k.toNat : ℝ) - p) * ((l.toNat : ℝ) - q)

/-- The law of two independent ties of probabilities `p` and `q`, tilted by the factor
`1 + c (k - p) (l - q)`. -/
noncomputable def tilted (c p q : ℝ) (k l : Bool) : ℝ :=
  tieProb p k * tieProb q l * (1 + c * centred p q k l)

/-- The mean of `exp (c (k - p) (l - q))` for independent ties of probabilities `p'` and `q'`. -/
noncomputable def mgf (c p q p' q' : ℝ) : ℝ :=
  ∑ k, ∑ l, tieProb p' k * tieProb q' l * Real.exp (c * centred p q k l)

/-- The probabilities of the values of a tie are nonnegative. -/
theorem tieProb_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : Bool) : 0 ≤ tieProb p k := by
  cases k
  · exact sub_nonneg.2 hp.2
  · exact hp.1

/-- The probabilities of the values of a tie are positive if `0 < p < 1`. -/
theorem tieProb_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (k : Bool) : 0 < tieProb p k := by
  cases k
  · exact sub_pos.2 hp.2
  · exact hp.1

/-- The product of the centred values of two ties is at most 1 in absolute value. -/
theorem abs_centred_le {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (k l : Bool) :
    |centred p q k l| ≤ 1 := by
  have h : ∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → ∀ k : Bool, |(k.toNat : ℝ) - p| ≤ 1 := by
    intro p hp k
    rw [abs_le]
    cases k <;> simp <;> constructor <;> linarith [hp.1, hp.2]
  rw [centred, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h hp k)).trans (h hq l)

/-- The means under the tilted law of the functions that enter the logarithm of a pair
probability. -/
theorem sum_tilted (c p q α β γ δ : ℝ) :
    ∑ k : Bool, ∑ l : Bool, tilted c p q k l *
        (α * (k.toNat * l.toNat) + β * k.toNat + γ * l.toNat + δ) =
      α * (p * q + c * (p * (1 - p) * (q * (1 - q)))) + β * p + γ * q + δ := by
  simp only [Fintype.sum_bool, tilted, tieProb, centred, Bool.cond_true, Bool.cond_false,
    Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
  ring

/-- The mean of a function of the first tie, plus one of the second tie, under the tilted law. -/
theorem sum_tilted_add (c p q : ℝ) (f g : Bool → ℝ) :
    ∑ k, ∑ l, tilted c p q k l * (f k + g l) =
      p * f true + (1 - p) * f false + (q * g true + (1 - q) * g false) := by
  simp only [Fintype.sum_bool, tilted, tieProb, centred, Bool.cond_true, Bool.cond_false,
    Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
  ring

/-- The moments of `(k - p) (l - q)` for independent ties of probabilities `p` and `q`. -/
theorem sum_tieProb_centred (p q α β γ : ℝ) :
    ∑ k, ∑ l, tieProb p k * tieProb q l *
        (α + β * centred p q k l + γ * centred p q k l ^ 2) =
      α + γ * (p * (1 - p) * (q * (1 - q))) := by
  simp only [Fintype.sum_bool, tieProb, centred, Bool.cond_true, Bool.cond_false, Bool.toNat_true,
    Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
  ring

/-- `(1 + u) log (1 + u) ≤ u + u² / 2 + |u|³ / 3` for `|u| ≤ 1 / 2`. -/
theorem one_add_mul_log_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    (1 + u) * Real.log (1 + u) ≤ u + u ^ 2 / 2 + |u| ^ 3 / 3 := by
  obtain ⟨hl, hr⟩ := abs_le.1 hu
  -- the function `g` has the derivative `x ^ 3 / (1 + x)` and vanishes at 0
  set g : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x) with hg
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt g (x ^ 3 / (1 + x)) x := by
    intro x hx
    have h0 : (1 : ℝ) + x ≠ 0 := by linarith
    have h1 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub (((hasDerivAt_id x).const_add 1).log h0)
    refine h1.congr_deriv ?_
    simp only [id]
    push_cast
    field_simp
    ring
  have hg0 : g 0 = 0 := by simp [hg]
  have hgu : 0 ≤ g u := by
    rw [← hg0]
    rcases le_total 0 u with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx ↦ (hd x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
      · rw [interior_Ici] at hx
        exact (hd x (by linarith [Set.mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hx
        have := Set.mem_Ioi.1 hx
        rw [(hd x (by linarith)).deriv]
        positivity
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0)
        (fun x hx ↦ (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) ⟨hl, h⟩ ⟨by norm_num, le_rfl⟩ h
      · rw [interior_Icc] at hx
        exact (hd x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x (by linarith [hx.1])).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) hx.2.le)
          (by linarith [hx.1])
  have h1 : Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
    simpa [hg] using hgu
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + u)
  have h3 : (1 + u) * (u - u ^ 2 / 2 + u ^ 3 / 3) = u + u ^ 2 / 2 + (-u ^ 3 / 6 + u ^ 4 / 3) := by
    ring
  have h4 : -u ^ 3 ≤ |u| ^ 3 := by
    rw [← abs_pow]; exact neg_le_abs _
  have h5 : u ^ 4 ≤ 1 / 2 * |u| ^ 3 := by
    have : u ^ 4 = |u| * |u| ^ 3 := by rw [← pow_succ', Even.pow_abs (by decide)]
    rw [this]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  linarith

/-- `exp y ≤ 1 + y + y² / 2 + |y|³ / 2` for `|y| ≤ 1`. -/
theorem exp_le_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + |y| ^ 3 / 2 := by
  have h := (abs_le.1 (Real.exp_bound hy (n := 3) (by norm_num))).2
  have h0 : (0 : ℝ) ≤ |y| ^ 3 := by positivity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private theorem abs_mul_pow_le {c w : ℝ} (hw : |w| ≤ 1) : |c * w| ^ 3 ≤ |c| ^ 3 * w ^ 2 := by
  rw [abs_mul, mul_pow, ← sq_abs w, pow_succ |w|]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hw) (by positivity)

/-- **Gibbs' inequality** for the law of a dyad: under the tilted law, the mean of the logarithm of
the ratio of a pair probability to the law of two independent ties is largest for the tilted law
itself, and at most its second order expansion with a cubic error. -/
theorem sum_tilted_log_le {c p q : ℝ} (hc : |c| ≤ 1 / 2) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) {f : Bool → Bool → ℝ} (hf : ∀ k l, 0 < f k l)
    (h1 : ∑ k, ∑ l, f k l = 1) :
    ∑ k, ∑ l, tilted c p q k l *
        (Real.log (f k l) - (Real.log (tieProb p k) + Real.log (tieProb q l))) ≤
      (c ^ 2 / 2 + |c| ^ 3 / 3) * (p * (1 - p) * (q * (1 - q))) := by
  have key : ∀ k l, tilted c p q k l *
      (Real.log (f k l) - (Real.log (tieProb p k) + Real.log (tieProb q l))) ≤
      f k l + tieProb p k * tieProb q l * (-1 + 0 * centred p q k l +
        (c ^ 2 / 2 + |c| ^ 3 / 3) * centred p q k l ^ 2) := by
    intro k l
    have hw := abs_centred_le hp hq k l
    set w := centred p q k l with hw_def
    have hu : |c * w| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hc
    have hu0 : 0 < 1 + c * w := by linarith [(abs_le.1 hu).1]
    rcases (tieProb_nonneg hp k).eq_or_lt with h | h
    · simp only [tilted, ← h, zero_mul, add_zero]
      exact (hf k l).le
    rcases (tieProb_nonneg hq l).eq_or_lt with h' | h'
    · simp only [tilted, ← h', zero_mul, mul_zero, add_zero]
      exact (hf k l).le
    rw [tilted, ← hw_def]
    have hβ := mul_pos h h'
    rw [← Real.log_mul h.ne' h'.ne']
    set β := tieProb p k * tieProb q l
    have hQ := mul_pos hβ hu0
    have h2 : Real.log (f k l) - Real.log β =
        Real.log (f k l / (β * (1 + c * w))) + Real.log (1 + c * w) := by
      rw [Real.log_div (hf k l).ne' hQ.ne', Real.log_mul hβ.ne' hu0.ne']
      ring
    have h3 : β * (1 + c * w) * Real.log (f k l / (β * (1 + c * w))) ≤
        f k l - β * (1 + c * w) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hf k l) hQ)) hQ.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hQ.ne'] at this
    have h4 : β * ((1 + c * w) * Real.log (1 + c * w)) ≤
        β * (c * w + (c * w) ^ 2 / 2 + |c| ^ 3 * w ^ 2 / 3) := by
      refine mul_le_mul_of_nonneg_left ((one_add_mul_log_le hu).trans ?_) hβ.le
      linarith [abs_mul_pow_le (c := c) hw]
    calc β * (1 + c * w) * (Real.log (f k l) - Real.log β)
        = β * (1 + c * w) * Real.log (f k l / (β * (1 + c * w))) +
            β * ((1 + c * w) * Real.log (1 + c * w)) := by rw [h2]; ring
      _ ≤ _ := add_le_add h3 h4
      _ = _ := by ring
  refine (sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ key k l).trans_eq ?_
  simp only [sum_add_distrib (f := fun l ↦ f _ l), sum_add_distrib (f := fun k ↦ ∑ l, f k l)]
  rw [h1, sum_tieProb_centred]
  ring

/-- The mean of `exp (c (k - p) (l - q))` is at least 1. -/
theorem one_le_mgf {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (c : ℝ) :
    1 ≤ mgf c p q p q := by
  have h := sum_tieProb_centred p q 1 c 0
  rw [zero_mul, add_zero] at h
  rw [← h, mgf]
  refine sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (tieProb_nonneg hp k) (tieProb_nonneg hq l))
  rw [zero_mul, add_zero, add_comm]
  exact Real.add_one_le_exp _

/-- The second order expansion of the mean of `exp (c (k - p) (l - q))`, with a cubic error. -/
theorem mgf_le {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) {c : ℝ} (hc : |c| ≤ 1) :
    mgf c p q p q ≤ 1 + (c ^ 2 / 2 + |c| ^ 3 / 2) * (p * (1 - p) * (q * (1 - q))) := by
  rw [← sum_tieProb_centred p q 1 c, mgf]
  refine sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (tieProb_nonneg hp k) (tieProb_nonneg hq l))
  have hw := abs_centred_le hp hq k l
  have hu : |c * centred p q k l| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hc
  refine (exp_le_of_abs_le_one hu).trans ?_
  linarith [abs_mul_pow_le (c := c) hw]

/-- The mean of `exp (c (k - p) (l - q))` is positive. -/
theorem mgf_pos {p' q' : ℝ} (hp : p' ∈ Set.Ioo 0 1) (hq : q' ∈ Set.Ioo 0 1) (c p q : ℝ) :
    0 < mgf c p q p' q' :=
  sum_pos (fun k _ ↦ sum_pos (fun l _ ↦ mul_pos (mul_pos (tieProb_pos hp k) (tieProb_pos hq l))
    (Real.exp_pos _)) univ_nonempty) univ_nonempty

end DyadLaw

section Likelihood

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

omit [LinearOrder K] in
/-- A sum over all the pair-blocks, with each pair-block taken together with its transpose. -/
theorem sum_eq_half_add_swap (f : K → K → ℝ) :
    ∑ r, ∑ s, f r s = 1 / 2 * ∑ r, ∑ s, (f r s + f s r) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun r s ↦ f s r)]
  ring

omit [Fintype K] [LinearOrder K] in
/-- The logarithm of a pair probability is linear in the ties of the dyad. -/
theorem log_pairProb_eq (ρ : ℝ) (θ : K → K → ℝ) (r s : K) (k l : Bool) :
    Real.log (pairProb ρ θ r s k l) = ρ * (k.toNat * l.toNat) + θ r s * k.toNat +
      θ s r * l.toNat + -Real.log (pairNormalizer ρ θ r s) := by
  have hN := (pairNormalizer_pos ρ θ r s).ne'
  have hN' := (pairNormalizer_pos ρ θ s r).ne'
  cases k <;> cases l
  · simp [pairProb, nullProb]
  · rw [pairProb, asymProb, Real.log_div (Real.exp_pos _).ne' hN', Real.log_exp,
      pairNormalizer_comm]
    simp
    ring
  · rw [pairProb, asymProb, Real.log_div (Real.exp_pos _).ne' hN, Real.log_exp]
    simp
    ring
  · rw [pairProb, mutualProb, Real.log_div (Real.exp_pos _).ne' hN, Real.log_exp]
    simp
    ring

omit [Fintype K] [LinearOrder K] in
/-- The pair probabilities are positive. -/
theorem pairProb_pos (ρ : ℝ) (θ : K → K → ℝ) (r s : K) (k l : Bool) :
    0 < pairProb ρ θ r s k l := by
  obtain ⟨h1, h2, h3, h4, -⟩ := pairProb_pos_sum ρ θ r s
  cases k <;> cases l <;> assumption

omit [Fintype K] [LinearOrder K] in
/-- The pair probabilities add up to 1. -/
theorem sum_pairProb (ρ : ℝ) (θ : K → K → ℝ) (r s : K) :
    ∑ k, ∑ l, pairProb ρ θ r s k l = 1 := by
  simp only [Fintype.sum_bool, pairProb]
  linarith [(pairProb_pos_sum ρ θ r s).2.2.2.2]

/-- The log-likelihood of the parameters `ρ`, `θ` as a sum over the pair-blocks. -/
theorem log_sbrProb_eq_sum (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    Real.log (sbrProb b ρ θ x) = 1 / 2 * ∑ r, ∑ s, ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i,
      Real.log (pairProb ρ θ r s (x.1 i j) (x.1 j i)) := by
  rw [sbrProb_eq_prod, Real.log_prod fun i _ ↦ (prod_pos fun j _ ↦ pairProb_pos _ _ _ _ _ _).ne',
    ← sum_dyads b (F := fun r s i j ↦ Real.log (pairProb ρ θ r s (x.1 i j) (x.1 j i)))]
  · exact sum_congr rfl fun i _ ↦ Real.log_prod fun j _ ↦ (pairProb_pos _ _ _ _ _ _).ne'
  · intro r s i j
    rw [log_pairProb_eq, log_pairProb_eq, pairNormalizer_comm]
    ring

/-- The log-likelihood of the parameters `ρ`, `θ` in terms of the sufficient statistics. -/
theorem log_sbrProb (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    Real.log (sbrProb b ρ θ x) = ρ * numMutuals b x +
      1 / 2 * ∑ r, ∑ s, (θ r s * ties b x r s + θ s r * ties b x s r -
        numPairs b r s * Real.log (pairNormalizer ρ θ r s)) := by
  rw [log_sbrProb_eq_sum, numMutuals_eq, mul_left_comm, ← mul_add]
  congr 1
  simp only [mul_sum (a := ρ), ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [ties_eq_sum_swap b x r s, numPairs_eq_sum, ties]
  push_cast
  simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [log_pairProb_eq]
  ring

omit [Fintype K] in
/-- The factors of the likelihood of the observed block densities are not zero. -/
theorem densityHat_factor_ne_zero (b : V → K) (x : AdjArray V Bool) (r s : K) :
    densityHat b x r s ^ ties b x r s *
      (1 - densityHat b x r s) ^ (numPairs b r s - ties b x r s) ≠ 0 := by
  have h := numPairs_mul_densityHat b x r s
  refine mul_ne_zero ?_ ?_
  · by_cases h0 : ties b x r s = 0
    · simp [h0]
    · refine pow_ne_zero _ fun h1 ↦ h0 ?_
      rw [h1, mul_zero] at h
      exact_mod_cast h.symm
  · by_cases h0 : numPairs b r s - ties b x r s = 0
    · simp [h0]
    · refine pow_ne_zero _ fun h1 ↦ h0 ?_
      rw [← sub_eq_zero.1 h1, mul_one] at h
      have : numPairs b r s = ties b x r s := by exact_mod_cast h
      omega

/-- The logarithm of the likelihood of Eq. (10). -/
theorem log_likelihood (b : V → K) (x : AdjArray V Bool) {π : K → K → ℝ}
    (h : ∀ r s, π r s ^ ties b x r s * (1 - π r s) ^ (numPairs b r s - ties b x r s) ≠ 0) :
    Real.log (likelihood b x π) = ∑ r, ∑ s, (ties b x r s * Real.log (π r s) +
      (numPairs b r s - ties b x r s) * Real.log (1 - π r s)) := by
  rw [likelihood, Real.log_prod fun r _ ↦ prod_ne_zero_iff.2 fun s _ ↦ h r s]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Real.log_prod fun s _ ↦ h r s]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Real.log_mul (left_ne_zero_of_mul (h r s)) (right_ne_zero_of_mul (h r s)), Real.log_pow,
    Real.log_pow, Nat.cast_sub (ties_le_numPairs b x r s)]

/-- The likelihood of the observed block densities is positive. -/
theorem likelihood_densityHat_pos (b : V → K) (x : AdjArray V Bool) :
    0 < likelihood b x (densityHat b x) := by
  refine lt_of_le_of_ne ?_ (Ne.symm ?_)
  · refine prod_nonneg fun r _ ↦ prod_nonneg fun s _ ↦ mul_nonneg (pow_nonneg ?_ _)
      (pow_nonneg ?_ _)
    · exact (densityHat_mem_Icc b x r s).1
    · exact sub_nonneg.2 (densityHat_mem_Icc b x r s).2
  · exact prod_ne_zero_iff.2 fun r _ ↦ prod_ne_zero_iff.2 fun s _ ↦
      densityHat_factor_ne_zero b x r s

/-- `M - M̄ = c W` for the statistics of the tilted laws. -/
theorem numMutuals_eq_of_sub_mean {b : V → K} {x : AdjArray V Bool} {c : ℝ}
    (hS : (numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s =
      c * adjustedVariance b (densityHat b x)) :
    (numMutuals b x : ℝ) = 1 / 2 * ∑ r, ∑ s, numPairs b r s *
      (densityHat b x r s * densityHat b x s r + c * (densityHat b x r s *
        (1 - densityHat b x r s) * (densityHat b x s r * (1 - densityHat b x s r)))) := by
  rw [sub_eq_iff_eq_add.1 hS, adjustedVariance_eq, sum_meanMutuals, mul_left_comm, ← mul_add]
  congr 1
  simp only [mul_sum (a := c), ← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ by ring

/-- The upper bound for the log-likelihood of the stochastic blockmodel with reciprocity, by Gibbs'
inequality: with `M - M̄ = c W`, `|c| ≤ 1 / 2`, no log-likelihood exceeds that of the observed block
densities by more than `(c² / 2 + |c|³ / 3) W`. -/
theorem log_sbrProb_le {b : V → K} {x : AdjArray V Bool} {c : ℝ} (hc : |c| ≤ 1 / 2)
    (hS : (numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s =
      c * adjustedVariance b (densityHat b x)) (ρ : ℝ) (θ : K → K → ℝ) :
    Real.log (sbrProb b ρ θ x) ≤ Real.log (likelihood b x (densityHat b x)) +
      (c ^ 2 / 2 + |c| ^ 3 / 3) * adjustedVariance b (densityHat b x) := by
  -- the two log-likelihoods are means under the tilted laws
  have h1 : Real.log (sbrProb b ρ θ x) = 1 / 2 * ∑ r, ∑ s, numPairs b r s *
      ∑ k, ∑ l, tilted c (densityHat b x r s) (densityHat b x s r) k l *
        Real.log (pairProb ρ θ r s k l) := by
    simp only [log_pairProb_eq, sum_tilted]
    rw [log_sbrProb, numMutuals_eq_of_sub_mean hS, mul_left_comm, ← mul_add]
    congr 1
    simp only [mul_sum (a := ρ), ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [← numPairs_mul_densityHat, ← numPairs_mul_densityHat, numPairs_comm b s r]
    ring
  have h2 : Real.log (likelihood b x (densityHat b x)) = 1 / 2 * ∑ r, ∑ s, numPairs b r s *
      ∑ k, ∑ l, tilted c (densityHat b x r s) (densityHat b x s r) k l *
        (Real.log (tieProb (densityHat b x r s) k) +
          Real.log (tieProb (densityHat b x s r) l)) := by
    rw [log_likelihood b x (densityHat_factor_ne_zero b x), sum_eq_half_add_swap]
    congr 1
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [sum_tilted_add c _ _ (fun k ↦ Real.log (tieProb (densityHat b x r s) k)) fun l ↦
      Real.log (tieProb (densityHat b x s r) l), ← numPairs_mul_densityHat,
      ← numPairs_mul_densityHat, numPairs_comm b s r]
    simp only [tieProb, Bool.cond_true, Bool.cond_false]
    ring
  rw [h1, h2, adjustedVariance_eq, mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [mul_sum (a := c ^ 2 / 2 + |c| ^ 3 / 3), ← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ ?_
  rw [mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h3 := sum_tilted_log_le hc (densityHat_mem_Icc b x r s) (densityHat_mem_Icc b x s r)
    (pairProb_pos ρ θ r s) (sum_pairProb ρ θ r s)
  simp only [mul_sub, sum_sub_distrib] at h3
  linarith

/-- The parameters with density proportional to that of the stochastic blockmodel with block
densities `π` times `exp (c ∑_d w_d)`, with `w_d` the product of the ties of the dyad `d` centred at
`π̂`. -/
noncomputable def tiltedParam (b : V → K) (x : AdjArray V Bool) (c : ℝ) (π : K → K → ℝ) (r s : K) :
    ℝ :=
  Real.log (π r s) - Real.log (1 - π r s) - c * densityHat b x s r

/-- The log-likelihood of the parameters `tiltedParam`. -/
theorem log_sbrProb_tiltedParam (b : V → K) (x : AdjArray V Bool) (c : ℝ) {π : K → K → ℝ}
    (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) :
    Real.log (sbrProb b c (tiltedParam b x c π) x) =
      c * ((numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s) +
        Real.log (likelihood b x π) - 1 / 2 * ∑ r, ∑ s, numPairs b r s *
          Real.log (mgf c (densityHat b x r s) (densityHat b x s r) (π r s) (π s r)) := by
  have hN : ∀ r s, Real.log (pairNormalizer c (tiltedParam b x c π) r s) =
      -(c * (densityHat b x r s * densityHat b x s r)) +
        Real.log (mgf c (densityHat b x r s) (densityHat b x s r) (π r s) (π s r)) -
        Real.log (1 - π r s) - Real.log (1 - π s r) := by
    intro r s
    have h1 := (hπ r s).1
    have h2 := sub_pos.2 (hπ r s).2
    have h3 := (hπ s r).1
    have h4 := sub_pos.2 (hπ s r).2
    have h5 : pairNormalizer c (tiltedParam b x c π) r s =
        Real.exp (-(c * (densityHat b x r s * densityHat b x s r))) *
          mgf c (densityHat b x r s) (densityHat b x s r) (π r s) (π s r) /
            ((1 - π r s) * (1 - π s r)) := by
      have he : ∀ r s, Real.exp (tiltedParam b x c π r s) =
          π r s / (1 - π r s) * Real.exp (-(c * densityHat b x s r)) := by
        intro r s
        rw [tiltedParam, sub_eq_add_neg _ (c * _), Real.exp_add, Real.exp_sub,
          Real.exp_log (hπ r s).1, Real.exp_log (sub_pos.2 (hπ r s).2)]
      rw [eq_div_iff (mul_pos h2 h4).ne', pairNormalizer, Real.exp_add, Real.exp_add, he, he, mgf]
      simp only [Fintype.sum_bool, tieProb, centred, Bool.cond_true, Bool.cond_false,
        Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
      generalize densityHat b x r s = p
      generalize densityHat b x s r = q
      have e1 : Real.exp (c * ((1 - p) * (1 - q))) =
          Real.exp (c * (p * q)) * Real.exp (-(c * q)) * Real.exp (-(c * p)) * Real.exp c := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (c * ((1 - p) * (0 - q))) =
          Real.exp (c * (p * q)) * Real.exp (-(c * q)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (c * ((0 - p) * (1 - q))) =
          Real.exp (c * (p * q)) * Real.exp (-(c * p)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e4 : Real.exp (c * ((0 - p) * (0 - q))) = Real.exp (c * (p * q)) := by
        congr 1; ring
      have e5 : Real.exp (-(c * (p * q))) = (Real.exp (c * (p * q)))⁻¹ := Real.exp_neg _
      have e6 := Real.exp_ne_zero (c * (p * q))
      rw [e1, e2, e3, e4, e5]
      have h2' := h2.ne'
      have h4' := h4.ne'
      field_simp
      ring
    rw [h5, Real.log_div (mul_pos (Real.exp_pos _) (mgf_pos (hπ r s) (hπ s r) _ _ _)).ne'
      (mul_pos h2 h4).ne', Real.log_mul (Real.exp_pos _).ne' (mgf_pos (hπ r s) (hπ s r) _ _ _).ne',
      Real.log_exp, Real.log_mul h2.ne' h4.ne']
    ring
  rw [log_sbrProb, log_likelihood b x fun r s ↦ (mul_pos (pow_pos (hπ r s).1 _)
    (pow_pos (sub_pos.2 (hπ r s).2) _)).ne', sum_meanMutuals,
    sum_eq_half_add_swap fun r s ↦ ties b x r s * Real.log (π r s) +
      (numPairs b r s - ties b x r s) * Real.log (1 - π r s)]
  have h6 : ∀ A B C D : ℝ, B = -(c * C) + D →
      c * A + 1 / 2 * B = c * (A - 1 / 2 * C) + 1 / 2 * D := by
    intro A B C D h
    rw [h]; ring
  rw [h6 _ _ (∑ r, ∑ s, numPairs b r s * (densityHat b x r s * densityHat b x s r))
    (∑ r, ∑ s, (ties b x r s * Real.log (π r s) +
      (numPairs b r s - ties b x r s) * Real.log (1 - π r s) +
      (ties b x s r * Real.log (π s r) + (numPairs b s r - ties b x s r) * Real.log (1 - π s r)) -
      numPairs b r s *
        Real.log (mgf c (densityHat b x r s) (densityHat b x s r) (π r s) (π s r))))]
  · simp only [sum_sub_distrib]
    ring
  · simp only [mul_sum (a := c), ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [hN, tiltedParam, tiltedParam, ← numPairs_mul_densityHat, ← numPairs_mul_densityHat,
      numPairs_comm b s r]
    ring

/-- The lower bound for the largest log-likelihood with a given `ρ = c`: that of the parameters
`tiltedParam` at the observed block densities, approached by block densities in `(0, 1)`. -/
theorem le_of_forall_log_sbrProb_le {b : V → K} {x : AdjArray V Bool} {c B : ℝ}
    (h : ∀ θ, Real.log (sbrProb b c θ x) ≤ B) :
    c * ((numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s) +
      Real.log (likelihood b x (densityHat b x)) - 1 / 2 * ∑ r, ∑ s, numPairs b r s *
        Real.log (mgf c (densityHat b x r s) (densityHat b x s r) (densityHat b x r s)
          (densityHat b x s r)) ≤ B := by
  -- the densities `(1 - ε) π̂ + ε / 2` are in `(0, 1)` for `0 < ε < 1`
  let p : ℝ → K → K → ℝ := fun ε r s ↦ (1 - ε) * densityHat b x r s + ε / 2
  have hp0 : p 0 = densityHat b x := by
    funext r s; simp [p]
  have hp : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r s, p ε r s ∈ Set.Ioo 0 1 := by
    intro ε hε r s
    obtain ⟨h1, h2⟩ := densityHat_mem_Icc b x r s
    have h3 := mul_nonneg (sub_pos.2 hε.2).le h1
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hε.2).le
    simp only [p]
    constructor <;> linarith [hε.1, hε.2]
  let F : ℝ → ℝ := fun ε ↦
    c * ((numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s) +
      Real.log (likelihood b x (p ε)) - 1 / 2 * ∑ r, ∑ s, numPairs b r s *
        Real.log (mgf c (densityHat b x r s) (densityHat b x s r) (p ε r s) (p ε s r))
  have hpc : ∀ r s, Continuous fun ε ↦ p ε r s := by
    intro r s
    simp only [p]
    fun_prop
  have hF : ContinuousAt F 0 := by
    refine (continuousAt_const.add (ContinuousAt.log ?_ ?_)).sub (continuousAt_const.mul
      (tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun s _ ↦
        continuousAt_const.mul (ContinuousAt.log ?_ ?_)))
    · refine Continuous.continuousAt ?_
      simp only [likelihood]
      exact continuous_finsetProd _ fun r _ ↦ continuous_finsetProd _ fun s _ ↦
        ((hpc r s).pow _).mul ((continuous_const.sub (hpc r s)).pow _)
    · rw [hp0]
      exact (likelihood_densityHat_pos b x).ne'
    · refine Continuous.continuousAt ?_
      have ht : ∀ k r s, Continuous fun ε ↦ tieProb (p ε r s) k := by
        intro k r s
        cases k
        · exact continuous_const.sub (hpc r s)
        · exact hpc r s
      simp only [mgf]
      exact continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
        ((ht k r s).mul (ht l s r)).mul continuous_const
    · rw [hp0]
      exact (one_pos.trans_le
        (one_le_mgf (densityHat_mem_Icc b x r s) (densityHat_mem_Icc b x s r) c)).ne'
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hF.mono_left nhdsWithin_le_nhds
  have hle : F 0 ≤ B := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    exact (log_sbrProb_tiltedParam b x c (hp ε hε)).symm.trans_le (h _)
  simpa only [F, hp0] using hle

/-- An upper bound for the log-likelihoods with `ρ = 0` is an upper bound for that of the observed
block densities. -/
theorem log_likelihood_densityHat_le {b : V → K} {x : AdjArray V Bool} {B : ℝ}
    (h : ∀ θ, Real.log (sbrProb b 0 θ x) ≤ B) :
    Real.log (likelihood b x (densityHat b x)) ≤ B := by
  have h1 := le_of_forall_log_sbrProb_le h
  have h2 : ∀ p q : ℝ, mgf 0 p q p q = 1 := by
    intro p q
    simp only [mgf, tieProb, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, zero_mul,
      Real.exp_zero]
    ring
  simpa only [h2, Real.log_one, mul_zero, sum_const_zero, zero_mul, zero_add, sub_zero] using h1

/-- The log-likelihoods are at most 0. -/
theorem log_sbrProb_nonpos (b : V → K) (ρ : ℝ) (θ : K → K → ℝ) (x : AdjArray V Bool) :
    Real.log (sbrProb b ρ θ x) ≤ 0 := by
  obtain ⟨h1, h2⟩ := sbrProb_pos_sum b ρ θ
  refine Real.log_nonpos (h1 x).le ?_
  rw [← h2]
  exact single_le_sum (fun y _ ↦ (h1 y).le) (mem_univ x)

end Likelihood

end LikelihoodRatio

section Statistic

open ReciprocityStatistic LikelihoodRatio

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K] [LinearOrder K]

/-- **p. 125** (`holland1983:sb-mle-rho0`). The maximum likelihood estimates of the parameters of a
stochastic blockmodel are obtained by applying the constraint `ρ = 0` to the stochastic blockmodel
with reciprocity: `θ` maximizes the likelihood under this constraint if and only if the block
densities `exp θ_rs / (1 + exp θ_rs)` are `π̂_rs` for all the pair-blocks that have pairs. -/
theorem isMaxOn_sbrProb_zero_iff (b : V → K) (x : AdjArray V Bool) (θ : K → K → ℝ) :
    (∀ θ', sbrProb b 0 θ' x ≤ sbrProb b 0 θ x) ↔
      ∀ r s, numPairs b r s ≠ 0 →
        Real.exp (θ r s) / (1 + Real.exp (θ r s)) = densityHat b x r s := by
  have hmem : ∀ θ : K → K → ℝ, ∀ r s,
      Real.exp (θ r s) / (1 + Real.exp (θ r s)) ∈ Set.Icc 0 1 := by
    intro θ r s
    have h := Real.exp_pos (θ r s)
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hpos := fun θ ↦ (sbrProb_pos_sum b 0 θ).1 x
  constructor
  · intro h r s hrs
    refine equation12_unique b x (hmem θ) (le_antisymm (equation12 b x (hmem θ)) ?_) hrs
    rw [← sbrProb_zero]
    have h1 := log_likelihood_densityHat_le (b := b) (x := x) fun θ' ↦
      Real.log_le_log (hpos θ') (h θ')
    exact (Real.log_le_log_iff (likelihood_densityHat_pos b x) (hpos θ)).1 h1
  · intro h θ'
    have h1 : sbrProb b 0 θ x = likelihood b x (densityHat b x) := by
      rw [sbrProb_zero, likelihood, likelihood]
      refine prod_congr rfl fun r _ ↦ prod_congr rfl fun s _ ↦ ?_
      by_cases h0 : numPairs b r s = 0
      · have h2 : ties b x r s = 0 := Nat.le_zero.1 (h0 ▸ ties_le_numPairs b x r s)
        rw [h0, h2]
        simp
      · rw [h r s h0]
    rw [h1, sbrProb_zero]
    exact equation12 b x (hmem θ')

/-- The largest log-likelihood under `H₀` is that of the observed block densities `π̂`, also when
some of them are 0 or 1. -/
theorem iSup_log_sbrProb_zero (b : V → K) (x : AdjArray V Bool) :
    ⨆ θ : K → K → ℝ, Real.log (sbrProb b 0 θ x) = Real.log (likelihood b x (densityHat b x)) := by
  have hle : ∀ θ : K → K → ℝ,
      Real.log (sbrProb b 0 θ x) ≤ Real.log (likelihood b x (densityHat b x)) := by
    intro θ
    refine Real.log_le_log ((sbrProb_pos_sum b 0 θ).1 x) ?_
    rw [sbrProb_zero]
    refine equation12 b x fun r s ↦ ?_
    have h := Real.exp_pos (θ r s)
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  exact le_antisymm (ciSup_le hle)
    (log_likelihood_densityHat_le fun θ ↦ le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ θ)

/-- **Equations (51)–(54)** (`holland1983:eq:51`). The log-likelihood statistic for the test of `H₀`
against `H_A` in terms of the maximum likelihood estimates `m̂_rs`, `â_rs`, `n̂_rs` of the
stochastic blockmodel with reciprocity and `π̂_rs` of the stochastic blockmodel:
`LLR = L_m + L_a + L_n`. -/
theorem equation51 {b : V → K} {x : AdjArray V Bool} {ρ : ℝ} {θ : K → K → ℝ}
    (h : IsMLE b x ρ θ) :
    logLikelihoodRatio b x =
      ∑ r, ∑ s, pairTable b x r s true true *
          Real.log (mutualProb ρ θ r s / (densityHat b x r s * densityHat b x s r)) +
        2 * ∑ r, ∑ s, pairTable b x r s true false *
          Real.log (asymProb ρ θ r s / (densityHat b x r s * (1 - densityHat b x s r))) +
        ∑ r, ∑ s, pairTable b x r s false false *
          Real.log (nullProb ρ θ r s / ((1 - densityHat b x r s) * (1 - densityHat b x s r))) := by
  have hsup : ⨆ p : ℝ × (K → K → ℝ), Real.log (sbrProb b p.1 p.2 x) =
      Real.log (sbrProb b ρ θ x) := by
    have hle : ∀ p : ℝ × (K → K → ℝ),
        Real.log (sbrProb b p.1 p.2 x) ≤ Real.log (sbrProb b ρ θ x) := fun p ↦
      Real.log_le_log ((sbrProb_pos_sum b p.1 p.2).1 x) (h p.1 p.2)
    exact le_antisymm (ciSup_le hle) (le_ciSup (f := fun p : ℝ × (K → K → ℝ) ↦
      Real.log (sbrProb b p.1 p.2 x)) ⟨_, Set.forall_mem_range.2 hle⟩ (ρ, θ))
  -- the sums over the pairs of a pair-block in terms of the table `Y`
  have hY : ∀ (r s : K) (f : Bool → Bool → ℝ),
      ∑ i ∈ block b r, ∑ j ∈ block b s with j ≠ i, f (x.1 i j) (x.1 j i) =
        ∑ k, ∑ l, pairTable b x r s k l * f k l := by
    intro r s f
    simp only [pairTable, card_filter]
    push_cast
    simp only [sum_mul]
    simp only [sum_comm (s := (univ : Finset Bool)) (t := block b r),
      sum_comm (s := (univ : Finset Bool)) (t := block b s)]
    rw [← sum_congr rfl fun i _ ↦ (sum_filter (fun j ↦ j ≠ i) fun j ↦ f (x.1 i j) (x.1 j i)).symm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · simp [hij]
    · cases x.1 i j <;> cases x.1 j i <;> simp [hij]
  have h1 : Real.log (likelihood b x (densityHat b x)) =
      1 / 2 * ∑ r, ∑ s, ∑ k, ∑ l, pairTable b x r s k l *
        (Real.log (tieProb (densityHat b x r s) k) +
          Real.log (tieProb (densityHat b x s r) l)) := by
    rw [log_likelihood b x (densityHat_factor_ne_zero b x), sum_eq_half_add_swap]
    congr 1
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    have h2 := equation47 b x r s
    have h3 := equation48 b x r s
    have h4 := sum_pairTable b x r s
    simp only [Fintype.sum_bool] at h2 h3 h4
    rw [numPairs_comm b s r, ← h4, h2, h3]
    simp only [Fintype.sum_bool, tieProb, Bool.cond_true, Bool.cond_false]
    push_cast
    ring
  -- the entries of the table at which the fitted probability vanishes are 0
  have h0 : ∀ r s k l, tieProb (densityHat b x r s) k = 0 → pairTable b x r s k l = 0 := by
    intro r s k l hk
    have h2 := equation47 b x r s
    have h4 := sum_pairTable b x r s
    have h5 := numPairs_mul_densityHat b x r s
    simp only [Fintype.sum_bool] at h2 h4
    cases k
    · rw [tieProb, Bool.cond_false, sub_eq_zero] at hk
      rw [← hk, mul_one] at h5
      have h6 : numPairs b r s = ties b x r s := by exact_mod_cast h5
      cases l <;> omega
    · rw [tieProb, Bool.cond_true] at hk
      rw [hk, mul_zero] at h5
      have h6 : ties b x r s = 0 := by exact_mod_cast h5.symm
      cases l <;> omega
  have hlog : ∀ r s k l, (pairTable b x r s k l : ℝ) * (Real.log (pairProb ρ θ r s k l) -
      (Real.log (tieProb (densityHat b x r s) k) + Real.log (tieProb (densityHat b x s r) l))) =
      pairTable b x r s k l * Real.log (pairProb ρ θ r s k l /
        (tieProb (densityHat b x r s) k * tieProb (densityHat b x s r) l)) := by
    intro r s k l
    by_cases hk : tieProb (densityHat b x r s) k = 0
    · rw [h0 r s k l hk]; simp
    by_cases hl : tieProb (densityHat b x s r) l = 0
    · rw [pairTable_symm, h0 s r l k hl]; simp
    rw [Real.log_div (pairProb_pos _ _ _ _ _ _).ne' (mul_ne_zero hk hl), Real.log_mul hk hl]
  have h2 : logLikelihoodRatio b x = ∑ r, ∑ s, ∑ k, ∑ l, pairTable b x r s k l *
      Real.log (pairProb ρ θ r s k l /
        (tieProb (densityHat b x r s) k * tieProb (densityHat b x s r) l)) := by
    rw [logLikelihoodRatio, hsup, iSup_log_sbrProb_zero, log_sbrProb_eq_sum, h1, ← mul_sub,
      ← mul_assoc, mul_one_div_cancel (two_ne_zero' ℝ), one_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [hY r s fun k l ↦ Real.log (pairProb ρ θ r s k l)]
    simp only [← hlog, mul_sub, sum_sub_distrib]
  have h3 : ∑ r, ∑ s, (pairTable b x r s false true : ℝ) * Real.log (asymProb ρ θ s r /
      ((1 - densityHat b x r s) * densityHat b x s r)) =
      ∑ r, ∑ s, pairTable b x r s true false *
        Real.log (asymProb ρ θ r s / (densityHat b x r s * (1 - densityHat b x s r))) := by
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [pairTable_symm, mul_comm (1 - _)]
  rw [h2]
  simp only [Fintype.sum_bool, sum_add_distrib, tieProb, Bool.cond_true, Bool.cond_false, pairProb]
  rw [h3]
  ring

/-- The likelihood ratio statistic is close to the square of `adjustedDeltaM`: with
`S = M - M̄` and `W` the adjusted variance, `|LLR - S² / W| ≤ |S|³ / W²` as soon as
`|S| ≤ W / 2`. -/
theorem abs_logLikelihoodRatio_sub_le {b : V → K} {x : AdjArray V Bool} {S W : ℝ}
    (hS : S = numMutuals b x - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s)
    (hW : W = adjustedVariance b (densityHat b x)) (h0 : 0 < W) (h : |S| ≤ W / 2) :
    |logLikelihoodRatio b x - S ^ 2 / W| ≤ |S| ^ 3 / W ^ 2 := by
  have h0' := h0.ne'
  obtain ⟨c, rfl⟩ : ∃ c, S = c * W := ⟨S / W, by rw [div_mul_cancel₀ _ h0']⟩
  have hc : |c| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos h0] at h
    exact le_of_mul_le_mul_right (by linarith) h0
  have hS' : (numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s =
      c * adjustedVariance b (densityHat b x) := by rw [← hS, hW]
  set L := Real.log (likelihood b x (densityHat b x)) with hL
  set A := ⨆ p : ℝ × (K → K → ℝ), Real.log (sbrProb b p.1 p.2 x) with hA
  have hup : A ≤ L + (c ^ 2 / 2 + |c| ^ 3 / 3) * W := by
    rw [hW]
    exact ciSup_le fun p ↦ log_sbrProb_le hc hS' p.1 p.2
  have hlow : c * (c * W) + L - (c ^ 2 / 2 + |c| ^ 3 / 2) * W ≤ A := by
    have h1 := le_of_forall_log_sbrProb_le (b := b) (x := x) (c := c) (B := A) fun θ ↦
      le_ciSup (f := fun p : ℝ × (K → K → ℝ) ↦ Real.log (sbrProb b p.1 p.2 x))
        ⟨0, Set.forall_mem_range.2 fun p ↦ log_sbrProb_nonpos b p.1 p.2 x⟩ (c, θ)
    rw [← hS, ← hL] at h1
    refine le_trans (sub_le_sub_left ?_ _) h1
    rw [hW, adjustedVariance_eq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp only [mul_sum (a := c ^ 2 / 2 + |c| ^ 3 / 2)]
    refine sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hr := densityHat_mem_Icc b x r s
    have hs := densityHat_mem_Icc b x s r
    refine (Real.log_le_sub_one_of_pos (one_pos.trans_le (one_le_mgf hr hs c))).trans ?_
    linarith [mgf_le hr hs (hc.trans (by norm_num))]
  have h2 : logLikelihoodRatio b x = 2 * (A - L) := by
    rw [logLikelihoodRatio, iSup_log_sbrProb_zero]
  have h3 : (c * W) ^ 2 / W = c ^ 2 * W := by field_simp
  have h4 : |c * W| ^ 3 / W ^ 2 = |c| ^ 3 * W := by
    rw [abs_mul, abs_of_pos h0]; field_simp
  have h5 : 0 ≤ |c| ^ 3 * W := by positivity
  rw [h2, h3, h4, abs_le]
  constructor
  · have h6 : c * (c * W) = c ^ 2 * W := by ring
    rw [h6] at hlow
    linarith
  · linarith

/-- The maximum likelihood estimates of the parameters `ρ`, `θ` exist if the observed block
densities are in `(0, 1)` and `|M - M̄| ≤ W / 2`, with `W` the adjusted variance. -/
theorem exists_isMLE {b : V → K} {x : AdjArray V Bool}
    (hx : ∀ r s, numPairs b r s ≠ 0 → densityHat b x r s ∈ Set.Ioo 0 1)
    (h : |numMutuals b x - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s| ≤
      adjustedVariance b (densityHat b x) / 2) : ∃ ρ θ, IsMLE b x ρ θ := by
  set W := adjustedVariance b (densityHat b x) with hW
  set S := (numMutuals b x : ℝ) - ∑ r, ∑ s with r ≤ s, meanMutuals b (densityHat b x) r s with hS
  obtain ⟨c, hc, hcS⟩ : ∃ c, |c| ≤ 1 / 2 ∧ S = c * W := by
    have hW0 : 0 ≤ W := by linarith [abs_nonneg S]
    rcases hW0.eq_or_lt with h0 | h0
    · refine ⟨0, by norm_num, ?_⟩
      rw [← h0, zero_div] at h
      rw [abs_nonpos_iff.1 h, zero_mul]
    · refine ⟨S / W, ?_, by rw [div_mul_cancel₀ _ h0.ne']⟩
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
      linarith
  -- the observed block densities, and 1 / 2 for the pair-blocks without pairs
  let p : K → K → ℝ := fun r s ↦ if numPairs b r s = 0 then 1 / 2 else densityHat b x r s
  have hp : ∀ r s, p r s ∈ Set.Ioo 0 1 := by
    intro r s
    simp only [p]
    split_ifs with h0
    · norm_num
    · exact hx r s h0
  have hp' : ∀ r s, p r s ∈ Set.Icc 0 1 := fun r s ↦ Set.Ioo_subset_Icc_self (hp r s)
  have hpb : ∀ r s, ∀ f : ℝ → ℝ → ℝ, numPairs b r s * f (densityHat b x r s) (densityHat b x s r) =
      numPairs b r s * f (p r s) (p s r) := by
    intro r s f
    by_cases h0 : numPairs b r s = 0
    · simp [h0]
    · have h0' : numPairs b s r ≠ 0 := by rwa [numPairs_comm]
      simp only [p, ite_eq_right h0, ite_eq_right h0']
  -- the stochastic blockmodel whose dyads have the tilted laws
  have hpos : ∀ r s k l, 0 < tilted c (p r s) (p s r) k l := by
    intro r s k l
    refine mul_pos (mul_pos (tieProb_pos (hp r s) k) (tieProb_pos (hp s r) l)) ?_
    have h1 : |c * centred (p r s) (p s r) k l| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_centred_le (hp' r s) (hp' s r) k l)).trans hc
    linarith [(abs_le.1 h1).1]
  have hsymm : ∀ r s k l, tilted c (p r s) (p s r) k l = tilted c (p s r) (p r s) l k := by
    intro r s k l
    simp only [tilted, centred]
    ring
  have hsum : ∀ r s, tilted c (p r s) (p s r) true true + tilted c (p r s) (p s r) true false +
      tilted c (p s r) (p r s) true false + tilted c (p r s) (p s r) false false = 1 := by
    intro r s
    have h1 := sum_tilted c (p r s) (p s r) 0 0 0 1
    simp only [Fintype.sum_bool] at h1
    rw [← hsymm r s false true]
    linarith
  obtain ⟨μ, hμ, hpsb, hprob⟩ := exists_hasPairProbabilities b
    (m := fun r s ↦ tilted c (p r s) (p s r) true true)
    (a := fun r s ↦ tilted c (p r s) (p s r) true false)
    (n := fun r s ↦ tilted c (p r s) (p s r) false false)
    (fun r s ↦ hsymm r s _ _) (fun r s ↦ hsymm r s _ _)
    (fun r s ↦ ⟨(hpos r s _ _).le, (hpos r s _ _).le, (hpos r s _ _).le⟩) hsum
  have hq : ∀ y, 0 < μ.real {y} := by
    intro y
    have h1 := equation28 hpsb hprob y
    simp only [id] at h1
    rw [show ({y} : Set (AdjArray V Bool)) = {ω | ω = y} from rfl, h1]
    exact prod_pos fun r _ ↦ prod_pos fun s _ ↦ prod_pos fun i _ ↦ prod_pos fun j _ ↦
      mul_pos (mul_pos (mul_pos (pow_pos (hpos r s _ _) _) (pow_pos (hpos r s _ _) _))
        (pow_pos (hpos s r _ _) _)) (pow_pos (hpos r s _ _) _)
  have hint : ∀ f : AdjArray V Bool → ℝ, ∑ y, μ.real {y} * f y = ∫ y, f y ∂μ := by
    intro f
    rw [integral_fintype .of_finite]
    simp only [smul_eq_mul]
  -- the means of the ties and of the products of the ties of a dyad
  have hbool : ∀ g : AdjArray V Bool → Bool,
      ∫ y, ((g y).toNat : ℝ) ∂μ = μ.real {y | g y = true} := by
    intro g
    rw [← integral_indicator_one (Set.toFinite _).measurableSet]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases h1 : g y = true
    · simp [Set.indicator, h1]
    · simp [Set.indicator, h1]
  have hmut : ∀ i j, i ≠ j → ∫ y : AdjArray V Bool, ((y.1 i j).toNat : ℝ) * (y.1 j i).toNat ∂μ =
      tilted c (p (b i) (b j)) (p (b j) (b i)) true true := by
    intro i j hij
    rw [← hprob.mutual_eq i j hij]
    have h1 := hbool fun y ↦ y.1 i j && y.1 j i
    simp only [Bool.and_eq_true] at h1
    simp only [id]
    rw [← h1]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    cases y.1 i j <;> cases y.1 j i <;> simp
  have htie : ∀ i j, i ≠ j → ∫ y : AdjArray V Bool, ((y.1 i j).toNat : ℝ) ∂μ = p (b i) (b j) := by
    intro i j hij
    have h1 : tilted c (p (b i) (b j)) (p (b j) (b i)) true true +
        tilted c (p (b i) (b j)) (p (b j) (b i)) true false = p (b i) (b j) := by
      have h1 := sum_tilted c (p (b i) (b j)) (p (b j) (b i)) 0 1 0 0
      simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
        Nat.cast_zero] at h1
      linarith
    rw [hbool fun y ↦ y.1 i j, ← h1, ← hprob.mutual_eq i j hij, ← hprob.asymmetric_eq i j hij,
      ← measureReal_union ?_ (Set.toFinite _).measurableSet]
    · congr 1
      ext y
      simp only [id, Set.mem_ofPred_eq, Set.mem_union]
      cases y.1 j i <;> simp
    · refine Set.disjoint_left.2 fun y h1 h2 ↦ ?_
      simp only [id, Set.mem_ofPred_eq] at h1 h2
      rw [h1.2] at h2
      exact Bool.noConfusion h2.2
  obtain ⟨η, hη⟩ := FiniteExpFamily.exists_forall_prob_linearCombination_le (sbrStatistic b) x hq
    (by simp) fun a ↦ by
      rw [hint]
      rcases a with _ | ⟨r, s⟩
      · simp only [sbrStatistic]
        rw [numMutuals_eq_of_sub_mean (b := b) (x := x) (c := c) hcS]
        simp only [numMutuals_eq, integral_const_mul]
        congr 1
        rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ .of_finite,
          hpb r s fun p q ↦ p * q + c * (p * (1 - p) * (q * (1 - q))), numPairs_eq_sum, sum_mul]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ .of_finite, sum_mul]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [hmut i j (mem_filter.1 hj).2.symm, (mem_filter.1 hi).2,
          (mem_filter.1 (mem_filter.1 hj).1).2]
        simp only [tilted, tieProb, centred, Bool.cond_true, Bool.toNat_true, Nat.cast_one]
        ring
      · simp only [sbrStatistic]
        rw [← numPairs_mul_densityHat, hpb r s fun p _ ↦ p, numPairs_eq_sum, sum_mul]
        simp only [ties]
        push_cast
        rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [integral_finsetSum _ fun _ _ ↦ .of_finite, sum_mul]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [htie i j (mem_filter.1 hj).2.symm, (mem_filter.1 hi).2,
          (mem_filter.1 (mem_filter.1 hj).1).2, one_mul]
  refine ⟨η none, fun r s ↦ η (some (r, s)), fun ρ' θ' ↦ ?_⟩
  rw [sbrProb_eq_exponentialFamily]
  exact (sbrProb_eq_exponentialFamily b (fun a ↦ a.elim ρ' fun e ↦ θ' e.1 e.2) x).trans_le (hη _)

end Statistic

namespace LikelihoodRatio

open ReciprocityStatistic

section Asymptotics

variable {K : Type*} [Fintype K] [LinearOrder K] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {V : ℕ → Type*} [∀ n, Fintype (V n)]
  [∀ n, LinearOrder (V n)] {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}

/-- With probability tending to 1, the fitted adjusted variance `W` is at least half the adjusted
variance of the block densities, and `|M - M̄| ≤ W / 2`. -/
theorem tendsto_prob_not_le_half (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ (P n).real {ω |
      ¬ (adjustedVariance (b n) π / 2 < adjustedVariance (b n) (densityHat (b n) (X n ω)) ∧
        |(numMutuals (b n) (X n ω) : ℝ) -
          ∑ r, ∑ s with r ≤ s, meanMutuals (b n) (densityHat (b n) (X n ω)) r s| ≤
          adjustedVariance (b n) (densityHat (b n) (X n ω)) / 2)}) atTop (𝓝 0) := by
  have hw := tendsto_adjustedVariance (b := b) hV hπ
  have hA := adjustedDeltaM_tendsto V hV hX hd hπ (P' := gaussianReal 0 1) (Z := id) .id
  have hg : Tendsto (fun n ↦ √(adjustedVariance (b n) π / 2) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const two_pos)).atTop_div_const two_pos
  refine tendsto_prob_zero_mono (tendsto_prob_zero_union
    (tendsto_prob_adjustedVariance hV hX hd hπ one_half_pos) (tendsto_prob_le_abs hA hg)) ?_
  filter_upwards [hw.eventually_gt_atTop 0] with n hn ω hω
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine hω ?_
  set w := adjustedVariance (b n) π
  set W := adjustedVariance (b n) (densityHat (b n) (X n ω)) with hW
  have h3 : w / 2 < W := by
    have h4 := (abs_lt.1 h1).1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hn] at h4
    linarith
  have h5 : 0 < √W := Real.sqrt_pos.2 (by linarith)
  refine ⟨h3, ?_⟩
  rw [adjustedDeltaM, ← hW, abs_div, abs_of_pos h5, div_lt_iff₀ h5] at h2
  refine h2.le.trans ?_
  calc √(w / 2) / 2 * √W ≤ √W / 2 * √W := by
        gcongr
    _ = W / 2 := by
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by linarith)]

/-- With probability tending to 1, the observed densities of all the pair-blocks that have pairs are
in `(0, 1)`, if the numbers of pairs of these pair-blocks tend to infinity. -/
theorem tendsto_prob_not_densityHat_mem_Ioo
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    (hb : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ r s, numPairs (b n) r s = 0 ∨ C ≤ numPairs (b n) r s) :
    Tendsto (fun n ↦ (P n).real {ω | ¬ ∀ r s, numPairs (b n) r s ≠ 0 →
      densityHat (b n) (X n ω) r s ∈ Set.Ioo 0 1}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le
    (f := fun e : K × K ↦ min (π e.1 e.2) (1 - π e.1 e.2)) fun e ↦
      lt_min (hπ _ _).1 (sub_pos.2 (hπ _ _).2)
  -- a lower bound of the numbers of pairs of the pair-blocks that have pairs
  have hex : ∀ n, ∃ m : ℕ, m ≤ n ∧ (∀ r s, numPairs (b n) r s = 0 ∨ m ≤ numPairs (b n) r s) ∧
      ∀ C ≤ n, (∀ r s, numPairs (b n) r s = 0 ∨ C ≤ numPairs (b n) r s) → C ≤ m := by
    intro n
    classical
    let p : ℕ → Prop := fun m ↦ ∀ r s, numPairs (b n) r s = 0 ∨ m ≤ numPairs (b n) r s
    exact ⟨Nat.findGreatest p n, Nat.findGreatest_le n,
      Nat.findGreatest_spec (P := p) (Nat.zero_le n) fun _ _ ↦ .inr (Nat.zero_le _),
      fun C hC h ↦ Nat.le_findGreatest hC h⟩
  choose m _ hm2 hm3 using hex
  have hmtop : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun C ↦ ?_
    filter_upwards [hb C, eventually_ge_atTop C] with n h1 h2
    exact hm3 n C h2 h1
  have hg : Tendsto (fun n ↦ c ^ 2 * (m n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hmtop).const_mul_atTop (by positivity)
  refine tendsto_prob_zero_mono (tendsto_prob_le_deviation hX hd hπ hg) (.of_forall fun n ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_forall] at hω ⊢
  obtain ⟨r, s, h0, hrs⟩ := hω
  have h1 : c ≤ |densityHat (b n) (X n ω) r s - π r s| := by
    obtain ⟨h2, h3⟩ := densityHat_mem_Icc (b n) (X n ω) r s
    obtain ⟨h4, h5⟩ := le_min_iff.1 (hcle (r, s))
    rcases h2.eq_or_lt with h | h
    · rw [← h, zero_sub, abs_neg]
      exact h4.trans (le_abs_self _)
    · have h6 : densityHat (b n) (X n ω) r s = 1 := by
        by_contra h7
        exact hrs ⟨h, lt_of_le_of_ne h3 h7⟩
      rw [h6]
      exact h5.trans (le_abs_self _)
  have h2 : c ^ 2 * (m n : ℝ) ≤
      numPairs (b n) r s * (densityHat (b n) (X n ω) r s - π r s) ^ 2 := by
    rw [mul_comm, ← sq_abs (densityHat (b n) (X n ω) r s - π r s)]
    have h3 : (m n : ℝ) ≤ numPairs (b n) r s := by
      exact_mod_cast (hm2 n r s).resolve_left h0
    gcongr
  refine h2.trans ?_
  have hnn : ∀ r s, 0 ≤ numPairs (b n) r s * (densityHat (b n) (X n ω) r s - π r s) ^ 2 :=
    fun r s ↦ by positivity
  exact (single_le_sum (f := fun s ↦ numPairs (b n) r s *
    (densityHat (b n) (X n ω) r s - π r s) ^ 2) (fun s _ ↦ hnn r s) (mem_univ s)).trans
      (single_le_sum (f := fun r ↦ ∑ s, numPairs (b n) r s *
        (densityHat (b n) (X n ω) r s - π r s) ^ 2)
        (fun r _ ↦ sum_nonneg fun s _ ↦ hnn r s) (mem_univ r))

end Asymptotics

end LikelihoodRatio

section Limit

open ReciprocityStatistic LikelihoodRatio

variable {K : Type*} [Fintype K] [LinearOrder K] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **p. 126** (`holland1983:llr-chisq`). For a stochastic blockmodel with block densities in
`(0, 1)`, that is, under `H₀`, the likelihood ratio statistic is asymptotically distributed as
chi-square with one degree of freedom (the gamma law of shape `1/2` and rate `1/2`) when the number
of blocks is fixed and the number of nodes tends to infinity. The paper gives no proof. The
statistic is close to the square of `adjustedDeltaM` (`abs_logLikelihoodRatio_sub_le`), which is
asymptotically the square of a standard normal variable (`adjustedDeltaM_tendsto`). -/
theorem logLikelihoodRatio_tendsto (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    {W : Ω' → ℝ} (hW : HasLaw W (gammaMeasure (1 / 2) (1 / 2)) P') :
    TendstoInDistribution (fun n ω ↦ logLikelihoodRatio (b n) (X n ω)) atTop W P P' := by
  have hw := tendsto_adjustedVariance (b := b) hV hπ
  have hA := adjustedDeltaM_tendsto V hV hX hd hπ (P' := gaussianReal 0 1) (Z := id) .id
  have hsq := hA.continuous_comp (continuous_pow 2)
  have hcub := hA.continuous_comp (continuous_pow 3)
  -- the statistic is asymptotically equal to the square of `adjustedDeltaM`
  have h := tendstoInDistribution_of_sub_tendsto_zero hsq
    (fun n ↦ aemeasurable_comp (hX n) fun x ↦ logLikelihoodRatio (b n) x) fun ε hε ↦ by
      have hg : Tendsto (fun n ↦ ε * √(adjustedVariance (b n) π / 2)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp (hw.atTop_div_const two_pos)).const_mul_atTop hε
      refine tendsto_prob_zero_mono (tendsto_prob_zero_union
        (tendsto_prob_not_le_half hV hX hd hπ) (tendsto_prob_le_abs hcub hg)) ?_
      filter_upwards [hw.eventually_gt_atTop 0] with n hn ω hω
      by_contra hcon
      rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_le] at hcon
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
      rw [Set.mem_ofPred_eq] at hω
      simp only [Function.comp_apply, adjustedDeltaM] at hω h3
      set w := adjustedVariance (b n) π
      set W := adjustedVariance (b n) (densityHat (b n) (X n ω)) with hW
      set S := (numMutuals (b n) (X n ω) : ℝ) -
        ∑ r, ∑ s with r ≤ s, meanMutuals (b n) (densityHat (b n) (X n ω)) r s with hS
      have hW0 : 0 < W := by linarith
      have hW1 : 0 < √W := Real.sqrt_pos.2 hW0
      have hbound := abs_logLikelihoodRatio_sub_le hS hW hW0 h2
      rw [div_pow, Real.sq_sqrt hW0.le] at hω
      have h4 : |S| ^ 3 / W ^ 2 * √W = |(S / √W) ^ 3| := by
        rw [abs_pow, abs_div, abs_of_pos hW1, div_pow, div_mul_eq_mul_div, div_eq_div_iff
          (by positivity) (by positivity)]
        have h5 : W ^ 2 = √W ^ 4 := by
          rw [show √W ^ 4 = (√W ^ 2) ^ 2 by ring, Real.sq_sqrt hW0.le]
        rw [h5]
        ring
      have h5 : ε * √(w / 2) ≤ |S| ^ 3 / W ^ 2 * √W :=
        mul_le_mul (hω.trans hbound) (Real.sqrt_le_sqrt h1.le) (Real.sqrt_nonneg _) (by positivity)
      rw [h4] at h5
      exact absurd h5 (not_le.2 h3)
  -- the square of a standard normal variable has the chi-square law
  refine ⟨h.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have hlaw : (⟨P'.map W, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map ((fun x : ℝ ↦ x ^ 2) ∘ id), inferInstance⟩ :=
    Subtype.ext (hW.map_eq.trans gaussianReal_map_sq.symm)
  rw [hlaw]
  exact h.tendsto

/-- For a stochastic blockmodel with block densities in `(0, 1)`, the probability that the maximum
likelihood estimates of Eqs. (51)–(54) exist tends to 1 when the number of nodes and the number of
pairs of every pair-block that has pairs tend to infinity. -/
theorem tendsto_prob_exists_isMLE (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    {b : ∀ n, V n → K} {X : ∀ n, Ω n → AdjArray (V n) Bool} {π : K → K → ℝ}
    (hV : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hX : ∀ n, IsStochasticBlockmodel (X n) (b n) (P n))
    (hd : ∀ n, HasBlockDensities (X n) (b n) (P n) π) (hπ : ∀ r s, π r s ∈ Set.Ioo 0 1)
    (hb : ∀ C : ℕ, ∀ᶠ n in atTop, ∀ r s, numPairs (b n) r s = 0 ∨ C ≤ numPairs (b n) r s) :
    Tendsto (fun n ↦ (P n).real {ω | ∃ ρ θ, IsMLE (b n) (X n ω) ρ θ}) atTop (𝓝 1) := by
  have h : Tendsto (fun n ↦ (P n).real {ω | ∃ ρ θ, IsMLE (b n) (X n ω) ρ θ}ᶜ) atTop (𝓝 0) := by
    refine tendsto_prob_zero_mono (tendsto_prob_zero_union (tendsto_prob_not_le_half hV hX hd hπ)
      (tendsto_prob_not_densityHat_mem_Ioo hX hd hπ hb)) (.of_forall fun n ω hω ↦ ?_)
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hcon
    exact hω (exists_isMLE hcon.2 hcon.1.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.const_sub 1)
    tendsto_const_nhds (fun n ↦ ?_) fun n ↦ measureReal_le_one
  have h1 := measureReal_union_le (μ := P n) {ω | ∃ ρ θ, IsMLE (b n) (X n ω) ρ θ}
    {ω | ∃ ρ θ, IsMLE (b n) (X n ω) ρ θ}ᶜ
  rw [Set.union_compl_self, probReal_univ] at h1
  dsimp only
  linarith

end Limit

end Holland1983
