module

public import Holland1983.External.HollandLeinhardt1981.DyadFamily
public import Holland1983.Sampson.Data
public import Mathlib.Probability.Distributions.Gamma
import Holland1983.Sampson.P1Certificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # The fit of the `p₁` distribution to Sampson's data

Section 4 compares the stochastic blockmodel with reciprocity with the fit of the `p₁` distribution
of Holland and Leinhardt to the same data. -/

@[expose] public section

namespace Holland1983

open Finset MeasureTheory ProbabilityTheory

section Duality

open External.HollandLeinhardt1981

/-- One term of the bound for the log-likelihood: Gibbs' inequality with the chi-square bound for
the relative entropy. -/
private lemma mul_log_sub_log_le {q p p₀ : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hp₀ : 0 < p₀) :
    q * (Real.log p - Real.log p₀) ≤ p - 2 * q + q ^ 2 / p₀ := by
  rcases hq.eq_or_lt with rfl | hq
  · simpa using hp.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hq hp₀)
    rw [Real.log_div hp.ne' hq.ne'] at h1
    rw [Real.log_div hq.ne' hp₀.ne'] at h2
    have h3 : q * (Real.log p - Real.log p₀) ≤ q * (p / q - 1 + (q / p₀ - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    refine h3.trans (le_of_eq ?_)
    field_simp
    ring

/-- `log (1 + exp u + exp v + exp (r + u + v))`, the logarithm of the normalizing constant of a
dyad. -/
private noncomputable def logZ (r u v : ℝ) : ℝ :=
  Real.log (1 + Real.exp u + Real.exp v + Real.exp (r + u + v))

/-- The log-likelihood of a dyad with probabilities `q`, `q'` of the ties and `m` of both, compared
with that at the parameters `r₀`, `u₀`, `v₀`. -/
private lemma dyad_dual {q q' m : ℝ} (hm : 0 ≤ m) (hq : m ≤ q) (hq' : m ≤ q')
    (hn : q + q' ≤ 1 + m) (r u v r₀ u₀ v₀ : ℝ) :
    m * r + q * u + q' * v - logZ r u v ≤ m * r₀ + q * u₀ + q' * v₀ - logZ r₀ u₀ v₀ +
      (Real.exp (logZ r₀ u₀ v₀) * ((1 + m - q - q') ^ 2 + (q - m) ^ 2 / Real.exp u₀ +
        (q' - m) ^ 2 / Real.exp v₀ + m ^ 2 / Real.exp (r₀ + u₀ + v₀)) - 1) := by
  have key {y : ℝ} (hy : 0 ≤ y) (x x₀ : ℝ) :
      y * ((x - logZ r u v) - (x₀ - logZ r₀ u₀ v₀)) ≤
        Real.exp x / Real.exp (logZ r u v) - 2 * y +
          Real.exp (logZ r₀ u₀ v₀) * (y ^ 2 / Real.exp x₀) := by
    have h := mul_log_sub_log_le hy (Real.exp_pos (x - logZ r u v))
      (Real.exp_pos (x₀ - logZ r₀ u₀ v₀))
    rw [Real.log_exp, Real.log_exp, Real.exp_sub, Real.exp_sub, div_div_eq_mul_div] at h
    refine h.trans (le_of_eq ?_)
    ring
  have h1 := key (by linarith : 0 ≤ 1 + m - q - q') 0 0
  have h2 := key (sub_nonneg.2 hq) u u₀
  have h3 := key (sub_nonneg.2 hq') v v₀
  have h4 := key hm (r + u + v) (r₀ + u₀ + v₀)
  have h5 : Real.exp 0 / Real.exp (logZ r u v) + Real.exp u / Real.exp (logZ r u v) +
      Real.exp v / Real.exp (logZ r u v) + Real.exp (r + u + v) / Real.exp (logZ r u v) = 1 := by
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq (Real.exp_pos _).ne', Real.exp_zero,
      logZ, Real.exp_log (by positivity)]
  rw [Real.exp_zero, div_one] at h1
  rw [Real.exp_zero] at h5
  linarith

variable {V : Type*} [Fintype V] [LinearOrder V] {x : V → V → Bool}

/-- The log-likelihood of the `p₁` distribution as a sum over the dyads. -/
private lemma log_p1Prob (hx : ∀ i, x i i = false) (ρ t : ℝ) (α β : V → ℝ) :
    Real.log (p1Prob ρ t α β x) = ∑ i, ∑ j with i < j,
      (ρ * ((x i j).toNat * (x j i).toNat) + (t + α i + β j) * (x i j).toNat +
        (t + α j + β i) * (x j i).toNat - logZ ρ (t + α i + β j) (t + α j + β i)) := by
  have h (i j : V) : dyadFactor (fun _ _ ↦ ρ) (fun i j ↦ t + α i + β j) i j (x i j) (x j i) /
      (1 + Real.exp (t + α i + β j) + Real.exp (t + α j + β i) +
        Real.exp (ρ + (t + α i + β j) + (t + α j + β i))) ≠ 0 := by
    rw [dyadFactor]
    positivity
  rw [p1Prob_eq_dyadProb _ _ _ _ hx, dyadProb_eq_prod,
    Real.log_prod fun i _ ↦ prod_ne_zero_iff.2 fun j _ ↦ h i j]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_prod fun j _ ↦ h i j]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dyadFactor, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, logZ]

private lemma logZ_le (r r' u v : ℝ) : logZ r u v ≤ logZ r' u v + |r - r'| := by
  rw [← Real.exp_le_exp, Real.exp_add, logZ, logZ, Real.exp_log (by positivity),
    Real.exp_log (by positivity)]
  have h1 : 1 ≤ Real.exp |r - r'| := Real.one_le_exp (abs_nonneg _)
  have h2 : Real.exp (r + u + v) ≤ Real.exp (r' + u + v) * Real.exp |r - r'| := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [le_abs_self (r - r')]
  have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 1 + Real.exp u + Real.exp v) h1
  rw [add_mul]
  exact add_le_add h3 h2

/-- The log-likelihood is a Lipschitz function of `ρ`, uniformly in the other parameters. -/
private lemma log_p1Prob_lipschitz (hx : ∀ i, x i i = false) (ρ ρ' t : ℝ) (α β : V → ℝ) :
    Real.log (p1Prob ρ t α β x) ≤ Real.log (p1Prob ρ' t α β x) +
      (∑ i : V, ∑ j : V with i < j, (2 : ℝ)) * |ρ - ρ'| := by
  rw [log_p1Prob hx, log_p1Prob hx, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  have h1 := logZ_le ρ' ρ (t + α i + β j) (t + α j + β i)
  rw [abs_sub_comm] at h1
  have h2 : (ρ - ρ') * ((x i j).toNat * (x j i).toNat) ≤ |ρ - ρ'| := by
    have h3 := le_abs_self (ρ - ρ')
    cases x i j <;> cases x j i <;> simp [h3]
  linarith

/-- For additive parameters, the sum over the ties of the parameters depends on the margins alone.
-/
private lemma sum_additive (q : V → V → ℝ) (hq : ∀ i, q i i = 0) (t : ℝ) (α β : V → ℝ) :
    ∑ i, ∑ j with i < j, ((t + α i + β j) * q i j + (t + α j + β i) * q j i) =
      ∑ i, (t + α i) * ∑ j, q i j + ∑ j, β j * ∑ i, q i j := by
  rw [← DyadSum.sum_ne_eq_sum_lt fun i j ↦ (t + α i + β j) * q i j]
  have h (i : V) : ∑ j with j ≠ i, (t + α i + β j) * q i j = ∑ j, (t + α i + β j) * q i j := by
    refine sum_filter_of_ne fun j _ hj ↦ ?_
    rintro rfl
    simp [hq] at hj
  rw [sum_congr rfl fun i _ ↦ h i]
  simp only [add_mul _ (β _), sum_add_distrib, mul_sum]
  rw [sum_comm (f := fun j i ↦ β j * q i j)]

/-- Weak duality for the `p₁` distribution. Let `q` be probabilities of the ties with the same
expected margins as the data `x`, and `m` probabilities of the mutual dyads. The log-likelihood at
any parameters exceeds that at the parameters `ρ₀`, `t₀`, `α₀`, `β₀` by at most the chi-square
distance of the table `(q, m)` from the model with these parameters and a term that is linear in
`ρ`. -/
private lemma log_p1Prob_le (hx : ∀ i, x i i = false) {q m : V → V → ℝ} (hq : ∀ i, q i i = 0)
    (hrow : ∀ i, ∑ j, q i j = ∑ j, ((x i j).toNat : ℝ))
    (hcol : ∀ j, ∑ i, q i j = ∑ i, ((x i j).toNat : ℝ))
    (hm : ∀ i j, i < j → 0 ≤ m i j ∧ m i j ≤ q i j ∧ m i j ≤ q j i ∧ q i j + q j i ≤ 1 + m i j)
    (ρ₀ t₀ : ℝ) (α₀ β₀ : V → ℝ) (ρ t : ℝ) (α β : V → ℝ) :
    Real.log (p1Prob ρ t α β x) ≤ Real.log (p1Prob ρ₀ t₀ α₀ β₀ x) +
      ∑ i, ∑ j with i < j, (Real.exp (logZ ρ₀ (t₀ + α₀ i + β₀ j) (t₀ + α₀ j + β₀ i)) *
        ((1 + m i j - q i j - q j i) ^ 2 + (q i j - m i j) ^ 2 / Real.exp (t₀ + α₀ i + β₀ j) +
          (q j i - m i j) ^ 2 / Real.exp (t₀ + α₀ j + β₀ i) +
          m i j ^ 2 / Real.exp (ρ₀ + (t₀ + α₀ i + β₀ j) + (t₀ + α₀ j + β₀ i))) - 1) +
      (ρ - ρ₀) * (∑ i, ∑ j with i < j, ((x i j).toNat * (x j i).toNat : ℝ) -
        ∑ i, ∑ j with i < j, m i j) := by
  have hadd (t : ℝ) (α β : V → ℝ) :
      ∑ i, ∑ j with i < j, ((t + α i + β j) * q i j + (t + α j + β i) * q j i) =
        ∑ i, ∑ j with i < j, ((t + α i + β j) * ((x i j).toNat : ℝ) +
          (t + α j + β i) * ((x j i).toNat : ℝ)) := by
    rw [sum_additive q hq, sum_additive (fun i j ↦ ((x i j).toNat : ℝ)) (by simp [hx])]
    simp only [hrow, hcol]
  -- the log-likelihood with the expected values in the table in place of the data
  have hL (ρ t : ℝ) (α β : V → ℝ) : Real.log (p1Prob ρ t α β x) =
      ∑ i, ∑ j with i < j, (m i j * ρ + q i j * (t + α i + β j) + q j i * (t + α j + β i) -
        logZ ρ (t + α i + β j) (t + α j + β i)) +
      ρ * (∑ i, ∑ j with i < j, ((x i j).toNat * (x j i).toNat : ℝ) -
        ∑ i, ∑ j with i < j, m i j) := by
    have h := hadd t α β
    rw [log_p1Prob hx]
    simp only [sum_sub_distrib, sum_add_distrib, mul_sub, mul_sum, mul_comm (m _ _),
      mul_comm (q _ _)] at h ⊢
    linarith
  have key (S S₀ C X : ℝ) (h : S ≤ S₀ + C) :
      S + ρ * X ≤ S₀ + ρ₀ * X + C + (ρ - ρ₀) * X := by linear_combination h
  rw [hL ρ, hL ρ₀]
  refine key _ _ _ _ ?_
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hm i j ((mem_filter_univ _).1 hj)
  exact dyad_dual h1 h2 h3 h4 _ _ _ _ _ _

end Duality

section Certificate

open External.HollandLeinhardt1981 Sampson.P1

variable {a b : Fin 18 → ℕ} {R : ℕ}

/-- The parameters `α` of the model with the odds `a`. -/
private noncomputable def rowParam (a : Fin 18 → ℕ) (i : Fin 18) : ℝ := Real.log (a i / 10 ^ 5)

/-- The parameters `β` of the model with the odds `b`. -/
private noncomputable def colParam (b : Fin 18 → ℕ) (j : Fin 18) : ℝ := Real.log (b j / 10 ^ 12)

/-- The parameter `ρ` of the model with the odds ratio `R`. -/
private noncomputable def rhoParam (R : ℕ) : ℝ := Real.log (R / 10 ^ 4)

private lemma exp_tie (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (i j : Fin 18) :
    Real.exp (0 + rowParam a i + colParam b j) = tieWeight a b i j / 10 ^ 38 := by
  have h1 : (0 : ℝ) < a i := Nat.cast_pos.2 (ha i)
  have h2 : (0 : ℝ) < b j := Nat.cast_pos.2 (hb j)
  rw [zero_add, Real.exp_add, rowParam, colParam, Real.exp_log (by positivity),
    Real.exp_log (by positivity), tieWeight]
  push_cast
  ring

private lemma exp_mutual (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hR : 0 < R) (i j : Fin 18) :
    Real.exp (rhoParam R + (0 + rowParam a i + colParam b j) + (0 + rowParam a j + colParam b i)) =
      mutualWeight a b R i j / 10 ^ 38 := by
  have h1 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  rw [Real.exp_add, Real.exp_add, exp_tie ha hb, exp_tie ha hb, rhoParam,
    Real.exp_log (by positivity), tieWeight, tieWeight, mutualWeight]
  push_cast
  ring

private lemma exp_logZ (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hR : 0 < R) (i j : Fin 18) :
    Real.exp (logZ (rhoParam R) (0 + rowParam a i + colParam b j)
        (0 + rowParam a j + colParam b i)) =
      totalWeight a b R i j / 10 ^ 38 := by
  rw [logZ, Real.exp_log (by positivity), exp_mutual ha hb hR, exp_tie ha hb, exp_tie ha hb,
    totalWeight]
  push_cast
  ring

/-- The likelihood of the model for Sampson's data. -/
private lemma p1Prob_eq_div (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hR : 0 < R) :
    p1Prob (rhoParam R) 0 (rowParam a) (colParam b) sampson.1 =
      dataWeight a b R / normalizer a b R := by
  rw [p1Prob_eq_dyadProb _ _ _ _ sampson.2, dyadProb_eq_prod, dataWeight, normalizer]
  push_cast
  simp only [← prod_div_distrib]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  have h1 : 1 + Real.exp (0 + rowParam a i + colParam b j) +
      Real.exp (0 + rowParam a j + colParam b i) + Real.exp (rhoParam R +
        (0 + rowParam a i + colParam b j) + (0 + rowParam a j + colParam b i)) =
      totalWeight a b R i j / 10 ^ 38 := by
    rw [← exp_logZ ha hb hR, logZ, Real.exp_log (by positivity)]
  have h2 (k l : Bool) : dyadFactor (fun _ _ ↦ rhoParam R)
      (fun i j ↦ 0 + rowParam a i + colParam b j) i j k l =
        valueWeight a b R i j k l / 10 ^ 38 := by
    cases k <;> cases l
    · norm_num [dyadFactor, valueWeight]
    · simpa [dyadFactor, valueWeight] using exp_tie ha hb j i
    · simpa [dyadFactor, valueWeight] using exp_tie ha hb i j
    · simpa [dyadFactor, valueWeight] using exp_mutual ha hb hR i j
  rw [h1, h2, div_div_div_cancel_right₀ (by positivity)]

private lemma dataWeight_pos (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hR : 0 < R) :
    0 < dataWeight a b R := by
  refine prod_pos fun i _ ↦ prod_pos fun j _ ↦ ?_
  have h1 := Nat.mul_pos (ha i) (hb j)
  have h2 := Nat.mul_pos (ha j) (hb i)
  cases sampson.1 i j <;> cases sampson.1 j i <;>
    simp only [valueWeight, tieWeight, mutualWeight] <;> positivity

private lemma normalizer_pos (a b : Fin 18 → ℕ) (R : ℕ) : 0 < normalizer a b R :=
  prod_pos fun i _ ↦ prod_pos fun j _ ↦ by
    rw [totalWeight]
    positivity

private lemma natCast_div_le (m n : ℕ) : (m / n : ℝ) ≤ (m / n : ℕ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.2 hn), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ m hn).le

private lemma le_cellBound (Z y w : ℕ) :
    (Z / 10 ^ 38 : ℝ) * ((y / 10 ^ 5 : ℝ) ^ 2 / (w / 10 ^ 38)) ≤ cellBound Z y w / 10 ^ 12 := by
  have h := natCast_div_le (Z * y ^ 2 * 10 ^ 12) (w * 10 ^ 10)
  rw [le_div_iff₀ (by positivity), cellBound]
  push_cast at h ⊢
  refine le_trans (le_of_eq ?_) h
  rcases eq_or_ne (w : ℝ) 0 with hw | hw
  · simp [hw]
  · field_simp
    ring

private lemma chiSq_le_dyadBound (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hR : 0 < R)
    {T U : Fin 18 → Fin 18 → ℕ} (h : IsTable T U) {i j : Fin 18} (hij : i < j) :
    Real.exp (logZ (rhoParam R) (0 + rowParam a i + colParam b j)
        (0 + rowParam a j + colParam b i)) *
      ((1 + (U i j / 10 ^ 5 : ℝ) - T i j / 10 ^ 5 - T j i / 10 ^ 5) ^ 2 +
        ((T i j / 10 ^ 5 : ℝ) - U i j / 10 ^ 5) ^ 2 / Real.exp (0 + rowParam a i + colParam b j) +
        ((T j i / 10 ^ 5 : ℝ) - U i j / 10 ^ 5) ^ 2 / Real.exp (0 + rowParam a j + colParam b i) +
        (U i j / 10 ^ 5 : ℝ) ^ 2 / Real.exp (rhoParam R + (0 + rowParam a i + colParam b j) +
          (0 + rowParam a j + colParam b i))) ≤ dyadBound a b R T U i j / 10 ^ 12 := by
  obtain ⟨h1, h2, h3⟩ := h.1 i j hij
  have k1 := le_cellBound (totalWeight a b R i j) (10 ^ 5 + U i j - T i j - T j i) (10 ^ 38)
  have k2 := le_cellBound (totalWeight a b R i j) (T i j - U i j) (tieWeight a b i j)
  have k3 := le_cellBound (totalWeight a b R i j) (T j i - U i j) (tieWeight a b j i)
  have k4 := le_cellBound (totalWeight a b R i j) (U i j) (mutualWeight a b R i j)
  have h38 : ((10 ^ 38 : ℕ) : ℝ) / 10 ^ 38 = 1 := by norm_num
  have h5 : ((10 ^ 5 : ℕ) : ℝ) = 10 ^ 5 := by norm_num
  rw [h38, div_one, Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, h5] at k1
  rw [Nat.cast_sub h1] at k2
  rw [Nat.cast_sub h2] at k3
  rw [exp_logZ ha hb hR, exp_mutual ha hb hR, exp_tie ha hb, exp_tie ha hb, dyadBound, Nat.sub_sub,
    Nat.cast_add, Nat.cast_add, Nat.cast_add]
  rw [add_div, add_div, add_div, mul_add, mul_add, mul_add]
  refine add_le_add (add_le_add (add_le_add (le_trans (le_of_eq ?_) k1)
    (le_trans (le_of_eq ?_) k2)) (le_trans (le_of_eq ?_) k3)) k4 <;> ring

/-- The bound of the log-likelihood that a table of probabilities gives. -/
private lemma log_p1Prob_le_of_isTable (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hR : 0 < R)
    {T U : Fin 18 → Fin 18 → ℕ} (h : IsTable T U) {E N : ℕ}
    (hE : ∑ i, ∑ j with i < j, dyadBound a b R T U i j ≤ 153 * 10 ^ 12 + E)
    (hN : ∑ i, ∑ j with i < j, U i j = N) (ρ t : ℝ) (α β : Fin 18 → ℝ) :
    Real.log (p1Prob ρ t α β sampson.1) ≤
      Real.log (dataWeight a b R / normalizer a b R) + E / 10 ^ 12 +
        (ρ - rhoParam R) * (15 - N / 10 ^ 5) := by
  have hM : ∑ i, ∑ j with i < j,
      (((sampson.1 i j).toNat * (sampson.1 j i).toNat : ℕ) : ℝ) = 15 := by
    have h1 : ∑ i, ∑ j with i < j, (sampson.1 i j).toNat * (sampson.1 j i).toNat = 15 := by
      decide +kernel
    exact_mod_cast h1
  have hcard : ∑ i : Fin 18, ∑ j : Fin 18 with i < j, (1 : ℝ) = 153 := by
    have h1 : ∑ i : Fin 18, ∑ j : Fin 18 with i < j, 1 = 153 := by decide +kernel
    exact_mod_cast h1
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hle := log_p1Prob_le sampson.2 (q := fun i j ↦ (T i j / 10 ^ 5 : ℝ))
    (m := fun i j ↦ (U i j / 10 ^ 5 : ℝ)) (by simp [h2])
    (fun i ↦ by
      rw [← sum_div, div_eq_iff (by positivity)]
      exact_mod_cast (h3 i).trans (mul_comm _ _))
    (fun j ↦ by
      rw [← sum_div, div_eq_iff (by positivity)]
      exact_mod_cast (h4 j).trans (mul_comm _ _))
    (fun i j hij ↦ by
      obtain ⟨k1, k2, k3⟩ := h1 i j hij
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · gcongr
      · gcongr
      · rw [← add_div, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        exact_mod_cast (by omega : T i j + T j i ≤ 1 * 10 ^ 5 + U i j))
    (rhoParam R) 0 (rowParam a) (colParam b) ρ t α β
  have hχ := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 18))) ↦
    sum_le_sum fun j (hj : j ∈ ({j | i < j} : Finset (Fin 18))) ↦ sub_le_sub_right
      (chiSq_le_dyadBound ha hb hR ⟨h1, h2, h3, h4⟩ ((mem_filter_univ _).1 hj)) 1
  have hE' : ∑ i, ∑ j with i < j, ((dyadBound a b R T U i j : ℝ) / 10 ^ 12 - 1) ≤
      (E : ℝ) / 10 ^ 12 := by
    simp only [sum_sub_distrib, hcard, ← sum_div]
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hE.trans (Nat.add_comm _ _).le
  have hN' : ∑ i, ∑ j with i < j, (U i j / 10 ^ 5 : ℝ) = N / 10 ^ 5 := by
    simp only [← sum_div]
    rw [← hN]
    push_cast
    rfl
  rw [p1Prob_eq_div ha hb hR, hN'] at hle
  push_cast at hM
  rw [hM] at hle
  linarith

end Certificate

/-- The log-likelihood of the `p₁` distribution for Sampson's data, maximized over `θ`, the
productivities `α` and the attractivenesses `β` for a given `ρ`. It is a supremum because the first
column of the adjacency matrix is zero, so that the likelihood increases as `β₁` tends to `-∞`. -/
noncomputable def sampsonP1Profile (ρ : ℝ) : ℝ :=
  ⨆ t : ℝ × (Fin 18 → ℝ) × (Fin 18 → ℝ),
    Real.log (External.HollandLeinhardt1981.p1Prob ρ t.1 t.2.1 t.2.2 sampson.1)

section Bounds

open External.HollandLeinhardt1981 Sampson.P1

/-- The log-likelihood for Sampson's data of the model near the maximum of the likelihood. -/
private noncomputable def logLikFree : ℝ :=
  Real.log (dataWeight outOdds inOdds 234042 / normalizer outOdds inOdds 234042)

/-- The log-likelihood for Sampson's data of the model near the maximum under `ρ = 0`. -/
private noncomputable def logLikZero : ℝ :=
  Real.log (dataWeight outOddsZero inOddsZero 10000 / normalizer outOddsZero inOddsZero 10000)

private lemma log_p1Prob_le_high (ρ t : ℝ) (α β : Fin 18 → ℝ) :
    Real.log (p1Prob ρ t α β sampson.1) ≤
      logLikFree + 7e-7 - 0.00084 * (ρ - rhoParam 234042) := by
  have h := log_p1Prob_le_of_isTable odds_pos.1 odds_pos.2 (by norm_num) isTable_high
    sum_dyadBound.1 sum_mutualTable.1 ρ t α β
  rw [logLikFree]
  norm_num at h ⊢
  linarith

private lemma log_p1Prob_le_low (ρ t : ℝ) (α β : Fin 18 → ℝ) :
    Real.log (p1Prob ρ t α β sampson.1) ≤
      logLikFree + 3.1e-6 + 0.00256 * (ρ - rhoParam 234042) := by
  have h := log_p1Prob_le_of_isTable odds_pos.1 odds_pos.2 (by norm_num) isTable_low
    sum_dyadBound.2 sum_mutualTable.2 ρ t α β
  rw [logLikFree]
  norm_num at h ⊢
  linarith

private lemma rhoParam_zero : rhoParam 10000 = 0 := by
  norm_num [rhoParam]

private lemma log_p1Prob_le_zero (t : ℝ) (α β : Fin 18 → ℝ) :
    Real.log (p1Prob 0 t α β sampson.1) ≤ logLikZero + 3e-7 := by
  have h := log_p1Prob_le_of_isTable oddsZero_pos.1 oddsZero_pos.2 (by norm_num) isTable_zero
    sum_dyadBound_zero rfl 0 t α β
  rw [rhoParam_zero, sub_zero, zero_mul, add_zero] at h
  rw [logLikZero]
  norm_num at h ⊢
  linarith

private lemma sampsonP1Profile_le_high (ρ : ℝ) :
    sampsonP1Profile ρ ≤ logLikFree + 7e-7 - 0.00084 * (ρ - rhoParam 234042) :=
  ciSup_le fun _ ↦ log_p1Prob_le_high _ _ _ _

private lemma sampsonP1Profile_le_low (ρ : ℝ) :
    sampsonP1Profile ρ ≤ logLikFree + 3.1e-6 + 0.00256 * (ρ - rhoParam 234042) :=
  ciSup_le fun _ ↦ log_p1Prob_le_low _ _ _ _

private lemma le_sampsonP1Profile (ρ t : ℝ) (α β : Fin 18 → ℝ) :
    Real.log (p1Prob ρ t α β sampson.1) ≤ sampsonP1Profile ρ :=
  le_ciSup (f := fun t : ℝ × (Fin 18 → ℝ) × (Fin 18 → ℝ) ↦
    Real.log (p1Prob ρ t.1 t.2.1 t.2.2 sampson.1))
    ⟨_, Set.forall_mem_range.2 fun _ ↦ log_p1Prob_le_high _ _ _ _⟩ (t, α, β)

private lemma logLikFree_le : logLikFree ≤ sampsonP1Profile (rhoParam 234042) := by
  rw [logLikFree, ← p1Prob_eq_div odds_pos.1 odds_pos.2 (by norm_num)]
  exact le_sampsonP1Profile _ _ _ _

private lemma logLikZero_le : logLikZero ≤ sampsonP1Profile 0 := by
  rw [logLikZero, ← p1Prob_eq_div oddsZero_pos.1 oddsZero_pos.2 (by norm_num), rhoParam_zero]
  exact le_sampsonP1Profile _ _ _ _

private lemma continuous_sampsonP1Profile : Continuous sampsonP1Profile := by
  have hC : (0 : ℝ) ≤ ∑ i : Fin 18, ∑ j : Fin 18 with i < j, (2 : ℝ) := by positivity
  refine (LipschitzWith.of_le_add_mul ⟨_, hC⟩ fun ρ ρ' ↦ ciSup_le fun t ↦ ?_).continuous
  exact (log_p1Prob_lipschitz sampson.2 ρ ρ' t.1 t.2.1 t.2.2).trans
    (add_le_add_left (le_sampsonP1Profile _ _ _ _) _)

/-- `log 23.4042` is between 3.1528 and 3.153. -/
private lemma rhoParam_mem : rhoParam 234042 ∈ Set.Ioo 3.1528 3.153 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have e (y : ℝ) : Real.exp (3 + y) = Real.exp 1 ^ 3 * Real.exp y := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  rw [rhoParam]
  constructor
  · rw [Real.lt_log_iff_exp_lt (by positivity), show (3.1528 : ℝ) = 3 + 0.1528 by norm_num, e]
    have h3 := Real.exp_bound' (x := 0.1528) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    have h4 : Real.exp 0.1528 ≤ 1.165093 :=
      h3.trans (by norm_num [sum_range_succ, Nat.factorial])
    have h5 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
    refine (mul_le_mul h5 h4 (Real.exp_pos _).le (by positivity)).trans_lt ?_
    norm_num
  · rw [Real.log_lt_iff_lt_exp (by positivity), show (3.153 : ℝ) = 3 + 0.153 by norm_num, e]
    have h3 := Real.sum_le_exp_of_nonneg (x := 0.153) (by norm_num) 5
    have h4 : 1.165324 ≤ Real.exp 0.153 :=
      le_trans (by norm_num [sum_range_succ, Nat.factorial]) h3
    have h5 : 2.7182818283 ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
    refine lt_of_lt_of_le ?_ (mul_le_mul h5 h4 (by norm_num) (by positivity))
    norm_num

/-- The logarithm of the ratio of the likelihoods of the two models. -/
private lemma logLikFree_sub_logLikZero :
    logLikFree - logLikZero ∈ Set.Icc 15.203 15.2074 := by
  obtain ⟨h1, h2⟩ := likelihood_ratio_bounds
  have p1 : (0 : ℝ) < dataWeight outOdds inOdds 234042 :=
    Nat.cast_pos.2 (dataWeight_pos odds_pos.1 odds_pos.2 (by norm_num))
  have p2 : (0 : ℝ) < normalizer outOdds inOdds 234042 :=
    Nat.cast_pos.2 (normalizer_pos _ _ _)
  have p3 : (0 : ℝ) < dataWeight outOddsZero inOddsZero 10000 :=
    Nat.cast_pos.2 (dataWeight_pos oddsZero_pos.1 oddsZero_pos.2 (by norm_num))
  have p4 : (0 : ℝ) < normalizer outOddsZero inOddsZero 10000 :=
    Nat.cast_pos.2 (normalizer_pos _ _ _)
  have e (y : ℝ) : Real.exp (15 + y) = Real.exp 1 ^ 15 * Real.exp y := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  rw [logLikFree, logLikZero, ← Real.log_div (by positivity) (by positivity), div_div_div_eq]
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity), show (15.203 : ℝ) = 15 + 0.203 by norm_num, e]
    have h3 := Real.exp_bound' (x := 0.203) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    have h4 : Real.exp 0.203 ≤ 1.2251 :=
      h3.trans (by norm_num [sum_range_succ, Nat.factorial])
    have h5 : Real.exp 1 ^ 15 ≤ 2.7182818286 ^ 15 := by gcongr; exact Real.exp_one_lt_d9.le
    have h6 : (4010000 : ℝ) ≤ dataWeight outOdds inOdds 234042 *
        normalizer outOddsZero inOddsZero 10000 /
          (normalizer outOdds inOdds 234042 * dataWeight outOddsZero inOddsZero 10000) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast h1
    refine ((mul_le_mul h5 h4 (Real.exp_pos _).le (by positivity)).trans ?_).trans h6
    norm_num
  · rw [Real.log_le_iff_le_exp (by positivity), show (15.2074 : ℝ) = 15 + 0.2074 by norm_num, e]
    have h3 := Real.sum_le_exp_of_nonneg (x := 0.2074) (by norm_num) 6
    have h4 : 1.230474 ≤ Real.exp 0.2074 :=
      le_trans (by norm_num [sum_range_succ, Nat.factorial]) h3
    have h5 : 2.7182818283 ^ 15 ≤ Real.exp 1 ^ 15 := by gcongr; exact Real.exp_one_gt_d9.le
    have h6 : (dataWeight outOdds inOdds 234042 * normalizer outOddsZero inOddsZero 10000 /
        (normalizer outOdds inOdds 234042 * dataWeight outOddsZero inOddsZero 10000) : ℝ) ≤
          4022000 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast h2
    refine h6.trans (le_trans ?_ (mul_le_mul h5 h4 (by norm_num) (by positivity)))
    norm_num

end Bounds

/-- **p. 131** (`holland1983:p1-fit`). The fit of the `p₁` distribution to Sampson's data: the
likelihood maximized over the other parameters has a maximum in `ρ`, and every maximum is at a `ρ̂`
within 0.002 of 3.153. The paper prints the estimate 3.14 of Holland and Leinhardt. -/
theorem sampson_p1_fit :
    (∃ ρ, ∀ ρ', sampsonP1Profile ρ' ≤ sampsonP1Profile ρ) ∧
      ∀ ρ, (∀ ρ', sampsonP1Profile ρ' ≤ sampsonP1Profile ρ) → |ρ - 3.153| ≤ 0.002 := by
  obtain ⟨h1, h2⟩ := rhoParam_mem
  have h0 := logLikFree_le
  have hout (ρ : ℝ) (hρ : logLikFree ≤ sampsonP1Profile ρ) : ρ ∈ Set.Icc 3.151 3.155 := by
    have h3 := hρ.trans (sampsonP1Profile_le_high ρ)
    have h4 := hρ.trans (sampsonP1Profile_le_low ρ)
    constructor <;> linarith
  constructor
  · obtain ⟨ρ, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (3.151 : ℝ) 3.155)
      ⟨3.153, by norm_num⟩ continuous_sampsonP1Profile.continuousOn
    refine ⟨ρ, fun ρ' ↦ ?_⟩
    have h5 : sampsonP1Profile (rhoParam 234042) ≤ sampsonP1Profile ρ :=
      hmax ⟨by linarith, by linarith⟩
    rcases le_total logLikFree (sampsonP1Profile ρ') with h | h
    · exact hmax (hout ρ' h)
    · exact h.trans (h0.trans h5)
  · intro ρ hρ
    obtain ⟨h3, h4⟩ := hout ρ (h0.trans (hρ _))
    rw [abs_le]
    constructor <;> linarith

/-- **p. 131** (`holland1983:p1-llr`). The likelihood ratio statistic for testing `ρ = 0` in the
`p₁` distribution is 30.41 for Sampson's data. -/
theorem sampson_p1_llr :
    |2 * ((⨆ ρ, sampsonP1Profile ρ) - sampsonP1Profile 0) - 30.41| ≤ 0.005 := by
  have hle (ρ : ℝ) : sampsonP1Profile ρ ≤ logLikFree + 3.1e-6 := by
    rcases le_total ρ (rhoParam 234042) with h | h
    · linarith [sampsonP1Profile_le_low ρ]
    · linarith [sampsonP1Profile_le_high ρ]
  have h1 : ⨆ ρ, sampsonP1Profile ρ ≤ logLikFree + 3.1e-6 := ciSup_le hle
  have h2 : logLikFree ≤ ⨆ ρ, sampsonP1Profile ρ :=
    logLikFree_le.trans (le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ _)
  have h3 : sampsonP1Profile 0 ≤ logLikZero + 3e-7 := ciSup_le fun _ ↦ log_p1Prob_le_zero _ _ _
  have h4 := logLikZero_le
  obtain ⟨h5, h6⟩ := logLikFree_sub_logLikZero
  rw [abs_le]
  constructor <;> linarith

/-- **p. 131** (`holland1983:p1-llr-significant`). The value 30.41 is much larger than the
conventional significance levels of the chi-square distribution on one degree of freedom: larger
values have probability less than `10⁻⁶`. -/
theorem chiSquared_tail_p1_llr :
    (gammaMeasure (1 / 2) (1 / 2)).real (Set.Ici 30.41) < 1e-6 := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) (Set.Ioi 30.41) :=
    integrableOn_exp_mul_Ioi (by norm_num) _
  have h1 : gammaMeasure (1 / 2) (1 / 2) (Set.Ici 30.41) ≤
      ENNReal.ofReal (∫ x in Set.Ioi (30.41 : ℝ), Real.exp (-(1 / 2) * x)) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have hx1 : 1 ≤ x := le_trans (by norm_num) (Set.mem_Ioi.1 hx).le
    rw [gammaPDFReal, ite_eq_left (zero_le_one.trans hx1), Real.Gamma_one_half_eq]
    have h2 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h3 : x ^ ((1 : ℝ) / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have h4 : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
    have h5 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) / √Real.pi ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h2.trans h4
    rw [neg_mul]
    refine mul_le_of_le_one_left (Real.exp_pos _).le
      ((mul_le_of_le_one_left (by positivity) h5).trans h3)
  have h2 : 2e6 < Real.exp 15.205 := by
    have h3 : Real.exp 1 ^ 15 ≤ Real.exp 15.205 := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      norm_num
    have h4 : 2.7 ^ 15 ≤ Real.exp 1 ^ 15 := by
      gcongr
      linarith [Real.exp_one_gt_d9]
    refine lt_of_lt_of_le ?_ (h4.trans h3)
    norm_num
  have h3 : ∫ x in Set.Ioi (30.41 : ℝ), Real.exp (-(1 / 2) * x) = 2 * (Real.exp 15.205)⁻¹ := by
    rw [integral_exp_mul_Ioi (by norm_num), ← Real.exp_neg]
    norm_num
    ring
  rw [h3] at h1
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans_lt ?_
  have h4 := inv_strictAnti₀ (by norm_num) h2
  norm_num at h4 ⊢
  linarith

end Holland1983
