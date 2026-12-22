module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Finite exponential families

The probability functions `exp (∑_a η_a T_a(x)) / Z(η)` on a finite set. The maximum likelihood
estimates of `η` are the solutions of the likelihood equations, which equate the sufficient
statistics to their expected values. -/

@[expose] public section

namespace ExponentialFamily

open Finset

variable {ι A : Type*} [Fintype ι] [Fintype A]

/-- The probability function of the exponential family with sufficient statistics `T`. -/
noncomputable def prob (T : A → ι → ℝ) (η : A → ℝ) (x : ι) : ℝ :=
  Real.exp (∑ a, η a * T a x) / ∑ y, Real.exp (∑ a, η a * T a y)

/-- The expected value of a statistic. -/
noncomputable def mean (T : A → ι → ℝ) (η : A → ℝ) (S : ι → ℝ) : ℝ :=
  ∑ x, prob T η x * S x

/-- The values of the exponential family are positive. -/
theorem prob_pos (T : A → ι → ℝ) (η : A → ℝ) (x : ι) : 0 < prob T η x :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨x, mem_univ x⟩)

/-- The values of the exponential family add up to 1. -/
theorem sum_prob [Nonempty ι] (T : A → ι → ℝ) (η : A → ℝ) : ∑ x, prob T η x = 1 := by
  have h : 0 < ∑ y, Real.exp (∑ a, η a * T a y) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  simp only [prob, ← sum_div]
  exact div_self h.ne'

/-- The reciprocal of the likelihood of `x` is `∑_y exp (∑_a η_a (T_a(y) - T_a(x)))`. -/
theorem inv_prob (T : A → ι → ℝ) (η : A → ℝ) (x : ι) :
    (prob T η x)⁻¹ = ∑ y, Real.exp (∑ a, η a * (T a y - T a x)) := by
  simp only [prob, inv_div, sum_div, ← Real.exp_sub, ← sum_sub_distrib, mul_sub]

/-- The likelihood equations: `η` maximizes the likelihood of the data `x` if and only if each
sufficient statistic equals its expected value. -/
theorem isMaxOn_iff (T : A → ι → ℝ) (η : A → ℝ) (x : ι) :
    (∀ η', prob T η' x ≤ prob T η x) ↔ ∀ a, T a x = mean T η (T a) := by
  classical
  have key : ∀ η', prob T η' x ≤ prob T η x ↔
      ∑ y, Real.exp (∑ a, η a * (T a y - T a x)) ≤ ∑ y, Real.exp (∑ a, η' a * (T a y - T a x)) := by
    intro η'
    rw [← inv_prob, ← inv_prob, inv_le_inv₀ (prob_pos T η x) (prob_pos T η' x)]
  have : Nonempty ι := ⟨x⟩
  constructor
  · intro h a
    -- the derivative of the reciprocal of the likelihood in the direction of `η_a` vanishes
    have hd : HasDerivAt (fun t : ℝ ↦
        ∑ y, Real.exp ((∑ c, η c * (T c y - T c x)) + t * (T a y - T a x)))
        (∑ y, Real.exp ((∑ c, η c * (T c y - T c x)) + 0 * (T a y - T a x)) *
          (1 * (T a y - T a x))) 0 :=
      HasDerivAt.fun_sum fun y _ ↦
        (((hasDerivAt_id (0 : ℝ)).mul_const (T a y - T a x)).const_add _).exp
    have hmin : IsLocalMin (fun t : ℝ ↦
        ∑ y, Real.exp ((∑ c, η c * (T c y - T c x)) + t * (T a y - T a x))) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have h1 := (key (η + Pi.single a t : A → ℝ)).1 (h _)
      have h2 : ∀ y, ∑ c, (η + Pi.single a t : A → ℝ) c * (T c y - T c x) =
          (∑ c, η c * (T c y - T c x)) + t * (T a y - T a x) := by
        intro y
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        congr 1
        rw [sum_eq_single a (fun c _ hc ↦ by simp [hc]) (by simp)]
        simp
      simpa only [h2, zero_mul, add_zero] using h1
    have h0 := hmin.hasDerivAt_eq_zero hd
    simp only [zero_mul, add_zero, one_mul] at h0
    have h3 : ∑ y, prob T η y * (T a y - T a x) = 0 := by
      have h4 : ∀ y, prob T η y = prob T η x * Real.exp (∑ c, η c * (T c y - T c x)) := by
        intro y
        simp only [prob, mul_sub, sum_sub_distrib, Real.exp_sub]
        field_simp
      rw [← mul_zero (prob T η x), ← h0, mul_sum]
      exact sum_congr rfl fun y _ ↦ by rw [h4 y, mul_assoc]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_prob, one_mul] at h3
    exact (sub_eq_zero.1 h3).symm
  · intro h η'
    -- Jensen's inequality for `exp`
    set g : ι → ℝ := fun y ↦ ∑ a, (η' a - η a) * (T a y - T a x) with hg
    have hmean : ∑ y, prob T η y * g y = 0 := by
      simp only [hg, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun a _ ↦ ?_
      have h1 : ∑ y, prob T η y * (T a y - T a x) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_prob, one_mul]
        exact sub_eq_zero.2 (h a).symm
      rw [← mul_zero (η' a - η a), ← h1, mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    have hJ := convexOn_exp.map_sum_le (t := univ) (w := prob T η) (p := g)
      (fun y _ ↦ (prob_pos T η y).le) (sum_prob T η) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, hmean, Real.exp_zero] at hJ
    rw [key, ← inv_prob, inv_le_iff_one_le_mul₀ (prob_pos T η x), sum_mul]
    refine hJ.trans_eq (sum_congr rfl fun y _ ↦ ?_)
    have h2 : g y = (∑ a, η' a * (T a y - T a x)) - ∑ a, η a * (T a y - T a x) := by
      simp only [hg, sub_mul, sum_sub_distrib]
    have h4 : prob T η y = prob T η x * Real.exp (∑ c, η c * (T c y - T c x)) := by
      simp only [prob, mul_sub, sum_sub_distrib, Real.exp_sub]
      field_simp
    rw [h2, h4, Real.exp_sub]
    field_simp

/-- The likelihood equations determine the fitted distribution. -/
theorem prob_eq_of_mean_eq (T : A → ι → ℝ) {η η' : A → ℝ}
    (h : ∀ a, mean T η (T a) = mean T η' (T a)) : prob T η = prob T η' := by
  funext x
  have : Nonempty ι := ⟨x⟩
  have hlog : ∀ (ζ : A → ℝ) (y : ι), Real.log (prob T ζ y) =
      ∑ a, ζ a * T a y - Real.log (∑ z, Real.exp (∑ a, ζ a * T a z)) := by
    intro ζ y
    rw [prob, Real.log_div (Real.exp_pos _).ne', Real.log_exp]
    exact (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty).ne'
  -- the symmetrized Kullback-Leibler divergence of the two distributions
  have hsum : ∑ y, (prob T η y - prob T η' y) *
      (Real.log (prob T η y) - Real.log (prob T η' y)) = 0 := by
    have h1 : ∀ ζ : A → ℝ, ∑ y, (prob T η y - prob T η' y) * ∑ a, ζ a * T a y = 0 := by
      intro ζ
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun a _ ↦ ?_
      have h2 := sub_eq_zero.2 (h a)
      rw [mean, mean, ← sum_sub_distrib] at h2
      rw [← mul_zero (ζ a), ← h2, mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    have h3 : ∑ y, (prob T η y - prob T η' y) = 0 := by
      rw [sum_sub_distrib, sum_prob, sum_prob, sub_self]
    have h4 : ∀ y, (prob T η y - prob T η' y) *
        (Real.log (prob T η y) - Real.log (prob T η' y)) =
        (prob T η y - prob T η' y) * (∑ a, η a * T a y) -
        (prob T η y - prob T η' y) * (∑ a, η' a * T a y) -
        (prob T η y - prob T η' y) * (Real.log (∑ z, Real.exp (∑ a, η a * T a z)) -
          Real.log (∑ z, Real.exp (∑ a, η' a * T a z))) := by
      intro y
      rw [hlog, hlog]
      ring
    simp only [h4, sum_sub_distrib, h1, ← sum_mul, h3, zero_mul, sub_zero]
  have hnn : ∀ y ∈ univ, 0 ≤ (prob T η y - prob T η' y) *
      (Real.log (prob T η y) - Real.log (prob T η' y)) := by
    intro y _
    rcases le_total (prob T η y) (prob T η' y) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
        (sub_nonpos.2 (Real.log_le_log (prob_pos T η y) hle))
    · exact mul_nonneg (sub_nonneg.2 hle)
        (sub_nonneg.2 (Real.log_le_log (prob_pos T η' y) hle))
  rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 hsum x (mem_univ x)) with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact Real.log_injOn_pos (prob_pos T η x) (prob_pos T η' x) (sub_eq_zero.1 h0)

/-- The maximum of the likelihood is attained if the sufficient statistics of the data are the
expected values of `T` under some positive probability function. -/
theorem exists_forall_prob_le (T : A → ι → ℝ) (x : ι) {q : ι → ℝ} (hq : ∀ y, 0 < q y)
    (h1 : ∑ y, q y = 1) (hT : ∀ a, T a x = ∑ y, q y * T a y) :
    ∃ η, ∀ η', prob T η' x ≤ prob T η x := by
  -- the reciprocal of the likelihood is `∑_y exp (g y)` with `g` in the subspace `S`
  let L : (A → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun η y ↦ ∑ a, η a * (T a y - T a x)
      map_add' := fun η η' ↦ by
        funext y; simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun c η ↦ by
        funext y; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply] }
  have hL : ∀ η y, L η y = ∑ a, η a * (T a y - T a x) := fun _ _ ↦ rfl
  let G : (ι → ℝ) → ℝ := fun g ↦ ∑ y, Real.exp (g y)
  have hG : Continuous G :=
    continuous_finsetSum _ fun y _ ↦ Real.continuous_exp.comp (continuous_apply y)
  have hGL : ∀ η, G (L η) = (prob T η x)⁻¹ := fun η ↦ (inv_prob T η x).symm
  have hmean : ∀ η, ∑ y, q y * L η y = 0 := by
    intro η
    simp only [hL, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ ↦ ?_
    have h2 : ∑ y, q y * (T a y - T a x) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
      exact sub_eq_zero.2 (hT a).symm
    rw [← mul_zero (η a), ← h2, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have : Nonempty ι := ⟨x⟩
  -- where `G` is at most `G 0`, the function `g` is in a box
  set C : ℝ := Real.log (Fintype.card ι) with hC
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hC0 : 0 ≤ C := Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hG0 : G 0 = Fintype.card ι := by simp [G]
  let B : Set (ι → ℝ) := Set.pi Set.univ fun y ↦ Set.Icc (-(C / q y)) C
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox : ∀ η, G (L η) ≤ G 0 → L η ∈ B := by
    intro η h y _
    have hup : ∀ z, L η z ≤ C := by
      intro z
      rw [hC, Real.le_log_iff_exp_le hcard, ← hG0]
      exact (single_le_sum (f := fun z ↦ Real.exp (L η z)) (fun _ _ ↦ (Real.exp_pos _).le)
        (mem_univ z)).trans h
    refine ⟨?_, hup y⟩
    classical
    have h3 : q y * L η y + ∑ z ∈ univ.erase y, q z * L η z = 0 := by
      rw [add_sum_erase _ (fun z ↦ q z * L η z) (mem_univ y), hmean]
    have h4 : ∑ z ∈ univ.erase y, q z * L η z ≤ C := by
      calc ∑ z ∈ univ.erase y, q z * L η z ≤ ∑ z ∈ univ.erase y, q z * C :=
            sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hup z) (hq z).le
        _ ≤ ∑ z, q z * C := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun z _ _ ↦ mul_nonneg (hq z).le hC0
        _ = C := by rw [← sum_mul, h1, one_mul]
    rw [← neg_div, div_le_iff₀ (hq y)]
    linarith [mul_comm (q y) (L η y)]
  have hS : IsClosed (LinearMap.range L : Set (ι → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional _
  have h0B : (0 : ι → ℝ) ∈ B ∩ (LinearMap.range L : Set (ι → ℝ)) := by
    refine ⟨?_, zero_mem _⟩
    have := hbox 0 (by rw [map_zero])
    rwa [map_zero] at this
  obtain ⟨g, ⟨_, η, rfl⟩, hmin⟩ := (hB.inter_right hS).exists_isMinOn ⟨0, h0B⟩ hG.continuousOn
  refine ⟨η, fun η' ↦ ?_⟩
  rw [← inv_le_inv₀ (prob_pos T η x) (prob_pos T η' x), ← hGL, ← hGL]
  rcases le_or_gt (G (L η')) (G 0) with h | h
  · exact hmin ⟨hbox η' h, η', rfl⟩
  · exact (hmin h0B).trans h.le

end ExponentialFamily
