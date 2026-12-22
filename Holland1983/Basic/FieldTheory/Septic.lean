module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Tactic.NormNum.Prime

/-! # A septic polynomial that is not solvable by radicals

The polynomial `septic` is irreducible over `ℚ`, because it has no monic factor of degree 1, 2 or 3
over the field with 11 elements. It has at least four real roots and at least one root that is not
real, so its Galois group is the symmetric group on its seven roots, which is not solvable. -/

@[expose] public section

namespace Septic

open Polynomial

/-- The polynomial
`X⁷ - 275 X⁶ + 17611 X⁵ - 245617 X⁴ - 2701624 X³ - 55268368 X² + 630825216 X - 1416167424`. -/
noncomputable def septic : ℚ[X] :=
  X ^ 7 - 275 * X ^ 6 + 17611 * X ^ 5 - 245617 * X ^ 4 - 2701624 * X ^ 3 - 55268368 * X ^ 2 +
    630825216 * X - 1416167424

/-- The polynomial `septic` with integer coefficients. -/
private noncomputable def septicInt : ℤ[X] :=
  X ^ 7 - 275 * X ^ 6 + 17611 * X ^ 5 - 245617 * X ^ 4 - 2701624 * X ^ 3 - 55268368 * X ^ 2 +
    630825216 * X - 1416167424

private theorem septicInt_monic : septicInt.Monic := by
  unfold septicInt
  monicity!

private theorem septicInt_map : septicInt.map (algebraMap ℤ ℚ) = septic := by
  simp [septicInt, septic]

/-- The polynomial `septic` over the field with 11 elements. -/
private noncomputable def septicMod : (ZMod 11)[X] :=
  X ^ 7 + C 2 * X ^ 4 + C 9 * X ^ 3 + C 10 * X ^ 2 + C 10 * X + C 10

private theorem septicMod_natDegree : septicMod.natDegree = 7 := by
  unfold septicMod
  compute_degree!

private theorem septicInt_map_mod : septicInt.map (Int.castRingHom (ZMod 11)) = septicMod := by
  have h1 : (275 : (ZMod 11)[X]) = 0 := by
    rw [← C_ofNat, show (OfNat.ofNat 275 : ZMod 11) = 0 from by decide, C_0]
  have h2 : (17611 : (ZMod 11)[X]) = 0 := by
    rw [← C_ofNat, show (OfNat.ofNat 17611 : ZMod 11) = 0 from by decide, C_0]
  have h3 : (245617 : (ZMod 11)[X]) = - C 2 := by
    rw [← C_ofNat, show (OfNat.ofNat 245617 : ZMod 11) = - 2 from by decide, C_neg]
  have h4 : (2701624 : (ZMod 11)[X]) = - C 9 := by
    rw [← C_ofNat, show (OfNat.ofNat 2701624 : ZMod 11) = - 9 from by decide, C_neg]
  have h5 : (55268368 : (ZMod 11)[X]) = - C 10 := by
    rw [← C_ofNat, show (OfNat.ofNat 55268368 : ZMod 11) = - 10 from by decide, C_neg]
  have h6 : (630825216 : (ZMod 11)[X]) = C 10 := by
    rw [← C_ofNat, show (OfNat.ofNat 630825216 : ZMod 11) = 10 from by decide]
  have h7 : (1416167424 : (ZMod 11)[X]) = - C 10 := by
    rw [← C_ofNat, show (OfNat.ofNat 1416167424 : ZMod 11) = - 10 from by decide, C_neg]
  simp only [septicInt, septicMod, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat, h1, h2, h3, h4, h5, h6, h7]
  ring

/-- A monic polynomial `q` that divides `f = q h + r` divides `r`, so `r` is zero if its degree is
less than that of `q`. -/
private theorem remainder_eq_zero {q f r : (ZMod 11)[X]} (h : (ZMod 11)[X]) (hq : q.Monic)
    (hd : q ∣ f) (hf : f = q * h + r) (hr : r.degree < q.degree) : r = 0 := by
  have h1 : q ∣ r := by
    have := dvd_sub hd (dvd_mul_right q h)
    rwa [hf, add_sub_cancel_left] at this
  by_contra h0
  exact hq.not_dvd_of_degree_lt h0 hr h1

private theorem linear_eq_zero {a b : ZMod 11} (h : C a * X + C b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · simpa using congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 1) h
  · simpa using congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 0) h

private theorem quadratic_eq_zero {a b c : ZMod 11} (h : C a * X ^ 2 + C b * X + C c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [coeff_X, coeff_C] using congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 2) h
  · simpa [coeff_X, coeff_C] using congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 1) h
  · simpa [coeff_X, coeff_C] using congrArg (fun p : (ZMod 11)[X] ↦ p.coeff 0) h

private theorem no_linear_factor (a : ZMod 11) : ¬ (X + C a) ∣ septicMod := by
  intro hd
  have key : ∀ a : ZMod 11,
      -a ^ 7 + 2 * a ^ 4 - 9 * a ^ 3 + 10 * a ^ 2 - 10 * a + 10 ≠ 0 := by decide +kernel
  have h := dvd_iff_isRoot.1 (show X - C (-a) ∣ septicMod by simpa using hd)
  apply key a
  simp only [septicMod, IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
  linear_combination h

private theorem no_quadratic_factor (a b : ZMod 11) :
    ¬ (X ^ 2 + C a * X + C b) ∣ septicMod := by
  intro hd
  have key : ∀ a b : ZMod 11,
      ¬ (a ^ 6 - 5 * a ^ 4 * b - 2 * a ^ 3 + 6 * a ^ 2 * b ^ 2 + 9 * a ^ 2 + 4 * a * b - 10 * a -
          b ^ 3 - 9 * b + 10 = 0 ∧
        a ^ 5 * b - 4 * a ^ 3 * b ^ 2 - 2 * a ^ 2 * b + 3 * a * b ^ 3 + 9 * a * b + 2 * b ^ 2 -
          10 * b + 10 = 0) := by decide +kernel
  have h := remainder_eq_zero (r := C (a ^ 6 - 5 * a ^ 4 * b - 2 * a ^ 3 + 6 * a ^ 2 * b ^ 2 +
      9 * a ^ 2 + 4 * a * b - 10 * a - b ^ 3 - 9 * b + 10) * X +
      C (a ^ 5 * b - 4 * a ^ 3 * b ^ 2 - 2 * a ^ 2 * b + 3 * a * b ^ 3 + 9 * a * b + 2 * b ^ 2 -
        10 * b + 10))
    (X ^ 5 + C (-a) * X ^ 4 + C (a ^ 2 - b) * X ^ 3 + C (-a ^ 3 + 2 * a * b + 2) * X ^ 2 +
      C (a ^ 4 - 3 * a ^ 2 * b - 2 * a + b ^ 2 + 9) * X +
      C (-a ^ 5 + 4 * a ^ 3 * b + 2 * a ^ 2 - 3 * a * b ^ 2 - 9 * a - 2 * b + 10))
    (by monicity!) hd
    (by simp only [septicMod, C_add, C_sub, C_mul, C_neg, C_pow, C_ofNat]; ring)
    (by
      rw [show (X ^ 2 + C a * X + C b : (ZMod 11)[X]).degree = 2 by compute_degree!]
      exact degree_linear_lt)
  exact key a b (linear_eq_zero h)

private theorem no_cubic_factor (a b c : ZMod 11) :
    ¬ (X ^ 3 + C a * X ^ 2 + C b * X + C c) ∣ septicMod := by
  intro hd
  have key : ∀ a b c : ZMod 11,
      ¬ (-a ^ 5 + 4 * a ^ 3 * b - 3 * a ^ 2 * c + 2 * a ^ 2 - 3 * a * b ^ 2 - 9 * a + 2 * b * c -
          2 * b + 10 = 0 ∧
        -a ^ 4 * b + a ^ 3 * c + 3 * a ^ 2 * b ^ 2 - 4 * a * b * c + 2 * a * b - b ^ 3 - 9 * b +
          c ^ 2 - 2 * c + 10 = 0 ∧
        -a ^ 4 * c + 3 * a ^ 2 * b * c - 2 * a * c ^ 2 + 2 * a * c - b ^ 2 * c - 9 * c +
          10 = 0) := by
    decide +kernel
  have h := remainder_eq_zero (r := C (-a ^ 5 + 4 * a ^ 3 * b - 3 * a ^ 2 * c + 2 * a ^ 2 -
      3 * a * b ^ 2 - 9 * a + 2 * b * c - 2 * b + 10) * X ^ 2 +
      C (-a ^ 4 * b + a ^ 3 * c + 3 * a ^ 2 * b ^ 2 - 4 * a * b * c + 2 * a * b - b ^ 3 - 9 * b +
        c ^ 2 - 2 * c + 10) * X +
      C (-a ^ 4 * c + 3 * a ^ 2 * b * c - 2 * a * c ^ 2 + 2 * a * c - b ^ 2 * c - 9 * c + 10))
    (X ^ 4 + C (-a) * X ^ 3 + C (a ^ 2 - b) * X ^ 2 + C (-a ^ 3 + 2 * a * b - c + 2) * X +
      C (a ^ 4 - 3 * a ^ 2 * b + 2 * a * c - 2 * a + b ^ 2 + 9))
    (by monicity!) hd
    (by simp only [septicMod, C_add, C_sub, C_mul, C_neg, C_pow, C_ofNat]; ring)
    (by
      rw [show (X ^ 3 + C a * X ^ 2 + C b * X + C c : (ZMod 11)[X]).degree = 3 by
        compute_degree!]
      exact degree_quadratic_lt)
  exact key a b c (quadratic_eq_zero h)

private theorem irreducible_septicMod : Irreducible septicMod := by
  have hm : septicMod.Monic := by
    rw [← septicInt_map_mod]
    exact septicInt_monic.map _
  have hne : septicMod ≠ 1 := by
    intro h
    have := septicMod_natDegree
    rw [h, natDegree_one] at this
    omega
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [hm.irreducible_iff_lt_natDegree_lt hne]
  intro q hq hd hdvd
  rw [septicMod_natDegree, Finset.mem_Ioc] at hd
  obtain ⟨h0, h3⟩ := hd
  have hs := hq.as_sum
  have hcases : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
  rcases hcases with h | h | h
  · rw [h] at hs
    refine no_linear_factor (q.coeff 0) ?_
    convert hdvd using 1
    rw [hs]
    simp
  · rw [h] at hs
    refine no_quadratic_factor (q.coeff 1) (q.coeff 0) ?_
    convert hdvd using 1
    conv_rhs => rw [hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  · rw [h] at hs
    refine no_cubic_factor (q.coeff 2) (q.coeff 1) (q.coeff 0) ?_
    convert hdvd using 1
    conv_rhs => rw [hs]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring

/-- The polynomial `septic` is irreducible over `ℚ`. -/
theorem irreducible_septic : Irreducible septic := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [← septicInt_map]
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast septicInt_monic.isPrimitive).1 ?_
  refine septicInt_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 11)) _ ?_
  rw [septicInt_map_mod]
  exact irreducible_septicMod

private theorem septic_monic : septic.Monic := by
  rw [← septicInt_map]
  exact septicInt_monic.map _

private theorem septic_natDegree : septic.natDegree = 7 := by
  unfold septic
  compute_degree!

/-- The value of `septic` at an element of a commutative algebra over `ℚ`. -/
theorem aeval_septic {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) : aeval x septic =
    x ^ 7 - 275 * x ^ 6 + 17611 * x ^ 5 - 245617 * x ^ 4 - 2701624 * x ^ 3 - 55268368 * x ^ 2 +
      630825216 * x - 1416167424 := by
  simp [septic, map_ofNat]

private theorem continuous_septic : Continuous fun x : ℝ ↦ aeval x septic :=
  septic.continuous_aeval

/-- The polynomial `septic` changes sign between `0`, `4`, `5`, `50` and `60`, so it has at least
four real roots. -/
private theorem four_le_card_rootSet_real : 4 ≤ Fintype.card (septic.rootSet ℝ) := by
  obtain ⟨x, ⟨hx0, hx4⟩, hx⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 4 by norm_num)
    continuous_septic.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> simp only [aeval_septic] <;> norm_num)
  obtain ⟨y, ⟨hy4, hy5⟩, hy⟩ := intermediate_value_Ioo' (show (4 : ℝ) ≤ 5 by norm_num)
    continuous_septic.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> simp only [aeval_septic] <;> norm_num)
  obtain ⟨z, ⟨hz5, hz50⟩, hz⟩ := intermediate_value_Ioo (show (5 : ℝ) ≤ 50 by norm_num)
    continuous_septic.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> simp only [aeval_septic] <;> norm_num)
  obtain ⟨w, ⟨hw50, hw60⟩, hw⟩ := intermediate_value_Ioo' (show (50 : ℝ) ≤ 60 by norm_num)
    continuous_septic.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> simp only [aeval_septic] <;> norm_num)
  simp only at hx hy hz hw
  have key : (({x, y, z, w} : Finset ℝ) : Set ℝ) ⊆ septic.rootSet ℝ := by
    simp [Set.insert_subset_iff, mem_rootSet_of_ne septic_monic.ne_zero, hx, hy, hz, hw]
  have hcard : ({x, y, z, w} : Finset ℝ).card = 4 := by
    have h1 : x ≠ y := (hx4.trans hy4).ne
    have h2 : x ≠ z := (hx4.trans (hy4.trans (hy5.trans hz5))).ne
    have h3 : x ≠ w := (hx4.trans (hy4.trans (hy5.trans (hz5.trans (hz50.trans hw50))))).ne
    have h4 : y ≠ z := (hy5.trans hz5).ne
    have h5 : y ≠ w := (hy5.trans (hz5.trans (hz50.trans hw50))).ne
    have h6 : z ≠ w := (hz50.trans hw50).ne
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_insert_of_notMem (by simp [h4, h5]),
      Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]
  rw [← hcard, ← Fintype.card_coe]
  exact Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)

private theorem card_rootSet_complex : Fintype.card (septic.rootSet ℂ) = 7 :=
  (card_rootSet_eq_natDegree irreducible_septic.separable (IsAlgClosed.splits _)).trans
    septic_natDegree

/-- Not all the roots of `septic` are real: real roots are positive, and if there were seven, the
coefficient of `X³` would be the elementary symmetric function of degree 4 of the roots, which
would be positive. -/
private theorem card_rootSet_real_lt : Fintype.card (septic.rootSet ℝ) < 7 := by
  by_contra hcon
  set p : ℝ[X] := septic.map (algebraMap ℚ ℝ) with hp
  have hpm : p.Monic := septic_monic.map _
  have hpd : p.natDegree = 7 := by rw [hp, septic_monic.natDegree_map, septic_natDegree]
  have hroots : p.roots.card = p.natDegree := by
    refine le_antisymm (card_roots' _) ?_
    rw [hpd]
    refine (not_lt.1 hcon).trans ?_
    rw [← Set.toFinset_card, hp]
    simp only [rootSet, Finset.toFinset_coe]
    exact Multiset.toFinset_card_le _
  have hpos : ∀ x ∈ p.roots, 0 ≤ x := by
    intro x hx
    have h0 : aeval x septic = 0 := by
      have := isRoot_of_mem_roots hx
      rwa [hp, IsRoot.def, eval_map_algebraMap] at this
    rw [aeval_septic] at h0
    by_contra hneg
    obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = -y := ⟨-x, by linarith, by ring⟩
    have h1 : 0 < y ^ 2 * (245617 * (y - 11 / 2) ^ 2 + 163 * y) := by positivity
    have h2 : 0 < y ^ 7 + 275 * y ^ 6 + 17611 * y ^ 5 + 630825216 * y := by positivity
    nlinarith [h0, h1, h2, pow_pos hy 2]
  have hc := coeff_eq_esymm_roots_of_card hroots (k := 3) (by rw [hpd]; norm_num)
  rw [hpm.leadingCoeff, hpd, hp, coeff_map] at hc
  have h3 : septic.coeff 3 = -2701624 := by
    simp [septic, coeff_X_pow, coeff_X]
  have hnn : 0 ≤ p.roots.esymm 4 := by
    refine Multiset.sum_nonneg fun z hz ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hz
    refine Multiset.prod_nonneg fun w hw ↦ hpos w ?_
    exact Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 hw
  rw [h3] at hc
  norm_num at hc
  linarith

attribute [local instance] Gal.splits_ℚ_ℂ

/-- The Galois group of `septic` acts on the complex roots as the full symmetric group. -/
private theorem gal_septic : Function.Bijective (Gal.galActionHom septic ℂ) := by
  apply Gal.galActionHom_bijective_of_prime_degree' irreducible_septic
  · rw [septic_natDegree]
    norm_num
  · rw [card_rootSet_complex]
    exact card_rootSet_real_lt
  · rw [card_rootSet_complex]
    have := four_le_card_rootSet_real
    omega

/-- The Galois group of `septic` is not solvable. -/
theorem not_isSolvable_gal_septic : ¬ Group.IsSolvable septic.Gal := by
  intro h
  refine Equiv.Perm.not_isSolvable (septic.rootSet ℂ) ?_
    (Group.isSolvable_of_surjective gal_septic.2)
  rw [Cardinal.mk_fintype, card_rootSet_complex]
  norm_num

/-- No root of `septic` is solvable by radicals. -/
theorem not_mem_solvableByRad {z : ℂ} (hz : aeval z septic = 0) : z ∉ solvableByRad ℚ ℂ :=
  mt (isSolvable_gal_of_irreducible · irreducible_septic hz) not_isSolvable_gal_septic

end Septic
