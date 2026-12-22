module

public import Holland1983.ReciprocityEstimation
public import Holland1983.Basic.FieldTheory.Septic

/-! # Section 3.2: the likelihood equations have no solution in closed form

For two blocks of three nodes with `X_{++} = (2, 4; 4, 3)` and `M = 6`, `exp ρ̂` is a root of an
irreducible polynomial of degree 7 with the symmetric group as Galois group. -/

@[expose] public section

namespace Holland1983

open Finset

/-- Two blocks of three nodes. -/
def twoBlocks (i : Fin 6) : Bool := decide (3 ≤ i.1)

/-- The digraph on two blocks of three nodes with the ties `0 ↔ 1` in the first block, `3 ↔ 4` and
`3 → 5` in the second block, and `0 ↔ 3`, `0 ↔ 4`, `1 ↔ 3`, `1 ↔ 4` between the blocks. -/
private def closedFormTie (i j : Fin 6) : Bool :=
  decide ((i.1, j.1) ∈ [(0, 1), (1, 0), (3, 4), (4, 3), (3, 5), (0, 3), (3, 0), (0, 4), (4, 0),
    (1, 3), (3, 1), (1, 4), (4, 1)])

/-- The adjacency matrix of the digraph `closedFormTie`. -/
private def closedFormArray : AdjArray (Fin 6) Bool :=
  ⟨closedFormTie, by decide +kernel⟩

private theorem closedForm_numPairs :
    numPairs twoBlocks false false = 6 ∧ numPairs twoBlocks false true = 9 ∧
      numPairs twoBlocks true false = 9 ∧ numPairs twoBlocks true true = 6 := by
  decide +kernel

private theorem closedForm_ties :
    ties twoBlocks closedFormArray false false = 2 ∧
      ties twoBlocks closedFormArray false true = 4 ∧
      ties twoBlocks closedFormArray true false = 4 ∧
      ties twoBlocks closedFormArray true true = 3 := by
  decide +kernel

private theorem closedForm_numMutuals : numMutuals twoBlocks closedFormArray = 6 := by
  decide +kernel

/-- The likelihood equations (40) and (41) for `closedFormArray`. -/
private theorem closedForm_isMLE_iff (ρ : ℝ) (θ : Bool → Bool → ℝ) :
    IsMLE twoBlocks closedFormArray ρ θ ↔
      12 = 6 * mutualProb ρ θ false false + 9 * mutualProb ρ θ false true +
          9 * mutualProb ρ θ true false + 6 * mutualProb ρ θ true true ∧
        2 = 6 * (mutualProb ρ θ false false + asymProb ρ θ false false) ∧
        4 = 9 * (mutualProb ρ θ false true + asymProb ρ θ false true) ∧
        4 = 9 * (mutualProb ρ θ true false + asymProb ρ θ true false) ∧
        3 = 6 * (mutualProb ρ θ true true + asymProb ρ θ true true) := by
  obtain ⟨n1, n2, n3, n4⟩ := closedForm_numPairs
  obtain ⟨t1, t2, t3, t4⟩ := closedForm_ties
  rw [equation40_41, closedForm_numMutuals]
  simp only [Fintype.sum_bool, Bool.forall_bool, n1, n2, n3, n4, t1, t2, t3, t4]
  push_cast
  constructor
  · rintro ⟨h, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, h1, h2, h3, h4⟩
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨by linarith, ⟨h1, h2⟩, h3, h4⟩

section Elimination

/-- The equation of a pair-block with equal densities `p` in the two directions: with
`m = p - a` and `n = 1 - p - a`, `m n = u a²` is a quadratic equation for `a`, with the square root
`1 - 2 (1 - u) a` of its discriminant. -/
private theorem closedForm_discriminant {u p a : ℝ} (h : (p - a) * (1 - p - a) = u * a ^ 2) :
    (1 - 2 * (1 - u) * a) ^ 2 = 1 - 4 * (1 - u) * (p * (1 - p)) := by
  linear_combination (4 * (1 - u)) * h

/-- Elimination of the probabilities from the likelihood equations: `s = exp (ρ / 2)` is a root of a
polynomial `g` of degree 7. The polynomial `septic` satisfies `septic (s²) = - g(s) g(-s)`. -/
private theorem closedForm_elimination {s a₁ a₂ a₃ : ℝ} (hs : 0 < s) (h₃ : 0 < a₃)
    (h₃' : a₃ < 1 / 2)
    (e₁ : (1 / 3 - a₁) * (1 - 1 / 3 - a₁) = s ^ 2 * a₁ ^ 2)
    (e₂ : (4 / 9 - a₂) * (1 - 4 / 9 - a₂) = s ^ 2 * a₂ ^ 2)
    (e₃ : (1 / 2 - a₃) * (1 - 1 / 2 - a₃) = s ^ 2 * a₃ ^ 2)
    (h : a₁ + 3 * a₂ + a₃ = 1 / 6) :
    s ^ 7 - 11 * s ^ 6 - 77 * s ^ 5 + 367 * s ^ 4 + 1804 * s ^ 3 + 8044 * s ^ 2 - 5040 * s -
      37632 = 0 := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    linarith
  have h3 : 1 / 2 - a₃ = s * a₃ := by
    have h0 : (1 / 2 - a₃ - s * a₃) * (1 / 2 - a₃ + s * a₃) = 0 := by linear_combination e₃
    have h1 : 0 < 1 / 2 - a₃ + s * a₃ := by nlinarith [mul_pos hs h₃]
    linarith [(mul_eq_zero.1 h0).resolve_right h1.ne']
  have hA := closedForm_discriminant e₁
  have hB := closedForm_discriminant e₂
  have hAB : 3 * (1 - 2 * (1 - s ^ 2) * a₁) + 9 * (1 - 2 * (1 - s ^ 2) * a₂) =
      s ^ 2 - 3 * s + 14 := by
    linear_combination (-6 * (1 - s ^ 2)) * h - 6 * (1 - s) * h3
  set A := 3 * (1 - 2 * (1 - s ^ 2) * a₁) with hAdef
  set B := 9 * (1 - 2 * (1 - s ^ 2) * a₂) with hBdef
  have hA2 : A ^ 2 = 1 + 8 * s ^ 2 := by rw [hAdef]; linear_combination 9 * hA
  have hB2 : B ^ 2 = 1 + 80 * s ^ 2 := by rw [hBdef]; linear_combination 81 * hB
  have hT : 2 * A * B = (s ^ 2 - 3 * s + 14) ^ 2 - (2 + 88 * s ^ 2) := by
    rw [← hAB]; linear_combination -hA2 - hB2
  have key : (s - 1) * (s ^ 7 - 11 * s ^ 6 - 77 * s ^ 5 + 367 * s ^ 4 + 1804 * s ^ 3 +
      8044 * s ^ 2 - 5040 * s - 37632) = 0 := by
    have h1 : ((s ^ 2 - 3 * s + 14) ^ 2 - (2 + 88 * s ^ 2)) ^ 2 =
        4 * (1 + 8 * s ^ 2) * (1 + 80 * s ^ 2) := by
      rw [← hT, ← hA2, ← hB2]; ring
    linear_combination h1
  exact (mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hs1)

end Elimination

/-- The likelihood equations have a solution: the intermediate value theorem for `s = exp (ρ / 2)`
between 13 and 14. -/
private theorem closedForm_exists : ∃ s a₁ a₂ a₃ : ℝ, 0 < s ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
    (1 / 3 - a₁) * (1 - 1 / 3 - a₁) = s ^ 2 * a₁ ^ 2 ∧
    (4 / 9 - a₂) * (1 - 4 / 9 - a₂) = s ^ 2 * a₂ ^ 2 ∧
    (1 / 2 - a₃) * (1 - 1 / 2 - a₃) = s ^ 2 * a₃ ^ 2 ∧ a₁ + 3 * a₂ + a₃ = 1 / 6 := by
  have hc : Continuous fun s : ℝ ↦
      s ^ 2 - 3 * s + 14 - √(1 + 8 * s ^ 2) - √(1 + 80 * s ^ 2) := by fun_prop
  have h13 : (13 : ℝ) ^ 2 - 3 * 13 + 14 - √(1 + 8 * 13 ^ 2) - √(1 + 80 * 13 ^ 2) ≤ 0 := by
    have h1 : (36 : ℝ) ≤ √(1 + 8 * 13 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : (116 : ℝ) ≤ √(1 + 80 * 13 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h14 : 0 ≤ (14 : ℝ) ^ 2 - 3 * 14 + 14 - √(1 + 8 * 14 ^ 2) - √(1 + 80 * 14 ^ 2) := by
    have h1 : √(1 + 8 * 14 ^ 2) ≤ (40 : ℝ) := Real.sqrt_le_iff.2 (by norm_num)
    have h2 : √(1 + 80 * 14 ^ 2) ≤ (126 : ℝ) := Real.sqrt_le_iff.2 (by norm_num)
    linarith
  obtain ⟨s, ⟨hs13, -⟩, hs⟩ := intermediate_value_Icc (show (13 : ℝ) ≤ 14 by norm_num)
    hc.continuousOn (Set.mem_Icc.2 ⟨h13, h14⟩)
  simp only at hs
  have hA2 : √(1 + 8 * s ^ 2) ^ 2 = 1 + 8 * s ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : √(1 + 80 * s ^ 2) ^ 2 = 1 + 80 * s ^ 2 := Real.sq_sqrt (by positivity)
  have hA3 : 3 < √(1 + 8 * s ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hB9 : 9 < √(1 + 80 * s ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  set A := √(1 + 8 * s ^ 2)
  set B := √(1 + 80 * s ^ 2)
  have hu : 0 < s ^ 2 - 1 := by nlinarith
  have hu' : s + 1 ≠ 0 := by linarith
  refine ⟨s, (A - 3) / (6 * (s ^ 2 - 1)), (B - 9) / (18 * (s ^ 2 - 1)), 1 / (2 * (s + 1)),
    by linarith, div_pos (by linarith) (by positivity), div_pos (by linarith) (by positivity),
    by positivity, ?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination (9 - 9 * s ^ 2) * hA2
  · field_simp
    linear_combination (81 - 81 * s ^ 2) * hB2
  · field_simp
    ring
  · field_simp
    linear_combination (-(36 + 36 * s)) * hs

/-- **p. 124** (`holland1983:no-closed-form`). The likelihood equations (40) and (41) cannot be
solved in closed form: for some adjacency matrix on two blocks of three nodes, whose maximum
likelihood estimates exist, `exp ρ̂`, the ratio `m̂_rs n̂_rs / (â_rs â_sr)`, cannot be obtained from
the rational numbers by the field operations and roots. -/
theorem no_closed_form :
    ∃ x : AdjArray (Fin 6) Bool, (∃ ρ θ, IsMLE twoBlocks x ρ θ) ∧
      ∀ ρ θ, IsMLE twoBlocks x ρ θ → (Real.exp ρ : ℂ) ∉ solvableByRad ℚ ℂ := by
  refine ⟨closedFormArray, ?_, fun ρ θ h ↦ ?_⟩
  · obtain ⟨s, a₁, a₂, a₃, hs, h₁, h₂, h₃, e₁, e₂, e₃, h⟩ := closedForm_exists
    let p : Bool → Bool → ℝ := fun r s ↦ bif r && s then 1 / 2 else bif r || s then 4 / 9 else 1 / 3
    let a : Bool → Bool → ℝ := fun r s ↦ bif r && s then a₃ else bif r || s then a₂ else a₁
    have ha : ∀ r s, a r s = a s r := by rintro (_ | _) (_ | _) <;> rfl
    have hp : ∀ r s, p r s = p s r := by rintro (_ | _) (_ | _) <;> rfl
    have h0 : ∀ r s, 0 < p r s - a r s ∧ 0 < a r s ∧ 0 < 1 - p r s - a r s := by
      rintro (_ | _) (_ | _) <;> simp only [p, a, Bool.and_true, Bool.and_false, Bool.or_true,
        Bool.or_false, Bool.cond_true, Bool.cond_false] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    have he : ∀ r s', (p r s' - a r s') * (1 - p r s' - a r s') = s ^ 2 * a r s' ^ 2 := by
      rintro (_ | _) (_ | _) <;> simp only [p, a, Bool.and_true, Bool.and_false, Bool.or_true,
        Bool.or_false, Bool.cond_true, Bool.cond_false] <;> assumption
    have key := eq_pairProb (m := fun r s ↦ p r s - a r s) (a := a)
      (n := fun r s ↦ 1 - p r s - a r s) (ρ := Real.log (s ^ 2)) h0
      (fun r s ↦ by simp only [ha r s, hp r s]) (fun r s ↦ by rw [ha s r]; ring)
      (fun r s' ↦ by
        have := (h0 r s').2.1.ne'
        rw [he, ha s' r, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 this)])
    refine ⟨Real.log (s ^ 2), fun r s ↦ Real.log (a r s / (1 - p r s - a r s)),
      (closedForm_isMLE_iff _ _).2 ?_⟩
    simp only [← (key _ _).1, ← (key _ _).2.1, p, a, Bool.and_true, Bool.and_false, Bool.or_true,
      Bool.or_false, Bool.cond_true, Bool.cond_false]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨hM, h1, h2, h3, h4⟩ := (closedForm_isMLE_iff ρ θ).1 h
    have hsq : Real.exp ρ = Real.exp (ρ / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hpr : ∀ r s, mutualProb ρ θ r s * nullProb ρ θ r s =
        Real.exp ρ * (asymProb ρ θ r s * asymProb ρ θ s r) := by
      intro r s
      have hn : pairNormalizer ρ θ s r = pairNormalizer ρ θ r s := by
        simp only [pairNormalizer, add_comm (θ s r) (θ r s)]
        ring
      simp only [mutualProb, nullProb, asymProb, hn, Real.exp_add]
      ring
    have hsym : mutualProb ρ θ true false = mutualProb ρ θ false true := by
      simp only [mutualProb, pairNormalizer, add_comm (θ true false) (θ false true)]
      ring
    obtain ⟨-, -, -, -, s1⟩ := pairProb_pos_sum ρ θ false false
    obtain ⟨-, -, -, -, s2⟩ := pairProb_pos_sum ρ θ false true
    obtain ⟨m3, q3, -, -, s3⟩ := pairProb_pos_sum ρ θ true true
    have e1 := hpr false false
    have e2 := hpr false true
    have e3 := hpr true true
    have hg := closedForm_elimination (s := Real.exp (ρ / 2)) (a₁ := asymProb ρ θ false false)
      (a₂ := asymProb ρ θ false true) (a₃ := asymProb ρ θ true true) (Real.exp_pos _) q3
      (by linarith)
      (by
        rw [← hsq, sq, ← e1]
        congr 1 <;> linarith)
      (by
        rw [← hsq, sq]
        rw [show asymProb ρ θ true false = asymProb ρ θ false true by linarith] at e2
        rw [← e2]
        congr 1 <;> linarith)
      (by
        rw [← hsq, sq, ← e3]
        congr 1 <;> linarith)
      (by linarith)
    refine Septic.not_mem_solvableByRad ?_
    rw [Septic.aeval_septic, hsq]
    set s := Real.exp (ρ / 2)
    have hf : (s ^ 2) ^ 7 - 275 * (s ^ 2) ^ 6 + 17611 * (s ^ 2) ^ 5 - 245617 * (s ^ 2) ^ 4 -
        2701624 * (s ^ 2) ^ 3 - 55268368 * (s ^ 2) ^ 2 + 630825216 * s ^ 2 - 1416167424 = 0 := by
      linear_combination (s ^ 7 + 11 * s ^ 6 - 77 * s ^ 5 - 367 * s ^ 4 + 1804 * s ^ 3 -
        8044 * s ^ 2 - 5040 * s + 37632) * hg
    exact_mod_cast hf

end Holland1983
