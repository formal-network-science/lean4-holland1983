module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.UniformOn

/-! # The expected number of mutual ties given the out-degrees (Holland and Leinhardt 1981)

When all the adjacency matrices with the given out-degrees are equally likely (Moreno's null model),
the expected number of mutual pairs is `∑_{i < j} d_i d_j / (g - 1)²`. -/

@[expose] public section

namespace External.HollandLeinhardt1981

open MeasureTheory ProbabilityTheory Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The adjacency matrices without loops whose row sums are the out-degrees `d`. -/
def withOutDegrees (d : V → ℕ) : Finset (V → V → Bool) :=
  {x | (∀ i, x i i = false) ∧ ∀ i, ∑ j, (x i j).toNat = d i}

/-- The number of unordered pairs `{i, j}` with `x_ij = x_ji = 1`. -/
def mutualPairs (x : V → V → Bool) : ℕ :=
  #{e : V × V | e.1 < e.2 ∧ x e.1 e.2 = true ∧ x e.2 e.1 = true}

/-- The possible rows of node `i`: the choices of `k` of the other nodes. -/
def rowsOfDegree (i : V) (k : ℕ) : Finset (V → Bool) :=
  {r | r i = false ∧ ∑ j, (r j).toNat = k}

omit [LinearOrder V] in
private theorem sum_toNat_eq_card (r : V → Bool) :
    ∑ j, (r j).toNat = #{j | r j = true} := by
  rw [card_filter]
  exact sum_congr rfl fun j _ ↦ by cases r j <;> rfl

/-- The matrices with the out-degrees `d` are the independent choices of a row for each node. -/
theorem withOutDegrees_eq_piFinset (d : V → ℕ) :
    withOutDegrees d = Fintype.piFinset fun i ↦ rowsOfDegree i (d i) := by
  ext x
  simp [withOutDegrees, rowsOfDegree, forall_and]

/-- A node can choose `k` other nodes if there are that many. -/
theorem rowsOfDegree_nonempty (i : V) {k : ℕ} (hk : k ≤ Fintype.card V - 1) :
    (rowsOfDegree i k).Nonempty := by
  rw [← card_univ, ← card_erase_of_mem (mem_univ i)] at hk
  obtain ⟨s, hs, rfl⟩ := exists_subset_card_eq hk
  refine ⟨fun j ↦ decide (j ∈ s), mem_filter_univ _ |>.2 ⟨?_, ?_⟩⟩
  · exact decide_eq_false fun h ↦ (mem_erase.1 (hs h)).1 rfl
  · simp [sum_toNat_eq_card]

/-- All the nodes `j ≠ i` are in the same number of the choices of `k` nodes by the node `i`: the
fraction `k / (g - 1)` of them. -/
theorem card_rowsOfDegree_filter {i j : V} (hij : j ≠ i) (k : ℕ) :
    (Fintype.card V - 1) * #{r ∈ rowsOfDegree i k | r j = true} = k * #(rowsOfDegree i k) := by
  have h1 : ∀ j' ∈ univ.erase i,
      #{r ∈ rowsOfDegree i k | r j' = true} = #{r ∈ rowsOfDegree i k | r j = true} := by
    intro j' hj'
    have hj' := (mem_erase.1 hj').1
    have hswap : ∀ r ∈ rowsOfDegree i k, r ∘ Equiv.swap j j' ∈ rowsOfDegree i k := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter_univ _ |>.1 hr
      refine mem_filter_univ _ |>.2 ⟨?_, ?_⟩
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hij.symm hj'.symm, hr1]
      · rw [← hr2]
        exact Equiv.sum_comp (Equiv.swap j j') fun a ↦ (r a).toNat
    refine card_bij' (fun r _ ↦ r ∘ Equiv.swap j j') (fun r _ ↦ r ∘ Equiv.swap j j') ?_ ?_ ?_ ?_
    · intro r hr
      rw [mem_filter] at hr ⊢
      exact ⟨hswap r hr.1, by simpa using hr.2⟩
    · intro r hr
      rw [mem_filter] at hr ⊢
      exact ⟨hswap r hr.1, by simpa using hr.2⟩
    · intro r _
      funext a
      simp
    · intro r _
      funext a
      simp
  have h2 : ∑ j' ∈ univ.erase i, #{r ∈ rowsOfDegree i k | r j' = true} =
      (Fintype.card V - 1) * #{r ∈ rowsOfDegree i k | r j = true} := by
    rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ i), card_univ, smul_eq_mul]
  rw [← h2]
  simp only [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hr2⟩ := mem_filter_univ _ |>.1 hr
  rw [sum_erase _ (by simp [hr1]), ← hr2, sum_toNat_eq_card, card_filter]

/-- The fraction of the matrices with the out-degrees `d` that have both ties of the pair `{i, j}`
is `(d_i / (g - 1)) (d_j / (g - 1))`. -/
theorem card_withOutDegrees_filter {d : V → ℕ} (hd : ∀ i, d i ≤ Fintype.card V - 1) {i j : V}
    (hij : i ≠ j) :
    (#{x ∈ withOutDegrees d | x i j = true ∧ x j i = true} : ℝ) / #(withOutDegrees d) =
      (d i * d j : ℝ) / (Fintype.card V - 1) ^ 2 := by
  have hg : (1 : ℝ) < Fintype.card V := Nat.one_lt_cast.2 (Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩)
  have hg1 : ((Fintype.card V - 1 : ℕ) : ℝ) = Fintype.card V - 1 := by
    rw [Nat.cast_sub (Nat.one_lt_cast.1 hg).le, Nat.cast_one]
  have hrow : ∀ k, (#(rowsOfDegree k (d k)) : ℝ) ≠ 0 := fun k ↦
    Nat.cast_ne_zero.2 (rowsOfDegree_nonempty k (hd k)).card_ne_zero
  have hfrac : ∀ k l, l ≠ k → (#{r ∈ rowsOfDegree k (d k) | r l = true} : ℝ) /
      #(rowsOfDegree k (d k)) = d k / (Fintype.card V - 1) := by
    intro k l hkl
    rw [div_eq_div_iff (hrow k) (sub_pos.2 hg).ne', ← hg1, mul_comm]
    exact_mod_cast card_rowsOfDegree_filter hkl (d k)
  let R : V → Finset (V → Bool) := fun k ↦
    {r ∈ rowsOfDegree k (d k) | (k = i → r j = true) ∧ (k = j → r i = true)}
  have h1 : ({x ∈ withOutDegrees d | x i j = true ∧ x j i = true} : Finset _) =
      Fintype.piFinset R := by
    ext x
    simp only [withOutDegrees_eq_piFinset, mem_filter, Fintype.mem_piFinset, R, forall_and,
      forall_eq]
  rw [h1, withOutDegrees_eq_piFinset, Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod,
    Nat.cast_prod, ← prod_div_distrib, Fintype.prod_eq_mul i j hij]
  · simp only [R, hij, hij.symm, forall_const, true_and, and_true, IsEmpty.forall_iff]
    rw [hfrac i j hij.symm, hfrac j i hij, div_mul_div_comm, sq]
  · rintro k ⟨hki, hkj⟩
    simp [R, hki, hkj, hrow]

/-- The expected number of mutual pairs when all the adjacency matrices with out-degrees `d` are
equally likely: each row is a uniform choice of `d_i` of the `g - 1` other nodes, and the rows are
independent. -/
theorem expected_mutualPairs {d : V → ℕ} (hd : ∀ i, d i ≤ Fintype.card V - 1) :
    (∑ x ∈ withOutDegrees d, (mutualPairs x : ℝ)) / #(withOutDegrees d) =
      ∑ i, ∑ j with i < j, (d i * d j : ℝ) / (Fintype.card V - 1) ^ 2 := by
  have h1 : ∀ x : V → V → Bool, (mutualPairs x : ℝ) =
      ∑ i, ∑ j with i < j, if x i j = true ∧ x j i = true then (1 : ℝ) else 0 := by
    intro x
    rw [mutualPairs, ← filter_filter, card_filter, sum_filter, Fintype.sum_prod_type]
    simp only [sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [h1]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← card_withOutDegrees_filter hd ((mem_filter_univ _).1 hj).ne, sum_boole]

end External.HollandLeinhardt1981
