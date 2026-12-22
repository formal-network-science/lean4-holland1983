module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Interval.Finset.Basic

/-! # Sums over arrays of products over dyads

An array `x : V → V → α` with a constant diagonal is given by its dyads `(x i j, x j i)`, `i < j`.
So the sum over all the arrays of a product over the dyads is the product over the dyads of the sums
over the values of one dyad. In terms of probabilities: if the dyads are independent, a statistic of
one dyad has the expected value that it has under the law of that dyad. -/

@[expose] public section

namespace DyadSum

open Finset

variable {V α M R : Type*} [Fintype V] [LinearOrder V]

/-- The product over the ordered pairs of distinct elements is the product over the pairs `i < j` of
the two factors of the pair. -/
@[to_additive /-- The sum over the ordered pairs of distinct elements is the sum over the pairs
`i < j` of the two terms of the pair. -/]
theorem prod_ne_eq_prod_lt [CommMonoid M] (g : V → V → M) :
    ∏ i, ∏ j with j ≠ i, g i j = ∏ i, ∏ j with i < j, g i j * g j i := by
  have h1 : ∀ i, ∏ j with j ≠ i, g i j = (∏ j with i < j, g i j) * ∏ j with j < i, g i j := by
    intro i
    rw [← prod_union (disjoint_filter.2 fun j _ h h' ↦ lt_asymm h h')]
    refine prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [mem_filter_univ, mem_union]
    exact ne_comm.trans lt_or_lt_iff_ne.symm
  simp only [h1, prod_mul_distrib]
  congr 1
  exact prod_comm' (by simp)

/-- The product over the pairs `i < j`, as a product over a type of pairs. -/
@[to_additive /-- The sum over the pairs `i < j`, as a sum over a type of pairs. -/]
theorem prod_lt_eq_prod_subtype [CommMonoid M] (g : V → V → M) :
    ∏ i, ∏ j with i < j, g i j = ∏ e : {e : V × V // e.1 < e.2}, g e.1.1 e.1.2 := by
  rw [← prod_subtype (univ.filter fun e : V × V ↦ e.1 < e.2) (by simp) fun e : V × V ↦ g e.1 e.2,
    prod_filter, Fintype.prod_prod_type]
  simp only [prod_filter]

/-- The arrays with the diagonal `c` correspond to the families of dyads `(x i j, x j i)`,
`i < j`. -/
def dyadEquiv (V : Type*) [LinearOrder V] (c : α) :
    {x : V → V → α // ∀ i, x i i = c} ≃ ({e : V × V // e.1 < e.2} → α × α) where
  toFun x e := (x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1)
  invFun d := ⟨fun i j ↦ if h : i < j then (d ⟨(i, j), h⟩).1
    else if h : j < i then (d ⟨(j, i), h⟩).2 else c, fun i ↦ by simp⟩
  left_inv x := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [x.2 i]
    · simp [h, h.not_gt]
  right_inv d := by
    funext e
    simp [e.2, e.2.not_gt]

variable [CommSemiring R] [Fintype α]

/-- The sum over the arrays with diagonal `c` of a product over the dyads is the product over the
dyads of the sums over the values of one dyad. -/
theorem sum_prod_dyads (c : α) [Fintype {x : V → V → α // ∀ i, x i i = c}]
    (f : V → V → α → α → R) :
    ∑ y : {x : V → V → α // ∀ i, x i i = c}, ∏ i, ∏ j with i < j, f i j (y.1 i j) (y.1 j i) =
      ∏ i, ∏ j with i < j, ∑ p : α × α, f i j p.1 p.2 := by
  classical
  rw [prod_lt_eq_prod_subtype, Fintype.prod_sum]
  refine Fintype.sum_equiv (dyadEquiv V c) _ _ fun y ↦ ?_
  rw [prod_lt_eq_prod_subtype]
  rfl

/-- If the dyads are independent, with the probability function `f i j` for the dyad `i < j`, a
statistic of one dyad has the expected value that it has under the law of that dyad. -/
theorem sum_prod_dyads_mul (c : α) [Fintype {x : V → V → α // ∀ i, x i i = c}]
    {f : V → V → α → α → R} (hf : ∀ i j, i < j → ∑ p : α × α, f i j p.1 p.2 = 1) {i j : V}
    (hij : i < j) (g : α → α → R) :
    ∑ y : {x : V → V → α // ∀ i, x i i = c},
        (∏ i, ∏ j with i < j, f i j (y.1 i j) (y.1 j i)) * g (y.1 i j) (y.1 j i) =
      ∑ p : α × α, f i j p.1 p.2 * g p.1 p.2 := by
  classical
  have h1 : ∀ h : V → V → R, (∀ i' j', i' < j' → (i', j') ≠ (i, j) → h i' j' = 1) →
      ∏ i, ∏ j with i < j, h i j = h i j := by
    intro h hh
    rw [prod_lt_eq_prod_subtype, Fintype.prod_eq_single ⟨(i, j), hij⟩]
    exact fun e he ↦ hh _ _ e.2 fun h' ↦ he (Subtype.ext h')
  let f' : V → V → α → α → R := fun i' j' a a' ↦
    f i' j' a a' * if (i', j') = (i, j) then g a a' else 1
  have h2 := sum_prod_dyads c f'
  rw [h1 _ fun i' j' hlt hne ↦ by simp only [f', ite_eq_right hne, mul_one, hf i' j' hlt]] at h2
  simp only [f', ite_true] at h2
  rw [← h2]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [prod_mul_distrib]
  rw [h1 (fun i' j' ↦ if (i', j') = (i, j) then g (y.1 i' j') (y.1 j' i') else 1)
    fun i' j' _ hne ↦ ite_eq_right hne, ite_eq_left rfl]

end DyadSum
