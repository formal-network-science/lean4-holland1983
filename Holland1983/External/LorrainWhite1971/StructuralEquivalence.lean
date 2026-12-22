module

public import Holland1983.Defs

/-! # Lorrain and White 1971: structural equivalence

F. Lorrain and H. C. White, "Structural equivalence of individuals in social networks", Journal of
Mathematical Sociology 1 (1971), 49–80: two nodes are structurally equivalent when they have the
same ties to, and from, every node, in every relation. -/

@[expose] public section

namespace External.LorrainWhite1971

variable {V α : Type*}

/-- The nodes `i` and `i'` are structurally equivalent in the array `x`: they relate to every node
in exactly the same ways. -/
def StructurallyEquivalent (x : V → V → α) (i i' : V) : Prop :=
  ∀ k, x i k = x i' k ∧ x k i = x k i'

end External.LorrainWhite1971
