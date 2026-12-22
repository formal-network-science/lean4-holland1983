module

public import Holland1983.Defs
public import Mathlib.Data.Fin.VecNotation

/-! # Sampson's monastery data

The adjacency matrix of Figure 4, the liking relation among 18 monks, with the blocks of White,
Boorman and Breiger. The nodes `1, …, 18` and the blocks `1, 2, 3` of the paper are `0, …, 17` and
`0, 1, 2` here. -/

@[expose] public section

namespace Holland1983

/-- The nodes that each node chooses, by the rows of Figure 4. -/
def sampsonChoices : Fin 18 → List (Fin 18) :=
  ![[1, 2, 4, 14],
    [2, 4, 5],
    [1, 6, 7],
    [1, 2, 4],
    [1, 3, 5],
    [1, 6, 10],
    [2, 3, 4],
    [8, 9, 12],
    [7, 10, 15],
    [7, 8, 12],
    [7, 8, 11],
    [7, 9, 12],
    [7, 9, 13],
    [9, 11, 12],
    [1, 12, 17],
    [8, 14, 16, 17],
    [9, 15, 17],
    [9, 15, 16]]

/-- The adjacency matrix of Figure 4 (`holland1983:fig:4`): the positive responses of the monks to
the "like" criterion. -/
def sampson : AdjArray (Fin 18) Bool :=
  ⟨fun i j ↦ decide (j ∈ sampsonChoices i), by decide⟩

/-- The blocks of White, Boorman and Breiger, of 7, 7 and 4 nodes, shown by the dashed lines of
Figure 4. -/
def sampsonBlocks (i : Fin 18) : Fin 3 := if i.1 < 7 then 0 else if i.1 < 14 then 1 else 2

end Holland1983
