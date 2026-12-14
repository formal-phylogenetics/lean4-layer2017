module

public import Layer2017.Features

/-!
# The quartet tree

The quartet tree `quartet` of Figure 2, on the nodes `Fin 6`: the taxa `0, 1, 2, 3`, the cherry
`{0, 1}` joined at the node `4`, the cherry `{2, 3}` at the node `5`, and the edge between `4` and
`5`. Its paths, and that it is a binary phylogenetic tree in which `{0, 1}` is a split; the examples
of the footnote of the introduction and of Figure 3 are computed on it.
-/

@[expose] public noncomputable section

namespace Layer2017

open Finset Layer2017Challenge
open scoped Classical

/-- The taxa `0, 1, 2, 3` of the quartet tree, as its nodes. -/
def quartetTaxon : Fin 4 → Fin 6 := Fin.castLE (by decide)

theorem quartet_isTree : quartet.IsTree := by
  sorry

theorem quartet_isPhyloTree : IsPhyloTree quartet quartetTaxon := by
  sorry

theorem quartet_isBinaryPhyloTree : IsBinaryPhyloTree quartet quartetTaxon := by
  sorry

/-- The cherry `{0, 1}` is a split of the quartet tree, hence a generalized split. -/
theorem quartet_isGeneralizedSplit : IsGeneralizedSplit quartet quartetTaxon {0, 1} := by
  sorry

theorem quartet_pathEdges_4_0 : pathEdges quartet 4 0 = {s(0, 4)} := by
  sorry

theorem quartet_pathEdges_4_1 : pathEdges quartet 4 1 = {s(1, 4)} := by
  sorry

theorem quartet_pathEdges_4_2 : pathEdges quartet 4 2 = {s(4, 5), s(2, 5)} := by
  sorry

theorem quartet_pathEdges_4_3 : pathEdges quartet 4 3 = {s(4, 5), s(3, 5)} := by
  sorry

theorem quartet_pathEdges_5_0 : pathEdges quartet 5 0 = {s(4, 5), s(0, 4)} := by
  sorry

theorem quartet_pathEdges_5_1 : pathEdges quartet 5 1 = {s(4, 5), s(1, 4)} := by
  sorry

end Layer2017
