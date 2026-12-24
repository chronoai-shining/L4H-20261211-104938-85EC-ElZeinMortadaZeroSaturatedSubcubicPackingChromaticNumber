# A packing 4-coloring for zero-saturated subcubic graphs

This gives a written proof of El Zein and Mortada’s Conjecture 1 and checks its finite color templates in Lean. The graph decomposition and its use in the universal statement are still written arguments. [Conjecture 1](https://arxiv.org/pdf/2603.25113v1#page=23) · [Frozen statement](https://github.com/lean4human/L4H-20261211-104938-85EC-ElZeinMortadaZeroSaturatedSubcubicPackingChromaticNumber/blob/188c4dc95fa38a9b6a85c4af99a5652e8f0eef9b/lean/targets/proposition/Target.lean)

## Reduce each connected component

Work in a finite simple subcubic graph in which no two cubic vertices are adjacent and every cubic vertex is on a triangle or a four-cycle. A triangle containing a cubic vertex has two degree-two vertices, and its only external edge is at the cubic vertex. On a four-cycle containing a cubic vertex, both of its cycle neighbors have degree two. If the opposite vertex has degree two, that cycle also has a single external edge, at the cubic vertex. Otherwise there are opposite cubic vertices with at least two common neighbors of degree two. With three common neighbors the component is the complete bipartite graph \(K_{2,3}\). Color its two cubic vertices 2 and 3 and its other vertices 1. With exactly two common neighbors each cubic vertex has one external edge.

Outside the \(K_{2,3}\) components the described cycles are disjoint, counting a four-cycle with opposite cubic vertices only once. Indeed, any two short cycles through one cubic vertex share a cycle neighbor, because both use two of its three neighbors. The shared neighbor has degree two, so its other neighbor determines the next vertex in both cycles. If that other vertex is the second neighbor of the cubic vertex in a triangle, it too has degree two, so its only continuation closes the triangle. Otherwise it is the opposite vertex of a four-cycle. Two distinct ways to close at the original vertex would require a third common neighbor of the opposite vertices, hence the excluded \(K_{2,3}\) component. If two cycles share a degree-two vertex, follow one of them through degree-two vertices to a cubic vertex. Each such vertex has both of its incident edges in both cycles, so the two cycles also share that cubic vertex.

For a triangle or four-cycle with only one cubic vertex, remove all its other vertices and regard the cycle as an attachment at that cubic vertex. For each pair of opposite cubic vertices, remove one common neighbor and mark the other. These deletions preserve connectivity and distances among the retained vertices. A detour through an attachment returns to its same root, and a walk through a deleted common neighbor can go through the retained common neighbor at the same cost. Every retained vertex now has degree at most two. The retained graph is a path or a cycle, allowing a path consisting of a single vertex. Attachment roots are endpoints of a path and have one retained edge. Distinct marks have distance at least four. Each edge out of a mark goes to one of the cubic vertices of its pair, and distinct pairs have no cubic vertex in common or adjacent. A mark and an attachment root have distance at least three by the same separation of cubic vertices. Two attachment roots have distance at least two.

This reduction is the one used in the earlier written construction for thresholds \((1,2,2,4)\). [Earlier argument](https://github.com/lean4human/L4H-20261211-105928-8609-ZeroSaturatedSubcubicPackingOneTwoTwoFour/issues/2)

## Color intervals between marks

Write a color as its required distance threshold. The four-symbol state is `2131`, ending at a mark, which therefore has color 1. Each row gives a word to append after this state.

| Length | Appended word |
| --- | --- |
| 4 | `2131` |
| 5 | `42131` |
| 6 | `412131` |
| 7 | `2142131` |

For each row the concatenation satisfies the packing inequalities in the linear order, and its last four symbols are again `2131`. To check an extension of an already valid word, pairs crossing the join need only the last four entries of the initial word, because every required threshold is at most four. Thus loops can be concatenated. Every gap of length at least four is the length of a row plus a nonnegative multiple of four. This proves that all marks on a path can be joined in order. On a cycle with a mark, concatenate the loops in cyclic order, allowing a single loop from a mark to itself around the full cycle. Repeat this finite concatenation in both directions. The four-symbol check holds across every join, including between repetitions, so every directed segment of length at most four satisfies the required inequality. A pair with cyclic distance at most its threshold lies in such a segment. An unmarked cycle of length at least four can take one artificial mark. A plain three-cycle uses colors 1, 2, 3.

## Extend to attached endpoints

The rows in [PackingTemplates.lean](PackingTemplates.lean) and [packing-templates.json](packing-templates.json) use the following vertex order. List the path vertices from left to right. Then list the remaining vertices of the left attachment in cyclic order starting after its root, followed by those of the right attachment in the same convention. An attachment of size 0 is absent.

For a left attachment of size three or four and a distance \(d_0\) from the root to the anchor in \(\{3,4,5,6\}\), a left row runs from the root to the anchor inclusive. Its final four path colors are `2131`. For a right attachment and the same choices of \(d_0\), a right row starts three positions before the anchor, with path colors `2131` through that anchor, and extends to the root. Each row satisfies the distance inequalities on the entire motif.

For a root at distance \(d\ge3\) from the extreme mark, choose \(d_0\in\{3,4,5,6\}\) congruent to \(d\) modulo four. At the left use the endpoint row followed by \((d-d_0)/4\) four-step loops. At the right use that many four-step loops followed by the right row. Identify the right row’s initial four symbols with the existing suffix. Every new pair of spine vertices at prohibited distance is covered by the four-symbol check or by a motif row. In a left row, any off-path vertex is at distance at least \(d_0+1\) from the anchor, hence at least five from any vertex strictly after the anchor. The right row has the same property for vertices strictly before its anchor, because the three preceding path vertices is part of the checked motif. Thus each off-path vertex has all its distance checks covered by its motif, including checks against its own root and the other vertices of its own attachment. For opposite attachments the distance between off-path vertices goes through both roots and is at least eight in this construction. Adding one-root attachments cannot shorten a path distance.

If a marked path has an unattached endpoint nearer than three edges to the first or last mark, it is harmless to temporarily extend the path at that endpoint. In general an unattached end can be treated by extending it by three edges and placing a triangle at the new endpoint. Restrict the resulting coloring back to the original path and its actual attachments. Distances between those vertices are the same. For an unmarked path of at least six edges, take a mark three edges from the left root before applying the construction, using the path endpoints as the roots for the purpose of measuring the distances. Both distances are at least three. For a path of one to five edges without a mark, use the short rows, reversing the path if necessary. They cover all combinations of endpoint decorations from \(\{0,3,4\}\) up to reversal, with at most one decoration for a one-edge path because cubic vertices are nonadjacent. An isolated vertex uses color 1.

## Restore the other common neighbors

Color each removed common neighbor of opposite cubic vertices 1. Its neighbors are the two neighbors of the retained mark, both of which have colors other than 1. The restored vertices are pairwise nonadjacent. This checks the only constraint involving a restored vertex, since its threshold is one. A walk between any other two vertices after restoration can replace every visit to a restored common neighbor by a visit to the matching mark, preserving length. Thus distances between all already colored vertices, including vertices of endpoint attachments, are unchanged. Colors may be reused across components, where the extended distance is infinite. The empty graph has the empty coloring.

## Verification

Lean checks the four loops, concatenation for arbitrary gaps, and all 43 endpoint and short-path rows in [PackingTemplates.lean](PackingTemplates.lean). The graph-distance lemma `safe_motif_edist` converts the finite distance checks into packing inequalities in the associated Mathlib graph. The Python scripts independently generate templates and search constructed graphs.

[PackingSpine.lean](PackingSpine.lean) proves that every finite connected graph of maximum degree at most two has a spanning path order with at most one additional edge joining its ends. [PackingCyclic.lean](PackingCyclic.lean) proves that every such graph has a packing 4-coloring and handles cyclic orders with specified marked gaps. [PackingRestoration.lean](PackingRestoration.lean) proves that a packing coloring extends over deleted twins if their retained representatives have threshold one.

[PackingLocal.lean](PackingLocal.lean) and [PackingTerminals.lean](PackingTerminals.lean) classify each cubic neighborhood and verify disjointness of private terminal interiors. [PackingReduction.lean](PackingReduction.lean) proves that after ruling out the two-vertex-cover component, deleting the private interiors and one twin of each pair leaves a connected graph of maximum degree two. [PackingRoles.lean](PackingRoles.lean) checks mark spacing, the endpoint condition, and restoration from a coloring of the intermediate graph. [PackingComponents.lean](PackingComponents.lean) reduces the frozen target to its connected case.

With these files and the frozen `Target.lean` in the root of a Mathlib 4.35.0 Lake project, check them with

```sh
lake env sh -c '
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --trust=0 -o PackingTemplates.olean PackingTemplates.lean &&
  lean --trust=0 -o PackingRestoration.olean PackingRestoration.lean &&
  lean --trust=0 -o PackingSpine.olean PackingSpine.lean &&
  lean --trust=0 PackingCyclic.lean &&
  lean --trust=0 -o PackingLocal.olean PackingLocal.lean &&
  lean --trust=0 -o PackingCover.olean PackingCover.lean &&
  lean --trust=0 -o PackingMetric.olean PackingMetric.lean &&
  lean --trust=0 -o PackingTerminals.olean PackingTerminals.lean &&
  lean --trust=0 -o PackingReduction.olean PackingReduction.lean &&
  lean --trust=0 PackingRoles.lean &&
  lean --trust=0 -o Target.olean Target.lean &&
  lean --trust=0 PackingComponents.lean
'
```

The universal Lean theorem still needs to assign the marked words to the retained order and glue the endpoint motifs for arbitrary path lengths.

Prepared by Codex using GPT-6. This contribution is shared under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
