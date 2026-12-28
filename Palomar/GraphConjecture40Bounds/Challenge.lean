module

public import Mathlib

/-!
# Challenge: Unconditional parameter bounds and 14-vertex reduction for WoW II Conjecture 40

Statement-only module reproducing the `SimpleGraph` invariants from
`FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean` (commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`) verbatim and declaring two unconditional partial
theorems toward the open Conjecture 40 (`⌈(p(G) + b(G) + 1) / 2⌉ ≤ f(G)`).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

end SimpleGraph

universe u

namespace Wall40.Block

open SimpleGraph

/-- Seven unconditional sufficient conditions for Written on the Wall II, Conjecture 40:
every finite connected nontrivial graph satisfying any of `f ≤ 8`, `b ≤ 13`, `α ≤ 6`,
`n ≤ 13`, `n ≤ f + 4`, `b ≤ f + 3`, or `f ≤ p + 3` satisfies
`⌈(p(G) + b(G) + 1) / 2⌉ ≤ f(G)`. -/
theorem eight_full {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 8 ∨
      G.largestInducedBipartiteSubgraphSize ≤ 13 ∨ G.indepNum ≤ 6 ∨
      Fintype.card V ≤ 13 ∨ Fintype.card V ≤ G.largestInducedForestSize + 4 ∨
      G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  sorry

/-- Any counterexample to Conjecture 40 on at most 14 vertices yields a connected bipartite
14-vertex counterexample with `b = 14`, `f = 9`, and `p = 4`. -/
theorem counterexample_fourteen_signature {V : Type u} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) (hle : Fintype.card V ≤ 14)
    (hc : G.Connected)
    (hfail : ¬ (⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize)) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
      Fintype.card W = 14 ∧ K.Connected ∧ K.IsBipartite ∧
      K.largestInducedBipartiteSubgraphSize = 14 ∧
      K.largestInducedForestSize = 9 ∧ K.pathCoverNumber = 4 ∧
      ¬ (⌈(((pathCoverNumber K : ℝ) + K.b + 1) / 2)⌉ ≤ K.largestInducedForestSize) := by
  sorry

end Wall40.Block
