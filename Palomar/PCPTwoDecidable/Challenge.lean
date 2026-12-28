module

public import Mathlib

/-!
# Challenge: Decidability of the 2-pair Post Correspondence Problem

Statement-only module matching `FormalConjectures/Wikipedia/PostCorrespondenceProblem.lean`
(`PostCorrespondenceProblem.pcp_two_decidable`) at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace PostCorrespondenceProblem

/-- A binary word-pair list `pairs` admits a correspondence match if some nonempty sequence of
valid tile indices produces equal top and bottom concatenations. -/
def HasPCPSolution (pairs : List (List Bool × List Bool)) : Prop :=
  ∃ idx : List ℕ, idx ≠ [] ∧ (∀ i ∈ idx, i < pairs.length) ∧
    (idx.flatMap fun i => (pairs.getD i ([], [])).1) =
      (idx.flatMap fun i => (pairs.getD i ([], [])).2)

/-- Instance predicate for the Post correspondence problem restricted to lists of `n` word
pairs. -/
def HasFixedSizePCPSolution (n : ℕ) (pairs : List (List Bool × List Bool)) : Prop :=
  pairs.length = n ∧ HasPCPSolution pairs

/-- The Post Correspondence Problem for instances of size 2 is decidable
(Ehrenfeucht–Karhumäki–Rozenberg 1982). -/
theorem pcp_two_decidable : ComputablePred (HasFixedSizePCPSolution 2) := by
  sorry

end PostCorrespondenceProblem
