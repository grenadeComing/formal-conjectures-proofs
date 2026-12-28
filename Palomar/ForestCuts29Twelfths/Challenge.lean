module

public import Mathlib

/-!
# Challenge: Forest cuts in sparse graphs with `m < min(3n - 6, 29n / 12)`

Statement-only module defining `Arxiv.«2409.17724».IsForestCut` verbatim from
`FormalConjectures/Arxiv/2409.17724/ForestCuts.lean` at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` and declaring the improved `29n / 12` edge-density
threshold theorems toward the open `3n - 6` forest-cut conjecture (Kaneko 2003;
Chernyshev–Rauch–Rautenbach 2024, arXiv:2409.17724).
-/

@[expose] public section

namespace Arxiv.«2409.17724»

open SimpleGraph

/-- A forest cut of `G` is a set of vertices `S` that induces a forest and whose removal
disconnects the graph. -/
def IsForestCut {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected

end Arxiv.«2409.17724»

namespace FC

open SimpleGraph Arxiv.«2409.17724»

/-- Every finite graph on `n` vertices with `m + 6 < 3 * n` and `12 * m < 29 * n` admits a
forest cut. -/
theorem forestCut29 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) (hs : 12 * G.edgeFinset.card < 29 * n) :
    ∃ S, IsForestCut G S := by
  sorry

/-- For `n ≥ 11`, the threshold `12 * m < 29 * n` (`m < 29n / 12`) alone implies existence of a
forest cut. -/
theorem forestCut_large {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 11 ≤ n) (hs : 12 * G.edgeFinset.card < 29 * n) : ∃ S, IsForestCut G S := by
  sorry

/-- For all `n ≤ 11`, the full `m + 6 < 3 * n` (`m < 3n - 6`) forest-cut conjecture holds. -/
theorem forestCut_small {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : n ≤ 11) (h : G.edgeFinset.card + 6 < 3 * n) : ∃ S, IsForestCut G S := by
  sorry

/-- Strict recovery of the Bogdanov et al. (arXiv:2505.16179) bound `8 * m + 28 < 19 * n`
(`m < (19n - 28) / 8`) for all `n ≥ 4`. -/
theorem forestCut_recovers19 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 4 ≤ n) (h : 8 * G.edgeFinset.card + 28 < 19 * n) : ∃ S, IsForestCut G S := by
  sorry

end FC
