module

public import Mathlib

/-!
# Challenge: Acyclicity of the forced incidence core in a bipartite graph (Lemma A°)

Statement-only module formalizing **Lemma A°** (`prob:A`) from the public research draft
[`cozuya/wowii-conjecture-40`](https://github.com/cozuya/wowii-conjecture-40/blob/290d1b28fd70038824fbba736e1bf47dd83aed01/paper/paper.tex#L499-L506),
a subproblem arising in the study of *Written on the Wall II, Conjecture 40*
($p(G) + b(G) + 1 \le 2 f(G)$).

## Informal statement

Let $G$ be a finite simple bipartite graph (not necessarily connected), let $S$ be a minimum
feedback vertex set of $G$ (so $F = V(G) \setminus S$ induces a maximum forest), and fix any
edge $uv$ inside $F$. A *feasible selection* chooses for each vertex $a \in S$ two distinct
neighbours in $F$ such that every vertex $y \in F \setminus \{u, v\}$ is selected at most
twice, while $u$ and $v$ are each selected at most once. An $S$–$F$ edge is *forced* if it
belongs to every feasible selection.

**Theorem (`Wall40.Flow.forced_core_of_minimum_fvs`).**
Under these hypotheses, a feasible selection exists, and the graph of all forced $S$–$F$
incidences (`Wall40.Flow.forcedCore`) is acyclic.

*Scope note:* This proves the open subproblem Lemma A° only; Conjecture 40 itself (and its
bipartite simultaneous-acyclicity step Lemma B) remains open.
-/

@[expose] public section

open SimpleGraph Finset

namespace Wall40.Flow

variable {V : Type*} [DecidableEq V]

/-- Number of vertices `a ∈ D` whose chosen subset `J a` contains `y`. -/
def load (D : Finset V) (J : V → Finset V) (y : V) : ℕ :=
  (D.filter fun a => y ∈ J a).card

/-- A feasible selection: each vertex in `D` picks 2 distinct neighbours in `F`, with load
at most `1` at `u` and `v` and at most `2` elsewhere in `F`. -/
def Selection (G : SimpleGraph V) (D F : Finset V) (u v : V) (J : V → Finset V) : Prop :=
  (∀ a ∈ D, (J a).card = 2) ∧ (∀ a ∈ D, ∀ y ∈ J a, y ∈ F ∧ G.Adj a y) ∧
    ∀ y ∈ F, load D J y ≤ if y = u ∨ y = v then 1 else 2

/-- The forced incidence core: cross edges between `D` and `F` present in every feasible
selection `J`. -/
def forcedCore (G : SimpleGraph V) (D F : Finset V) (u v : V) : SimpleGraph V where
  Adj x y := (x ∈ D ∧ y ∈ F ∧ x ≠ y ∧ ∀ J, Selection G D F u v J → y ∈ J x) ∨
    (y ∈ D ∧ x ∈ F ∧ y ≠ x ∧ ∀ J, Selection G D F u v J → x ∈ J y)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.2.1 rfl) (fun h => h.2.2.1 rfl)⟩

variable [Fintype V] {G : SimpleGraph V}

/-- A minimum feedback vertex set of `G`: removing `S` leaves an acyclic induced subgraph,
and no smaller vertex set has this property. -/
def MinimumFVS (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (↑(univ \ S) : Set V)).IsAcyclic ∧
    ∀ T : Finset V, (G.induce (↑(univ \ T) : Set V)).IsAcyclic → S.card ≤ T.card

/-- **Lemma A° (acyclic forced incidence core).**
For any finite simple bipartite graph `G`, any minimum feedback vertex set `S`, and any edge
`uv` in the remaining forest `univ \ S`, feasible selections exist and the graph of forced
incidences common to all feasible selections is acyclic. -/
theorem forced_core_of_minimum_fvs (hb : G.IsBipartite)
    {S : Finset V} (hs : MinimumFVS G S) {u v : V}
    (hu : u ∈ univ \ S) (hv : v ∈ univ \ S) (e : G.Adj u v) :
    (∃ J, Selection G S (univ \ S) u v J) ∧
      (forcedCore G S (univ \ S) u v).IsAcyclic := by
  sorry

end Wall40.Flow
