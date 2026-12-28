/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib
public import FormalConjecturesProofs.GraphConjecture40LemmaA

/-!
# Partial result only for `WrittenOnTheWallII.GraphConjecture40.conjecture40`

Research review copy. The proof was produced with an AI agent and checked using LeanDiff.
Definitions and any reproduced target statement are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
- `FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean`
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Induced.lean`
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/PathCover.lean`
-/

@[expose] public section


namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

omit [Fintype α] in
/-- An induced subgraph is bipartite exactly when its vertices have a two-coloring. -/
theorem induce_isBipartite_iff_exists_coloring (G : SimpleGraph α) (s : Finset α) :
    (G.induce s).IsBipartite ↔
      ∃ c : α → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => if hv : v ∈ s then c ⟨v, hv⟩ else 0, ?_⟩
    intro u hu v hv huv
    simp only [dite_eq_left hu, dite_eq_left hv]
    exact c.valid huv
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun v => c v) fun {u v} huv => hc u u.prop v v.prop huv⟩

/-- Computable largest induced bipartite subgraph size via powerset enumeration. -/
def computableLargestInducedBipartiteSubgraphSize (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter fun s : Finset α =>
    ∃ c : α → Fin 2, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v).sup Finset.card

/-- The computable largest induced bipartite subgraph size agrees with the `sSup` definition. -/
theorem largestInducedBipartiteSubgraphSize_eq_computable
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.largestInducedBipartiteSubgraphSize = G.computableLargestInducedBipartiteSubgraphSize := by
  unfold largestInducedBipartiteSubgraphSize computableLargestInducedBipartiteSubgraphSize
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      rw [induce_isBipartite_iff_exists_coloring]
      exact ⟨fun _ => 0, by simp⟩
    · rintro n ⟨s, hs, rfl⟩
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ s),
        (induce_isBipartite_iff_exists_coloring G s).mp hs⟩
  · apply Finset.sup_le
    intro s hs
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · exact ⟨s, (induce_isBipartite_iff_exists_coloring G s).mpr
        (Finset.mem_filter.mp hs).2, rfl⟩

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

end SimpleGraph
namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

end SimpleGraph

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

open SimpleGraph Finset
namespace Wall40R2

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem leaf_test {S : Finset V}
    (h : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ z ∈ T, G.Adj x z → y = z) :
    (G.induce S).IsAcyclic := by
  intro v c hc
  let T := c.support.toFinset.image Subtype.val
  have hT : T ⊆ S := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := mem_image.mp hx
    exact w.property
  obtain ⟨x, hx, hl⟩ := h T hT ⟨v, mem_image.mpr
    ⟨v, List.mem_toFinset.mpr c.start_mem_support, rfl⟩⟩
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
  let d := c.rotate w (List.mem_toFinset.mp hw)
  have hd : d.IsCycle := hc.rotate _
  have hm : ∀ i, (d.getVert i).val ∈ T := by
    intro i
    exact mem_image.mpr ⟨_, List.mem_toFinset.mpr
      ((c.mem_support_rotate_iff w _).mp (d.getVert_mem_support i)), rfl⟩
  exact hd.snd_ne_penultimate (Subtype.ext (hl _ (hm 1) (d.adj_snd hd.not_nil)
    _ (hm (d.length - 1)) (d.adj_penultimate hd.not_nil).symm))

theorem acyclic_stars {A B : Finset V}
    (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hl : ∀ x ∈ B, ∀ y ∈ A, G.Adj x y → ∀ z ∈ A, G.Adj x z → y = z) :
    (G.induce (↑(A ∪ B) : Set V)).IsAcyclic := by
  apply leaf_test
  intro T ht hne
  by_cases hh : ∃ x ∈ T, x ∈ B
  · obtain ⟨x, hx, hxb⟩ := hh
    have aux : ∀ y ∈ T, G.Adj x y → y ∈ A := by
      intro y hy e
      exact (mem_union.mp (ht hy)).resolve_right (fun h => hb hxb h e.ne e)
    exact ⟨x, hx, fun y hy e z hz f => hl x hxb y (aux y hy e) e z (aux z hz f) f⟩
  · have sub : T ⊆ A := fun y hy => (mem_union.mp (ht hy)).resolve_right
      (fun h => hh ⟨y, hy, h⟩)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun y hy e => False.elim (ha (sub hx) (sub hy) e.ne e)⟩

variable [Fintype V]

theorem lower_f {S : Finset V} (h : (G.induce S).IsAcyclic) :
    S.card ≤ G.largestInducedForestSize := by
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩
  · exact ⟨S, h, rfl⟩

theorem parts (G : SimpleGraph V) :
    ∃ A B : Finset V, Disjoint A B ∧ G.IsIndepSet A ∧ G.IsIndepSet B ∧
      A.card + B.card = G.largestInducedBipartiteSubgraphSize := by
  have hm : G.largestInducedBipartiteSubgraphSize ∈
      { n | ∃ s : Finset V, (G.induce s).IsBipartite ∧ s.card = n } := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, (induce_isBipartite_iff_exists_coloring ..).mpr ⟨fun _ => 0, by simp⟩, rfl⟩
    · exact ⟨Fintype.card V, fun n ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩
  obtain ⟨S, hs, hcard⟩ := hm
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring ..).mp hs
  refine ⟨S.filter (fun x => c x = 0), S.filter (fun x => ¬ c x = 0), ?_, ?_, ?_,
    (card_filter_add_card_filter_not _).trans hcard⟩
  · exact disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
  · intro x hx y hy _ e
    obtain ⟨hx, h₁⟩ := mem_filter.mp hx
    obtain ⟨hy, h₂⟩ := mem_filter.mp hy
    exact hc x hx y hy e (h₁.trans h₂.symm)
  · intro x hx y hy _ e
    obtain ⟨hx, h₁⟩ := mem_filter.mp hx
    obtain ⟨hy, h₂⟩ := mem_filter.mp hy
    exact hc x hx y hy e (by omega)

theorem alpha_bound [Nontrivial V] (h : G.Connected) :
    G.indepNum + 1 ≤ G.largestInducedForestSize := by
  obtain ⟨A, ha⟩ := exists_isNIndepSet_indepNum (G := G)
  have he : ∃ v, v ∉ A := by
    by_contra! hx
    obtain ⟨x⟩ := (inferInstance : Nonempty V)
    obtain ⟨y, hy⟩ := h.preconnected.exists_adj_of_nontrivial x
    exact ha.isIndepSet (hx x) (hx y) hy.ne hy
  obtain ⟨v, hv⟩ := he
  have hi : G.IsIndepSet ({v} : Finset V) := by
    intro x hx y hy hxy
    simp only [mem_coe, mem_singleton] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  have H := lower_f (acyclic_stars hi ha.isIndepSet (by simp))
  simpa [singleton_union, card_insert_of_notMem hv, ha.card_eq] using H

theorem of_natural (G : SimpleGraph V)
    (h : G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
        2 * G.largestInducedForestSize) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  rw [Int.ceil_le, div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  unfold b
  exact_mod_cast h

theorem of_deficit [Nontrivial V] (h : G.Connected)
    (hgap : G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize ≤ 2 * G.indepNum + 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  have := alpha_bound h
  omega

theorem traceable [Nontrivial V] (h : G.Connected) (hp : G.pathCoverNumber ≤ 1) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_deficit h
  obtain ⟨A, B, -, ha, hb, hc⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  omega

end Wall40R2
open SimpleGraph Finset
namespace Wall40R2

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def Begins (G : SimpleGraph V) (T : Finset V) (x : V) : Prop :=
  ∃ y : V, ∃ p : G.Walk x y, p.IsPath ∧ T = p.support.toFinset

def Piece (G : SimpleGraph V) (T : Finset V) : Prop := ∃ x, Begins G T x

def Covers (G : SimpleGraph V) (S : Finset V) (P : Finset (Finset V)) : Prop :=
  (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) ∧ P.biUnion id = S ∧ ∀ X ∈ P, Piece G X

theorem add_piece {T S : Finset V} {P : Finset (Finset V)}
    (hp : Covers G (S \ T) P) (ht : T ⊆ S) (hc : Piece G T) :
    Covers G S (insert T P) := by
  obtain ⟨hd, he, hp⟩ := hp
  have dis : ∀ X ∈ P, Disjoint T X := by
    intro X hx
    refine disjoint_left.mpr fun a ha ha' => ?_
    have hh : a ∈ P.biUnion id := mem_biUnion.mpr ⟨X, hx, ha'⟩
    rw [he] at hh
    exact (mem_sdiff.mp hh).2 ha
  refine ⟨?_, ?_, ?_⟩
  · intro X hx Y hy hne
    rcases mem_insert.mp hx with rfl | h₁ <;> rcases mem_insert.mp hy with rfl | h₂
    · exact (hne rfl).elim
    · exact dis _ h₂
    · exact (dis _ h₁).symm
    · exact hd _ h₁ _ h₂ hne
  · rw [biUnion_insert, he, id_eq, union_sdiff_of_subset ht]
  · intro X hx
    rcases mem_insert.mp hx with rfl | h₁
    · exact hc
    · exact hp _ h₁

theorem longest (G : SimpleGraph V) {S : Finset V} (h : S.Nonempty) :
    ∃ T ⊆ S, Piece G T ∧ ∀ x, Begins G T x → ∀ y ∈ S \ T, ¬ G.Adj x y := by
  classical
  let C := S.powerset.filter (Piece G)
  have ne : C.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      x, x, .nil, .nil, by simp⟩⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image C card ne
  obtain ⟨hs, hT⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  refine ⟨T, sub, hT, ?_⟩
  rintro x ⟨v, p, hp, rfl⟩ y hy e
  obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
  have hn : y ∉ p.support := by simpa using hny
  have hbig := hmax (insert y p.support.toFinset) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hy sub), y, v, .cons e.symm p, hp.cons hn, by simp⟩)
  rw [card_insert_of_notMem hny] at hbig
  omega

theorem insert_ind {x : V} {I : Finset V} (hi : G.IsIndepSet I)
    (he : ∀ y ∈ I, ¬ G.Adj x y) : G.IsIndepSet (↑(insert x I) : Set V) := by
  intro y hy z hz _ e
  rcases mem_insert.mp hy with rfl | h₁ <;> rcases mem_insert.mp hz with rfl | h₂
  · exact e.ne rfl
  · exact he _ h₂ e
  · exact he _ h₁ e.symm
  · exact hi h₁ h₂ e.ne e

theorem greedy (G : SimpleGraph V) (S : Finset V) :
    ∃ P I, Covers G S P ∧ I ⊆ S ∧ G.IsIndepSet I ∧ P.card ≤ I.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, ∅, by simp [Covers], Subset.rfl, by simp [isIndepSet_iff], le_rfl⟩
    obtain ⟨T, ht, hT, hstop⟩ := longest G hs
    obtain ⟨x, hx⟩ := hT
    have hxT : x ∈ T := by
      obtain ⟨_, p, _, rfl⟩ := hx
      exact List.mem_toFinset.mpr p.start_mem_support
    obtain ⟨P, I, hp, hi, hind, hc⟩ := ih _ (sdiff_ssubset ht ⟨x, hxT⟩)
    have hn : x ∉ I := fun h => (mem_sdiff.mp (hi h)).2 hxT
    refine ⟨insert T P, insert x I, add_piece hp ht ⟨x, hx⟩,
      insert_subset (ht hxT) (hi.trans sdiff_subset), insert_ind hind
        (fun y hy => hstop x hx y (hi hy)), ?_⟩
    rw [card_insert_of_notMem hn]
    exact (card_insert_le ..).trans (Nat.add_le_add_right hc 1)

theorem all_begins {u v : V} {p : G.Walk u v} (hp : p.IsPath) (e : G.Adj u v)
    (x : V) (hx : x ∈ p.support.toFinset) : Begins G p.support.toFinset x := by
  by_cases h : 2 ≤ p.length
  · let c := Walk.cons e.symm p
    have hc : c.IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      exact ⟨by simpa [c, Walk.tail_cons] using hp, by simp [c]; omega⟩
    have he : ∀ z, z ∈ c.support ↔ z ∈ p.support := by
      intro z
      simp only [c, Walk.support_cons, List.mem_cons]
      exact or_iff_right_of_imp (fun h => h.symm ▸ p.end_mem_support)
    have hx' := (he x).mpr (List.mem_toFinset.mp hx)
    let d := c.rotate x hx'
    have hd : d.IsCycle := hc.rotate hx'
    refine ⟨_, d.dropLast, hd.isPath_dropLast, ?_⟩
    ext z
    rw [List.mem_toFinset, List.mem_toFinset, ← he,
      ← c.mem_support_rotate_iff x hx']
    change z ∈ d.support ↔ _
    rw [← Walk.support_dropLast_concat hd.not_nil, List.mem_append, List.mem_singleton]
    exact or_iff_left_of_imp (fun h => h.symm ▸ d.dropLast.start_mem_support)
  · have hxy : x = u ∨ x = v := by
      cases p with
      | nil => simp at hx; exact .inl hx
      | cons _ q =>
        cases q with
        | nil => simpa using hx
        | cons => simp at h
    rcases hxy with rfl | rfl
    · exact ⟨_, p, hp, rfl⟩
    · exact ⟨_, p.reverse, hp.reverse, by simp⟩

omit [DecidableEq V] in
theorem closed_walk {S : Finset V} (h : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S)
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
  induction w with
  | nil => exact hu
  | cons e _ ih => exact ih (h _ hu _ e)

variable [Fintype V]

theorem cover_le {P : Finset (Finset V)} (hp : Covers G univ P) :
    G.pathCoverNumber ≤ P.card := by
  exact Nat.sInf_le ⟨P, rfl, hp.1, hp.2.1.ge, hp.2.2⟩

theorem path_bound (h : G.Connected) :
    G.pathCoverNumber ≤ 1 ∨ G.pathCoverNumber + 1 ≤ G.indepNum := by
  let _ := h.nonempty
  obtain ⟨T, ht, hT, stop⟩ := longest G univ_nonempty
  by_cases he : T = univ
  · left
    subst T
    have hp : Covers G univ {univ} := by simp [Covers, hT]
    simpa using cover_le hp
  right
  obtain ⟨u, v, p, hp, rfl⟩ := hT
  have hu : u ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hv : v ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have ha : ¬ G.Adj u v := by
    intro e
    have cl : ∀ x ∈ p.support.toFinset, ∀ y, G.Adj x y → y ∈ p.support.toFinset := by
      intro x hx y hy
      by_contra hn
      exact stop x (all_begins hp e x hx) y (mem_sdiff.mpr ⟨mem_univ _, hn⟩) hy
    apply he
    apply eq_univ_of_forall
    intro y
    obtain ⟨w⟩ := h.preconnected u y
    exact closed_walk cl w hu
  have huv : u ≠ v := by
    intro heq
    subst v
    have hsingle : p.support.toFinset = {u} := by
      cases p with
      | nil => simp
      | cons e q => exact ((Walk.cons_isPath_iff .. |>.mp hp).2 q.end_mem_support).elim
    have hcl : ∀ x ∈ p.support.toFinset, ∀ y, G.Adj x y → y ∈ p.support.toFinset := by
      intro x hx y hy
      rw [hsingle, mem_singleton] at hx
      subst x
      by_contra hn
      exact stop u ⟨_, p, hp, rfl⟩ y (mem_sdiff.mpr ⟨mem_univ _, hn⟩) hy
    apply he
    apply eq_univ_of_forall
    intro y
    obtain ⟨w⟩ := h.preconnected u y
    exact closed_walk hcl w hu
  obtain ⟨P, I, hP, hi, hind, hcard⟩ := greedy G (univ \ p.support.toFinset)
  have hv' := insert_ind (x := v) hind (fun y hy =>
    stop v ⟨_, p.reverse, hp.reverse, by simp⟩ y (hi hy))
  have hu' : G.IsIndepSet (↑(insert u (insert v I)) : Set V) := by
    apply insert_ind hv'
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ha
    · exact stop u ⟨_, p, hp, rfl⟩ y (hi hy)
  have h₁ := hu'.card_le_indepNum
  have hnu : u ∉ insert v I := fun h => (mem_insert.mp h).elim huv
    (fun hh => (mem_sdiff.mp (hi hh)).2 hu)
  have hnv : v ∉ I := fun hh => (mem_sdiff.mp (hi hh)).2 hv
  rw [card_insert_of_notMem hnu, card_insert_of_notMem hnv] at h₁
  have h₂ := (cover_le (add_piece hP ht ⟨_, _, p, hp, rfl⟩)).trans (card_insert_le ..)
  omega

end Wall40R2
open SimpleGraph Finset
namespace Wall40R2
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}

theorem cycle_in_union (ha : G.IsIndepSet A)
    {x : V} {p : G.Walk x x} (hp : p.IsCycle)
    (hs : ∀ y ∈ p.support, y ∈ A ∪ B) :
    p.length ≤ 2 * B.card := by
  let S := range p.length
  have h₁ : (S.filter fun i => p.getVert i ∈ A).card ≤ B.card := by
    apply card_le_card_of_injOn (fun i => p.getVert (i+1))
    · intro i hi
      obtain ⟨hi, ha'⟩ := mem_filter.mp hi
      have e := p.adj_getVert_succ (mem_range.mp hi)
      exact (mem_union.mp (hs _ (p.getVert_mem_support _))).resolve_left
        (fun h => ha ha' h e.ne e)
    · intro i hi j hj hij
      have h₁ := mem_range.mp (mem_filter.mp hi).1
      have h₂ := mem_range.mp (mem_filter.mp hj).1
      exact Nat.succ.inj (hp.getVert_injOn (x₁ := i+1) (x₂ := j+1)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij)
  have h₂ : (S.filter fun i => p.getVert i ∉ A).card ≤ B.card := by
    apply card_le_card_of_injOn p.getVert
    · intro i hi
      exact (mem_union.mp (hs _ (p.getVert_mem_support i))).resolve_left (mem_filter.mp hi).2
    · intro i hi j hj hij
      have h₁ := mem_range.mp (mem_filter.mp hi).1
      have h₂ := mem_range.mp (mem_filter.mp hj).1
      exact hp.getVert_injOn' (x₁ := i) (x₂ := j) (by change i ≤ _; omega)
        (by change j ≤ _; omega) hij
  have h₃ := card_filter_add_card_filter_not (s := S) fun i => p.getVert i ∈ A
  have h₄ : S.card = p.length := card_range _
  omega

theorem lift_cycle {S : Finset V} (h : ¬(G.induce S).IsAcyclic) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ ∀ y ∈ p.support, y ∈ S := by
  obtain ⟨x, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  let e := SimpleGraph.Embedding.induce (G := G) (↑S : Set V)
  refine ⟨_, p.map e.toHom, hp.map e.injective, ?_⟩
  intro y hy
  rw [Walk.support_map] at hy
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
  exact v.property

variable [Fintype V]

theorem girth_bound [Nontrivial V] (hc : G.Connected)
    (hn : G.largestInducedForestSize < Fintype.card V) :
    G.girth + 2 * G.indepNum ≤ 2 * G.largestInducedForestSize + 2 := by
  obtain ⟨A, ha⟩ := exists_isNIndepSet_indepNum (G := G)
  have hi := alpha_bound hc
  have he := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ, ha.card_eq] at he
  obtain ⟨B, hb, hB⟩ := exists_subset_card_eq
    (show G.largestInducedForestSize + 1 - G.indepNum ≤ (univ \ A).card by omega)
  have hd : Disjoint A B := Finset.disjoint_left.mpr
    (fun _ h h' => (mem_sdiff.mp (hb h')).2 h)
  have hh : ¬(G.induce (↑(A ∪ B) : Set V)).IsAcyclic := by
    intro h
    have ht := lower_f h
    rw [card_union_of_disjoint hd, ha.card_eq] at ht
    omega
  obtain ⟨x, p, hp, hs⟩ := lift_cycle hh
  have h₁ := cycle_in_union ha.isIndepSet hp hs
  have h₂ := hp.girth_le_length
  omega

theorem of_girth [Nontrivial V] (hc : G.Connected)
    (h : G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 2 <
      G.girth + 2 * G.indepNum) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  rcases lt_or_ge G.largestInducedForestSize (Fintype.card V) with hn | hn
  · have := girth_bound hc hn
    omega
  obtain ⟨A, B, hd, _, _, he⟩ := parts G
  have hh := (A ∪ B).card_le_univ
  rw [card_union_of_disjoint hd, he] at hh
  have hi := alpha_bound hc
  rcases path_bound hc with hp | hp
  · have := Fintype.one_lt_card (α := V)
    omega
  · omega

theorem of_long_cycles [Nontrivial V] (hc : G.Connected)
    (h : G.pathCoverNumber + 3 ≤ G.girth) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_girth hc
  obtain ⟨A, B, _, ha, hb, he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  omega
end Wall40R2
open SimpleGraph Finset
namespace Wall40R2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S A B X : Finset V}

def Sparse (G : SimpleGraph V) (X S : Finset V) : Prop :=
  ∀ x, x ∉ X → ∀ y ∈ S, G.Adj x y → ∀ z ∈ S, G.Adj x z → y = z

theorem one_exception (hs : G.IsIndepSet S) (ha : G.IsIndepSet A)
    (v : V) (hl : ∀ x ∈ A, x ≠ v → ∀ y ∈ S, G.Adj x y → ∀ z ∈ S, G.Adj x z → y = z) :
    (S ∪ A).card ≤ G.largestInducedForestSize := by
  apply lower_f
  apply leaf_test
  intro T ht hne
  by_cases h : ∃ x ∈ T, x ∈ A ∧ x ≠ v
  · obtain ⟨x, hx, hxa, hxv⟩ := h
    have aux : ∀ y ∈ T, G.Adj x y → y ∈ S := by
      intro y hy e
      exact (mem_union.mp (ht hy)).resolve_right (fun h => ha hxa h e.ne e)
    exact ⟨x, hx, fun y hy e z hz f => hl x hxa hxv y (aux y hy e) e z (aux z hz f) f⟩
  have he : ∀ y ∈ T, y ∉ S → y = v := fun y hy hn => by
    by_contra hne
    exact h ⟨y, hy, (mem_union.mp (ht hy)).resolve_left hn, hne⟩
  by_cases h' : ∃ x ∈ T, x ∈ S
  · obtain ⟨x, hx, hxs⟩ := h'
    exact ⟨x, hx, fun y hy e z hz f =>
      (he y hy (fun h => hs hxs h e.ne e)).trans (he z hz (fun h => hs hxs h f.ne f)).symm⟩
  obtain ⟨x, hx⟩ := hne
  have all : ∀ y ∈ T, y = v := fun y hy => he y hy (fun hh => h' ⟨y, hy, hh⟩)
  exact ⟨x, hx, fun y hy _ z hz _ => (all y hy).trans (all z hz).symm⟩

theorem part_count (hs : G.IsIndepSet S) (ha : G.IsIndepSet A)
    (hl : Sparse G X S) :
    S.card + A.card ≤ G.largestInducedForestSize + (S ∩ A).card + (X ∩ A).card := by
  have hb : G.IsIndepSet (↑(A \ X) : Set V) :=
    fun _ hx _ hy => ha (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have h := lower_f (acyclic_stars hs hb fun x hx => hl x (mem_sdiff.mp hx).2)
  have h₁ := card_union_add_card_inter S (A \ X)
  have h₂ := card_sdiff_add_card_inter A X
  rw [inter_comm A X] at h₂
  have h₃ : (S ∩ (A \ X)).card ≤ (S ∩ A).card :=
    card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  omega

theorem part_strict (hs : G.IsIndepSet S) (ha : G.IsIndepSet A)
    (hl : Sparse G X S) (hne : (X ∩ A).Nonempty) :
    S.card + A.card < G.largestInducedForestSize + (S ∩ A).card + (X ∩ A).card := by
  obtain ⟨v, hv⟩ := hne
  let Y := X.erase v
  have hb : G.IsIndepSet (↑(A \ Y) : Set V) :=
    fun _ hx _ hy => ha (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have h := one_exception hs hb v (fun x hx hn =>
    hl x (fun h => (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨hn, h⟩)))
  have h₁ := card_union_add_card_inter S (A \ Y)
  have h₂ := card_sdiff_add_card_inter A Y
  have h₃ : (S ∩ (A \ Y)).card ≤ (S ∩ A).card :=
    card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have he : A ∩ Y = (X ∩ A).erase v := by ext; simp [Y]; tauto
  rw [he] at h₂
  have h₄ := card_erase_add_one hv
  omega

theorem separated_count (hdis : Disjoint A B) (T : Finset V) :
    (T ∩ A).card + (T ∩ B).card = (T ∩ (A ∪ B)).card := by
  rw [inter_union_distrib_left, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp hdis (mem_inter.mp ha).2
    (mem_inter.mp hb).2

theorem sparse_sum (hs : G.IsIndepSet S) (hl : Sparse G X S)
    (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) (hd : Disjoint A B) :
    S.card + A.card + B.card ≤ 2 * G.largestInducedForestSize + X.card := by
  have h₁ := part_count hs ha hl
  have h₂ := part_count hs hb hl
  have h₃ := (separated_count hd S).le.trans (card_le_card inter_subset_left)
  have h₄ := (separated_count hd X).le.trans (card_le_card inter_subset_left)
  omega

theorem sparse_strict (hs : G.IsIndepSet S) (hl : Sparse G X S)
    (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) (hd : Disjoint A B)
    (hne : X.Nonempty ∨ ¬ S ⊆ A ∪ B) :
    S.card + A.card + B.card < 2 * G.largestInducedForestSize + X.card := by
  have h₁ := part_count hs ha hl
  have h₂ := part_count hs hb hl
  have h₃ := (separated_count hd S).le.trans (card_le_card inter_subset_left)
  have h₄ := (separated_count hd X).le.trans (card_le_card inter_subset_left)
  rcases hne with h | h
  · rcases (X ∩ A).eq_empty_or_nonempty with he | hn
    · rcases (X ∩ B).eq_empty_or_nonempty with he' | hn'
      · rw [he, card_empty] at h₁
        rw [he', card_empty] at h₂
        have := card_pos.mpr h
        omega
      · have := part_strict hs hb hl hn'
        omega
    · have := part_strict hs ha hl hn
      omega
  · have lt : (S ∩ (A ∪ B)).card < S.card := by
      apply card_lt_card
      exact ⟨inter_subset_left, fun hh => h (hh.trans inter_subset_right)⟩
    rw [← separated_count hd] at lt
    omega

theorem of_common_neighbors (hs : G.IsIndepSet S) (hl : Sparse G X S)
    (hx : X.Nonempty) (hp : G.pathCoverNumber + X.card ≤ S.card) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  obtain ⟨A, B, hd, ha, hb, hc⟩ := parts G
  have := sparse_strict hs hl ha hb hd (.inl hx)
  apply of_natural
  omega

end Wall40R2

namespace Wall40R2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S A : Finset V}

def NoThree (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ x y, G.Adj s x → G.Adj x y → G.Adj y t → s = t

theorem part_extra [Nontrivial V] (hc : G.Connected) (hs : G.IsIndepSet S)
    (ha : G.IsIndepSet A) (hl : Sparse G ∅ S) (ht : NoThree G S) (hne : (S ∩ A).Nonempty) :
    S.card + A.card < G.largestInducedForestSize + (S ∩ A).card := by
  obtain ⟨s, h⟩ := hne
  obtain ⟨hs', ha'⟩ := mem_inter.mp h
  obtain ⟨x, e⟩ := hc.preconnected.exists_adj_of_nontrivial s
  have hxa : x ∉ A := fun h => ha ha' h e.ne e
  have hxs : x ∉ S := fun h => hs hs' h e.ne e
  have hx : ∀ t ∈ S \ A, ¬ G.Adj x t := by
    intro t ht' e'
    have he := hl x (notMem_empty _) s hs' e.symm t (mem_sdiff.mp ht').1 e'
    exact (mem_sdiff.mp ht').2 (he ▸ ha')
  have hi : G.IsIndepSet (↑(insert x (S \ A)) : Set V) := by
    intro y hy z hz _ e'
    rcases mem_insert.mp hy with rfl | hy₁ <;> rcases mem_insert.mp hz with rfl | hz₁
    · exact e'.ne rfl
    · exact hx _ hz₁ e'
    · exact hx _ hy₁ e'.symm
    · exact hs (mem_sdiff.mp hy₁).1 (mem_sdiff.mp hz₁).1 e'.ne e'
  have forb : ∀ y, G.Adj y x → ∀ t ∈ S \ A, ¬ G.Adj y t := by
    intro y hy t ht' e'
    have he := ht s hs' t (mem_sdiff.mp ht').1 x y e hy.symm e'
    exact (mem_sdiff.mp ht').2 (he ▸ ha')
  have hf : (insert x (S \ A) ∪ A).card ≤ G.largestInducedForestSize := by
    apply lower_f
    apply acyclic_stars hi ha
    intro y _ u hu yu v hv yv
    rcases mem_insert.mp hu with rfl | hu₁ <;> rcases mem_insert.mp hv with rfl | hv₁
    · rfl
    · exact (forb y yu _ hv₁ yv).elim
    · exact (forb y yv _ hu₁ yu).elim
    · exact hl y (notMem_empty _) u (mem_sdiff.mp hu₁).1 yu v (mem_sdiff.mp hv₁).1 yv
  have hd : Disjoint (insert x (S \ A)) A := by
    exact disjoint_left.mpr fun v hv => (mem_insert.mp hv).elim
      (fun he => he.symm ▸ hxa) (fun h => (mem_sdiff.mp h).2)
  rw [card_union_of_disjoint hd, card_insert_of_notMem
    (fun h => hxs (mem_sdiff.mp h).1)] at hf
  have := card_sdiff_add_card_inter S A
  omega

theorem of_far [Nontrivial V] (hc : G.Connected) (hs : G.IsIndepSet S)
    (hl : Sparse G ∅ S) (ht : NoThree G S) (hp : G.pathCoverNumber ≤ S.card) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  by_cases h : G.pathCoverNumber ≤ 1
  · exact traceable hc h
  apply of_natural
  obtain ⟨A, B, hd, ha, hb, hc'⟩ := parts G
  have h₁ := part_count hs ha hl
  have h₂ := part_count hs hb hl
  simp only [empty_inter, card_empty, add_zero] at h₁ h₂
  have h₃ := (separated_count hd S).le.trans (card_le_card inter_subset_left)
  rcases (S ∩ A).eq_empty_or_nonempty with he | hn
  · rcases (S ∩ B).eq_empty_or_nonempty with he' | hn'
    · rw [he, card_empty] at h₁
      rw [he', card_empty] at h₂
      omega
    · have := part_extra hc hs hb hl ht hn'
      omega
  · have := part_extra hc hs ha hl ht hn
    omega

end Wall40R2
open SimpleGraph Finset
namespace Wall40R2

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {X Y S F : Finset V} {P : Finset (Finset V)}

theorem join_piece {x y : V} (h : Disjoint X Y)
    (hx : Begins G X x) (hy : Begins G Y y) (e : G.Adj x y) : Piece G (X ∪ Y) := by
  obtain ⟨u, p, hp, rfl⟩ := hx
  obtain ⟨v, q, hq, rfl⟩ := hy
  refine ⟨u, v, p.reverse.append (q.cons e), ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
      List.nodup_append']
    refine ⟨hp.reverse.support_nodup, hq.support_nodup, ?_⟩
    intro z hz hz'
    refine disjoint_left.mp h (show z ∈ p.support.toFinset from ?_) ?_
    · simpa using hz
    · exact List.mem_toFinset.mpr hz'
  · simp [Walk.support_append]

theorem save_path (hp : Covers G S P) (hx : X ∈ P) (hy : Y ∈ P) (hne : X ≠ Y)
    (hj : Piece G (X ∪ Y)) :
    ∃ Q, Covers G S Q ∧ Q.card < P.card := by
  let R := (P.erase X).erase Y
  have hr : ∀ W, W ∈ R ↔ (W ≠ Y ∧ W ≠ X ∧ W ∈ P) := by
    intro W
    simp [R]
  have sub : R ⊆ P := fun W hw => ((hr W).mp hw).2.2
  have hu : X ∪ Y ⊆ S := by
    rw [← hp.2.1]
    intro z hz
    exact mem_biUnion.mpr ((mem_union.mp hz).elim (fun h => ⟨_, hx, h⟩)
      (fun h => ⟨_, hy, h⟩))
  have hc : Covers G (S \ (X ∪ Y)) R := by
    refine ⟨fun _ ha _ hb => hp.1 _ (sub ha) _ (sub hb), ?_,
      fun _ ha => hp.2.2 _ (sub ha)⟩
    ext z
    rw [← hp.2.1, mem_sdiff, mem_biUnion, mem_biUnion]
    constructor
    · rintro ⟨W, hw, hz⟩
      obtain ⟨ny, nx, hw'⟩ := (hr W).mp hw
      exact ⟨⟨W, hw', hz⟩, fun hh => (mem_union.mp hh).elim
        (disjoint_left.mp (hp.1 W hw' X hx nx) hz)
        (disjoint_left.mp (hp.1 W hw' Y hy ny) hz)⟩
    · rintro ⟨⟨W, hw, hz⟩, hn⟩
      have ny : W ≠ Y := by rintro rfl; exact hn (mem_union_right _ hz)
      have nx : W ≠ X := by rintro rfl; exact hn (mem_union_left _ hz)
      exact ⟨W, (hr W).mpr ⟨ny, nx, hw⟩, hz⟩
  refine ⟨_, add_piece hc hu hj, ?_⟩
  have h₁ := card_erase_add_one hx
  have h₂ : R.card + 1 = (P.erase X).card := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hy⟩)
  have h₃ := card_insert_le (X ∪ Y) R
  omega

def Marked (G : SimpleGraph V) (F : Finset V) (P : Finset (Finset V)) (c : V → Fin 2) :=
  ∀ x ∈ F, ∃ T ∈ P, Begins G T x ∧ ∀ y ∈ T, y ∈ F → c x = c y

theorem singles (G : SimpleGraph V) (F : Finset V) (c : V → Fin 2) :
    ∃ P, Covers G F P ∧ P.card ≤ F.card ∧ Marked G F P c := by
  let P := F.image (fun x => ({x} : Finset V))
  refine ⟨P, ⟨?_, ?_, ?_⟩, card_image_le, ?_⟩
  · intro X hx Y hy hn
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    simpa using hn
  · ext
    simp [P]
  · intro X hx
    obtain ⟨x, -, rfl⟩ := mem_image.mp hx
    exact ⟨x, x, .nil, .nil, by simp⟩
  · intro x hx
    exact ⟨{x}, mem_image.mpr ⟨x, hx, rfl⟩, ⟨x, .nil, .nil, by simp⟩, by simp⟩

def Assign (G : SimpleGraph V) (F D : Finset V) (l r : V → V) : Prop :=
  (∀ d ∈ D, l d ∈ F ∧ r d ∈ F ∧ G.Adj d (l d) ∧ G.Adj d (r d) ∧ l d ≠ r d) ∧
  ∀ d ∈ D, ∀ e ∈ D, d ≠ e → Disjoint ({l d, r d} : Finset V) {l e, r e}

set_option maxHeartbeats 800000 in
theorem triple_cover {D : Finset V} {l r : V → V}
    (hd : Disjoint D F) (ht : Assign G F D l r)
    (c : V → Fin 2) (hcol : ∀ d ∈ D, c (l d) = c (r d)) :
    ∃ P, Covers G (D ∪ F) P ∧ P.card + 2 * D.card ≤ (D ∪ F).card ∧ Marked G F P c := by
  induction D using Finset.induction_on generalizing F with
  | empty => simpa using singles G F c
  | @insert d D hn ih =>
    let U : Finset V := {l d, r d}
    let T := insert d U
    have hd' : Disjoint D F := disjoint_left.mpr
      fun x hx => disjoint_left.mp hd (mem_insert_of_mem hx)
    have hdf : d ∉ F := disjoint_left.mp hd (mem_insert_self ..)
    have hdm : d ∈ insert d D := mem_insert_self ..
    obtain ⟨hl, hr, el, er, hne⟩ := ht.1 d hdm
    have hu : U ⊆ F := insert_subset hl (singleton_subset_iff.mpr hr)
    have hu' : Disjoint D (F \ U) := disjoint_left.mpr fun x hx hx' =>
      disjoint_left.mp hd' hx (mem_sdiff.mp hx').1
    have ht' : Assign G (F \ U) D l r := by
      refine ⟨?_, fun a ha b hb => ht.2 a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)⟩
      intro a ha
      have ha' : a ∈ insert d D := mem_insert_of_mem ha
      obtain ⟨h₁, h₂, rest⟩ := ht.1 a ha'
      have hdis := ht.2 a ha' d hdm (fun h => hn (h ▸ ha))
      exact ⟨mem_sdiff.mpr ⟨h₁, disjoint_left.mp hdis (by simp)⟩,
        mem_sdiff.mpr ⟨h₂, disjoint_left.mp hdis (by simp)⟩, rest⟩
    obtain ⟨Q, hQ, hcard, hm⟩ := ih hu' ht' (fun a ha => hcol a (mem_insert_of_mem ha))
    have he : (insert d D ∪ F) \ T = D ∪ (F \ U) := by
      ext x
      have hdU : x ∈ D → x ∉ U := fun h h' => disjoint_left.mp hd' h (hu h')
      simp only [T, mem_insert, mem_sdiff, mem_union]
      grind
    have hT : T ⊆ insert d D ∪ F := by
      exact insert_subset (by simp) (hu.trans subset_union_right)
    have hld : l d ≠ d := el.ne.symm
    have hrd : r d ≠ d := er.ne.symm
    have hL : Begins G T (l d) := by
      refine ⟨r d, .cons el.symm (.cons er .nil), ?_, ?_⟩
      · simp [Walk.cons_isPath_iff, hld, hne, er.ne]
      · ext; simp [T, U]; tauto
    have hR : Begins G T (r d) := by
      refine ⟨l d, .cons er.symm (.cons el .nil), ?_, ?_⟩
      · simp [Walk.cons_isPath_iff, hrd, hne.symm, el.ne]
      · ext; simp [T, U]; tauto
    have hq : Covers G ((insert d D ∪ F) \ T) Q := he.symm ▸ hQ
    refine ⟨insert T Q, add_piece hq hT ⟨l d, hL⟩, ?_, ?_⟩
    · have h₁ := card_sdiff_add_card_eq_card hT
      rw [he] at h₁
      have h₂ : T.card = 3 := by
        rw [show T = insert d U from rfl, card_insert_of_notMem (fun h => hdf (hu h))]
        simp [U, hne]
      rw [card_insert_of_notMem hn]
      have := card_insert_le T Q
      omega
    · intro x hx
      by_cases hh : x ∈ U
      · have heq : ∀ a ∈ U, c a = c (r d) := by
          intro a ha
          simp only [U, mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hcol d hdm
          · rfl
        refine ⟨T, mem_insert_self .., ?_, ?_⟩
        · simp only [U, mem_insert, mem_singleton] at hh
          exact hh.elim (fun h => h.symm ▸ hL) (fun h => h.symm ▸ hR)
        · intro y hy hy'
          have hyu := (mem_insert.mp hy).resolve_left (fun h => hdf (h ▸ hy'))
          exact (heq x hh).trans (heq y hyu).symm
      obtain ⟨W, hw, hwx, hwc⟩ := hm x (mem_sdiff.mpr ⟨hx, hh⟩)
      refine ⟨W, mem_insert_of_mem hw, hwx, ?_⟩
      intro y hy hy'
      have hyy : y ∈ Q.biUnion id := mem_biUnion.mpr ⟨_, hw, hy⟩
      rw [hq.2.1] at hyy
      exact hwc y hy (mem_sdiff.mpr ⟨hy', fun h => (mem_sdiff.mp hyy).2 (mem_insert_of_mem h)⟩)

end Wall40R2

namespace Wall40R2
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F D : Finset V}

theorem of_assignment [Nontrivial V] (hc : G.Connected)
    (hf : (G.induce F).IsAcyclic) (hd : Disjoint D F) (hu : D ∪ F = univ)
    {l r : V → V} (ht : Assign G F D l r) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  have h₁ := lower_f hf
  have h₂ := congrArg Finset.card hu
  rw [card_union_of_disjoint hd] at h₂
  obtain ⟨A, B, hab, ha, hb, hsum⟩ := parts G
  have h₃ : G.largestInducedBipartiteSubgraphSize ≤ (univ : Finset V).card := by
    rw [← hsum, ← card_union_of_disjoint hab]
    exact card_le_card (subset_univ _)
  apply of_natural
  rcases h₃.eq_or_lt with h | h
  · have hfull : A ∪ B = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_union_of_disjoint hab, hsum, h])
    let c : V → Fin 2 := fun v => if v ∈ A then 0 else 1
    have valid : ∀ x y, G.Adj x y → c x ≠ c y := by
      have hnot : ∀ z, z ∉ A → z ∈ B := by
        intro z hn
        exact (mem_union.mp (show z ∈ A ∪ B by rw [hfull]; simp)).resolve_left hn
      intro x y e
      dsimp [c]
      split <;> split
      · exact (ha ‹x ∈ A› ‹y ∈ A› e.ne e).elim
      · decide
      · decide
      · exact (hb (hnot x ‹x ∉ A›) (hnot y ‹y ∉ A›) e.ne e).elim
    have hcols : ∀ d ∈ D, c (l d) = c (r d) := by
      intro d hd'
      have hl := valid _ _ (ht.1 d hd').2.2.1
      have hr := valid _ _ (ht.1 d hd').2.2.2.1
      omega
    obtain ⟨P, hp, hlen, hm⟩ := triple_cover hd ht c hcols
    rw [hu] at hp hlen
    have hpc := cover_le hp
    by_cases hi : G.IsIndepSet F
    · have := hi.card_le_indepNum
      have := alpha_bound hc
      omega
    rw [isIndepSet_iff, Set.Pairwise] at hi
    push Not at hi
    obtain ⟨x, hx, y, hy, -, e⟩ := hi
    obtain ⟨X, hX, hbx, heq⟩ := hm x hx
    obtain ⟨Y, hY, hby, _⟩ := hm y hy
    have hne : X ≠ Y := by
      intro he
      subst Y
      obtain ⟨_, q, _, rfl⟩ := hby
      exact valid x y e (heq y (List.mem_toFinset.mpr q.start_mem_support) hy)
    obtain ⟨Q, hQ, hq⟩ := save_path hp hX hY hne
      (join_piece (hp.1 X hX Y hY hne) hbx hby e)
    have := cover_le hQ
    omega
  · obtain ⟨P, hp, hlen, -⟩ := triple_cover hd ht (fun _ => 0) (by simp)
    rw [hu] at hp hlen
    have := cover_le hp
    omega

theorem of_expansion [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hf : (G.induce F).IsAcyclic)
    (he : ∀ T : Finset V, Disjoint T F →
      2 * T.card ≤ (F.filter fun x => ∃ d ∈ T, G.Adj d x).card) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  let D := univ \ F
  let t := fun p : D × Bool => F.filter (G.Adj p.1.val)
  have hall : ∀ s : Finset (D × Bool), s.card ≤ (s.biUnion t).card := by
    intro s
    let U := s.image Prod.fst
    let T := U.image Subtype.val
    have hd : Disjoint T F := by
      apply Finset.disjoint_left.mpr
      intro d h
      obtain ⟨u, -, rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp u.property).2
    have sub : s ⊆ U ×ˢ (univ : Finset Bool) :=
      fun p h => mem_product.mpr ⟨mem_image.mpr ⟨p, h, rfl⟩, mem_univ _⟩
    have h₁ := card_le_card sub
    rw [card_product, card_univ, Fintype.card_bool] at h₁
    have h₂ : T.card = U.card := card_image_of_injective _ Subtype.val_injective
    have h₃ : (F.filter fun x => ∃ d ∈ T, G.Adj d x) ⊆ s.biUnion t := by
      intro x h
      obtain ⟨hx, d, hd, e⟩ := mem_filter.mp h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, e⟩⟩
    have h₄ := (he T hd).trans (card_le_card h₃)
    omega
  obtain ⟨f, hinj, hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let g (b : Bool) (x : V) := if h : x ∈ D then f (⟨x, h⟩, b) else x
  have hg (d : V) (hd : d ∈ D) (b : Bool) :
      g b d ∈ F ∧ G.Adj d (g b d) := by
    simp only [g, dite_eq_left hd]
    exact mem_filter.mp (hmem (⟨d, hd⟩, b))
  have hin (d e : V) (hd : d ∈ D) (he' : e ∈ D) (b b' : Bool)
      (h : g b d = g b' e) : d = e ∧ b = b' := by
    simp only [g, dite_eq_left hd, dite_eq_left he'] at h
    simpa using hinj h
  apply of_assignment hc hf (D := D) sdiff_disjoint (sdiff_union_of_subset (subset_univ F))
    (l := g false) (r := g true)
  constructor
  · intro d hd
    exact ⟨(hg d hd _).1, (hg d hd _).1, (hg d hd _).2, (hg d hd _).2,
      fun h => Bool.false_ne_true (hin d d hd hd _ _ h).2⟩
  · intro d hd e he' hn
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with h | h <;> rcases hy with h' | h' <;>
      exact hn (hin d e hd he' _ _ (h.symm.trans h')).1

end Wall40R2
open SimpleGraph Finset
namespace Wall40R2
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {F D X : Finset V}

theorem attach_leaves (hf : (G.induce F).IsAcyclic) (hd : G.IsIndepSet D)
    (hl : ∀ x ∈ D, ∀ y ∈ F \ X, G.Adj x y → ∀ z ∈ F \ X, G.Adj x z → y = z) :
    (G.induce (↑((F \ X) ∪ D) : Set V)).IsAcyclic := by
  by_contra hn
  obtain ⟨u, c, hc, hsub⟩ := lift_cycle hn
  have hall : ∀ x ∈ c.support, x ∉ D := by
    intro x hx hxd
    let p := c.rotate x hx
    have hp : p.IsCycle := hc.rotate hx
    have hnbr : ∀ i, G.Adj x (p.getVert i) → p.getVert i ∈ F \ X := by
      intro i he
      have hm : p.getVert i ∈ c.support :=
        (c.mem_support_rotate_iff x hx).mp (p.getVert_mem_support i)
      exact (mem_union.mp (hsub _ hm)).resolve_right (fun h => hd hxd h he.ne he)
    have hs := p.adj_snd hp.not_nil
    have ht := (p.adj_penultimate hp.not_nil).symm
    exact hp.snd_ne_penultimate (hl x hxd _ (hnbr 1 hs) hs _ (hnbr (p.length-1) ht) ht)
  have hin : ∀ x ∈ c.support, x ∈ (↑F : Set V) := by
    intro x hx
    exact (mem_sdiff.mp ((mem_union.mp (hsub x hx)).resolve_right (hall x hx))).1
  exact hf (c.induce _ hin) (Walk.isCycle_induce.mpr hc)

variable [Fintype V]

theorem exchange (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    (hd : G.IsIndepSet D) (hdis : Disjoint D F)
    (hl : ∀ x ∈ D, ∀ y ∈ F \ X, G.Adj x y → ∀ z ∈ F \ X, G.Adj x z → y = z) :
    D.card ≤ X.card := by
  have he := lower_f (attach_leaves hf hd hl)
  have hd' : Disjoint (F \ X) D :=
    Finset.disjoint_left.mpr fun _ hx hy => disjoint_left.mp hdis hy (mem_sdiff.mp hx).1
  rw [card_union_of_disjoint hd'] at he
  have := card_sdiff_add_card_inter F X
  have : (F ∩ X).card ≤ X.card := card_le_card inter_subset_right
  omega

variable [DecidableRel G.Adj]

theorem two_neighbors (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    {x : V} (hx : x ∉ F) : 2 ≤ (F.filter (G.Adj x)).card := by
  by_contra! hn
  have hh := card_le_one.mp (show (F.filter (G.Adj x)).card ≤ 1 by omega)
  have hd : G.IsIndepSet (↑({x} : Finset V) : Set V) := by
    intro a ha b hb h
    simp only [mem_coe, mem_singleton] at ha hb
    exact (h (ha.trans hb.symm)).elim
  have he : ({x} : Finset V).card ≤ (∅ : Finset V).card := by
    apply exchange hf hm hd (by simpa)
    intro d hd' y hy e z hz e'
    rw [mem_singleton] at hd'
    subst d
    exact hh y (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, e⟩)
      z (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, e'⟩)
  simp at he

theorem sparse_pair (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    {x y : V} (hx : x ∉ F) (hy : y ∉ F) (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (dx : (F.filter (G.Adj x)).card ≤ 2) (dy : (F.filter (G.Adj y)).card ≤ 2) :
    Disjoint (F.filter (G.Adj x)) (F.filter (G.Adj y)) := by
  apply Finset.disjoint_left.mpr
  intro w h₁ h₂
  have hd : G.IsIndepSet (↑({x, y} : Finset V) : Set V) := by
    intro a ha b hb _ e
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact e.ne rfl
    · exact hn e
    · exact hn e.symm
    · exact e.ne rfl
  have hd' : Disjoint ({x,y} : Finset V) F := by simp [hx, hy]
  have hsmall : ({x,y} : Finset V).card ≤ ({w} : Finset V).card := by
    apply exchange hf hm hd hd'
    intro d h u hu e v hv e'
    have hz : ((F.filter (G.Adj d)).erase w).card ≤ 1 := by
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · have := card_erase_add_one h₁
        omega
      · have := card_erase_add_one h₂
        omega
    have aux : ∀ t ∈ F \ {w}, G.Adj d t → t ∈ (F.filter (G.Adj d)).erase w := by
      intro t ht ht'
      obtain ⟨ht, htw⟩ := mem_sdiff.mp ht
      exact mem_erase.mpr ⟨fun h => htw (mem_singleton.mpr h), mem_filter.mpr ⟨ht, ht'⟩⟩
    exact card_le_one.mp hz u (aux u hu e) v (aux v hv e')
  simp [hne] at hsmall

theorem of_sparse_complement [Nontrivial V] (hc : G.Connected)
    (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    (hp : ∀ x, x ∉ F → (F.filter (G.Adj x)).card ≤ 2)
    (hi : G.IsIndepSet {x | x ∉ F}) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_expansion hc hf
  intro T ht
  have hn : ∀ d ∈ T, d ∉ F := fun _ h => Finset.disjoint_left.mp ht h
  let f : V → Finset V := fun d => F.filter (G.Adj d)
  have hd : (↑T : Set V).PairwiseDisjoint f := by
    intro x hx y hy hxy
    exact sparse_pair hf hm (hn _ hx) (hn _ hy) hxy
      (hi (hn _ hx) (hn _ hy) hxy) (hp x (hn _ hx)) (hp y (hn _ hy))
  have hs : T.biUnion f ⊆ F.filter fun x => ∃ d ∈ T, G.Adj d x := by
    intro x hx
    obtain ⟨d, hd', hh⟩ := mem_biUnion.mp hx
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨h₁, d, hd', h₂⟩
  apply le_trans _ (card_le_card hs)
  rw [card_biUnion hd]
  calc
    2 * T.card = ∑ _d ∈ T, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ T, (f d).card := sum_le_sum (fun d h => two_neighbors hf hm (hn _ h))

end Wall40R2
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T : Finset V}
  {r d q : V} {J K : V → Finset V}

def cap (r y : V) : ℕ := if y = r then 1 else 2

def load (D : Finset V) (J : V → Finset V) (y : V) : ℕ :=
  (D.filter fun a => y ∈ J a).card

def Legal (G : SimpleGraph V) (D F : Finset V) (r : V) (J : V → Finset V) : Prop :=
  (∀ a ∈ D, ∀ y ∈ J a, y ∈ F ∧ G.Adj a y) ∧ ∀ y ∈ F, load D J y ≤ cap r y

theorem Legal.allowed (h : Legal G D F r J) : ∀ a ∈ D, ∀ y ∈ J a, y ∈ F ∧ G.Adj a y := h.1
theorem Legal.bound (h : Legal G D F r J) : ∀ y ∈ F, load D J y ≤ cap r y := h.2

def Feasible (G : SimpleGraph V) (D F : Finset V) (r : V) (J : V → Finset V) : Prop :=
  Legal G D F r J ∧ ∀ a ∈ D, (J a).card = 2

theorem Feasible.toLegal (h : Feasible G D F r J) : Legal G D F r J := h.1
theorem Feasible.two (h : Feasible G D F r J) : ∀ a ∈ D, (J a).card = 2 := h.2
theorem Feasible.allowed (h : Feasible G D F r J) : ∀ a ∈ D, ∀ y ∈ J a, y ∈ F ∧ G.Adj a y := h.1.1
theorem Feasible.bound (h : Feasible G D F r J) : ∀ y ∈ F, load D J y ≤ cap r y := h.1.2

def Forced (G : SimpleGraph V) (D F : Finset V) (r d q : V) : Prop :=
  ∀ K, Feasible G D F r K → q ∈ K d

def Barrier (G : SimpleGraph V) (D F : Finset V) (r : V)
    (J : V → Finset V) (T : Finset V) : Prop :=
  T ⊆ F ∧ (∀ y ∈ T, load D J y = cap r y) ∧
    ∀ a ∈ D, ∀ w ∈ J a, w ∈ T → ∀ y ∈ F, G.Adj a y → y ∉ J a → y ∈ T

theorem Barrier.sub (h : Barrier G D F r J T) : T ⊆ F := h.1
theorem Barrier.full (h : Barrier G D F r J T) : ∀ y ∈ T, load D J y = cap r y := h.2.1
theorem Barrier.closed (h : Barrier G D F r J T) :
    ∀ a ∈ D, ∀ w ∈ J a, w ∈ T → ∀ y ∈ F, G.Adj a y → y ∉ J a → y ∈ T := h.2.2

theorem Barrier.union {U : Finset V} (h : Barrier G D F r J T) (h' : Barrier G D F r J U) :
    Barrier G D F r J (T ∪ U) :=
  ⟨union_subset h.sub h'.sub, fun y hy => (mem_union.mp hy).elim (h.full y) (h'.full y),
  fun a ha w hw ht y hy e hn => (mem_union.mp ht).elim
    (fun h₁ => mem_union_left _ (h.closed a ha w hw h₁ y hy e hn))
    (fun h₂ => mem_union_right _ (h'.closed a ha w hw h₂ y hy e hn))⟩

theorem empty_barrier (G : SimpleGraph V) (D F : Finset V) (r : V) (J : V → Finset V) :
    Barrier G D F r J ∅ := by simp [Barrier]

def replaceRow (K : V → Finset V) (a : V) (S : Finset V) : V → Finset V :=
  fun b => if b = a then S else K b

theorem load_mono_at {y : V} (h : ∀ a ∈ D, y ∈ K a → y ∈ J a) :
    load D K y ≤ load D J y := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1, h a (mem_filter.mp ha).1 (mem_filter.mp ha).2⟩

theorem load_change {a y : V} {S : Finset V} (ha : a ∈ D)
    (hk : y ∈ K a) (hn : y ∉ S) :
    load D (replaceRow K a S) y + 1 = load D K y := by
  have h : D.filter (fun b => y ∈ replaceRow K a S b) =
      (D.filter fun b => y ∈ K b).erase a := by
    ext b
    simp only [mem_erase, mem_filter]
    by_cases he : b = a
    · subst b; simp [replaceRow, hn]
    · simp [replaceRow, he]
  unfold load
  rw [h]
  exact card_erase_add_one (mem_filter.mpr ⟨ha, hk⟩)

theorem Legal.replace {a y : V} {S : Finset V} (h : Legal G D F r K)
    (hfull : load D K y < cap r y)
    (hs : ∀ w ∈ S, w ∈ F ∧ G.Adj a w) (hsub : S ⊆ insert y (K a)) :
    Legal G D F r (replaceRow K a S) := by
  constructor
  · intro b hb w hw
    by_cases he : b = a
    · subst b
      exact hs _ (by simpa [replaceRow] using hw)
    · exact h.allowed b hb w (by simpa [replaceRow, he] using hw)
  · intro w hw
    by_cases he : w = y
    · subst w
      have hle : (D.filter fun b => y ∈ replaceRow K a S b) ⊆
          insert a (D.filter fun b => y ∈ K b) := by
        intro b hb
        by_cases hba : b = a
        · exact mem_insert.mpr (.inl hba)
        · obtain ⟨hb, hmem⟩ := mem_filter.mp hb
          exact mem_insert_of_mem (mem_filter.mpr ⟨hb, by simpa [replaceRow, hba] using hmem⟩)
      exact (card_le_card hle).trans ((card_insert_le ..).trans hfull)
    · apply le_trans _ (h.bound w hw)
      apply load_mono_at
      intro b _ hb
      by_cases hba : b = a
      · subst b
        exact (mem_insert.mp (hsub (by simpa [replaceRow] using hb))).resolve_left he
      · simpa [replaceRow, hba] using hb

def Region (G : SimpleGraph V) (D F : Finset V) (r : V) (J : V → Finset V)
    (b : V → ℕ) (d q : V) (U : Finset V) : Prop :=
  U ⊆ F ∧ ∀ y ∈ U, ∃ K, Legal G D F r K ∧ (∀ a ∈ D, (K a).card = b a) ∧
    q ∉ K d ∧ load D K y < cap r y ∧ (∀ a ∈ D, y ∈ K a → y ∈ J a) ∧
    ∀ w ∈ F, w ∉ U → ∀ a ∈ D, (w ∈ K a ↔ w ∈ J a)

variable {b : V → ℕ} {U : Finset V}

theorem Region.grow (hu : Region G D F r J b d q U)
    {a w y : V} (ha : a ∈ D) (hw : w ∈ F) (hn : w ∉ U) (hwj : w ∈ J a)
    (hy : y ∈ U) (he : G.Adj a y) (hny : y ∉ J a) (hb : a = d → y ≠ q) :
    Region G D F r J b d q (insert w U) := by
  refine ⟨insert_subset hw hu.1, ?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz'
  · obtain ⟨K, hk, hcard, hq, hload, hold, hout⟩ := hu.2 y hy
    have hne : y ≠ z := fun e => hn (e ▸ hy)
    have hmem : z ∈ K a := (hout z hw hn a ha).mpr hwj
    have hnot : y ∉ K a := fun h => hny (hold a ha h)
    let S := insert y ((K a).erase z)
    have hleg : Legal G D F r (replaceRow K a S) := by
      apply hk.replace hload
      · intro v hv
        rcases mem_insert.mp hv with rfl | h
        · exact ⟨hu.1 hy, he⟩
        · exact hk.allowed _ ha _ (mem_erase.mp h).2
      · exact insert_subset_insert y (erase_subset ..)
    refine ⟨_, hleg, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      by_cases e : v = a
      · subst v
        simp only [replaceRow, ite_true, S]
        rw [card_insert_of_notMem (fun h => hnot (mem_erase.mp h).2),
          card_erase_add_one hmem, hcard a ha]
      · simpa [replaceRow, e] using hcard v hv
    · by_cases e : d = a
      · subst a
        simp [replaceRow, S, (hb rfl).symm, hq]
      · simpa [replaceRow, e] using hq
    · have heq := load_change (S := S) ha hmem (by simp [S, hne.symm])
      have hle := hk.bound z hw
      omega
    · intro v hv h
      apply (hout z hw hn v hv).mp
      by_cases e : v = a
      · subst v
        simp [replaceRow, S, hne.symm] at h
      · simpa [replaceRow, e] using h
    · intro v hv hn' t ht
      have hvz : v ≠ z := fun h => hn' (mem_insert.mpr (.inl h))
      have hvu : v ∉ U := fun h => hn' (mem_insert_of_mem h)
      have hvy : v ≠ y := fun h => hvu (h.symm ▸ hy)
      rw [← hout v hv hvu t ht]
      by_cases e : t = a
      · subst t; simp [replaceRow, S, hvz, hvy]
      · simp [replaceRow, e]
  · obtain ⟨K, hk, hcard, hq, hload, hold, hout⟩ := hu.2 z hz'
    exact ⟨K, hk, hcard, hq, hload, hold, fun v hv hn' =>
      hout v hv (fun h => hn' (mem_insert_of_mem h))⟩

theorem maximal_region (h₀ : Region G D F r J b d q U)
    (hban : ∀ a ∈ D, ∀ y ∈ F, G.Adj a y → y ∉ J a → a = d → y ≠ q) :
    ∃ W, U ⊆ W ∧ Region G D F r J b d q W ∧
      ∀ a ∈ D, ∀ w ∈ F, w ∈ J a → w ∉ W →
        ∀ y ∈ F, G.Adj a y → y ∉ J a → y ∉ W := by
  classical
  let C := F.powerset.filter fun W => U ⊆ W ∧ Region G D F r J b d q W
  have hc : C.Nonempty := ⟨U, mem_filter.mpr
    ⟨mem_powerset.mpr h₀.1, Subset.rfl, h₀⟩⟩
  obtain ⟨W, hw, hm⟩ := exists_max_image C card hc
  obtain ⟨-, hu, hr⟩ := mem_filter.mp hw
  refine ⟨W, hu, hr, ?_⟩
  intro a ha w hw' hwj hn y hy he hny hh
  have hg := hr.grow ha hw' hn hwj hh he hny (hban a ha y hy he hny)
  have hbad := hm (insert w W) (mem_filter.mpr ⟨mem_powerset.mpr hg.1,
    hu.trans (subset_insert ..), hg⟩)
  rw [card_insert_of_notMem hn] at hbad
  omega
end Wall40R2.Flow

namespace Wall40R2.Flow
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T : Finset V}
  {r d q : V} {J K : V → Finset V}

theorem obstruction (hj : Legal G D F r J) (hk : Legal G D F r K)
    (hsub : ∀ a ∈ D, K a ⊆ J a)
    (heq : ∀ w ∈ F, load D K w = cap r w → ∀ a ∈ D, (w ∈ K a ↔ w ∈ J a))
    (hq : q ∉ K d) (hd : d ∈ D)
    (hban : ∀ y ∈ F, G.Adj d y → y ∉ J d → y ≠ q)
    (hbad : ∀ L, Legal G D F r L → q ∉ L d →
      (∀ a ∈ D, (L a).card = if a = d then (K a).card + 1 else (K a).card) → False) :
    ∃ T, Barrier G D F r J T ∧
      (∀ y ∈ F, G.Adj d y → y ∉ J d → y ∈ T) ∧
      (∀ w ∈ T, load D K w = cap r w) := by
  let U := F.filter (fun w => load D K w < cap r w)
  have h₀ : Region G D F r J (fun a => (K a).card) d q U := by
    refine ⟨filter_subset .., ?_⟩
    intro y hy
    refine ⟨K, hk, fun _ _ => rfl, hq, (mem_filter.mp hy).2, fun a ha h => hsub a ha h, ?_⟩
    intro w hw hn
    exact heq w hw ((hk.bound w hw).eq_or_lt.resolve_right (fun h => hn (mem_filter.mpr ⟨hw,h⟩)))
  obtain ⟨W, hU, hr, hs⟩ := maximal_region h₀ (by
    rintro _ _ y hy e hn rfl
    exact hban y hy e hn)
  have hsat : ∀ w ∈ F \ W, load D K w = cap r w := by
    intro w hw
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
    exact (hk.bound w hw).eq_or_lt.resolve_right (fun h => hn (hU (mem_filter.mpr ⟨hw,h⟩)))
  refine ⟨F \ W, ⟨sdiff_subset, ?_, ?_⟩, ?_, hsat⟩
  · intro y hy
    have hl : load D K y ≤ load D J y := load_mono_at (fun a ha hh => hsub a ha hh)
    rw [hsat y hy] at hl
    exact (hj.bound y (mem_sdiff.mp hy).1).antisymm hl
  · intro a ha w hw hw' y hy e hn
    obtain ⟨hwf, hno⟩ := mem_sdiff.mp hw'
    exact mem_sdiff.mpr ⟨hy, hs a ha w hwf hw hno y hy e hn⟩
  · intro y hy e hn
    refine mem_sdiff.mpr ⟨hy, ?_⟩
    intro hyw
    obtain ⟨L, hl, hc, hq', hload, hinc, -⟩ := hr.2 y hyw
    have hnot : y ∉ L d := fun h => hn (hinc d hd h)
    have hne := hban y hy e hn
    have hleg : Legal G D F r (replaceRow L d (insert y (L d))) := by
      apply hl.replace hload _ (Subset.refl _)
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact ⟨hy, e⟩
      · exact hl.allowed _ hd z hz'
    apply hbad _ hleg (by simp [replaceRow, hne.symm, hq'])
    intro a ha
    by_cases h : a = d
    · subst a
      simpa [replaceRow, hnot] using hc d hd
    · simpa [replaceRow, h] using hc a ha

theorem forced_barrier (hj : Feasible G D F r J) (hd : d ∈ D)
    (hf : Forced G D F r d q) :
    ∃ T, Barrier G D F r J T ∧ q ∉ T ∧
      ∀ y ∈ F, G.Adj d y → y ∉ J d → y ∈ T := by
  have hy := hf J hj
  let K := replaceRow J d ((J d).erase q)
  have hsub : ∀ a ∈ D, K a ⊆ J a := by
    intro a _
    by_cases h : a = d
    · subst a; simpa [K, replaceRow] using (erase_subset q (J d))
    · simp [K, replaceRow, h]
  have hk : Legal G D F r K :=
    ⟨fun a ha w hw => hj.allowed _ ha _ (hsub a ha hw),
      fun y hy => (load_mono_at (fun a ha hh => hsub a ha hh)).trans (hj.bound y hy)⟩
  have he : load D K q + 1 = load D J q :=
    load_change (S := (J d).erase q) hd hy (by simp)
  have hfree : load D K q < cap r q := by
    have := hj.bound q (hj.allowed d hd q hy).1
    omega
  have heq : ∀ w ∈ F, load D K w = cap r w → ∀ a ∈ D, (w ∈ K a ↔ w ∈ J a) := by
    intro w hw h a ha
    have hwq : w ≠ q := by rintro rfl; omega
    by_cases h : a = d
    · subst a; simp [K, replaceRow, hwq]
    · simp [K, replaceRow, h]
  obtain ⟨T, ht, hn, hs⟩ := obstruction (d := d) (q := q) hj.toLegal hk hsub heq
    (by simp [K, replaceRow]) hd (fun _ _ _ hn h => hn (h.symm ▸ hy)) (by
      intro L hl hn heq
      apply hn
      apply hf L
      refine ⟨hl, ?_⟩
      intro a ha
      rw [heq a ha]
      by_cases e : a = d
      · subst a
        simp only [K, replaceRow, ite_true, card_erase_add_one hy, hj.two d hd]
      · simp [K, replaceRow, e, hj.two a ha])
  exact ⟨T, ht, fun h => hfree.ne (hs q h), hn⟩

end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T P Q : Finset V}
  {r d q : V} {J : V → Finset V}

def Stable (G : SimpleGraph V) (D F : Finset V) : Prop :=
  ∀ L ⊆ D, ∀ T : Finset V,
    (∀ x ∈ L, ∀ y ∈ F \ T, G.Adj x y → ∀ z ∈ F \ T, G.Adj x z → y = z) →
    L.card ≤ T.card

def touch (D : Finset V) (J : V → Finset V) (T : Finset V) : Finset V :=
  D.filter fun a => ∃ y ∈ T, y ∈ J a

theorem touch_sub : touch D J T ⊆ D := filter_subset ..

theorem mem_touch {a : V} : a ∈ touch D J T ↔ a ∈ D ∧ ∃ y ∈ T, y ∈ J a := mem_filter

theorem touch_mono (h : P ⊆ Q) : touch D J P ⊆ touch D J Q := by
  intro d hd
  obtain ⟨hd,y,hy,h⟩ := mem_touch.mp hd
  exact mem_touch.mpr ⟨hd,y,‹P ⊆ Q› hy,h⟩

theorem load_touch (hy : q ∈ T) : load (touch D J T) J q = load D J q := by
  apply le_antisymm
  · exact card_le_card (fun a h => mem_filter.mpr
      ⟨touch_sub (mem_filter.mp h).1, (mem_filter.mp h).2⟩)
  · apply card_le_card
    intro a h
    obtain ⟨ha,hq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_touch.mpr ⟨ha,q,hy,hq⟩,hq⟩

theorem count_rows (P : Finset V) (J : V → Finset V) (T : Finset V) :
    ∑ y ∈ T, load P J y = ∑ d ∈ P, (T ∩ J d).card := by
  simp only [load, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← filter_mem_eq_inter, card_filter]

theorem capacity_sum (r : V) (T : Finset V) :
    2 * T.card ≤ (∑ y ∈ T, cap r y) + 1 := by
  have he : (∑ y ∈ T, cap r y) + (∑ y ∈ T, if y = r then 1 else 0) = 2 * T.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ T, 2 := sum_congr rfl (by intro y hy; unfold cap; split <;> rfl)
      _ = _ := by simp [Nat.mul_comm]
  rw [sum_ite_eq'] at he
  split at he <;> omega

theorem sum_bound (hsize : ∀ a ∈ P, (J a).card ≤ 2) :
    ∑ a ∈ P, (T ∩ J a).card ≤ 2 * P.card := by
  calc
    _ ≤ ∑ _ ∈ P, 2 := sum_le_sum fun a ha => (card_le_card inter_subset_right).trans (hsize a ha)
    _ = _ := by simp [Nat.mul_comm]

theorem sum_lower (h : ∀ y ∈ T, cap r y ≤ load P J y) :
    2 * T.card ≤ (∑ a ∈ P, (T ∩ J a).card) + 1 := by
  rw [← count_rows]
  exact (capacity_sum r T).trans (Nat.add_le_add_right (sum_le_sum h) 1)

theorem sat_le (hs : ∀ a ∈ P, (J a).card ≤ 2)
    (hl : ∀ y ∈ T, cap r y ≤ load P J y) :
    T.card ≤ P.card := by
  have := sum_lower hl
  have := sum_bound (T := T) hs
  omega

theorem two_low {a w y z : V} (hs : (J a).card ≤ 2)
    (hw : w ∈ J a) (hy : y ∈ J a) (hz : z ∈ J a) (hn : y ≠ w) (hn' : z ≠ w) :
    y = z := by
  have h := card_erase_add_one hw
  exact card_le_one.mp (show ((J a).erase w).card ≤ 1 by omega)
    y (mem_erase.mpr ⟨hn,hy⟩) z (mem_erase.mpr ⟨hn',hz⟩)

theorem Barrier.low (ht : Barrier G D F r J T) (hs : ∀ a ∈ D, (J a).card ≤ 2)
    (hd : d ∈ touch D J T) :
    ∀ y ∈ F \ T, G.Adj d y → ∀ z ∈ F \ T, G.Adj d z → y = z := by
  obtain ⟨hd,w,hw,hwj⟩ := mem_touch.mp hd
  have aux : ∀ y ∈ F \ T, G.Adj d y → y ∈ J d ∧ y ≠ w := by
    intro y hy e
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    exact ⟨by_contra fun h => hn (ht.closed d hd w hwj hw y hy e h),
      fun h => hn (h.symm ▸ hw)⟩
  intro y hy e z hz f
  exact two_low (hs d hd) hwj (aux _ hy e).1 (aux _ hz f).1 (aux _ hy e).2 (aux _ hz f).2

theorem Barrier.balance (ht : Barrier G D F r J T) (h : Stable G D F)
    (hs : ∀ a ∈ D, (J a).card ≤ 2) : (touch D J T).card = T.card := by
  apply le_antisymm
  · exact h _ touch_sub _ fun _ hd => ht.low hs hd
  · apply sat_le (r := r) (J := J) (fun a ha => hs a (touch_sub ha))
    intro y hy
    rw [load_touch hy, ht.full y hy]

theorem Barrier.at_most_one (ht : Barrier G D F r J T) (h : Stable G D F)
    (hs : ∀ a ∈ D, (J a).card ≤ 2)
    {a b : V} (ha : a ∈ touch D J T) (hb : b ∈ touch D J T)
    (hla : (T ∩ J a).card < 2) (hlb : (T ∩ J b).card < 2) : a = b := by
  by_contra hn
  let P := touch D J T
  have h₁ : 2 * T.card ≤ (∑ d ∈ P, (T ∩ J d).card) + 1 := by
    apply sum_lower (r := r)
    intro y hy
    unfold P
    rw [load_touch hy, ht.full y hy]
  have h₂ := sum_bound (J := J) (T := T) (P := (P.erase a).erase b) (by
    intro d hd
    exact hs d (touch_sub (mem_erase.mp (mem_erase.mp hd).2).2))
  have hb' : b ∈ P.erase a := mem_erase.mpr ⟨Ne.symm hn,hb⟩
  have h₃ := sum_erase_add P (fun d => (T ∩ J d).card) ha
  have h₄ := sum_erase_add (P.erase a) (fun d => (T ∩ J d).card) hb'
  have h₅ : P.card = T.card := ht.balance h hs
  have h₆ : (P.erase a).card + 1 = P.card := card_erase_add_one ha
  have h₇ := card_erase_add_one hb'
  omega

theorem Stable.strict (h : Stable G D F) (hp : P ⊆ D) (hne : T.Nonempty)
    (hn : ∀ a ∈ P, ∀ y ∈ F, G.Adj a y → y ∈ T) :
    P.card < T.card := by
  obtain ⟨w,hw⟩ := hne
  have he := h P hp (T.erase w) (by
    intro a ha y hy ey z hz ez
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have ey' := hn a ha y hy ey
    have ez' := hn a ha z hz ez
    have hyw : y = w := Classical.byContradiction fun h => hy' (mem_erase.mpr ⟨h,ey'⟩)
    have hzw : z = w := Classical.byContradiction fun h => hz' (mem_erase.mpr ⟨h,ez'⟩)
    exact hyw.trans hzw.symm)
  have := card_erase_add_one hw
  omega
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T P Q : Finset V}
  {r d q : V} {J : V → Finset V}

theorem load_sub {P R : Finset V} (h : P ⊆ R) (J : V → Finset V) (x : V) :
    load P J x ≤ load R J x := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨h (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩

theorem no_crossing (hs : Stable G D F) (hj : Feasible G D F r J)
    (ht : Barrier G D F r J T)
    (hp : P ⊆ D) (hsub : ∀ a ∈ P, J a ⊆ Q)
    (hload : ∀ y ∈ Q, 2 ≤ load P J y) :
    ∀ a ∈ touch P J (T ∩ Q), J a ⊆ T ∩ Q := by
  let U := touch D J T
  let R := touch P J (T ∩ Q)
  have hRU : R ⊆ U := by
    intro a ha
    obtain ⟨ha,y,hy,hyj⟩ := mem_touch.mp ha
    exact mem_touch.mpr ⟨hp ha,y,(mem_inter.mp hy).1,hyj⟩
  have hUD : U ⊆ D := touch_sub
  have hRP : R ⊆ P := touch_sub
  have hlen : ∀ a ∈ D, (J a).card ≤ 2 := fun a ha => (hj.two a ha).le
  have hcount : U.card = T.card := ht.balance hs hlen
  have rest : (T \ Q).card ≤ (U \ R).card := by
    apply sat_le (r := r) (J := J) (fun a ha => hlen _ (hUD (mem_sdiff.mp ha).1))
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    rw [← ht.full y hy]
    apply card_le_card
    intro a ha
    obtain ⟨ha,hya⟩ := mem_filter.mp ha
    have hno : a ∉ R := fun h => hn (hsub a (hRP h) hya)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_touch.mpr ⟨ha,y,hy,hya⟩,hno⟩,hya⟩
  have hc : R.card ≤ (T ∩ Q).card := by
    have := card_sdiff_add_card_eq_card hRU
    have := card_sdiff_add_card_inter T Q
    omega
  have hl : 2 * (T ∩ Q).card ≤ ∑ a ∈ R, ((T ∩ Q) ∩ J a).card := by
    rw [← count_rows]
    calc
      _ = ∑ _ ∈ T ∩ Q, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro y hy
        unfold R
        rw [load_touch hy]
        exact hload _ (mem_inter.mp hy).2
  intro a ha
  by_contra hn
  have hh : ((T ∩ Q) ∩ J a).card < 2 := by
    rw [← hj.two a (hp (hRP ha))]
    exact card_lt_card ⟨inter_subset_right,fun h => hn (h.trans inter_subset_left)⟩
  have hlt : (∑ a ∈ R, ((T ∩ Q) ∩ J a).card) < ∑ _ ∈ R, 2 :=
    sum_lt_sum (fun i hi => (card_le_card inter_subset_right).trans (hlen i (hp (hRP hi))))
      ⟨a,ha,hh⟩
  have : (∑ _ ∈ R, 2) = 2 * R.card := by simp [Nat.mul_comm]
  omega

def ClosedRows (G : SimpleGraph V) (D F : Finset V) (r : V)
    (J : V → Finset V) (Q : Finset V) : Prop :=
  Q ⊆ F ∧ Q.Nonempty ∧ ∃ P ⊆ D, (∀ a ∈ P, J a ⊆ Q) ∧
    (∀ a ∈ P, ∀ y ∈ J a, Forced G D F r a y) ∧ ∀ y ∈ Q, 2 ≤ load P J y

theorem ClosedRows.inter (hs : Stable G D F) (hj : Feasible G D F r J)
    (ht : Barrier G D F r J T) (hq : ClosedRows G D F r J Q)
    (hne : (T ∩ Q).Nonempty) : ClosedRows G D F r J (T ∩ Q) := by
  obtain ⟨hq,-,P,hp,hsub,hfor,hload⟩ := hq
  refine ⟨inter_subset_right.trans hq,hne,touch P J (T ∩ Q),
    touch_sub.trans hp,no_crossing hs hj ht hp hsub hload,
    fun a ha => hfor a (touch_sub ha), ?_⟩
  intro y hy
  rw [load_touch hy]
  exact hload y (mem_inter.mp hy).2

theorem escape (hs : Stable G D F) (hj : Feasible G D F r J)
    (ht : Barrier G D F r J T) (hne : Q.Nonempty) (hd : Disjoint T Q)
    (hp : P ⊆ D) (hsub : ∀ a ∈ P, J a ⊆ Q) (hload : ∀ y ∈ Q, 2 ≤ load P J y)
    (hall : ∀ a ∈ P, ∀ y ∈ F, G.Adj a y → y ∉ J a → y ∈ T) : False := by
  have hlen : ∀ a ∈ D, (J a).card ≤ 2 := fun a ha => (hj.two a ha).le
  have hc : Q.card ≤ P.card := by
    apply sat_le (r := r) (J := J) (fun a ha => hlen a (hp ha))
    intro y hy
    exact le_trans (by unfold cap; split <;> omega) (hload y hy)
  have hdis : Disjoint (touch D J T) P := by
    apply Finset.disjoint_left.mpr
    intro a ha hap
    obtain ⟨_,w,hw,hwj⟩ := mem_touch.mp ha
    exact Finset.disjoint_left.mp hd hw (hsub a hap hwj)
  obtain ⟨q,hq⟩ := hne
  have he := hs (touch D J T ∪ P) (union_subset touch_sub hp) (T ∪ Q.erase q) (by
    intro a ha
    rcases mem_union.mp ha with ha' | ha'
    · intro y hy e z hz f
      have hle : F \ (T ∪ Q.erase q) ⊆ F \ T := by
        intro x hx
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h =>
          (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩
      exact ht.low hlen ha' y (hle hy) e z (hle hz) f
    · have aux : ∀ y ∈ F \ (T ∪ Q.erase q), G.Adj a y → y = q := by
        intro y hy e
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
        have hyy : y ∈ J a := by
          by_contra h
          exact hn (mem_union_left _ (hall a ha' y hy e h))
        by_contra h
        exact hn (mem_union_right _ (mem_erase.mpr ⟨h,hsub a ha' hyy⟩))
      exact fun y hy e z hz f => (aux y hy e).trans (aux z hz f).symm)
  rw [card_union_of_disjoint hdis, ht.balance hs hlen] at he
  have := card_union_le T (Q.erase q)
  have := card_erase_add_one hq
  omega

set_option maxHeartbeats 600000 in
theorem no_closed_rows (hs : Stable G D F) (hj : Feasible G D F r J) :
    ¬ ClosedRows G D F r J Q := by
  classical
  intro h
  let C := F.powerset.filter (ClosedRows G D F r J)
  have hc : C.Nonempty := ⟨Q, mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  obtain ⟨W, hw, hmin⟩ := exists_min_image C card hc
  have hw' := (mem_filter.mp hw).2
  have sep : ∀ T, Barrier G D F r J T → ∀ q ∈ W, q ∉ T → Disjoint T W := by
    intro T ht q hq hqn
    apply Finset.disjoint_left.mpr
    intro x hx hxw
    have hc' := ClosedRows.inter hs hj ht hw' ⟨x,mem_inter.mpr ⟨hx,hxw⟩⟩
    have hle := hmin (T ∩ W) (mem_filter.mpr ⟨mem_powerset.mpr hc'.1,hc'⟩)
    have hh := eq_of_subset_of_card_le inter_subset_right hle
    have hin : q ∈ T ∩ W := hh.symm ▸ hq
    exact hqn (mem_inter.mp hin).1
  let B := F.powerset.filter fun T => Barrier G D F r J T ∧ Disjoint T W
  have hb : B.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),empty_barrier ..,by simp⟩⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image B card hb
  obtain ⟨-, ht, hdis⟩ := mem_filter.mp ht
  obtain ⟨-,hne,P,hp,hsub,hfor,hload⟩ := hw'
  apply escape hs hj ht hne hdis hp hsub hload
  intro a ha y hy e hn
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (J a).card by rw [hj.two a (hp ha)]; decide)
  obtain ⟨U,hu,hqn,hclose⟩ := forced_barrier hj (hp ha) (hfor a ha q hq)
  have hdu := sep U hu q (hsub a ha hq) hqn
  have htu := ht.union hu
  have hm := hmax (T ∪ U) (mem_filter.mpr ⟨mem_powerset.mpr htu.sub, htu,
    Finset.disjoint_union_left.mpr ⟨hdis,hdu⟩⟩)
  exact (show T ∪ U ⊆ T from (eq_of_subset_of_card_le subset_union_left hm).ge)
    (mem_union_right _ (hclose y hy e hn))

end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T Q W : Finset V}
  {r d q : V} {J L : V → Finset V}

def Ring (D : Finset V) (J : V → Finset V) (Q : Finset V) : Prop :=
  Q.Nonempty ∧ (∀ y ∈ Q, load D J y = 2) ∧ ∀ a ∈ touch D J Q, J a ⊆ Q

def Circuit (D : Finset V) (J : V → Finset V) (Q : Finset V) : Prop :=
  Ring D J Q ∧ ∀ W ⊆ Q, Ring D J W → W = Q

def Linear (D : Finset V) (J : V → Finset V) : Prop :=
  ∀ Q, ¬ Ring D J Q

theorem load_pos {y : V} :
    0 < load D J y ↔ ∃ a ∈ D, y ∈ J a := by
  simp [load, card_pos, Finset.Nonempty]

theorem Ring.sub (hq : Ring D J Q) (hj : Feasible G D F r J) : Q ⊆ F := by
  intro y hy
  obtain ⟨a,ha,hya⟩ := load_pos.mp (show 0 < load D J y by rw [hq.2.1 _ hy]; decide)
  exact (hj.allowed a ha y hya).1

theorem Ring.balance (hq : Ring D J Q) (hj : Feasible G D F r J) :
    (touch D J Q).card = Q.card := by
  let P := touch D J Q
  have he : 2 * Q.card = 2 * P.card := by
    calc
      _ = ∑ _ ∈ Q, 2 := by simp [Nat.mul_comm]
      _ = ∑ y ∈ Q, load P J y := sum_congr rfl (by
        intro y hy
        unfold P
        rw [load_touch hy, hq.2.1 _ hy])
      _ = ∑ a ∈ P, (Q ∩ J a).card := count_rows ..
      _ = ∑ _ ∈ P, 2 := sum_congr rfl (by
        intro a ha
        rw [inter_eq_right.mpr (hq.2.2 _ ha), hj.two _ (touch_sub ha)])
      _ = _ := by simp [Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he.symm

theorem Ring.minimal (hq : Ring D J Q) : ∃ W, Circuit D J W := by
  classical
  let B := Q.powerset.filter (Ring D J)
  have hB : B.Nonempty := ⟨Q,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hq⟩⟩
  obtain ⟨W,hw,hm⟩ := exists_min_image B card hB
  obtain ⟨hw,hc⟩ := mem_filter.mp hw
  exact ⟨W,hc,fun T ht hT => eq_of_subset_of_card_le ht
    (hm T (mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (mem_powerset.mp hw)),hT⟩))⟩

theorem meet_one (hd : d ∈ touch D J T) (hj : Feasible G D F r J)
    (hn : ¬ J d ⊆ T) : (T ∩ J d).card = 1 := by
  obtain ⟨hd,y,hy,hy'⟩ := mem_touch.mp hd
  have h₁ := card_pos.mpr (show (T ∩ J d).Nonempty from ⟨y,mem_inter.mpr ⟨hy,hy'⟩⟩)
  have h₂ : (T ∩ J d).card < (J d).card :=
    card_lt_card ⟨inter_subset_right,fun h => hn (h.trans inter_subset_left)⟩
  rw [hj.two _ hd] at h₂
  omega

theorem parity (hj : Feasible G D F r J)
    (hl : ∀ y ∈ T, load D J y = 2)
    (hinside : ∀ a ∈ touch D J T, a ≠ d → J a ⊆ T) :
    ∀ a ∈ touch D J T, J a ⊆ T := by
  intro a ha
  by_cases he : a = d
  · subst a
    by_contra hn
    let R := touch D J T
    have hh : 2 * T.card = 2 * (R.erase d).card + 1 := by
      calc
        _ = ∑ _ ∈ T, 2 := by simp [Nat.mul_comm]
        _ = ∑ y ∈ T, load R J y := sum_congr rfl (by
          intro y hy
          unfold R
          rw [load_touch hy, hl _ hy])
        _ = ∑ a ∈ R, (T ∩ J a).card := count_rows ..
        _ = (∑ a ∈ R.erase d, (T ∩ J a).card) + (T ∩ J d).card :=
          (sum_erase_add R (fun a => (T ∩ J a).card) ha).symm
        _ = (∑ _ ∈ R.erase d, 2) + 1 := by
          rw [meet_one ha hj hn]
          congr 1
          apply sum_congr rfl
          intro b hb
          obtain ⟨hne,hb⟩ := mem_erase.mp hb
          rw [inter_eq_right.mpr (hinside _ hb hne), hj.two _ (touch_sub hb)]
        _ = _ := by simp [Nat.mul_comm]
    omega
  · exact hinside a ha he

theorem bridge (hj : Feasible G D F r J) (hw : Ring D J W)
    (hd : d ∈ touch D J T) (hn : ¬ J d ⊆ T)
    (ht : ∀ a ∈ touch D J T, a ≠ d → J a ⊆ T) :
    d ∉ touch D J W := by
  intro hdw
  have hdt : d ∈ touch D J (W ∩ T) := by
    obtain ⟨h,y,hy,hyj⟩ := mem_touch.mp hd
    exact mem_touch.mpr ⟨h,y,mem_inter.mpr ⟨hw.2.2 _ hdw hyj,hy⟩,hyj⟩
  have hh := parity (T := W ∩ T) (d := d) hj (fun y hy => hw.2.1 _ (mem_inter.mp hy).1)
    (fun a ha hne => subset_inter
      (hw.2.2 _ (touch_mono inter_subset_left ha))
      (ht _ (touch_mono inter_subset_right ha) hne)) d hdt
  exact hn (hh.trans inter_subset_right)

theorem split_circuit (hj : Feasible G D F r J) (hl : Feasible G D F r L)
    (hq : Circuit D J Q) (hd : d ∈ touch D J Q)
    (hkeep : ∀ a ∈ touch D J Q, a ≠ d → L a = J a)
    (hq' : ∃ x ∈ J d, x ∈ L d)
    (ht : d ∈ touch D L T) (hnot : ¬ L d ⊆ T)
    (hcross : ∀ a ∈ touch D L T, a ≠ d → L a ⊆ T)
    (hw : Ring D L W) :
    Disjoint Q W ∧ Disjoint (touch D J Q) (touch D L W) := by
  have hdw := bridge hl hw ht hnot hcross
  have hdis : Disjoint Q W := by
    apply Finset.disjoint_left.mpr
    intro x hx hxw
    have hin : ∀ a ∈ touch D J (Q ∩ W), J a ⊆ Q ∩ W := by
      apply parity (d := d) hj (fun y hy => hq.1.2.1 _ (mem_inter.mp hy).1)
      intro a ha hn
      have ha' := touch_mono inter_subset_left ha
      apply subset_inter (hq.1.2.2 _ ha')
      rw [← hkeep _ ha' hn]
      apply hw.2.2
      rw [mem_touch, hkeep _ ha' hn]
      exact mem_touch.mp (touch_mono inter_subset_right ha)
    have he := hq.2 (Q ∩ W) inter_subset_left
      ⟨⟨x,mem_inter.mpr ⟨hx,hxw⟩⟩,fun y hy => hq.1.2.1 _ (mem_inter.mp hy).1,hin⟩
    obtain ⟨z,hz,hz'⟩ := hq'
    have hwz : z ∈ W := (show Q ⊆ W from he ▸ inter_subset_right (s₁ := Q) (s₂ := W))
      (hq.1.2.2 d hd hz)
    exact hdw (mem_touch.mpr ⟨touch_sub hd,z,hwz,hz'⟩)
  refine ⟨hdis,Finset.disjoint_left.mpr ?_⟩
  intro a ha ha'
  have hne : a ≠ d := by rintro rfl; contradiction
  obtain ⟨-,y,hy,hy'⟩ := mem_touch.mp ha'
  rw [hkeep a ha hne] at hy'
  exact Finset.disjoint_left.mp hdis (hq.1.2.2 _ ha hy') hy

end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F I T Q : Finset V}
  {r d q : V} {J : V → Finset V}

theorem Feasible.restrict (hj : Feasible G D F r J) (hi : I ⊆ D) (ht : T ⊆ F)
    (he : ∀ a ∈ I, J a ⊆ T) : Feasible G I T r J := by
  refine ⟨⟨fun a ha y hy => ⟨he a ha hy,(hj.allowed a (hi ha) y hy).2⟩,?_⟩,
    fun a ha => hj.two a (hi ha)⟩
  exact fun y hy => (load_sub hi J y).trans (hj.bound _ (ht hy))

theorem Feasible.excluding (hj : Feasible G D F r J) (Q : Finset V) :
    Feasible G (D \ touch D J Q) (F \ Q) r J := by
  apply hj.restrict sdiff_subset sdiff_subset
  intro a ha z hz
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨(hj.allowed _ ha _ hz).1,fun h => hn (mem_touch.mpr ⟨ha,z,h,hz⟩)⟩

theorem vacancy (hj : Feasible G D F r J) (hd : d ∉ J d) :
    ∃ T, Barrier G D F r J T ∧
      ∀ y ∈ F, y ∉ T → ∃ K, Feasible G D F r K ∧ load D K y < cap r y := by
  let U := F.filter (fun w => load D J w < cap r w)
  have h₀ : Region G D F r J (fun _ => 2) d d U :=
    ⟨filter_subset .., fun _ hy => ⟨J,hj.toLegal,hj.two,hd,(mem_filter.mp hy).2,
      fun _ _ h => h,fun _ _ _ _ _ => Iff.rfl⟩⟩
  obtain ⟨W, hU, hr, hs⟩ := maximal_region h₀ (by
    rintro _ _ y _ e _ rfl
    exact e.ne.symm)
  refine ⟨F \ W, ⟨sdiff_subset, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
    exact (hj.bound w hw).eq_or_lt.resolve_right (fun h => hn (hU (mem_filter.mpr ⟨hw,h⟩)))
  · intro a ha w hw hw' y hy e hn
    obtain ⟨hwf, hno⟩ := mem_sdiff.mp hw'
    exact mem_sdiff.mpr ⟨hy, hs a ha w hwf hw hno y hy e hn⟩
  · intro y hy hn
    have hyw : y ∈ W := by_contra fun h => hn (mem_sdiff.mpr ⟨hy,h⟩)
    obtain ⟨K,hk,hc,_,hl,_⟩ := hr.2 y hyw
    exact ⟨K,⟨hk,hc⟩,hl⟩

theorem saturation (hj : Feasible G D F r J) (hi : I ⊆ D)
    (hy : q ∈ F) (he : load I J q = cap r q) :
    load D J q = cap r q ∧ ∀ a ∈ D, q ∈ J a → a ∈ I := by
  have hl := hj.bound q hy
  have heq : (I.filter fun a => q ∈ J a) = D.filter fun a => q ∈ J a := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨ha,hq⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hi ha,hq⟩
    · exact hl.trans he.ge
  constructor
  · unfold load at *
    rwa [← heq]
  · intro a ha hq
    exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨ha,hq⟩ :
      a ∈ I.filter fun b => q ∈ J b)).1

theorem Barrier.enlarge {W : Finset V} (hj : Feasible G D F r J)
    (ht : Barrier G D F r J T) (hi : I ⊆ touch D J T)
    (hw : Barrier G I T r J W) : Barrier G D F r J W := by
  have hf := hw.sub.trans ht.sub
  have aux := fun y hy => saturation hj (hi.trans touch_sub) (hf hy) (hw.full y hy)
  refine ⟨hf, fun y hy => (aux y hy).1, ?_⟩
  intro a ha z hz hzw y hy e hn
  exact hw.closed _ ((aux z hzw).2 a ha hz) z hz hzw y
    (ht.closed _ ha z hz (hw.sub hzw) y hy e hn) e hn

theorem open_minimal {P : Finset V} (hj : Feasible G D F r J) (hd : d ∉ J d)
    (ht : Barrier G D F r J T)
    (hmin : ∀ W ⊆ T, Barrier G D F r J W →
      (∀ a ∈ P, ∀ y ∈ T, G.Adj a y → y ∈ W) → T ⊆ W)
    (ha : q ∈ touch D J T) (hi : I ⊆ touch D J T) (hn : q ∉ I)
    (he : ∀ b ∈ I, J b ⊆ T) :
    ∃ a ∈ P, ∃ y ∈ T, G.Adj a y ∧ ∃ K, Feasible G I T r K ∧ load I K y < cap r y := by
  obtain ⟨W,hw,hfree⟩ := vacancy (hj.restrict (hi.trans touch_sub) ht.sub he) hd
  by_contra hc
  have htw := hmin W hw.sub (ht.enlarge hj hi hw) (by
    intro a hap y hyt e
    by_contra hy
    exact hc ⟨a,hap,y,hyt,e,hfree y hyt hy⟩)
  obtain ⟨hq,y,hy,hyj⟩ := mem_touch.mp ha
  exact hn ((saturation hj (hi.trans touch_sub) (ht.sub hy) (hw.full y (htw hy))).2 q hq hyj)
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T Q : Finset V}
  {r d q : V} {J : V → Finset V}

theorem Barrier.port (hs : Stable G D F) (hj : Feasible G D F r J)
    (ht : Barrier G D F r J T) (hne : T.Nonempty) :
    ∃ a ∈ touch D J T, (¬ J a ⊆ T) ∧ (∀ q ∈ T, G.Adj a q) ∧
      ∀ b ∈ touch D J T, b ≠ a → ∀ y ∈ F, G.Adj b y → y ∈ T := by
  let P := touch D J T
  have hlen : ∀ b ∈ D, (J b).card ≤ 2 := fun b hb => (hj.two b hb).le
  have hbal : P.card = T.card := ht.balance hs hlen
  have aux : ∀ a ∈ P, ∀ y ∈ F, G.Adj a y → y ∉ T → y ∈ J a := by
    intro a ha y hy e hn
    obtain ⟨ha,z,hz,hzj⟩ := mem_touch.mp ha
    exact by_contra fun h => hn (ht.closed a ha z hzj hz y hy e h)
  have hex : ∃ a ∈ P, ¬ J a ⊆ T := by
    by_contra! h
    apply hbal.not_lt
    exact hs.strict touch_sub hne fun a ha y hy e =>
      by_contra fun hn => hn (h a ha (aux a ha y hy e hn))
  obtain ⟨a,ha,hout⟩ := hex
  have hr : ∀ b ∈ P, b ≠ a → ∀ y ∈ F, G.Adj b y → y ∈ T := by
    intro b hb hne y hy e
    by_contra hn
    have hno : ¬ J b ⊆ T := fun h => hn (h (aux b hb y hy e hn))
    exact hne (ht.at_most_one hs hlen hb ha (by rw [meet_one hb hj hno]; decide)
      (by rw [meet_one ha hj hout]; decide))
  refine ⟨a,ha,hout,?_,hr⟩
  intro q hq
  by_contra he
  have hc := hs P touch_sub (T.erase q) (by
    intro b hb
    by_cases h : b = a
    · subst b
      have aux' : ∀ y ∈ F \ T.erase q, G.Adj a y → y ∈ F \ T := by
        intro y hy e
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨hy,fun h => hn (mem_erase.mpr ⟨by rintro rfl; contradiction,h⟩)⟩
      exact fun y hy e z hz f => ht.low hlen ha y (aux' y hy e) e z (aux' z hz f) f
    · have aux' : ∀ y ∈ F \ T.erase q, G.Adj b y → y = q := by
        intro y hy e
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
        exact by_contra fun h' => hn (mem_erase.mpr ⟨h',hr b hb h y hy e⟩)
      exact fun y hy e z hz f => (aux' y hy e).trans (aux' z hz f).symm)
  have := card_erase_add_one hq
  omega

theorem Ring.join (hj : Feasible G D F r J) (hq : Ring D J Q)
    (ht : Barrier G (D \ touch D J Q) (F \ Q) r J T)
    (he : ∀ a ∈ touch D J Q, ∀ y ∈ F \ Q, G.Adj a y → y ∈ T) :
    Barrier G D F r J (Q ∪ T) := by
  have hf : T ⊆ F := ht.sub.trans sdiff_subset
  refine ⟨union_subset (hq.sub hj) hf,?_,?_⟩
  · intro y hy
    rcases mem_union.mp hy with h | h
    · have hl := hj.bound y (hq.sub hj h)
      rw [hq.2.1 _ h] at hl ⊢
      apply le_antisymm hl
      unfold cap
      split <;> omega
    · exact (saturation hj sdiff_subset (hf h) (ht.full y h)).1
  · intro a ha z hz hzt y hy e hn
    by_cases h : y ∈ Q
    · exact mem_union_left _ h
    apply mem_union_right
    by_cases hp : a ∈ touch D J Q
    · exact he _ hp y (mem_sdiff.mpr ⟨hy,h⟩) e
    · have hno : z ∉ Q := fun hh => hp (mem_touch.mpr ⟨ha,z,hh,hz⟩)
      exact ht.closed _ (mem_sdiff.mpr ⟨ha,hp⟩) z hz ((mem_union.mp hzt).resolve_left hno)
        y (mem_sdiff.mpr ⟨hy,h⟩) e hn

theorem Ring.port (hs : Stable G D F) (hj : Feasible G D F r J) (hq : Ring D J Q)
    (ht : Barrier G (D \ touch D J Q) (F \ Q) r J T)
    (he : ∀ a ∈ touch D J Q, ∀ y ∈ F \ Q, G.Adj a y → y ∈ T) :
    ∃ a ∈ touch (D \ touch D J Q) J T, (¬ J a ⊆ T) ∧ (∀ q ∈ Q, G.Adj a q) ∧
      ∀ b ∈ (touch (D \ touch D J Q) J T).erase a, J b ⊆ T := by
  have hu := hq.join hj ht he
  obtain ⟨a,ha,hout,hadj,hr⟩ := hu.port hs hj (hq.1.mono subset_union_left)
  have hn : a ∉ touch D J Q := fun h => hout ((hq.2.2 _ h).trans subset_union_left)
  obtain ⟨ha,y,hy,hyj⟩ := mem_touch.mp ha
  have hyq : y ∉ Q := fun h => hn (mem_touch.mpr ⟨ha,y,h,hyj⟩)
  refine ⟨a,mem_touch.mpr ⟨mem_sdiff.mpr ⟨ha,hn⟩,y,(mem_union.mp hy).resolve_left hyq,hyj⟩,
    fun h => hout (h.trans subset_union_right), fun q hq => hadj q (mem_union_left _ hq),?_⟩
  intro b hb z hz
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  obtain ⟨hb,w,hw,hwj⟩ := mem_touch.mp hb
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
  have hbt : b ∈ touch D J (Q ∪ T) := mem_touch.mpr
    ⟨hb,w,mem_union_right _ hw,hwj⟩
  obtain ⟨hf,e⟩ := hj.allowed b hb z hz
  exact (mem_union.mp (hr b hbt hne z hf e)).resolve_left
    (fun h => hn (mem_touch.mpr ⟨hb,z,h,hz⟩))

end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F I T Q : Finset V}
  {r d q y : V} {J K M : V → Finset V}

theorem load_gain (D : Finset V) (K : V → Finset V) (a y : V) (S : Finset V) :
    load D (replaceRow K a S) y ≤ load D K y + 1 := by
  have hle : (D.filter fun b => y ∈ replaceRow K a S b) ⊆
      insert a (D.filter fun b => y ∈ K b) := by
    intro b hb
    by_cases hba : b = a
    · exact mem_insert.mpr (.inl hba)
    · obtain ⟨hb, hmem⟩ := mem_filter.mp hb
      exact mem_insert_of_mem (mem_filter.mpr ⟨hb, by simpa [replaceRow, hba] using hmem⟩)
  exact (card_le_card hle).trans (card_insert_le ..)

def Loose (G : SimpleGraph V) (D F : Finset V) (r q : V) (M : V → Finset V) : Prop :=
  (∀ a ∈ D, ∀ y ∈ M a, y ∈ F ∧ G.Adj a y) ∧ (∀ a ∈ D, (M a).card = 2) ∧
    ∀ y ∈ F, load D M y ≤ cap r y + if y = q then 1 else 0

theorem Feasible.loose (hj : Feasible G D F r J) (q : V) : Loose G D F r q J :=
  ⟨hj.allowed,hj.two,fun y hy => (hj.bound y hy).trans (Nat.le_add_right ..)⟩

theorem Loose.move (hm : Loose G D F r q M) (hd : d ∈ D) (hqd : q ∈ M d)
    (hy : y ∈ F) (he : G.Adj d y) (hn : y ∉ M d) (hfree : load D M y < cap r y) :
    Feasible G D F r (replaceRow M d (insert y ((M d).erase q))) := by
  let S := insert y ((M d).erase q)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha z hz
    by_cases h : a = d
    · subst a
      simp only [replaceRow, ite_true, mem_insert, mem_erase] at hz
      rcases hz with rfl | h
      · exact ⟨hy,he⟩
      · exact hm.1 _ hd _ h.2
    · exact hm.1 _ ha _ (by simpa [replaceRow,h] using hz)
  · intro z hz
    by_cases h : z = y
    · subst z
      exact (load_gain D M d y S).trans hfree
    have hb := hm.2.2 z hz
    by_cases h' : z = q
    · subst z
      rw [if_pos rfl] at hb
      exact Nat.le_of_add_le_add_right ((load_change (S := S) hd hqd (by simp [S,h])).le.trans hb)
    · rw [if_neg h', Nat.add_zero] at hb
      apply le_trans _ hb
      apply load_mono_at
      intro a _ ha
      by_cases h'' : a = d
      · subst a
        simp [replaceRow,h,h'] at ha
        exact ha
      · simpa [replaceRow,h''] using ha
  · intro a ha
    by_cases h : a = d
    · subst a
      simp only [replaceRow,ite_true]
      rw [card_insert_of_notMem (fun h => hn (mem_erase.mp h).2),
        card_erase_add_one hqd,hm.2.1 _ hd]
    · simpa [replaceRow,h] using hm.2.1 _ ha

theorem splice (hm : Loose G D F r q M)
    (hk : Feasible G I T r K) (ht : T ⊆ F)
    (ho : ∀ a ∈ D, a ∉ I → ∀ z ∈ M a, z ∉ T) :
    Loose G D F r q (fun a => if a ∈ I then K a else M a) ∧
      ∀ y ∈ T, load D (fun a => if a ∈ I then K a else M a) y ≤ load I K y := by
  let N := fun a => if a ∈ I then K a else M a
  have hl : ∀ y ∈ T, load D N y ≤ load I K y := by
    intro y hy
    apply card_le_card
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    by_cases h : a ∈ I
    · exact mem_filter.mpr ⟨h,by simpa [N,h] using ha'⟩
    · exact (ho _ ha h y (by simpa [N,h] using ha') hy).elim
  refine ⟨⟨?_,?_,?_⟩,hl⟩
  · intro a ha z hz
    by_cases h : a ∈ I
    · obtain ⟨hzt,e⟩ := hk.allowed a h z (by simpa [h] using hz)
      exact ⟨ht hzt,e⟩
    · exact hm.1 a ha z (by simpa [h] using hz)
  · intro a ha
    dsimp only
    split
    · exact hk.two a ‹_›
    · exact hm.2.1 a ha
  · intro z hz
    by_cases h : z ∈ T
    · exact ((hl z h).trans (hk.bound z h)).trans (Nat.le_add_right ..)
    apply le_trans _ (hm.2.2 z hz)
    apply load_mono_at
    intro a _ ha
    by_cases h' : a ∈ I
    · exact (h (hk.allowed _ h' z (by simpa [h'] using ha)).1).elim
    · simpa [h'] using ha

def Shift (G : SimpleGraph V) (D F : Finset V) (r : V) (J : V → Finset V)
    (Q : Finset V) : Prop :=
  ∃ L, Feasible G D F r L ∧
    ∀ W, Ring D L W → Disjoint Q W ∧ Disjoint (touch D J Q) (touch D L W)

theorem shift_of_splice (hj : Feasible G D F r J) (hc : Circuit D J Q)
    (hd : d ∈ touch D J Q) (hqd : q ∈ J d)
    (hk : Feasible G I T r K) (ht : T ⊆ F \ Q) (hy : y ∈ T)
    (he : G.Adj d y) (hfree : load I K y < cap r y)
    (hm : Loose G D F r q M)
    (hp : ∀ a ∈ touch D J Q, a ∉ I ∧ M a = J a)
    (ho : ∀ a ∈ D, a ∉ I → ∀ z ∈ M a, z ∉ T) : Shift G D F r J Q := by
  let N := fun a => if a ∈ I then K a else M a
  have hn : ∀ a ∈ touch D J Q, N a = J a := by
    intro a ha
    simp only [N, if_neg (hp a ha).1, (hp a ha).2]
  obtain ⟨hm',hl⟩ := splice hm hk (ht.trans sdiff_subset) ho
  have hnot : y ∉ N d := by
    rw [hn d hd]
    exact fun h => (mem_sdiff.mp (ht hy)).2 (hc.1.2.2 _ hd h)
  let L := replaceRow N d (insert y ((N d).erase q))
  have hq : q ∈ N d := by rwa [hn d hd]
  have hL : Feasible G D F r L :=
    hm'.move (touch_sub hd) hq (mem_sdiff.mp (ht hy)).1 he hnot ((hl y hy).trans_lt hfree)
  have htwo := hj.two d (touch_sub hd)
  rw [← hn d hd] at htwo
  have hcard := card_erase_add_one hq
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((N d).erase q).card by omega)
  have hxj := (mem_erase.mp hx).2
  rw [hn d hd] at hxj
  have hxl : x ∈ L d := by simp only [L,replaceRow,ite_true]; exact mem_insert_of_mem hx
  refine ⟨L,hL,fun W hw => split_circuit (T := T) hj hL hc hd ?_ ⟨x,hxj,hxl⟩ ?_ ?_ ?_ hw⟩
  · intro a ha h
    simp only [L,replaceRow,if_neg h,hn a ha]
  · exact mem_touch.mpr ⟨touch_sub hd,y,hy,by simp [L,replaceRow]⟩
  · exact fun h => (mem_sdiff.mp (ht (h hxl))).2 (hc.1.2.2 _ hd hxj)
  · intro a ha h
    obtain ⟨ha,z,hz,hz'⟩ := mem_touch.mp ha
    by_cases hi : a ∈ I
    · simp only [L,replaceRow,if_neg h,N,if_pos hi]
      exact fun w hw => (hk.allowed a hi w hw).1
    · exact (ho a ha hi z (by simpa [L,replaceRow,h,N,hi] using hz') hz).elim
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F I T Q P : Finset V}
  {r d q y : V} {J K : V → Finset V}

theorem loose_step (hj : Feasible G D F r J) (hd : d ∈ D)
    (hqd : q ∉ J d) (hq : q ∈ F) (e : G.Adj d q) (hy : y ∈ J d) :
    Loose G D F r q (replaceRow J d (insert q ((J d).erase y))) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha z hz
    by_cases h : a = d
    · subst a
      simp only [replaceRow,ite_true,mem_insert,mem_erase] at hz
      rcases hz with rfl | h
      · exact ⟨hq,e⟩
      · exact hj.allowed _ hd _ h.2
    · exact hj.allowed _ ha _ (by simpa [replaceRow,h] using hz)
  · intro a ha
    by_cases h : a = d
    · subst a
      simp only [replaceRow,ite_true]
      rw [card_insert_of_notMem (fun h => hqd (mem_erase.mp h).2),card_erase_add_one hy,hj.two _ hd]
    · simpa [replaceRow,h] using hj.two _ ha
  · intro z hz
    by_cases h : z = q
    · rw [if_pos h]
      exact (load_gain ..).trans (Nat.add_le_add_right (hj.bound z hz) _)
    · rw [if_neg h, Nat.add_zero]
      apply le_trans _ (hj.bound z hz)
      apply load_mono_at
      intro a _ ha
      by_cases h' : a = d
      · subst a
        simp [replaceRow,h] at ha
        exact ha.2
      · simpa [replaceRow,h'] using ha

theorem Feasible.some (hj : Feasible G D F r J) (hd : d ∈ D) : (J d).Nonempty :=
  card_pos.mp (by rw [hj.two _ hd]; decide)

theorem shift_closed (hs : Stable G D F) (hj : Feasible G D F r J)
    (hc : Circuit D J Q) (hdd : y ∉ J y)
    (ht : Barrier G (D \ touch D J Q) (F \ Q) r J T)
    (he : ∀ a ∈ touch D J Q, ∀ z ∈ F \ Q, G.Adj a z → z ∈ T)
    (hmin : ∀ W ⊆ T, Barrier G (D \ touch D J Q) (F \ Q) r J W →
      (∀ a ∈ touch D J Q, ∀ z ∈ T, G.Adj a z → z ∈ W) → T ⊆ W) :
    Shift G D F r J Q := by
  let P := touch D J Q
  let B := D \ P
  let X := touch B J T
  obtain ⟨a,ha,hout,hadj,hi⟩ := hc.1.port hs hj ht he
  obtain ⟨d,hd,z,hz,e,K,hk,hl⟩ := open_minimal (hj.excluding Q) hdd ht hmin ha
    (erase_subset a X) (notMem_erase a X) hi
  obtain ⟨q,hq⟩ := hj.some (touch_sub hd)
  have hqQ := hc.1.2.2 _ hd hq
  obtain ⟨hab,t,ht',htj⟩ := mem_touch.mp ha
  obtain ⟨had,han⟩ := mem_sdiff.mp hab
  have hn : q ∉ J a := fun h => han (mem_touch.mpr ⟨had,q,hqQ,h⟩)
  have hm := loose_step hj had hn (hc.1.sub hj hqQ) (hadj q hqQ) htj
  apply shift_of_splice hj hc hd hq hk ht.sub hz e hl hm
  · intro b hb
    have hne : b ≠ a := by rintro rfl; contradiction
    exact ⟨fun h => (mem_sdiff.mp (touch_sub (mem_erase.mp h).2)).2 hb, by simp [replaceRow,hne]⟩
  · intro b hb hni w hw hw'
    by_cases h : b = a
    · subst b
      have hwq : w ≠ q := fun h => (mem_sdiff.mp (ht.sub hw')).2 (h.symm ▸ hqQ)
      simp only [replaceRow,ite_true,mem_insert,mem_erase] at hw
      have hh := hw.resolve_left hwq
      apply hout
      intro v hv
      by_cases h : v = t
      · exact h.symm ▸ ht'
      · have heq := two_low (hj.two _ had).le htj hv hh.2 h hh.1
        exact heq.symm ▸ hw'
    · have hwj : w ∈ J b := by simpa [replaceRow,h] using hw
      apply hni
      apply mem_erase.mpr
      have hp : b ∉ P := fun h => (mem_sdiff.mp (ht.sub hw')).2 (hc.1.2.2 _ h hwj)
      exact ⟨h,mem_touch.mpr ⟨mem_sdiff.mpr ⟨hb,hp⟩,w,hw',hwj⟩⟩

theorem cycle_shift (hs : Stable G D F) (hj : Feasible G D F r J) (hc : Circuit D J Q) :
    ∃ L, Feasible G D F r L ∧
      ∀ W, Ring D L W → Disjoint Q W ∧ Disjoint (touch D J Q) (touch D L W) := by
  classical
  let P := touch D J Q
  let B := D \ P
  let Y := F \ Q
  obtain ⟨z,hz⟩ := hc.1.1
  obtain ⟨a,ha,_⟩ := load_pos.mp (show 0 < load D J z by rw [hc.1.2.1 _ hz]; decide)
  have hdd : a ∉ J a := fun h => (hj.allowed _ ha _ h).2.ne rfl
  obtain ⟨T,ht,hfree⟩ := vacancy (hj.excluding Q) hdd
  by_cases he : ∀ d ∈ P, ∀ y ∈ Y, G.Adj d y → y ∈ T
  · let C := Y.powerset.filter (fun W => Barrier G B Y r J W ∧
        ∀ d ∈ P, ∀ y ∈ Y, G.Adj d y → y ∈ W)
    have hne : C.Nonempty := ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht.sub,ht,he⟩⟩
    obtain ⟨W,hw,hmin⟩ := exists_min_image C card hne
    obtain ⟨-,hb,he'⟩ := mem_filter.mp hw
    apply shift_closed hs hj hc hdd hb he'
    intro U hu hbu hadj
    have hmin' := hmin U (mem_filter.mpr ⟨mem_powerset.mpr hbu.sub,hbu,
      fun b hbp y hy e => hadj _ hbp y (he' b hbp y hy e) e⟩)
    exact (eq_of_subset_of_card_le hu hmin').ge
  · push Not at he
    obtain ⟨d,hd,y,hy,e,hn⟩ := he
    obtain ⟨K,hk,hload⟩ := hfree y hy hn
    obtain ⟨q,hq⟩ := hj.some (touch_sub hd)
    apply shift_of_splice hj hc hd hq hk Subset.rfl hy e hload (hj.loose q)
    · exact fun _ hp => ⟨fun h => (mem_sdiff.mp h).2 hp,rfl⟩
    · intro b hb hn x hx hx'
      have hp : b ∈ P := by_contra fun h => hn (mem_sdiff.mpr ⟨hb,h⟩)
      exact (mem_sdiff.mp hx').2 (hc.1.2.2 _ hp hx)

end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T : Finset V}
  {r d : V} {J : V → Finset V}

theorem not_blocked (hs : Stable G D F) (hsz : ∀ a ∈ D, (J a).card ≤ 2)
    (hd : d ∈ D) (hdef : (J d).card < 2) (ht : Barrier G D F r J T)
    (hcl : ∀ y ∈ F, G.Adj d y → y ∉ J d → y ∈ T) : False := by
  let P := touch D J T
  have hp : P ⊆ D := touch_sub
  have heq : P.card = T.card := ht.balance hs hsz
  have hdp : d ∈ P := by
    have hle := hs (insert d P) (insert_subset hd hp) T (by
      intro a ha
      rcases mem_insert.mp ha with rfl | h
      · have aux : ∀ y ∈ F \ T, G.Adj a y → y ∈ J a := by
          intro y hy e
          by_contra hn
          exact (mem_sdiff.mp hy).2 (hcl y (mem_sdiff.mp hy).1 e hn)
        exact fun y hy e z hz f => card_le_one.mp (by omega : (J a).card ≤ 1)
          y (aux y hy e) z (aux z hz f)
      · exact ht.low hsz h)
    by_contra h
    rw [card_insert_of_notMem h] at hle
    omega
  have hlo : (T ∩ J d).card < 2 := (card_le_card inter_subset_right).trans_lt hdef
  have htne : T.Nonempty := by
    obtain ⟨-,w,hw,-⟩ := mem_touch.mp hdp
    exact ⟨w,hw⟩
  apply heq.not_lt
  apply hs.strict hp htne
  intro a ha y hy e
  by_contra hn
  have hyj : y ∈ J a := by
    obtain ⟨ha,w,hw,hwj⟩ := mem_touch.mp ha
    exact Classical.byContradiction fun h => hn (ht.closed a ha w hwj hw y hy e h)
  have hlt : (T ∩ J a).card < 2 := by
    have hlt : T ∩ J a ⊂ J a :=
      ⟨inter_subset_right, fun h => hn (mem_inter.mp (h hyj)).1⟩
    exact (card_lt_card hlt).trans_le (hsz _ (hp ha))
  have h := ht.at_most_one hs hsz ha hdp hlt hlo
  subst a
  obtain ⟨-,w,hw,hwj⟩ := mem_touch.mp hdp
  exact hn ((card_le_one.mp (show (J d).card ≤ 1 by omega) y hyj w hwj).symm ▸ hw)

variable [Fintype V]

theorem exists_feasible (hs : Stable G D F) (r : V) :
    ∃ J, Feasible G D F r J := by
  classical
  let C := (univ : Finset (V → Finset V)).filter
    fun J => Legal G D F r J ∧ ∀ a ∈ D, (J a).card ≤ 2
  have hC : C.Nonempty := by
    refine ⟨fun _ => ∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [Legal, load]
  obtain ⟨J, hj, hmax⟩ := exists_max_image C (fun K => ∑ a ∈ D, (K a).card) hC
  obtain ⟨-, hlegal, hsz⟩ := mem_filter.mp hj
  refine ⟨J,hlegal,?_⟩
  intro d hd
  apply (hsz d hd).eq_of_not_lt
  intro hdef
  have hban : d ∉ J d := fun h => (hlegal.allowed d hd d h).2.ne rfl
  obtain ⟨T,ht,hcl,-⟩ := obstruction (q := d) (d := d) hlegal hlegal (fun _ _ => Subset.rfl)
    (fun _ _ _ _ _ => Iff.rfl) hban hd (fun _ _ h _ => h.ne.symm) (by
      intro K hk _ heq
      have hsz' : ∀ a ∈ D, (K a).card ≤ 2 := by
        intro a ha
        rw [heq a ha]
        split
        · subst a; omega
        · exact hsz a ha
      have hle := hmax K (mem_filter.mpr ⟨mem_univ _, hk, hsz'⟩)
      apply hle.not_gt
      apply sum_lt_sum
      · intro a ha
        rw [heq a ha]
        split <;> omega
      · exact ⟨d,hd,by simp [heq d hd]⟩)
  exact not_blocked hs hsz hd hdef ht hcl
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F Q S : Finset V}
  {r : V} {J : V → Finset V}

theorem min_two (hne : S.Nonempty)
    (hd : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ y ≠ z) :
    ¬ (G.induce S).IsAcyclic := by
  classical
  let H := G.induce (↑S : Set V)
  obtain ⟨x,hx⟩ := hne
  let _ : Nonempty (↑S : Set V) := ⟨⟨x,hx⟩⟩
  intro ha
  have he : H.edgeSet.ncard + 1 ≤ Nat.card (↑S : Set V) := ha.ncard_edgeSet_add_one_le_card
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
  have hl : 2 * Fintype.card (↑S : Set V) ≤ 2 * H.edgeFinset.card := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    calc
      _ = ∑ _ : (↑S : Set V), 2 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        obtain ⟨y,hy,z,hz,ey,ez,hn⟩ := hd a a.property
        rw [← H.card_neighborFinset_eq_degree]
        exact one_lt_card.mpr ⟨⟨y,hy⟩,(H.mem_neighborFinset ..).mpr ey,
          ⟨z,hz⟩,(H.mem_neighborFinset ..).mpr ez,fun h => hn (congrArg Subtype.val h)⟩
  rw [edgeFinset_card] at hl
  omega

theorem Ring.cyclic (hj : Feasible G D F r J) (hq : Ring D J Q) :
    ¬ (G.induce (↑(touch D J Q ∪ Q) : Set V)).IsAcyclic := by
  apply min_two (hq.1.mono subset_union_right)
  intro a ha
  rcases mem_union.mp ha with h | h
  · obtain ⟨y,hy,z,hz,hn⟩ := one_lt_card.mp (show 1 < (J a).card by
      rw [hj.two _ (touch_sub h)]; decide)
    exact ⟨y,mem_union_right _ (hq.2.2 _ h hy),z,mem_union_right _ (hq.2.2 _ h hz),
      (hj.allowed _ (touch_sub h) y hy).2,(hj.allowed _ (touch_sub h) z hz).2,hn⟩
  · obtain ⟨y,hy,z,hz,hn⟩ := one_lt_card.mp (show 1 < load D J a by
      rw [hq.2.1 _ h]; decide)
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact ⟨y,mem_union_left _ (mem_touch.mpr ⟨hy,a,h,hy'⟩),
      z,mem_union_left _ (mem_touch.mpr ⟨hz,a,h,hz'⟩),
      (hj.allowed _ hy _ hy').2.symm,(hj.allowed _ hz _ hz').2.symm,hn⟩

theorem Ring.avoid (hj : Feasible G D F r J) (hq : Ring D J Q) : Q ⊆ F.erase r := by
  intro x hx
  refine mem_erase.mpr ⟨?_,hq.sub hj hx⟩
  rintro rfl
  have := hj.bound _ (hq.sub hj hx)
  simp [hq.2.1 _ hx,cap] at this

theorem Ring.large (hj : Feasible G D F r J) (hq : Ring D J Q) :
    2 ≤ (touch D J Q).card := by
  obtain ⟨x,hx⟩ := hq.1
  rw [← hq.2.1 x hx, ← load_touch hx]
  exact card_filter_le ..

def DoubleCycle (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧
    ¬ (G.induce X).IsAcyclic ∧ ¬ (G.induce Y).IsAcyclic

theorem linear_or_double [Fintype V] (hs : Stable G D F) (hd : Disjoint D F) (r : V) :
    (∃ J, Feasible G D F r J ∧ Linear D J) ∨
      (4 ≤ D.card ∧ G.girth ≤ D.card ∧ DoubleCycle G (D ∪ F.erase r)) := by
  obtain ⟨J,hj⟩ := exists_feasible hs r
  by_cases h : Linear D J
  · exact .inl ⟨_,hj,h⟩
  unfold Linear at h
  push Not at h
  obtain ⟨_,h⟩ := h
  obtain ⟨Q,hc⟩ := h.minimal
  obtain ⟨L,hl,hdis⟩ := cycle_shift hs hj hc
  by_cases h : Linear D L
  · exact .inl ⟨_,hl,h⟩
  unfold Linear at h
  push Not at h
  obtain ⟨W,hw⟩ := h
  obtain ⟨hqw,hp⟩ := hdis W hw
  have hsum := card_le_card (union_subset (touch_sub (J := J) (T := Q))
    (touch_sub (J := L) (T := W)) : touch D J Q ∪ touch D L W ⊆ D)
  rw [card_union_of_disjoint hp] at hsum
  have hq := hc.1
  have aux : ∀ {K : V → Finset V} {U : Finset V},
      Feasible G D F r K → Ring D K U → G.girth ≤ 2 * (touch D K U).card := by
    intro K U hk hu
    obtain ⟨a,p,hp,hsub⟩ := lift_cycle (hu.cyclic hk)
    have hlen : p.length ≤ (touch D K U ∪ U).card := by
      rw [← card_range p.length]
      apply card_le_card_of_injOn p.getVert
      · exact fun i _ => hsub _ (p.getVert_mem_support i)
      · intro i hi j hj heq
        exact hp.getVert_injOn' (x₁ := i) (x₂ := j)
          (by have := mem_range.mp hi; change i ≤ _; omega) (by have := mem_range.mp hj; change j ≤ _; omega) heq
    have := card_union_le (touch D K U) U
    have := hu.balance hk
    have := hp.girth_le_length
    omega
  right
  refine ⟨by have := hq.large hj; have := hw.large hl; omega,
    by have := aux hj hq; have := aux hl hw; omega,
    touch D J Q ∪ Q,union_subset_union touch_sub (hq.avoid hj),touch D L W ∪ W,union_subset_union touch_sub (hw.avoid hl),
    ?_,hq.cyclic hj,hw.cyclic hl⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hp,hd.mono touch_sub (hw.sub hl)⟩,
    disjoint_union_right.mpr ⟨hd.symm.mono (hq.sub hj) touch_sub,hqw⟩⟩
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F T : Finset V}
  {r d q : V} {J : V → Finset V}

def forcedGraph (G : SimpleGraph V) (D F : Finset V) (r : V) : SimpleGraph V where
  Adj x y := (x ∈ D ∧ y ∈ F ∧ x ≠ y ∧ Forced G D F r x y) ∨
    (y ∈ D ∧ x ∈ F ∧ y ≠ x ∧ Forced G D F r y x)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.2.1 rfl) (fun h => h.2.2.1 rfl)⟩

theorem row_adj (hd : Disjoint D F) (hx : d ∈ D)
    (e : (forcedGraph G D F r).Adj d q) :
    q ∈ F ∧ Forced G D F r d q :=
  e.elim (fun h => ⟨h.2.1,h.2.2.2⟩) (fun h => (Finset.disjoint_left.mp hd hx h.2.1).elim)

theorem col_adj (hd : Disjoint D F) (hy : q ∈ F)
    (e : (forcedGraph G D F r).Adj q d) :
    d ∈ D ∧ Forced G D F r d q :=
  e.elim (fun h => (Finset.disjoint_left.mp hd h.1 hy).elim) (fun h => ⟨h.1,h.2.2.2⟩)

theorem neighbors_on_cycle {H : SimpleGraph V} {u x : V} {c : H.Walk u u}
    (hc : c.IsCycle) (hx : x ∈ c.support.toFinset) :
    ∃ a ∈ c.support.toFinset, ∃ b ∈ c.support.toFinset, H.Adj x a ∧ H.Adj x b ∧ a ≠ b := by
  let p := c.rotate x (List.mem_toFinset.mp hx)
  have hp : p.IsCycle := hc.rotate _
  have hm : ∀ i, p.getVert i ∈ c.support.toFinset := fun i => List.mem_toFinset.mpr
    ((c.mem_support_rotate_iff x _).mp (p.getVert_mem_support i))
  exact ⟨_,hm 1,_,hm (p.length-1),p.adj_snd hp.not_nil,
    (p.adj_penultimate hp.not_nil).symm,hp.snd_ne_penultimate⟩

theorem forced_acyclic (hs : Stable G D F) (hd : Disjoint D F) (hj : Feasible G D F r J) :
    (forcedGraph G D F r).IsAcyclic := by
  intro u c hc
  let P := c.support.toFinset ∩ D
  let Q := c.support.toFinset ∩ F
  have hu : u ∈ c.support.toFinset := List.mem_toFinset.mpr c.start_mem_support
  have hne : Q.Nonempty := by
    obtain ⟨a,ha,b,hb,e,-⟩ := neighbors_on_cycle hc hu
    exact e.elim (fun h => ⟨a,mem_inter.mpr ⟨ha,h.2.1⟩⟩) (fun h => ⟨u,mem_inter.mpr ⟨hu,h.2.1⟩⟩)
  have row : ∀ a ∈ P, ∀ y ∈ J a, y ∈ Q ∧ Forced G D F r a y := by
    intro a ha
    obtain ⟨hat,had⟩ := mem_inter.mp ha
    obtain ⟨x,hx,y,hy,ex,ey,hn⟩ := neighbors_on_cycle hc hat
    obtain ⟨hx',hf⟩ := row_adj hd had ex
    obtain ⟨hy',hf'⟩ := row_adj hd had ey
    have heq : ({x,y} : Finset V) = J a := by
      refine eq_of_subset_of_card_le (insert_subset (hf J hj)
        (singleton_subset_iff.mpr (hf' J hj))) ?_
      rw [card_pair hn,hj.two a had]
    intro z hz
    rw [← heq, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨mem_inter.mpr ⟨hx,hx'⟩,hf⟩
    · exact ⟨mem_inter.mpr ⟨hy,hy'⟩,hf'⟩
  apply no_closed_rows (Q := Q) hs hj
  refine ⟨inter_subset_right,hne,P,inter_subset_right,fun a ha y hy => (row a ha y hy).1,
    fun a ha y hy => (row a ha y hy).2, ?_⟩
  intro y hy
  obtain ⟨hyt,hyf⟩ := mem_inter.mp hy
  obtain ⟨a,ha,b,hb,ea,eb,hn⟩ := neighbors_on_cycle hc hyt
  obtain ⟨had,hf⟩ := col_adj hd hyf ea
  obtain ⟨hbd,hf'⟩ := col_adj hd hyf eb
  exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_inter.mpr ⟨ha,had⟩,hf J hj⟩,
    b,mem_filter.mpr ⟨mem_inter.mpr ⟨hb,hbd⟩,hf' J hj⟩,hn⟩

variable [Fintype V]

theorem stable_of_maximum (hi : G.IsIndepSet D) (hd : Disjoint D F)
    (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize) :
    Stable G D F := by
  intro L hl X h
  exact exchange hf hm (fun _ ha _ hb => hi (hl ha) (hl hb))
    (Finset.disjoint_left.mpr (fun _ ha => Finset.disjoint_left.mp hd (hl ha))) h

theorem forced_forest (hi : G.IsIndepSet D) (hd : Disjoint D F)
    (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize) (r : V) :
    (∃ J, Feasible G D F r J) ∧ (forcedGraph G D F r).IsAcyclic := by
  have hs := stable_of_maximum hi hd hf hm
  obtain ⟨J,hj⟩ := exists_feasible hs r
  exact ⟨⟨J,hj⟩,forced_acyclic hs hd hj⟩

end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F I T : Finset V}
  {r x d y : V} {J : V → Finset V}

theorem Feasible.twoCap (hj : Feasible G D F r J) (hx : x ∈ F) : load D J x ≤ 2 :=
  (hj.bound x hx).trans (by unfold cap; split <;> decide)

theorem Feasible.reroot (hj : Feasible G D F r J) (hx : load D J x ≤ 1) :
    Feasible G D F x J := by
  refine ⟨⟨hj.allowed,?_⟩,hj.two⟩
  intro y hy
  by_cases h : y = x
  · subst y; simpa [cap] using hx
  · simpa [cap,h] using hj.twoCap hy

theorem Linear.sub (hl : Linear D J) (hj : Feasible G D F r J) (hi : I ⊆ D) : Linear I J := by
  intro W hw
  have hsub : W ⊆ F := hw.sub (hj.restrict hi Subset.rfl (fun a ha y hy =>
    (hj.allowed _ (hi ha) _ hy).1))
  have aux : ∀ z ∈ W, load D J z = 2 ∧ ∀ a ∈ D, z ∈ J a → a ∈ I := by
    intro z hz
    have hs := hj.bound z (hsub hz)
    have ht := load_sub hi J z
    rw [hw.2.1 _ hz] at ht
    have heq : cap r z = 2 := (by unfold cap; split <;> decide : cap r z ≤ 2).antisymm
      (ht.trans hs)
    refine ⟨(hs.trans heq.le).antisymm ht,?_⟩
    exact (saturation hj hi (hsub hz) ((hw.2.1 _ hz).trans heq.symm)).2
  apply hl W
  refine ⟨hw.1,fun z hz => (aux z hz).1,?_⟩
  intro a ha
  obtain ⟨ha,z,hz,hj⟩ := mem_touch.mp ha
  exact hw.2.2 _ (mem_touch.mpr ⟨(aux z hz).2 a ha hj,z,hz,hj⟩)

theorem extract_chain (hj : Feasible G D F r J) (hd : Disjoint D F) (hr : r ∈ F) :
    ∃ P ⊆ D, ∃ T ⊆ F, r ∈ T ∧ T.card = P.card + 1 ∧ Begins G (P ∪ T) r ∧
      ∀ a ∈ D \ P, J a ⊆ F \ T := by
  induction D using Finset.strongInductionOn generalizing r F with
  | _ D ih =>
    by_cases h : ∃ d ∈ D, r ∈ J d
    · obtain ⟨d,hd',hrd⟩ := h
      have hcard := card_erase_add_one hrd
      have := hj.two _ hd'
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((J d).erase r).card by omega)
      obtain ⟨hyr,hy⟩ := mem_erase.mp hy
      obtain ⟨hyf,edy⟩ := hj.allowed d hd' y hy
      have hh : ∀ a ∈ D.erase d, J a ⊆ F.erase r := by
        intro a ha z hz
        obtain ⟨hn,ha⟩ := mem_erase.mp ha
        refine mem_erase.mpr ⟨?_,(hj.allowed a ha z hz).1⟩
        rintro rfl
        have hb := hj.bound z hr
        rw [cap,if_pos rfl] at hb
        exact hn (card_le_one.mp hb a (mem_filter.mpr ⟨ha,hz⟩) d (mem_filter.mpr ⟨hd',hrd⟩))
      have hl : load (D.erase d) J y ≤ 1 := by
        have hle := hj.twoCap hyf
        have hf : (D.erase d).filter (fun a => y ∈ J a) = (D.filter fun a => y ∈ J a).erase d := by
          ext a; simp [and_assoc]
        have he : load (D.erase d) J y + 1 = load D J y := by
          unfold load
          rw [hf,card_erase_add_one (mem_filter.mpr ⟨hd',hy⟩)]
        omega
      have hj' := (hj.restrict (erase_subset d D) (erase_subset r F) hh).reroot hl
      obtain ⟨P,hp,T,ht,hyt,hc,hbeg,ho⟩ := ih _ (erase_ssubset hd') hj'
        (hd.mono (erase_subset ..) (erase_subset ..)) (mem_erase.mpr ⟨hyr,hyf⟩)
      have hdp : d ∉ P := fun h => (mem_erase.mp (hp h)).1 rfl
      have hrt : r ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
      have hdt : d ∉ T := fun h => disjoint_left.mp hd hd' (mem_erase.mp (ht h)).2
      have hrp : r ∉ P := fun h => disjoint_left.mp hd (mem_erase.mp (hp h)).2 hr
      refine ⟨insert d P,insert_subset hd' (hp.trans (erase_subset ..)),insert r T,
        insert_subset hr (ht.trans (erase_subset ..)),mem_insert_self ..,?_,?_,?_⟩
      · rw [card_insert_of_notMem hdp,card_insert_of_notMem hrt,hc]
      · obtain ⟨v,p,hpath,heq⟩ := hbeg
        have hds : d ∉ p.support := by simpa [← List.mem_toFinset,← heq,hdp,hdt]
        have hrs : r ∉ p.support := by simpa [← List.mem_toFinset,← heq,hrp,hrt]
        have edr := (hj.allowed _ hd' _ hrd).2
        refine ⟨v,(p.cons edy).cons edr.symm,
          (hpath.cons hds).cons (by simp [edr.ne.symm,hrs]),?_⟩
        ext w
        simp only [Walk.support_cons,List.toFinset_cons,← heq,mem_union,mem_insert]
        tauto
      · intro a ha z hz
        simp only [mem_sdiff,mem_insert,not_or] at ha
        have h' := ho a (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha.2.1,ha.1⟩,ha.2.2⟩) hz
        simp only [mem_sdiff,mem_erase] at h'
        exact mem_sdiff.mpr ⟨h'.1.2,fun h => (mem_insert.mp h).elim h'.1.1 h'.2⟩
    · refine ⟨∅,empty_subset _,{r},singleton_subset_iff.mpr hr,by simp,by simp,
        ⟨r,.nil,.nil,by simp⟩,?_⟩
      intro a ha z hz
      have ha := (mem_sdiff.mp ha).1
      exact mem_sdiff.mpr ⟨(hj.allowed a ha _ hz).1, fun hn =>
        h ⟨a,ha,(mem_singleton.mp hn) ▸ hz⟩⟩
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D F X Y S T : Finset V}
  {r x y : V} {J : V → Finset V} {P Q : Finset (Finset V)}

theorem linear_cover (hj : Feasible G D F r J) (hd : Disjoint D F) (hl : Linear D J) :
    ∃ P, Covers G (D ∪ F) P ∧ P.card + D.card ≤ F.card ∧
      (r ∈ F → ∃ T ∈ P, Begins G T r) := by
  induction F using Finset.strongInductionOn generalizing r D with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · have he : D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hh := hj.two _ ha
        obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (J a).card by omega)
        exact notMem_empty z (hj.allowed _ ha _ hz).1
      exact ⟨∅,by simp [Covers,he]⟩
    have hx : ∃ x ∈ F, Feasible G D F x J ∧ (r ∈ F → x = r) := by
      by_cases hr : r ∈ F
      · exact ⟨r,hr,hj,fun _ => rfl⟩
      have hlow : ∃ x ∈ F, load D J x ≤ 1 := by
        by_contra! h
        exact hl F ⟨hne,fun z hz => (hj.twoCap hz).antisymm (h z hz),
          fun a ha y hy => (hj.allowed _ (touch_sub ha) _ hy).1⟩
      obtain ⟨x,hx,h⟩ := hlow
      exact ⟨x,hx,hj.reroot h,fun h => (hr h).elim⟩
    obtain ⟨x,hx,hj',hr⟩ := hx
    obtain ⟨A,ha,B,hb,hx',hc,hbeg,ho⟩ := extract_chain hj' hd hx
    obtain ⟨P,hp,hc',_⟩ := ih _ (sdiff_ssubset hb ⟨x,hx'⟩)
      (hj.restrict sdiff_subset sdiff_subset ho) (hd.mono sdiff_subset sdiff_subset)
      (hl.sub hj sdiff_subset)
    have he : (D \ A) ∪ (F \ B) = (D ∪ F) \ (A ∪ B) := by
      ext z
      have hda : z ∈ A → z ∈ D := fun h => ha h
      have hfb : z ∈ B → z ∈ F := fun h => hb h
      have hd' : z ∈ D → z ∈ F → False := fun h => disjoint_left.mp hd h
      simp only [mem_union,mem_sdiff]
      tauto
    rw [he] at hp
    refine ⟨_,add_piece hp (union_subset_union ha hb) ⟨x,hbeg⟩,?_,?_⟩
    · have := card_insert_le (A ∪ B) P
      have := card_sdiff_add_card_eq_card ha
      have := card_sdiff_add_card_eq_card hb
      omega
    · intro h
      rw [← hr h]
      exact ⟨A ∪ B,mem_insert_self ..,hbeg⟩

theorem piece_sub (hp : Covers G S P) (hx : X ∈ P) : X ⊆ S := by
  rw [← hp.2.1]
  exact fun _ h => mem_biUnion.mpr ⟨X,hx,h⟩

theorem covers_union (hp : Covers G S P) (hq : Covers G T Q) (hd : Disjoint S T) :
    Covers G (S ∪ T) (P ∪ Q) := by
  refine ⟨?_,by rw [union_biUnion,hp.2.1,hq.2.1],?_⟩
  · intro A ha B hb hn
    rcases mem_union.mp ha with h | h <;> rcases mem_union.mp hb with h' | h'
    · exact hp.1 _ h _ h' hn
    · exact hd.mono (piece_sub hp h) (piece_sub hq h')
    · exact hd.symm.mono (piece_sub hq h) (piece_sub hp h')
    · exact hq.1 _ h _ h' hn
  · intro A ha
    exact (mem_union.mp ha).elim (hp.2.2 _) (hq.2.2 _)

theorem glue (hp : Covers G S P) (hq : Covers G T Q) (hd : Disjoint S T)
    (hx : ∃ A ∈ P, Begins G A x) (hy : ∃ B ∈ Q, Begins G B y) (e : G.Adj x y) :
    ∃ R, Covers G (S ∪ T) R ∧ R.card < P.card + Q.card := by
  obtain ⟨A,ha,hxa⟩ := hx
  obtain ⟨B,hb,hyb⟩ := hy
  have hdis := hd.mono (piece_sub hp ha) (piece_sub hq hb)
  have hn : A ≠ B := by
    rintro rfl
    obtain ⟨v,p,_,rfl⟩ := hxa
    have hx := List.mem_toFinset.mpr p.start_mem_support
    exact disjoint_left.mp hdis hx hx
  obtain ⟨R,hR,hc⟩ := save_path (covers_union hp hq hd)
    (mem_union_left _ ha) (mem_union_right _ hb) hn (join_piece hdis hxa hyb e)
  exact ⟨R,hR,hc.trans_le (card_union_le ..)⟩
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D F A B : Finset V} {u v : V}

theorem maximum_forest (G : SimpleGraph V) :
    ∃ F : Finset V, (G.induce F).IsAcyclic ∧ F.card = G.largestInducedForestSize := by
  have hm : G.largestInducedForestSize ∈
      { n | ∃ s : Finset V, (G.induce s).IsAcyclic ∧ s.card = n } := by
    apply Nat.sSup_mem
    · refine ⟨0, ∅, ?_, rfl⟩
      exact leaf_test (by simp)
    · exact ⟨Fintype.card V, fun n ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩
  exact hm

theorem forest_edge [Nontrivial V] (hc : G.Connected)
    (hm : F.card = G.largestInducedForestSize) :
    ∃ u ∈ F, ∃ v ∈ F, G.Adj u v := by
  by_contra! hn
  have hi : G.IsIndepSet F := fun _ hx _ hy _ => hn _ hx _ hy
  have := hi.card_le_indepNum
  have := alpha_bound hc
  omega

theorem Stable.restrict (hs : Stable G D F) (ha : ∀ a ∈ D, ∀ z ∈ F, G.Adj a z → z ∈ A) :
    Stable G D (F ∩ A) := by
  intro L hl X hx
  apply hs L hl X
  intro a h y hy e z hz e'
  have aux : ∀ t ∈ F \ X, G.Adj a t → t ∈ ((F ∩ A) \ X) := by
    intro t ht he
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht,ha a (hl h) t ht he⟩,hn⟩
  exact hx a h y (aux y hy e) e z (aux z hz e') e'

def Safe (G : SimpleGraph V) (D F : Finset V) (u : V) : Prop :=
  D.card ≤ 3 ∨ D.card < G.girth ∨ ¬ DoubleCycle G (D ∪ F.erase u)

theorem Safe.linear (h : Safe G D F u) (hs : Stable G D F) (hd : Disjoint D F) :
    ∃ J, Feasible G D F u J ∧ Linear D J := by
  rcases linear_or_double hs hd u with h | ⟨h₁,h₂,h₃⟩
  · exact h
  · rcases h with h | h | h
    · omega
    · omega
    · contradiction

theorem side_cover (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    (hab : A ∪ B = univ) (hb : G.IsIndepSet B)
    (hu : u ∈ F ∩ A)
    (h : Safe G (B \ F) (F ∩ A) u) :
    ∃ P, Covers G ((B \ F) ∪ (F ∩ A)) P ∧ P.card + (B \ F).card ≤ (F ∩ A).card ∧
      ∃ T ∈ P, Begins G T u := by
  have hi : G.IsIndepSet (↑(B \ F) : Set V) :=
    fun _ ha _ hc => hb (mem_sdiff.mp ha).1 (mem_sdiff.mp hc).1
  have hs : Stable G (B \ F) (F ∩ A) := by
    apply (stable_of_maximum hi sdiff_disjoint hf hm).restrict
    intro a ha y _ e
    exact (mem_union.mp (show y ∈ A ∪ B by rw [hab]; simp)).resolve_right
      (fun h => hb (mem_sdiff.mp ha).1 h e.ne e)
  have hd : Disjoint (B \ F) (F ∩ A) :=
    Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').1
  obtain ⟨J,hj,hl⟩ := h.linear hs hd
  obtain ⟨P,hp,hc,hx⟩ := linear_cover hj hd hl
  exact ⟨P,hp,hc,hx hu⟩

theorem two_sides (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    (hab : A ∪ B = univ) (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hu : u ∈ F ∩ A) (hv : v ∈ F ∩ B) (e : G.Adj u v)
    (h₁ : Safe G (B \ F) (F ∩ A) u) (h₂ : Safe G (A \ F) (F ∩ B) v) :
    G.pathCoverNumber + Fintype.card V + 1 ≤ 2 * G.largestInducedForestSize := by
  obtain ⟨P,hp,hpc,hpx⟩ := side_cover hf hm hab hb hu h₁
  obtain ⟨Q,hq,hqc,hqy⟩ := side_cover hf hm ((union_comm ..).trans hab) ha hv h₂
  have hdis : Disjoint ((B \ F) ∪ (F ∩ A)) ((A \ F) ∪ (F ∩ B)) := by
    apply Finset.disjoint_left.mpr
    intro a
    have : a ∈ A → a ∈ B → False := fun h => Finset.disjoint_left.mp hd h
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have he : ((B \ F) ∪ (F ∩ A)) ∪ ((A \ F) ∪ (F ∩ B)) = univ := by
    apply eq_univ_of_forall
    intro a
    have := mem_union.mp (show a ∈ A ∪ B by rw [hab]; simp)
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  obtain ⟨R,hR,hc⟩ := glue hp hq hdis hpx hqy e
  rw [he] at hR
  have := cover_le hR
  have hAB := card_union_of_disjoint hd
  rw [hab,card_univ] at hAB
  have hA := card_sdiff_add_card_inter A F
  have hB := card_sdiff_add_card_inter B F
  rw [inter_comm] at hA hB
  have hF := card_union_of_disjoint (hd.mono (inter_subset_right (s₁ := F))
    (inter_subset_right (s₁ := F)))
  rw [← inter_union_distrib_left,hab,inter_univ] at hF
  omega
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {D F S : Finset V} {u : V}

theorem b_le (G : SimpleGraph V) :
    G.largestInducedBipartiteSubgraphSize ≤ Fintype.card V := by
  obtain ⟨A,B,hd,_,_,he⟩ := parts G
  rw [← he,← card_union_of_disjoint hd]
  exact card_le_univ _

theorem Safe.of_total (hm : F.card = G.largestInducedForestSize)
    (hd : Disjoint D F) (S : Finset V) (u : V)
    (h : Fintype.card V ≤ G.largestInducedForestSize + 3 ∨
      Fintype.card V < G.largestInducedForestSize + G.girth ∨ ¬DoubleCycle G univ) :
    Safe G D S u := by
  have he := card_le_univ (D ∪ F)
  rw [card_union_of_disjoint hd] at he
  rcases h with h | h | h
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · refine .inr (.inr ?_)
    rintro ⟨X,_,Y,_,hdis,hx,hy⟩
    exact h ⟨X,subset_univ _,Y,subset_univ _,hdis,hx,hy⟩

variable [Nontrivial V]

theorem bipartite_cases (hc : G.Connected) (hb : G.IsBipartite)
    (h : Fintype.card V ≤ G.largestInducedForestSize + 3 ∨
      Fintype.card V < G.largestInducedForestSize + G.girth ∨ ¬DoubleCycle G univ) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  obtain ⟨F,hf,hm⟩ := maximum_forest G
  obtain ⟨u,hu,v,hv,e⟩ := forest_edge hc hm
  obtain ⟨c⟩ := hb
  let A := univ.filter fun x => c x = c u
  let B := univ.filter fun x => c x ≠ c u
  have hab : A ∪ B = univ := by ext; simp [A,B,Classical.em]
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb =>
    (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have ha : G.IsIndepSet A := fun _ hx _ hy _ h' =>
    c.valid h' ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hb' : G.IsIndepSet B := by
    intro x hx y hy _ h'
    have hx := (mem_filter.mp hx).2
    have hy := (mem_filter.mp hy).2
    exact c.valid h' (by omega)
  have hu' : u ∈ F ∩ A := mem_inter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hv' : v ∈ F ∩ B := mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,(c.valid e).symm⟩⟩
  have := two_sides hf hm hab hd ha hb' hu' hv' e
    (Safe.of_total hm sdiff_disjoint _ _ h) (Safe.of_total hm sdiff_disjoint _ _ h)
  apply of_natural
  have := b_le G
  omega

theorem independent_cases (hc : G.Connected) (hf : (G.induce F).IsAcyclic)
    (hm : F.card = G.largestInducedForestSize) (hi : G.IsIndepSet (↑(univ \ F) : Set V))
    (h : Fintype.card V ≤ G.largestInducedForestSize + 3 ∨
      Fintype.card V < G.largestInducedForestSize + G.girth ∨ ¬DoubleCycle G univ) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  by_cases he : G.largestInducedBipartiteSubgraphSize = Fintype.card V
  · apply bipartite_cases hc _ h
    obtain ⟨A,B,hd,ha,hb,hc'⟩ := parts G
    have hab : A ∪ B = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_union_of_disjoint hd,hc',he,card_univ])
    let c : V → Fin 2 := fun a => if a ∈ A then 0 else 1
    have aux : ∀ a, a ∉ A → a ∈ B := fun a hn =>
      (mem_union.mp (show a ∈ A ∪ B by rw [hab]; simp)).resolve_left hn
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y e
    dsimp [c]
    split <;> split
    · exact (ha ‹x ∈ A› ‹y ∈ A› e.ne e).elim
    · decide
    · decide
    · exact (hb (aux _ ‹x ∉ A›) (aux _ ‹y ∉ A›) e.ne e).elim
  obtain ⟨u,_,_⟩ := forest_edge hc hm
  have hs := stable_of_maximum hi sdiff_disjoint hf hm
  obtain ⟨J,hj,hl⟩ := (Safe.of_total (D := univ \ F) hm sdiff_disjoint F u h).linear hs sdiff_disjoint
  obtain ⟨P,hp,hpc,_⟩ := linear_cover hj sdiff_disjoint hl
  rw [sdiff_union_of_subset (subset_univ F)] at hp
  have := cover_le hp
  have hcnt := card_sdiff_add_card_eq_card (subset_univ F)
  rw [card_univ] at hcnt
  have := b_le G
  apply of_natural
  omega
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {u v x y : V} {S T I : Finset V} {p : G.Walk u v}

def Maximum (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ T, Piece G T → T.card ≤ S.card

theorem Maximum.stop (hm : Maximum G S) (hb : Begins G S u) (hy : y ∉ S) : ¬ G.Adj u y := by
  intro e
  obtain ⟨v,p,hp,rfl⟩ := hb
  have h := hm (insert y p.support.toFinset)
    ⟨y,v,p.cons e.symm,hp.cons (by simpa using hy),by simp⟩
  rw [card_insert_of_notMem hy] at h
  omega

variable [Fintype V]

theorem path_full (h : Piece G univ) : G.pathCoverNumber ≤ 1 := by
  have hp : Covers G univ {univ} := by simp [Covers,h]
  simpa using cover_le hp

theorem Maximum.open_ends (hm : Maximum G S) (hc : G.Connected)
    (hn : 1 < G.pathCoverNumber) (hp : p.IsPath) (he : S = p.support.toFinset) : ¬ G.Adj u v := by
  intro e
  subst S
  have hclosed : ∀ x ∈ p.support.toFinset, ∀ y, G.Adj x y → y ∈ p.support.toFinset := by
    intro x hx y e'
    exact by_contra fun h => hm.stop (all_begins hp e x hx) h e'
  apply hn.not_ge
  apply path_full
  have hfull : p.support.toFinset = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨w⟩ := hc.preconnected u y
    exact closed_walk hclosed w (List.mem_toFinset.mpr p.start_mem_support)
  exact ⟨u,v,p,hp,hfull.symm⟩

theorem Maximum.long (hm : Maximum G p.support.toFinset) (hp : p.IsPath) (hc : G.Connected)
    (hn : 1 < G.pathCoverNumber) (hb : G.largestInducedForestSize <
      G.largestInducedBipartiteSubgraphSize) : 3 ≤ p.length := by
  have hna : ¬ (G.induce (↑(univ : Finset V) : Set V)).IsAcyclic := by
    intro h
    have he := lower_f h
    obtain ⟨A,B,hd,_,_,hcard⟩ := parts G
    have hle := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint hd, hcard, ← card_univ] at hle
    omega
  obtain ⟨a,c,hcyc,_⟩ := lift_cycle hna
  have hpath := hcyc.isPath_dropLast
  have hpiece : Piece G c.dropLast.support.toFinset := ⟨_,_,_,hpath,rfl⟩
  have hlt : c.dropLast.support.toFinset.card < p.support.toFinset.card := by
    apply (hm _ hpiece).lt_of_ne
    intro he
    have hm' : Maximum G c.dropLast.support.toFinset := fun T hT => (hm T hT).trans he.ge
    exact hm'.open_ends hc hn hpath rfl (c.adj_penultimate hcyc.not_nil).symm
  rw [List.toFinset_card_of_nodup hpath.support_nodup,Walk.length_support,
    List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support] at hlt
  have := hcyc.three_le_length
  have := c.length_dropLast_add_one hcyc.not_nil
  omega

theorem longest_full (G : SimpleGraph V) [Nonempty V] :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ Maximum G p.support.toFinset := by
  classical
  let C := univ.filter (Piece G)
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  have hC : C.Nonempty := ⟨{x},mem_filter.mpr ⟨mem_univ _,x,x,.nil,.nil,by simp⟩⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image C card hC
  obtain ⟨_,u,v,p,hp,rfl⟩ := mem_filter.mp hs
  exact ⟨u,v,p,hp,fun T ht => hmax T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

def Frame (G : SimpleGraph V) (p : G.Walk u v) (I : Finset V) : Prop :=
  p.IsPath ∧ Maximum G p.support.toFinset ∧ G.IsIndepSet I ∧
    u ∈ I ∧ v ∈ I ∧ (∀ x ∈ p.support, x ∈ I → x = u ∨ x = v)

theorem Frame.rev (h : Frame G p I) : Frame G p.reverse I := by
  refine ⟨h.1.reverse,by simpa using h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.1,?_⟩
  exact fun x hx hi => (h.2.2.2.2.2 x (by simpa using hx) hi).symm

theorem frame_exists (hc : G.Connected) (hn : 1 < G.pathCoverNumber)
    (hb : G.largestInducedForestSize < G.largestInducedBipartiteSubgraphSize) :
    ∃ u v : V, ∃ p : G.Walk u v, ∃ I, Frame G p I ∧ 3 ≤ p.length ∧
      G.pathCoverNumber + 1 ≤ I.card := by
  let _ := hc.nonempty
  obtain ⟨u,v,p,hp,hm⟩ := longest_full G
  have hlen := hm.long hp hc hn hb
  have he := hm.open_ends hc hn hp rfl
  have huv : u ≠ v := by
    intro heq
    have := hp.getVert_injOn (x₁ := 0) (x₂ := p.length)
      (Nat.zero_le _) (Nat.le_refl _) (by simpa using heq)
    omega
  let T := p.support.toFinset
  have hu : u ∈ T := List.mem_toFinset.mpr p.start_mem_support
  have hv : v ∈ T := List.mem_toFinset.mpr p.end_mem_support
  obtain ⟨P,J,hP,hJ,hind,hcard⟩ := greedy G (univ \ T)
  have hout : ∀ x ∈ J, x ∉ T := fun x hx => (mem_sdiff.mp (hJ hx)).2
  have hv' := insert_ind (x := v) hind (fun y hy =>
    hm.stop ⟨_,p.reverse,hp.reverse,by simp⟩ (hout y hy))
  have hu' : G.IsIndepSet (↑(insert u (insert v J)) : Set V) := by
    apply insert_ind hv'
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact he
    · exact hm.stop ⟨_,p,hp,rfl⟩ (hout y hy)
  refine ⟨u,v,p,insert u (insert v J),⟨hp,hm,hu',by simp,by simp,?_⟩,hlen,?_⟩
  · intro x hx hi
    simp only [mem_insert] at hi
    exact hi.imp_right (fun h => h.resolve_right (fun h' => hout x h' (List.mem_toFinset.mpr hx)))
  · have hnu : u ∉ insert v J := fun h => (mem_insert.mp h).elim huv (fun h => hout _ h hu)
    rw [card_insert_of_notMem hnu, card_insert_of_notMem (fun h => hout _ h hv)]
    have h₂ := (cover_le (add_piece hP (subset_univ T) ⟨_,_,p,hp,rfl⟩)).trans (card_insert_le ..)
    omega
end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {u v x y z : V} {S I : Finset V} {p : G.Walk u v}

def Split (G : SimpleGraph V) (S : Finset V) (u x y v : V) : Prop :=
  ∃ l : G.Walk u x, ∃ r : G.Walk y v, l.IsPath ∧ r.IsPath ∧
    Disjoint l.support.toFinset r.support.toFinset ∧
    S = l.support.toFinset ∪ r.support.toFinset

theorem Split.rev (h : Split G S u x y v) : Split G S v y x u := by
  obtain ⟨l,r,hl,hr,hd,he⟩ := h
  exact ⟨r.reverse,l.reverse,hr.reverse,hl.reverse,by simpa using hd.symm,
    by simpa [union_comm] using he⟩

theorem split_at (hp : p.IsPath) (i : ℕ) (hi : i < p.length) :
    Split G p.support.toFinset u (p.getVert i) (p.getVert (i+1)) v := by
  refine ⟨p.take i,p.drop (i+1),hp.take i,hp.drop (i+1),?_,?_⟩
  · rw [Walk.support_take,Walk.drop_support_eq_support_drop_min,min_eq_left hi]
    exact Finset.disjoint_left.mpr fun _ h h' =>
      List.disjoint_take_drop hp.support_nodup (Nat.le_refl (i+1))
        (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  · rw [Walk.support_take,Walk.drop_support_eq_support_drop_min,min_eq_left hi,
      ← List.toFinset_append,List.take_append_drop]

theorem pair {l : G.Walk u x} {r : G.Walk y v}
    (hl : l.IsPath) (hr : r.IsPath) (e : G.Adj x y)
    (hd : Disjoint l.support.toFinset r.support.toFinset) :
    ∃ q : G.Walk u v, q.IsPath ∧ l.support.toFinset ∪ r.support.toFinset = q.support.toFinset := by
  refine ⟨l.append (r.cons e),?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons,List.nodup_append']
    exact ⟨hl.support_nodup,hr.support_nodup,fun _ h h' =>
      Finset.disjoint_left.mp hd (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr h')⟩
  · simp [Walk.support_append]

theorem Split.insert_forbidden (h : Split G S u x y v) (hm : Maximum G S)
    (hz : z ∉ S) (ex : G.Adj x z) (ey : G.Adj y z) : False := by
  obtain ⟨l,r,hl,hr,hd,rfl⟩ := h
  simp only [mem_union,List.mem_toFinset,not_or] at hz
  have hpr := hr.cons hz.2 (h := ey.symm)
  have hdis : Disjoint l.support.toFinset (r.cons ey.symm).support.toFinset := by
    rw [Walk.support_cons,List.toFinset_cons]
    exact disjoint_insert_right.mpr ⟨by simpa using hz.1,hd⟩
  obtain ⟨q,hq,hq'⟩ := pair hl hpr ex hdis
  have hc := hm _ (show Piece G q.support.toFinset from ⟨u,v,q,hq,rfl⟩)
  rw [← hq',Walk.support_cons,List.toFinset_cons,union_insert,
    card_insert_of_notMem (by simpa using hz)] at hc
  omega

variable [Fintype V]

theorem Split.rotate (h : Split G S u x y v) (hm : Maximum G S)
    (hc : G.Connected) (hn : 1 < G.pathCoverNumber) (e : G.Adj u y) :
    ¬ G.Adj x v ∧ ∀ z, z ∉ S → ¬ G.Adj x z := by
  obtain ⟨l,r,hl,hr,hd,rfl⟩ := h
  obtain ⟨q,hq,he⟩ := pair hl.reverse hr e (by simpa using hd)
  simp only [Walk.support_reverse,List.toFinset_reverse] at he
  exact ⟨hm.open_ends hc hn hq he, fun _ h => hm.stop ⟨_,q,hq,he⟩ h⟩

theorem Frame.out (h : Frame G p I) {i : ℕ} (hi : 0 < i) (hi' : i < p.length) :
    p.getVert i ∉ I := by
  intro hh
  rcases h.2.2.2.2.2 _ (p.getVert_mem_support i) hh with h' | h'
  · have := h.1.getVert_injOn (x₁ := i) (x₂ := 0) hi'.le (Nat.zero_le _)
      (by simpa using h')
    omega
  · have := h.1.getVert_injOn (x₁ := i) (x₂ := p.length) hi'.le (Nat.le_refl _)
      (by simpa using h')
    omega

theorem Frame.rotate (h : Frame G p I) (hc : G.Connected) (hn : 1 < G.pathCoverNumber)
    (hs : Split G p.support.toFinset u x y v) (e : G.Adj u y) :
    ∀ z ∈ I, G.Adj x z → z = u := by
  intro z hz ex
  obtain ⟨hx,hout⟩ := hs.rotate h.2.1 hc hn e
  have hmem : z ∈ p.support.toFinset := by_contra fun h => hout z h ex
  exact (h.2.2.2.2.2 z (List.mem_toFinset.mp hmem) hz).resolve_right
    (fun he => hx (he ▸ ex))
end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {u v x y : V} {I : Finset V}

theorem pair_large (hf : G.largestInducedForestSize ≤ I.card + 1)
    (hx : x ∉ I) (hy : y ∉ I) (hne : x ≠ y) :
    G.largestInducedForestSize < (({x,y} : Finset V) ∪ I).card := by
  rw [card_union_of_disjoint (by simp [hx,hy]),card_pair hne]
  omega

theorem common (hi : G.IsIndepSet I) (hf : G.largestInducedForestSize ≤ I.card + 1)
    (hx : x ∉ I) (hy : y ∉ I) (e : G.Adj x y) :
    ∃ z ∈ I, G.Adj x z ∧ G.Adj y z := by
  by_contra! hn
  apply (pair_large hf hx hy e.ne).not_ge
  apply lower_f
  apply leaf_test
  intro T ht ht'
  have ha : ∀ z ∈ T, z ∉ I → z = x ∨ z = y := fun z hz h =>
    by simpa using (mem_union.mp (ht hz)).resolve_right h
  by_cases h : ∃ z ∈ T, z ∈ I
  · obtain ⟨z,hz,hzi⟩ := h
    refine ⟨z,hz,?_⟩
    have hxy : ∀ a ∈ T, G.Adj z a → a = x ∨ a = y :=
      fun _ h e' => ha _ h (fun h' => hi hzi h' e'.ne e')
    intro a h₁ e₁ b h₂ e₂
    rcases hxy a h₁ e₁ with rfl | rfl <;> rcases hxy b h₂ e₂ with rfl | rfl
    · rfl
    · exact (hn _ hzi e₁.symm e₂.symm).elim
    · exact (hn _ hzi e₂.symm e₁.symm).elim
    · rfl
  · obtain ⟨z,hz⟩ := ht'
    have hxy : ∀ a ∈ T, a = x ∨ a = y := fun _ h' =>
      ha _ h' (fun hi => h ⟨_,h',hi⟩)
    refine ⟨z,hz,?_⟩
    intro a h₁ e₁ b h₂ e₂
    have := e₁.ne
    have := e₂.ne
    grind

theorem leaf_adj (hi : G.IsIndepSet I) (hf : G.largestInducedForestSize ≤ I.card + 1)
    (hx : x ∉ I) (hy : y ∉ I) (hne : x ≠ y)
    (h : ∀ z ∈ I, G.Adj x z → z = u) : G.Adj x y := by
  by_contra he
  have hxy : G.IsIndepSet (↑({x,y} : Finset V) : Set V) := by
    intro a ha b hb hne e
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> grind [Adj.symm]
  apply (pair_large hf hx hy hne).not_ge
  apply one_exception hxy hi u
  intro z hz hn a ha ea b hb eb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact (hn (h _ hz ea.symm)).elim
  · exact (hn (h _ hz eb.symm)).elim
  · rfl

theorem universal_from_leaf (hi : G.IsIndepSet I) (hf : G.largestInducedForestSize ≤ I.card + 1)
    (hx : x ∉ I) (hux : G.Adj u x) (h : ∀ z ∈ I, G.Adj x z → z = u) :
    ∀ y, y ∉ I → G.Adj u y := by
  intro y hy
  by_cases he : x = y
  · exact he ▸ hux
  obtain ⟨z,hz,ex,ey⟩ := common hi hf hx hy (leaf_adj hi hf hx hy he h)
  exact (h z hz ex) ▸ ey.symm

theorem b_clique (h : ∀ x, x ∉ I → ∀ y, y ∉ I → x ≠ y → G.Adj x y) :
    G.largestInducedBipartiteSubgraphSize ≤ I.card + 2 := by
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have aux : ∀ X : Finset V, G.IsIndepSet X → (X \ I).card ≤ 1 := by
    intro X hX
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    exact by_contra fun hn => hX hx hy hn (h _ hx' _ hy' hn)
  have h₁ := aux A ha
  have h₂ := aux B hb
  have h₃ := card_sdiff_add_card_inter A I
  have h₄ := card_sdiff_add_card_inter B I
  rw [inter_comm] at h₃ h₄
  have h₅ := (separated_count hd I).le.trans (card_le_card inter_subset_left)
  omega
end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {u v x y : V} {I : Finset V} {p : G.Walk u v}

theorem Frame.universal (h : Frame G p I) (hc : G.Connected)
    (hn : 1 < G.pathCoverNumber) (hf : G.largestInducedForestSize ≤ I.card + 1)
    (hlen : 3 ≤ p.length) :
    (∀ y, y ∉ I → G.Adj u y) ∨ (∀ y, y ∉ I → G.Adj v y) := by
  have h₁ := h.out (i := 1) (by decide) (by omega)
  have h₂ := h.out (i := 2) (by decide) (by omega)
  have hsplit := split_at h.1 1 (by omega)
  obtain ⟨z,hz,e₁,e₂⟩ := common h.2.2.1 hf h₁ h₂ (p.adj_getVert_succ (i := 1) (by omega))
  have hmem : z ∈ p.support.toFinset :=
    by_contra fun h' => hsplit.insert_forbidden h.2.1 h' e₁ e₂
  rcases h.2.2.2.2.2 z (List.mem_toFinset.mp hmem) hz with rfl | rfl
  · exact .inl (universal_from_leaf h.2.2.1 hf h₁ e₁.symm (h.rotate hc hn hsplit e₂.symm))
  · exact .inr (universal_from_leaf h.2.2.1 hf h₂ e₂.symm
      (h.rev.rotate hc hn (by simpa using hsplit.rev) e₁.symm))

theorem Frame.leaf (h : Frame G p I) (hc : G.Connected) (hn : 1 < G.pathCoverNumber)
    (hall : ∀ y, y ∉ I → G.Adj u y) (hx : x ∉ I)
    (hx' : x ≠ p.getVert (p.length - 1)) :
    ∀ z ∈ I, G.Adj x z → z = u := by
  have hmem : x ∈ p.support.toFinset := by_contra fun h' =>
    h.2.1.stop ⟨v,p,h.1,rfl⟩ h' (hall x hx)
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hmem)
  have hne : i ≠ p.length := by
    rintro rfl
    exact hx (by rw [Walk.getVert_length]; exact h.2.2.2.2.1)
  have hh : i ≠ p.length - 1 := fun he => hx' (congrArg p.getVert he)
  exact h.rotate hc hn (split_at h.1 i (by omega)) (hall _ (h.out (by omega) (by omega)))

theorem Frame.small (h : Frame G p I) (hc : G.Connected) (hn : 1 < G.pathCoverNumber)
    (hf : G.largestInducedForestSize ≤ I.card + 1) (hall : ∀ y, y ∉ I → G.Adj u y) :
    G.largestInducedBipartiteSubgraphSize ≤ I.card + 1 := by
  have hcl : ∀ x, x ∉ I → ∀ y, y ∉ I → x ≠ y → G.Adj x y := by
    intro x hx y hy hn'
    by_cases h' : x = p.getVert (p.length-1)
    · exact (leaf_adj h.2.2.1 hf hy hx hn'.symm
        (h.leaf hc hn hall hy (fun he => hn' (h'.trans he.symm)))).symm
    · exact leaf_adj h.2.2.1 hf hx hy hn' (h.leaf hc hn hall hx h')
  have hh : G.largestInducedBipartiteSubgraphSize ≤ (I.erase u).card + 2 := by
    apply b_clique
    intro x hx y hy hxy
    by_cases he : x = u
    · subst x
      exact hall y (fun h => hy (mem_erase.mpr ⟨hxy.symm,h⟩))
    have hx' : x ∉ I := fun h => hx (mem_erase.mpr ⟨he,h⟩)
    by_cases he' : y = u
    · subst y
      exact (hall x hx').symm
    exact hcl x hx' y (fun h => hy (mem_erase.mpr ⟨he',h⟩)) hxy
  have := card_erase_add_one h.2.2.2.1
  omega

theorem strict_path_bound [Nontrivial V] (hc : G.Connected) (hn : 1 < G.pathCoverNumber)
    (hb : G.largestInducedForestSize < G.largestInducedBipartiteSubgraphSize) :
    G.pathCoverNumber + 3 ≤ G.largestInducedForestSize := by
  obtain ⟨u,v,p,I,h,hlen,hcard⟩ := frame_exists hc hn hb
  have hi := h.2.2.1.card_le_indepNum
  have := alpha_bound hc
  by_contra! hbad
  have hf : G.largestInducedForestSize ≤ I.card + 1 := by omega
  have hh : G.largestInducedBipartiteSubgraphSize ≤ I.card + 1 := by
    rcases h.universal hc hn hf hlen with hu | hv
    · exact h.small hc hn hf hu
    · exact h.rev.small hc hn hf hv
  omega

theorem gap_two [Nontrivial V] (hc : G.Connected)
    (hb : G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 2) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  by_cases h : G.pathCoverNumber ≤ 1
  · exact traceable hc h
  apply of_natural
  by_cases he : G.largestInducedForestSize < G.largestInducedBipartiteSubgraphSize
  · have := strict_path_bound hc (by omega) he
    omega
  have := alpha_bound hc
  rcases path_bound hc with h' | h' <;> omega

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] [Fintype V] [Nontrivial V] {G : SimpleGraph V}

theorem full_bipartite
    (he : G.largestInducedBipartiteSubgraphSize = Fintype.card V) : G.IsBipartite := by
  obtain ⟨A,B,hd,ha,hb,hc'⟩ := parts G
  have hab : A ∪ B = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_union_of_disjoint hd,hc',he,card_univ])
  let c : V → Fin 2 := fun a => if a ∈ A then 0 else 1
  have aux : ∀ a, a ∉ A → a ∈ B := fun a hn =>
    (mem_union.mp (show a ∈ A ∪ B by rw [hab]; simp)).resolve_left hn
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y e
  dsimp [c]
  split <;> split
  · exact (ha ‹x ∈ A› ‹y ∈ A› e.ne e).elim
  · decide
  · decide
  · exact (hb (aux _ ‹x ∉ A›) (aux _ ‹y ∉ A›) e.ne e).elim

theorem feedback_three (hc : G.Connected)
    (h : Fintype.card V ≤ G.largestInducedForestSize + 3) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  rcases (b_le G).eq_or_lt with he | he
  · exact bipartite_cases hc (full_bipartite he) (.inl h)
  · exact Tight.gap_two hc (by omega)

theorem three_removed (hc : G.Connected) (X : Finset V) (hx : X.card ≤ 3)
    (ha : (G.induce (↑(univ \ X) : Set V)).IsAcyclic) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply feedback_three hc
  have := lower_f ha
  have he := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at he
  omega
end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S T A B X Y : Finset V} {u v w : V}

def Apart (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

theorem Apart.symm (h : Apart G A B) : Apart G B A :=
  fun b hb a ha e => h a ha b hb e.symm

theorem Apart.sub (h : Apart G A B) (hx : X ⊆ A) (hy : Y ⊆ B) : Apart G X Y :=
  fun _ ha _ hb => h _ (hx ha) _ (hy hb)

theorem Apart.path (h : Apart G A B) (p : G.Walk u v) (hp : p.IsPath)
    (hs : ∀ x ∈ p.support, x ∈ insert v (A ∪ B)) (hu : u ∈ A) :
    ∀ x ∈ p.support, x ∈ insert v A := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have hb := hs b (List.mem_cons_of_mem _ p.start_mem_support)
    obtain ⟨hp',_⟩ := (Walk.cons_isPath_iff ..).mp hp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_insert_of_mem hu
    rcases mem_insert.mp hb with he | hh
    · subst c
      have heq := hp'.getVert_injOn (x₁ := 0) (x₂ := p.length)
        (Nat.zero_le _) (Nat.le_refl _) (by simp)
      obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      rw [show i = 0 by omega,Walk.getVert_zero]
      exact mem_insert_self ..
    · exact ih hp' (fun _ hy => hs _ (List.mem_cons_of_mem _ hy))
        ((mem_union.mp hh).resolve_right (fun h' => h _ hu _ h' e)) x hx

theorem Apart.walk (h : Apart G A B) (p : G.Walk u v)
    (hs : ∀ x ∈ p.support, x ∈ A ∪ B) (hu : u ∈ A) :
    ∀ x ∈ p.support, x ∈ A := by
  induction p with
  | nil => simpa
  | @cons a b c e p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    have hb := hs b (List.mem_cons_of_mem _ p.start_mem_support)
    exact ih (fun _ hy => hs _ (List.mem_cons_of_mem _ hy))
      ((mem_union.mp hb).resolve_right (fun h' => h _ hu _ h' e)) x hx

theorem acyclic_of_support (hf : (G.induce S).IsAcyclic)
    {p : G.Walk u u} (hp : p.IsCycle) (hs : ∀ x ∈ p.support, x ∈ S) : False :=
  hf (p.induce _ hs) (Walk.isCycle_induce.mpr hp)

theorem Apart.forest (h : Apart G A B)
    (ha : (G.induce A).IsAcyclic) (hb : (G.induce B).IsAcyclic) :
    (G.induce (↑(A ∪ B) : Set V)).IsAcyclic := by
  by_contra hn
  obtain ⟨x,p,hp,hs⟩ := lift_cycle hn
  rcases mem_union.mp (hs _ p.start_mem_support) with hx | hx
  · exact acyclic_of_support ha hp (h.walk p hs hx)
  · exact acyclic_of_support hb hp (h.symm.walk p (by rw [union_comm]; exact hs) hx)

theorem forest_sub (hf : (G.induce S).IsAcyclic) (ht : T ⊆ S) :
    (G.induce T).IsAcyclic := by
  by_contra hn
  obtain ⟨x,p,hp,hs⟩ := lift_cycle hn
  exact acyclic_of_support hf hp (fun _ hx => ht (hs _ hx))

theorem Apart.join (h : Apart G A B)
    (ha : (G.induce (↑(insert v A) : Set V)).IsAcyclic)
    (hb : (G.induce (↑(insert v B) : Set V)).IsAcyclic) :
    (G.induce (↑(insert v (A ∪ B)) : Set V)).IsAcyclic := by
  by_contra hn
  obtain ⟨x,p,hp,hs⟩ := lift_cycle hn
  by_cases hv : v ∈ p.support
  · let c := p.rotate v hv
    have hc : c.IsCycle := hp.rotate hv
    have hcs : ∀ x ∈ c.support, x ∈ insert v (A ∪ B) := fun x hx =>
      hs x ((p.mem_support_rotate_iff v hv).mp hx)
    suffices aux : ∀ q : G.Walk v v, q.IsCycle →
        (∀ x ∈ q.support, x ∈ insert v (A ∪ B)) → False from aux c hc hcs
    intro q hq hqs
    cases q with
    | nil => exact hq.not_nil (by simp)
    | @cons _ y _ e q =>
      have hq' : q.IsPath := by simpa [Walk.tail_cons] using hq.isPath_tail
      have ht : ∀ x ∈ q.support, x ∈ insert v (A ∪ B) := fun _ hx =>
        hqs _ (List.mem_cons_of_mem _ hx)
      have hy := (mem_insert.mp (ht _ q.start_mem_support)).resolve_left e.ne.symm
      rcases mem_union.mp hy with hy | hy
      · apply acyclic_of_support ha hq
        intro x hx
        exact (List.mem_cons.mp hx).elim (fun he => mem_insert.mpr (.inl he))
          (h.path q hq' ht hy x)
      · apply acyclic_of_support hb hq
        intro x hx
        exact (List.mem_cons.mp hx).elim (fun he => mem_insert.mpr (.inl he))
          (h.symm.path q hq' (by rw [union_comm]; exact ht) hy x)
  · apply acyclic_of_support (h.forest (forest_sub ha (subset_insert ..))
        (forest_sub hb (subset_insert ..))) hp
    exact fun a hx => (mem_insert.mp (hs a hx)).resolve_left (fun he => hv (he ▸ hx))

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S T A B H X Y : Finset V} {u v w : V}

noncomputable def fsize (G : SimpleGraph V) (S : Finset V) : ℕ :=
  sSup {n | ∃ X ⊆ S, (G.induce X).IsAcyclic ∧ X.card = n}

theorem best (G : SimpleGraph V) (S : Finset V) :
    ∃ X ⊆ S, (G.induce X).IsAcyclic ∧ X.card = fsize G S := by
  apply Nat.sSup_mem (s := {n | ∃ X ⊆ S, (G.induce X).IsAcyclic ∧ X.card = n})
  · exact ⟨0,∅,empty_subset _,leaf_test (by simp),rfl⟩
  · exact ⟨S.card,fun n ⟨X,hx,_,he⟩ => he ▸ card_le_card hx⟩

theorem lower (hx : X ⊆ S) (ha : (G.induce X).IsAcyclic) :
    X.card ≤ fsize G S := by
  apply le_csSup
  · exact ⟨S.card,fun n ⟨Y,hy,_,he⟩ => he ▸ card_le_card hy⟩
  · exact ⟨X,hx,ha,rfl⟩

theorem mono (G : SimpleGraph V) (h : S ⊆ T) : fsize G S ≤ fsize G T := by
  obtain ⟨X,hx,ha,he⟩ := best G S
  exact he ▸ lower (hx.trans h) ha

theorem Apart.add (h : Apart G A B) (hd : Disjoint A B) :
    fsize G A + fsize G B ≤ fsize G (A ∪ B) := by
  obtain ⟨X,hx,ha,he⟩ := best G A
  obtain ⟨Y,hy,hb,he'⟩ := best G B
  have hh := lower (union_subset_union hx hy) ((h.sub hx hy).forest ha hb)
  rwa [card_union_of_disjoint (hd.mono hx hy),he,he'] at hh

theorem grows (h : fsize G A < fsize G (insert v A)) :
    ∃ X ⊆ A, (G.induce (↑(insert v X) : Set V)).IsAcyclic ∧
      X.card = fsize G A ∧ fsize G (insert v A) = X.card + 1 := by
  obtain ⟨Y,hy,ha,he⟩ := best G (insert v A)
  have hv : v ∈ Y := by
    by_contra hn
    have hs : Y ⊆ A := by
      intro y hy'
      exact (mem_insert.mp (hy hy')).resolve_left (fun h' => hn (h' ▸ hy'))
    exact h.not_ge (he ▸ lower hs ha)
  have hs : Y.erase v ⊆ A := by
    intro y hy'
    obtain ⟨hn,h⟩ := mem_erase.mp hy'
    exact (mem_insert.mp (hy h)).resolve_left hn
  have := lower hs (forest_sub ha (erase_subset ..))
  have := card_erase_add_one hv
  exact ⟨_,hs,by rwa [insert_erase hv],by omega,by omega⟩

theorem Apart.add_at (h : Apart G A B) (hd : Disjoint A B)
    (hva : v ∉ A) (hvb : v ∉ B)
    (ha : fsize G A < fsize G (insert v A))
    (hb : fsize G B < fsize G (insert v B)) :
    fsize G (insert v A) + fsize G B ≤ fsize G (insert v (A ∪ B)) := by
  obtain ⟨X,hx,hax,he,he'⟩ := grows ha
  obtain ⟨Y,hy,hby,hf,_⟩ := grows hb
  have hh := lower (insert_subset_insert v (union_subset_union hx hy)) ((h.sub hx hy).join hax hby)
  have hn : v ∉ X ∪ Y := fun h => (mem_union.mp h).elim (fun h' => hva (hx h')) (fun h' => hvb (hy h'))
  rw [card_insert_of_notMem hn,card_union_of_disjoint (hd.mono hx hy)] at hh
  omega

def Edged (G : SimpleGraph V) (S : Finset V) : Prop := ∃ x ∈ S, ∃ y ∈ S, G.Adj x y

def Good (G : SimpleGraph V) (H S : Finset V) : Prop :=
  ∃ P, Covers G S P ∧ P.card + (S ∩ H).card ≤ 2 * fsize G S ∧
    (Edged G S → P.card + (S ∩ H).card < 2 * fsize G S)

def Critical (G : SimpleGraph V) (H S : Finset V) : Prop :=
  ¬ Good G H S ∧ ∀ T ⊂ S, Good G H T

theorem edgeless (h : ¬ Edged G S) : Good G H S := by
  have hf : (G.induce S).IsAcyclic := by
    apply leaf_test
    intro T ht hn
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,fun y hy e => (h ⟨x,ht hx,y,ht hy,e⟩).elim⟩
  obtain ⟨P,I,hp,hi,_,hc⟩ := greedy G S
  have := card_le_card hi
  have := lower Subset.rfl hf
  have hle : (S ∩ H).card ≤ S.card := card_le_card inter_subset_left
  exact ⟨P,hp,by omega,fun e => (h e).elim⟩

theorem Critical.edge (hc : Critical G H S) : Edged G S :=
  by_contra fun h => hc.1 (edgeless h)

variable {P Q : Finset (Finset V)}
theorem piece_sub (hp : Covers G S P) (hx : X ∈ P) : X ⊆ S := by
  rw [← hp.2.1]
  exact fun _ h => mem_biUnion.mpr ⟨X,hx,h⟩

theorem covers_union (hp : Covers G S P) (hq : Covers G T Q) (hd : Disjoint S T) :
    Covers G (S ∪ T) (P ∪ Q) := by
  refine ⟨?_,by rw [union_biUnion,hp.2.1,hq.2.1],?_⟩
  · intro A ha B hb hn
    rcases mem_union.mp ha with h | h <;> rcases mem_union.mp hb with h' | h'
    · exact hp.1 _ h _ h' hn
    · exact hd.mono (piece_sub hp h) (piece_sub hq h')
    · exact hd.symm.mono (piece_sub hq h) (piece_sub hp h')
    · exact hq.1 _ h _ h' hn
  · intro A ha
    exact (mem_union.mp ha).elim (hp.2.2 _) (hq.2.2 _)

theorem weight_sum (H : Finset V) (hd : Disjoint A B) :
    ((A ∪ B) ∩ H).card = (A ∩ H).card + (B ∩ H).card := by
  rw [union_inter_distrib_right,card_union_of_disjoint
    (hd.mono inter_subset_left inter_subset_left)]

theorem Critical.less (hc : Critical G H (A ∪ B)) (hd : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (he : Edged G A ∨ Edged G B ∨ Apart G A B) :
    fsize G (A ∪ B) < fsize G A + fsize G B := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨P,hp,h₁,h₁'⟩ := hc.2 A ⟨subset_union_left,
    fun h => Finset.disjoint_left.mp hd (h (mem_union_right _ hb)) hb⟩
  obtain ⟨Q,hq,h₂,h₂'⟩ := hc.2 B ⟨subset_union_right,
    fun h => Finset.disjoint_left.mp hd ha (h (mem_union_left _ ha))⟩
  have hedge : Edged G A ∨ Edged G B := by
    rcases he with h | h | h
    · exact .inl h
    · exact .inr h
    obtain ⟨x,hx,y,hy,e⟩ := hc.edge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact .inl ⟨x,hx,y,hy,e⟩
    · exact (h x hx y hy e).elim
    · exact (h y hy x hx e.symm).elim
    · exact .inr ⟨x,hx,y,hy,e⟩
  by_contra! hn
  apply hc.1
  have := card_union_le P Q
  refine ⟨_,covers_union hp hq hd,?_,?_⟩
  · rw [weight_sum H hd]; omega
  · intro _
    rw [weight_sum H hd]
    rcases hedge with h | h
    · have := h₁' h; omega
    · have := h₂' h; omega

theorem Critical.link (hc : Critical G H (A ∪ B)) (hd : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty) : ¬ Apart G A B :=
  fun h => (hc.less hd ha hb (.inr (.inr h))).not_ge (h.add hd)
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S T A B H : Finset V} {v : V}

theorem Critical.side_edge (hc : Critical G H (insert v (A ∪ B)))
    (hd : Disjoint A B) (ha : A.Nonempty) (hva : v ∉ A) (hvb : v ∉ B) (h : Apart G A B) :
    Edged G (insert v A) := by
  rw [← union_insert] at hc
  have hdis : Disjoint A (insert v B) := disjoint_insert_right.mpr
    ⟨hva,hd⟩
  by_contra hn
  apply hc.link hdis ha (insert_nonempty ..)
  intro a ha b hb e
  rcases mem_insert.mp hb with rfl | hb
  · exact hn ⟨a,mem_insert_of_mem ha,b,mem_insert_self ..,e⟩
  · exact h _ ha _ hb e

theorem Critical.grow_left (hc : Critical G H (insert v (A ∪ B)))
    (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hva : v ∉ A) (hvb : v ∉ B) (h : Apart G A B) :
    fsize G (A ∪ B) < fsize G (insert v A) + fsize G B ∧
      fsize G A < fsize G (insert v A) := by
  have he := hc.side_edge hd ha hva hvb h
  rw [← insert_union] at hc
  have hh := hc.less (disjoint_insert_left.mpr ⟨hvb,hd⟩) (insert_nonempty ..) hb (.inl he)
  rw [insert_union] at hh
  have := mono G (subset_insert v (A ∪ B))
  have := h.add hd
  omega

theorem Critical.no_cut (hc : Critical G H (insert v (A ∪ B)))
    (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hva : v ∉ A) (hvb : v ∉ B) : ¬ Apart G A B := by
  intro h
  have h₁ := (hc.grow_left hd ha hb hva hvb h).2
  have h₂ := ((show Critical G H (insert v (B ∪ A)) by rwa [union_comm]).grow_left
    hd.symm hb ha hvb hva h.symm).2
  have he := hc.side_edge hd ha hva hvb h
  rw [← insert_union] at hc
  have hh := hc.less (disjoint_insert_left.mpr ⟨hvb,hd⟩) (insert_nonempty ..) hb (.inl he)
  rw [insert_union] at hh
  exact hh.not_ge (h.add_at hd hva hvb h₁ h₂)

def Linked (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ A B, S = A ∪ B → Disjoint A B → A.Nonempty → B.Nonempty → ¬ Apart G A B

theorem Critical.linked (hc : Critical G H S) : Linked G S := by
  rintro A B rfl
  exact hc.link

theorem Critical.erase (hc : Critical G H S) (hv : v ∈ S) : Linked G (S.erase v) := by
  intro A B he hd ha hb
  have h' : S = insert v (A ∪ B) := by rw [← he, insert_erase hv]
  have hn : v ∉ A ∪ B := by rw [← he]; simp
  rw [h'] at hc
  exact hc.no_cut hd ha hb (fun h => hn (mem_union_left _ h)) (fun h => hn (mem_union_right _ h))

theorem Linked.preconnected (h : Linked G S) : (G.induce S).Preconnected := by
  classical
  let K := G.induce (↑S : Set V)
  intro x y
  by_contra hn
  let A := S.filter fun a => ∃ ha : a ∈ S, K.Reachable x ⟨a,ha⟩
  have ha : x.val ∈ A := mem_filter.mpr ⟨x.property,x.property,Reachable.rfl⟩
  have hb : y.val ∈ S \ A := by
    refine mem_sdiff.mpr ⟨y.property,?_⟩
    intro hy
    obtain ⟨_,_,hr⟩ := mem_filter.mp hy
    exact hn hr
  apply h A (S \ A) (union_sdiff_of_subset (filter_subset ..)).symm sdiff_disjoint.symm
    ⟨_,ha⟩ ⟨_,hb⟩
  intro a ha b hb e
  obtain ⟨_,ha,hr⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  have he : K.Adj ⟨a,ha⟩ ⟨b,hb⟩ := e
  exact hb' (mem_filter.mpr ⟨hb,hb,hr.trans he.reachable⟩)

theorem Critical.connected (hc : Critical G H S) : (G.induce S).Connected := by
  obtain ⟨x,hx,_⟩ := hc.edge
  exact (connected_iff _).mpr ⟨hc.linked.preconnected,⟨⟨x,hx⟩⟩⟩

theorem Critical.no_articulation (hc : Critical G H S) (hv : v ∈ S) :
    (G.induce (↑(S.erase v) : Set V)).Connected := by
  obtain ⟨x,hx,y,hy,e⟩ := hc.edge
  refine (connected_iff _).mpr ⟨(hc.erase hv).preconnected,?_⟩
  by_cases h : x = v
  · subst v
    exact ⟨⟨y,mem_erase.mpr ⟨e.ne.symm,hy⟩⟩⟩
  · exact ⟨⟨x,mem_erase.mpr ⟨h,hx⟩⟩⟩
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S : Finset V}

theorem optimal [Fintype V] (G : SimpleGraph V) :
    ∃ P, Covers G univ P ∧ P.card = G.pathCoverNumber := by
  obtain ⟨P,_,hp,_⟩ := greedy G univ
  have hn : {k | ∃ P, P.card = k ∧ G.IsPathCover P}.Nonempty :=
    ⟨_,P,rfl,hp.1,hp.2.1.ge,hp.2.2⟩
  obtain ⟨Q,hq,hd,hsub,hpath⟩ := Nat.sInf_mem hn
  exact ⟨Q,⟨hd,Subset.antisymm (subset_univ _) hsub,hpath⟩,hq⟩

theorem local_cover (G : SimpleGraph V) (S : Finset V) :
    ∃ P, Covers G S P ∧ P.card ≤ (G.induce S).pathCoverNumber := by
  let e := SimpleGraph.Embedding.induce (G := G) (↑S : Set V)
  let f : (↑S : Set V) → V := Subtype.val
  obtain ⟨P,hp,he⟩ := optimal (G.induce S)
  refine ⟨P.image (fun X => X.image f),⟨?_,?_,?_⟩,card_image_le.trans he.le⟩
  · intro X hx Y hy hn
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',he'⟩ := mem_image.mp hy
    have : b = a := Subtype.ext he'
    subst b
    exact Finset.disjoint_left.mp (hp.1 _ ha _ hb (by rintro rfl; contradiction)) ha' hb'
  · rw [image_biUnion]
    change P.biUnion (fun a => (id a).image f) = S
    rw [← biUnion_image,hp.2.1]
    ext x
    exact ⟨fun h => by obtain ⟨a,_,rfl⟩ := mem_image.mp h; exact a.property,
      fun h => mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩⟩
  · intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,p,hpath,rfl⟩ := hp.2.2 A ha
    refine ⟨_,_,p.map e.toHom,hpath.map e.injective,?_⟩
    ext x
    rw [Walk.support_map,mem_image,List.mem_toFinset,List.mem_map]
    simp only [List.mem_toFinset]
    rfl

theorem local_b (hh : (G.induce H).IsBipartite) (S : Finset V) :
    (S ∩ H).card ≤ (G.induce S).largestInducedBipartiteSubgraphSize := by
  obtain ⟨c,hc⟩ := (induce_isBipartite_iff_exists_coloring G H).mp hh
  let T := (univ : Finset (↑S : Set V)).filter (fun x => x.val ∈ H)
  have him : T.image Subtype.val = S ∩ H := by
    ext x
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨u.property,(mem_filter.mp hu).2⟩
    · intro h
      obtain ⟨hs,hh⟩ := mem_inter.mp h
      exact mem_image.mpr ⟨⟨x,hs⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  have he : T.card = (S ∩ H).card := by
    rw [← him, card_image_of_injective _ Subtype.val_injective]
  apply le_csSup
  · exact ⟨Fintype.card (↑S : Set V),fun n ⟨U,_,he'⟩ => he' ▸ card_le_univ U⟩
  · refine ⟨T,(induce_isBipartite_iff_exists_coloring ..).mpr ?_,he⟩
    exact ⟨fun x => c x.val,fun _ ha _ hb e =>
      hc _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 e⟩

theorem local_f (G : SimpleGraph V) (S : Finset V) :
    (G.induce S).largestInducedForestSize ≤ fsize G S := by
  let K := G.induce (↑S : Set V)
  have hm : K.largestInducedForestSize ∈
      { n | ∃ s : Finset (↑S : Set V), (K.induce s).IsAcyclic ∧ s.card = n } := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, leaf_test (by simp), rfl⟩
    · exact ⟨Fintype.card (↑S : Set V), fun n ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩
  obtain ⟨T,ht,he⟩ := hm
  let X := T.image Subtype.val
  have hs : X ⊆ S := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact a.property
  have hmap : ∀ a : (↑X : Set V), ∃ b : (↑T : Set (↑S : Set V)), b.val.val = a.val := by
    intro a
    obtain ⟨b,hb,he⟩ := mem_image.mp a.property
    exact ⟨⟨b,hb⟩,he⟩
  choose f hf using hmap
  let g : (G.induce X) →g (K.induce T) := ⟨f,by
    intro a b hab
    change G.Adj (f a).val.val (f b).val.val
    rw [hf,hf]
    exact hab⟩
  have hg : Function.Injective g := by
    intro a b h
    change f a = f b at h
    exact Subtype.ext (by rw [← hf a,← hf b,h])
  have h := lower hs (ht.comap g hg)
  unfold X at h
  rw [card_image_of_injective _ Subtype.val_injective,he] at h
  exact h

theorem good_of_induced (hh : (G.induce H).IsBipartite)
    (h : (G.induce S).pathCoverNumber + (G.induce S).largestInducedBipartiteSubgraphSize + 1 ≤
      2 * (G.induce S).largestInducedForestSize) : Good G H S := by
  obtain ⟨P,hp,hc⟩ := local_cover G S
  have := local_f G S
  have := local_b hh S
  exact ⟨P,hp,by omega,fun _ => by omega⟩
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {S H : Finset V}

def Bad (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  G.Connected ∧ 1 < Fintype.card V ∧
    2 * G.largestInducedForestSize ≤ G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize

def MinimalBad (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  Bad G ∧ ∀ (W : Type u) [Fintype W] [DecidableEq W] (K : SimpleGraph W),
    Bad K → Fintype.card V ≤ Fintype.card W

theorem minimal_exists (hg : Bad G) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
      MinimalBad K ∧ Fintype.card W ≤ Fintype.card V := by
  classical
  let P := fun n => ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
    Bad K ∧ Fintype.card W = n
  have hn : ∃ n, P n := ⟨_,V,inferInstance,inferInstance,G,hg,rfl⟩
  obtain ⟨W,i,d,K,hk,he⟩ := Nat.find_spec hn
  refine ⟨W,i,d,K,⟨hk,?_⟩,he.le.trans (Nat.find_min' hn ⟨V,_,_,G,hg,rfl⟩)⟩
  intro W' i' d' K' hk'
  exact he.le.trans (Nat.find_min' hn ⟨W',i',d',K',hk',rfl⟩)

theorem minimum_failure (h : ¬ Good G H S) :
    ∃ T ⊆ S, Critical G H T := by
  classical
  let C := S.powerset.filter (fun T => ¬ Good G H T)
  have hC : C.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image C card hC
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp ht
  refine ⟨T,hs,hb,?_⟩
  intro U hu
  by_contra hn
  exact (card_lt_card hu).not_ge (hmin U
    (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans hs),hn⟩))

theorem Critical.bad (hc : Critical G H S) (hh : (G.induce H).IsBipartite) :
    Bad (G.induce S) := by
  refine ⟨hc.connected,?_,?_⟩
  · obtain ⟨x,hx,y,hy,e⟩ := hc.edge
    change 1 < Fintype.card ↥S
    rw [Fintype.card_coe]
    exact one_lt_card.mpr ⟨x,hx,y,hy,e.ne⟩
  · by_contra! hn
    exact hc.1 (good_of_induced hh hn)

theorem MinimalBad.smaller (hm : MinimalBad G) (hh : (G.induce H).IsBipartite)
    (hs : S ⊂ univ) : Good G H S := by
  by_contra hn
  obtain ⟨T,ht,hc⟩ := minimum_failure hn
  have h := hm.2 _ _ (hc.bad hh)
  change Fintype.card V ≤ Fintype.card ↥T at h
  rw [Fintype.card_coe,← card_univ] at h
  exact (card_lt_card hs).not_ge (h.trans (card_le_card ht))

theorem max_bip (G : SimpleGraph V) :
    ∃ H : Finset V, (G.induce H).IsBipartite ∧ H.card = G.largestInducedBipartiteSubgraphSize := by
  apply Nat.sSup_mem (s := {n | ∃ H : Finset V, (G.induce H).IsBipartite ∧ H.card = n})
  · exact ⟨0,∅,(induce_isBipartite_iff_exists_coloring ..).mpr ⟨fun _ => 0,by simp⟩,rfl⟩
  · exact ⟨Fintype.card V,fun n ⟨T,_,he⟩ => he ▸ T.card_le_univ⟩

theorem full (G : SimpleGraph V) : fsize G univ ≤ G.largestInducedForestSize := by
  obtain ⟨X,_,ha,he⟩ := best G univ
  exact he ▸ lower_f ha

theorem MinimalBad.critical (hm : MinimalBad G) (hh : (G.induce H).IsBipartite)
    (he : H.card = G.largestInducedBipartiteSubgraphSize) : Critical G H univ := by
  refine ⟨?_,fun _ hs => hm.smaller hh hs⟩
  rintro ⟨P,hp,_,hlt⟩
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hm.1.2.1
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨y,e⟩ := hm.1.1.preconnected.exists_adj_of_nontrivial x
  have h := hlt ⟨x,mem_univ _,y,mem_univ _,e⟩
  rw [univ_inter,he] at h
  have := cover_le hp
  have := full G
  have := hm.1.2.2
  omega

theorem MinimalBad.no_cut (hm : MinimalBad G) (v : V) :
    (G.induce (↑(univ.erase v) : Set V)).Connected := by
  obtain ⟨H,hh,he⟩ := max_bip G
  exact (hm.critical hh he).no_articulation (mem_univ v)
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {H S T : Finset V} {v : V}

theorem nat_bound_iff (G : SimpleGraph V) :
    (⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize) ↔
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize := by
  rw [Int.ceil_le,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  unfold b
  norm_cast

theorem Bad.fail (hb : Bad G) :
    ¬ ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize :=
  fun h => (hb.2.2).not_gt ((nat_bound_iff G).mp h)

theorem Bad.b_gap (hb : Bad G) :
    G.largestInducedForestSize + 2 ≤ G.largestInducedBipartiteSubgraphSize := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hb.2.1
  have hn : 1 < G.pathCoverNumber :=
    lt_of_not_ge (fun h => hb.fail (traceable hb.1 h))
  have := alpha_bound hb.1
  have := hb.2.2
  rcases path_bound hb.1 with h | h <;> omega

theorem Bad.nontrivial_part (hb : Bad G) (hH : H.card = G.largestInducedBipartiteSubgraphSize)
    (h : (T ∩ H).card ≤ 1) : Edged G (univ \ T) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hb.2.1
  by_contra hn
  have hi : G.IsIndepSet (↑(univ \ T) : Set V) :=
    fun x hx y hy _ e => hn ⟨x,hx,y,hy,e⟩
  have hs : H \ T ⊆ univ \ T := fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
  have := (card_le_card hs).trans hi.card_le_indepNum
  have := alpha_bound hb.1
  have := hb.b_gap
  have he := card_sdiff_add_card_inter H T
  rw [inter_comm] at he
  omega

theorem MinimalBad.remove_path (hm : MinimalBad G)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hp : Piece G T) (hs : (T ∩ H).card ≤ 1) :
    fsize G (univ \ T) = G.largestInducedForestSize ∧
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize ≤
      2 * G.largestInducedForestSize + (T ∩ H).card ∧
    ∃ P, Covers G (univ \ T) P ∧ P.card + 1 ≤ G.pathCoverNumber + (T ∩ H).card := by
  have ht : T.Nonempty := by
    obtain ⟨u,_,p,_,rfl⟩ := hp
    exact ⟨u,List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨P,hP,_,h⟩ := hm.smaller hh (sdiff_ssubset (subset_univ T) ht)
  have h₁ := h (hm.1.nontrivial_part he hs)
  have h₂ := (cover_le (add_piece hP (subset_univ T) hp)).trans (card_insert_le ..)
  have h₃ := weight_sum H (sdiff_disjoint : Disjoint (univ \ T) T)
  rw [sdiff_union_of_subset (subset_univ T),univ_inter] at h₃
  have h₄ := (mono G (subset_univ (univ \ T))).trans (full G)
  have h₅ := hm.1.2.2
  exact ⟨by omega,by omega,P,hP,by omega⟩

theorem MinimalBad.deletion (hm : MinimalBad G) (v : V) :
    (∃ F : Finset V, v ∉ F ∧ (G.induce F).IsAcyclic ∧
      F.card = G.largestInducedForestSize) ∧
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize ≤
      2 * G.largestInducedForestSize + 1 := by
  obtain ⟨H,hh,he⟩ := max_bip G
  have hs : (({v} : Finset V) ∩ H).card ≤ 1 :=
    (card_le_card inter_subset_left).trans (card_singleton _).le
  obtain ⟨hf,hg,_⟩ := hm.remove_path hh he ⟨v,v,.nil,.nil,by simp⟩ hs
  obtain ⟨F,hsub,ha,hf'⟩ := best G (univ \ {v})
  exact ⟨⟨F,fun h => (mem_sdiff.mp (hsub h)).2 (mem_singleton_self v),
    ha,hf'.trans hf⟩,by omega⟩

theorem MinimalBad.outside (hm : MinimalBad G)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hp : Piece G T) (hd : Disjoint T H) :
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize =
      2 * G.largestInducedForestSize ∧
    ∃ P, Covers G (univ \ T) P ∧ P.card + 1 = G.pathCoverNumber := by
  have hs : (T ∩ H).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]
  obtain ⟨_,hg,P,hP,hpc⟩ := hm.remove_path hh he hp (by omega)
  have hr := (cover_le (add_piece hP (subset_univ T) hp)).trans (card_insert_le ..)
  have := hm.1.2.2
  exact ⟨by omega,P,hP,by omega⟩
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
  {H S T X Y : Finset V} {u v x y : V}
  {P : Finset (Finset V)}

theorem begins_mem (h : Begins G S x) : x ∈ S := by
  obtain ⟨_,p,_,rfl⟩ := h
  exact List.mem_toFinset.mpr p.start_mem_support

theorem kept {p : (G ⊔ edge x y).Walk u v} (hp : p.IsPath)
    (h : s(x,y) ∉ p.edges) : Begins G p.support.toFinset u := by
  have hall : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      rcases (sup_adj ..).mp (p.adj_of_mem_edges he) with e | e
      · exact e
      rcases (edge_adj .. |>.mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (h he).elim
      · exact (h (by rwa [Sym2.eq_swap])).elim
  exact ⟨_,p.transfer G hall,hp.transfer hall,by rw [Walk.support_transfer]⟩

theorem edge_split (hs : Piece (G ⊔ edge x y) S) (h : ¬Piece G S) :
    ∃ X Y, Disjoint X Y ∧ S = X ∪ Y ∧ Begins G X x ∧ Begins G Y y := by
  obtain ⟨a,b,p,hp,rfl⟩ := hs
  have hxy : s(x,y) ∈ p.edges := by_contra fun hn => h ⟨a,kept hp hn⟩
  obtain ⟨i,hi,he⟩ := p.mk_mem_edges_iff_exists.mp hxy
  have aux : ∀ {u v}, Tight.Split (G ⊔ edge x y) p.support.toFinset u x y v →
      ∃ X Y, Disjoint X Y ∧ p.support.toFinset = X ∪ Y ∧ Begins G X x ∧ Begins G Y y := by
    rintro u v ⟨l,r,hl,hr,hd,he⟩
    have hx : x ∈ l.support.toFinset := List.mem_toFinset.mpr l.end_mem_support
    have hy : y ∈ r.support.toFinset := List.mem_toFinset.mpr r.start_mem_support
    refine ⟨_,_,hd,he,?_,kept hr (fun h =>
      Finset.disjoint_left.mp hd hx (List.mem_toFinset.mpr (r.fst_mem_support_of_mem_edges h)))⟩
    have hn : s(x,y) ∉ l.reverse.edges := by
      intro h
      have hh := l.reverse.snd_mem_support_of_mem_edges h
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr (by simpa using hh)) hy
    simpa using kept hl.reverse hn
  have hs := Tight.split_at hp i hi
  rw [Sym2.eq_iff] at he
  rcases he with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;> rw [e₁,e₂] at hs
  · exact aux hs
  · exact aux hs.rev

theorem drop_piece (hp : Covers K S P) (ht : T ∈ P) :
    Covers K (S \ T) (P.erase T) := by
  refine ⟨fun _ ha _ hb => hp.1 _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2,
    ?_,fun _ ha => hp.2.2 _ (mem_erase.mp ha).2⟩
  rw [← hp.2.1]
  ext x
  simp only [mem_sdiff,mem_biUnion,id_eq,mem_erase]
  constructor
  · rintro ⟨U,⟨hn,hu⟩,hx⟩
    exact ⟨⟨U,hu,hx⟩,Finset.disjoint_left.mp (hp.1 _ hu _ ht hn) hx⟩
  · rintro ⟨⟨U,hu,hx⟩,hn⟩
    exact ⟨U,⟨by rintro rfl; contradiction,hu⟩,hx⟩

variable [Fintype V]

def Ends (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ P, Covers G univ P ∧ P.card = G.pathCoverNumber ∧
    ∃ X ∈ P, ∃ Y ∈ P, X ≠ Y ∧ Begins G X x ∧ Begins G Y y

theorem restore (h : (G ⊔ edge x y).pathCoverNumber < G.pathCoverNumber) :
    G.pathCoverNumber = (G ⊔ edge x y).pathCoverNumber + 1 ∧ Ends G x y := by
  obtain ⟨P,hp,he⟩ := optimal (G ⊔ edge x y)
  have ht : ∃ T ∈ P, ¬Piece G T := by
    by_contra! h'
    exact h.not_ge ((cover_le (G := G) ⟨hp.1,hp.2.1,h'⟩).trans he.le)
  obtain ⟨T,ht,hbad⟩ := ht
  obtain ⟨X,Y,hd,rfl,hx,hy⟩ := edge_split (hp.2.2 _ ht) hbad
  obtain ⟨hd',hu',hpiece⟩ := drop_piece hp ht
  have hr : Covers G (univ \ (X ∪ Y)) (P.erase (X ∪ Y)) := by
    refine ⟨hd',hu',?_⟩
    intro Z hz
    by_contra hn
    obtain ⟨A,B,_,rfl,ha,_⟩ := edge_split (hpiece _ hz) hn
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    exact Finset.disjoint_left.mp (hp.1 _ hz _ ht hne)
      (mem_union_left _ (begins_mem ha)) (mem_union_left _ (begins_mem hx))
  have hne : X ≠ Y := by
    intro h'
    exact Finset.disjoint_left.mp hd (begins_mem hx) (h' ▸ begins_mem hx)
  have h₂ : Covers G (X ∪ Y) {X,Y} := by
    refine ⟨?_,by simp,?_⟩
    · intro U hu W hw hn
      simp only [mem_insert,mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · contradiction
      · exact hd
      · exact hd.symm
      · contradiction
    · intro U hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨x,hx⟩
      · exact ⟨y,hy⟩
  have hq := covers_union hr h₂ sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ _)] at hq
  have hle := cover_le hq
  have hcard := card_union_le (P.erase (X ∪ Y)) ({X,Y} : Finset (Finset V))
  rw [card_pair hne] at hcard
  have := card_erase_add_one ht
  refine ⟨by omega,_,hq,by omega,X,mem_union_right _ (by simp),Y,mem_union_right _ (by simp),
    hne,hx,hy⟩
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] [Fintype V] {G K : SimpleGraph V}
  {H A B : Finset V} {x y : V}

def Extreme (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  MinimalBad G ∧ ∀ K, G ≤ K → Bad K → K ≤ G

theorem extreme_of_minimum (hm : MinimalBad G) : ∃ K : SimpleGraph V, G ≤ K ∧ Extreme K := by
  classical
  let _ := Fintype.ofFinite (SimpleGraph V)
  let C := univ.filter fun K : SimpleGraph V => G ≤ K ∧ Bad K
  have hC : C.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,hm.1⟩⟩
  obtain ⟨K,hk,hmax⟩ := Finset.exists_maximal hC
  obtain ⟨_,hg,hk⟩ := mem_filter.mp hk
  refine ⟨K,hg,⟨hk,hm.2⟩,?_⟩
  intro L hkl hl
  exact hmax (mem_filter.mpr ⟨mem_univ _,hg.trans hkl,hl⟩) hkl

theorem forest_anti (h : G ≤ K) : K.largestInducedForestSize ≤ G.largestInducedForestSize := by
  have hm : K.largestInducedForestSize ∈
      { n | ∃ s : Finset V, (K.induce s).IsAcyclic ∧ s.card = n } := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, leaf_test (by simp), rfl⟩
    · exact ⟨Fintype.card V, fun n ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩
  obtain ⟨T,ht,he⟩ := hm
  let f : G.induce T →g K.induce T := ⟨id,fun {_ _} e => h e⟩
  exact he ▸ lower_f (ht.comap f Function.injective_id)

theorem b_lower (h : (G.induce H).IsBipartite) :
    H.card ≤ G.largestInducedBipartiteSubgraphSize := by
  apply le_csSup
  · exact ⟨Fintype.card V,fun n ⟨T,_,he⟩ => he ▸ T.card_le_univ⟩
  · exact ⟨H,h,rfl⟩

theorem b_of_parts (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) :
    (G.induce (↑(A ∪ B) : Set V)).IsBipartite := by
  apply (induce_isBipartite_iff_exists_coloring ..).mpr
  refine ⟨fun a => if a ∈ A then 0 else 1,?_⟩
  intro a ha' b hb' e
  dsimp only
  split <;> split
  · exact (ha ‹a ∈ A› ‹b ∈ A› e.ne e).elim
  · decide
  · decide
  · exact (hb ((mem_union.mp ha').resolve_left ‹a ∉ A›)
      ((mem_union.mp hb').resolve_left ‹b ∉ A›) e.ne e).elim

theorem Extreme.allowed (hm : Extreme G) (hn : x ≠ y) (hxy : ¬ G.Adj x y)
    (hb : G.largestInducedBipartiteSubgraphSize ≤
      (G ⊔ edge x y).largestInducedBipartiteSubgraphSize) :
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize = 2 * G.largestInducedForestSize ∧
      Ends G x y := by
  let K := G ⊔ edge x y
  have hle : G ≤ K := le_sup_left
  have hbad := hm.1.1
  have hk : K.pathCoverNumber + K.largestInducedBipartiteSubgraphSize <
      2 * K.largestInducedForestSize := by
    by_contra! h
    have hkg := hm.2 K hle ⟨hbad.1.mono hle,hbad.2.1,h⟩
    exact hxy (hkg ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hn⟩))))
  have hf := forest_anti hle
  have := hbad.2.2
  change G.largestInducedBipartiteSubgraphSize ≤ K.largestInducedBipartiteSubgraphSize at hb
  have hp : K.pathCoverNumber < G.pathCoverNumber := by omega
  obtain ⟨he,hend⟩ := restore hp
  change G.pathCoverNumber = K.pathCoverNumber + 1 at he
  exact ⟨by omega,hend⟩

theorem Extreme.cross (hm : Extreme G) (hd : Disjoint A B) (ha : G.IsIndepSet A)
    (hb : G.IsIndepSet B) (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hx : x ∈ A) (hy : y ∈ B) (hxy : ¬ G.Adj x y) :
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize = 2 * G.largestInducedForestSize ∧
      Ends G x y := by
  have hx' := Finset.disjoint_left.mp hd hx
  have hy' := Finset.disjoint_left.mp hd.symm hy
  apply hm.allowed (x := x) (y := y) (fun h => hx' (h.symm ▸ hy)) hxy
  rw [← he,← card_union_of_disjoint hd]
  apply b_lower
  apply b_of_parts hd
  · intro a ha' b hb' hn e
    rcases (sup_adj ..).mp e with e | e
    · exact ha ha' hb' hn e
    rcases (edge_adj .. |>.mp e).1 with ⟨_,rfl⟩ | ⟨rfl,_⟩ <;> contradiction
  · intro a ha' b hb' hn e
    rcases (sup_adj ..).mp e with e | e
    · exact hb ha' hb' hn e
    rcases (edge_adj .. |>.mp e).1 with ⟨rfl,_⟩ | ⟨_,rfl⟩ <;> contradiction

theorem Extreme.out (hm : Extreme G) (hh : (G.induce H).IsBipartite)
    (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hx : x ∉ H) (hn : x ≠ y) (hxy : ¬ G.Adj x y) : Ends G x y := by
  apply (hm.allowed hn hxy ?_).2
  rw [← he]
  apply b_lower
  obtain ⟨c,hc⟩ := (induce_isBipartite_iff_exists_coloring ..).mp hh
  apply (induce_isBipartite_iff_exists_coloring ..).mpr
  refine ⟨c,?_⟩
  intro a ha b hb e
  rcases (sup_adj ..).mp e with e | e
  · exact hc a ha b hb e
  rcases (edge_adj .. |>.mp e).1 with ⟨rfl,_⟩ | ⟨_,rfl⟩ <;> contradiction
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}

theorem alternating (hd : Disjoint A B) (hc : A.card = B.card)
    (ha : A.Nonempty) (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ a ∈ A, Begins G (A ∪ B) a := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := card_pos.mp (hc ▸ card_pos.mpr (show A.Nonempty from ⟨a,ha⟩) : 0 < B.card)
    have hne := (hall _ ha _ hb).ne
    refine ⟨a,ha,?_⟩
    have hcard : (A.erase a).card = (B.erase b).card := by
      have := card_erase_add_one ha
      have := card_erase_add_one hb
      omega
    rcases (A.erase a).eq_empty_or_nonempty with h | h
    · have ha' : A = {a} := by rw [← insert_erase ha,h]; rfl
      have hb' : B = {b} := by
        rw [h,card_empty,eq_comm,card_eq_zero] at hcard
        rw [← insert_erase hb,hcard]
        rfl
      refine ⟨b,.cons (hall _ ha _ hb) .nil,Walk.IsPath.nil.cons (by simp [hne]),?_⟩
      simp [ha',hb']
    obtain ⟨x,hx,v,p,hp,he⟩ := ih _ (erase_ssubset ha)
      (hd.mono (erase_subset ..) (erase_subset b B)) hcard h (fun _ h₁ _ h₂ =>
        hall _ (mem_erase.mp h₁).2 _ (mem_erase.mp h₂).2)
    have hax := Finset.disjoint_left.mp hd ha
    have hbx := Finset.disjoint_left.mp hd.symm hb
    have ha' : a ∉ p.support := by simpa [← List.mem_toFinset,← he,hax]
    have hb' : b ∉ p.support := by simpa [← List.mem_toFinset,← he,hbx]
    let e := (hall x (mem_erase.mp hx).2 b hb).symm
    refine ⟨v,(p.cons e).cons (hall _ ha _ hb),(hp.cons hb').cons (by simp [hne,ha']),?_⟩
    rw [Walk.support_cons,Walk.support_cons,List.toFinset_cons,List.toFinset_cons,← he]
    ext z
    simp only [mem_union,mem_insert,mem_erase]
    grind

variable [Fintype V]

theorem complete_cross (h : Bad G) (hd : Disjoint A B)
    (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) (hs : A.card ≤ B.card)
    (he : A ∪ B = univ) (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : False := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.2.1
  have hα := alpha_bound h.1
  have hA := ha.card_le_indepNum
  have hB := hb.card_le_indepNum
  have hsum := card_union_of_disjoint hd
  rw [he,card_univ] at hsum
  have hnt : A.Nonempty := by
    by_contra hn
    have ha' : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    rw [ha',empty_union] at he
    obtain ⟨x⟩ := (inferInstance : Nonempty V)
    obtain ⟨y,e⟩ := h.1.preconnected.exists_adj_of_nontrivial x
    subst B
    exact hb (mem_univ _) (mem_univ _) e.ne e
  obtain ⟨Y,hy,hc⟩ := exists_subset_card_eq hs
  have hd' := hd.mono_right hy
  obtain ⟨x,_,hx⟩ := alternating hd' hc.symm hnt (fun a ha b hb => hall a ha b (hy hb))
  obtain ⟨P,I,hp,hi,_,hpc⟩ := greedy G (univ \ (A ∪ Y))
  have h₁ := (cover_le (add_piece hp (subset_univ _) ⟨x,hx⟩)).trans (card_insert_le ..)
  have h₂ := card_sdiff_add_card_eq_card (subset_univ (A ∪ Y))
  rw [card_univ,card_union_of_disjoint hd',hc] at h₂
  have := card_le_card hi
  obtain ⟨H,_,hH⟩ := max_bip G
  have := H.card_le_univ
  have := h.2.2
  omega

theorem Extreme.exact_sum (hm : Extreme G) :
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize = 2 * G.largestInducedForestSize := by
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have hu : (A ∪ B).card = G.largestInducedBipartiteSubgraphSize :=
    (card_union_of_disjoint hd).trans he
  by_cases h : A ∪ B = univ
  · have hh : ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
      intro hall
      rcases le_total A.card B.card with hs | hs
      · exact complete_cross hm.1.1 hd ha hb hs h hall
      · exact complete_cross hm.1.1 hd.symm hb ha hs ((union_comm ..).trans h)
          (fun b hb a ha => (hall a ha b hb).symm)
    push Not at hh
    obtain ⟨a,ha',b,hb',e⟩ := hh
    exact (hm.cross hd ha hb he ha' hb' e).1
  · obtain ⟨x,hx⟩ := not_forall.mp (mt eq_univ_of_forall h)
    exact (hm.1.outside (b_of_parts hd ha hb) hu
      (show Piece G {x} from ⟨x,x,.nil,.nil,by simp⟩) (by simpa using hx)).1
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {X Y Z L R S : Finset V}
  {x y u v a b : V} {P : Finset (Finset V)}

theorem single_cover (h : Piece G S) : Covers G S {S} := by simp [Covers,h]

theorem recombine (hp : Covers G S P) (hx : X ∈ P) (hy : Y ∈ P) (hz : Z ∈ P)
    (hxy : X ≠ Y) (hxz : X ≠ Z) (hyz : Y ≠ Z)
    (hd : Disjoint L R) (he : Z = L ∪ R)
    (hl : Piece G (X ∪ L)) (hr : Piece G (Y ∪ R)) :
    ∃ Q, Covers G S Q ∧ Q.card < P.card := by
  have hy' : Y ∈ P.erase X := mem_erase.mpr ⟨hxy.symm,hy⟩
  have hz' : Z ∈ (P.erase X).erase Y :=
    mem_erase.mpr ⟨hyz.symm,mem_erase.mpr ⟨hxz.symm,hz⟩⟩
  have hrest := drop_piece (drop_piece (drop_piece hp hx) hy') hz'
  have hdis : Disjoint (X ∪ L) (Y ∪ R) := by
    have hs : L ⊆ Z := by rw [he]; exact subset_union_left
    have ht : R ⊆ Z := by rw [he]; exact subset_union_right
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hp.1 X hx Y hy hxy,
      (hp.1 X hx Z hz hxz).mono_right ht⟩,disjoint_union_right.mpr
      ⟨(hp.1 Z hz Y hy hyz.symm).mono_left hs,hd⟩⟩
  let T := (X ∪ L) ∪ (Y ∪ R)
  have ht : T = X ∪ Y ∪ Z := by unfold T; rw [he]; ac_rfl
  have hsub : T ⊆ S := by
    rw [ht]
    exact union_subset (union_subset (piece_sub hp hx) (piece_sub hp hy)) (piece_sub hp hz)
  have hdiff : (((S \ X) \ Y) \ Z) = (S \ T) := by
    rw [ht]
    ext w
    simp only [mem_sdiff,mem_union]
    tauto
  rw [hdiff] at hrest
  have hq := covers_union hrest (covers_union (single_cover hl) (single_cover hr) hdis)
    sdiff_disjoint
  rw [sdiff_union_of_subset hsub] at hq
  refine ⟨_,hq,?_⟩
  have := card_erase_add_one hx
  have := card_erase_add_one hy'
  have := card_erase_add_one hz'
  have hle := card_union_le (((P.erase X).erase Y).erase Z)
    (({X ∪ L} : Finset (Finset V)) ∪ {Y ∪ R})
  have hle' := card_union_le ({X ∪ L} : Finset (Finset V)) {Y ∪ R}
  rw [card_singleton,card_singleton] at hle'
  omega

variable [Fintype V]

def Opt (G : SimpleGraph V) [Fintype V] [DecidableEq V] (P : Finset (Finset V)) : Prop :=
  Covers G univ P ∧ P.card = G.pathCoverNumber

theorem Opt.separate (hp : Opt G P) (hx : X ∈ P) (hy : Y ∈ P) (hn : X ≠ Y)
    (hbx : Begins G X x) (hby : Begins G Y y) : ¬ G.Adj x y := by
  intro e
  obtain ⟨Q,hq,hle⟩ := save_path hp.1 hx hy hn (join_piece (hp.1.1 _ hx _ hy hn) hbx hby e)
  exact hle.not_ge (hp.2.le.trans (cover_le hq))

theorem Opt.same (hp : Opt G P) (hx : X ∈ P) (hy : Y ∈ P) (hn : X ≠ Y)
    (hby : Begins G Y y) (hs : Tight.Split G X x u v b) :
    G.Adj y u → ¬ G.Adj x v := by
  rintro ey ex
  obtain ⟨l,r,hl,hr,hd,he⟩ := hs
  obtain ⟨q,hq,hqq⟩ := Tight.pair hl.reverse hr ex (by simpa using hd)
  have hbu : Begins G X u := ⟨b,q,hq,he.trans (by simpa using hqq)⟩
  exact hp.separate hx hy hn hbu hby ey.symm

theorem Opt.other (hp : Opt G P) (hx : X ∈ P) (hy : Y ∈ P) (hz : Z ∈ P)
    (hxy : X ≠ Y) (hxz : X ≠ Z) (hyz : Y ≠ Z)
    (hbx : Begins G X x) (hby : Begins G Y y)
    (hs : Tight.Split G Z a u v b) : G.Adj x u → ¬ G.Adj y v := by
  rintro ex ey
  obtain ⟨l,r,hl,hr,hd,he⟩ := hs
  have h₁ : Disjoint X l.support.toFinset := (hp.1.1 _ hx _ hz hxz).mono_right
    (by rw [he]; exact subset_union_left)
  have h₂ : Disjoint Y r.support.toFinset := (hp.1.1 _ hy _ hz hyz).mono_right
    (by rw [he]; exact subset_union_right)
  obtain ⟨Q,hq,hle⟩ := recombine hp.1 hx hy hz hxy hxz hyz hd he
    (join_piece h₁ hbx ⟨a,l.reverse,hl.reverse,by simp⟩ ex)
    (join_piece h₂ hby ⟨b,r,hr,rfl⟩ ey)
  exact hle.not_ge (hp.2.le.trans (cover_le hq))
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {x y u v a b : V} {p : G.Walk a b} {c : V → ℕ} {m : ℕ}

theorem telescope (hp : p.IsPath) (g h c : V → ℕ)
    (he : ∀ i, i < p.length → g (p.getVert i) + h (p.getVert (i+1)) + c (p.getVert i) ≤
      1 + c (p.getVert (i+1))) :
    (∑ z ∈ p.support.toFinset, (g z + h z)) + c a ≤ p.length + c b + g b + h a := by
  induction p with
  | nil => simp; omega
  | @cons a b d e p ih =>
    obtain ⟨hp,hn⟩ := (Walk.cons_isPath_iff ..).mp hp
    have ht := ih hp (by
      intro i hi
      simpa using he (i+1) (by simp; omega))
    have h₀ := he 0 (by simp)
    simp at h₀
    rw [Walk.support_cons,List.toFinset_cons,sum_insert (by simpa using hn),Walk.length_cons]
    omega

def Paint (G : SimpleGraph V) (x y : V) (m : ℕ) (c : V → ℕ) : Prop :=
  m ≤ 1 ∧ (∀ z, c z ≤ m) ∧ (∀ z, G.Adj x z → c z = m) ∧
    (∀ z, G.Adj y z → c z = 0) ∧ ∀ u v, G.Adj u v → c u + c v = m

theorem Paint.rev (h : Paint G x y m c) : Paint G y x m (fun a => m - c a) := by
  refine ⟨h.1,fun _ => Nat.sub_le ..,?_,?_,?_⟩
  · intro a ha; simp [h.2.2.2.1 a ha]
  · intro a ha; simp [h.2.2.1 a ha]
  · intro u v e; dsimp only; have := h.2.2.2.2 u v e; omega

theorem Paint.bip (h : G.IsBipartite) (k : G.Coloring (Fin 2)) (hxy : k x ≠ k y) :
    ∃ c, Paint G x y 1 c := by
  refine ⟨fun z => if k z = k x then 0 else 1,le_rfl,?_,?_,?_,?_⟩
  · intro z; dsimp only; split <;> decide
  · intro z e; simp [(k.valid e).symm]
  · intro z e
    have := k.valid e
    simp [show k z = k x by omega]
  · intro u v e
    have := k.valid e
    dsimp only
    split <;> split <;> omega

variable [DecidableRel G.Adj]
def hit (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ := if G.Adj x y then 1 else 0

def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (T : Finset V) :=
  ∑ z ∈ T, (hit G x z + hit G y z)

theorem Paint.forward (h : Paint G x y m c) (e : G.Adj u v)
    (hf : G.Adj y u → ¬ G.Adj x v) :
    (1+m)*hit G y u + (1+m)*hit G x v + c u ≤ 1 + c v := by
  have := h.2.2.2.2 u v e
  have := h.1
  by_cases hy : G.Adj y u
  · have := h.2.2.2.1 u hy
    simp [hit,hy,hf hy]; omega
  by_cases hx : G.Adj x v
  · have := h.2.2.1 v hx
    simp [hit,hx,hy]; omega
  · simp [hit,hx,hy]; omega

theorem Paint.both (h : Paint G x y m c) (e : G.Adj u v)
    (hf : G.Adj y u → ¬ G.Adj x v) (hr : G.Adj x u → ¬ G.Adj y v) :
    hit G y u + m*hit G x u + (hit G x v + m*hit G y v) ≤ 1 := by
  have := h.2.2.2.2 u v e
  have := h.1
  have := h.2.2.2.1 u
  have := h.2.2.2.1 v
  have := h.2.2.1 u
  have := h.2.2.1 v
  unfold hit
  split <;> split <;> split <;> split <;> grind

theorem first_count (hp : p.IsPath) (h : Paint G x y m c)
    (ha : ¬G.Adj x a) (hb : ¬G.Adj y b)
    (hf : ∀ i, i < p.length → G.Adj y (p.getVert i) → ¬G.Adj x (p.getVert (i+1))) :
    (1+m)*contacts G x y p.support.toFinset + 1 ≤ p.support.toFinset.card + m := by
  have hh := telescope hp (fun z => (1+m)*hit G y z) (fun z => (1+m)*hit G x z) c
    (fun i hi => h.forward (p.adj_getVert_succ hi) (hf _ hi))
  have he : hit G y b = 0 := by simp [hit,hb]
  have he' : hit G x a = 0 := by simp [hit,ha]
  simp only [he,he',mul_zero,add_zero,← mul_add,← mul_sum] at hh
  have := h.2.1 b
  rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]
  unfold contacts
  simp only [sum_add_distrib] at hh ⊢
  rw [add_comm (∑ z ∈ _, hit G x z)]
  omega

theorem other_count (hp : p.IsPath) (h : Paint G x y m c)
    (ha : ¬G.Adj x a) (hb : ¬G.Adj y b) (ha' : ¬G.Adj y a) (hb' : ¬G.Adj x b)
    (hf : ∀ i, i < p.length → G.Adj y (p.getVert i) → ¬G.Adj x (p.getVert (i+1)))
    (hr : ∀ i, i < p.length → G.Adj x (p.getVert i) → ¬G.Adj y (p.getVert (i+1))) :
    (1+m)*contacts G x y p.support.toFinset + 1 ≤ p.support.toFinset.card := by
  have hh := telescope hp (fun z => hit G y z + m*hit G x z)
    (fun z => hit G x z + m*hit G y z) (fun _ => 0)
    (fun i hi => h.both (p.adj_getVert_succ hi) (hf _ hi) (hr _ hi))
  have he : hit G y b = 0 := by simp [hit,hb]
  have he' : hit G x a = 0 := by simp [hit,ha]
  have he'' : hit G y a = 0 := by simp [hit,ha']
  have he''' : hit G x b = 0 := by simp [hit,hb']
  simp only [he,he',he'',he''',mul_zero,add_zero] at hh
  rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]
  unfold contacts
  rw [mul_sum]
  apply Nat.add_le_add_right _ 1
  apply le_trans _ hh
  exact sum_le_sum fun z _ => by ring_nf; exact le_rfl
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Finset V} {x y : V} {P : Finset (Finset V)} {c : V → ℕ} {m : ℕ}

theorem Opt.first_count (hp : Opt G P) (hx : X ∈ P) (hy : Y ∈ P) (hxy : X ≠ Y)
    (hbx : Begins G X x) (hby : Begins G Y y) (h : Paint G x y m c) :
    (1+m)*contacts G x y X + 1 ≤ X.card + m := by
  obtain ⟨b,p,hp',rfl⟩ := hbx
  apply Block.first_count hp' h (G.loopless.irrefl x)
    (hp.separate hy hx hxy.symm hby ⟨_,p.reverse,hp'.reverse,by simp⟩)
  intro i hi
  exact hp.same hx hy hxy hby (Tight.split_at hp' i hi)

theorem Opt.third_count (hp : Opt G P) (hx : X ∈ P) (hy : Y ∈ P) (hxy : X ≠ Y)
    (hz : Z ∈ P) (hxz : X ≠ Z) (hyz : Y ≠ Z)
    (hbx : Begins G X x) (hby : Begins G Y y) (h : Paint G x y m c) :
    (1+m)*contacts G x y Z + 1 ≤ Z.card := by
  obtain ⟨a,b,p,hp',rfl⟩ := hp.1.2.2 Z hz
  have ha : Begins G p.support.toFinset a := ⟨b,p,hp',rfl⟩
  have hb : Begins G p.support.toFinset b := ⟨a,p.reverse,hp'.reverse,by simp⟩
  apply other_count hp' h (hp.separate hx hz hxz hbx ha) (hp.separate hy hz hyz hby hb)
    (hp.separate hy hz hyz hby ha) (hp.separate hx hz hxz hbx hb)
  · exact fun i hi => hp.other hy hx hz hxy.symm hyz hxz hby hbx (Tight.split_at hp' i hi)
  · exact fun i hi => hp.other hx hy hz hxy hxz hyz hbx hby (Tight.split_at hp' i hi)

theorem contact_sum (hp : Covers G univ P) (x y : V) :
    (∑ T ∈ P, contacts G x y T) = G.degree x + G.degree y := by
  have hd : (↑P : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hn => hp.1 _ ha _ hb hn
  have hh : ∀ z, ∑ a, hit G z a = G.degree z := by
    intro z
    unfold hit
    rw [← card_filter,← G.card_neighborFinset_eq_degree]
    congr 1
    ext a
    simp
  unfold contacts
  change (∑ T ∈ P, ∑ z ∈ id T, (hit G x z + hit G y z)) = _
  rw [← sum_biUnion hd,hp.2.1,sum_add_distrib,hh,hh]

theorem Ends.degree (he : Ends G x y) (h : Paint G x y m c) :
    (1+m)*(G.degree x + G.degree y) + G.pathCoverNumber ≤ Fintype.card V + 2*m := by
  obtain ⟨P,hp,hcard,X,hx,Y,hy,hxy,hbx,hby⟩ := he
  have hop : Opt G P := ⟨hp,hcard⟩
  have hsum : (∑ Z ∈ P, ((1+m)*contacts G x y Z + 1)) ≤
      ∑ Z ∈ P, (Z.card + (if Z = X then m else 0) + (if Z = Y then m else 0)) := by
    apply sum_le_sum
    intro Z hz
    by_cases h₁ : Z = X
    · subst Z
      simpa [hxy] using hop.first_count hx hy hxy hbx hby h
    by_cases h₂ : Z = Y
    · subst Z
      have hh := hop.first_count hy hx hxy.symm hby hbx h.rev
      have heq : contacts G y x Y = contacts G x y Y := by
        unfold contacts; simp only [sum_add_distrib,add_comm]
      rw [heq] at hh
      simpa [h₁] using hh
    simpa [h₁,h₂] using hop.third_count hx hy hxy hz (Ne.symm h₁) (Ne.symm h₂) hbx hby h
  have hd : (↑P : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hn => hp.1 _ ha _ hb hn
  have hunion : ∑ Z ∈ P, Z.card = Fintype.card V := by
    change (∑ Z ∈ P, (id Z).card) = _
    rw [← card_biUnion hd,hp.2.1,card_univ]
  rw [sum_add_distrib,← mul_sum,contact_sum hp,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    sum_add_distrib,sum_add_distrib,hunion,sum_ite_eq',sum_ite_eq',if_pos hx,if_pos hy] at hsum
  omega

theorem Ends.ore (he : Ends G x y) :
    G.degree x + G.degree y + G.pathCoverNumber ≤ Fintype.card V := by
  have h : Paint G x y 0 (fun _ => 0) := by simp [Paint]
  simpa using he.degree h

theorem Ends.ore_bip (he : Ends G x y) (k : G.Coloring (Fin 2)) (hxy : k x ≠ k y) :
    2*(G.degree x + G.degree y) + G.pathCoverNumber ≤ Fintype.card V + 2 := by
  obtain ⟨c,h⟩ := Paint.bip (G := G) ⟨k⟩ k hxy
  exact he.degree h
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] [Fintype V] {G K : SimpleGraph V}
  {A B S R : Finset V} {x y : V}

def Allowed (A B : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ (x ∈ A → y ∉ A) ∧ (x ∈ B → y ∉ B)

theorem Allowed.symm (h : Allowed A B x y) : Allowed A B y x :=
  ⟨h.1.symm,fun hy hx => h.2.1 hx hy,fun hy hx => h.2.2 hx hy⟩

theorem Allowed.flip (h : Allowed A B x y) : Allowed B A x y :=
  ⟨h.1,h.2.2,h.2.1⟩

theorem pad (hp : Piece G S) (hd : Disjoint R S)
    (h : ∀ a ∈ R, ∀ b, a ≠ b → G.Adj a b) : Piece G (R ∪ S) := by
  induction R using Finset.induction_on with
  | empty => simpa
  | @insert a R hn ih =>
    have hdis := disjoint_insert_left.mp hd
    obtain ⟨x,y,p,hp,he⟩ := ih hdis.2 (fun _ hx => h _ (mem_insert_of_mem hx))
    have ha : a ∉ p.support := by simpa [← List.mem_toFinset,← he,hn,hdis.1]
    have e := h a (mem_insert_self ..) x (by rintro rfl; exact ha p.start_mem_support)
    exact ⟨_,_,p.cons e,hp.cons ha,by rw [insert_union,he]; simp⟩

theorem Bad.sparse_side (h : Bad G) (hd : Disjoint A B)
    (hb : G.IsIndepSet B) (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hs : A.card ≤ B.card) (hle : G.pathCoverNumber ≤ K.pathCoverNumber)
    (hall : ∀ x y, Allowed A B x y → K.Adj x y) : False := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.2.1
  have := alpha_bound h.1
  have := hb.card_le_indepNum
  have := h.b_gap
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hcross : ∀ a ∈ A, ∀ b ∈ B, K.Adj a b := by
    intro a ha b hb
    have h₁ := Finset.disjoint_left.mp hd ha
    have h₂ := Finset.disjoint_left.mp hd.symm hb
    exact hall a b ⟨by rintro rfl; contradiction,fun _ => h₂,fun h => (h₁ h).elim⟩
  obtain ⟨Y,hy,hc⟩ := exists_subset_card_eq hs
  have hd' := hd.mono_right hy
  obtain ⟨x,_,hx⟩ := alternating hd' hc.symm ha (fun a ha b hb => hcross a ha b (hy hb))
  let R := univ \ (A ∪ B)
  have hr : Disjoint R (A ∪ Y) := (show Disjoint R (A ∪ B) from sdiff_disjoint).mono_right
    (union_subset_union Subset.rfl hy)
  have hu : ∀ a ∈ R, ∀ b, a ≠ b → K.Adj a b := by
    intro a ha b hn
    have hnot := (mem_sdiff.mp ha).2
    exact hall a b ⟨hn,fun h => (hnot (mem_union_left _ h)).elim,
      fun h => (hnot (mem_union_right _ h)).elim⟩
  have hp := pad (show Piece K (A ∪ Y) from ⟨x,hx⟩) hr hu
  obtain ⟨P,I,hP,hi,_,hpc⟩ := greedy K (univ \ (R ∪ (A ∪ Y)))
  have h₁ := (cover_le (add_piece hP (subset_univ _) hp)).trans (card_insert_le ..)
  have h₂ := card_sdiff_add_card_eq_card (subset_univ (R ∪ (A ∪ Y)))
  rw [card_union_of_disjoint hr,card_union_of_disjoint hd',hc] at h₂
  have h₃ : R.card + (A ∪ B).card = (univ : Finset V).card :=
    card_sdiff_add_card_eq_card (subset_univ _)
  rw [card_union_of_disjoint hd] at h₃
  have := card_le_card hi
  have := h.2.2
  omega

theorem protect_side (ha : G.IsIndepSet A) (h : x ∈ A → y ∉ A) :
    (G ⊔ edge x y).IsIndepSet A := by
  intro a ha' b hb' hn e
  rcases (sup_adj ..).mp e with e | e
  · exact ha ha' hb' hn e
  rcases (edge_adj .. |>.mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h ha' hb'
  · exact h hb' ha'

theorem Bad.pair (h : Bad G) (hd : Disjoint A B) (ha : G.IsIndepSet A)
    (hb : G.IsIndepSet B) (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize) :
    ∃ K, G ≤ K ∧ G.pathCoverNumber ≤ K.pathCoverNumber ∧ K.IsIndepSet A ∧ K.IsIndepSet B ∧
      ∃ x y, Allowed A B x y ∧ ¬ K.Adj x y ∧ Ends K x y := by
  classical
  let _ := Fintype.ofFinite (SimpleGraph V)
  let C := univ.filter fun K : SimpleGraph V =>
    G ≤ K ∧ G.pathCoverNumber ≤ K.pathCoverNumber ∧ K.IsIndepSet A ∧ K.IsIndepSet B
  have hC : C.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,le_rfl,ha,hb⟩⟩
  obtain ⟨K,hK,hmax⟩ := Finset.exists_maximal hC
  obtain ⟨_,hg,hp,ha',hb'⟩ := mem_filter.mp hK
  have hmiss : ¬ ∀ x y, Allowed A B x y → K.Adj x y := by
    intro hall
    rcases le_total A.card B.card with hs | hs
    · exact h.sparse_side hd hb he hs hp hall
    · exact h.sparse_side hd.symm ha (by omega) hs hp (fun a b h => hall a b h.flip)
  push Not at hmiss
  obtain ⟨x,y,hal,hn⟩ := hmiss
  refine ⟨K,hg,hp,ha',hb',x,y,hal,hn,?_⟩
  have hlt : (K ⊔ edge x y).pathCoverNumber < K.pathCoverNumber := by
    by_contra! h'
    have hk : K ⊔ edge x y ≤ K := hmax (mem_filter.mpr ⟨mem_univ _,hg.trans le_sup_left,
      hp.trans h',protect_side ha' hal.2.1,protect_side hb' hal.2.2⟩) le_sup_left
    exact hn (hk ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hal.1⟩))))
  exact (restore hlt).2
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B : Finset V}

theorem Bad.small_sum (h : Bad G) (hd : Disjoint A B) (ha : G.IsIndepSet A)
    (hb : G.IsIndepSet B) (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize) :
    ∃ x y, Allowed A B x y ∧ ¬G.Adj x y ∧
      G.degree x + G.degree y + 2 * G.largestInducedForestSize ≤
        Fintype.card V + G.largestInducedBipartiteSubgraphSize := by
  classical
  obtain ⟨K,hg,hp,_,_,x,y,hal,hn,hend⟩ := h.pair hd ha hb he
  have := hend.ore
  have := degree_le_of_le (v := x) hg
  have := degree_le_of_le (v := y) hg
  have := h.2.2
  exact ⟨x,y,hal,fun e => hn (hg e),by omega⟩

theorem Bad.bip_sum (h : Bad G) (k : G.Coloring (Fin 2)) :
    ∃ x y, k x ≠ k y ∧ ¬G.Adj x y ∧
      G.degree x + G.degree y + G.largestInducedForestSize ≤ Fintype.card V + 1 := by
  classical
  let A := univ.filter (fun a => k a = 0)
  let B := univ.filter (fun a => k a ≠ 0)
  have hab : A ∪ B = univ := by ext; simp [A,B,Classical.em]
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb =>
    (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have ha : G.IsIndepSet A := fun _ hx _ hy _ h' =>
    k.valid h' ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hb : G.IsIndepSet B := by
    intro x hx y hy _ h'
    have hx := (mem_filter.mp hx).2
    have hy := (mem_filter.mp hy).2
    exact k.valid h' (by omega)
  have hsum := card_union_of_disjoint hd
  rw [hab,card_univ] at hsum
  obtain ⟨H,_,hH⟩ := max_bip G
  have hbip := b_lower (b_of_parts hd ha hb)
  rw [hab,card_univ] at hbip
  have hle := H.card_le_univ
  obtain ⟨K,hg,hp,ha',hb',x,y,hal,hn,hend⟩ := h.pair hd ha hb (by omega)
  let c : K.Coloring (Fin 2) := SimpleGraph.Coloring.mk k (by
    intro u v e heq
    by_cases hu : k u = 0
    · exact ha' (mem_filter.mpr ⟨mem_univ _,hu⟩)
        (mem_filter.mpr ⟨mem_univ _,heq.symm.trans hu⟩) e.ne e
    · exact hb' (mem_filter.mpr ⟨mem_univ _,hu⟩)
        (mem_filter.mpr ⟨mem_univ _,fun h => hu (heq.trans h)⟩) e.ne e)
  have hxy : k x ≠ k y := by
    intro he
    by_cases hx : k x = 0
    · exact hal.2.1 (mem_filter.mpr ⟨mem_univ _,hx⟩)
        (mem_filter.mpr ⟨mem_univ _,he.symm.trans hx⟩)
    · exact hal.2.2 (mem_filter.mpr ⟨mem_univ _,hx⟩)
        (mem_filter.mpr ⟨mem_univ _,fun h => hx (he.trans h)⟩)
  have := hend.ore_bip c hxy
  have := degree_le_of_le (v := x) hg
  have := degree_le_of_le (v := y) hg
  have := h.2.2
  exact ⟨x,y,hxy,fun e => hn (hg e),by omega⟩

variable [Nontrivial V]

theorem of_degree_sum (hc : G.Connected)
    (hd : Disjoint A B) (ha : G.IsIndepSet A)
    (hb : G.IsIndepSet B) (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (h : ∀ x y, Allowed A B x y → ¬G.Adj x y →
      Fintype.card V + G.largestInducedBipartiteSubgraphSize <
        G.degree x + G.degree y + 2 * G.largestInducedForestSize) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! hn
  have hh : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  obtain ⟨x,y,hxy,e,hs⟩ := hh.small_sum hd ha hb he
  exact hs.not_gt (h x y hxy e)

theorem of_bipartite_degree_sum (hc : G.Connected) (k : G.Coloring (Fin 2))
    (h : ∀ x y, k x ≠ k y → ¬G.Adj x y →
      Fintype.card V + 1 < G.degree x + G.degree y + G.largestInducedForestSize) :
    ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! hn
  have hh : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  obtain ⟨x,y,hxy,e,hs⟩ := hh.bip_sum k
  exact hs.not_gt (h x y hxy e)
end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem forest_restrict (G : SimpleGraph V) (S : Finset V) :
    (G.induce S).largestInducedForestSize ≤ G.largestInducedForestSize ∧
    S.card + G.largestInducedForestSize ≤
      Fintype.card V + (G.induce S).largestInducedForestSize := by
  refine ⟨(local_f G S).trans ((mono G (subset_univ S)).trans (full G)),?_⟩
  have hfull : G.largestInducedForestSize ≤ fsize G univ := by
    have hm : G.largestInducedForestSize ∈
        { n | ∃ s : Finset V, (G.induce s).IsAcyclic ∧ s.card = n } := by
      apply Nat.sSup_mem
      · exact ⟨0, ∅, leaf_test (by simp), rfl⟩
      · exact ⟨Fintype.card V, fun n ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩
    obtain ⟨F,hf,he⟩ := hm
    exact he ▸ lower (subset_univ _) hf
  obtain ⟨F,_,hf,he⟩ := best G univ
  let T := (univ : Finset (↑S : Set V)).filter fun s => s.val ∈ F
  have him : T.image Subtype.val = S ∩ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · intro hx
      obtain ⟨hs,hf⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨⟨x,hs⟩,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩
  have hT : T.card = (S ∩ F).card := by
    rw [← him,card_image_of_injective _ Subtype.val_injective]
  let g : ((G.induce S).induce T) →g (G.induce F) :=
    ⟨fun x => ⟨x.val.val,(mem_filter.mp x.property).2⟩,fun {_ _} h => h⟩
  have hi : Function.Injective g := by
    intro x y h
    have he := congrArg (fun z : (↑F : Set V) => z.val) h
    exact Subtype.ext (Subtype.ext he)
  have hle := lower_f (G := G.induce S) (S := T) (hf.comap g hi)
  have := card_union_add_card_inter S F
  have := (S ∪ F).card_le_univ
  omega

def LocalBad (G : SimpleGraph V) [Fintype V] [DecidableEq V] :=
  Bad G ∧ ∀ H : Finset V, (G.induce H).IsBipartite → ∀ S ⊂ (univ : Finset V), Good G H S

theorem Bad.localize (h : Bad G) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
      LocalBad K ∧ K.largestInducedForestSize ≤ G.largestInducedForestSize ∧
      Fintype.card W + G.largestInducedForestSize ≤ Fintype.card V + K.largestInducedForestSize ∧
      Fintype.card W ≤ Fintype.card V := by
  classical
  let P := fun n => ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
    Bad K ∧ K.largestInducedForestSize ≤ G.largestInducedForestSize ∧
      Fintype.card W + G.largestInducedForestSize ≤ Fintype.card V + K.largestInducedForestSize ∧
      Fintype.card W = n
  have hn : ∃ n, P n := ⟨_,V,inferInstance,inferInstance,G,h,le_rfl,le_rfl,rfl⟩
  obtain ⟨W,i,d,K,hk,hf,ht,he⟩ := Nat.find_spec hn
  refine ⟨W,i,d,K,⟨hk,?_⟩,hf,ht,by omega⟩
  intro L hl U hu
  by_contra h
  obtain ⟨T,ht',hc⟩ := minimum_failure h
  obtain ⟨h₁,h₂⟩ := forest_restrict K T
  have hlow := Nat.find_min' hn (show P (Fintype.card ↥T) from ⟨_,_,_,_,hc.bad hl,
    h₁.trans hf,by change Fintype.card ↥T + _ ≤ _; rw [Fintype.card_coe]; omega,rfl⟩)
  rw [← he,Fintype.card_coe,← card_univ] at hlow
  exact (card_lt_card hu).not_ge (hlow.trans (card_le_card ht'))

theorem LocalBad.remove (h : LocalBad G) (v : V)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize) :
    (∃ F : Finset V, v ∉ F ∧ (G.induce F).IsAcyclic ∧ F.card = G.largestInducedForestSize) ∧
    ∃ P, Covers G (univ \ {v}) P ∧ P.card + 1 ≤ G.pathCoverNumber + ({v} ∩ H).card := by
  let T : Finset V := {v}
  have hs : (T ∩ H).card ≤ 1 := (card_le_card inter_subset_left).trans (card_singleton _).le
  obtain ⟨P,hP,_,h'⟩ := h.2 H hh (univ \ T) (sdiff_ssubset (subset_univ T) (singleton_nonempty v))
  have h₁ := h' (h.1.nontrivial_part he hs)
  have h₂ := (cover_le (add_piece hP (subset_univ T) ⟨v,v,.nil,.nil,by simp [T]⟩)).trans
    (card_insert_le ..)
  have h₃ := weight_sum H (sdiff_disjoint : Disjoint (univ \ T) T)
  rw [sdiff_union_of_subset (subset_univ T),univ_inter] at h₃
  have h₄ := (mono G (subset_univ (univ \ T))).trans (full G)
  have h₅ := h.1.2.2
  obtain ⟨F,hsub,ha,hf⟩ := best G (univ \ T)
  refine ⟨⟨F,fun hv => (mem_sdiff.mp (hsub hv)).2 (mem_singleton_self v),ha,by omega⟩,
    P,hP,?_⟩
  change P.card + 1 ≤ G.pathCoverNumber + (T ∩ H).card
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Flow
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V] [Nontrivial V] {F : Finset V}

theorem balanced_cover (hc : G.Connected)
    (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    (hab : A ∪ B = univ) (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hA : (A \ F).card ≤ 3) (hB : (B \ F).card ≤ 3) :
    G.pathCoverNumber + Fintype.card V + 1 ≤ 2 * G.largestInducedForestSize := by
  obtain ⟨a,haF,b,hbF,e⟩ := forest_edge hc hm
  have hor : ∀ x, x ∈ A ∨ x ∈ B := fun x => mem_union.mp (by rw [hab]; simp)
  rcases hor a with h|h
  · have h' := (hor b).resolve_left (fun h' => ha h h' e.ne e)
    exact two_sides hf hm hab hd ha hb (mem_inter.mpr ⟨haF,h⟩) (mem_inter.mpr ⟨hbF,h'⟩) e
      (.inl hB) (.inl hA)
  · have h' := (hor b).resolve_right (fun h' => hb h h' e.ne e)
    exact two_sides hf hm hab hd ha hb (mem_inter.mpr ⟨hbF,h'⟩) (mem_inter.mpr ⟨haF,h⟩) e.symm
      (.inl hB) (.inl hA)

theorem move_leaf [DecidableRel G.Adj]
    (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    (hx : x ∉ F) (hx' : G.degree x ≤ 2) (hy : y ∈ F) (e : G.Adj x y) :
    (G.induce (↑(F.erase y ∪ {x}) : Set V)).IsAcyclic ∧
    (F.erase y ∪ {x}).card = G.largestInducedForestSize := by
  have hi : G.IsIndepSet (↑({x} : Finset V) : Set V) := by simp [isIndepSet_iff]
  have he : ((G.neighborFinset x).erase y).card ≤ 1 := by
    have := card_erase_add_one ((G.mem_neighborFinset ..).mpr e)
    rw [G.card_neighborFinset_eq_degree] at this
    omega
  have h : (G.induce (↑((F \ {y}) ∪ {x}) : Set V)).IsAcyclic := by
    apply attach_leaves hf hi
    intro z hz t ht et w hw ew
    rw [mem_singleton] at hz
    subst z
    exact card_le_one.mp he t (mem_erase.mpr
      ⟨fun h => (mem_sdiff.mp ht).2 (mem_singleton.mpr h),(G.mem_neighborFinset ..).mpr et⟩)
      w (mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw).2 (mem_singleton.mpr h),
        (G.mem_neighborFinset ..).mpr ew⟩)
  rw [sdiff_singleton_eq_erase] at h
  refine ⟨h,?_⟩
  rw [card_union_of_disjoint (by simp [hx]),card_singleton,card_erase_add_one hy,hm]

theorem four_exchange [DecidableRel G.Adj] (hc : G.Connected)
    (hf : (G.induce F).IsAcyclic) (hm : F.card = G.largestInducedForestSize)
    (hab : A ∪ B = univ) (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (ht : Fintype.card V ≤ G.largestInducedForestSize + 4)
    (hx : x ∉ F) (hxa : x ∈ A) (hx' : G.degree x ≤ 2) :
    G.pathCoverNumber + Fintype.card V + 1 ≤ 2 * G.largestInducedForestSize := by
  have hsum : (A \ F).card + (B \ F).card ≤ 4 := by
    rw [← card_union_of_disjoint (hd.mono (sdiff_subset (t := F)) (sdiff_subset (t := F))),
      ← union_sdiff_distrib,hab]
    have h := card_sdiff_add_card_eq_card (subset_univ F)
    rw [card_univ] at h
    omega
  have hxa' : x ∈ A \ F := mem_sdiff.mpr ⟨hxa,hx⟩
  have := card_pos.mpr (show (A \ F).Nonempty from ⟨x,hxa'⟩)
  by_cases h : (A \ F).card ≤ 3
  · exact balanced_cover hc hf hm hab hd ha hb h (by omega)
  have hsub : B ⊆ F := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  obtain ⟨y,e⟩ := hc.preconnected.exists_adj_of_nontrivial x
  have hyn : y ∉ A := fun h' => ha hxa h' e.ne e
  have hyB := (mem_union.mp (show y ∈ A ∪ B by rw [hab]; simp)).resolve_left hyn
  obtain ⟨hf',hm'⟩ := move_leaf hf hm hx hx' (hsub hyB) e
  apply balanced_cover hc hf' hm' hab hd ha hb
  · have hle : A \ (F.erase y ∪ {x}) ⊆ (A \ F).erase x := by
      intro z hz
      simp only [mem_sdiff,mem_union,mem_erase,mem_singleton] at hz ⊢
      grind
    have := card_le_card hle
    have := card_erase_add_one hxa'
    omega
  · have hle : B \ (F.erase y ∪ {x}) ⊆ {y} := by
      intro z hz
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      exact mem_singleton.mpr (by_contra fun h' =>
        hn (mem_union_left _ (mem_erase.mpr ⟨h',hsub hz⟩)))
    exact (card_le_card hle).trans (by simp)

end Wall40R2.Flow
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S T I : Finset V} {a b u v x y : V} {p : G.Walk u v}

theorem two_reps (hs : Piece G T) (ht : T ⊆ S) (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    ∃ P J, Covers G S P ∧ J ⊆ S ∧ G.IsIndepSet J ∧ P.card + 1 ≤ J.card := by
  classical
  let C := S.powerset.filter (fun U => Piece G U ∧ T ⊆ U)
  have hC : C.Nonempty :=
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,hs,Subset.rfl⟩⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image C card hC
  obtain ⟨hu,hp,hsub⟩ := mem_filter.mp hu
  have hUS := mem_powerset.mp hu
  have hstop : ∀ z, Begins G U z → ∀ w ∈ S \ U, ¬ G.Adj z w := by
    rintro z ⟨v,q,hq,he⟩ w hw e
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
    have hw' : w ∉ q.support := by simpa [he] using hn
    have h := hmax (insert w U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hUS),
      ⟨w,v,q.cons e.symm,hq.cons hw',by simp [he]⟩,hsub.trans (subset_insert ..)⟩)
    rw [card_insert_of_notMem hn] at h
    omega
  have hex : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ¬G.Adj a b ∧ Begins G U a ∧ Begins G U b := by
    obtain ⟨r,t,q,hq,rfl⟩ := hp
    by_cases h : G.Adj r t
    · exact ⟨x,hsub hx,y,hsub hy,hne,hxy,all_begins hq h x (hsub hx),
        all_begins hq h y (hsub hy)⟩
    · have hrt : r ≠ t := by
        rintro rfl
        have hcard : 1 < q.support.toFinset.card := one_lt_card.mpr ⟨x,hsub hx,y,hsub hy,hne⟩
        rw [List.toFinset_card_of_nodup hq.support_nodup,Walk.length_support] at hcard
        have := hq.getVert_injOn (x₁ := 0) (x₂ := q.length)
          (Nat.zero_le _) (Nat.le_refl _) (by simp)
        omega
      exact ⟨r,List.mem_toFinset.mpr q.start_mem_support,t,List.mem_toFinset.mpr q.end_mem_support,
        hrt,h,⟨_,q,hq,rfl⟩,⟨_,q.reverse,hq.reverse,by simp⟩⟩
  obtain ⟨a,ha,b,hb,hab,hn,h₁,h₂⟩ := hex
  obtain ⟨P,J,hP,hJ,hi,hc⟩ := greedy G (S \ U)
  have hna : a ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 ha
  have hnb : b ∉ J := fun h => (mem_sdiff.mp (hJ h)).2 hb
  have hbj := insert_ind (x := b) hi (fun z hz => hstop b h₂ z (hJ hz))
  refine ⟨insert U P,insert a (insert b J),add_piece hP hUS hp,
    insert_subset (hUS ha) (insert_subset (hUS hb) (hJ.trans sdiff_subset)),
    insert_ind hbj ?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hn
    · exact hstop a h₁ z (hJ hz)
  · rw [card_insert_of_notMem (show a ∉ insert b J by simp [hab,hna]),card_insert_of_notMem hnb]
    have := card_insert_le U P
    omega

variable [Fintype V] [Nontrivial V]

theorem remainder_bound (hc : G.Connected) (hn : 1 < G.pathCoverNumber)
    (hb : G.largestInducedForestSize < G.largestInducedBipartiteSubgraphSize)
    (hp : p.IsPath) (hm : Maximum G p.support.toFinset)
    (hi : G.IsIndepSet I) (hd : Disjoint I p.support.toFinset) :
    I.card + 4 ≤ G.largestInducedForestSize := by
  have hlen := hm.long hp hc hn hb
  have huv : u ≠ v := by
    intro heq
    have := hp.getVert_injOn (x₁ := 0) (x₂ := p.length)
      (Nat.zero_le _) (Nat.le_refl _) (by simpa using heq)
    omega
  let J := insert u (insert v I)
  have hout : ∀ x ∈ I, x ∉ p.support.toFinset := fun _ h => Finset.disjoint_left.mp hd h
  have hv := insert_ind (x := v) hi (fun y hy =>
    hm.stop ⟨_,p.reverse,hp.reverse,by simp⟩ (hout y hy))
  have hj : Frame G p J := by
    refine ⟨hp,hm,insert_ind hv ?_,by simp [J],by simp [J],?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hm.open_ends hc hn hp rfl
      · exact hm.stop ⟨_,p,hp,rfl⟩ (hout z hz)
    · intro x hx hi
      simp only [J,mem_insert] at hi
      exact hi.imp_right (fun h => h.resolve_right (fun h' => hout x h' (List.mem_toFinset.mpr hx)))
  have hu : u ∉ I := fun h => hout u h (List.mem_toFinset.mpr p.start_mem_support)
  have hv' : v ∉ I := fun h => hout v h (List.mem_toFinset.mpr p.end_mem_support)
  have heq : J.card = I.card + 2 := by
    unfold J; rw [card_insert_of_notMem (by simp [huv,hu]),card_insert_of_notMem hv']
  have := hj.2.2.1.card_le_indepNum
  have := alpha_bound hc
  by_contra! h
  have hf : G.largestInducedForestSize ≤ J.card + 1 := by omega
  rcases hj.universal hc hn hf hlen with h | h
  · have := hj.small hc hn hf h; omega
  · have := hj.rev.small hc hn hf h; omega

theorem gap_three (hc : G.Connected)
    (hg : G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3)
    (hs : Piece G S) (hm : Maximum G S)
    (ht : Piece G T) (hd : Disjoint T S) (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  by_cases hn : G.pathCoverNumber ≤ 1
  · exact traceable hc hn
  by_cases hb : G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize
  · exact gap_two hc (by omega)
  have hsub : T ⊆ univ \ S := fun _ h => mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp hd h⟩
  obtain ⟨P,J,hP,hJ,hi,hc'⟩ := two_reps ht hsub hx hy hne hxy
  have hpc := (cover_le (add_piece hP (subset_univ S) hs)).trans (card_insert_le ..)
  have hd' : Disjoint J S := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (hJ h)).2
  obtain ⟨u,v,p,hp,rfl⟩ := hs
  have := remainder_bound hc (by omega) (by omega) hp hm hi hd'
  apply of_natural
  omega
end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}

theorem five_remainder (hc : G.Connected) (hp : 1 < G.pathCoverNumber)
    (hb : G.largestInducedForestSize < G.largestInducedBipartiteSubgraphSize)
    (hf : G.largestInducedForestSize ≤ 5) {S : Finset V}
    (hs : Piece G S) (hm : Maximum G S) :
    ∀ x, x ∉ S → ∀ y, y ∉ S → x ≠ y → G.Adj x y := by
  intro x hx y hy hn
  by_contra he
  have hi : G.IsIndepSet (↑({x,y} : Finset V) : Set V) := by
    intro a ha b hb h e
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> grind [Adj.symm]
  have hd : Disjoint ({x,y} : Finset V) S := by simp [hx,hy]
  obtain ⟨u,v,p,hq,rfl⟩ := hs
  have hh := remainder_bound hc hp hb hq hm hi hd
  rw [card_pair hn] at hh
  omega
end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

def Route (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  ∃ q : G.Walk x y, q.IsPath ∧ S = q.support.toFinset

theorem Route.start (h : Route G S x y) : Begins G S x := ⟨y,h⟩

theorem Route.rev (h : Route G S x y) : Route G S y x := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q.reverse,hq.reverse,by simp⟩

theorem Route.one (G : SimpleGraph V) (x : V) : Route G {x} x x := ⟨.nil,.nil,by simp⟩

theorem Route.link (h : Route G S x y) (k : Route G T z w) (e : G.Adj y z)
    (hd : Disjoint S T) : Route G (S ∪ T) x w := by
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := k
  exact pair hq hr e hd

theorem Route.mem (h : Route G S x y) : x ∈ S := by
  obtain ⟨q,hq,rfl⟩ := h
  exact List.mem_toFinset.mpr q.start_mem_support

def Linked (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∃ T ⊆ R, Route G T x y

theorem linked_clique (h : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y) : Linked G R := by
  intro x hx y hy
  by_cases he : x = y
  · subst y
    exact ⟨_,singleton_subset_iff.mpr hx,Route.one G x⟩
  exact ⟨_,union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy),
    (Route.one G x).link (Route.one G y) (h x hx y hy he) (by simpa)⟩

theorem two_splits (hp : p.IsPath) {i j : ℕ} (hi : i < j) (hj : j < p.length) :
    ∃ X Y Z, p.support.toFinset = X ∪ Y ∪ Z ∧ Disjoint X Y ∧ Disjoint (X ∪ Y) Z ∧
      Route G X u (p.getVert i) ∧ Route G Y (p.getVert (i+1)) (p.getVert j) ∧
      Route G Z (p.getVert (j+1)) v := by
  have hs := split_at (hp.take j) i (by rw [Walk.take_length,inf_eq_left.mpr hj.le]; exact hi)
  rw [Walk.take_getVert,Walk.take_getVert,inf_eq_right.mpr hi.le,
    inf_eq_right.mpr (show i+1 ≤ j from hi)] at hs
  obtain ⟨l,r,hl,hr,hd,he⟩ := hs
  have hd' : Disjoint (p.take j).support.toFinset (p.drop (j+1)).support.toFinset := by
    rw [Walk.support_take,Walk.drop_support_eq_support_drop_min,min_eq_left hj]
    exact Finset.disjoint_left.mpr fun _ h h' =>
      List.disjoint_take_drop hp.support_nodup (Nat.le_refl (j+1))
        (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  refine ⟨_,_,_,?_,hd,he ▸ hd',⟨l,hl,rfl⟩,⟨r,hr,rfl⟩,⟨p.drop (j+1),hp.drop _,rfl⟩⟩
  rw [← he,Walk.support_take,Walk.drop_support_eq_support_drop_min,min_eq_left hj,
    ← List.toFinset_append,List.take_append_drop]

theorem detour (hp : p.IsPath) (hm : Maximum G p.support.toFinset)
    (hl : Linked G R) (hd : Disjoint R p.support.toFinset)
    {i j : ℕ} (hi : i < j) (hj : j < p.length)
    (hx : x ∈ R) (hy : y ∈ R)
    (ex : G.Adj (p.getVert i) x) (ey : G.Adj (p.getVert j) y) :
    ¬ G.Adj (p.getVert (i+1)) (p.getVert (j+1)) := by
  intro e
  obtain ⟨T,ht,hq⟩ := hl x hx y hy
  obtain ⟨L,M,N,he,hd₁,hd₂,hL,hM,hN⟩ := two_splits hp hi hj
  have hd' := hd.mono_left ht
  rw [he,disjoint_union_right,disjoint_union_right] at hd'
  have h₁ := hL.link hq ex hd'.1.1.symm
  have h₂ := h₁.link hM.rev ey.symm (disjoint_union_left.mpr ⟨hd₁,hd'.1.2⟩)
  rw [disjoint_union_left] at hd₂
  have h₃ := h₂.link hN e (by simp only [disjoint_union_left]; tauto)
  have hle := hm _ ⟨_,h₃.start⟩
  have hu : L ∪ T ∪ M ∪ N = T ∪ p.support.toFinset := by rw [he]; ac_rfl
  rw [hu,card_union_of_disjoint (hd.mono_left ht)] at hle
  have := card_pos.mpr (show T.Nonempty from ⟨x,hq.mem⟩)
  omega

theorem no_succ (hp : p.IsPath) (hm : Maximum G p.support.toFinset)
    (hl : Linked G R) (hd : Disjoint R p.support.toFinset)
    {i : ℕ} (hi : i < p.length) (hx : x ∈ R) (hy : y ∈ R) (ex : G.Adj (p.getVert i) x) :
    ¬ G.Adj (p.getVert (i+1)) y := by
  intro e
  obtain ⟨T,ht,hq⟩ := hl x hx y hy
  obtain ⟨l,r,h₁,h₂,hd',he⟩ := split_at hp i hi
  have hdT := hd.mono_left ht
  rw [he,disjoint_union_right] at hdT
  have hl' : Route G l.support.toFinset u (p.getVert i) := ⟨l,h₁,rfl⟩
  have hr' : Route G r.support.toFinset (p.getVert (i+1)) v := ⟨r,h₂,rfl⟩
  have hh := (hl'.link hq ex hdT.1.symm).link hr' e.symm (disjoint_union_left.mpr ⟨hd',hdT.2⟩)
  have hle := hm _ ⟨_,hh.start⟩
  rw [union_right_comm,← he,card_union_of_disjoint (hd.mono_left ht).symm] at hle
  have := card_pos.mpr (show T.Nonempty from ⟨x,hq.mem⟩)
  omega

theorem attachments [Fintype V] (hp : p.IsPath) (hm : Maximum G p.support.toFinset)
    (hl : Linked G R) (hd : Disjoint R p.support.toFinset)
    (hX : X ⊆ p.support.toFinset) (he : ∀ x ∈ X, ∃ y ∈ R, G.Adj x y)
    (hT : T ⊆ R) (ht : G.IsIndepSet T) :
    X.card + T.card + 1 ≤ G.indepNum := by
  let M := (range p.length).filter fun i => p.getVert i ∈ X
  let Y := M.image fun i => p.getVert (i+1)
  have hout : ∀ z ∈ R, z ∉ p.support.toFinset := fun _ h => Finset.disjoint_left.mp hd h
  have hm' : ∀ i ∈ M, i < p.length ∧ ∃ y ∈ R, G.Adj (p.getVert i) y :=
    fun i h => ⟨mem_range.mp (mem_filter.mp h).1,he _ (mem_filter.mp h).2⟩
  have hx : X ⊆ M.image p.getVert := by
    intro x ha
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp (hX ha))
    have hi' : i < p.length := by
      rcases hi.eq_or_lt with h | h
      · obtain ⟨y,hy,e⟩ := he _ ha
        rw [h, Walk.getVert_length] at e
        exact (hm.stop ⟨_,p.reverse,hp.reverse,by simp⟩ (hout y hy) e).elim
      exact h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',ha⟩,rfl⟩
  have hcard : Y.card = M.card := by
    apply card_image_of_injOn
    intro i hi j hj h
    exact Nat.succ.inj (hp.getVert_injOn (x₁ := i+1) (x₂ := j+1)
      (hm' i hi).1 (hm' j hj).1 h)
  have hy : Y ⊆ p.support.toFinset := by
    intro y h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (p.getVert_mem_support _)
  have hi : G.IsIndepSet Y := by
    intro y h z h' hn e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
    obtain ⟨hi,x,hx,ex⟩ := hm' i hi
    obtain ⟨hj,w,hw,ew⟩ := hm' j hj
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact detour hp hm hl hd hij hj hx hw ex ew e
    · exact hn rfl
    · exact detour hp hm hl hd hij hi hw hx ew ex e.symm
  have hcross : ∀ y ∈ Y, ∀ z ∈ T, ¬ G.Adj y z := by
    intro y h z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hi,x,hx,ex⟩ := hm' i hi
    exact no_succ hp hm hl hd hi hx (hT hz) ex
  have hyt : G.IsIndepSet (↑(Y ∪ T) : Set V) := by
    intro y h z h' hn e
    rcases mem_union.mp h with h|h <;> rcases mem_union.mp h' with h'|h'
    · exact hi h h' hn e
    · exact hcross y h z h' e
    · exact hcross z h' y h e.symm
    · exact ht h h' hn e
  have hu : G.IsIndepSet (↑(insert u (Y ∪ T)) : Set V) := by
    apply insert_ind hyt
    intro y h e
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,x,hx,ex⟩ := hm' i hi
      obtain ⟨l,r,h₁,h₂,hdis,heq⟩ := split_at hp i hi
      obtain ⟨q,hq,hh⟩ := pair h₁.reverse h₂ e (by simpa using hdis)
      exact hm.stop ⟨_,q,hq,heq.trans (by simpa using hh)⟩ (hout x hx) ex
    · exact hm.stop ⟨_,p,hp,rfl⟩ (hout y (hT h)) e
  have hun : u ∉ Y ∪ T := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,heq⟩ := mem_image.mp h
      have := hp.getVert_injOn (x₁ := i+1) (x₂ := 0) (hm' i hi).1 (Nat.zero_le _)
        (by simpa using heq)
      omega
    · exact hout _ (hT h) (List.mem_toFinset.mpr p.start_mem_support)
  have hf := hu.card_le_indepNum
  rw [card_insert_of_notMem hun,card_union_of_disjoint (hd.symm.mono hy hT),hcard] at hf
  have := (card_le_card hx).trans card_image_le
  omega

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V]

theorem two_common (hi : G.IsIndepSet A) (hf : G.largestInducedForestSize ≤ A.card + 1)
    (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) (hn : ¬G.Adj x y) :
    ∃ z ∈ A, ∃ w ∈ A, z ≠ w ∧ G.Adj x z ∧ G.Adj y z ∧ G.Adj x w ∧ G.Adj y w := by
  have aux : ∀ v, ∃ z ∈ A, z ≠ v ∧ G.Adj x z ∧ G.Adj y z := by
    intro v
    by_contra! h
    have hxy : G.IsIndepSet (↑({x,y} : Finset V) : Set V) := by
      intro a ha b hb hab e
      simp only [mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> grind [Adj.symm]
    apply (pair_large hf hx hy hne).not_ge
    apply one_exception hxy hi v
    intro z hz hv a ha ea b hb eb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (h z hz hv ea.symm eb.symm).elim
    · exact (h z hz hv eb.symm ea.symm).elim
    · rfl
  obtain ⟨z,hz,_,ex,ey⟩ := aux x
  obtain ⟨w,hw,hn,ex',ey'⟩ := aux z
  exact ⟨z,hz,w,hw,hn.symm,ex,ey,ex',ey'⟩

def Separates (G : SimpleGraph V) (R X : Finset V) : Prop :=
  ∀ x ∈ R, ∀ y, G.Adj x y → y ∈ R ∨ y ∈ X

theorem cut_pair (hi : G.IsIndepSet A) (hf : G.largestInducedForestSize ≤ A.card + 1)
    (h : Separates G R X) (hx : x ∈ R) (hx' : x ∉ A)
    (hy : y ∉ R ∪ X) (hy' : y ∉ A) :
    2 ≤ (X ∩ A).card := by
  have hn : x ≠ y := by rintro rfl; exact hy (mem_union_left _ hx)
  have he : ¬G.Adj x y := fun e => hy (mem_union.mpr (h _ hx _ e))
  obtain ⟨z,hz,w,hw,hne,e₁,e₂,e₃,e₄⟩ := two_common hi hf hx' hy' hn he
  have aux : ∀ z, G.Adj x z → G.Adj y z → z ∈ X := fun z ex ey =>
    (h _ hx _ ex).resolve_left (fun hz => hy (mem_union.mpr (h _ hz _ ey.symm)))
  exact one_lt_card.mpr ⟨z,mem_inter.mpr ⟨aux z e₁ e₂,hz⟩,w,mem_inter.mpr ⟨aux w e₃ e₄,hw⟩,hne⟩

theorem cut_side (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) (hd : Disjoint A B)
    (hf : G.largestInducedForestSize ≤ A.card + 1)
    (hf' : G.largestInducedForestSize ≤ B.card + 1)
    (h : Separates G R X) (hx : X.card ≤ 3)
    (hma : ¬ A ⊆ R ∪ X) (hmb : ¬ B ⊆ R ∪ X) :
    R ⊆ A ∨ R ⊆ B := by
  by_contra! hn
  obtain ⟨x,hxR,hxa⟩ := not_subset.mp hn.1
  obtain ⟨y,hyR,hyb⟩ := not_subset.mp hn.2
  obtain ⟨z,hza,hz⟩ := not_subset.mp hma
  obtain ⟨w,hwb,hw⟩ := not_subset.mp hmb
  have := cut_pair ha hf h hxR hxa hw (Finset.disjoint_left.mp hd.symm hwb)
  have := cut_pair hb hf' h hyR hyb hz (Finset.disjoint_left.mp hd hza)
  have := (separated_count hd X).le.trans (card_le_card inter_subset_left)
  omega

theorem misses_clique (hi : G.IsIndepSet A)
    (hc : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y)
    (hsize : X.card + 1 < A.card) : ¬ A ⊆ R ∪ X := by
  intro hh
  have h₁ : (A ∩ R).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    exact by_contra fun hn => hi hx hy hn (hc x hx' y hy' hn)
  have h₂ : A \ R ⊆ X := fun _ hz =>
    (mem_union.mp (hh (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2
  have := card_le_card h₂
  have := card_sdiff_add_card_inter A R
  omega

def TwinGate (G : SimpleGraph V) (a : V) (B : Finset V) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ (∀ z, G.Adj a z → z = x ∨ z = y) ∧
    ∀ z, z ∉ B → G.Adj z x ∧ G.Adj z y

theorem gate (hi : G.IsIndepSet B) (hf : G.largestInducedForestSize ≤ B.card + 1)
    (ha : a ∉ B) (hx : X.card ≤ 2) (hh : ∀ y, G.Adj a y → y ∈ X)
    (hz : z ∉ B) (hz' : z ∉ insert a X) : TwinGate G a B := by
  have hne : a ≠ z := by rintro rfl; exact hz' (mem_insert_self ..)
  have hn : ¬G.Adj a z := fun e => hz' (mem_insert_of_mem (hh _ e))
  obtain ⟨u,hu,v,hv,huv,eu,_,ev,_⟩ := two_common hi hf ha hz hne hn
  have he : X = {u,v} := (eq_of_subset_of_card_le
    (insert_subset (hh _ eu) (singleton_subset_iff.mpr (hh _ ev))) (by rwa [card_pair huv])).symm
  have hs : ∀ b, G.Adj a b → b = u ∨ b = v := by
    intro b e
    have := hh b e
    simpa [he] using this
  refine ⟨u,hu,v,hv,huv,hs,?_⟩
  intro b hb
  by_cases h : a = b
  · subst b; exact ⟨eu,ev⟩
  have hn' : ¬ G.Adj a b := fun e => hb ((hs _ e).elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv))
  obtain ⟨r,_,s,_,hrs,er,er',es,es'⟩ := two_common hi hf ha hb h hn'
  rcases hs r er with rfl|rfl <;> rcases hs s es with h|h <;> grind

theorem gate_side (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) (hd : Disjoint A B)
    (hf' : G.largestInducedForestSize ≤ B.card + 1)
    (h : Separates G R X) (hx : X.card ≤ 2)
    (hne : R.Nonempty) (hc : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y)
    (hma : ¬ A ⊆ R ∪ X) (hr : R ⊆ A) :
    ∃ a ∈ A, R = {a} ∧ TwinGate G a B := by
  obtain ⟨a,haR⟩ := hne
  have hh : ∀ y, G.Adj a y → y ∈ X := fun y e =>
    (h _ haR _ e).resolve_left (fun h' => ha (hr haR) (hr h') e.ne e)
  obtain ⟨z,hza,hz⟩ := not_subset.mp hma
  have he : R = {a} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨haR,fun b hbR => by_contra fun hn =>
      ha (hr hbR) (hr haR) hn (hc b hbR a haR hn)⟩
  exact ⟨a,hr haR,he,gate hb hf' (Finset.disjoint_left.mp hd (hr haR)) hx hh
    (Finset.disjoint_left.mp hd hza) (by simpa [he] using hz)⟩

theorem cut_clique (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) (hd : Disjoint A B)
    (hf : G.largestInducedForestSize ≤ A.card + 1)
    (hf' : G.largestInducedForestSize ≤ B.card + 1)
    (h : Separates G R X) (hx : X.card ≤ 2)
    (hne : R.Nonempty) (hc : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y)
    (h₁ : 4 ≤ A.card) (h₂ : 4 ≤ B.card) :
    (∃ a ∈ A, R = {a} ∧ TwinGate G a B) ∨ (∃ b ∈ B, R = {b} ∧ TwinGate G b A) := by
  have hma := misses_clique (X := X) ha hc (by omega)
  have hmb := misses_clique (X := X) hb hc (by omega)
  rcases cut_side ha hb hd hf hf' h (by omega) hma hmb with h'|h'
  · exact .inl (gate_side ha hb hd hf' h hx hne hc hma h')
  · exact .inr (gate_side hb ha hd.symm hf h hx hne hc hmb h')

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

theorem extend_through (ht : Piece G T) (hs : T ⊆ S) :
    ∃ U ⊆ S, T ⊆ U ∧ Piece G U ∧
    ∀ x, Begins G U x → ∀ y ∈ S \ U, ¬ G.Adj x y := by
  classical
  let C := S.powerset.filter (fun U => Piece G U ∧ T ⊆ U)
  have hC : C.Nonempty := ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hs,ht,Subset.rfl⟩⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image C card hC
  obtain ⟨hu,hp,hsub⟩ := mem_filter.mp hu
  have hUS := mem_powerset.mp hu
  refine ⟨U,hUS,hsub,hp,?_⟩
  rintro x ⟨v,q,hq,hq'⟩ w hw e
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
  have hw' : w ∉ q.support := by simpa [hq'] using hn
  have h := hmax (insert w U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hUS),
    ⟨w,v,q.cons e.symm,hq.cons hw',by simp [hq']⟩,hsub.trans (subset_insert ..)⟩)
  rw [card_insert_of_notMem hn] at h
  omega

theorem many_ends (hs : Piece G S) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hn : ¬ G.Adj x y) :
    ∃ r ∈ S, ∃ t ∈ S, r ≠ t ∧ ¬ G.Adj r t ∧ Begins G S r ∧ Begins G S t := by
  obtain ⟨r,t,q,hq,rfl⟩ := hs
  by_cases h : G.Adj r t
  · exact ⟨x,hx,y,hy,hne,hn,all_begins hq h _ hx,all_begins hq h _ hy⟩
  have hrt : r ≠ t := by
    rintro rfl
    have hcard : 1 < q.support.toFinset.card := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
    rw [List.toFinset_card_of_nodup hq.support_nodup,Walk.length_support] at hcard
    have := hq.getVert_injOn (x₁ := 0) (x₂ := q.length)
      (Nat.zero_le _) (Nat.le_refl _) (by simp)
    omega
  exact ⟨r,List.mem_toFinset.mpr q.start_mem_support,t,List.mem_toFinset.mpr q.end_mem_support,
    hrt,h,⟨_,q,hq,rfl⟩,⟨_,q.reverse,hq.reverse,by simp⟩⟩

theorem rotate_into (hp : p.IsPath)
    (hz : z ∈ p.support.toFinset) (ez : G.Adj u z) (hn : z ≠ p.getVert 1) :
    ∃ w ∈ p.support.toFinset, w ≠ u ∧ w ≠ v ∧ Begins G p.support.toFinset w := by
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
  have hi' : i ≠ 0 := by rintro rfl; exact ez.ne (by simp)
  have hi'' : i ≠ 1 := by rintro rfl; exact hn rfl
  have hs := split_at hp (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hs
  obtain ⟨l,r,h₁,h₂,hd,he⟩ := hs
  obtain ⟨q,hq,hh⟩ := pair h₁.reverse h₂ ez (by simpa using hd)
  refine ⟨p.getVert (i-1),List.mem_toFinset.mpr (p.getVert_mem_support _),?_,?_,
    _,q,hq,he.trans (by simpa using hh)⟩
  · intro h
    have := hp.getVert_injOn (x₁ := i-1) (x₂ := 0) (by change i-1 ≤ _; omega)
      (Nat.zero_le _) (by simpa using h)
    omega
  · intro h
    have := hp.getVert_injOn (x₁ := i-1) (x₂ := p.length) (by change i-1 ≤ _; omega)
      (Nat.le_refl _) (by simpa using h)
    omega

theorem exposed (hs : Piece G S)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hb : ∀ z ∈ S, z ∈ B → z = x ∨ z = y)
    (h : ∀ z ∈ S, z ∈ B → ∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ G.Adj z r ∧ G.Adj z s) :
    ∃ z ∈ S, z ∉ B ∧ Begins G S z := by
  obtain ⟨u,v,p,hp,rfl⟩ := hs
  have hr : Route G p.support.toFinset u v := ⟨p,hp,rfl⟩
  by_cases hu : u ∈ B
  · by_cases hv : v ∈ B
    · have huv : u ≠ v := by
        rintro rfl
        have hcard : 1 < p.support.toFinset.card := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
        rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support] at hcard
        have := hp.getVert_injOn (x₁ := 0) (x₂ := p.length)
          (Nat.zero_le _) (Nat.le_refl _) (by simp)
        omega
      obtain ⟨r,hr',s,hs',hrs,er,es⟩ := h u hr.mem hu
      have he : ∃ z ∈ p.support.toFinset, G.Adj u z ∧ z ≠ p.getVert 1 := by
        by_cases he : r = p.getVert 1
        · exact ⟨s,hs',es,by grind⟩
        exact ⟨r,hr',er,he⟩
      obtain ⟨z,hz,ez,hz'⟩ := he
      obtain ⟨w,hw,hwu,hwv,hbeg⟩ := rotate_into hp hz ez hz'
      refine ⟨w,hw,?_,hbeg⟩
      intro h'
      have := hb w hw h'
      have := hb u hr.mem hu
      have := hb v hr.rev.mem hv
      grind
    · exact ⟨v,hr.rev.mem,hv,hr.rev.start⟩
  · exact ⟨u,hr.mem,hu,hr.start⟩

theorem clique_piece (hne : S.Nonempty) (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    Piece G S := by
  obtain ⟨T,ht,hp,hs⟩ := longest G hne
  suffices he : S ⊆ T by rwa [Subset.antisymm he ht]
  obtain ⟨u,v,q,hq,rfl⟩ := hp
  have hu := List.mem_toFinset.mpr q.start_mem_support
  intro z hz
  by_contra hn
  exact hs u ⟨v,q,hq,rfl⟩ z (mem_sdiff.mpr ⟨hz,hn⟩) (hc u (ht hu) z hz
    (fun h => hn (h ▸ hu)))

theorem last_clique [Fintype V] (hal : G.indepNum ≤ 4) (ha : a ∉ S)
    (ha' : ∀ z ∈ S, ¬ G.Adj a z) (ht : T ⊆ S) (hp : Piece G T)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) (hn : ¬G.Adj x y)
    (hstop : ∀ z, Begins G T z → ∀ w ∈ S \ T, ¬ G.Adj z w) :
    ∀ z ∈ S \ T, ∀ w ∈ S \ T, z ≠ w → G.Adj z w := by
  intro z hz w hw hzw
  by_contra h'
  obtain ⟨r,hr,t,ht',hrt,hn',hbr,hbt⟩ := many_ends hp hx hy hne hn
  have hi : G.IsIndepSet (↑({z,w} : Finset V) : Set V) := by
    intro x hx y hy _ e
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind [Adj.symm]
  have hj := insert_ind (x := t) hi (by
    intro v hv; simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hstop t hbt _ hz
    · exact hstop t hbt _ hw)
  have hk := insert_ind (x := r) hj (by
    intro v hv; simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact hn'
    · exact hstop r hbr _ hz
    · exact hstop r hbr _ hw)
  have hs : ({r,t,z,w} : Finset V) ⊆ S := insert_subset (ht hr)
    (insert_subset (ht ht') (insert_subset (mem_sdiff.mp hz).1
    (singleton_subset_iff.mpr (mem_sdiff.mp hw).1)))
  have hh := (insert_ind (x := a) hk (fun v hv => ha' v (hs hv))).card_le_indepNum
  have hu : a ∉ ({r,t,z,w} : Finset V) := fun h => ha (hs h)
  have hz' := (mem_sdiff.mp hz).2
  have hw' := (mem_sdiff.mp hw).2
  rw [card_insert_of_notMem hu,card_insert_of_notMem (by simp; grind),
    card_insert_of_notMem (by simp; grind),card_pair hzw] at hh
  omega

variable [Fintype V]

theorem bridge_cover (he : S = univ \ ({x,a,y} : Finset V)) (ht : T ⊆ S)
    (hx : G.Adj a x) (hy : G.Adj a y) (hne : x ≠ y)
    (hbeg : Begins G T u) (ex : G.Adj u x)
    (hc : ∀ z ∈ S \ T, ∀ w ∈ S \ T, z ≠ w → G.Adj z w)
    (ey : ∀ z ∈ S \ T, G.Adj z y) :
    G.pathCoverNumber ≤ 1 := by
  let D := ({x,a,y} : Finset V)
  have hd : Route G D x y :=
    ⟨.cons hx.symm (.cons hy .nil),by simp [Walk.cons_isPath_iff,hx.ne.symm,hne,hy.ne],by simp [D]⟩
  have hdis : Disjoint S D := he.symm ▸ (sdiff_disjoint : Disjoint (univ \ D) D)
  obtain ⟨v,q,hq,hq'⟩ := hbeg
  have hu : Route G T u v := ⟨q,hq,hq'⟩
  have hj := hu.rev.link hd ex (hdis.mono_left ht)
  have heq : T ∪ D ∪ (S \ T) = univ := by
    rw [union_right_comm,union_sdiff_of_subset ht,he]
    exact sdiff_union_of_subset (subset_univ D)
  apply path_full
  rw [← heq]
  rcases (S \ T).eq_empty_or_nonempty with h|h
  · rw [h,union_empty]
    exact ⟨_,hj.start⟩
  obtain ⟨z,w,r,hr,hr'⟩ := clique_piece h hc
  have hz : Route G (S \ T) z w := ⟨r,hr,hr'⟩
  have hdis' : Disjoint (T ∪ D) (S \ T) :=
    disjoint_union_left.mpr ⟨sdiff_disjoint.symm,hdis.symm.mono_right sdiff_subset⟩
  exact ⟨_,(hj.link hz (ey z hz.mem).symm hdis').start⟩

set_option maxHeartbeats 600000 in
theorem trace_gate (hal : G.indepNum ≤ 4) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hd : Disjoint A B) (hf : G.largestInducedForestSize ≤ A.card + 1)
    (hB : B.card = 4) (ha' : a ∈ A) (hg : TwinGate G a B) :
    G.pathCoverNumber ≤ 1 := by
  obtain ⟨x,hx,y,hy,hxy,honly,hall⟩ := hg
  let S := univ \ ({x,a,y} : Finset V)
  have haB := Finset.disjoint_left.mp hd ha'
  have ax := (hall a haB).1
  have ay := (hall a haB).2
  have hS : ∀ z, z ∈ S ↔ z ≠ x ∧ z ≠ a ∧ z ≠ y := by simp [S]
  have hpair : ({x,y} : Finset V) ⊆ B := insert_subset hx (singleton_subset_iff.mpr hy)
  have hm : (B \ {x,y}).card = 2 := by
    have h := card_sdiff_add_card_eq_card hpair
    rw [card_pair hxy] at h
    omega
  obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp hm
  have hB' : ∀ z, z ∈ B ∧ z ∈ S ↔ z = b ∨ z = c := by
    intro z
    rw [← mem_singleton (a := c) (b := z),← mem_insert,← he]
    simp only [mem_sdiff,mem_insert,mem_singleton,hS]
    grind
  obtain ⟨hbB,hbS⟩ := (hB' b).mpr (.inl rfl)
  obtain ⟨hcB,hcS⟩ := (hB' c).mpr (.inr rfl)
  obtain ⟨r,hr,s,hs,hrs,ebr,ecr,ebs,ecs⟩ := two_common ha hf
    (Finset.disjoint_left.mp hd.symm hbB) (Finset.disjoint_left.mp hd.symm hcB)
    hbc (hb hbB hcB hbc)
  have haux : ∀ z ∈ A, G.Adj b z → z ∈ S := by
    intro z hz ez
    have hzB := Finset.disjoint_left.mp hd hz
    apply (hS z).mpr
    refine ⟨by grind,?_,by grind⟩
    rintro rfl
    exact (honly b ez.symm).elim ((hS b).mp hbS).1 ((hS b).mp hbS).2.2
  let L := ({b,r,c,s} : Finset V)
  have hL : Piece G L := by
    have hbs := ebs.ne
    exact ⟨b,s,.cons ebr (.cons ecr.symm (.cons ecs .nil)),by
      simp [Walk.cons_isPath_iff,ebr.ne,hbc,hbs,ecr.ne.symm,hrs,ecs.ne],by simp [L]⟩
  have hLS : L ⊆ S := insert_subset hbS (insert_subset (haux _ hr ebr)
    (insert_subset hcS (singleton_subset_iff.mpr (haux _ hs ebs))))
  obtain ⟨U,hu,hlu,hp,hstop⟩ := extend_through hL hLS
  have hbu : b ∈ U := hlu (by simp [L])
  have hcu : c ∈ U := hlu (by simp [L])
  have hru : r ∈ U := hlu (by simp [L])
  have hsu : s ∈ U := hlu (by simp [L])
  have hN : ∀ z ∈ U, z ∈ B → z = b ∨ z = c :=
    fun z hz hz' => (hB' z).mp ⟨hz',hu hz⟩
  have hh : ∀ z ∈ U, z ∈ B → ∃ t ∈ U, ∃ w ∈ U, t ≠ w ∧ G.Adj z t ∧ G.Adj z w := by
    intro z hz hz'
    refine ⟨r,hru,s,hsu,hrs,?_⟩
    rcases hN z hz hz' with rfl|rfl
    · exact ⟨ebr,ebs⟩
    · exact ⟨ecr,ecs⟩
  obtain ⟨u,_,hun,hbeg⟩ := exposed hp hbu hcu hbc hN hh
  have hnot : ∀ z ∈ S, ¬ G.Adj a z := fun z hz e =>
    (honly z e).elim ((hS z).mp hz).1 ((hS z).mp hz).2.2
  apply bridge_cover (S := S) rfl hu ax ay hxy hbeg (hall u hun).1
    (last_clique hal (by simp [S]) hnot hu hp hbu hcu hbc (hb hbB hcB hbc) hstop)
  intro z hz
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  apply (hall z ?_).2
  intro hzB
  rcases (hB' z).mp ⟨hzB,hz⟩ with rfl | rfl <;> contradiction

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V]

theorem boundary (hp : p.IsPath) (hm : Maximum G p.support.toFinset)
    (hl : Linked G R) (hd : Disjoint R p.support.toFinset)
    (he : ∀ x ∈ R, ∀ y, G.Adj x y → y ∈ R ∨ y ∈ p.support.toFinset)
    (ht : T ⊆ R) (hi : G.IsIndepSet T) :
    ∃ X : Finset V, Separates G R X ∧ X.card + T.card + 1 ≤ G.indepNum := by
  classical
  let X := p.support.toFinset.filter (fun y => ∃ x ∈ R, G.Adj y x)
  refine ⟨X,?_,attachments hp hm hl hd (filter_subset ..) (fun _ h => (mem_filter.mp h).2) ht hi⟩
  intro x hx y e
  exact (he x hx y e).imp_right (fun hy => mem_filter.mpr ⟨hy,x,hx,e.symm⟩)

variable [Nontrivial V]

theorem four_sides (hc : G.Connected) (hf : G.largestInducedForestSize ≤ 5)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hA : A.card = 4) (hB : B.card = 4) : G.pathCoverNumber ≤ 1 := by
  by_contra! hn
  have ha' := alpha_bound hc
  have hal : G.indepNum ≤ 4 := by omega
  have hbig : G.largestInducedForestSize < G.largestInducedBipartiteSubgraphSize := by
    have hlea : (A ∪ B).card ≤ G.largestInducedBipartiteSubgraphSize := by
      apply le_csSup
      · exact ⟨Fintype.card V,fun n ⟨T,_,he⟩ => he ▸ T.card_le_univ⟩
      refine ⟨A ∪ B,(induce_isBipartite_iff_exists_coloring ..).mpr
        ⟨fun a => if a ∈ A then 0 else 1,?_⟩,rfl⟩
      intro a ha' b hb' e
      dsimp only
      split <;> split
      · exact (ha ‹a ∈ A› ‹b ∈ A› e.ne e).elim
      · decide
      · decide
      · exact (hb ((mem_union.mp ha').resolve_left ‹a ∉ A›)
          ((mem_union.mp hb').resolve_left ‹b ∉ A›) e.ne e).elim
    rw [card_union_of_disjoint hd] at hlea
    omega
  obtain ⟨u,v,p,hp,hm⟩ := longest_full G
  let R := univ \ p.support.toFinset
  have hne : R.Nonempty := by
    by_contra h
    have hh : p.support.toFinset = univ := eq_univ_of_forall fun x =>
      by_contra fun h' => h ⟨x,mem_sdiff.mpr ⟨mem_univ _,h'⟩⟩
    exact hn.not_ge (path_full ⟨_,_,p,hp,hh.symm⟩)
  have hcl : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y :=
    fun _ hx _ hy => five_remainder hc hn hbig hf ⟨_,_,p,hp,rfl⟩ hm
      _ (mem_sdiff.mp hx).2 _ (mem_sdiff.mp hy).2
  obtain ⟨r,hr⟩ := hne
  have hi : G.IsIndepSet (↑({r} : Finset V) : Set V) := by simp [isIndepSet_iff]
  obtain ⟨X,hX,hcX⟩ := boundary hp hm (linked_clique hcl) sdiff_disjoint
    (fun _ _ y _ => or_iff_not_imp_right.mpr (fun h => mem_sdiff.mpr ⟨mem_univ y,h⟩))
    (singleton_subset_iff.mpr hr) hi
  rw [card_singleton] at hcX
  rcases cut_clique ha hb hd (by omega) (by omega) hX (by omega) ⟨r,hr⟩ hcl hA.ge hB.ge with
    ⟨a,ha',_,hg⟩|⟨b,hb',_,hg⟩
  · exact hn.not_ge (trace_gate hal ha hb hd (by omega) hB ha' hg)
  · exact hn.not_ge (trace_gate hal hb ha hd.symm (by omega) hA hb' hg)

theorem order_five (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 5 ∨ G.largestInducedBipartiteSubgraphSize ≤ 8 ∨
      G.indepNum ≤ 4) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  by_cases hp : G.pathCoverNumber ≤ 1
  · exact traceable hc hp
  by_cases hb : G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 2
  · exact gap_two hc hb
  obtain ⟨A,B,hd,ha,hb',he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb'.card_le_indepNum
  have := alpha_bound hc
  have := strict_path_bound hc (by omega) (by omega)
  exact (hp (four_sides hc (by omega) hd ha hb' (by omega) (by omega))).elim

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V] [Nontrivial V]

def AtThree (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  G.Connected ∧ 1 < G.pathCoverNumber ∧
  G.largestInducedForestSize < G.largestInducedBipartiteSubgraphSize ∧
  G.largestInducedForestSize ≤ G.pathCoverNumber + 3

def Spine (G : SimpleGraph V) (p : G.Walk u v) :=
  p.IsPath ∧ Maximum G p.support.toFinset

theorem Spine.rev (hs : Spine G p) : Spine G p.reverse :=
  ⟨hs.1.reverse,by simpa using hs.2⟩

theorem AtThree.short (h : AtThree G) (hs : Spine G p) (ha : G.IsIndepSet A)
    (hd : Disjoint A p.support.toFinset) : A.card < G.pathCoverNumber := by
  have := remainder_bound h.1 h.2.1 h.2.2.1 hs.1 hs.2 ha hd
  have := h.2.2.2
  omega

theorem AtThree.complete (h : AtThree G) (hs : Spine G p) (ht : Piece G T)
    (hd : Disjoint T p.support.toFinset) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    G.Adj x y := by
  by_contra hn
  have ht' : T ⊆ univ \ p.support.toFinset := fun _ h' =>
    mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp hd h'⟩
  obtain ⟨P,J,hP,hJ,hi,hc⟩ := two_reps ht ht' hx hy hne hn
  have := (cover_le (add_piece hP (subset_univ _) ⟨_,_,p,hs.1,rfl⟩)).trans (card_insert_le ..)
  have := h.short hs hi (Finset.disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hJ hz)).2)
  omega

theorem AtThree.cluster (h : AtThree G) (hs : Spine G p)
    (hd : Disjoint R p.support.toFinset) (hx : x ∈ R) :
    ∃ T ⊆ R, x ∈ T ∧ Begins G T x ∧
      (∀ y ∈ T, ∀ z ∈ T, y ≠ z → G.Adj y z) ∧
      ∀ y ∈ T, ∀ z ∈ R \ T, ¬ G.Adj y z := by
  obtain ⟨T,ht,hx',hp,hstop⟩ := extend_through ⟨x,(Route.one G x).start⟩ (singleton_subset_iff.mpr hx)
  have hcl := fun y hy z hz => h.complete hs hp (hd.mono_left ht) (x := y) (y := z) hy hz
  have hall : ∀ y ∈ T, Begins G T y := by
    obtain ⟨u,v,q,hq,rfl⟩ := hp
    have hr : Route G q.support.toFinset u v := ⟨q,hq,rfl⟩
    by_cases he : u = v
    · subst v
      intro z hz
      obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
      have := hq.getVert_injOn (x₁ := 0) (x₂ := q.length) (Nat.zero_le _)
        (Nat.le_refl _) (by simp)
      rw [show i = 0 by omega, Walk.getVert_zero]
      exact hr.start
    · exact all_begins hq (hcl u hr.mem v hr.rev.mem he)
  have hxT := singleton_subset_iff.mp hx'
  exact ⟨T,ht,hxT,hall x hxT,hcl,fun y hy => hstop y (hall y hy)⟩

theorem split_cost (hd : Disjoint A B) (ha : Piece G A) (hb : Piece G B) :
    ∃ I : Finset V, G.IsIndepSet I ∧ Disjoint I (A ∪ B) ∧ G.pathCoverNumber ≤ I.card + 2 := by
  obtain ⟨P,I,hp,hi,hi',hc⟩ := greedy G (univ \ (A ∪ B))
  refine ⟨I,hi',sdiff_disjoint.mono_left hi,?_⟩
  rw [← sdiff_sdiff_left] at hp
  have hs : B ⊆ univ \ A := fun _ hx =>
    mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp hd.symm hx⟩
  have := cover_le (add_piece (add_piece hp hs hb) (subset_univ _) ha)
  have := card_insert_le A (insert B P)
  have := card_insert_le B P
  omega

theorem AtThree.separate_clusters (h : AtThree G) (hs : Spine G p)
    (hl : Tight.Split G p.support.toFinset u a b v)
    (hx : x ∉ p.support.toFinset) (hy : y ∉ p.support.toFinset)
    (ex : G.Adj a x) (ey : G.Adj b y) (hne : x ≠ y) (hn : ¬G.Adj x y) : False := by
  let R := univ \ p.support.toFinset
  have hr : Disjoint R p.support.toFinset := sdiff_disjoint
  have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  have hyR : y ∈ R := mem_sdiff.mpr ⟨mem_univ _,hy⟩
  obtain ⟨T,ht,hxt,hbx,hcl,hstop⟩ := h.cluster hs hr hxR
  have hy' : y ∈ R \ T := mem_sdiff.mpr ⟨hyR,fun hh => hn (hcl x hxt y hh hne)⟩
  obtain ⟨U,hu,hyu,hby,_,hstop'⟩ := h.cluster hs (hr.mono_left sdiff_subset) hy'
  obtain ⟨l,r,h₁,h₂,hd,he⟩ := hl
  have ht' := hr.mono_left ht
  have hu' := hr.mono_left (hu.trans sdiff_subset)
  rw [he,disjoint_union_right] at ht' hu'
  have htu : Disjoint U T := sdiff_disjoint.mono_left hu
  have hL := join_piece ht'.1 hbx (show Begins G l.support.toFinset a from
    ⟨_,l.reverse,h₁.reverse,by simp⟩) ex.symm
  have hR := join_piece hu'.2 hby (show Begins G r.support.toFinset b from
    ⟨_,r,h₂,rfl⟩) ey.symm
  have hdis : Disjoint (T ∪ l.support.toFinset) (U ∪ r.support.toFinset) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨htu.symm,ht'.2⟩,
      disjoint_union_right.mpr ⟨hu'.1.symm,hd⟩⟩
  obtain ⟨I,hi,hdI,hc⟩ := split_cost hdis hL hR
  rw [show T ∪ l.support.toFinset ∪ (U ∪ r.support.toFinset) =
      T ∪ U ∪ p.support.toFinset by rw [he]; ac_rfl,disjoint_union_right,
      disjoint_union_right] at hdI
  have hout : ∀ z ∈ I, z ∈ R \ T := fun z hz => mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_univ _,Finset.disjoint_left.mp hdI.2 hz⟩,Finset.disjoint_left.mp hdI.1.1 hz⟩
  have hj := insert_ind (x := y) hi (fun z hz => hstop' y hyu z
    (mem_sdiff.mpr ⟨hout z hz,Finset.disjoint_left.mp hdI.1.2 hz⟩))
  have hk := insert_ind (x := x) hj (by
    intro z hz
    exact hstop x hxt z ((mem_insert.mp hz).elim (fun he => he.symm ▸ hy') (hout z)))
  have hno : Disjoint (insert x (insert y I)) p.support.toFinset := by
    simp only [disjoint_insert_left,hx,hy,hdI.2,not_false_eq_true,and_self]
  have hh := h.short hs hk hno
  have hyn : y ∉ I := fun h => Finset.disjoint_left.mp hdI.1.2 h hyu
  have hxn : x ∉ I := fun h => Finset.disjoint_left.mp hdI.1.1 h hxt
  rw [card_insert_of_notMem (by simp [hne,hxn]),card_insert_of_notMem hyn] at hh
  omega

def Touches (G : SimpleGraph V) (S : Finset V) (a : V) := ∃ x, x ∉ S ∧ G.Adj a x

theorem Spine.first (hs : Spine G p) : ¬Touches G p.support.toFinset u := by
  rintro ⟨x,hx,e⟩
  exact hs.2.stop ⟨_,p,hs.1,rfl⟩ hx e

theorem Spine.last (hs : Spine G p) : ¬Touches G p.support.toFinset v := by
  rintro ⟨x,hx,e⟩
  exact hs.2.stop ⟨_,p.reverse,hs.1.reverse,by simp⟩ hx e

theorem Spine.index (hs : Spine G p) (ha : a ∈ p.support.toFinset)
    (ht : Touches G p.support.toFinset a) :
    ∃ i, 0 < i ∧ i < p.length ∧ p.getVert i = a := by
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp ha)
  have : i ≠ 0 := by rintro rfl; exact hs.first (by simpa using ht)
  have : i ≠ p.length := by rintro rfl; exact hs.last (by simpa using ht)
  exact ⟨i,by omega,by omega,rfl⟩

theorem Spine.before (hs : Spine G p) (h : AtThree G)
    {i : ℕ} (hi : i < p.length) (ht : Touches G p.support.toFinset (p.getVert (i+1))) :
    ¬ G.Adj v (p.getVert i) := by
  rintro e
  obtain ⟨x,hx,ex⟩ := ht
  exact ((split_at hs.1 i hi).rev.rotate hs.2 h.1 h.2.1 e).2 x hx ex

theorem Spine.after (hs : Spine G p) (h : AtThree G)
    {i : ℕ} (hi : i < p.length) (ht : Touches G p.support.toFinset (p.getVert i)) :
    ¬ G.Adj u (p.getVert (i+1)) := by
  rintro e
  obtain ⟨x,hx,ex⟩ := ht
  exact ((split_at hs.1 i hi).rotate hs.2 h.1 h.2.1 e).2 x hx ex

theorem pair_linked (G : SimpleGraph V) (h : x = y ∨ G.Adj x y) :
    Linked G {x,y} := by
  apply linked_clique
  intro z hz w hw hne
  simp only [mem_insert,mem_singleton] at hz hw
  rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> grind [Adj.symm]

theorem AtThree.spaced (h : AtThree G) (hs : Spine G p)
    {i : ℕ} (hi : i < p.length) (ht : Touches G p.support.toFinset (p.getVert i)) :
    ¬ Touches G p.support.toFinset (p.getVert (i+1)) := by
  rintro ⟨y,hy,ey⟩
  obtain ⟨x,hx,ex⟩ := ht
  have he : x = y ∨ G.Adj x y := by
    by_contra! hn
    exact h.separate_clusters hs (split_at hs.1 i hi) hx hy ex ey hn.1 hn.2
  exact no_succ hs.1 hs.2 (pair_linked G he) (by simp [hx,hy]) hi
    (by simp) (by simp) ex ey

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V] [Nontrivial V]

variable {i j : ℕ}

theorem bypass (hs : Spine G p) (hi : i + 1 < j) (hj : j < p.length)
    (hx : x ∉ p.support.toFinset) (hy : y ∉ p.support.toFinset)
    (ex : G.Adj (p.getVert i) x) (ey : G.Adj (p.getVert j) y)
    (he : x = y ∨ G.Adj x y) : ¬ G.Adj v (p.getVert (i+1)) := by
  intro e
  obtain ⟨T,ht,hq⟩ := pair_linked G he x (by simp) y (by simp)
  obtain ⟨L,M,N,heq,hd₁,hd₂,hL,hM,hN⟩ := two_splits hs.1 (i := i) (j := j-1)
    (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hN
  have hd : Disjoint T p.support.toFinset := Disjoint.mono_left ht (by simp [hx,hy])
  have hd' := hd
  rw [heq,disjoint_union_right,disjoint_union_right] at hd'
  rw [disjoint_union_left] at hd₂
  have h₁ := hL.link hq ex hd'.1.1.symm
  have h₂ := h₁.link hN ey.symm (disjoint_union_left.mpr ⟨hd₂.1,hd'.2⟩)
  have h₃ := h₂.link hM e (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hd₁,hd'.1.2⟩,hd₂.2.symm⟩)
  have hle := hs.2 _ ⟨_,h₃.start⟩
  have hu : L ∪ T ∪ N ∪ M = T ∪ p.support.toFinset := by rw [heq]; ac_rfl
  rw [hu,card_union_of_disjoint hd] at hle
  have := card_pos.mpr (show T.Nonempty from ⟨x,hq.mem⟩)
  omega

theorem tight_triple (h : AtThree G) (hs : Spine G p)
    (ha : a ∈ p.support.toFinset) (hb : b ∈ p.support.toFinset)
    (hna : ¬Touches G p.support.toFinset a) (hnb : ¬Touches G p.support.toFinset b)
    (hua : ¬G.Adj u a) (hub : ¬G.Adj u b) (hab : ¬G.Adj a b)
    (hau : a ≠ u) (hbu : b ≠ u) (hne : a ≠ b)
    (hv' : a ≠ v) (hva : ¬G.Adj v a) (hbv : b ≠ v) :
    ∀ z ∈ p.support.toFinset, v ≠ z → ¬G.Adj v z → z = u ∨ z = a := by
  obtain ⟨P,J,hp,hj,hi,hc⟩ := greedy G (univ \ p.support.toFinset)
  have hout : ∀ z ∈ J, z ∉ p.support.toFinset := fun _ hz => (mem_sdiff.mp (hj hz)).2
  have hu : u ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hv : v ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have hlen := hs.2.long hs.1 h.1 h.2.1 h.2.2.1
  have huv : u ≠ v := by
    intro heq
    have := hs.1.getVert_injOn (x₁ := 0) (x₂ := p.length)
      (Nat.zero_le _) (Nat.le_refl _) (by simpa using heq)
    omega
  have hbj := insert_ind (x := b) hi fun z hz e => hnb ⟨z,hout z hz,e⟩
  have haj := insert_ind (x := a) hbj (by
    intro z hz e
    rcases mem_insert.mp hz with rfl | hz
    · exact hab e
    · exact hna ⟨z,hout z hz,e⟩)
  let I := insert u (insert a (insert b J))
  have hI : G.IsIndepSet I := by
    apply insert_ind haj
    intro z hz e
    simp only [mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · exact hua e
    · exact hub e
    · exact hs.first ⟨z,hout z hz,e⟩
  have hn : ∀ z ∈ p.support.toFinset, z ∉ J := fun z hz hz' => hout z hz' hz
  have hf : G.largestInducedForestSize ≤ I.card + 1 := by
    have := (cover_le (add_piece hp (subset_univ _) ⟨_,_,p,hs.1,rfl⟩)).trans (card_insert_le ..)
    have := h.2.2.2
    unfold I
    rw [card_insert_of_notMem (by simp [hau.symm,hbu.symm,hn u hu]),
      card_insert_of_notMem (by simp [hne,hn a ha]),card_insert_of_notMem (hn b hb)]
    omega
  have hvo : v ∉ I := by simp [I,huv.symm,hv'.symm,hbv.symm,hn v hv]
  have hvu := (hs.2.open_ends h.1 h.2.1 hs.1 rfl)
  have hleaf : ∀ z ∈ I, G.Adj v z → z = b := by
    intro z hz e
    simp only [I,mem_insert] at hz
    rcases hz with rfl|rfl|rfl|hz
    · exact (hvu e.symm).elim
    · exact (hva e).elim
    · rfl
    · exact (hs.last ⟨z,hout z hz,e⟩).elim
  have hvb : G.Adj v b := by
    by_contra h'
    have hm : G.IsIndepSet (↑(insert v I) : Set V) :=
      insert_ind hI (fun z hz e => h' ((hleaf z hz e) ▸ e))
    have := hm.card_le_indepNum
    rw [card_insert_of_notMem hvo] at this
    have := alpha_bound h.1
    omega
  intro z hz hvz hz'
  by_contra! h'
  have hno : z ∉ I := by
    simp only [I,mem_insert]
    have hzb : z ≠ b := by rintro rfl; contradiction
    grind
  exact hz' (leaf_adj hI hf hvo hno hvz hleaf)

def Pinned (G : SimpleGraph V) (S : Finset V) (a b : V) :=
  ∀ z ∈ S, Touches G S z → z = a ∨ z = b

theorem Spine.inj (hs : Spine G p) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : p.getVert i = p.getVert j) : i = j :=
  hs.1.getVert_injOn (x₁ := i) (x₂ := j) hi hj h

theorem Spine.neStart (hs : Spine G p) {i : ℕ} (hi : 0 < i) (hj : i ≤ p.length) :
    p.getVert i ≠ u := fun he => hi.ne' (hs.inj hj (Nat.zero_le _) (by simpa using he))

theorem Spine.neEnd (hs : Spine G p) {i : ℕ} (hi : i < p.length) :
    p.getVert i ≠ v := fun he => hi.ne (hs.inj hi.le (Nat.le_refl _) (by simpa using he))

set_option maxHeartbeats 500000 in
theorem window (h : AtThree G) (hs : Spine G p)
    (hi : 0 < i) (hij : i < j) (hj : j < p.length)
    (hx : x ∉ p.support.toFinset) (hy : y ∉ p.support.toFinset)
    (ex : G.Adj (p.getVert i) x) (ey : G.Adj (p.getVert j) y)
    (he : x = y ∨ G.Adj x y) (hjl : j+1 < p.length) :
    i = 1 ∧ Pinned G p.support.toFinset (p.getVert i) (p.getVert j) := by
  have ti : Touches G p.support.toFinset (p.getVert i) := ⟨x,hx,ex⟩
  have tj : Touches G p.support.toFinset (p.getVert j) := ⟨y,hy,ey⟩
  have hi' := hij.trans hj
  have hn := h.spaced hs hi' ti
  have hij' : i+1 < j := lt_of_le_of_ne hij (by intro hh; exact hn (hh.symm ▸ tj))
  have htr := tight_triple h hs (List.mem_toFinset.mpr (p.getVert_mem_support _))
    (List.mem_toFinset.mpr (p.getVert_mem_support _))
    hn (h.spaced hs hj tj) (hs.after h hi' ti) (hs.after h hj tj)
    (detour hs.1 hs.2 (pair_linked G he) (by simp [hx,hy]) hij hj (by simp) (by simp) ex ey)
    (hs.neStart (by omega) (by omega)) (hs.neStart (by omega) (by omega))
    (fun he' => by have := hs.inj (by omega) (by omega) he'; omega)
    (hs.neEnd (by omega)) (bypass hs hij' hj hx hy ex ey he) (hs.neEnd hjl)
  have step : ∀ k, 0 < k → k < p.length → Touches G p.support.toFinset (p.getVert k) →
      k = 1 ∨ k = i+2 := by
    intro k hk hk' tk
    have ht : Touches G p.support.toFinset (p.getVert (k-1+1)) := by
      rwa [Nat.sub_add_cancel hk]
    have he' := htr _ (List.mem_toFinset.mpr (p.getVert_mem_support (k-1)))
      (hs.neEnd (by omega)).symm (hs.before h (by omega) ht)
    rcases he' with ha|ha
    · exact .inl (by
        have := hs.inj (i := k-1) (j := 0) (by omega) (by omega) (by simpa using ha)
        omega)
    · exact .inr (by have := hs.inj (by omega) (by omega) ha; omega)
  have := step i hi hi' ti
  have := step j (by omega) hj tj
  refine ⟨by omega,?_⟩
  intro z hz ht
  obtain ⟨k,hk,hk',rfl⟩ := hs.index hz ht
  have := step k hk hk' ht
  have hk'' : k = i ∨ k = j := by omega
  exact hk''.imp (congrArg p.getVert) (congrArg p.getVert)

def Joint (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ x, x ∉ S ∧ ∃ y, y ∉ S ∧
    G.Adj a x ∧ G.Adj b y ∧ (x = y ∨ G.Adj x y)

theorem Joint.left (hh : Joint G S a b) : Touches G S a := by
  obtain ⟨_,_,_,x,hx,y,_,ex,_⟩ := hh
  exact ⟨x,hx,ex⟩

theorem Joint.right (hh : Joint G S a b) : Touches G S b := by
  obtain ⟨_,_,_,_,_,y,hy,_,ey,_⟩ := hh
  exact ⟨y,hy,ey⟩

theorem Joint.window (hh : Joint G p.support.toFinset a b) (h : AtThree G) (hs : Spine G p) :
    (p.getVert (p.length-1) = a ∨ p.getVert (p.length-1) = b) ∨
    (Touches G p.support.toFinset (p.getVert 1) ∧ Pinned G p.support.toFinset a b) := by
  have tl := hh.left
  have tr := hh.right
  obtain ⟨ha,hb,hab,x,hx,y,hy,ex,ey,he⟩ := hh
  obtain ⟨i,hi,hi',rfl⟩ := hs.index ha tl
  obtain ⟨j,hj,hj',rfl⟩ := hs.index hb tr
  by_cases ht : p.length-1=i ∨ p.length-1=j
  · exact .inl (ht.imp (congrArg p.getVert) (congrArg p.getVert))
  right
  rcases lt_trichotomy i j with hij|rfl|hij
  · obtain ⟨rfl,hpin⟩ := Tight.window h hs hi hij hj' hx hy ex ey he (by omega)
    exact ⟨tl,hpin⟩
  · exact (hab rfl).elim
  · obtain ⟨rfl,hpin⟩ := Tight.window h hs hj hij hi' hy hx ey ex
      (he.imp Eq.symm Adj.symm) (by omega)
    exact ⟨tr,fun z hz ht => (hpin z hz ht).symm⟩

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V] [Nontrivial V]

def NoArt (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  ∀ a : V, (G.induce (↑(univ.erase a) : Set V)).Connected

theorem NoArt.exit (hn : NoArt G) (hx : x ∈ T) (hxa : x ≠ a) (hu : u ∉ T) (hua : u ≠ a) :
    ∃ y ∈ T, ∃ b, b ∉ T ∧ b ≠ a ∧ G.Adj y b := by
  classical
  let U : Set V := ↑(univ.erase a)
  let X : U := ⟨x,mem_erase.mpr ⟨hxa,mem_univ _⟩⟩
  let Y : U := ⟨u,mem_erase.mpr ⟨hua,mem_univ _⟩⟩
  let I := univ.filter fun z : U => z.val ∈ T
  by_contra! h
  have hcl : ∀ z ∈ I, ∀ w, (G.induce U).Adj z w → w ∈ I := by
    intro z hz w e
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact by_contra fun hw => h z.val (mem_filter.mp hz).2 w.val hw
      (mem_erase.mp w.property).1 e
  obtain ⟨q⟩ := (hn a).preconnected X Y
  have hh := closed_walk hcl q (mem_filter.mpr ⟨mem_univ _,hx⟩)
  exact hu (mem_filter.mp hh).2

theorem outside_mate (h : AtThree G) (hn : NoArt G) (hs : Spine G p)
    (hx : x ∉ p.support.toFinset) (ha : a ∈ p.support.toFinset) (hua : u ≠ a) :
    ∃ b ∈ p.support.toFinset, b ≠ a ∧ ∃ y, y ∉ p.support.toFinset ∧ G.Adj b y ∧
      (x = y ∨ G.Adj x y) := by
  let R := univ \ p.support.toFinset
  have hr : Disjoint R p.support.toFinset := sdiff_disjoint
  obtain ⟨T,ht,hxt,_,hcl,hstop⟩ := h.cluster hs hr (mem_sdiff.mpr ⟨mem_univ x,hx⟩)
  have hut : u ∉ T := fun h => (mem_sdiff.mp (ht h)).2
    (List.mem_toFinset.mpr p.start_mem_support)
  have hxa : x ≠ a := by rintro rfl; contradiction
  obtain ⟨y,hy,b,hb,hba,e⟩ := hn.exit hxt hxa hut hua
  have hb' : b ∈ p.support.toFinset := by
    by_contra hh
    exact hstop _ hy _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hh⟩,hb⟩) e
  exact ⟨b,hb',hba,y,(mem_sdiff.mp (ht hy)).2,e.symm,or_iff_not_imp_left.mpr (hcl x hxt y hy)⟩

theorem mate (h : AtThree G) (hn : NoArt G) (hs : Spine G p)
    (ha : a ∈ p.support.toFinset) (ht : Touches G p.support.toFinset a) :
    ∃ b, Joint G p.support.toFinset a b := by
  have hua : u ≠ a := by rintro rfl; exact hs.first ht
  obtain ⟨x,hx,ex⟩ := ht
  obtain ⟨b,hb,hba,y,hy,e,he⟩ := outside_mate h hn hs hx ha hua
  exact ⟨b,ha,hb,hba.symm,x,hx,y,hy,ex,e,he⟩

theorem Joint.both (hh : Joint G p.support.toFinset a b) (h : AtThree G) (hs : Spine G p)
    (hno : ¬ Pinned G p.support.toFinset a b) :
    (p.getVert 1 = a ∨ p.getVert 1 = b) ∧
    (p.getVert (p.length-1) = a ∨ p.getVert (p.length-1) = b) := by
  have hh' : Joint G p.reverse.support.toFinset a b := by simpa using hh
  have hn' : ¬ Pinned G p.reverse.support.toFinset a b := by simpa using hno
  have hfirst := (hh'.window h hs.rev).resolve_right (fun ht => hn' ht.2)
  have hlen := hs.2.long hs.1 h.1 h.2.1 h.2.2.1
  rw [Walk.length_reverse,Walk.getVert_reverse,show p.length - (p.length - 1) = 1 by omega]
    at hfirst
  exact ⟨hfirst,(hh.window h hs).resolve_right (fun ht => hno ht.2)⟩

theorem Joint.fixed (hh : Joint G p.support.toFinset a b) (h : AtThree G)
    (hn : NoArt G) (hs : Spine G p) : Pinned G p.support.toFinset a b := by
  by_contra hno
  obtain ⟨h₁,h₂⟩ := hh.both h hs hno
  have hn' : ∃ c ∈ p.support.toFinset, Touches G p.support.toFinset c ∧ c ≠ a ∧ c ≠ b := by
    unfold Pinned at hno
    push Not at hno
    exact hno
  obtain ⟨c,hc,ht,hca,hcb⟩ := hn'
  obtain ⟨d,hcd⟩ := mate h hn hs hc ht
  have hno' : ¬Pinned G p.support.toFinset c d := by
    intro hpin
    have := hpin a hh.1 hh.left
    have := hpin b hh.2.1 hh.right
    have := hh.2.2.1
    grind
  obtain ⟨h₃,h₄⟩ := hcd.both h hs hno'
  have hlen := hs.2.long hs.1 h.1 h.2.1 h.2.2.1
  have hne : p.getVert 1 ≠ p.getVert (p.length-1) := fun e => by
    have := hs.inj (by omega) (by omega) e
    omega
  grind

theorem contact (h : AtThree G) (hs : Spine G p) :
    ∃ a ∈ p.support.toFinset, Touches G p.support.toFinset a := by
  by_contra! hn
  have he : p.support.toFinset = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨q⟩ := h.1.preconnected u z
    exact closed_walk (fun a ha x e => by_contra fun hx => hn a ha ⟨x,hx,e⟩) q
      (List.mem_toFinset.mpr p.start_mem_support)
  exact h.2.1.not_ge (path_full ⟨_,_,p,hs.1,he.symm⟩)

theorem at_end (h : AtThree G) (hn : NoArt G) (hs : Spine G p) :
    Touches G p.support.toFinset (p.getVert 1) ∨
    Touches G p.reverse.support.toFinset (p.reverse.getVert 1) := by
  obtain ⟨a,ha,ht⟩ := contact h hs
  obtain ⟨b,hh⟩ := mate h hn hs ha ht
  rcases hh.window h hs with hw | hw
  · right
    rw [Walk.support_reverse,List.toFinset_reverse,Walk.getVert_reverse]
    rcases hw with he|he <;> rw [he]
    · exact ht
    · exact hh.right
  · exact .inl hw.1

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V] [Nontrivial V]

theorem new_start (hs : Spine G p) (hx : x ∉ p.support.toFinset)
    (e : G.Adj (p.getVert 1) x) :
    ∃ q : G.Walk x v, Spine G q ∧ q.support.toFinset = insert x (p.support.toFinset.erase u) := by
  cases p with
  | nil => exact (hs.first ⟨x,hx,by simpa using e⟩).elim
  | @cons u a v eu r =>
    obtain ⟨hr,hu⟩ := (Walk.cons_isPath_iff ..).mp hs.1
    have ex : G.Adj a x := by simpa using e
    have hx' : x ∉ r.support := fun h => hx (List.mem_toFinset.mpr (List.mem_cons_of_mem _ h))
    let q := r.cons ex.symm
    have he : q.support.toFinset = insert x ((r.cons eu).support.toFinset.erase u) := by
      simp [q,hu]
    have hc : q.support.toFinset.card = (r.cons eu).support.toFinset.card := by
      simp [q,hu,hx']
    exact ⟨q,⟨hr.cons hx',fun T ht => (hs.2 T ht).trans hc.ge⟩,he⟩

theorem exposed_outside (hs : Spine G p) (hx : x ∉ p.support.toFinset)
    (e : G.Adj (p.getVert 1) x) (hy : y ∉ p.support.toFinset) :
    ¬ G.Adj x y := by
  intro ex
  obtain ⟨q,hq,he⟩ := new_start hs hx e
  exact hq.first ⟨y,by rw [he]; simp [ex.ne.symm,hy],ex⟩

theorem all_touched (h : AtThree G) (hn : NoArt G) (hs : Spine G p)
    (hh : Joint G p.support.toFinset (p.getVert 1) b)
    (hx : x ∉ p.support.toFinset) :
    G.Adj (p.getVert 1) x ∧ G.Adj b x ∧
      ∀ y, G.Adj x y → y = p.getVert 1 ∨ y = b := by
  have hpin := hh.fixed h hn hs
  have hua : u ≠ p.getVert 1 := by rintro e; exact hs.first (Eq.mpr (congrArg (Touches G p.support.toFinset) e) hh.left)
  have hub : u ≠ b := by rintro rfl; exact hs.first hh.right
  obtain ⟨c,hc,hcb,y,hy,ey,he⟩ := outside_mate h hn hs hx hh.2.1 hub
  have hc' := (hpin c hc ⟨y,hy,ey⟩).resolve_right hcb
  rw [hc'] at ey
  have ex : G.Adj (p.getVert 1) x := by
    rcases he with rfl|e
    · exact ey
    · exact (exposed_outside hs hy ey hx e.symm).elim
  have ho : ∀ y, G.Adj x y → y ∈ p.support.toFinset :=
    fun y e => by_contra fun h' => exposed_outside hs hx ex h' e
  refine ⟨ex,?_,fun y e => hpin y (ho y e) ⟨x,hx,e.symm⟩⟩
  obtain ⟨d,hd,hda,z,hz,ez,he'⟩ := outside_mate h hn hs hx hh.1 hua
  have hd' := (hpin d hd ⟨z,hz,ez⟩).resolve_left hda
  rw [hd'] at ez
  rcases he' with rfl|e
  · exact ez
  · exact (hz (ho z e)).elim

theorem twins_oriented (h : AtThree G) (hn : NoArt G) (hs : Spine G p)
    (hp : 3 ≤ G.pathCoverNumber) (ht : Touches G p.support.toFinset (p.getVert 1)) :
    ∃ L : Finset V, G.IsIndepSet L ∧ G.pathCoverNumber ≤ L.card ∧
      ∃ a b : V, a ≠ b ∧ ∀ x ∈ L, ∀ y, G.Adj x y → y = a ∨ y = b := by
  have ha := List.mem_toFinset.mpr (p.getVert_mem_support 1)
  obtain ⟨b,hh⟩ := mate h hn hs ha ht
  let R := univ \ p.support.toFinset
  have hout : ∀ z ∈ R, z ∉ p.support.toFinset := fun _ hz => (mem_sdiff.mp hz).2
  have hbound : G.pathCoverNumber ≤ R.card + 1 := by
    obtain ⟨P,I,hP,hI,_,hc⟩ := greedy G R
    have := (cover_le (add_piece hP (subset_univ _) ⟨_,_,p,hs.1,rfl⟩)).trans (card_insert_le ..)
    have := card_le_card hI
    omega
  have htwo : 1 < R.card := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp htwo
  have hax := (all_touched h hn hs hh (hout _ hx)).1
  obtain ⟨eay,eby,_⟩ := all_touched h hn hs hh (hout _ hy)
  obtain ⟨q,hq,he⟩ := new_start hs (hout _ hx) hax
  have hua : u ≠ p.getVert 1 := by rintro e; exact hs.first (Eq.mpr (congrArg (Touches G p.support.toFinset) e) ht)
  have hub : u ≠ b := by rintro rfl; exact hs.first hh.right
  have hu_aux : u ∉ R := fun h' => hout u h' (List.mem_toFinset.mpr p.start_mem_support)
  have hux : u ≠ x := fun h' => hu_aux (h'.symm ▸ hx)
  have hu' : u ∉ q.support.toFinset := by rw [he]; simp [hux]
  have hy' : y ∉ q.support.toFinset := by rw [he]; simp [hxy.symm,hout _ hy]
  have hj : Joint G q.support.toFinset (p.getVert 1) b := by
    refine ⟨?_,?_,hh.2.2.1,y,hy',y,hy',eay,eby,.inl rfl⟩
    · rw [he]; exact mem_insert_of_mem (mem_erase.mpr ⟨hua.symm,ha⟩)
    · rw [he]; exact mem_insert_of_mem (mem_erase.mpr ⟨hub.symm,hh.2.1⟩)
  have hi : G.IsIndepSet R := by
    intro z hz w hw _ e
    exact exposed_outside hs (hout _ hz) (all_touched h hn hs hh (hout _ hz)).1 (hout _ hw) e
  have hstart : ∀ z ∈ R, ¬G.Adj u z := fun z hz e => hs.first ⟨z,hout _ hz,e⟩
  refine ⟨insert u R, insert_ind hi hstart, by rwa [card_insert_of_notMem hu_aux],
    p.getVert 1,b,hh.2.2.1,?_⟩
  intro z hz w e
  rcases mem_insert.mp hz with rfl | hz
  · have hw : w ∈ p.support.toFinset := by_contra fun hw => hs.first ⟨w,hw,e⟩
    apply hj.fixed h hn hq w _ ⟨_,hu',e.symm⟩
    rw [he]
    exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,hw⟩)
  · exact (all_touched h hn hs hh (hout _ hz)).2.2 w e

theorem twins (h : AtThree G) (hn : NoArt G) (hp : 3 ≤ G.pathCoverNumber) :
    ∃ L : Finset V, G.IsIndepSet L ∧ G.pathCoverNumber ≤ L.card ∧
      ∃ a b : V, a ≠ b ∧ ∀ x ∈ L, ∀ y, G.Adj x y → y = a ∨ y = b := by
  obtain ⟨u,v,p,hp',hm⟩ := longest_full G
  have hs : Spine G p := ⟨hp',hm⟩
  rcases at_end h hn hs with ht|ht
  · exact twins_oriented h hn hs hp ht
  · exact twins_oriented h hn hs.rev hp ht

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

variable [Fintype V] [Nontrivial V]

theorem with_pendants (hi : G.IsIndepSet S) (ha : G.IsIndepSet A) (hd : Disjoint S A)
    (hne : G.largestInducedForestSize + 1 < Fintype.card V) (d : V) (hd' : d ∉ A)
    (h : ∀ x ∈ S, ∀ y, G.Adj x y → y ≠ d → ∀ z, G.Adj x z → z ≠ d → y = z) :
    S.card + A.card + 1 ≤ G.largestInducedForestSize := by
  have hf := lower_f (acyclic_stars ha hi (by
    intro x hx y hy ey z hz ez
    exact h x hx y ey (by rintro rfl; contradiction) z ez (by rintro rfl; contradiction)))
  rw [card_union_of_disjoint hd.symm] at hf
  have hn : ∃ z : V, z ≠ d ∧ z ∉ A ∧ z ∉ S := by
    by_contra! hall
    have he : insert d (S ∪ A) = univ := eq_univ_of_forall fun x => by
      by_cases he : x = d
      · exact mem_insert.mpr (.inl he)
      exact mem_insert_of_mem (mem_union.mpr (or_iff_not_imp_right.mpr (hall x he)))
    have := card_insert_le d (S ∪ A)
    rw [he,card_univ,card_union_of_disjoint hd] at this
    omega
  obtain ⟨w,hwd,hwa,hws⟩ := hn
  have hw : G.IsIndepSet (↑({w} : Finset V) : Set V) := by simp [isIndepSet_iff]
  have hf' := acyclic_stars hw ha (by simp)
  have hl : ∀ x ∈ S, ∀ y ∈ ({w} ∪ A) \ (∅ : Finset V), G.Adj x y →
      ∀ z ∈ ({w} ∪ A) \ (∅ : Finset V), G.Adj x z → y = z := by
    have aux : ∀ y ∈ ({w} ∪ A) \ (∅ : Finset V), y ≠ d := by
      intro z hz
      rintro rfl
      simp [hwd.symm,hd'] at hz
    exact fun x hx y hy ey z hz ez => h x hx y ey (aux y hy) z ez (aux z hz)
  have := lower_f (attach_leaves hf' hi hl)
  rw [sdiff_empty,singleton_union,card_union_of_disjoint (disjoint_insert_left.mpr
    ⟨hws,hd.symm⟩),card_insert_of_notMem hwa] at this
  omega

theorem twin_side (hi : G.IsIndepSet S) (ha : G.IsIndepSet A)
    (hne : G.largestInducedForestSize + 1 < Fintype.card V)
    (h : ∀ x ∈ S, ∀ y, G.Adj x y → y = a ∨ y = b) :
    S.card + (A \ S).card ≤ G.largestInducedForestSize ∧
    (¬(a ∈ A ∧ b ∈ A) → S.card + (A \ S).card < G.largestInducedForestSize) := by
  have aux : ∀ d, d = a ∨ d = b → S.card + ((A \ S).erase d).card + 1 ≤
      G.largestInducedForestSize := by
    intro d hd
    have ha' : G.IsIndepSet (↑((A \ S).erase d) : Set V) :=
      fun _ hu _ hv => ha (mem_sdiff.mp (mem_erase.mp hu).2).1 (mem_sdiff.mp (mem_erase.mp hv).2).1
    apply with_pendants hi ha' (sdiff_disjoint.symm.mono_right (erase_subset ..))
      hne d (notMem_erase _ _)
    intro x hx y ey hy z ez hz
    have := h x hx y ey
    have := h x hx z ez
    grind
  constructor
  · have := aux a (.inl rfl)
    have := card_le_card (show A \ S ⊆ insert a ((A \ S).erase a) from by
      intro x hx
      by_cases h : x = a
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (mem_erase.mpr ⟨h,hx⟩))
    have := card_insert_le a ((A \ S).erase a)
    omega
  intro hh
  by_cases h' : a ∈ A
  · have hn : b ∉ A \ S := fun h => hh ⟨h',(mem_sdiff.mp h).1⟩
    simpa [erase_eq_of_notMem hn] using aux b (.inr rfl)
  · have hn : a ∉ A \ S := fun h => h' (mem_sdiff.mp h).1
    simpa [erase_eq_of_notMem hn] using aux a (.inl rfl)

theorem twin_bound (hc : G.Connected) (hi : G.IsIndepSet S) (hp : G.pathCoverNumber ≤ S.card)
    (h : ∀ x ∈ S, ∀ y, G.Adj x y → y = a ∨ y = b) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  by_cases hsmall : G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 2
  · exact gap_two hc hsmall
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have hsize := (A ∪ B).card_le_univ
  rw [card_union_of_disjoint hd] at hsize
  obtain ⟨h₁,h₁'⟩ := twin_side hi ha (by omega) h
  obtain ⟨h₂,h₂'⟩ := twin_side hi hb (by omega) h
  have h₃ := card_sdiff_add_card_inter A S
  have h₄ := card_sdiff_add_card_inter B S
  rw [inter_comm] at h₃ h₄
  have := (separated_count hd S).le.trans (card_le_card inter_subset_left)
  apply of_natural
  by_cases h' : a ∈ A ∧ b ∈ A
  · have := h₂' (fun h => Finset.disjoint_left.mp hd h'.1 h.1)
    omega
  · have := h₁' h'
    omega

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

def Margin (G : SimpleGraph V) (k : ℕ) (S : Finset V) :=
  ∃ P, Covers G S P ∧ P.card + k ≤ fsize G S

def Resolved (G : SimpleGraph V) (H : Finset V) (k : ℕ) (S : Finset V) :=
  Good G H S ∨ Margin G k S

def Core (G : SimpleGraph V) (H : Finset V) (k : ℕ) (S : Finset V) :=
  ¬ Resolved G H k S ∧ ∀ T ⊂ S, Resolved G H k T

theorem margin_zero (G : SimpleGraph V) (S : Finset V) : Margin G 0 S := by
  obtain ⟨P,I,hp,hi,hI,hc⟩ := greedy G S
  have h : (G.induce I).IsAcyclic := by
    apply leaf_test
    intro U hu hn
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,fun _ hy e => (hI (hu hx) (hu hy) e.ne e).elim⟩
  exact ⟨P,hp,hc.trans (lower hi h)⟩

theorem Margin.extend (ha : Margin G k A) (hd : Disjoint A B)
    (hle : fsize G A + fsize G B ≤ fsize G (A ∪ B)) : Margin G k (A ∪ B) := by
  obtain ⟨P,hp,h₁⟩ := ha
  obtain ⟨Q,hq,h₂⟩ := margin_zero G B
  have := card_union_le P Q
  exact ⟨_,covers_union hp hq hd,by omega⟩

theorem Core.edge (hc : Core G H k S) : Edged G S :=
  by_contra fun h => hc.1 (.inl (edgeless h))

theorem Core.less (hc : Core G H k (A ∪ B)) (hd : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    fsize G (A ∪ B) < fsize G A + fsize G B := by
  by_contra! hle
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have h₁ := hc.2 A ⟨subset_union_left,
    fun h => Finset.disjoint_left.mp hd (h (mem_union_right _ hb)) hb⟩
  have h₂ := hc.2 B ⟨subset_union_right,
    fun h => Finset.disjoint_left.mp hd ha (h (mem_union_left _ ha))⟩
  rcases h₁ with ⟨P,hp,h₁,h₁'⟩|h₁
  · rcases h₂ with ⟨Q,hq,h₂,h₂'⟩|h₂
    · have := card_union_le P Q
      have he : Edged G A ∨ Edged G B := by
        by_contra! hn
        have hfull : ∀ S : Finset V, ¬ Edged G S → S.card ≤ fsize G S := by
          intro S h
          apply lower Subset.rfl
          apply leaf_test
          intro T ht ht'
          obtain ⟨x,hx⟩ := ht'
          exact ⟨x,hx,fun y hy e => (h ⟨x,ht hx,y,ht hy,e⟩).elim⟩
        obtain ⟨X,hx,hf,he⟩ := best G (A ∪ B)
        have hh := card_le_card hx
        rw [card_union_of_disjoint hd] at hh
        have := hfull A hn.1
        have := hfull B hn.2
        have hEq := eq_of_subset_of_card_le hx (by rw [card_union_of_disjoint hd]; omega)
        rw [hEq] at hf

        obtain ⟨x,hx,y,hy,e⟩ := hc.edge
        let L := ({x,y} : Finset V)
        have hl : L ⊆ A ∪ B := insert_subset hx (singleton_subset_iff.mpr hy)
        have hL : Piece G L :=
          ⟨x,y,.cons e .nil,Walk.IsPath.nil.cons (by simp [e.ne]),by simp [L]⟩
        obtain ⟨R,I,hr,hi,_,hc'⟩ := greedy G ((A ∪ B) \ L)
        have := card_sdiff_add_card_eq_card hl
        have : L.card = 2 := card_pair e.ne
        have := card_le_card hi
        have := card_insert_le L R
        have := lower (G := G) Subset.rfl hf
        have : ((A ∪ B) ∩ H).card ≤ (A ∪ B).card := card_le_card inter_subset_left
        exact hc.1 (.inl ⟨_,add_piece hr hl hL,by omega,fun _ => by omega⟩)
      apply hc.1
      left
      refine ⟨_,covers_union hp hq hd,?_,?_⟩
      · rw [weight_sum H hd]; omega
      · intro _
        rw [weight_sum H hd]
        rcases he with he|he
        · have := h₁' he; omega
        · have := h₂' he; omega
    · apply hc.1
      right
      rw [union_comm]
      exact h₂.extend hd.symm (by rwa [union_comm,add_comm])
  · exact hc.1 (.inr (h₁.extend hd hle))

theorem Core.link (hc : Core G H k (A ∪ B)) (hd : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty) : ¬ Apart G A B :=
  fun h => (hc.less hd ha hb).not_ge (h.add hd)

theorem Core.grow (hc : Core G H k (insert v (A ∪ B))) (hd : Disjoint A B)
    (hb : B.Nonempty) (hvb : v ∉ B) (h : Apart G A B) :
    fsize G A < fsize G (insert v A) := by
  rw [← insert_union] at hc
  have hh := hc.less (disjoint_insert_left.mpr ⟨hvb,hd⟩) (insert_nonempty ..) hb
  rw [insert_union] at hh
  have := mono G (subset_insert v (A ∪ B))
  have := h.add hd
  omega

theorem Core.no_cut (hc : Core G H k (insert v (A ∪ B)))
    (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hva : v ∉ A) (hvb : v ∉ B) : ¬ Apart G A B := by
  intro h
  have h₁ := hc.grow hd hb hvb h
  have h₂ := (show Core G H k (insert v (B ∪ A)) by rwa [union_comm]).grow hd.symm ha hva h.symm
  rw [← insert_union] at hc
  have hh := hc.less (disjoint_insert_left.mpr ⟨hvb,hd⟩) (insert_nonempty ..) hb
  rw [insert_union] at hh
  exact hh.not_ge (h.add_at hd hva hvb h₁ h₂)

theorem Core.no_art (hc : Core G H k S) (hv : v ∈ S) :
    (G.induce (↑(S.erase v) : Set V)).Connected := by
  have he : Linked G (S.erase v) := by
    intro A B he hd ha hb
    have h' : S = insert v (A ∪ B) := by rw [← he, insert_erase hv]
    have hn : v ∉ A ∪ B := by rw [← he]; simp
    rw [h'] at hc
    exact hc.no_cut hd ha hb (fun h => hn (mem_union_left _ h)) (fun h => hn (mem_union_right _ h))
  obtain ⟨x,hx,y,hy,e⟩ := hc.edge
  refine (connected_iff _).mpr ⟨he.preconnected,?_⟩
  by_cases h : x = v
  · subst v
    exact ⟨⟨y,mem_erase.mpr ⟨e.ne.symm,hy⟩⟩⟩
  · exact ⟨⟨x,mem_erase.mpr ⟨h,hx⟩⟩⟩

theorem core_of_failure (h : ¬Resolved G H k S) :
    ∃ T ⊆ S, Core G H k T := by
  classical
  let C := S.powerset.filter fun T => ¬Resolved G H k T
  have hn : C.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image C card hn
  obtain ⟨ht,hh⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht
  refine ⟨T,hsub,hh,?_⟩
  intro U hu
  by_contra hn
  exact (card_lt_card hu).not_ge (hmin U
    (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans hsub),hn⟩))

def Narrow (G : SimpleGraph V) [Fintype V] [DecidableEq V] (k : ℕ) :=
  Bad G ∧ G.largestInducedForestSize < G.pathCoverNumber + k

theorem Core.narrow (hc : Core G H k S) (hh : (G.induce H).IsBipartite) :
    Narrow (G.induce S) k := by
  have hl : Linked G S := by
    rintro A B he
    rw [he] at hc
    exact hc.link
  obtain ⟨x,hx,y,hy,e⟩ := hc.edge
  refine ⟨⟨(connected_iff _).mpr ⟨hl.preconnected,⟨⟨x,hx⟩⟩⟩,?_,?_⟩,?_⟩
  · change 1 < Fintype.card ↥S
    rw [Fintype.card_coe]
    exact one_lt_card.mpr ⟨x,hx,y,hy,e.ne⟩
  · by_contra! hn
    exact hc.1 (.inl (good_of_induced hh hn))
  · by_contra! hn
    obtain ⟨P,hp,hc'⟩ := local_cover G S
    have := local_f G S
    exact hc.1 (.inr ⟨P,hp,by omega⟩)

variable [Fintype V]

theorem Narrow.reduce (h : Narrow G k) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
      Fintype.card W ≤ Fintype.card V ∧ Narrow K k ∧
        ∀ a : W, (K.induce (↑(univ.erase a) : Set W)).Connected := by
  let P := fun n => ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
    Narrow K k ∧ Fintype.card W = n
  have hn : ∃ n, P n := ⟨_,V,inferInstance,inferInstance,G,h,rfl⟩
  classical
  obtain ⟨W,i,d,K,hk,he⟩ := Nat.find_spec hn
  refine ⟨W,i,d,K,he.le.trans (Nat.find_min' hn ⟨V,_,_,G,h,rfl⟩),hk,?_⟩
  obtain ⟨H,hh,heH⟩ := max_bip K
  have hcore : Core K H k univ := by
    constructor
    · have hsize := full K
      rintro (⟨P,hp,_,hlt⟩|⟨P,hp,hc⟩)
      · let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hk.1.2.1
        obtain ⟨x⟩ := (inferInstance : Nonempty W)
        obtain ⟨y,e⟩ := hk.1.1.preconnected.exists_adj_of_nontrivial x
        have hlt' := hlt ⟨x,mem_univ _,y,mem_univ _,e⟩
        rw [univ_inter,heH] at hlt'
        have := cover_le hp
        have := hk.1.2.2
        omega
      · have := cover_le hp
        have := hk.2
        omega
    · intro S hs
      by_contra hf
      obtain ⟨T,ht,hc⟩ := core_of_failure hf
      have hle := Nat.find_min' hn (show P (Fintype.card ↥T) from
        ⟨_,_,_,_,hc.narrow hh,rfl⟩)
      rw [← he,Fintype.card_coe,← card_univ] at hle
      exact (card_lt_card hs).not_ge (hle.trans (card_le_card ht))
  exact fun a => hcore.no_art (mem_univ a)

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem Bad.four_more (hb : Bad G) : G.pathCoverNumber + 4 ≤ G.largestInducedForestSize := by
  by_contra! h
  obtain ⟨W,i,d,K,_,⟨hk,hf⟩,hn⟩ := Narrow.reduce (k := 4) (G := G) ⟨hb,h⟩
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hk.2.1
  have hl : 5 < K.largestInducedForestSize :=
    lt_of_not_ge fun hle => hk.fail (Tight.order_five hk.1 (.inl hle))
  have hig := hk.b_gap
  have ht : Tight.AtThree K := ⟨hk.1,by omega,by omega,by omega⟩
  obtain ⟨L,hi,hpc,a,b,_,hh⟩ := Tight.twins ht hn (by omega)
  exact hk.fail (Tight.twin_bound hk.1 hi hpc hh)

theorem Bad.four_gap (hb : Bad G) :
    G.largestInducedForestSize + 4 ≤ G.largestInducedBipartiteSubgraphSize := by
  have := hb.four_more
  have := hb.2.2
  omega

theorem full_three [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3 ∨
      G.largestInducedForestSize ≤ 5 ∨ G.largestInducedBipartiteSubgraphSize ≤ 9 ∨
      G.indepNum ≤ 4 ∨ Fintype.card V ≤ 9) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! hn
  have hb : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  have := hb.four_more
  have := hb.four_gap
  have hp : 1 < G.pathCoverNumber := lt_of_not_ge (fun hh => hb.fail (traceable hc hh))
  obtain ⟨H,_,he⟩ := max_bip G
  have := H.card_le_univ
  obtain ⟨A,B,_,ha,hb',hs⟩ := parts G
  have := ha.card_le_indepNum
  have := hb'.card_le_indepNum
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem LocalBad.path_missing (h : LocalBad G) (hp : G.pathCoverNumber ≤ 2)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hv : v ∉ H) :
    Piece G (univ \ {v}) ∧ Tight.Maximum G (univ \ {v}) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  have hn : 1 < G.pathCoverNumber := lt_of_not_ge fun h' => h.1.fail (traceable h.1.1 h')
  obtain ⟨P,hP,hc⟩ := (h.remove v hh he).2
  have hdis : Disjoint ({v} : Finset V) H := by simp [hv]
  rw [disjoint_iff_inter_eq_empty.mp hdis,card_empty] at hc
  have hsize : (univ \ ({v} : Finset V)).card + 1 = (univ : Finset V).card :=
    by simpa only [card_singleton] using card_sdiff_add_card_eq_card (subset_univ ({v} : Finset V))
  constructor
  · have hne : P.Nonempty := by
      by_contra h'
      have he' := hP.2.1
      simp [not_nonempty_iff_eq_empty.mp h'] at he'
      rw [← he',card_empty,card_univ] at hsize
      have := h.1.2.1
      omega
    have hcard := card_pos.mpr hne
    obtain ⟨T,rfl⟩ := card_eq_one.mp (show P.card = 1 by omega)
    have ht := hP.2.2 T (mem_singleton_self _)
    have he' : T = univ \ {v} := by simpa using hP.2.1
    exact he' ▸ ht
  · intro T ht
    have hne : T ≠ univ := by rintro rfl; exact hn.not_ge (Tight.path_full ht)
    have := card_lt_card (show T ⊂ univ from ⟨subset_univ _,fun h =>
      hne (Subset.antisymm (subset_univ _) h)⟩)
    omega

theorem LocalBad.outside_bound (h : LocalBad G) (hp : G.pathCoverNumber ≤ 2)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hv : v ∉ H) [DecidableRel G.Adj] :
    G.degree v + 2 ≤ G.indepNum := by
  obtain ⟨⟨x,y,p,hp',he'⟩,hm⟩ := h.path_missing hp hh he hv
  have hl : Tight.Linked G {v} := Tight.linked_clique (by simp)
  have hi : G.IsIndepSet (↑({v} : Finset V) : Set V) := by simp [isIndepSet_iff]
  have hx : G.neighborFinset v ⊆ univ \ {v} := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => ((G.mem_neighborFinset ..).mp hx).ne
      (mem_singleton.mp h).symm⟩
  rw [he'] at hm hx
  have hd : Disjoint ({v} : Finset V) p.support.toFinset := by rw [← he']; exact sdiff_disjoint.symm
  have ha := Tight.attachments hp' hm hl hd hx
    (fun x hx => ⟨v,mem_singleton_self _,((G.mem_neighborFinset ..).mp hx).symm⟩) Subset.rfl hi
  rwa [card_singleton,G.card_neighborFinset_eq_degree] at ha

theorem LocalBad.two_full (h : LocalBad G) (hp : G.pathCoverNumber ≤ 2)
    (hf : G.largestInducedForestSize ≤ 6) :
    G.largestInducedBipartiteSubgraphSize = Fintype.card V := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have := alpha_bound h.1.1
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  have := h.1.2.2
  have hh := b_of_parts hd ha hb
  have he' := (card_union_of_disjoint hd).trans he
  suffices hfull : A ∪ B = univ by rw [← he',hfull,card_univ]
  apply eq_univ_of_forall
  intro v
  by_contra hv
  have hdeg := h.outside_bound hp hh he' hv
  have hse : Tight.Separates G {v} (G.neighborFinset v) := by
    intro x hx y e
    rw [mem_singleton] at hx
    subst x
    exact .inr ((G.mem_neighborFinset ..).mpr e)
  have hsmall : (G.neighborFinset v).card ≤ 3 := by rw [G.card_neighborFinset_eq_degree]; omega
  have hma : ¬ A ⊆ {v} ∪ G.neighborFinset v := by
    intro h'
    have hA := card_le_card (show A ⊆ G.neighborFinset v from fun z hz =>
      (mem_union.mp (h' hz)).resolve_left (fun h'' => hv
        (mem_union_left _ ((mem_singleton.mp h'') ▸ hz))))
    rw [G.card_neighborFinset_eq_degree] at hA
    omega
  have hmb : ¬ B ⊆ {v} ∪ G.neighborFinset v := by
    intro h'
    have hB := card_le_card (show B ⊆ G.neighborFinset v from fun z hz =>
      (mem_union.mp (h' hz)).resolve_left (fun h'' => hv
        (mem_union_right _ ((mem_singleton.mp h'') ▸ hz))))
    rw [G.card_neighborFinset_eq_degree] at hB
    omega
  rcases Tight.cut_side ha hb hd (by omega) (by omega) hse hsmall hma hmb with h'|h'
  · exact hv (mem_union_left _ (h' (mem_singleton_self v)))
  · exact hv (mem_union_right _ (h' (mem_singleton_self v)))

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem LocalBad.bip_degree [DecidableRel G.Adj] (h : LocalBad G)
    (k : G.Coloring (Fin 2)) (ht : Fintype.card V ≤ G.largestInducedForestSize + 4)
    (v : V) : 3 ≤ G.degree v := by
  by_contra! hn
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  obtain ⟨H,hh,he⟩ := max_bip G
  obtain ⟨F,hv,hf,hm⟩ := (h.remove v hh he).1
  let A := univ.filter fun x => k x = k v
  let B := univ.filter fun x => k x ≠ k v
  have hab : A ∪ B = univ := by ext; simp [A,B,Classical.em]
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun x ha hb =>
    (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have ha : G.IsIndepSet A := fun _ hx _ hy _ e =>
    k.valid e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hb : G.IsIndepSet B := by
    intro x hx y hy _ e
    have hx := (mem_filter.mp hx).2
    have hy := (mem_filter.mp hy).2
    exact k.valid e (by omega)
  have hva : v ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have := Flow.four_exchange h.1.1 hf hm hab hd ha hb ht hv hva (by omega)
  have := H.card_le_univ
  have := h.1.2.2
  omega

theorem LocalBad.bip_five (h : LocalBad G) (hb : G.IsBipartite) :
    G.largestInducedForestSize + 5 ≤ Fintype.card V := by
  classical
  by_contra! hn
  obtain ⟨k⟩ := hb
  have ht : Fintype.card V ≤ G.largestInducedForestSize + 4 := by omega
  obtain ⟨x,y,_,_,hxy⟩ := h.1.bip_sum k
  have := h.bip_degree k ht x
  have := h.bip_degree k ht y
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem LocalBad.feedback (h : LocalBad G) :
    G.largestInducedForestSize + 5 ≤ Fintype.card V := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  have hh := h.1.four_gap
  have hb := Flow.b_le G
  by_contra! hn
  have he : G.largestInducedBipartiteSubgraphSize = Fintype.card V := by omega
  exact hn.not_ge (h.bip_five (Flow.full_bipartite he))

theorem LocalBad.seven (h : LocalBad G) : 7 ≤ G.largestInducedForestSize := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  by_contra! hn
  have := h.1.four_more
  have := h.two_full (by omega) (by omega)
  have := h.feedback
  have := alpha_bound h.1.1
  obtain ⟨A,B,_,ha,hb,he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  omega

theorem Bad.new_bounds (h : Bad G) :
    G.pathCoverNumber + 4 ≤ G.largestInducedForestSize ∧
    G.largestInducedForestSize + 4 ≤ G.largestInducedBipartiteSubgraphSize ∧
    G.largestInducedForestSize + 5 ≤ Fintype.card V ∧
    7 ≤ G.largestInducedForestSize ∧ 11 ≤ G.largestInducedBipartiteSubgraphSize ∧
    6 ≤ G.indepNum ∧ 12 ≤ Fintype.card V := by
  obtain ⟨W,i,d,K,hk,hf,ht,hn⟩ := h.localize
  have := hk.feedback
  have := hk.seven
  have := h.four_more
  have := h.four_gap
  obtain ⟨A,B,_,ha,hb,he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  omega

theorem six_full [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 6 ∨
      G.largestInducedBipartiteSubgraphSize ≤ 10 ∨ G.indepNum ≤ 5 ∨
      Fintype.card V ≤ 11 ∨ Fintype.card V ≤ G.largestInducedForestSize + 4 ∨
      G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! hn
  have hb : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  have := hb.new_bounds
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {a b x y z : V}

structure SixParts (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A B : Finset V) : Prop where
  left : G.IsIndepSet A
  right : G.IsIndepSet B
  hd : Disjoint A B
  all : A ∪ B = univ
  sizeA : A.card = 6
  sizeB : B.card = 6
  small : G.largestInducedForestSize ≤ 7
  low : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y → G.degree x + G.degree y ≤ 6

theorem SixParts.flip (h : SixParts G A B) : SixParts G B A :=
  ⟨h.right,h.left,h.hd.symm,(union_comm ..).trans h.all,h.sizeB,h.sizeA,h.small,
    fun x hx y hy hn => by rw [Nat.add_comm]; exact h.low y hy x hx (fun e => hn e.symm)⟩

theorem SixParts.sub (h : SixParts G A B) (hx : x ∈ A) : G.neighborFinset x ⊆ B := by
  intro y hy
  have e := (G.mem_neighborFinset ..).mp hy
  exact (mem_union.mp (show y ∈ A ∪ B by rw [h.all]; simp)).resolve_left
    (fun h' => h.left hx h' e.ne e)

theorem SixParts.common (h : SixParts G A B) (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) :
    2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  obtain ⟨r,_,s,_,hrs,er,er',es,es'⟩ := Tight.two_common h.right
    (by have := h.sizeB; have := h.small; omega)
    (Finset.disjoint_left.mp h.hd hx) (Finset.disjoint_left.mp h.hd hy) hn (h.left hx hy hn)
  exact one_lt_card.mpr ⟨r,by simp [er,er'],s,by simp [es,es'],hrs⟩

theorem SixParts.min (h : SixParts G A B) (hx : x ∈ A) : 2 ≤ G.degree x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by
    have := card_erase_add_one hx
    have := h.sizeA
    omega)
  rw [← G.card_neighborFinset_eq_degree]
  exact (h.common hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).trans
    (card_le_card inter_subset_left)

theorem SixParts.forced (h : SixParts G A B) (hx : x ∈ A) (hd : G.degree x ≤ 2)
    (hy : y ∈ G.neighborFinset x) (ha : a ∈ A) : G.Adj a y := by
  by_cases he : x = a
  · subst a; exact (G.mem_neighborFinset ..).mp hy
  have hh := h.common hx ha he
  have eq : G.neighborFinset x ∩ G.neighborFinset a = G.neighborFinset x :=
    eq_of_subset_of_card_le inter_subset_left (by rw [G.card_neighborFinset_eq_degree]; omega)
  exact (G.mem_neighborFinset ..).mp (mem_inter.mp (eq.symm ▸ hy :
    y ∈ G.neighborFinset x ∩ G.neighborFinset a)).2

theorem SixParts.one_low (h : SixParts G A B)
    (hx : x ∈ A) (hy : y ∈ A) (dx : G.degree x ≤ 2) (dy : G.degree y ≤ 2) : x = y := by
  by_contra hn
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [G.card_neighborFinset_eq_degree]; have := h.min hx; omega)
  have htB := h.sub hx ht
  have hty := (G.mem_neighborFinset ..).mpr (h.forced hx dx ht hy)
  have hpair : ({x,y} : Finset V) ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A \ {x,y}).card by
    have h' := card_sdiff_add_card_eq_card hpair
    rw [card_pair hn,h.sizeA] at h'
    omega)
  obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
  have hs : insert z {x,y} ⊆ A := insert_subset hza hpair
  have hi : G.IsIndepSet (↑(insert z {x,y} : Finset V) : Set V) :=
    fun _ hx _ hy => h.left (hs hx) (hs hy)
  have hi' : G.IsIndepSet (↑(B.erase t) : Set V) :=
    fun _ hx _ hy => h.right (mem_erase.mp hx).2 (mem_erase.mp hy).2
  have aux : ∀ r, G.degree r ≤ 2 → t ∈ G.neighborFinset r →
      ∀ u ∈ B.erase t, G.Adj r u → ∀ v ∈ B.erase t, G.Adj r v → u = v := by
    intro r dr hr u hu eu v hv ev
    have hc : ((G.neighborFinset r).erase t).card ≤ 1 := by
      have h' := card_erase_add_one hr
      rw [G.card_neighborFinset_eq_degree] at h'
      omega
    exact card_le_one.mp hc u (mem_erase.mpr ⟨(mem_erase.mp hu).1,(G.mem_neighborFinset ..).mpr eu⟩)
      v (mem_erase.mpr ⟨(mem_erase.mp hv).1,(G.mem_neighborFinset ..).mpr ev⟩)
  have hf := one_exception hi' hi z (by
    intro r hr hr'
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · contradiction
    · exact aux _ dx ht
    · exact aux _ dy hty)
  rw [card_union_of_disjoint (h.hd.symm.mono (erase_subset ..) hs),
    card_insert_of_notMem hzn,card_pair hn] at hf
  have := card_erase_add_one htB
  have := h.sizeB
  have := h.small
  omega

theorem SixParts.high (h : SixParts G A B) (hx : x ∈ A) (dx : 4 ≤ G.degree x)
    (hy : y ∈ B) : G.Adj x y := by
  by_contra hn
  have hc : (B \ G.neighborFinset x).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have := h.low x hx u hu (by simpa using hu')
    have := h.low x hx v hv (by simpa using hv')
    exact h.flip.one_low hu hv (by omega) (by omega)
  have hh := card_sdiff_add_card_eq_card (h.sub hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  have := h.low x hx y hy hn
  have := h.flip.min hy
  omega

theorem SixParts.two_high (h : SixParts G A B) (hx : x ∈ A) (dx : G.degree x ≤ 3) :
    ∃ y ∈ B, ∃ z ∈ B, y ≠ z ∧ 4 ≤ G.degree y ∧ 4 ≤ G.degree z := by
  let N := G.neighborFinset x
  have hN : N.card = G.degree x := G.card_neighborFinset_eq_degree _
  have hc : (∑ t ∈ A.erase x, 2) ≤
      ∑ t ∈ A.erase x, (N.filter fun y => G.Adj t y).card := by
    apply sum_le_sum
    intro t ht
    have he : (N.filter fun y => G.Adj t y) = N ∩ G.neighborFinset t := by ext; simp
    rw [he]
    exact h.common hx (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
  have hbound : (∑ t ∈ A.erase x, (N.filter fun y => G.Adj t y).card) ≤
      ∑ y ∈ N, (G.degree y - 1) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [← card_filter]
    have he : ((A.erase x).filter fun t => G.Adj t y) ⊆ (G.neighborFinset y).erase x := by
      intro t ht
      obtain ⟨ht,e⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨(mem_erase.mp ht).1,(G.mem_neighborFinset ..).mpr e.symm⟩
    have hxy : x ∈ G.neighborFinset y := (G.mem_neighborFinset ..).mpr
      ((G.mem_neighborFinset ..).mp hy).symm
    have hh := card_erase_add_one hxy
    rw [G.card_neighborFinset_eq_degree] at hh
    exact (card_le_card he).trans (by omega)
  have hten : 10 ≤ ∑ y ∈ N, (G.degree y - 1) := by
    have hA := card_erase_add_one hx
    rw [h.sizeA] at hA
    simpa [show (A.erase x).card = 5 by omega] using hc.trans hbound
  have hex : ∃ y ∈ N, 4 ≤ G.degree y := by
    by_contra! hn
    have hle : (∑ y ∈ N, (G.degree y - 1)) ≤ ∑ _ ∈ N, 2 :=
      sum_le_sum (fun y hy => by have := hn y hy; omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    omega
  obtain ⟨y,hy,dy⟩ := hex
  have hyB := h.sub hx hy
  have hy6 := card_le_card (h.flip.sub hyB)
  rw [G.card_neighborFinset_eq_degree,h.sizeA] at hy6
  have hex : ∃ z ∈ N.erase y, 4 ≤ G.degree z := by
    by_contra! hn
    have hle : (∑ z ∈ N.erase y, (G.degree z - 1)) ≤ ∑ _ ∈ N.erase y, 2 :=
      sum_le_sum (fun z hz => by have := hn z hz; omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    have := sum_erase_add N (fun z => G.degree z - 1) hy
    have := card_erase_add_one hy
    omega
  obtain ⟨z,hz,dz⟩ := hex
  exact ⟨y,hyB,z,h.sub hx (mem_erase.mp hz).2,(mem_erase.mp hz).1.symm,dy,dz⟩

set_option maxHeartbeats 500000 in
theorem SixParts.complete (h : SixParts G A B) (hx : x ∈ A) (hy : y ∈ B) :
    G.Adj x y := by
  by_contra hn
  have dx : G.degree x ≤ 3 := by_contra fun h' => hn (h.high hx (by omega) hy)
  have dy : G.degree y ≤ 3 := by_contra fun h' => hn (h.flip.high hy (by omega) hx).symm
  obtain ⟨r,hr,s,hs,hrs,dr,ds⟩ := h.two_high hx dx
  let T := B \ {r,s}
  have ht : T.card = 4 := by
    have h' := card_sdiff_add_card_eq_card (show ({r,s} : Finset V) ⊆ B from
      insert_subset hr (singleton_subset_iff.mpr hs))
    rw [h.sizeB,card_pair hrs] at h'
    unfold T; omega
  let L := A \ G.neighborFinset y
  have hl : 3 ≤ L.card := by
    have h' := card_sdiff_add_card_eq_card (h.flip.sub hy)
    rw [G.card_neighborFinset_eq_degree,h.sizeA] at h'
    unfold L; omega
  have hL : L ⊆ A := sdiff_subset
  have hlow : ∀ a ∈ L, G.degree a ≤ 3 := by
    intro a ha
    by_contra! h'
    exact (mem_sdiff.mp ha).2 ((G.mem_neighborFinset ..).mpr (h.high (hL ha) h' hy).symm)
  have he : ∀ a ∈ L, ∀ b ∈ T, G.Adj a b → ∀ c ∈ T, G.Adj a c → b = c := by
    intro a ha b hb eb c hc ec
    have hr' := (G.mem_neighborFinset ..).mpr (h.flip.high hr dr (hL ha)).symm
    have hs' := (G.mem_neighborFinset ..).mpr (h.flip.high hs ds (hL ha)).symm
    have hle : (G.neighborFinset a \ {r,s}).card ≤ 1 := by
      have hh := card_sdiff_add_card_eq_card (show ({r,s} : Finset V) ⊆ G.neighborFinset a from
        insert_subset hr' (singleton_subset_iff.mpr hs'))
      rw [card_pair hrs,G.card_neighborFinset_eq_degree] at hh
      have := hlow a ha
      omega
    exact card_le_one.mp hle b (mem_sdiff.mpr
      ⟨(G.mem_neighborFinset ..).mpr eb,(mem_sdiff.mp hb).2⟩) c
      (mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ec,(mem_sdiff.mp hc).2⟩)
  obtain ⟨U,hu,hcu⟩ := exists_subset_card_eq hl
  have hu' := hu.trans hL
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (A \ U).card by
    have hh := card_sdiff_add_card_eq_card hu'
    rw [h.sizeA,hcu] at hh
    omega)
  have hw' := insert_subset (mem_sdiff.mp hw).1 hu'
  have hT : T ⊆ B := sdiff_subset
  have hi : G.IsIndepSet T := fun _ hx _ hy => h.right (hT hx) (hT hy)
  have hj : G.IsIndepSet (↑(insert w U) : Set V) := fun _ hx _ hy => h.left (hw' hx) (hw' hy)
  have hf := one_exception hi hj w (fun a ha hne => he a (hu ((mem_insert.mp ha).resolve_left hne)))
  rw [card_union_of_disjoint (h.hd.symm.mono hT hw'),card_insert_of_notMem (mem_sdiff.mp hw).2,
    ht,hcu] at hf
  have := h.small
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem complete_path {K : SimpleGraph V} (hd : Disjoint A B)
    (he : A ∪ B = univ) (ha : A.card = 6) (hb : B.card = 5 ∨ B.card = 6)
    (hall : ∀ a ∈ A, ∀ b ∈ B, K.Adj a b) : K.pathCoverNumber ≤ 1 := by
  apply Tight.path_full
  rcases hb with hb|hb
  · obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < A.card by omega)
    have hc := card_erase_add_one ha'
    obtain ⟨b,hb',v,p,hp,hp'⟩ := alternating (hd.symm.mono_right (erase_subset a A))
      (by omega) (card_pos.mp (by omega : 0 < B.card)) (G := K)
      (fun b hb a ha => (hall a (mem_erase.mp ha).2 b hb).symm)
    have han : a ∉ p.support := by
      rw [← List.mem_toFinset,← hp']
      simp [Finset.disjoint_left.mp hd ha']
    refine ⟨a,v,p.cons (hall a ha' b hb'),hp.cons han,?_⟩
    rw [Walk.support_cons,List.toFinset_cons,← hp',union_comm,← insert_union,insert_erase ha',he]
  · obtain ⟨a,_,hbeg⟩ := alternating hd (by omega) (card_pos.mp (by omega)) hall
    exact ⟨a,he ▸ hbeg⟩

theorem six_closure (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A ∪ B = univ) (hA : A.card = 6) (hB : B.card = 5 ∨ B.card = 6)
    (hf : G.largestInducedForestSize ≤ 7)
    (hsat : ∀ (K : SimpleGraph V) [DecidableRel K.Adj], G ≤ K → K.IsIndepSet A → K.IsIndepSet B →
      K.largestInducedForestSize ≤ 7 →
      (∀ a ∈ A, ∀ b ∈ B, ¬K.Adj a b → K.degree a + K.degree b ≤ B.card) →
      ∀ a ∈ A, ∀ b ∈ B, K.Adj a b) :
    G.pathCoverNumber ≤ 1 := by
  classical
  by_contra! hn
  let _ := Fintype.ofFinite (SimpleGraph V)
  let C := univ.filter fun K : SimpleGraph V =>
    G ≤ K ∧ 1 < K.pathCoverNumber ∧ K.IsIndepSet A ∧ K.IsIndepSet B
  have hne : C.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,hn,ha,hb⟩⟩
  obtain ⟨K,hk,hm⟩ := Finset.exists_maximal hne
  obtain ⟨_,hg,hp,ha',hb'⟩ := mem_filter.mp hk
  have hall : ∀ v, v ∉ A → v ∈ B := fun v hv =>
    (mem_union.mp (show v ∈ A ∪ B by rw [he]; simp)).resolve_left hv
  let k : K.Coloring (Fin 2) := Coloring.mk (fun x => if x ∈ A then 0 else 1) (by
    intro u v e
    change (if u ∈ A then (0 : Fin 2) else 1) ≠ (if v ∈ A then 0 else 1)
    split <;> split
    · exact (ha' ‹u ∈ A› ‹v ∈ A› e.ne e).elim
    · decide
    · decide
    · exact (hb' (hall u ‹u ∉ A›) (hall v ‹v ∉ A›) e.ne e).elim)
  apply hp.not_ge
  apply complete_path hd he hA hB
  apply hsat K hg ha' hb' ((forest_anti hg).trans hf)
  intro a hax b hby hxy
  have haB := Finset.disjoint_left.mp hd hax
  have hbA := Finset.disjoint_left.mp hd.symm hby
  have hn' : a ≠ b := by rintro rfl; contradiction
  have hlt : (K ⊔ edge a b).pathCoverNumber < K.pathCoverNumber := by
    by_contra! h'
    have hle : K ⊔ edge a b ≤ K :=
      hm (mem_filter.mpr ⟨mem_univ _,hg.trans le_sup_left,hp.trans_le h',
        protect_side ha' (fun _ => hbA),protect_side hb' (fun h => (haB h).elim)⟩) le_sup_left
    exact hxy (hle ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hn'⟩))))
  have hc : k a ≠ k b := by
    change (if a ∈ A then (0 : Fin 2) else 1) ≠ (if b ∈ A then 0 else 1)
    simp [hax,hbA]
  have ho := (restore hlt).2.ore_bip k hc
  have hsize := card_union_of_disjoint hd
  rw [he,card_univ] at hsize
  omega

theorem six_six (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A ∪ B = univ) (hA : A.card = 6) (hB : B.card = 6)
    (hf : G.largestInducedForestSize ≤ 7) :
    G.pathCoverNumber ≤ 1 := by
  apply six_closure hd ha hb he hA (.inr hB) hf
  intro K d hg ha' hb' hf' hl
  rw [hB] at hl
  have h : SixParts K A B := ⟨ha',hb',hd,he,hA,hB,hf',hl⟩
  exact fun _ hx _ hy => h.complete hx hy

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y z r s : V}

theorem thin_rows (ha : G.IsIndepSet A) (hb : G.IsIndepSet B) (hd : Disjoint A B)
    (hT : T ⊆ B) (hS : S ⊆ A) (hk : k ≤ S.card) (hk' : k < A.card)
    (hl : ∀ x ∈ S, (G.neighborFinset x ∩ T).card ≤ 1) :
    T.card + (k+1) ≤ G.largestInducedForestSize := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hk
  have hu' := hu.trans hS
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (A \ U).card by
    have := card_sdiff_add_card_eq_card hu'
    omega)
  have hw' := insert_subset (mem_sdiff.mp hw).1 hu'
  have hi : G.IsIndepSet T := fun _ hx _ hy => hb (hT hx) (hT hy)
  have hj : G.IsIndepSet (↑(insert w U) : Set V) := fun _ hx _ hy => ha (hw' hx) (hw' hy)
  have hf := one_exception hi hj w (by
    intro a ha hne b hb eb c hc ec
    exact card_le_one.mp (hl _ (hu ((mem_insert.mp ha).resolve_left hne)))
      b (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr eb,hb⟩)
      c (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ec,hc⟩))
  rwa [card_union_of_disjoint (hd.symm.mono hT hw'),card_insert_of_notMem (mem_sdiff.mp hw).2,hc] at hf

structure FiveSide (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A B : Finset V) : Prop where
  left : G.IsIndepSet A
  right : G.IsIndepSet B
  hd : Disjoint A B
  all : A ∪ B = univ
  sizeA : A.card = 6
  sizeB : B.card = 5
  small : G.largestInducedForestSize ≤ 7
  pos : ∀ x ∈ A, 0 < G.degree x
  low : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y → G.degree x + G.degree y ≤ 5

theorem FiveSide.subA (h : FiveSide G A B) (hx : x ∈ A) : G.neighborFinset x ⊆ B := by
  intro y hy
  have e := (G.mem_neighborFinset ..).mp hy
  exact (mem_union.mp (show y ∈ A ∪ B by rw [h.all]; simp)).resolve_left
    (fun h' => h.left hx h' e.ne e)

theorem FiveSide.subB (h : FiveSide G A B) (hx : x ∈ B) : G.neighborFinset x ⊆ A := by
  intro y hy
  have e := (G.mem_neighborFinset ..).mp hy
  exact (mem_union.mp (show y ∈ A ∪ B by rw [h.all]; simp)).resolve_right
    (fun h' => h.right hx h' e.ne e)

theorem FiveSide.common (h : FiveSide G A B) (hx : x ∈ B) (hy : y ∈ B) (hn : x ≠ y) :
    2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  obtain ⟨r,_,s,_,hrs,er,er',es,es'⟩ := Tight.two_common h.left
    (by have := h.sizeA; have := h.small; omega)
    (Finset.disjoint_left.mp h.hd.symm hx) (Finset.disjoint_left.mp h.hd.symm hy) hn (h.right hx hy hn)
  exact one_lt_card.mpr ⟨r,by simp [er,er'],s,by simp [es,es'],hrs⟩

theorem FiveSide.min (h : FiveSide G A B) (hx : x ∈ B) : 2 ≤ G.degree x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase x).card by
    have := card_erase_add_one hx
    have := h.sizeB
    omega)
  rw [← G.card_neighborFinset_eq_degree]
  exact (h.common hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).trans
    (card_le_card inter_subset_left)

theorem FiveSide.universal (h : FiveSide G A B) (hx : x ∈ A) (dx : 4 ≤ G.degree x)
    (hy : y ∈ B) : G.Adj x y :=
  by_contra fun hn => by have := h.min hy; have := h.low x hx y hy hn; omega

theorem FiveSide.at_most_three (h : FiveSide G A B) (hx : x ∈ A) (hy : y ∈ B)
    (hne : ¬G.Adj x y) : G.degree y ≤ 3 := by
  by_contra! hd
  have hsd := card_sdiff_add_card_eq_card (h.subB hy)
  rw [G.card_neighborFinset_eq_degree,h.sizeA] at hsd
  have hlt : G.degree y < 6 := by
    have := card_pos.mpr (show (A \ G.neighborFinset y).Nonempty from
      ⟨x,mem_sdiff.mpr ⟨hx,fun e => hne ((G.mem_neighborFinset ..).mp e).symm⟩⟩)
    omega
  by_cases h' : G.degree y = 4
  · have ht := thin_rows (k := 2) h.left h.right h.hd (Subset.refl B)
      (show A \ G.neighborFinset y ⊆ A from sdiff_subset)
      (by omega) (by rw [h.sizeA]; decide) (by
        intro z hz
        obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
        have := h.low z hz y hy (fun e => hn ((G.mem_neighborFinset ..).mpr e.symm))
        exact (card_le_card inter_subset_left).trans (by rw [G.card_neighborFinset_eq_degree]; omega))
    rw [h.sizeB] at ht
    have := h.small
    omega
  have hdx : G.degree x = 0 := by have := h.low x hx y hy hne; omega
  have := h.pos x hx
  omega

theorem FiveSide.forced (h : FiveSide G A B) (hx : x ∈ B) (dx : G.degree x ≤ 2)
    (hy : y ∈ G.neighborFinset x) (hb : z ∈ B) : G.Adj z y := by
  by_cases he : x = z
  · subst z; exact (G.mem_neighborFinset ..).mp hy
  have hh := h.common hx hb he
  have eq : G.neighborFinset x ∩ G.neighborFinset z = G.neighborFinset x :=
    eq_of_subset_of_card_le inter_subset_left (by rw [G.card_neighborFinset_eq_degree]; omega)
  exact (G.mem_neighborFinset ..).mp (mem_inter.mp (eq.symm ▸ hy :
    y ∈ G.neighborFinset x ∩ G.neighborFinset z)).2

theorem FiveSide.one_low (h : FiveSide G A B)
    (hx : x ∈ B) (hy : y ∈ B) (dx : G.degree x ≤ 2) (dy : G.degree y ≤ 2) : x = y := by
  by_contra hn
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [G.card_neighborFinset_eq_degree]; have := h.min hx; omega)
  have htA := h.subB hx ht
  have hty := (G.mem_neighborFinset ..).mpr (h.forced hx dx ht hy)
  have hpair : ({x,y} : Finset V) ⊆ B := insert_subset hx (singleton_subset_iff.mpr hy)
  have hl := thin_rows (k := 2) h.right h.left h.hd.symm (erase_subset t A) hpair
    (card_pair hn).ge (by rw [h.sizeB]; decide) (by
      intro z hz
      have hzt : t ∈ G.neighborFinset z ∧ G.degree z ≤ 2 := by
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact ⟨ht,dx⟩
        · exact ⟨hty,dy⟩
      have h' := card_erase_add_one hzt.1
      rw [G.card_neighborFinset_eq_degree] at h'
      apply le_trans (b := ((G.neighborFinset z).erase t).card)
      · apply card_le_card
        intro w hw
        exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1,(mem_inter.mp hw).1⟩
      omega)
  have := card_erase_add_one htA
  have := h.sizeA
  have := h.small
  omega

theorem FiveSide.low_row (h : FiveSide G A B) (hx : x ∈ A) (hy : y ∈ B)
    (hn : ¬ G.Adj x y) : G.degree x ≤ 2 := by
  have hv : G.degree x ≤ 3 := by have := h.min hy; have := h.low x hx y hy hn; omega
  by_contra! h'
  have hc : (B \ G.neighborFinset x).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨hr,hxr⟩ := mem_sdiff.mp hr
    obtain ⟨hs,hxs⟩ := mem_sdiff.mp hs
    have := h.low x hx r hr (by simpa using hxr)
    have := h.low x hx s hs (by simpa using hxs)
    exact h.one_low hr hs (by omega) (by omega)
  have hh := card_sdiff_add_card_eq_card (h.subA hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  omega

theorem FiveSide.two_high (h : FiveSide G A B) (hx : x ∈ B) (dx : G.degree x ≤ 3) :
    ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ 4 ≤ G.degree y ∧ 4 ≤ G.degree z := by
  let N := G.neighborFinset x
  have hN : N.card = G.degree x := G.card_neighborFinset_eq_degree _
  have hc : (∑ t ∈ B.erase x, 2) ≤
      ∑ t ∈ B.erase x, (N.filter fun y => G.Adj t y).card := by
    apply sum_le_sum
    intro t ht
    have he : (N.filter fun y => G.Adj t y) = N ∩ G.neighborFinset t := by ext; simp
    rw [he]
    exact h.common hx (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
  have hbound : (∑ t ∈ B.erase x, (N.filter fun y => G.Adj t y).card) ≤
      ∑ y ∈ N, (G.degree y - 1) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [← card_filter]
    have he : ((B.erase x).filter fun t => G.Adj t y) ⊆ (G.neighborFinset y).erase x := by
      intro t ht
      obtain ⟨ht,e⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨(mem_erase.mp ht).1,(G.mem_neighborFinset ..).mpr e.symm⟩
    have hxy : x ∈ G.neighborFinset y := (G.mem_neighborFinset ..).mpr
      ((G.mem_neighborFinset ..).mp hy).symm
    have hh := card_erase_add_one hxy
    rw [G.card_neighborFinset_eq_degree] at hh
    exact (card_le_card he).trans (by omega)
  have hten : 8 ≤ ∑ y ∈ N, (G.degree y - 1) := by
    have hB := card_erase_add_one hx
    rw [h.sizeB] at hB
    simpa [show (B.erase x).card = 4 by omega] using hc.trans hbound
  have hsmall : ∀ z ∈ N, G.degree z < 4 → G.degree z ≤ 2 := by
    intro z hz h'
    have ha := h.subB hx hz
    have hex : ∃ b ∈ B, ¬ G.Adj z b := by
      by_contra! hall
      have hh := card_le_card (show B ⊆ G.neighborFinset z from fun b hb =>
        (G.mem_neighborFinset ..).mpr (hall b hb))
      rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
      omega
    obtain ⟨b,hb,he⟩ := hex
    exact h.low_row ha hb he
  have hex : ∃ y ∈ N, 4 ≤ G.degree y := by
    by_contra! hn
    have hle : (∑ y ∈ N, (G.degree y - 1)) ≤ ∑ _ ∈ N, 2 :=
      sum_le_sum (fun y hy => by have := hn y hy; omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    omega
  obtain ⟨y,hy,dy⟩ := hex
  have hyA := h.subB hx hy
  have hy5 := card_le_card (h.subA hyA)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hy5
  have hex : ∃ z ∈ N.erase y, 4 ≤ G.degree z := by
    by_contra! hn
    have hle : (∑ z ∈ N.erase y, (G.degree z - 1)) ≤ ∑ _ ∈ N.erase y, 1 :=
      sum_le_sum (fun z hz => by have := hsmall z (mem_erase.mp hz).2 (hn z hz); omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hle
    have := sum_erase_add N (fun z => G.degree z - 1) hy
    have := card_erase_add_one hy
    omega
  obtain ⟨z,hz,dz⟩ := hex
  exact ⟨y,hyA,z,h.subB hx (mem_erase.mp hz).2,(mem_erase.mp hz).1.symm,dy,dz⟩

theorem FiveSide.complete (h : FiveSide G A B) (hx : x ∈ A) (hy : y ∈ B) :
    G.Adj x y := by
  by_contra hn
  have dx := h.low_row hx hy hn
  obtain ⟨r,hr,s,hs,hrs,dr,ds⟩ := h.two_high hy (h.at_most_three hx hy hn)
  have hh := card_sdiff_add_card_eq_card (h.subA hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  have hle : 3 ≤ (B \ G.neighborFinset x).card := by omega
  have hpair : ({r,s} : Finset V) ⊆ A := insert_subset hr (singleton_subset_iff.mpr hs)
  have hf := thin_rows h.right h.left h.hd.symm (sdiff_subset (t := {r,s}))
    sdiff_subset hle (by rw [h.sizeB]; decide) (by
      intro v hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      have h₁ := h.at_most_three hx hv (by simpa using hn)
      have h₂ : ({r,s} : Finset V) ⊆ G.neighborFinset v := insert_subset
        ((G.mem_neighborFinset ..).mpr (h.universal hr dr hv).symm)
        (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr (h.universal hs ds hv).symm))
      have hc := card_sdiff_add_card_eq_card h₂
      rw [G.card_neighborFinset_eq_degree,card_pair hrs] at hc
      apply le_trans (b := (G.neighborFinset v \ {r,s}).card)
      · apply card_le_card
        intro w hw
        exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1,(mem_sdiff.mp (mem_inter.mp hw).2).2⟩
      omega)
  have hc := card_sdiff_add_card_eq_card hpair
  rw [card_pair hrs,h.sizeA] at hc
  have := h.small
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem six_five (hc : G.Connected) (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A ∪ B = univ) (hA : A.card = 6) (hB : B.card = 5)
    (hf : G.largestInducedForestSize ≤ 7) :
    G.pathCoverNumber ≤ 1 := by
  have hnt : 1 < Fintype.card V := by
    have := A.card_le_univ
    omega
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hnt
  apply six_closure hd ha hb he hA (.inl hB) hf
  intro K d hg ha' hb' hf' hl
  rw [hB] at hl
  have hpos : ∀ x ∈ A, 0 < K.degree x := by
    intro x _
    obtain ⟨y,e⟩ := hc.preconnected.exists_adj_of_nontrivial x
    rw [← K.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨y,(K.mem_neighborFinset ..).mpr (hg e)⟩
  have h : FiveSide K A B := ⟨ha',hb',hd,he,hA,hB,hf',hpos,hl⟩
  exact fun _ hx _ hy => h.complete hx hy

theorem trace_eleven_twelve (hc : G.Connected)
    (hcard : Fintype.card V ≤ G.largestInducedBipartiteSubgraphSize)
    (hsize : 11 ≤ Fintype.card V) (hf : G.largestInducedForestSize ≤ 7) :
    G.pathCoverNumber ≤ 1 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have hall : A ∪ B = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_union_of_disjoint hd,he,card_univ]; exact hcard)
  have := alpha_bound hc
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  by_cases h : B.card < 6
  · exact six_five hc hd ha hb hall (by omega) (by omega) hf
  by_cases h' : A.card < 6
  · exact six_five hc hd.symm hb ha ((union_comm ..).trans hall) (by omega) (by omega) hf
  exact six_six hd ha hb hall (by omega) (by omega) hf

theorem LocalBad.critical (h : LocalBad G)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize) :
    Critical G H univ := by
  refine ⟨?_,h.2 H hh⟩
  rintro ⟨P,hp,_,hlt⟩
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨y,e⟩ := h.1.1.preconnected.exists_adj_of_nontrivial x
  have hh := hlt ⟨x,mem_univ _,y,mem_univ _,e⟩
  rw [univ_inter,he] at hh
  have := cover_le hp
  have := full G
  have := h.1.2.2
  omega

theorem LocalBad.eleven_core (h : LocalBad G)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hf : G.largestInducedForestSize = 7) (hb : 11 ≤ H.card) (hn : Fintype.card V ≤ 12) :
    False := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  by_cases he' : H = univ
  · rw [he',card_univ] at he hb
    exact h.1.fail (traceable h.1.1 (trace_eleven_twelve h.1.1 he.le hb hf.le))
  have hlt := card_lt_card (show H ⊂ univ from ⟨subset_univ _,fun h =>
    he' (Subset.antisymm (subset_univ _) h)⟩)
  rw [card_univ] at hlt
  have hsz := card_sdiff_add_card_eq_card (subset_univ H)
  rw [card_univ] at hsz
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (univ \ H).card = 1 by omega)
  have hu : univ \ {v} = H := by
    rw [← hv]; ext; simp
  have hc : (G.induce H).Connected := by
    have hh' := (h.critical hh he).no_articulation (mem_univ v)
    rwa [← sdiff_singleton_eq_erase,hu] at hh'
  have hcard : Fintype.card (↑H : Set V) = H.card := Fintype.card_coe H
  have hB := local_b hh H
  rw [inter_self] at hB
  have hp := trace_eleven_twelve hc (hcard.le.trans hB) (hb.trans hcard.ge)
    ((forest_restrict G H).1.trans hf.le)
  obtain ⟨P,hP,hc'⟩ := local_cover G H
  have haux := add_piece (T := {v}) (S := univ) (P := P) (G := G)
    (by rwa [hu]) (subset_univ _) ⟨v,v,.nil,.nil,by simp⟩
  have := (cover_le haux).trans (card_insert_le ..)
  have := h.1.2.2
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem LocalBad.thirteen (h : LocalBad G) : 13 ≤ Fintype.card V := by
  by_contra! hn
  have := h.feedback
  have := h.seven
  have := h.1.four_gap
  obtain ⟨H,hh,he⟩ := max_bip G
  exact h.eleven_core hh he (by omega) (by omega) (by omega)

theorem Bad.thirteen (h : Bad G) : 13 ≤ Fintype.card V := by
  obtain ⟨W,i,d,K,hk,_,_,hn⟩ := h.localize
  exact hk.thirteen.trans hn

theorem twelve [Nontrivial V] (hc : G.Connected) (hn : Fintype.card V ≤ 12) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! h
  have hb : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  have := hb.thirteen
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {a b c d u v w x y z : V} {S T X Y Z R A B : Finset V} {p : G.Walk u v}

def Mark (G : SimpleGraph V) (x : V) (S : Finset V) (a : V) :=
  ∃ L R, S = L ∪ R ∧ Disjoint L R ∧ Begins G R a ∧ Begins G (insert x L) x

theorem Mark.mem (hm : Mark G x S a) : a ∈ S := by
  obtain ⟨L,R,rfl,_,⟨v,p,hp,rfl⟩,_⟩ := hm
  exact mem_union_right _ (List.mem_toFinset.mpr p.start_mem_support)

theorem mark_start (hp : Begins G S a) (x : V) : Mark G x S a :=
  ⟨∅,S,by simp,by simp,hp,x,.nil,.nil,by simp⟩

theorem mark_succ (hp : p.IsPath) (hx : x ∉ p.support.toFinset) {i : ℕ}
    (hi : i < p.length) (ex : G.Adj x (p.getVert i)) :
    Mark G x p.support.toFinset (p.getVert (i+1)) := by
  obtain ⟨l,r,hl,hr,hd,he⟩ := split_at hp i hi
  have hn : x ∉ l.reverse.support := by
    rw [he] at hx
    simpa using (show x ∉ l.support.toFinset from fun h => hx (mem_union_left _ h))
  exact ⟨_,_,he,hd,⟨_,r,hr,rfl⟩,_,l.reverse.cons ex,hl.reverse.cons hn,by simp⟩

theorem marked_pair (hp : p.IsPath) (hx : x ∉ p.support.toFinset)
    (hn : ¬ Piece G (insert x p.support.toFinset)) {i j : ℕ} (hi : i < j)
    (hj : j < p.length) (ei : G.Adj x (p.getVert i)) (ej : G.Adj x (p.getVert j)) :
    ¬ G.Adj (p.getVert (i+1)) (p.getVert (j+1)) := by
  intro e
  obtain ⟨L,M,N,he,hd₁,hd₂,hL,hM,hN⟩ := two_splits hp hi hj
  have hd : Disjoint ({x} : Finset V) p.support.toFinset := by simpa using hx
  rw [he,disjoint_union_right,disjoint_union_right] at hd
  rw [disjoint_union_left] at hd₂
  have h₁ := hL.link (Route.one G x) ei.symm hd.1.1.symm
  have h₂ := h₁.link hM.rev ej (disjoint_union_left.mpr ⟨hd₁,hd.1.2⟩)
  have h₃ := h₂.link hN e (by simp only [disjoint_union_left]; tauto)
  apply hn
  rw [show insert x p.support.toFinset = L ∪ {x} ∪ M ∪ N by
    rw [he,← singleton_union]; ac_rfl]
  exact ⟨_,h₃.start⟩

theorem marked_first (hp : p.IsPath) (hx : x ∉ p.support.toFinset)
    (hn : ¬ Piece G (insert x p.support.toFinset)) {i : ℕ} (hi : i < p.length)
    (ei : G.Adj x (p.getVert i)) : ¬ G.Adj u (p.getVert (i+1)) := by
  intro e
  obtain ⟨l,r,hl,hr,hd,he⟩ := split_at hp i hi
  obtain ⟨q,hq,heq⟩ := pair hl.reverse hr e (by simpa using hd)
  simp only [Walk.support_reverse,List.toFinset_reverse] at heq
  rw [he,heq] at hn hx
  exact hn ⟨_,_,q.cons ei,hq.cons (by simpa using hx),by simp⟩

theorem Mark.avoid (hm : Mark G x S a) (hx : x ∉ S)
    (hn : ¬Piece G (insert x S)) : ¬ G.Adj x a := by
  intro e
  obtain ⟨L,R,rfl,hd,hR,hL⟩ := hm
  have hdis : Disjoint (insert x L) R :=
    disjoint_insert_left.mpr ⟨fun h => hx (mem_union_right _ h),hd⟩
  rw [← insert_union] at hn
  exact hn (join_piece hdis hL hR e)

theorem path_marks [Fintype V] [DecidableRel G.Adj] (hs : Piece G S) (hx : x ∉ S)
    (hn : ¬Piece G (insert x S)) :
    ∃ W : Finset V, G.IsIndepSet W ∧ (∀ a ∈ W, Mark G x S a) ∧
      (S ∩ G.neighborFinset x).card + 1 ≤ W.card := by
  obtain ⟨u,v,p,hp,rfl⟩ := hs
  let M := (range p.length).filter fun i => G.Adj x (p.getVert i)
  let Y := M.image fun i => p.getVert (i+1)
  have hm : ∀ i ∈ M, i < p.length ∧ G.Adj x (p.getVert i) := by simp [M]
  have hsub : p.support.toFinset ∩ G.neighborFinset x ⊆ M.image p.getVert := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_inter.mp hy
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hy)
    have he := (G.mem_neighborFinset ..).mp e
    have hi' : i < p.length := by
      rcases hi.eq_or_lt with h|h
      · rw [h,Walk.getVert_length] at he
        have hq : Route G p.support.toFinset u v := ⟨p,hp,rfl⟩
        exact ((mark_start hq.rev.start x).avoid hx hn he).elim
      exact h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',he⟩,rfl⟩
  have hcard : Y.card = M.card := by
    apply card_image_of_injOn
    intro i hi j hj h
    exact Nat.succ.inj (hp.getVert_injOn (x₁ := i+1) (x₂ := j+1)
      (hm i hi).1 (hm j hj).1 h)
  have hi : G.IsIndepSet Y := by
    intro a ha b hb hab e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨hi,ei⟩ := hm i hi
    obtain ⟨hj,ej⟩ := hm j hj
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact marked_pair hp hx hn hij hj ei ej e
    · exact hab rfl
    · exact marked_pair hp hx hn hij hi ej ei e.symm
  refine ⟨insert u Y,insert_ind hi ?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact marked_first hp hx hn (hm i hi).1 (hm i hi).2
  · intro a ha
    rcases mem_insert.mp ha with h|ha
    · rw [h]; exact mark_start ⟨v,p,hp,rfl⟩ x
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mark_succ hp hx (hm i hi).1 (hm i hi).2
  · have hu : u ∉ Y := by
      intro ha
      obtain ⟨i,hi,heq⟩ := mem_image.mp ha
      have := hp.getVert_injOn (x₁ := i+1) (x₂ := 0) (hm i hi).1 (Nat.zero_le _)
        (by simpa using heq)
      omega
    rw [card_insert_of_notMem hu,hcard]
    exact Nat.add_le_add_right ((card_le_card hsub).trans card_image_le) 1

end Wall40R2.Tight
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

open Wall40R2.Tight
variable {x y z : V} {P : Finset (Finset V)}

theorem join_through (hd : Disjoint A B) (hx : x ∉ B)
    (ha : Begins G (insert x A) x) (hb : Begins G (insert x B) x) :
    Piece G (insert x (A ∪ B)) := by
  obtain ⟨u,p,hp,he⟩ := ha
  obtain ⟨v,q,hq,he'⟩ := hb
  have hh := hq.support_nodup
  rw [← q.cons_tail_support,List.nodup_cons] at hh
  have htl : q.support.tail.toFinset = B := by
    ext z
    rw [← q.cons_tail_support,List.toFinset_cons] at he'
    have h : z ∈ insert x B ↔ z ∈ insert x q.support.tail.toFinset := by rw [he']
    have hxn : x ∉ q.support.tail.toFinset := by simpa using hh.1
    simp only [mem_insert] at h
    grind
  refine ⟨_,_,p.reverse.append q,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
    refine ⟨hp.reverse.support_nodup,hh.2,?_⟩
    intro z hz hz'
    have ha' : z ∈ insert x A := by rw [he]; simpa using hz
    have hb' : z ∈ B := htl ▸ List.mem_toFinset.mpr hz'
    exact Finset.disjoint_left.mp (disjoint_insert_left.mpr ⟨hx,hd⟩) ha' hb'
  · rw [Walk.support_append,List.toFinset_append,Walk.support_reverse,List.toFinset_reverse,
      htl,← he,insert_union]

theorem connect_marks (hd : Disjoint S T) (hx : x ∉ S) (hx' : x ∉ T)
    (hy : Mark G x S y) (hz : Mark G x T z) (e : G.Adj y z) :
    ∃ U W : Finset V, Disjoint U W ∧ U ∪ W = insert x (S ∪ T) ∧ Piece G U ∧ Piece G W := by
  obtain ⟨L,R,rfl,h₁,hR,hL⟩ := hy
  obtain ⟨M,N,rfl,h₂,hN,hM⟩ := hz
  simp only [disjoint_union_left,disjoint_union_right] at hd
  simp only [mem_union,not_or] at hx hx'
  refine ⟨_,_,?_,?_,join_through hd.1.1 hx'.1 hL hM,join_piece hd.2.2 hR hN e⟩
  · exact disjoint_insert_left.mpr ⟨by simp [hx.2,hx'.2],disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨h₁,hd.2.1⟩,disjoint_union_right.mpr ⟨hd.1.2.symm,h₂⟩⟩⟩
  · rw [insert_union]; congr 1; ac_rfl

variable [Fintype V]

def MinusOne (G : SimpleGraph V) [Fintype V] [DecidableEq V] (x : V)
    (P : Finset (Finset V)) :=
  Covers G (univ \ {x}) P ∧ P.card < G.pathCoverNumber

theorem MinusOne.out (h : MinusOne G x P) (hs : S ∈ P) : x ∉ S :=
  fun hx => (mem_sdiff.mp (piece_sub h.1 hs hx)).2 (mem_singleton_self _)

theorem MinusOne.single (h : MinusOne G x P) (hs : S ∈ P) : ¬ Piece G (insert x S) := by
  intro he
  have hc := drop_piece h.1 hs
  have hu : (univ \ {x}) \ S = univ \ insert x S := by rw [sdiff_sdiff_left,singleton_union]
  rw [hu] at hc
  have := (cover_le (add_piece hc (subset_univ _) he)).trans (card_insert_le ..)
  have := card_erase_add_one hs
  have := h.2
  omega

theorem MinusOne.cross (h : MinusOne G x P) (hs : S ∈ P) (ht : T ∈ P) (hn : S ≠ T)
    (hy : Mark G x S y) (hz : Mark G x T z) : ¬G.Adj y z := by
  intro e
  obtain ⟨U,W,hd,hu,hU,hW⟩ :=
    connect_marks (h.1.1 _ hs _ ht hn) (h.out hs) (h.out ht) hy hz e
  have ht' : T ∈ P.erase S := mem_erase.mpr ⟨hn.symm,ht⟩
  have hc := drop_piece (drop_piece h.1 hs) ht'
  rw [sdiff_sdiff_left,sdiff_sdiff_left,singleton_union,← hu,← sdiff_sdiff_left] at hc
  have hw : W ⊆ univ \ U := fun _ hw =>
    mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp hd.symm hw⟩
  have := (cover_le (add_piece (add_piece hc hw hW) (subset_univ _) hU)).trans (card_insert_le ..)
  have := card_insert_le W ((P.erase S).erase T)
  have := card_erase_add_one hs
  have := card_erase_add_one ht'
  have := h.2
  omega

theorem MinusOne.independent [DecidableRel G.Adj] (h : MinusOne G x P) :
    ∃ I : Finset V, G.IsIndepSet I ∧ x ∈ I ∧ G.degree x + P.card + 1 ≤ I.card := by
  have hsel : ∀ S ∈ P, ∃ W : Finset V, G.IsIndepSet W ∧ (∀ a ∈ W, Mark G x S a) ∧
      (S ∩ G.neighborFinset x).card + 1 ≤ W.card :=
    fun S hs => path_marks (h.1.2.2 S hs) (h.out hs) (h.single hs)
  choose! W hw hm hc using hsel
  let J := P.biUnion W
  have hi : G.IsIndepSet J := by
    intro y hy z hz hn e
    obtain ⟨S,hs,hy⟩ := mem_biUnion.mp hy
    obtain ⟨T,ht,hz⟩ := mem_biUnion.mp hz
    by_cases he : S = T
    · subst T; exact hw S hs hy hz hn e
    · exact h.cross hs ht he (hm _ hs _ hy) (hm _ ht _ hz) e
  have hno : x ∉ J := by
    intro hx
    obtain ⟨S,hs,hx⟩ := mem_biUnion.mp hx
    exact h.out hs (hm _ hs _ hx).mem
  refine ⟨insert x J,insert_ind hi ?_,mem_insert_self ..,?_⟩
  · intro y hy
    obtain ⟨S,hs,hy⟩ := mem_biUnion.mp hy
    exact (hm _ hs _ hy).avoid (h.out hs) (h.single hs)
  · have hd : (↑P : Set (Finset V)).PairwiseDisjoint W := by
      intro S hs T ht hn
      exact (h.1.1 _ hs _ ht hn).mono (fun _ h' => (hm _ hs _ h').mem)
        (fun _ h' => (hm _ ht _ h').mem)
    have hd' : (↑P : Set (Finset V)).PairwiseDisjoint (fun S => S ∩ G.neighborFinset x) :=
      fun _ hs _ ht hn => (h.1.1 _ hs _ ht hn).mono inter_subset_left inter_subset_left
    have he : P.biUnion (fun S => S ∩ G.neighborFinset x) = G.neighborFinset x := by
      ext y
      constructor
      · intro hy
        obtain ⟨_,_,hy⟩ := mem_biUnion.mp hy
        exact (mem_inter.mp hy).2
      intro hy
      have hy' : y ∈ P.biUnion id := by
        rw [h.1.2.1]
        exact mem_sdiff.mpr ⟨mem_univ _,fun h' =>
          ((G.mem_neighborFinset ..).mp hy).ne.symm (mem_singleton.mp h')⟩
      obtain ⟨S,hs,hy'⟩ := mem_biUnion.mp hy'
      exact mem_biUnion.mpr ⟨S,hs,mem_inter.mpr ⟨hy',hy⟩⟩
    have hle := sum_le_sum hc
    rw [sum_add_distrib,← card_biUnion hd',he,G.card_neighborFinset_eq_degree,
      ← card_biUnion hd] at hle
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hle
    rw [card_insert_of_notMem hno]
    exact Nat.add_le_add_right hle _

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] {x y z : V}

theorem meets_side (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hx : x ∉ A ∪ B) : ∃ y ∈ B, G.Adj x y := by
  by_contra! hn
  simp only [mem_union,not_or] at hx
  have hd' := disjoint_insert_right.mpr ⟨hx.1,hd⟩
  have h := b_lower (b_of_parts hd' ha (insert_ind hb hn))
  rw [card_union_of_disjoint hd',card_insert_of_notMem hx.2] at h
  omega

variable [DecidableRel G.Adj]

theorem LocalBad.independent (h : LocalBad G) (hh : (G.induce H).IsBipartite)
    (he : H.card = G.largestInducedBipartiteSubgraphSize) (hx : x ∉ H) :
    ∃ I : Finset V, G.IsIndepSet I ∧ x ∈ I ∧ G.degree x + G.pathCoverNumber ≤ I.card := by
  obtain ⟨P,hP,hc⟩ := (h.remove x hh he).2
  have hd : Disjoint ({x} : Finset V) H := by simpa using hx
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at hc
  have hm : MinusOne G x P := ⟨hP,by omega⟩
  obtain ⟨I,hi,hx',hle⟩ := hm.independent
  have := (cover_le (add_piece hP (subset_univ ({x} : Finset V))
    ⟨x,x,.nil,.nil,by simp⟩)).trans (card_insert_le ..)
  exact ⟨I,hi,hx',by omega⟩

theorem outside_tight (hd : Disjoint A B) (ha : G.IsIndepSet A)
    (hf : G.largestInducedForestSize ≤ A.card + 1)
    (hx : x ∉ A ∪ B) (hdeg : G.degree x < B.card) :
    2 ≤ (G.neighborFinset x ∩ A).card := by
  have hh : ∃ y ∈ B, ¬G.Adj x y := by
    by_contra! h
    have := card_le_card (show B ⊆ G.neighborFinset x from
      fun y hy => (G.mem_neighborFinset ..).mpr (h _ hy))
    rw [G.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨y,hy,hn⟩ := hh
  simp only [mem_union,not_or] at hx
  obtain ⟨z,hz,w,hw,hne,ez,_,ew,_⟩ := Tight.two_common ha hf hx.1
    (disjoint_left.mp hd.symm hy) (fun h => hx.2 (h ▸ hy)) hn
  have := card_le_card (show ({z,w} : Finset V) ⊆ G.neighborFinset x ∩ A by
    simp [insert_subset_iff,hz,hw,ez,ew])
  rwa [card_pair hne] at this

theorem LocalBad.outside_seven (h : LocalBad G)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hf : G.largestInducedForestSize = 7) (ca : A.card = 6) (cb : 5 ≤ B.card)
    (hx : x ∉ A ∪ B) :
    (G.neighborFinset x ∩ A).card = 2 ∧ (G.neighborFinset x ∩ B).card ≤ 2 ∧
    G.neighborFinset x ⊆ A ∪ B ∧ G.degree x + G.pathCoverNumber = 6 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  obtain ⟨I,hi,hI,hc⟩ := h.independent (b_of_parts hd ha hb)
    ((card_union_of_disjoint hd).trans he) hx
  have := alpha_bound h.1.1
  have := hi.card_le_indepNum
  have := hb.card_le_indepNum
  have := h.1.2.2
  have hA := outside_tight hd ha (by omega) hx (by omega)
  have hB : B.card ≤ (G.neighborFinset x ∩ B).card + 4 := by
    by_cases h6 : B.card = 6
    · have := outside_tight hd.symm hb (by omega)
        (show x ∉ B ∪ A by rwa [union_comm]) (by omega)
      omega
    obtain ⟨y,hy,e⟩ := meets_side hd ha hb he hx
    have := card_pos.mpr (show (G.neighborFinset x ∩ B).Nonempty from
      ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr e,hy⟩⟩)
    omega
  have hs := separated_count hd (G.neighborFinset x)
  have hcard := G.card_neighborFinset_eq_degree x
  have hle := card_le_card (show G.neighborFinset x ∩ (A ∪ B) ⊆ G.neighborFinset x from
    inter_subset_left)
  refine ⟨by omega,by omega,?_,by omega⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y z a : V}

theorem no_thin_pair (ha : G.IsIndepSet A)
    (hf : G.largestInducedForestSize ≤ A.card + 1)
    (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (exy : ¬G.Adj x y) (exz : ¬G.Adj x z) (eyz : ¬G.Adj y z)
    (dx : (G.neighborFinset x ∩ A).card ≤ 2) (dy : (G.neighborFinset y ∩ A).card ≤ 2) :
    False := by
  obtain ⟨a,ha',_,_,_,e,f,_⟩ := Tight.two_common ha hf hx hy hxy exy
  have hi : G.IsIndepSet (↑(A.erase a) : Set V) :=
    fun _ hu _ hv => ha (mem_erase.mp hu).2 (mem_erase.mp hv).2
  have hj : G.IsIndepSet (↑({x,y,z} : Finset V) : Set V) := by
    apply insert_ind
    · apply insert_ind
      · intro u hu v hv hn; simp only [mem_coe,mem_singleton] at hu hv; exact (hn (hu.trans hv.symm)).elim
      · simpa using eyz
    · simp [exy,exz]
  have h := one_exception hi hj z (by
    intro t ht hne u hu et v hv ft
    have hc : (G.neighborFinset t ∩ A).card ≤ 2 ∧ G.Adj t a := by
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨dx,e⟩
      · exact ⟨dy,f⟩
      · contradiction
    have := card_erase_add_one (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hc.2,ha'⟩)
    have hle : ((G.neighborFinset t ∩ A).erase a).card ≤ 1 := by omega
    exact card_le_one.mp hle u (mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_inter.mpr
        ⟨(G.mem_neighborFinset ..).mpr et,(mem_erase.mp hu).2⟩⟩)
      v (mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_inter.mpr
        ⟨(G.mem_neighborFinset ..).mpr ft,(mem_erase.mp hv).2⟩⟩))
  have hd : Disjoint A ({x,y,z} : Finset V) := by simp [hx,hy,hz]
  rw [card_union_of_disjoint (hd.mono_left (erase_subset ..)),
    card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz] at h
  have := card_erase_add_one ha'
  omega

theorem thin_unique (hd : Disjoint A B) (ha : G.IsIndepSet A)
    (hf : G.largestInducedForestSize ≤ A.card + 1) (cb : 5 ≤ B.card)
    (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (dx : (G.neighborFinset x ∩ A).card ≤ 2) (dy : (G.neighborFinset y ∩ A).card ≤ 2)
    (ex : (G.neighborFinset x ∩ B).card ≤ 2) (ey : (G.neighborFinset y ∩ B).card ≤ 2)
    (sx : G.neighborFinset x ⊆ A ∪ B) : x = y := by
  by_contra hne
  have e : ¬G.Adj x y := fun h => hy (sx ((G.mem_neighborFinset ..).mpr h))
  have hz : ∃ z ∈ B, ¬ G.Adj x z ∧ ¬ G.Adj y z := by
    by_contra! hn
    have hsub : B ⊆ (G.neighborFinset x ∩ B) ∪ (G.neighborFinset y ∩ B) := by
      intro z hz
      by_cases h : G.Adj x z
      · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr h,hz⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr (hn z hz h),hz⟩)
    have := (card_le_card hsub).trans (card_union_le ..)
    omega
  obtain ⟨z,hz,exz,eyz⟩ := hz
  simp only [mem_union,not_or] at hx hy
  exact no_thin_pair ha hf hx.1 hy.1 (disjoint_left.mp hd.symm hz)
    hne (fun h => hx.2 (h ▸ hz)) (fun h => hy.2 (h ▸ hz)) e exz eyz dx dy

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y z : V} {I : Finset V}

theorem hit_from_outside (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hi : G.IsIndepSet I) (hf : G.largestInducedForestSize ≤ I.card + 1)
    (hxo : x ∉ A ∪ B) (hxi : x ∈ I) (honly : ∀ y, y ∉ A ∪ B → y = x)
    (hz : z ∈ B) (ez : G.Adj x z) (hy : y ∈ A) (hy' : y ∉ I) : G.Adj x y := by
  have hz' : z ∉ I := fun h => hi hxi h ez.ne ez
  by_cases hne : y = z
  · exact hne.symm ▸ ez
  have hh : ∃ w ∈ I, G.Adj y w ∧ G.Adj z w := by
    by_cases h : G.Adj y z
    · exact Tight.common hi hf hy' hz' h
    obtain ⟨w,hw,_,_,_,e,f,_⟩ := Tight.two_common hi hf hy' hz' hne h
    exact ⟨w,hw,e,f⟩
  obtain ⟨w,_,e,f⟩ := hh
  have hw : w ∉ A ∪ B := fun h => (mem_union.mp h).elim
    (fun h' => ha hy h' e.ne e) (fun h' => hb hz h' f.ne f)
  rw [← honly w hw]
  exact e.symm

theorem LocalBad.single_outside (h : LocalBad G)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hx : x ∉ A ∪ B) (honly : ∀ y, y ∉ A ∪ B → y = x) :
    G.degree x + G.pathCoverNumber + 2 ≤ G.largestInducedForestSize := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  obtain ⟨I,hi,hxi,hc⟩ := h.independent (b_of_parts hd ha hb)
    ((card_union_of_disjoint hd).trans he) hx
  by_contra! hl
  have hf : G.largestInducedForestSize ≤ I.card + 1 := by omega
  have hx' : x ∉ B ∪ A := by rwa [union_comm]
  obtain ⟨z,hz,ez⟩ := meets_side hd ha hb he hx
  obtain ⟨w,hw,ew⟩ := meets_side hd.symm hb ha ((Nat.add_comm ..).trans he) hx'
  have hs : A ∪ B ⊆ I ∪ G.neighborFinset x := by
    intro y hy
    by_cases h' : y ∈ I
    · exact mem_union_left _ h'
    apply mem_union_right
    apply (G.mem_neighborFinset ..).mpr
    rcases mem_union.mp hy with hy|hy
    · exact hit_from_outside ha hb hi hf hx hxi honly hz ez hy h'
    · exact hit_from_outside hb ha hi hf hx' hxi
        (by rw [union_comm]; exact honly) hw ew hy h'
  have hle := (card_le_card hs).trans (card_union_le ..)
  rw [card_union_of_disjoint hd,G.card_neighborFinset_eq_degree] at hle
  have := alpha_bound h.1.1
  have := hi.card_le_indepNum
  have := h.1.2.2
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem LocalBad.seven_bip (h : LocalBad G) (hf : G.largestInducedForestSize = 7)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (ca : A.card = 6) (cb : 5 ≤ B.card) : A ∪ B = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨dx,ex,sx,hp⟩ := h.outside_seven hd ha hb he hf ca cb hx
  have hu : ∀ y, y ∉ A ∪ B → y = x := by
    intro y hy
    obtain ⟨dy,ey,sy,_⟩ := h.outside_seven hd ha hb he hf ca cb hy
    exact thin_unique hd ha (by omega) cb hy hx dy.le dx.le ey ex sy
  have := h.single_outside hd ha hb he hx hu
  omega

theorem LocalBad.eight (h : LocalBad G) : 8 ≤ G.largestInducedForestSize := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  by_contra! hn
  have := h.seven
  have := h.thirteen
  have := h.1.four_gap
  have := alpha_bound h.1.1
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  have hu : A ∪ B = univ := by
    rcases le_total B.card A.card with h'|h'
    · exact h.seven_bip (by omega) hd ha hb he (by omega) (by omega)
    rw [union_comm]
    exact h.seven_bip (by omega) hd.symm hb ha ((Nat.add_comm ..).trans he)
      (by omega) (by omega)
  have hh := card_union_of_disjoint hd
  rw [hu,card_univ] at hh
  omega

theorem Bad.eight (h : Bad G) : 8 ≤ G.largestInducedForestSize := by
  obtain ⟨W,i,d,K,hk,hf,_⟩ := h.localize
  exact hk.eight.trans hf

theorem seven_full [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 7 ∨
      G.largestInducedBipartiteSubgraphSize ≤ 11 ∨ G.indepNum ≤ 5 ∨
      Fintype.card V ≤ 12 ∨ Fintype.card V ≤ G.largestInducedForestSize + 4 ∨
      G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! hn
  have hb : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  have := hb.new_bounds
  have := hb.eight
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y z : V}

theorem LocalBad.path_neighbors (h : LocalBad G)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hp : Piece G T) (hs : (T ∩ H).card ≤ 1) (hx : x ∈ T) :
    (G.neighborFinset x ∩ T).card + 2 ≤ G.degree x := by
  obtain ⟨P,hP,_,hg⟩ := h.2 H hh (univ \ T) (sdiff_ssubset (subset_univ T) ⟨x,hx⟩)
  have h₁ := hg (h.1.nontrivial_part he hs)
  have h₂ := (cover_le (add_piece hP (subset_univ T) hp)).trans (card_insert_le ..)
  have h₃ := weight_sum H (sdiff_disjoint : Disjoint (univ \ T) T)
  rw [sdiff_union_of_subset (subset_univ T),univ_inter] at h₃
  have h₄ := (mono G (subset_univ (univ \ T))).trans (full G)
  have h₅ := h.1.2.2
  obtain ⟨F,hsub,ha,hf⟩ := best G (univ \ T)
  have hn := two_neighbors ha (by omega) (x := x) (fun hu => (mem_sdiff.mp (hsub hu)).2 hx)
  have hl : F.filter (G.Adj x) ⊆ G.neighborFinset x \ T := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr e,(mem_sdiff.mp (hsub hy)).2⟩
  have := hn.trans (card_le_card hl)
  have := card_sdiff_add_card_inter (G.neighborFinset x) T
  have := G.card_neighborFinset_eq_degree x
  omega

theorem LocalBad.outdegree (h : LocalBad G)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hx : x ∉ H) :
    3 ≤ G.degree x ∧ (G.degree x ≤ 3 → G.neighborFinset x ⊆ H) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  obtain ⟨a,ea⟩ := h.1.1.preconnected.exists_adj_of_nontrivial x
  have hp : Piece G {x,a} := ⟨_,_,Walk.cons ea .nil,by
    rw [Walk.isPath_def]; simp [ea.ne],by simp⟩
  have hs : ({x,a} ∩ H).card ≤ 1 := by
    have hi : ({x,a} ∩ H) ⊆ ({a} : Finset V) := by
      intro u hu
      have := mem_inter.mp hu
      exact (mem_insert.mp this.1).resolve_left (fun h' => hx (h' ▸ this.2))
    exact (card_le_card hi).trans (card_singleton _).le
  have hm := h.path_neighbors hh he hp hs (mem_insert_self ..)
  have hn := card_pos.mpr (show (G.neighborFinset x ∩ {x,a}).Nonempty from
    ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ea,by simp⟩⟩)
  have hdeg : 3 ≤ G.degree x := by omega
  refine ⟨hdeg,?_⟩
  intro h₃ y hy
  by_contra hy'
  have ey := (G.mem_neighborFinset ..).mp hy
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((G.neighborFinset x).erase y).card by
    have := card_erase_add_one hy
    rw [G.card_neighborFinset_eq_degree] at this
    omega)
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  have ez := (G.mem_neighborFinset ..).mp hz
  have hp' : Piece G {y,x,z} := ⟨_,_,Walk.cons ey.symm (Walk.cons ez .nil),by
    rw [Walk.isPath_def]; simp [ey.ne.symm,ez.ne,hne.symm],by simp⟩
  have hs' : ({y,x,z} ∩ H).card ≤ 1 := by
    have hi : ({y,x,z} ∩ H) ⊆ ({z} : Finset V) := by
      intro u hu
      obtain ⟨hu,hu'⟩ := mem_inter.mp hu
      rcases mem_insert.mp hu with rfl|hu
      · contradiction
      exact (mem_insert.mp hu).resolve_left (fun h' => hx (h' ▸ hu'))
    exact (card_le_card hi).trans (card_singleton _).le
  have hm' := h.path_neighbors hh he hp' hs' (show x ∈ ({y,x,z} : Finset V) by simp)
  have hl : ({y,z} : Finset V) ⊆ G.neighborFinset x ∩ {y,x,z} := by
    simp [insert_subset_iff,ey,ez]
  have := card_le_card hl
  rw [card_pair hne.symm] at this
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem bip_restrict (G : SimpleGraph V) (T : Finset V) :
    (G.induce T).largestInducedBipartiteSubgraphSize ≤ G.largestInducedBipartiteSubgraphSize := by
  obtain ⟨L,R,hd,hl,hr,he⟩ := parts (G.induce T)
  let f : (↑T : Set V) → V := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have im : ∀ U : Finset (↑T : Set V), (G.induce T).IsIndepSet U → G.IsIndepSet (↑(U.image f) : Set V) := by
    intro U hu x hx y hy hn e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact hu ha hb (fun h => hn (congrArg f h)) e
  have hd' : Disjoint (L.image f) (R.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,h⟩ := mem_image.mp hy
    exact disjoint_left.mp hd ha (hf h ▸ hb)
  have h := b_lower (b_of_parts hd' (im L hl) (im R hr))
  rwa [card_union_of_disjoint hd',card_image_of_injective _ hf,
    card_image_of_injective _ hf,he] at h

theorem Bad.local_bip (h : Bad G) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
      LocalBad K ∧ K.largestInducedBipartiteSubgraphSize ≤ G.largestInducedBipartiteSubgraphSize ∧
      Fintype.card W ≤ Fintype.card V := by
  classical
  let P := fun n => ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
    Bad K ∧ K.largestInducedBipartiteSubgraphSize ≤ G.largestInducedBipartiteSubgraphSize ∧
      Fintype.card W = n
  have hn : ∃ n, P n := ⟨_,V,inferInstance,inferInstance,G,h,le_rfl,rfl⟩
  obtain ⟨W,i,d,K,hk,hb,he⟩ := Nat.find_spec hn
  refine ⟨W,i,d,K,⟨hk,?_⟩,hb,he.le.trans (Nat.find_min' hn ⟨V,_,_,G,h,le_rfl,rfl⟩)⟩
  intro L hl U hu
  by_contra h
  obtain ⟨T,ht',hc⟩ := minimum_failure h
  have hlow := Nat.find_min' hn (show P (Fintype.card ↥T) from
    ⟨_,_,_,_,hc.bad hl,(bip_restrict K T).trans hb,rfl⟩)
  rw [← he,Fintype.card_coe,← card_univ] at hlow
  exact (card_lt_card hu).not_ge (hlow.trans (card_le_card ht'))

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] {I : Finset V} {x y : V}

theorem outside_le_side (hd : Disjoint A B) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize) (hi : G.IsIndepSet I) :
    (I \ (A ∪ B)).card ≤ (A \ I).card := by
  have hi' : G.IsIndepSet (↑(I \ B) : Set V) :=
    fun _ hu _ hv => hi (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
  have h := b_lower (b_of_parts sdiff_disjoint hi' hb)
  rw [card_union_of_disjoint sdiff_disjoint] at h
  have := card_sdiff_add_card_inter I B
  have := card_sdiff_add_card_inter I (A ∪ B)
  have ha := card_sdiff_add_card_inter A I
  rw [inter_comm] at ha
  have := separated_count hd I
  omega

variable [DecidableRel G.Adj]

theorem cross_pairs (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize) (hi : G.IsIndepSet I)
    (hf : G.largestInducedForestSize ≤ I.card + 1)
    (hx : x ∈ I) (ho : x ∉ A ∪ B)
    (limit : ∀ t ∈ I, t ∉ A ∪ B →
      (G.neighborFinset t ∩ A).card * (G.neighborFinset t ∩ B).card ≤ k) :
    G.largestInducedBipartiteSubgraphSize ≤ I.card + k := by
  let T := I \ (A ∪ B)
  let R := fun t => (G.neighborFinset t ∩ A) ×ˢ (G.neighborFinset t ∩ B)
  have hs : (A \ I) ×ˢ (B \ I) ⊆ T.biUnion R := by
    rintro ⟨a,b⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hA,ha'⟩ := mem_sdiff.mp h₁
    obtain ⟨hB,hb'⟩ := mem_sdiff.mp h₂
    change a ∈ A at hA
    change b ∈ B at hB
    have hne : a ≠ b := fun h => disjoint_left.mp hd hA (h ▸ hB)
    have hh : ∃ z ∈ I, G.Adj a z ∧ G.Adj b z := by
      by_cases h : G.Adj a b
      · exact Tight.common hi hf ha' hb' h
      obtain ⟨w,hw,_,_,_,e,f,_⟩ := Tight.two_common hi hf ha' hb' hne h
      exact ⟨w,hw,e,f⟩
    obtain ⟨z,hz,e,f⟩ := hh
    have hout : z ∉ A ∪ B := fun h => (mem_union.mp h).elim
      (fun h' => ha hA h' e.ne e) (fun h' => hb hB h' f.ne f)
    exact mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨hz,hout⟩,mem_product.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr e.symm,hA⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr f.symm,hB⟩⟩⟩
  have hcount := (card_le_card hs).trans (card_biUnion_le_card_mul T R k (by
    intro t ht
    unfold R
    rw [card_product]
    exact limit _ (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2))
  rw [card_product] at hcount
  have hA : T.card ≤ (A \ I).card := outside_le_side hd hb he hi
  have hB : T.card ≤ (B \ I).card := by
    unfold T; rw [union_comm]
    exact outside_le_side hd.symm ha ((Nat.add_comm ..).trans he) hi
  have ht : 0 < T.card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,ho⟩⟩
  have hs' : T.card + G.largestInducedBipartiteSubgraphSize =
      I.card + (A \ I).card + (B \ I).card := by
    unfold T
    have := card_sdiff_add_card_inter I (A ∪ B)
    have ha' := card_sdiff_add_card_inter A I
    have hb' := card_sdiff_add_card_inter B I
    rw [inter_comm] at ha' hb'
    have := separated_count hd I
    omega
  have hp : T.card * ((A \ I).card + (B \ I).card) ≤
      (A \ I).card * (B \ I).card + T.card * T.card := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le hB
    rw [ea,eb]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ ht
  have hm := congrArg (T.card * ·) hs'
  simp only [Nat.mul_add] at hm hp ⊢
  omega

theorem low_product (hd : Disjoint A B) (hx : G.degree x ≤ 4) :
    (G.neighborFinset x ∩ A).card * (G.neighborFinset x ∩ B).card ≤ 4 := by
  have hs := (separated_count hd (G.neighborFinset x)).le.trans (card_le_card inter_subset_left)
  rw [G.card_neighborFinset_eq_degree] at hs
  have h := hs.trans hx
  have ha : (G.neighborFinset x ∩ A).card ≤ 4 := by omega
  interval_cases h' : (G.neighborFinset x ∩ A).card <;> omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y : V}

theorem LocalBad.degree_gap (h : LocalBad G)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hf : G.largestInducedForestSize + 4 ≤ G.largestInducedBipartiteSubgraphSize)
    (hp : G.largestInducedForestSize ≤ G.pathCoverNumber + 5)
    (hx : x ∉ A ∪ B) :
    G.degree x = 3 ∧ G.neighborFinset x ⊆ A ∪ B ∧
      G.largestInducedForestSize = G.pathCoverNumber + 5 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  have he' := (card_union_of_disjoint hd).trans he
  have hh := b_of_parts hd ha hb
  obtain ⟨I,hi,hxi,hc⟩ := h.independent hh he' hx
  have hl := alpha_bound h.1.1
  have low : ∀ t, t ∉ A ∪ B → G.degree t ≤ 4 := by
    intro t ht
    obtain ⟨J,hj,_,hd'⟩ := h.independent hh he' ht
    have := hj.card_le_indepNum
    omega
  have hs : I.card + 2 ≤ G.largestInducedForestSize := by
    by_contra! hn
    have := cross_pairs (k := 4) hd ha hb he hi (by omega) hxi hx
      (fun t _ ht => low_product hd (low t ht))
    have := hi.card_le_indepNum
    omega
  have hd' := h.outdegree hh he' hx
  exact ⟨by omega,hd'.2 (by omega),by omega⟩

theorem LocalBad.bip_gap (h : LocalBad G)
    (hf : G.largestInducedForestSize + 4 ≤ G.largestInducedBipartiteSubgraphSize)
    (hp : G.largestInducedForestSize ≤ G.pathCoverNumber + 4) :
    G.largestInducedBipartiteSubgraphSize = Fintype.card V := by
  classical
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have hu : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have := (h.degree_gap hd ha hb he hf (by omega) hx).2.2
    omega
  rw [← he,← card_union_of_disjoint hd,hu,card_univ]

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem LocalBad.b_thirteen (h : LocalBad G) :
    13 ≤ G.largestInducedBipartiteSubgraphSize := by
  classical
  by_contra! hn
  have hgap := h.1.four_gap
  have := h.eight
  have := h.1.2.2
  have := h.bip_gap hgap (by omega)
  have := h.thirteen
  omega

theorem Bad.b_thirteen (h : Bad G) : 13 ≤ G.largestInducedBipartiteSubgraphSize := by
  obtain ⟨W,i,d,K,hk,hb,_⟩ := h.local_bip
  exact hk.b_thirteen.trans hb

theorem Bad.bounds_thirteen (h : Bad G) :
    G.pathCoverNumber + 4 ≤ G.largestInducedForestSize ∧
    G.largestInducedForestSize + 4 ≤ G.largestInducedBipartiteSubgraphSize ∧
    G.largestInducedForestSize + 5 ≤ Fintype.card V ∧
    8 ≤ G.largestInducedForestSize ∧ 13 ≤ G.largestInducedBipartiteSubgraphSize ∧
    7 ≤ G.indepNum ∧ 13 ≤ Fintype.card V := by
  have := h.eight
  have := h.b_thirteen
  have := h.new_bounds
  obtain ⟨A,B,_,ha,hb,he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  omega

theorem bip_twelve [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 7 ∨
      G.largestInducedBipartiteSubgraphSize ≤ 12 ∨ G.indepNum ≤ 6 ∨
      Fintype.card V ≤ 12 ∨ Fintype.card V ≤ G.largestInducedForestSize + 4 ∨
      G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  classical
  by_contra! hn
  have hb : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  have := hb.bounds_thirteen
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y z r s : V}

structure SevenSide (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A B : Finset V) : Prop where
  left : G.IsIndepSet A
  right : G.IsIndepSet B
  hd : Disjoint A B
  all : A ∪ B = univ
  sizeA : A.card = 7
  sizeB : B.card = 6
  small : G.largestInducedForestSize ≤ 8
  pos : ∀ x ∈ A, 0 < G.degree x
  low : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y → G.degree x + G.degree y ≤ 6

theorem SevenSide.subA (h : SevenSide G A B) (hx : x ∈ A) : G.neighborFinset x ⊆ B := by
  intro y hy
  have e := (G.mem_neighborFinset ..).mp hy
  exact (mem_union.mp (show y ∈ A ∪ B by rw [h.all]; simp)).resolve_left
    (fun h' => h.left hx h' e.ne e)

theorem SevenSide.subB (h : SevenSide G A B) (hx : x ∈ B) : G.neighborFinset x ⊆ A := by
  intro y hy
  have e := (G.mem_neighborFinset ..).mp hy
  exact (mem_union.mp (show y ∈ A ∪ B by rw [h.all]; simp)).resolve_right
    (fun h' => h.right hx h' e.ne e)

theorem SevenSide.common (h : SevenSide G A B) (hx : x ∈ B) (hy : y ∈ B) (hn : x ≠ y) :
    2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  obtain ⟨r,_,s,_,hrs,er,er',es,es'⟩ := Tight.two_common h.left
    (by have := h.sizeA; have := h.small; omega)
    (Finset.disjoint_left.mp h.hd.symm hx) (Finset.disjoint_left.mp h.hd.symm hy) hn (h.right hx hy hn)
  exact one_lt_card.mpr ⟨r,by simp [er,er'],s,by simp [es,es'],hrs⟩

theorem SevenSide.min (h : SevenSide G A B) (hx : x ∈ B) : 2 ≤ G.degree x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase x).card by
    have := card_erase_add_one hx
    have := h.sizeB
    omega)
  rw [← G.card_neighborFinset_eq_degree]
  exact (h.common hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).trans
    (card_le_card inter_subset_left)

theorem SevenSide.forced (h : SevenSide G A B) (hx : x ∈ B) (dx : G.degree x ≤ 2)
    (hy : y ∈ G.neighborFinset x) (hb : z ∈ B) : G.Adj z y := by
  by_cases he : x = z
  · subst z; exact (G.mem_neighborFinset ..).mp hy
  have hh := h.common hx hb he
  have eq : G.neighborFinset x ∩ G.neighborFinset z = G.neighborFinset x :=
    eq_of_subset_of_card_le inter_subset_left (by rw [G.card_neighborFinset_eq_degree]; omega)
  exact (G.mem_neighborFinset ..).mp (mem_inter.mp (eq.symm ▸ hy :
    y ∈ G.neighborFinset x ∩ G.neighborFinset z)).2

theorem SevenSide.one_low (h : SevenSide G A B)
    (hx : x ∈ B) (hy : y ∈ B) (dx : G.degree x ≤ 2) (dy : G.degree y ≤ 2) : x = y := by
  by_contra hn
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [G.card_neighborFinset_eq_degree]; have := h.min hx; omega)
  have htA := h.subB hx ht
  have hty := (G.mem_neighborFinset ..).mpr (h.forced hx dx ht hy)
  have hpair : ({x,y} : Finset V) ⊆ B := insert_subset hx (singleton_subset_iff.mpr hy)
  have hl := thin_rows (k := 2) h.right h.left h.hd.symm (erase_subset t A) hpair
    (card_pair hn).ge (by rw [h.sizeB]; decide) (by
      intro z hz
      have hzt : t ∈ G.neighborFinset z ∧ G.degree z ≤ 2 := by
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact ⟨ht,dx⟩
        · exact ⟨hty,dy⟩
      have h' := card_erase_add_one hzt.1
      rw [G.card_neighborFinset_eq_degree] at h'
      apply le_trans (b := ((G.neighborFinset z).erase t).card)
      · apply card_le_card
        intro w hw
        exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hw).2).1,(mem_inter.mp hw).1⟩
      omega)
  have := card_erase_add_one htA
  have := h.sizeA
  have := h.small
  omega

theorem SevenSide.low_row (h : SevenSide G A B) (hx : x ∈ A) (hy : y ∈ B)
    (hn : ¬ G.Adj x y) : G.degree x ≤ 3 := by
  have hv : G.degree x ≤ 4 := by have := h.min hy; have := h.low x hx y hy hn; omega
  by_contra! h'
  have hc : (B \ G.neighborFinset x).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨hr,hxr⟩ := mem_sdiff.mp hr
    obtain ⟨hs,hxs⟩ := mem_sdiff.mp hs
    have := h.low x hx r hr (by simpa using hxr)
    have := h.low x hx s hs (by simpa using hxs)
    exact h.one_low hr hs (by omega) (by omega)
  have hh := card_sdiff_add_card_eq_card (h.subA hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  omega

theorem SevenSide.universal (h : SevenSide G A B) (hx : x ∈ A) (dx : 4 ≤ G.degree x)
    (hy : y ∈ B) : G.Adj x y := by
  by_contra hn
  have := h.low_row hx hy hn
  omega

theorem SevenSide.two_high (h : SevenSide G A B) (hx : x ∈ B) (dx : G.degree x ≤ 3) :
    ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ 4 ≤ G.degree y ∧ 4 ≤ G.degree z := by
  let N := G.neighborFinset x
  have hN : N.card = G.degree x := G.card_neighborFinset_eq_degree _
  have hc : (∑ t ∈ B.erase x, 2) ≤
      ∑ t ∈ B.erase x, (N.filter fun y => G.Adj t y).card := by
    apply sum_le_sum
    intro t ht
    have he : (N.filter fun y => G.Adj t y) = N ∩ G.neighborFinset t := by ext; simp
    rw [he]
    exact h.common hx (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
  have hbound : (∑ t ∈ B.erase x, (N.filter fun y => G.Adj t y).card) ≤
      ∑ y ∈ N, (G.degree y - 1) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [← card_filter]
    have he : ((B.erase x).filter fun t => G.Adj t y) ⊆ (G.neighborFinset y).erase x := by
      intro t ht
      obtain ⟨ht,e⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨(mem_erase.mp ht).1,(G.mem_neighborFinset ..).mpr e.symm⟩
    have hxy : x ∈ G.neighborFinset y := (G.mem_neighborFinset ..).mpr
      ((G.mem_neighborFinset ..).mp hy).symm
    have hh := card_erase_add_one hxy
    rw [G.card_neighborFinset_eq_degree] at hh
    exact (card_le_card he).trans (by omega)
  have hten : 10 ≤ ∑ y ∈ N, (G.degree y - 1) := by
    have hB := card_erase_add_one hx
    rw [h.sizeB] at hB
    simpa [show (B.erase x).card = 5 by omega] using hc.trans hbound
  have hex : ∃ y ∈ N, 4 ≤ G.degree y := by
    by_contra! hn
    have hle : (∑ y ∈ N, (G.degree y - 1)) ≤ ∑ _ ∈ N, 2 :=
      sum_le_sum (fun y hy => by have := hn y hy; omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    omega
  obtain ⟨y,hy,dy⟩ := hex
  have hyA := h.subB hx hy
  have hy5 := card_le_card (h.subA hyA)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hy5
  have hex : ∃ z ∈ N.erase y, 4 ≤ G.degree z := by
    by_contra! hn
    have hle : (∑ z ∈ N.erase y, (G.degree z - 1)) ≤ ∑ _ ∈ N.erase y, 2 :=
      sum_le_sum (fun z hz => by have := hn z hz; omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hle
    have := sum_erase_add N (fun z => G.degree z - 1) hy
    have := card_erase_add_one hy
    omega
  obtain ⟨z,hz,dz⟩ := hex
  exact ⟨y,hyA,z,h.subB hx (mem_erase.mp hz).2,(mem_erase.mp hz).1.symm,dy,dz⟩

theorem SevenSide.few (h : SevenSide G A B) :
    (B.filter fun b => G.degree b ≤ 3).card ≤ 2 := by
  by_contra! hn
  let S := B.filter fun b => G.degree b ≤ 3
  have hle : 3 ≤ S.card := hn
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨r,hr,s,hs,hrs,dr,ds⟩ := h.two_high (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have hpair : ({r,s} : Finset V) ⊆ A := insert_subset hr (singleton_subset_iff.mpr hs)
  have hf := thin_rows h.right h.left h.hd.symm (sdiff_subset (t := {r,s}))
    (show S ⊆ B from filter_subset ..) hle (by rw [h.sizeB]; decide) (by
      intro v hv
      obtain ⟨hv,h₁⟩ := mem_filter.mp hv
      have h₂ : ({r,s} : Finset V) ⊆ G.neighborFinset v := insert_subset
        ((G.mem_neighborFinset ..).mpr (h.universal hr dr hv).symm)
        (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr (h.universal hs ds hv).symm))
      have hc := card_sdiff_add_card_eq_card h₂
      rw [G.card_neighborFinset_eq_degree,card_pair hrs] at hc
      apply le_trans (b := (G.neighborFinset v \ {r,s}).card)
      · apply card_le_card
        intro w hw
        exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1,(mem_sdiff.mp (mem_inter.mp hw).2).2⟩
      omega)
  have hc := card_sdiff_add_card_eq_card hpair
  rw [card_pair hrs,h.sizeA] at hc
  have := h.small
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y z : V}

theorem SevenSide.short (h : SevenSide G A B) (hx : x ∈ A) (hy : y ∈ B)
    (hn : ¬ G.Adj x y) : G.degree x ≤ 2 := by
  by_contra! hl
  have hle : B \ G.neighborFinset x ⊆ B.filter fun b => G.degree b ≤ 3 := by
    intro b hb
    obtain ⟨hb,he⟩ := mem_sdiff.mp hb
    have := h.low x hx b hb (by simpa using he)
    exact mem_filter.mpr ⟨hb,by omega⟩
  have := (card_le_card hle).trans h.few
  have hh := card_sdiff_add_card_eq_card (h.subA hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  have := h.low_row hx hy hn
  omega

theorem SevenSide.crowd (h : SevenSide G A B) (hs : S ⊆ A) (ht : T ⊆ B) (hc : T.card ≤ 2)
    (hl : ∀ a ∈ S, (G.neighborFinset a ∩ (B \ T)).card ≤ 1) :
    S.card ≤ T.card + 1 := by
  by_contra! hn
  have ht' := thin_rows h.left h.right h.hd sdiff_subset hs
    (show T.card + 2 ≤ S.card by omega) (by rw [h.sizeA]; omega) hl
  have := card_sdiff_add_card_eq_card ht
  have := h.sizeB
  have := h.small
  omega

theorem SevenSide.hit (h : SevenSide G A B) (hs : S ⊆ A) (ht : T ⊆ B) (hc : T.card ≤ 2)
    (hl : ∀ a ∈ S, G.degree a ≤ 2 ∧ ∃ b ∈ T, G.Adj a b) :
    S.card ≤ T.card + 1 := by
  apply h.crowd hs ht hc
  intro a ha
  obtain ⟨hd,b,hb,e⟩ := hl a ha
  have hle : G.neighborFinset a ∩ (B \ T) ⊆ (G.neighborFinset a).erase b := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun h' => (mem_sdiff.mp hz').2 (h' ▸ hb),hz⟩
  have := card_erase_add_one ((G.mem_neighborFinset ..).mpr e)
  rw [G.card_neighborFinset_eq_degree] at this
  exact (card_le_card hle).trans (by omega)

theorem SevenSide.ones (h : SevenSide G A B) :
    (A.filter fun a => G.degree a ≤ 1).card ≤ 1 := by
  have hle := h.crowd (filter_subset (fun a => G.degree a ≤ 1) A) (empty_subset B)
    (by simp) (fun a ha => (card_le_card inter_subset_left).trans
      (by rw [G.card_neighborFinset_eq_degree]; exact (mem_filter.mp ha).2))
  simpa using hle

theorem SevenSide.col (h : SevenSide G A B) (hx : x ∈ A) (hy : y ∈ B)
    (hn : ¬G.Adj x y) : G.degree y ≤ 4 := by
  by_contra! hl
  have hle : A \ G.neighborFinset y ⊆ A.filter fun a => G.degree a ≤ 1 := by
    intro a ha
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    have := h.low a ha y hy (fun e => he ((G.mem_neighborFinset ..).mpr e.symm))
    exact mem_filter.mpr ⟨ha,by omega⟩
  have := (card_le_card hle).trans h.ones
  have hh := card_sdiff_add_card_eq_card (h.subB hy)
  rw [G.card_neighborFinset_eq_degree,h.sizeA] at hh
  have := h.low x hx y hy hn
  have := h.pos x hx
  omega

theorem SevenSide.sparse_col (h : SevenSide G A B)
    (hs : S ⊆ A) (hl : ∀ a ∈ S, G.degree a ≤ 2) :
    ∃ b ∈ B, 4 ≤ G.degree b ∧ (G.neighborFinset b ∩ S).card ≤ 1 := by
  let D := B.filter fun b => ¬ G.degree b ≤ 3
  have hD : 4 ≤ D.card := by
    have hh := card_filter_add_card_filter_not (s := B) (fun b => G.degree b ≤ 3)
    have := h.few
    have := h.sizeB
    unfold D
    omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < D.card by omega)
  have hbB := (mem_filter.mp hb).1
  let N := G.neighborFinset b ∩ S
  have hn : N.card ≤ 2 := by
    have hh := h.hit (show N ⊆ A from inter_subset_right.trans hs)
      (singleton_subset_iff.mpr hbB) (by simp) (by
        intro a ha
        exact ⟨hl a (mem_inter.mp ha).2,b,mem_singleton_self _,
          ((G.mem_neighborFinset ..).mp (mem_inter.mp ha).1).symm⟩)
    simpa using hh
  by_contra! hno
  have hd : D.erase b ⊆ N.biUnion (fun a => (G.neighborFinset a).erase b) := by
    intro c hc
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    have hcB := (mem_filter.mp hc).1
    let M := G.neighborFinset c ∩ S
    have hu := h.hit (S := N ∪ M) (union_subset (inter_subset_right.trans hs)
        (inter_subset_right.trans hs)) (insert_subset hbB (singleton_subset_iff.mpr hcB))
        (by simp [hne.symm]) (by
          intro a ha
          rcases mem_union.mp ha with ha|ha
          · exact ⟨hl a (mem_inter.mp ha).2,b,by simp,
              ((G.mem_neighborFinset ..).mp (mem_inter.mp ha).1).symm⟩
          · exact ⟨hl a (mem_inter.mp ha).2,c,by simp,
              ((G.mem_neighborFinset ..).mp (mem_inter.mp ha).1).symm⟩)
    rw [card_pair hne.symm] at hu
    have hn' : 1 < N.card := hno b hbB (by have := (mem_filter.mp hb).2; omega)
    have hm : 1 < M.card := hno c hcB (by have := (mem_filter.mp hc).2; omega)
    have := card_union_add_card_inter N M
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (N ∩ M).card by omega)
    obtain ⟨han,ham⟩ := mem_inter.mp ha
    exact mem_biUnion.mpr ⟨a,han,mem_erase.mpr ⟨hne,(G.mem_neighborFinset ..).mpr
      ((G.mem_neighborFinset ..).mp (mem_inter.mp ham).1).symm⟩⟩
  have := (card_le_card hd).trans (card_biUnion_le_card_mul _ _ 1 (by
    intro a ha
    have e := ((G.mem_neighborFinset ..).mp (mem_inter.mp ha).1).symm
    have hh := card_erase_add_one ((G.mem_neighborFinset ..).mpr e)
    rw [G.card_neighborFinset_eq_degree] at hh
    have := hl a (mem_inter.mp ha).2
    omega))
  have := card_erase_add_one hb
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y : V}

theorem SevenSide.sum_upper (h : SevenSide G A B) (hd : ∀ b ∈ B, G.degree b ≤ 4) :
    ∑ a ∈ A, G.degree a ≤ 24 := by
  calc
    _ = ∑ a ∈ A, (B.filter fun b => G.Adj a b).card := by
      apply sum_congr rfl
      intro a ha
      have he : (B.filter fun b => G.Adj a b) = G.neighborFinset a := by
        ext b
        exact ⟨fun hb => (G.mem_neighborFinset ..).mpr (mem_filter.mp hb).2,
          fun hb => mem_filter.mpr ⟨h.subA ha hb,(G.mem_neighborFinset ..).mp hb⟩⟩
      rw [he,G.card_neighborFinset_eq_degree]
    _ = ∑ b ∈ B, (A.filter fun a => G.Adj a b).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ b ∈ B, 4 := by
      apply sum_le_sum
      intro b hb
      have hs : (A.filter fun a => G.Adj a b) ⊆ G.neighborFinset b :=
        fun a ha => (G.mem_neighborFinset ..).mpr (mem_filter.mp ha).2.symm
      exact (card_le_card hs).trans (by rw [G.card_neighborFinset_eq_degree]; exact hd b hb)
    _ = 24 := by simp [h.sizeB]

theorem SevenSide.complete (h : SevenSide G A B) (hx : x ∈ A) (hy : y ∈ B) : G.Adj x y := by
  by_contra hn
  let L := A.filter fun a => G.degree a ≤ 2
  let U := A.filter fun a => ¬ G.degree a ≤ 2
  have hs : L ⊆ A := filter_subset ..
  have hl : ∀ a ∈ L, G.degree a ≤ 2 := fun _ ha => (mem_filter.mp ha).2
  have hsize : 3 ≤ L.card := by
    have hsub : A \ G.neighborFinset y ⊆ L := by
      intro a ha
      obtain ⟨ha,he⟩ := mem_sdiff.mp ha
      exact mem_filter.mpr ⟨ha,h.short ha hy (fun e => he ((G.mem_neighborFinset ..).mpr e.symm))⟩
    have := card_le_card hsub
    have hh := card_sdiff_add_card_eq_card (h.subB hy)
    rw [G.card_neighborFinset_eq_degree,h.sizeA] at hh
    have := h.col hx hy hn
    omega
  have hcol : ∀ b ∈ B, G.degree b ≤ 4 := by
    intro b hb
    by_contra! h'
    have hh := h.hit hs (singleton_subset_iff.mpr hb) (by simp) (by
      intro a ha
      exact ⟨hl a ha,b,mem_singleton_self _,by
        by_contra hn
        have := h.col (hs ha) hb hn
        omega⟩)
    rw [card_singleton] at hh
    omega
  obtain ⟨b,hb,db,hb'⟩ := h.sparse_col hs hl
  have hu : 3 ≤ U.card := by
    have hsub : G.neighborFinset b ⊆ (G.neighborFinset b ∩ L) ∪ U := by
      intro a ha
      rcases le_or_gt (G.degree a) 2 with d|d
      · exact mem_union_left _ (mem_inter.mpr ⟨ha,mem_filter.mpr ⟨h.subB hb ha,d⟩⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨h.subB hb ha,d.not_ge⟩)
    have := (card_le_card hsub).trans (card_union_le ..)
    rw [G.card_neighborFinset_eq_degree] at this
    omega
  have hh : (∑ a ∈ A, (2 + if ¬ G.degree a ≤ 2 then 4 else 0)) ≤
      ∑ a ∈ A, (G.degree a + if G.degree a ≤ 1 then 1 else 0) := by
    apply sum_le_sum
    intro a ha
    have h' : ¬ G.degree a ≤ 2 → 6 ≤ G.degree a := by
      intro h'
      have hs : B ⊆ G.neighborFinset a := by
        intro z hz
        apply (G.mem_neighborFinset ..).mpr
        exact by_contra fun hn => h' (h.short ha hz hn)
      have := card_le_card hs
      rwa [G.card_neighborFinset_eq_degree,h.sizeB] at this
    have := h.pos a ha
    split_ifs <;> omega
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,h.sizeA] at hh
  have := h.sum_upper hcol
  have := h.ones
  unfold U at hu
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem complete_path_seven {K : SimpleGraph V} (hd : Disjoint A B)
    (he : A ∪ B = univ) (ha : A.card = 7) (hb : B.card = 6 ∨ B.card = 7)
    (hall : ∀ a ∈ A, ∀ b ∈ B, K.Adj a b) : K.pathCoverNumber ≤ 1 := by
  apply Tight.path_full
  rcases hb with hb|hb
  · obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < A.card by omega)
    have hc := card_erase_add_one ha'
    obtain ⟨b,hb',v,p,hp,hp'⟩ := alternating (hd.symm.mono_right (erase_subset a A))
      (by omega) (card_pos.mp (by omega : 0 < B.card)) (G := K)
      (fun b hb a ha => (hall a (mem_erase.mp ha).2 b hb).symm)
    have han : a ∉ p.support := by
      rw [← List.mem_toFinset,← hp']
      simp [Finset.disjoint_left.mp hd ha']
    refine ⟨a,v,p.cons (hall a ha' b hb'),hp.cons han,?_⟩
    rw [Walk.support_cons,List.toFinset_cons,← hp',union_comm,← insert_union,insert_erase ha',he]
  · obtain ⟨a,_,hbeg⟩ := alternating hd (by omega) (card_pos.mp (by omega)) hall
    exact ⟨a,he ▸ hbeg⟩

theorem seven_closure (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A ∪ B = univ) (hA : A.card = 7) (hB : B.card = 6 ∨ B.card = 7)
    (hf : G.largestInducedForestSize ≤ 8)
    (hsat : ∀ (K : SimpleGraph V) [DecidableRel K.Adj], G ≤ K → K.IsIndepSet A → K.IsIndepSet B →
      K.largestInducedForestSize ≤ 8 →
      (∀ a ∈ A, ∀ b ∈ B, ¬K.Adj a b → K.degree a + K.degree b ≤ B.card) →
      ∀ a ∈ A, ∀ b ∈ B, K.Adj a b) :
    G.pathCoverNumber ≤ 1 := by
  classical
  by_contra! hn
  let _ := Fintype.ofFinite (SimpleGraph V)
  let C := univ.filter fun K : SimpleGraph V =>
    G ≤ K ∧ 1 < K.pathCoverNumber ∧ K.IsIndepSet A ∧ K.IsIndepSet B
  have hne : C.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,hn,ha,hb⟩⟩
  obtain ⟨K,hk,hm⟩ := Finset.exists_maximal hne
  obtain ⟨_,hg,hp,ha',hb'⟩ := mem_filter.mp hk
  have hall : ∀ v, v ∉ A → v ∈ B := fun v hv =>
    (mem_union.mp (show v ∈ A ∪ B by rw [he]; simp)).resolve_left hv
  let k : K.Coloring (Fin 2) := Coloring.mk (fun x => if x ∈ A then 0 else 1) (by
    intro u v e
    change (if u ∈ A then (0 : Fin 2) else 1) ≠ (if v ∈ A then 0 else 1)
    split <;> split
    · exact (ha' ‹u ∈ A› ‹v ∈ A› e.ne e).elim
    · decide
    · decide
    · exact (hb' (hall u ‹u ∉ A›) (hall v ‹v ∉ A›) e.ne e).elim)
  apply hp.not_ge
  apply complete_path_seven hd he hA hB
  apply hsat K hg ha' hb' ((forest_anti hg).trans hf)
  intro a hax b hby hxy
  have haB := Finset.disjoint_left.mp hd hax
  have hbA := Finset.disjoint_left.mp hd.symm hby
  have hn' : a ≠ b := by rintro rfl; contradiction
  have hlt : (K ⊔ edge a b).pathCoverNumber < K.pathCoverNumber := by
    by_contra! h'
    have hle : K ⊔ edge a b ≤ K :=
      hm (mem_filter.mpr ⟨mem_univ _,hg.trans le_sup_left,hp.trans_le h',
        protect_side ha' (fun _ => hbA),protect_side hb' (fun h => (haB h).elim)⟩) le_sup_left
    exact hxy (hle ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hn'⟩))))
  have hc : k a ≠ k b := by
    change (if a ∈ A then (0 : Fin 2) else 1) ≠ (if b ∈ A then 0 else 1)
    simp [hax,hbA]
  have ho := (restore hlt).2.ore_bip k hc
  have hsize := card_union_of_disjoint hd
  rw [he,card_univ] at hsize
  omega

theorem seven_six (hc : G.Connected) (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A ∪ B = univ) (hA : A.card = 7) (hB : B.card = 6)
    (hf : G.largestInducedForestSize ≤ 8) :
    G.pathCoverNumber ≤ 1 := by
  have hnt : 1 < Fintype.card V := by
    have := A.card_le_univ
    omega
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hnt
  apply seven_closure hd ha hb he hA (.inl hB) hf
  intro K d hg ha' hb' hf' hl
  rw [hB] at hl
  have hpos : ∀ x ∈ A, 0 < K.degree x := by
    intro x _
    obtain ⟨y,e⟩ := hc.preconnected.exists_adj_of_nontrivial x
    rw [← K.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨y,(K.mem_neighborFinset ..).mpr (hg e)⟩
  have h : SevenSide K A B := ⟨ha',hb',hd,he,hA,hB,hf',hpos,hl⟩
  exact fun _ hx _ hy => h.complete hx hy

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem trace_thirteen (hc : G.Connected)
    (hcard : Fintype.card V ≤ G.largestInducedBipartiteSubgraphSize)
    (hsize : Fintype.card V = 13) (hf : G.largestInducedForestSize ≤ 8) :
    G.pathCoverNumber ≤ 1 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have hall : A ∪ B = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_union_of_disjoint hd,he,card_univ]; exact hcard)
  have hs := card_union_of_disjoint hd
  rw [hall,card_univ] at hs
  have := alpha_bound hc
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  by_cases h : B.card = 6
  · exact seven_six hc hd ha hb hall (by omega) h hf
  exact seven_six hc hd.symm hb ha ((union_comm ..).trans hall) (by omega) (by omega) hf

theorem LocalBad.thirteen_core (h : LocalBad G)
    (hh : (G.induce H).IsBipartite) (he : H.card = G.largestInducedBipartiteSubgraphSize)
    (hf : G.largestInducedForestSize = 8) (hb : H.card = 13) (hn : Fintype.card V ≤ 14) :
    False := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  by_cases he' : H = univ
  · rw [he',card_univ] at he hb
    exact h.1.fail (traceable h.1.1 (trace_thirteen h.1.1 he.le hb hf.le))
  have hlt := card_lt_card (show H ⊂ univ from ⟨subset_univ _,fun h =>
    he' (Subset.antisymm (subset_univ _) h)⟩)
  rw [card_univ] at hlt
  have hsz := card_sdiff_add_card_eq_card (subset_univ H)
  rw [card_univ] at hsz
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (univ \ H).card = 1 by omega)
  have hu : univ \ {v} = H := by
    rw [← hv]; ext; simp
  have hc : (G.induce H).Connected := by
    have hh' := (h.critical hh he).no_articulation (mem_univ v)
    rwa [← sdiff_singleton_eq_erase,hu] at hh'
  have hcard : Fintype.card (↑H : Set V) = H.card := Fintype.card_coe H
  have hB := local_b hh H
  rw [inter_self] at hB
  have hp := trace_thirteen hc (hcard.le.trans hB) (hcard.trans hb)
    ((forest_restrict G H).1.trans hf.le)
  obtain ⟨P,hP,hc'⟩ := local_cover G H
  have haux := add_piece (T := {v}) (S := univ) (P := P) (G := G)
    (by rwa [hu]) (subset_univ _) ⟨v,v,.nil,.nil,by simp⟩
  have := (cover_le haux).trans (card_insert_le ..)
  have := h.1.2.2
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem LocalBad.limit_thirteen (h : LocalBad G) (hf : G.largestInducedForestSize = 8)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (ca : A.card = 7) (cb : B.card = 6) : Fintype.card V ≤ 14 := by
  classical
  have low : ∀ x, x ∉ A ∪ B → (G.neighborFinset x ∩ A).card ≤ 2 ∧
      (G.neighborFinset x ∩ B).card ≤ 2 ∧ G.neighborFinset x ⊆ A ∪ B := by
    intro x hx
    have := h.1.2.2
    obtain ⟨dx,sx,_⟩ := h.degree_gap hd ha hb he (by omega) (by omega) hx
    obtain ⟨y,hy,e⟩ := meets_side hd ha hb he hx
    obtain ⟨z,hz,f⟩ := meets_side hd.symm hb ha ((Nat.add_comm ..).trans he)
      (show x ∉ B ∪ A by rwa [union_comm])
    have hB := card_pos.mpr (show (G.neighborFinset x ∩ B).Nonempty from
      ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr e,hy⟩⟩)
    have hA := card_pos.mpr (show (G.neighborFinset x ∩ A).Nonempty from
      ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr f,hz⟩⟩)
    have hs := separated_count hd (G.neighborFinset x)
    rw [inter_eq_left.mpr sx,G.card_neighborFinset_eq_degree] at hs
    exact ⟨by omega,by omega,sx⟩
  have hone : (univ \ (A ∪ B)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hx' := (mem_sdiff.mp hx).2
    have hy' := (mem_sdiff.mp hy).2
    obtain ⟨dx,ex,sx⟩ := low x hx'
    obtain ⟨dy,ey,_⟩ := low y hy'
    exact thin_unique hd ha (by omega) (by omega) hx' hy' dx dy ex ey sx
  have hh := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint hd,card_univ] at hh
  omega

theorem LocalBad.b_fourteen (h : LocalBad G) :
    14 ≤ G.largestInducedBipartiteSubgraphSize := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  by_contra! hn
  have := h.b_thirteen
  have hgap := h.1.four_gap
  have := h.eight
  have := h.1.2.2
  have hf : G.largestInducedForestSize = 8 := by
    by_contra h'
    have := h.bip_gap hgap (by omega)
    have := h.feedback
    omega
  have := alpha_bound h.1.1
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  have hsize : Fintype.card V ≤ 14 := by
    rcases le_total B.card A.card with h'|h'
    · exact h.limit_thirteen hf hd ha hb he (by omega) (by omega)
    exact h.limit_thirteen hf hd.symm hb ha ((Nat.add_comm ..).trans he) (by omega) (by omega)
  exact h.thirteen_core (b_of_parts hd ha hb) ((card_union_of_disjoint hd).trans he) hf
    (by rw [card_union_of_disjoint hd]; omega) hsize

theorem Bad.b_fourteen (h : Bad G) : 14 ≤ G.largestInducedBipartiteSubgraphSize := by
  obtain ⟨W,i,d,K,hk,hb,_⟩ := h.local_bip
  exact hk.b_fourteen.trans hb

theorem bip_thirteen [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 7 ∨
      G.largestInducedBipartiteSubgraphSize ≤ 13 ∨ G.indepNum ≤ 6 ∨
      Fintype.card V ≤ 13 ∨ Fintype.card V ≤ G.largestInducedForestSize + 4 ∨
      G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! hn
  have hb : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  have := hb.bounds_thirteen
  have := hb.b_fourteen
  have := Flow.b_le G
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y : V}

theorem product_six (hd : Disjoint A B) (hx : G.degree x ≤ 5) :
    (G.neighborFinset x ∩ A).card * (G.neighborFinset x ∩ B).card ≤ 6 := by
  have hs := (separated_count hd (G.neighborFinset x)).le.trans (card_le_card inter_subset_left)
  rw [G.card_neighborFinset_eq_degree] at hs
  have h := hs.trans hx
  have ha : (G.neighborFinset x ∩ A).card ≤ 5 := by omega
  interval_cases h' : (G.neighborFinset x ∩ A).card <;> omega

theorem LocalBad.degree_six (h : LocalBad G)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hf : G.largestInducedBipartiteSubgraphSize = G.largestInducedForestSize + 6)
    (hx : x ∉ A ∪ B) : G.degree x + G.pathCoverNumber + 2 ≤ G.largestInducedForestSize := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  have he' := (card_union_of_disjoint hd).trans he
  have hh := b_of_parts hd ha hb
  obtain ⟨I,hi,hxi,hc⟩ := h.independent hh he' hx
  have hl := alpha_bound h.1.1
  have := h.1.2.2
  have low : ∀ t, t ∉ A ∪ B → G.degree t ≤ 5 := by
    intro t ht
    obtain ⟨J,hj,_,hd'⟩ := h.independent hh he' ht
    have := hj.card_le_indepNum
    omega
  by_contra! hn
  have := cross_pairs (k := 6) hd ha hb he hi (by omega) hxi hx
    (fun t _ ht => product_six hd (low t ht))
  have := hi.card_le_indepNum
  omega

theorem LocalBad.balanced_seven (h : LocalBad G)
    (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A.card + B.card = G.largestInducedBipartiteSubgraphSize)
    (hf : G.largestInducedForestSize = 8) (ca : A.card = 7) (cb : B.card = 7)
    (hx : x ∉ A ∪ B) :
    (G.neighborFinset x ∩ A).card = 2 ∧ (G.neighborFinset x ∩ B).card = 2 ∧
    G.neighborFinset x ⊆ A ∪ B ∧ G.degree x = 4 := by
  have hs := h.degree_six hd ha hb he (by omega) hx
  have := h.1.2.2
  have hA := outside_tight hd ha (by omega) hx (by omega)
  have hB := outside_tight hd.symm hb (by omega)
    (show x ∉ B ∪ A by rwa [union_comm]) (by omega)
  have hs' := separated_count hd (G.neighborFinset x)
  have hcard := G.card_neighborFinset_eq_degree x
  have hle := card_le_card (show G.neighborFinset x ∩ (A ∪ B) ⊆ G.neighborFinset x from
    inter_subset_left)
  refine ⟨by omega,by omega,?_,by omega⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))

theorem LocalBad.eight_fourteen (h : LocalBad G)
    (hf : G.largestInducedForestSize = 8) (hb : G.largestInducedBipartiteSubgraphSize = 14) :
    Fintype.card V ≤ 15 := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  obtain ⟨A,B,hd,ha,hb',he⟩ := parts G
  have := alpha_bound h.1.1
  have := ha.card_le_indepNum
  have := hb'.card_le_indepNum
  have hone : (univ \ (A ∪ B)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hx' := (mem_sdiff.mp hx).2
    have hy' := (mem_sdiff.mp hy).2
    obtain ⟨dx,ex,sx,_⟩ := h.balanced_seven hd ha hb' he hf (by omega) (by omega) hx'
    obtain ⟨dy,ey,_⟩ := h.balanced_seven hd ha hb' he hf (by omega) (by omega) hy'
    exact thin_unique hd ha (by omega) (by omega) hx' hy' dx.le dy.le ex.le ey.le sx
  have hh := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_union_of_disjoint hd,card_univ] at hh
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {a b x y z : V}

structure SevenParts (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A B : Finset V) : Prop where
  left : G.IsIndepSet A
  right : G.IsIndepSet B
  hd : Disjoint A B
  all : A ∪ B = univ
  sizeA : A.card = 7
  sizeB : B.card = 7
  small : G.largestInducedForestSize ≤ 8
  low : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y → G.degree x + G.degree y ≤ 7

theorem SevenParts.flip (h : SevenParts G A B) : SevenParts G B A :=
  ⟨h.right,h.left,h.hd.symm,(union_comm ..).trans h.all,h.sizeB,h.sizeA,h.small,
    fun x hx y hy hn => by rw [Nat.add_comm]; exact h.low y hy x hx (fun e => hn e.symm)⟩

theorem SevenParts.sub (h : SevenParts G A B) (hx : x ∈ A) : G.neighborFinset x ⊆ B := by
  intro y hy
  have e := (G.mem_neighborFinset ..).mp hy
  exact (mem_union.mp (show y ∈ A ∪ B by rw [h.all]; simp)).resolve_left
    (fun h' => h.left hx h' e.ne e)

theorem SevenParts.common (h : SevenParts G A B) (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) :
    2 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card := by
  obtain ⟨r,_,s,_,hrs,er,er',es,es'⟩ := Tight.two_common h.right
    (by have := h.sizeB; have := h.small; omega)
    (Finset.disjoint_left.mp h.hd hx) (Finset.disjoint_left.mp h.hd hy) hn (h.left hx hy hn)
  exact one_lt_card.mpr ⟨r,by simp [er,er'],s,by simp [es,es'],hrs⟩

theorem SevenParts.min (h : SevenParts G A B) (hx : x ∈ A) : 2 ≤ G.degree x := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by
    have := card_erase_add_one hx
    have := h.sizeA
    omega)
  rw [← G.card_neighborFinset_eq_degree]
  exact (h.common hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).trans
    (card_le_card inter_subset_left)

theorem SevenParts.forced (h : SevenParts G A B) (hx : x ∈ A) (hd : G.degree x ≤ 2)
    (hy : y ∈ G.neighborFinset x) (ha : a ∈ A) : G.Adj a y := by
  by_cases he : x = a
  · subst a; exact (G.mem_neighborFinset ..).mp hy
  have hh := h.common hx ha he
  have eq : G.neighborFinset x ∩ G.neighborFinset a = G.neighborFinset x :=
    eq_of_subset_of_card_le inter_subset_left (by rw [G.card_neighborFinset_eq_degree]; omega)
  exact (G.mem_neighborFinset ..).mp (mem_inter.mp (eq.symm ▸ hy :
    y ∈ G.neighborFinset x ∩ G.neighborFinset a)).2

theorem SevenParts.one_low (h : SevenParts G A B)
    (hx : x ∈ A) (hy : y ∈ A) (dx : G.degree x ≤ 2) (dy : G.degree y ≤ 2) : x = y := by
  by_contra hn
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [G.card_neighborFinset_eq_degree]; have := h.min hx; omega)
  have htB := h.sub hx ht
  have hty := (G.mem_neighborFinset ..).mpr (h.forced hx dx ht hy)
  have hpair : ({x,y} : Finset V) ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A \ {x,y}).card by
    have h' := card_sdiff_add_card_eq_card hpair
    rw [card_pair hn,h.sizeA] at h'
    omega)
  obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
  have hs : insert z {x,y} ⊆ A := insert_subset hza hpair
  have hi : G.IsIndepSet (↑(insert z {x,y} : Finset V) : Set V) :=
    fun _ hx _ hy => h.left (hs hx) (hs hy)
  have hi' : G.IsIndepSet (↑(B.erase t) : Set V) :=
    fun _ hx _ hy => h.right (mem_erase.mp hx).2 (mem_erase.mp hy).2
  have aux : ∀ r, G.degree r ≤ 2 → t ∈ G.neighborFinset r →
      ∀ u ∈ B.erase t, G.Adj r u → ∀ v ∈ B.erase t, G.Adj r v → u = v := by
    intro r dr hr u hu eu v hv ev
    have hc : ((G.neighborFinset r).erase t).card ≤ 1 := by
      have h' := card_erase_add_one hr
      rw [G.card_neighborFinset_eq_degree] at h'
      omega
    exact card_le_one.mp hc u (mem_erase.mpr ⟨(mem_erase.mp hu).1,(G.mem_neighborFinset ..).mpr eu⟩)
      v (mem_erase.mpr ⟨(mem_erase.mp hv).1,(G.mem_neighborFinset ..).mpr ev⟩)
  have hf := one_exception hi' hi z (by
    intro r hr hr'
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · contradiction
    · exact aux _ dx ht
    · exact aux _ dy hty)
  rw [card_union_of_disjoint (h.hd.symm.mono (erase_subset ..) hs),
    card_insert_of_notMem hzn,card_pair hn] at hf
  have := card_erase_add_one htB
  have := h.sizeB
  have := h.small
  omega

theorem SevenParts.high (h : SevenParts G A B) (hx : x ∈ A) (dx : 5 ≤ G.degree x)
    (hy : y ∈ B) : G.Adj x y := by
  by_contra hn
  have hc : (B \ G.neighborFinset x).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have := h.low x hx u hu (by simpa using hu')
    have := h.low x hx v hv (by simpa using hv')
    exact h.flip.one_low hu hv (by omega) (by omega)
  have hh := card_sdiff_add_card_eq_card (h.sub hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  have := h.low x hx y hy hn
  have := h.flip.min hy
  omega

theorem SevenParts.another (h : SevenParts G A B) (hx : x ∈ A) (dx : G.degree x ≤ 3)
    (hy : y ∈ G.neighborFinset x) :
    ∃ z ∈ G.neighborFinset x, z ≠ y ∧ 5 ≤ G.degree z := by
  let T := (G.neighborFinset x).erase y
  have ht : T.card ≤ 2 := by
    have := card_erase_add_one hy
    rw [G.card_neighborFinset_eq_degree] at this
    unfold T; omega
  have hs : A ⊆ T.biUnion (fun t => G.neighborFinset t) := by
    intro a ha
    have hc : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset a).card := by
      by_cases he : x = a
      · rw [← he,inter_self,G.card_neighborFinset_eq_degree]
        exact h.min hx
      exact h.common hx ha he
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((G.neighborFinset x ∩ G.neighborFinset a).erase y).card by
      rw [card_erase_eq_ite]; split <;> omega)
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    obtain ⟨htx,hta⟩ := mem_inter.mp ht
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨hne,htx⟩,
      (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hta).symm⟩
  by_contra! hn
  have hl : ∀ a ∈ T, (G.neighborFinset a).card ≤ 4 := by
    intro a ha
    rw [G.card_neighborFinset_eq_degree]
    have := hn a (mem_erase.mp ha).2 (mem_erase.mp ha).1
    omega
  have hc := (card_le_card hs).trans (card_biUnion_le_card_mul _ _ 4 hl)
  rw [h.sizeA] at hc
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have ha : a ∈ T := by rw [he]; simp
  have hb : b ∈ T := by rw [he]; simp
  have hh := h.flip.common (h.sub hx (mem_erase.mp ha).2) (h.sub hx (mem_erase.mp hb).2) hne
  have hs : A ⊆ G.neighborFinset a ∪ G.neighborFinset b := by
    intro t ht
    obtain ⟨z,hz,ht⟩ := mem_biUnion.mp (hs ht)
    rw [he] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_union_left _ ht
    · exact mem_union_right _ ht
  have hle := card_le_card hs
  rw [h.sizeA] at hle
  have := hl a ha
  have := hl b hb
  have := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  omega

theorem SevenParts.few (h : SevenParts G A B) :
    (A.filter fun a => G.degree a ≤ 3).card ≤ 2 := by
  by_contra! hn
  let S := A.filter fun a => G.degree a ≤ 3
  have hle : 3 ≤ S.card := hn
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨hx,dx⟩ := mem_filter.mp hx'
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [G.card_neighborFinset_eq_degree]
    have := h.min hx
    omega)
  obtain ⟨r,hr,_,dr⟩ := h.another hx dx hy
  obtain ⟨s,hs,hsr,ds⟩ := h.another hx dx hr
  have hrs := hsr.symm
  have hrB := h.sub hx hr
  have hsB := h.sub hx hs
  have hp : ({r,s} : Finset V) ⊆ B := insert_subset hrB (singleton_subset_iff.mpr hsB)
  have hf := thin_rows h.left h.right h.hd (sdiff_subset (t := {r,s}))
    (show S ⊆ A from filter_subset ..) hle (by rw [h.sizeA]; decide) (by
      intro v hv
      obtain ⟨hv,h₁⟩ := mem_filter.mp hv
      have h₂ : ({r,s} : Finset V) ⊆ G.neighborFinset v := insert_subset
        ((G.mem_neighborFinset ..).mpr (h.flip.high hrB dr hv).symm)
        (singleton_subset_iff.mpr ((G.mem_neighborFinset ..).mpr (h.flip.high hsB ds hv).symm))
      have hc := card_sdiff_add_card_eq_card h₂
      rw [G.card_neighborFinset_eq_degree,card_pair hrs] at hc
      apply le_trans (b := (G.neighborFinset v \ {r,s}).card)
      · apply card_le_card
        intro w hw
        exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1,(mem_sdiff.mp (mem_inter.mp hw).2).2⟩
      omega)
  have hc := card_sdiff_add_card_eq_card hp
  rw [card_pair hrs,h.sizeB] at hc
  have := h.small
  omega

theorem SevenParts.four (h : SevenParts G A B) (hx : x ∈ A) (dx : 4 ≤ G.degree x)
    (hy : y ∈ B) : G.Adj x y := by
  have hs : B \ G.neighborFinset x ⊆ B.filter fun b => G.degree b ≤ 3 := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    have := h.low x hx z hz (by simpa using hn)
    exact mem_filter.mpr ⟨hz,by omega⟩
  have := (card_le_card hs).trans h.flip.few
  have hh := card_sdiff_add_card_eq_card (h.sub hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  exact h.high hx (by omega) hy

theorem SevenParts.complete (h : SevenParts G A B) (hx : x ∈ A) (hy : y ∈ B) :
    G.Adj x y := by
  have hs : B \ G.neighborFinset x ⊆ B.filter fun b => G.degree b ≤ 3 := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    apply mem_filter.mpr
    refine ⟨hz,?_⟩
    by_contra! h'
    exact hn ((G.mem_neighborFinset ..).mpr (h.flip.four hz h' hx).symm)
  have := (card_le_card hs).trans h.flip.few
  have hh := card_sdiff_add_card_eq_card (h.sub hx)
  rw [G.card_neighborFinset_eq_degree,h.sizeB] at hh
  exact h.high hx (by omega) hy

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable {a b x y z : V}

theorem independent_along (hi : G.IsIndepSet B) {p : G.Walk x y} (hp : p.IsPath) :
    2 * (p.support.toFinset ∩ B).card ≤
      p.support.toFinset.card + if x ∈ B then 1 else 0 := by
  induction p with
  | @nil u =>
    by_cases h : u ∈ B
    · simp [h,singleton_inter_of_mem h]
    · simp [h,singleton_inter_of_notMem h]
  | @cons u v w e q ih =>
    obtain ⟨hq,hn⟩ := (Walk.cons_isPath_iff ..).mp hp
    have h := ih hq
    have hn' : u ∉ q.support.toFinset := by simpa using hn
    rw [Walk.support_cons,List.toFinset_cons,card_insert_of_notMem hn']
    by_cases hu : u ∈ B
    · have hv : v ∉ B := fun h' => hi hu h' e.ne e
      rw [insert_inter_of_mem hu,card_insert_of_notMem
        (fun he => hn' (mem_inter.mp he).1),if_pos hu]
      rw [if_neg hv] at h
      omega
    · rw [insert_inter_of_notMem hu,if_neg hu]
      split at h <;> omega

theorem begin_majority (hi : G.IsIndepSet B) (hs : B ⊆ S)
    (hc : S.card < 2 * B.card) (hp : Piece G S) : ∃ b ∈ B, Begins G S b := by
  obtain ⟨u,v,p,hp,rfl⟩ := hp
  refine ⟨u,?_,v,p,hp,rfl⟩
  by_contra h
  have hh := independent_along hi hp
  rw [inter_eq_right.mpr hs,if_neg h] at hh
  omega

variable [Fintype V]

theorem erase_connected (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (ca : A.card = 7) (cb : B.card = 7) (hf : G.largestInducedForestSize ≤ 8)
    (a : V) : (G.induce (↑(A.erase a ∪ B) : Set V)).Connected := by
  let T := A.erase a ∪ B
  let K := G.induce T
  have hbb : ∀ b c : (↑T : Set V), b.val ∈ B → c.val ∈ B → K.Reachable b c := by
    intro b c hb' hc'
    by_cases he : b.val = c.val
    · have : b = c := Subtype.ext he
      rw [this]
    obtain ⟨u,hu,v,hv,hne,e,f,g,k⟩ := Tight.two_common ha (by omega)
      (disjoint_left.mp hd.symm hb') (disjoint_left.mp hd.symm hc') he (hb hb' hc' he)
    have aux : ∀ w ∈ A, w ≠ a → G.Adj b.val w → G.Adj c.val w → K.Reachable b c := by
      intro w hw hn e f
      let w' : (↑T : Set V) := ⟨w,mem_union_left _ (mem_erase.mpr ⟨hn,hw⟩)⟩
      exact (show K.Adj b w' from e).reachable.trans (show K.Adj w' c from f.symm).reachable
    by_cases h : u = a
    · exact aux v hv (by grind) g k
    exact aux u hu h e f
  have link : ∀ u : (↑T : Set V), ∃ b : (↑T : Set V), b.val ∈ B ∧ K.Reachable u b := by
    intro u
    rcases mem_union.mp u.property with hu|hu
    · have hu' := (mem_erase.mp hu).2
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (A.erase u.val).card by
        have := card_erase_add_one hu'; omega)
      obtain ⟨hne,hv⟩ := mem_erase.mp hv
      obtain ⟨b,hb',_,_,_,e,_⟩ := Tight.two_common hb (by omega)
        (disjoint_left.mp hd hu') (disjoint_left.mp hd hv) hne.symm (ha hu' hv hne.symm)
      let b' : (↑T : Set V) := ⟨b,mem_union_right _ hb'⟩
      exact ⟨b',hb',(show K.Adj u b' from e).reachable⟩
    exact ⟨u,hu,Reachable.rfl⟩
  obtain ⟨b,hb'⟩ := card_pos.mp (show 0 < B.card by omega)
  refine (connected_iff _).mpr ⟨?_,⟨⟨b,mem_union_right _ hb'⟩⟩⟩
  intro u v
  obtain ⟨s,hs,hus⟩ := link u
  obtain ⟨t,ht,hvt⟩ := link v
  exact hus.trans ((hbb s t hs ht).trans hvt.symm)

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V] [DecidableRel G.Adj] {x y a b : V}

theorem two_hit (ha : G.IsIndepSet A) (hf : G.largestInducedForestSize ≤ A.card + 1)
    (hx : x ∉ A) (hy : y ∉ A) (hn : x ≠ y)
    (hd : (G.neighborFinset x ∩ A).card = 2) (ha' : a ∈ A) (e : G.Adj x a) :
    G.Adj x y ∨ G.Adj a y := by
  by_cases he : G.Adj x y
  · exact .inl he
  right
  obtain ⟨r,hr,s,hs,hrs,er,fr,es,fs⟩ := Tight.two_common ha hf hx hy hn he
  have heq : ({r,s} : Finset V) = G.neighborFinset x ∩ A := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hr,hs,er,es]
    rw [hd,card_pair hrs]
  have hm : a ∈ ({r,s} : Finset V) := by rw [heq]; simp [ha',e]
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact fr.symm
  · exact fs.symm

theorem trace_without_pair (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (ca : A.card = 7) (cb : B.card = 7) (hf : G.largestInducedForestSize ≤ 8)
    (ha' : a ∈ A) : ∃ b ∈ B, Begins G (A.erase a ∪ B) b := by
  let T := A.erase a ∪ B
  have hsub : B ⊆ T := subset_union_right
  have hc : T.card = 13 := by
    unfold T
    rw [card_union_of_disjoint (hd.mono_left (erase_subset ..))]
    have := card_erase_add_one ha'
    omega
  have hcard : Fintype.card (↑T : Set V) = T.card := Fintype.card_coe T
  have ht : (G.induce T).IsBipartite :=
    b_of_parts (hd.mono_left (erase_subset ..))
      (fun _ hu _ hv => ha (mem_erase.mp hu).2 (mem_erase.mp hv).2) hb
  have hB := local_b ht T
  rw [inter_self] at hB
  have hp := trace_thirteen (erase_connected hd ha hb ca cb hf a)
    (hcard.le.trans hB) (hcard.trans hc) ((forest_restrict G T).1.trans hf)
  change (G.induce T).pathCoverNumber ≤ 1 at hp
  obtain ⟨P,hP,hc'⟩ := local_cover G T
  have hne : P.Nonempty := by
    by_contra h'
    have he' := hP.2.1
    simp [not_nonempty_iff_eq_empty.mp h'] at he'
    rw [← he',card_empty] at hc
    omega
  have := card_pos.mpr hne
  obtain ⟨U,rfl⟩ := card_eq_one.mp (show P.card = 1 by omega)
  have hh := hP.2.2 U (mem_singleton_self _)
  have he' : U = T := by simpa using hP.2.1
  rw [he'] at hh
  exact begin_majority hb hsub (show T.card < 2 * B.card by omega) hh

theorem trace_outside (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (ca : A.card = 7) (cb : B.card = 7) (hf : G.largestInducedForestSize ≤ 8)
    (hx : x ∉ A ∪ B) (hu : insert x (A ∪ B) = univ)
    (dx : (G.neighborFinset x ∩ A).card = 2) : G.pathCoverNumber ≤ 1 := by
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < (G.neighborFinset x ∩ A).card by omega)
  obtain ⟨e,ha'⟩ := mem_inter.mp ha'
  have ea := (G.mem_neighborFinset ..).mp e
  obtain ⟨b,hb',hp⟩ := trace_without_pair hd ha hb ca cb hf ha'
  simp only [mem_union,not_or] at hx
  have hh : Disjoint ({x,a} : Finset V) (A.erase a ∪ B) := by
    simp [hx.1,hx.2,disjoint_left.mp hd ha']
  have he : ({x,a} : Finset V) ∪ (A.erase a ∪ B) = univ := by
    rw [insert_union,← union_assoc,singleton_union,insert_erase ha',hu]
  apply Tight.path_full
  rw [← he]
  rcases two_hit ha (by omega) hx.1 (disjoint_left.mp hd.symm hb')
      (fun h => hx.2 (h ▸ hb')) dx ha' ea with e|e
  · exact join_piece hh ⟨_,Walk.cons ea .nil,Walk.IsPath.nil.cons (by simp [ea.ne]),by simp⟩ hp e
  · exact join_piece hh ⟨_,Walk.cons ea.symm .nil,Walk.IsPath.nil.cons (by simp [ea.ne.symm]),
      by simp [pair_comm]⟩ hp e

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

theorem seven_seven (hd : Disjoint A B) (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (he : A ∪ B = univ) (hA : A.card = 7) (hB : B.card = 7)
    (hf : G.largestInducedForestSize ≤ 8) :
    G.pathCoverNumber ≤ 1 := by
  apply seven_closure hd ha hb he hA (.inr hB) hf
  intro K d hg ha' hb' hf' hl
  rw [hB] at hl
  have h : SevenParts K A B := ⟨ha',hb',hd,he,hA,hB,hf',hl⟩
  exact fun _ hx _ hy => h.complete hx hy

theorem LocalBad.five_gap (h : LocalBad G) :
    G.largestInducedForestSize + 5 ≤ G.largestInducedBipartiteSubgraphSize := by
  classical
  by_contra! hn
  have := h.1.2.2
  have := h.bip_gap h.1.four_gap (by omega)
  have := h.feedback
  omega

theorem LocalBad.nine (h : LocalBad G) : 9 ≤ G.largestInducedForestSize := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h.1.2.1
  by_contra! hn
  have := h.eight
  have := h.b_fourteen
  have := alpha_bound h.1.1
  obtain ⟨A,B,hd,ha,hb,he⟩ := parts G
  have := ha.card_le_indepNum
  have := hb.card_le_indepNum
  have hf : G.largestInducedForestSize = 8 := by omega
  have ca : A.card = 7 := by omega
  have cb : B.card = 7 := by omega
  have hsize := h.eight_fourteen hf (by omega)
  apply h.1.fail
  apply traceable h.1.1
  by_cases hall : A ∪ B = univ
  · exact seven_seven hd ha hb hall ca cb hf.le
  obtain ⟨x,hx⟩ := not_forall.mp (mt eq_univ_of_forall hall)
  have hcard := card_union_of_disjoint hd
  have hu : insert x (A ∪ B) = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,card_insert_of_notMem hx]
    omega)
  exact trace_outside hd ha hb ca cb hf.le hx hu
    (h.balanced_seven hd ha hb he hf ca cb hx).1

theorem Bad.nine_forest (h : Bad G) : 9 ≤ G.largestInducedForestSize := by
  obtain ⟨W,i,d,K,hk,hf,_⟩ := h.localize
  exact hk.nine.trans hf

theorem eight_full [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 8 ∨
      G.largestInducedBipartiteSubgraphSize ≤ 13 ∨ G.indepNum ≤ 6 ∨
      Fintype.card V ≤ 13 ∨ Fintype.card V ≤ G.largestInducedForestSize + 4 ∨
      G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize := by
  apply of_natural
  by_contra! hn
  have hb : Bad G := ⟨hc,Fintype.one_lt_card,by omega⟩
  have := hb.bounds_thirteen
  have := hb.nine_forest
  have := hb.b_fourteen
  omega

end Wall40R2.Block
open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem Extreme.bip_ends (h : Extreme G) (k : G.Coloring (Fin 2))
    {x y : V} (hxy : k x ≠ k y) (hne : ¬ G.Adj x y) :
    Ends G x y := by
  have hl : G.largestInducedBipartiteSubgraphSize ≤ Fintype.card V := by
    obtain ⟨H,_,he⟩ := max_bip G
    exact he ▸ H.card_le_univ
  apply (h.allowed (fun he => hxy (congrArg k he)) hne ?_).2
  rw [← card_univ] at hl
  apply hl.trans
  apply b_lower
  apply (induce_isBipartite_iff_exists_coloring ..).mpr
  refine ⟨k,?_⟩
  intro a _ b _ e
  rcases (sup_adj ..).mp e with e | e
  · exact k.valid e
  rcases (edge_adj .. |>.mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hxy
  · exact hxy.symm

def LowPairs (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  ∀ [DecidableRel G.Adj],
  (∀ A B : Finset V, Disjoint A B → G.IsIndepSet A → G.IsIndepSet B →
    A.card + B.card = G.largestInducedBipartiteSubgraphSize →
    ∀ x y, Allowed A B x y → ¬G.Adj x y →
      Ends G x y ∧ G.degree x + G.degree y + G.pathCoverNumber ≤ Fintype.card V) ∧
  (∀ k : G.Coloring (Fin 2), ∀ x y, k x ≠ k y → ¬G.Adj x y →
    Ends G x y ∧ G.degree x + G.degree y + G.largestInducedForestSize ≤ Fintype.card V + 1)

theorem Extreme.low (h : Extreme G) : LowPairs G := by
  intro _
  constructor
  · intro A B hd ha hb he x y ha' hn
    have h₁ := protect_side ha ha'.2.1
    have h₂ := protect_side hb ha'.2.2
    have hle := b_lower (b_of_parts hd h₁ h₂)
    rw [card_union_of_disjoint hd,he] at hle
    have hends := (h.allowed ha'.1 hn hle).2
    exact ⟨hends,hends.ore⟩
  · intro k x y hxy hn
    have hends := h.bip_ends k hxy hn
    have := hends.ore_bip k hxy
    obtain ⟨H,_,hH⟩ := max_bip G
    have := H.card_le_univ
    have := h.exact_sum
    exact ⟨hends,by omega⟩

def Candidate (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  Extreme G ∧
  G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize = 2 * G.largestInducedForestSize ∧
  2 ≤ G.pathCoverNumber ∧
  G.pathCoverNumber + 3 ≤ G.largestInducedForestSize ∧
  G.largestInducedForestSize + 3 ≤ G.largestInducedBipartiteSubgraphSize ∧
  G.largestInducedForestSize + 4 ≤ Fintype.card V ∧
  (∀ v : V, (G.induce (↑(univ.erase v) : Set V)).Connected ∧
    ∃ F : Finset V, v ∉ F ∧ (G.induce F).IsAcyclic ∧ F.card = G.largestInducedForestSize) ∧
  (G.IsBipartite → G.girth + G.largestInducedForestSize ≤ Fintype.card V ∧
    Flow.DoubleCycle G univ) ∧
  LowPairs G

theorem Extreme.candidate (h : Extreme G) : Candidate G := by
  have hb := h.1.1
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hb.2.1
  have hp : 1 < G.pathCoverNumber := lt_of_not_ge (fun h => hb.fail (traceable hb.1 h))
  have hgap : G.largestInducedForestSize + 2 < G.largestInducedBipartiteSubgraphSize :=
    lt_of_not_ge (fun hh => hb.fail (Tight.gap_two hb.1 hh))
  have horde : G.largestInducedForestSize + 3 < Fintype.card V :=
    lt_of_not_ge (fun hh => hb.fail (Flow.feedback_three hb.1 hh))
  refine ⟨h,h.exact_sum,hp,Tight.strict_path_bound hb.1 hp (by omega),hgap,horde,
    fun v => ⟨h.1.no_cut v,(h.1.deletion v).1⟩,?_,h.low⟩
  intro hbi
  constructor
  · by_contra! hn
    exact hb.fail (Flow.bipartite_cases hb.1 hbi (.inr (.inl (by omega))))
  · by_contra hn
    exact hb.fail (Flow.bipartite_cases hb.1 hbi (.inr (.inr hn)))

theorem reduction (G : SimpleGraph V) (hc : G.Connected) (hnt : 1 < Fintype.card V)
    (hn : ¬ ⌈(((pathCoverNumber G : ℝ) + b G + 1) / 2)⌉ ≤ G.largestInducedForestSize) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (K : SimpleGraph W),
      Fintype.card W ≤ Fintype.card V ∧ Candidate K := by
  rw [nat_bound_iff] at hn
  have hb : Bad G := ⟨hc,hnt,by omega⟩
  obtain ⟨W,i,d,L,hm,hle⟩ := minimal_exists hb
  obtain ⟨K,_,hk⟩ := extreme_of_minimum hm
  exact ⟨W,i,d,K,hle,hk.candidate⟩
end Wall40R2.Block

open SimpleGraph Finset
namespace Wall40R2.Block
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
  {A B H S T : Finset V} {v : V} {k : ℕ}

variable [Fintype V]

def ExternalDegrees (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  ∀ [DecidableRel G.Adj], ∀ A B : Finset V,
    Disjoint A B → G.IsIndepSet A → G.IsIndepSet B →
    A.card + B.card = G.largestInducedBipartiteSubgraphSize →
    ∀ x, x ∉ A ∪ B →
    3 ≤ G.degree x ∧
    (∃ I : Finset V, G.IsIndepSet I ∧ x ∈ I ∧ G.degree x + G.pathCoverNumber ≤ I.card) ∧
    (G.degree x ≤ 3 → G.neighborFinset x ⊆ A ∪ B) ∧
    (G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 6 →
      G.degree x + G.pathCoverNumber + 2 ≤ G.largestInducedForestSize)

theorem LocalBad.external (h : LocalBad G) : ExternalDegrees G := by
  intro d A B hd ha hb he x hx
  have hh := b_of_parts hd ha hb
  have he' := (card_union_of_disjoint hd).trans he
  obtain ⟨h₁,h₂⟩ := h.outdegree hh he' hx
  refine ⟨h₁,h.independent hh he' hx,h₂,?_⟩
  intro hu
  have := h.1.2.2
  rcases hu.eq_or_lt with h'|h'
  · exact h.degree_six hd ha hb he h' hx
  have := h.degree_gap hd ha hb he h.1.four_gap (by omega) hx
  omega

def Reduced (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  Candidate G ∧ LocalBad G ∧ ExternalDegrees G ∧
  9 ≤ G.largestInducedForestSize ∧ 14 ≤ G.largestInducedBipartiteSubgraphSize ∧
  7 ≤ G.indepNum ∧ 14 ≤ Fintype.card V ∧
  G.pathCoverNumber + 5 ≤ G.largestInducedForestSize ∧
  G.largestInducedForestSize + 5 ≤ G.largestInducedBipartiteSubgraphSize ∧
  (Fintype.card V ≤ 14 → G.largestInducedBipartiteSubgraphSize = 14 ∧
    G.largestInducedForestSize = 9 ∧ G.pathCoverNumber = 4 ∧ G.IsBipartite)

theorem Candidate.reduced (h : Candidate G) : Reduced G := by
  have hm := h.1.1
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hm.1.2.1
  have hl : LocalBad G := ⟨hm.1,fun _ hh _ hs => hm.smaller hh hs⟩
  have h₁ := hl.nine
  have h₂ := hl.five_gap
  have h₃ := h.2.1
  have h₄ := Flow.b_le G
  have h₅ := hm.1.bounds_thirteen
  refine ⟨h,hl,hl.external,h₁,by omega,by omega,by omega,by omega,h₂,?_⟩
  intro hn
  exact ⟨by omega,by omega,by omega,Flow.full_bipartite (by omega)⟩

theorem frontier_two (n : ℕ) :
    (∀ (V : Type u) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → 1 < Fintype.card V →
      ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize) ↔
    (∀ (W : Type u) [Fintype W] [DecidableEq W] (K : SimpleGraph W),
      Fintype.card W ≤ n → ¬ Reduced K) := by
  constructor
  · intro Wbound W i d K hle hK
    have hb : Bad K := hK.2.1.1
    let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hb.2.1
    exact hb.fail (Wbound W K hle hb.1 hb.2.1)
  · intro hempty V i d nt G hle hc hnt
    by_contra hn
    obtain ⟨W,j,e,K,hsize,hK⟩ := reduction G hc hnt hn
    exact hempty W K (hsize.trans hle) hK.reduced

end Wall40R2.Block

universe u

namespace Wall40.Block

open SimpleGraph

/-- Seven unconditional sufficient conditions for Written on the Wall II, Conjecture 40
(`n ≤ 13`, `f ≤ 8`, `b ≤ 13`, `α ≤ 6`, `n ≤ f + 4`, `b ≤ f + 3`, or `f ≤ p + 3`). -/
theorem eight_full {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Nontrivial V] (hc : G.Connected)
    (h : G.largestInducedForestSize ≤ 8 ∨
      G.largestInducedBipartiteSubgraphSize ≤ 13 ∨ G.indepNum ≤ 6 ∨
      Fintype.card V ≤ 13 ∨ Fintype.card V ≤ G.largestInducedForestSize + 4 ∨
      G.largestInducedBipartiteSubgraphSize ≤ G.largestInducedForestSize + 3 ∨
      G.largestInducedForestSize ≤ G.pathCoverNumber + 3) :
    ⌈(((pathCoverNumber G : ℝ) + G.b + 1) / 2)⌉ ≤ G.largestInducedForestSize :=
  Wall40R2.Block.eight_full hc h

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
  have hnt : 1 < Fintype.card V := Fintype.one_lt_card
  obtain ⟨W, j, e, K, hsize, hK⟩ := Wall40R2.Block.reduction G hc hnt hfail
  have hr := hK.reduced
  have hleW : Fintype.card W ≤ 14 := hsize.trans hle
  have h14 := hr.2.2.2.2.2.2.2.2.2 hleW
  have hge14 := hr.2.2.2.2.2.2.1
  have hb : Wall40R2.Block.Bad K := hr.2.1.1
  exact ⟨W, j, e, K, by omega, hb.1, h14.2.2.2, h14.1, h14.2.1, h14.2.2.1, hb.fail⟩

end Wall40.Block
