/-
Copyright 2026 The Formal Conjectures Authors.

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

/-!
# Partial result only for `Arxiv.«2409.17724».forest_cut_of_edges_lt`

Research review copy. The proof was produced with an AI agent and checked using LeanDiff.
Definitions and any reproduced target statement are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
- `FormalConjectures/Arxiv/2409.17724/ForestCuts.lean`
-/

@[expose] public section


namespace Arxiv.«2409.17724»

open SimpleGraph

/-- A forest cut of `G` is a set of vertices `S` that induces a forest and whose removal
disconnects the graph. -/
def IsForestCut {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected
end Arxiv.«2409.17724»

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

open SimpleGraph Arxiv.«2409.17724»
namespace FC
variable {V : Type*} {G : SimpleGraph V}

def Core (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ G.Adj x y ∧ G.Adj x z

def Thin (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ T ⊆ S, Core G T → ∀ x, x ∉ T

theorem Thin.acyclic {S : Set V} (ht : Thin G S) : (G.induce S).IsAcyclic := by
  classical
  intro v p hp
  let T : Set V := {x | ∃ u : S, u ∈ p.support ∧ u.val = x}
  have hsub : T ⊆ S := by
    rintro _ ⟨u, _, rfl⟩
    exact u.prop
  have hcore : Core G T := by
    rintro _ ⟨u, hu, rfl⟩
    let q := p.rotate u hu
    have hc : q.IsCycle := (Walk.isCycle_rotate hu).mpr hp
    have hs : q.snd ∈ q.support := List.mem_of_mem_tail (Walk.snd_mem_tail_support hc.not_nil)
    have he : q.penultimate ∈ q.support :=
      List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hc.not_nil)
    exact ⟨q.snd.val, ⟨_, (p.mem_support_rotate_iff u hu).mp hs, rfl⟩,
      q.penultimate.val, ⟨_, (p.mem_support_rotate_iff u hu).mp he, rfl⟩,
      fun e => hc.snd_ne_penultimate (Subtype.ext e),
      q.adj_snd hc.not_nil, (q.adj_penultimate hc.not_nil).symm⟩
  exact ht T hsub hcore v.val ⟨v, p.start_mem_support, rfl⟩

def Strong (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, Thin G S → ∀ p : V → Prop,
    (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → (p x ↔ p y)) →
    ∀ x ∉ S, ∀ y ∉ S, (p x ↔ p y)

theorem strong_of_no_cut (h : ¬ ∃ S, IsForestCut G S) : Strong G := by
  intro S hs p hp x hx y hy
  have hc : (G.induce Sᶜ).Preconnected := by
    by_contra hnc
    exact h ⟨S, hs.acyclic, hnc⟩
  have aux : ∀ {a b : ↥(Sᶜ)}, (G.induce Sᶜ).Walk a b → (p a ↔ p b) := by
    intro a b q
    induction q with
    | nil => exact Iff.rfl
    | @cons u v w huv _ ih => exact (hp u u.prop v v.prop huv).trans ih
  exact aux (hc ⟨x,hx⟩ ⟨y,hy⟩).some

theorem Strong.link (h : Strong G) {v : V} (hn : ¬ G.IsUniversal v) :
    ∃ T ⊆ G.neighborSet v, Core G T ∧ T.Nonempty := by
  by_contra! hbad
  have ht : Thin G (G.neighborSet v) :=
    fun T hT hc x hx => (show T.Nonempty from ⟨x, hx⟩).ne_empty (hbad T hT hc)
  unfold IsUniversal at hn
  push Not at hn
  obtain ⟨w, hw, ha⟩ := hn
  have hstep : ∀ x ∉ G.neighborSet v, ∀ y ∉ G.neighborSet v, G.Adj x y →
      (v = x ↔ v = y) := by
    intro x hx y hy hxy
    constructor
    · rintro rfl
      exact (hy hxy).elim
    · rintro rfl
      exact (hx hxy.symm).elim
  exact hw ((h _ ht _ hstep v (G.loopless.irrefl v) w ha).mp rfl)

theorem Core.three [Finite V] {T : Set V} (h : Core G T) (hne : T.Nonempty) :
    3 ≤ T.ncard := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y, hy, z, hz, hne, h1, h2⟩ := h x hx
  have hsub : ({x, y, z} : Set V) ⊆ T := by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht; rcases ht with rfl|rfl|rfl <;> assumption
  have hh := Set.ncard_le_ncard hsub
  rwa [Set.ncard_insert_of_notMem (by simp [h1.ne, h2.ne]), Set.ncard_pair hne] at hh

theorem Core.clique [Finite V] {T : Set V} (h : Core G T) (hsize : T.ncard ≤ 3) :
    G.IsClique T := by
  intro x hx w hw hxw
  obtain ⟨y, hy, z, hz, hne, h1, h2⟩ := h x hx
  have hsub : ({x, y, z} : Set V) ⊆ T := by intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht; rcases ht with rfl|rfl|rfl <;> assumption
  have eq := Set.eq_of_subset_of_ncard_le hsub (by
    rwa [Set.ncard_insert_of_notMem (by simp [h1.ne, h2.ne]), Set.ncard_pair hne])
  rw [← eq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl
  · contradiction
  · exact h1
  · exact h2

theorem Strong.degree [Fintype V] [DecidableRel G.Adj] (h : Strong G) (v : V) :
    G.degree v = Fintype.card V - 1 ∨
    (3 ≤ G.degree v ∧ (G.degree v ≤ 3 → G.IsClique (G.neighborSet v))) := by
  by_cases hv : G.IsUniversal v
  · exact .inl ((G.degree_eq_card_sub_one v).mpr hv)
  obtain ⟨T, ht, hc, hn⟩ := h.link hv
  rw [← G.ncard_neighborSet v]
  refine .inr ⟨(hc.three hn).trans (Set.ncard_le_ncard ht), ?_⟩
  intro h3
  have he := Set.eq_of_subset_of_ncard_le ht (h3.trans (hc.three hn))
  rw [← he] at h3 ⊢
  exact hc.clique h3

theorem Thin.image_induce {U : Set V} {S : Set U} (h : Thin (G.induce U) S) :
    Thin G (Subtype.val '' S) := by
  intro T ht hc x hx
  have hu : T ⊆ U := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := ht ha
    exact b.prop
  let T' := {a : U | a.val ∈ T}
  have hs : T' ⊆ S := by
    intro a ha
    obtain ⟨b,hb,e⟩ := ht ha
    exact (Subtype.ext e : b = a) ▸ hb
  have hc' : Core (G.induce U) T' := by
    intro a ha
    obtain ⟨b,hb,c,hc,hne,h1,h2⟩ := hc a.val ha
    exact ⟨⟨b,hu hb⟩, hb, ⟨c,hu hc⟩, hc, fun e => hne (congrArg Subtype.val e), h1, h2⟩
  exact h T' hs hc' ⟨x,hu hx⟩ hx

theorem Strong.restrict (h : Strong G) (U : Set V)
    (hb : G.IsClique {x ∈ U | ∃ y ∉ U, G.Adj x y}) : Strong (G.induce U) := by
  classical
  intro S hs p hp x hx y hy
  let T : Set V := Subtype.val '' S
  let P := ∃ a : U, a ∉ S ∧ (∃ b ∉ U, G.Adj a.val b) ∧ p a
  let q (z : V) : Prop := if hz : z ∈ U then p ⟨z,hz⟩ else P
  have onU (a : U) : q a.val ↔ p a := by simp [q, a.prop]
  have outS (a : U) (ha : a.val ∉ T) : a ∉ S := fun e => ha ⟨a,e,rfl⟩
  have atBd (a : U) (ha : a.val ∉ T) (e : ∃ b ∉ U, G.Adj a.val b) : p a ↔ P := by
    refine ⟨fun pa => ⟨a, outS a ha, e, pa⟩, ?_⟩
    rintro ⟨b, hb', eb, pb⟩
    by_cases eq : a.val = b.val
    · exact (Subtype.ext eq : a = b).symm ▸ pb
    exact (hp a (outS a ha) b hb' (hb ⟨a.prop,e⟩ ⟨b.prop,eb⟩ eq)).mpr pb
  have he : ∀ a ∉ T, ∀ b ∉ T, G.Adj a b → (q a ↔ q b) := by
    intro a ha b hb' hab
    unfold q
    split <;> rename_i h1 <;> split <;> rename_i h2
    · exact hp ⟨a,h1⟩ (outS _ ha) ⟨b,h2⟩ (outS _ hb') hab
    · exact atBd ⟨a,h1⟩ ha ⟨b,h2,hab⟩
    · exact (atBd ⟨b,h2⟩ hb' ⟨a,h1,hab.symm⟩).symm
    · rfl
  have outside (a : U) (ha : a ∉ S) : a.val ∉ T := by
    rintro ⟨b,hb',e⟩
    exact ha ((Subtype.ext e : b = a) ▸ hb')
  exact (onU x).symm.trans ((h T hs.image_induce q he x (outside x hx) y (outside y hy)).trans
    (onU y))

theorem Strong.erase (h : Strong G) {v : V} (hc : G.IsClique (G.neighborSet v)) :
    Strong (G.induce {v}ᶜ) := by
  apply h.restrict
  apply Set.Pairwise.mono _ hc
  rintro x ⟨_,y,hy,hxy⟩
  simp at hy
  subst y
  exact hxy.symm

end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
variable {V : Type*} {G H : SimpleGraph V} {S : Set V}

theorem Thin.anti (hs : Thin H S) (hle : G ≤ H) : Thin G S := by
  intro T ht hc
  apply hs T ht
  intro x hx
  obtain ⟨y,hy,z,hz,he,h1,h2⟩ := hc x hx
  exact ⟨y,hy,z,hz,he,hle h1,hle h2⟩

theorem Thin.insert_leaf (hs : Thin G S) {v : V}
    (hl : ∀ x ∈ S, G.Adj v x → ∀ y ∈ S, G.Adj v y → x = y) :
    Thin G (insert v S) := by
  intro T ht hc
  have hv : v ∉ T := by
    intro h
    obtain ⟨x,hx,y,hy,he,h1,h2⟩ := hc v h
    exact he (hl x ((ht hx).resolve_left h1.ne.symm) h1 y ((ht hy).resolve_left h2.ne.symm) h2)
  apply hs T _ hc
  intro x hx
  exact (ht hx).resolve_left (by rintro rfl; contradiction)

theorem Thin.subdivide {a b v : V} (hs : Thin (G ⊔ edge a b) S)
    (hab : ¬ G.Adj a b) (hl : ∀ x ∈ S, G.Adj v x → x = a ∨ x = b) :
    Thin G (insert v S) := by
  intro T ht hc t ht'
  let U := T \ {v}
  have hu : U ⊆ S := fun _ hx => (ht hx.1).resolve_left hx.2
  have hu' (x : V) (hx : x ∈ T) (he : x ≠ v) : x ∈ U := ⟨hx,he⟩
  have hab' : v ∈ T → a ∈ U ∧ b ∈ U := by
    intro hv
    obtain ⟨x,hx,y,hy,he,h1,h2⟩ := hc v hv
    have ux := hu' x hx h1.ne.symm
    have uy := hu' y hy h2.ne.symm
    rcases hl x (hu ux) h1 with rfl|rfl <;>
      rcases hl y (hu uy) h2 with rfl|rfl <;> first | contradiction | exact ⟨ux,uy⟩ | exact ⟨uy,ux⟩
  have aux (x : V) (hx : x ∈ U) (hv : v ∈ T) (hxv : G.Adj x v) :
      ∃ y ∈ U, ¬G.Adj x y ∧ (edge a b).Adj x y := by
    obtain ⟨ha,hb⟩ := hab' hv
    have ane : a ≠ b := by
      intro e
      obtain ⟨y,hy,z,hz,he,h1,h2⟩ := hc v hv
      have h3 := hl y (hu (hu' _ hy h1.ne.symm)) h1
      have h4 := hl z (hu (hu' _ hz h2.ne.symm)) h2
      grind
    rcases hl x (hu hx) hxv.symm with rfl|rfl
    · exact ⟨b,hb,hab,(edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ane⟩⟩
    · exact ⟨a,ha,fun h => hab h.symm,(edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,ane.symm⟩⟩
  have hc' : Core (G ⊔ edge a b) U := by
    intro x hx
    obtain ⟨y,hy,z,hz,he,h1,h2⟩ := hc x hx.1
    by_cases ey : y = v
    · subst y
      obtain ⟨w,hw,hn,ha⟩ := aux x hx hy h1
      exact ⟨w,hw,z,hu' _ hz he.symm,fun e => hn (e.symm ▸ h2),.inr ha,.inl h2⟩
    by_cases ez : z = v
    · subst z
      obtain ⟨w,hw,hn,ha⟩ := aux x hx hz h2
      exact ⟨w,hw,y,hu' _ hy he,fun e => hn (e.symm ▸ h1),.inr ha,.inl h1⟩
    exact ⟨y,hu' _ hy ey,z,hu' _ hz ez,he,.inl h1,.inl h2⟩
  by_cases e : t = v
  · subst t
    exact hs U hu hc' a (hab' ht').1
  exact hs U hu hc' t (hu' _ ht' e)

def Flat (G : SimpleGraph V) (S U : Set V) (p : V → Prop) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ U → x ∉ S → y ∉ S → G.Adj x y → (p x ↔ p y)

theorem Strong.of_lift (h : Strong G) {U : Set V}
    (lift : ∀ (S : Set V), S ⊆ U → Thin H S → ∀ p, Flat H S U p →
      ∃ T q, Thin G T ∧ Flat G T Set.univ q ∧ ∀ x ∈ U, x ∉ S → x ∉ T ∧ (p x ↔ q x)) :
    Strong (H.induce U) := by
  classical
  intro S hs p hp x hx y hy
  let A : Set V := Subtype.val '' S
  let r (a : V) := ∃ h : a ∈ U, p ⟨a,h⟩
  have onU (a : U) : r a.val ↔ p a := ⟨by rintro ⟨_,h⟩; exact h, fun h => ⟨a.prop,h⟩⟩
  have out (a : U) : a.val ∉ A ↔ a ∉ S := by
    constructor
    · exact fun ha e => ha ⟨a,e,rfl⟩
    · rintro ha ⟨b,hb,e⟩
      exact ha ((Subtype.ext e : b = a) ▸ hb)
  have hf : Flat H A U r := by
    intro a b ha hb ea eb hab
    exact (onU ⟨a,ha⟩).trans ((hp _ ((out ⟨a,ha⟩).mp ea) _ ((out ⟨b,hb⟩).mp eb) hab).trans
      (onU ⟨b,hb⟩).symm)
  obtain ⟨T,q,ht,hq,ho⟩ := lift A (by rintro _ ⟨b,_,rfl⟩; exact b.prop) hs.image_induce r hf
  obtain ⟨tx,px⟩ := ho x x.prop ((out x).mpr hx)
  obtain ⟨ty,py⟩ := ho y y.prop ((out y).mpr hy)
  rw [← onU x, ← onU y, px, py]
  exact h T ht q (fun _ a _ b => hq trivial trivial a b) x tx y ty

theorem Flat.extend {U : Set V} {p : V → Prop} {v : V} (hf : Flat G S U p) (hv : v ∉ U)
    (h : ∀ x ∈ U, x ∉ S → G.Adj v x → ∀ y ∈ U, y ∉ S → G.Adj v y → (p x ↔ p y)) :
    ∃ q, Flat G S (insert v U) q ∧ ∀ x ∈ U, (p x ↔ q x) := by
  classical
  let P := ∃ x ∈ U, x ∉ S ∧ G.Adj v x ∧ p x
  let q (x : V) := if x = v then P else p x
  have oq (x : V) (hx : x ∈ U) : p x ↔ q x := by
    have : x ≠ v := by rintro rfl; contradiction
    simp [q,this]
  have bq (x : V) (hx : x ∈ U) (ex : x ∉ S) (ha : G.Adj v x) : q v ↔ q x := by
    rw [← oq x hx]
    simp only [q, if_true]
    refine ⟨?_, fun e => ⟨x,hx,ex,ha,e⟩⟩
    rintro ⟨y,hy,ey,hb,e⟩
    exact (h x hx ex ha y hy ey hb).mpr e
  refine ⟨q,?_,oq⟩
  intro x y hx hy ex ey hxy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · exact bq _ hy ey hxy
  · exact (bq _ hx ex hxy.symm).symm
  · exact (oq _ hx).symm.trans ((hf hx hy ex ey hxy).trans (oq _ hy))

theorem Flat.skip {U : Set V} {p : V → Prop} {v : V} (hf : Flat G S U p) :
    Flat G (insert v S) (insert v U) p := by
  intro x y hx hy ex ey hxy
  simp only [Set.mem_insert_iff,not_or] at *
  exact hf (hx.resolve_left ex.1) (hy.resolve_left ey.1) ex.2 ey.2 hxy

theorem Flat.anti {U : Set V} {p : V → Prop} (hf : Flat H S U p) (hle : G ≤ H) :
    Flat G S U p := fun _ _ hx hy ex ey ha => hf hx hy ex ey (hle ha)

theorem four_full [Finite V] {U : Set V} {a b c d : V}
    (h : U.ncard ≤ 4) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∀ x ∈ U, x = a ∨ x = b ∨ x = c ∨ x = d := by
  have sub : ({a,b,c,d} : Set V) ⊆ U := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rwa [Set.ncard_insert_of_notMem (by simp [ab,ac,ad]),
      Set.ncard_insert_of_notMem (by simp [bc,bd]), Set.ncard_pair cd])
  rw [← eq]
  simp

theorem Strong.diagonal [Fintype V] [DecidableRel G.Adj] (h : Strong G)
    {a b v : V} (hd : G.degree v ≤ 4) (ha : G.Adj v a) (hb : G.Adj v b)
    (ab : a ≠ b) (hn : ¬ G.Adj a b)
    (hall : ∀ x, G.Adj v x → x ≠ a → x ≠ b → G.Adj a x ∧ G.Adj b x) :
    Strong ((G ⊔ edge a b).induce {v}ᶜ) := by
  apply h.of_lift
  intro S hs ht p hf
  have hf' := hf.anti (show G ≤ G ⊔ edge a b from le_sup_left)
  have allV : insert v ({v}ᶜ : Set V) = Set.univ := by ext; simp; tauto
  by_cases ok : ∀ x ∈ ({v}ᶜ : Set V), x ∉ S → G.Adj v x →
      ∀ y ∈ ({v}ᶜ : Set V), y ∉ S → G.Adj v y → (p x ↔ p y)
  · obtain ⟨q,hq,hpq⟩ := hf'.extend (by simp : v ∉ ({v}ᶜ : Set V)) ok
    rw [allV] at hq
    exact ⟨S,q,ht.anti le_sup_left,hq,fun x hx ex => ⟨ex,hpq x hx⟩⟩
  push Not at ok
  obtain ⟨x,hx,ex,hvx,y,hy,ey,hvy,bad⟩ := ok
  have bad : ¬(p x ↔ p y) := by tauto
  have xy : x ≠ y := by rintro rfl; exact bad Iff.rfl
  have no : ¬ (G ⊔ edge a b).Adj x y := fun e => bad (hf hx hy ex ey e)
  have neq : ∀ u w, G.Adj v w → u ≠ w → ¬ (G ⊔ edge a b).Adj u w → u ≠ a ∧ u ≠ b := by
    intro u w hw he nh
    have h1 : ¬G.Adj u w := fun e => nh (.inl e)
    have h2 : ¬(edge a b).Adj u w := fun e => nh (.inr e)
    rw [edge_adj] at h2
    specialize hall w hw
    grind
  obtain ⟨xa,xb⟩ := neq x y hvy xy no
  obtain ⟨ya,yb⟩ := neq y x hvx xy.symm (fun e => no e.symm)
  rw [← G.ncard_neighborSet] at hd
  have full := four_full hd ha hb hvx hvy ab xa.symm ya.symm xb.symm yb.symm xy
  have hthin : Thin G (insert v S) := by
    apply ht.subdivide hn
    intro t et ht'
    rcases full t ht' with h|h|rfl|rfl
    · exact .inl h
    · exact .inr h
    · contradiction
    · contradiction
  have hq := hf'.skip (v := v)
  rw [allV] at hq
  exact ⟨_,_,hthin,hq,fun z ez hz => ⟨fun e => hz (e.resolve_left ez), Iff.rfl⟩⟩
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
variable {V : Type*} {G H : SimpleGraph V}

theorem chooseColor (A B X Y a b x y : Prop) (ab : A → B → (a ↔ b))
    (xy : X → Y → (x ↔ y)) (ax : A → X → Y → (a ↔ x)) (by' : B → X → Y → (b ↔ y)) :
    ∃ P : Prop, (A → (a ↔ P)) ∧ (B → (b ↔ P)) ∧
      (X → ¬(x ↔ P) → ¬Y ∧ (A ∨ B)) ∧ (Y → ¬(y ↔ P) → ¬X ∧ (A ∨ B)) := by
  by_cases ha : A
  · exact ⟨a, by grind⟩
  by_cases hb : B
  · exact ⟨b, by grind⟩
  by_cases hx : X
  · exact ⟨x, by grind⟩
  exact ⟨y, by grind⟩

theorem Strong.pair (h : Strong G) (hle : G ≤ H) {a b v w x y : V}
    (vw : v ≠ w)
    (hv : ∀ t, G.Adj v t → t = w ∨ t = a ∨ t = b ∨ t = x)
    (hw : ∀ t, G.Adj w t → t = v ∨ t = a ∨ t = b ∨ t = y)
    (ha : a ∈ ({v,w}ᶜ : Set V)) (hb : b ∈ ({v,w}ᶜ : Set V))
    (hx : x ∈ ({v,w}ᶜ : Set V)) (hy : y ∈ ({v,w}ᶜ : Set V))
    (ab : H.Adj a b) (xy : H.Adj x y)
    (ax : H.Adj a x ∨ H.Adj a y) (by' : H.Adj b x ∨ H.Adj b y) :
    Strong (H.induce {v,w}ᶜ) := by
  classical
  apply h.of_lift
  intro S hs ht p hf
  have fab : a ∉ S → b ∉ S → (p a ↔ p b) := fun e f => hf ha hb e f ab
  have fxy : x ∉ S → y ∉ S → (p x ↔ p y) := fun e f => hf hx hy e f xy
  have fax : a ∉ S → x ∉ S → y ∉ S → (p a ↔ p x) := by
    intro e f g
    rcases ax with r|r
    · exact hf ha hx e f r
    · exact (hf ha hy e g r).trans (fxy f g).symm
  have fby : b ∉ S → x ∉ S → y ∉ S → (p b ↔ p y) := by
    intro e f g
    rcases by' with r|r
    · exact (hf hb hx e f r).trans (fxy f g)
    · exact hf hb hy e g r
  obtain ⟨P,pa,pb,px,py⟩ := chooseColor _ _ _ _ _ _ _ _ fab fxy fax fby
  let M := x ∉ S ∧ ¬ (p x ↔ P)
  let N := y ∉ S ∧ ¬ (p y ↔ P)
  let T : Set V := {t | t ∈ S ∨ (t = v ∧ M) ∨ (t = w ∧ N)}
  let q (t : V) := if t = v ∨ t = w then P else p t
  have old (t : V) (e : t ∈ ({v,w}ᶜ : Set V)) : p t ↔ q t := by
    simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    simp [q,e]
  have sv : v ∉ S := fun e => hs e (by simp)
  have sw : w ∉ S := fun e => hs e (by simp)
  have ht' : Thin G T := by
    by_cases m : M
    · obtain ⟨ey,hs'⟩ := px m.1 m.2
      have n : ¬N := fun z => ey z.1
      have eq : T = insert v S := by ext; simp [T,m,n,or_comm]
      rw [eq]
      apply (ht.anti hle).insert_leaf
      intro t et ht u eu hu
      have h1 := hv t ht
      have h2 := hv u hu
      have ex := m.1
      grind
    by_cases n : N
    · obtain ⟨ex,hs'⟩ := py n.1 n.2
      have eq : T = insert w S := by ext; simp [T,m,n,or_comm]
      rw [eq]
      apply (ht.anti hle).insert_leaf
      intro t et ht u eu hu
      have h1 := hw t ht
      have h2 := hw u hu
      have ey := n.1
      grind
    have eq : T = S := by ext; simp [T,m,n]
    exact eq.symm ▸ ht.anti hle
  have out (t : V) (e : t ∉ T) : t ∉ S := fun z => e (.inl z)
  have qv : q v ↔ P := by simp [q]
  have qw : q w ↔ P := by simp [q]
  have lv (t : V) (e : t ∉ T) (d : v ∉ T) (adj : G.Adj v t) : q t ↔ P := by
    rcases hv _ adj with rfl|rfl|rfl|rfl
    · exact qw
    · exact (old _ ha).symm.trans (pa (out _ e))
    · exact (old _ hb).symm.trans (pb (out _ e))
    · refine (old _ hx).symm.trans ?_
      by_contra r
      exact d (.inr (.inl ⟨rfl,out _ e,r⟩))
  have lw (t : V) (e : t ∉ T) (d : w ∉ T) (adj : G.Adj w t) : q t ↔ P := by
    rcases hw _ adj with rfl|rfl|rfl|rfl
    · exact qv
    · exact (old _ ha).symm.trans (pa (out _ e))
    · exact (old _ hb).symm.trans (pb (out _ e))
    · refine (old _ hy).symm.trans ?_
      by_contra r
      exact d (.inr (.inr ⟨rfl,out _ e,r⟩))
  refine ⟨T,q,ht',?_,?_⟩
  · intro s t _ _ es et adj
    by_cases u : s ∈ ({v,w}ᶜ : Set V)
    · by_cases r : t ∈ ({v,w}ᶜ : Set V)
      · exact (old _ u).symm.trans ((hf u r (out _ es) (out _ et) (hle adj)).trans (old _ r))
      simp only [Set.mem_compl_iff,not_not,Set.mem_insert_iff,Set.mem_singleton_iff] at r
      rcases r with rfl|rfl
      · exact (lv _ es et adj.symm).trans qv.symm
      · exact (lw _ es et adj.symm).trans qw.symm
    simp only [Set.mem_compl_iff,not_not,Set.mem_insert_iff,Set.mem_singleton_iff] at u
    rcases u with rfl|rfl
    · exact qv.trans (lv _ et es adj).symm
    · exact qw.trans (lw _ et es adj).symm
  · intro t e d
    refine ⟨?_,old t e⟩
    rintro (r|⟨rfl,_⟩|⟨rfl,_⟩)
    · exact d r
    · exact e (by simp)
    · exact e (by simp)
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

def Irred (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {W : Type u} [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
    Fintype.card W < Fintype.card V →
    J.edgeFinset.card + 3 * Fintype.card V ≤ G.edgeFinset.card + 3 * Fintype.card W →
    Strong J → False

theorem dmono (hl : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  rw [← G.ncard_neighborSet, ← H.ncard_neighborSet]
  exact Set.ncard_le_ncard (fun _ e => hl e)

theorem plusOne [DecidableEq V] (a b : V) (ab : a ≠ b) :
    (G ⊔ edge a b).edgeFinset.card ≤ G.edgeFinset.card + 1 := by
  by_cases h : G.Adj a b
  · simp only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard, sup_edge_of_adj G h]; omega
  · exact le_of_eq (G.card_edgeFinset_sup_edge h ab)

theorem ec_eq {J K : SimpleGraph V} [Fintype J.edgeSet] [Fintype K.edgeSet] (e : J = K) :
    J.edgeFinset.card = K.edgeFinset.card := by
  subst K
  simp only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard]

theorem add_cost [DecidableEq V] {a b : V} (ab : a ≠ b) (he : H = G ⊔ edge a b) :
    H.edgeFinset.card ≤ G.edgeFinset.card + 1 :=
  (ec_eq he).trans_le (plusOne a b ab)

theorem Irred.single [DecidableEq V] (r : Irred G) {v : V}
    (he : H.edgeFinset.card + 3 ≤ G.edgeFinset.card + H.degree v)
    (hs : Strong (H.induce {v}ᶜ)) : False := by
  have hc : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique (↥({v} : Set V)) _ _]
  have hd := H.degree_lt_card_verts v
  have hm := H.degree_le_card_edgeFinset v
  apply r _ (by rw [hc]; omega) _ hs
  rw [hc, H.card_edgeFinset_induce_compl_singleton, H.card_edgeFinset_deleteIncidenceSet]
  omega

theorem Irred.double [DecidableEq V] (r : Irred G) {v w : V} (vw : v ≠ w)
    (dv : 4 ≤ G.degree v) (dw : 4 ≤ G.degree w) (hl : G ≤ H)
    (he : H.edgeFinset.card ≤ G.edgeFinset.card + 1)
    (hs : Strong (H.induce {v,w}ᶜ)) : False := by
  have hc : Fintype.card ↥({v,w}ᶜ : Set V) = Fintype.card V - 2 := by
    rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_pair vw]
  have hd := G.degree_lt_card_verts v
  have d1 := dv.trans (dmono hl v)
  have d2 : 3 ≤ (H.deleteIncidenceSet v).degree w := by
    have sub : G.neighborSet w ⊆ insert v ((H.deleteIncidenceSet v).neighborSet w) := by
      intro x hx
      by_cases hxv : x = v
      · exact .inl hxv
      exact .inr (deleteIncidenceSet_adj.mpr ⟨hl hx,vw.symm,hxv⟩)
    have h := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
    rw [ncard_neighborSet,ncard_neighborSet] at h
    omega
  have hm := H.degree_le_card_edgeFinset v
  have hm' := (H.deleteIncidenceSet v).degree_le_card_edgeFinset w
  rw [card_edgeFinset_deleteIncidenceSet] at hm'
  have su : ((H.deleteIncidenceSet v).deleteIncidenceSet w).support ⊆ ({v,w}ᶜ : Set V) := by
    intro x hx
    obtain ⟨hx',en⟩ := support_deleteIncidenceSet_subset _ w hx
    have en' := (support_deleteIncidenceSet_subset _ v hx').2
    exact fun e => e.elim en' en
  apply r _ (by rw [hc]; omega) _ hs
  rw [hc, ← ec_eq (H.induce_deleteIncidenceSet_of_notMem (by simp : v ∉ ({v,w}ᶜ : Set V))),
    ← ec_eq ((H.deleteIncidenceSet v).induce_deleteIncidenceSet_of_notMem (by simp : w ∉ ({v,w}ᶜ : Set V))),
    card_edgeFinset_induce_of_support_subset su, card_edgeFinset_deleteIncidenceSet,
    card_edgeFinset_deleteIncidenceSet]
  omega

theorem Irred.min (r : Irred G) (h : Strong G) (hn : 5 ≤ Fintype.card V) (v : V) :
    4 ≤ G.degree v := by
  classical
  by_contra! hd
  obtain ⟨hl,hc⟩ := (h.degree v).resolve_left (by omega)
  exact r.single (H := G) (v := v) (by omega) (h.erase (hc (by omega)))

theorem Irred.noDiag (r : Irred G) (h : Strong G)
    {a b v : V} (hd : G.degree v = 4) (ha : G.Adj v a) (hb : G.Adj v b)
    (ab : a ≠ b) (hn : ¬ G.Adj a b)
    (hall : ∀ x, G.Adj v x → x ≠ a → x ≠ b → G.Adj a x ∧ G.Adj b x) : False := by
  classical
  have he := add_cost (G := G) (H := G ⊔ edge a b) ab rfl
  have hd' := dmono (show G ≤ G ⊔ edge a b from le_sup_left) v
  exact r.single (H := G ⊔ edge a b) (v := v) (by omega) (h.diagonal hd.le ha hb ab hn hall)

end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem exhaust4 {v a b c d : V} (hd : G.degree v = 4)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (he : G.Adj v d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∀ x, G.Adj v x → x = a ∨ x = b ∨ x = c ∨ x = d := by
  rw [← ncard_neighborSet] at hd
  exact four_full hd.le ha hb hc he ab ac ad bc bd cd

theorem fourth {v a b c : V} (hd : G.degree v = 4) :
    ∃ d, G.Adj v d ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  by_contra! h
  have hs : G.neighborSet v ⊆ ({a,b,c} : Set V) := by
    intro d hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    specialize h d hm
    tauto
  have hc := Set.ncard_le_ncard hs
  rw [G.ncard_neighborSet] at hc
  have h1 := Set.ncard_insert_le a ({b,c} : Set V)
  have h2 := Set.ncard_insert_le b ({c} : Set V)
  rw [Set.ncard_singleton] at h2
  omega

theorem Irred.noFork (r : Irred G) (h : Strong G)
    {v w a b x : V} (hd : G.degree v = 4)
    (vw : G.Adj v w) (va : G.Adj v a) (vb : G.Adj v b) (vx : G.Adj v x)
    (wa : G.Adj w a) (wb : G.Adj w b) (ab : G.Adj a b)
    (xw : x ≠ w) (xa : G.Adj x a) (xb : G.Adj x b) : False := by
  classical
  have allN := exhaust4 hd vw va vb vx wa.ne wb.ne xw.symm ab.ne xa.ne.symm xb.ne.symm
  by_cases e : G.Adj w x
  · have hc : G.IsClique (G.neighborSet v) := by
      intro s hs t ht en
      rcases allN _ hs with rfl|rfl|rfl|rfl <;> rcases allN _ ht with rfl|rfl|rfl|rfl <;>
        first | contradiction | assumption | exact Adj.symm (by assumption)
    exact r.single (H := G) (v := v) (by omega) (h.erase hc)
  apply r.noDiag h hd vw vx xw.symm e
  intro t ht ew ex
  rcases allN _ ht with rfl|rfl|rfl|rfl
  · contradiction
  · exact ⟨wa,xa⟩
  · exact ⟨wb,xb⟩
  · contradiction

theorem Thin.two (G : SimpleGraph V) (a b : V) : Thin G {a,b} := by
  intro T ht hc x hx
  have hl := hc.three ⟨x,hx⟩
  have hu := (Set.ncard_le_ncard ht).trans (Set.ncard_insert_le ..)
  rw [Set.ncard_singleton] at hu
  omega

theorem Strong.twoBoundary (h : Strong G) (hn : 7 ≤ Fintype.card V)
    {v w a b x y : V}
    (hv : ∀ t, G.Adj v t → t = w ∨ t = a ∨ t = b ∨ t = x)
    (hw : ∀ t, G.Adj w t → t = v ∨ t = a ∨ t = b ∨ t = y)
    (ha : a ∈ ({v,w}ᶜ : Set V)) (hb : b ∈ ({v,w}ᶜ : Set V))
    (hx : x ∈ ({v,w}ᶜ : Set V)) (hy : y ∈ ({v,w}ᶜ : Set V)) :
    ¬Thin G {x,y,a,b} := by
  classical
  intro ht
  let S : Set V := {x,y,a,b}
  let P (t : V) := t = v ∨ t = w
  have step (s : V) (ps : P s) (t : V) (et : t ∉ S) (adj : G.Adj s t) : P t := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at et
    rcases ps with rfl|rfl
    · have := hv t adj
      unfold P
      tauto
    · have := hw t adj
      unfold P
      tauto
  have flat : ∀ s ∉ S, ∀ t ∉ S, G.Adj s t → (P s ↔ P t) :=
    fun s es t et hst => ⟨fun p => step s p t et hst, fun p => step t p s es hst.symm⟩
  have ev : v ∉ S := by
    simp only [S,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at *
    grind
  have sub : Set.univ ⊆ insert v (insert w S) := by
    intro t _
    by_cases e : t ∈ S
    · exact .inr (.inr e)
    exact ((h S ht P flat v ev t e).mp (.inl rfl)).imp_right Or.inl
  have le := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at le
  have l1 := Set.ncard_insert_le w S
  have l2 : S.ncard ≤ 4 := by
    have e := Set.ncard_insert_le x ({y,a,b} : Set V)
    have f := Set.ncard_insert_le y ({a,b} : Set V)
    have g := Set.ncard_insert_le a ({b} : Set V)
    rw [Set.ncard_singleton] at g
    unfold S
    omega
  omega

theorem Irred.noPair (r : Irred G) (h : Strong G) (hn : 7 ≤ Fintype.card V)
    {v w a b : V} (dv : G.degree v = 4) (dw : G.degree w = 4)
    (vw : G.Adj v w) (va : G.Adj v a) (vb : G.Adj v b)
    (wa : G.Adj w a) (wb : G.Adj w b) (ab : G.Adj a b) : False := by
  classical
  obtain ⟨x,vx,xw,xa,xb⟩ := fourth (a := w) (b := a) (c := b) dv
  obtain ⟨y,wy,yv,ya,yb⟩ := fourth (a := v) (b := a) (c := b) dw
  have hv := exhaust4 dv vw va vb vx wa.ne wb.ne xw.symm ab.ne xa.symm xb.symm
  have hw := exhaust4 dw vw.symm wa wb wy va.ne vb.ne yv.symm ab.ne ya.symm yb.symm
  have ha : a ∈ ({v,w}ᶜ : Set V) := by simp [va.ne.symm,wa.ne.symm]
  have hb : b ∈ ({v,w}ᶜ : Set V) := by simp [vb.ne.symm,wb.ne.symm]
  have hx : x ∈ ({v,w}ᶜ : Set V) := by simp [vx.ne.symm,xw]
  have hy : y ∈ ({v,w}ᶜ : Set V) := by simp [wy.ne.symm,yv]
  have bd := h.twoBoundary hn hv hw ha hb hx hy
  have fx := r.noFork h dv vw va vb vx wa wb ab xw
  have fy := r.noFork h dw vw.symm wa wb wy va vb ab yv
  have first : Thin G {y,a,b} := by
    apply (Thin.two G a b).insert_leaf
    intro s es hs t et ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    grind
  have xy : G.Adj x y := by
    by_contra ne
    apply bd
    apply first.insert_leaf
    intro s es hs t et ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    grind
  have either : (G.Adj a x ∨ G.Adj a y) ∨ (G.Adj b x ∨ G.Adj b y) := by
    by_contra! no
    apply bd
    apply first.insert_leaf
    intro s es hs t et ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    have h1 := hs.symm
    have h2 := ht.symm
    grind
  rcases either with e|e
  · let H := G ⊔ edge b x
    have ge : G ≤ H := le_sup_left
    have bx : H.Adj b x := .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,xb.symm⟩)
    exact r.double vw.ne dv.ge dw.ge ge (add_cost xb.symm rfl)
      (h.pair ge vw.ne hv hw ha hb hx hy (ge ab) (ge xy) (e.imp (ge ·) (ge ·)) (.inl bx))
  · let H := G ⊔ edge a x
    have ge : G ≤ H := le_sup_left
    have ax : H.Adj a x := .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,xa.symm⟩)
    exact r.double vw.ne dv.ge dw.ge ge (add_cost xa.symm rfl)
      (h.pair ge vw.ne hv hw ha hb hx hy (ge ab) (ge xy) (.inl ax) (e.imp (ge ·) (ge ·)))

theorem Irred.triangle (r : Irred G) (h : Strong G) (hn : 7 ≤ Fintype.card V)
    {v : V} (dv : G.degree v = 4) :
    ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      5 ≤ G.degree a ∧ 5 ≤ G.degree b ∧ 5 ≤ G.degree c := by
  have nu := (G.degree_lt_card_sub_one v).mp (by omega)
  obtain ⟨T,ht,hc,a,ha⟩ := h.link nu
  obtain ⟨b,hb,c,hc',bc,ab,ac⟩ := hc a ha
  have va : G.Adj v a := ht ha
  have vb : G.Adj v b := ht hb
  have vc : G.Adj v c := ht hc'
  have e : G.Adj b c := by
    by_contra ne
    obtain ⟨d,vd,da,db,dc⟩ := fourth (a := a) (b := b) (c := c) dv
    have allN := exhaust4 dv va vb vc vd ab.ne ac.ne da.symm bc db.symm dc.symm
    have aux (z : V) (hz : z ∈ T) (nb : ¬G.Adj z b) (nc : ¬G.Adj z c) : G.Adj z d := by
      obtain ⟨s,hs,t,ht',en,es,et⟩ := hc z hz
      have fs := allN s (ht hs)
      have ft := allN t (ht ht')
      grind
    have bd := aux b hb (G.loopless.irrefl _) ne
    have cd := aux c hc' (fun e => ne e.symm) (G.loopless.irrefl _)
    apply r.noDiag h dv vb vc bc ne
    intro t et tb tc
    rcases allN _ et with rfl|rfl|rfl|rfl
    · exact ⟨ab.symm,ac.symm⟩
    · contradiction
    · contradiction
    · exact ⟨bd,cd⟩
  have minD := r.min h (by omega)
  refine ⟨a,b,c,va,vb,vc,ab,ac,e,?_,?_,?_⟩
  · by_contra! lt
    exact r.noPair h hn dv (le_antisymm (by omega) (minD a)) va vb vc ab ac e
  · by_contra! lt
    exact r.noPair h hn dv (le_antisymm (by omega) (minD b)) vb va vc ab.symm e ac
  · by_contra! lt
    exact r.noPair h hn dv (le_antisymm (by omega) (minD c)) vc va vb ac.symm e.symm ab

end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure Base (G : SimpleGraph V) [DecidableRel G.Adj] (x a b c : V) : Prop where
  low : G.degree x = 4
  da : 5 ≤ G.degree a
  db : 5 ≤ G.degree b
  dc : 5 ≤ G.degree c
  xa : G.Adj x a
  xb : G.Adj x b
  xc : G.Adj x c
  ab : G.Adj a b
  ac : G.Adj a c
  bc : G.Adj b c

variable {x y a b c d : V}

theorem Base.sw (p : Base G x a b c) : Base G x b a c :=
  ⟨p.low,p.db,p.da,p.dc,p.xb,p.xa,p.xc,p.ab.symm,p.bc,p.ac⟩
theorem Base.flip (p : Base G x a b c) : Base G x a c b :=
  ⟨p.low,p.da,p.dc,p.db,p.xa,p.xc,p.xb,p.ac,p.ab,p.bc.symm⟩
theorem Base.rot (p : Base G x a b c) : Base G x b c a := p.sw.flip

theorem Base.noMore (p : Base G x a b c) (r : Irred G) (h : Strong G)
    (hd : G.Adj x d) (da : G.Adj d a) (db : G.Adj d b) : d = c := by
  by_contra neq
  exact r.noFork h p.low p.xc p.xa p.xb hd p.ac.symm p.bc.symm p.ab neq da db

theorem Base.nonadj (p : Base G x a b c) (q : Base G y a b c)
    (r : Irred G) (h : Strong G) : ¬G.Adj x y := by
  intro adj
  exact q.xc.ne (p.noMore r h adj q.xa q.xb)

theorem Base.single (p : Base G x a b c) {u v : V} (hu : G.Adj x u) (hv : G.Adj x v)
    (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) :
    u = v := by
  have f := exhaust4 p.low p.xa p.xb p.xc hu p.ab.ne p.ac.ne ua.symm p.bc.ne ub.symm uc.symm
  exact ((f _ hv).resolve_left va |>.resolve_left vb |>.resolve_left vc).symm

theorem Strong.smallBoundary (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (A S : Set V) (ha : A.Nonempty) (ht : Thin G S) (dis : ∀ v ∈ A, v ∉ S)
    (size : (A ∪ S).ncard ≤ 7)
    (step : ∀ v ∈ A, ∀ w, G.Adj v w → w ∈ A ∪ S) : False := by
  obtain ⟨v,hv⟩ := ha
  have flat : ∀ s ∉ S, ∀ t ∉ S, G.Adj s t → (s ∈ A ↔ t ∈ A) :=
    fun s es t et adj => ⟨fun e => (step s e t adj).resolve_right et,
      fun e => (step t e s adj.symm).resolve_right es⟩
  have sub : Set.univ ⊆ A ∪ S := by
    intro z _
    by_cases e : z ∈ S
    · exact .inr e
    exact .inl ((h _ ht (· ∈ A) flat v (dis _ hv) z e).mp hv)
  have hc := (Set.ncard_le_ncard sub).trans size
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hc
  omega

theorem extra5 {v u : V} (dv : G.degree v = 5)
    (vu : G.Adj v u) (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ z, G.Adj v z ∧ z ≠ u ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧
      ∀ t, G.Adj v t → t = u ∨ t = a ∨ t = b ∨ t = c ∨ t = z := by
  classical
  let L : Finset V := {u,a,b,c}
  have sub : L ⊆ G.neighborFinset v := by
    intro t e
    rw [mem_neighborFinset]
    simp only [L,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  have le : L.card = 4 := by simp [L,ua,ub,uc,ab,ac,bc]
  have card : (G.neighborFinset v \ L).card = 1 := by rw [card_sdiff_of_subset sub, le, card_neighborFinset_eq_degree,dv]
  obtain ⟨z,ez⟩ := card_eq_one.mp card
  have m : z ∈ G.neighborFinset v \ L := by rw [ez]; simp
  simp only [L,mem_sdiff,mem_neighborFinset,mem_insert,mem_singleton,not_or] at m
  refine ⟨z,m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2,?_⟩
  intro t e
  by_cases he : t ∈ L
  · simp only [L,mem_insert,mem_singleton] at he
    tauto
  have hm : t ∈ G.neighborFinset v \ L := mem_sdiff.mpr ⟨by simpa using e,he⟩
  rw [ez,mem_singleton] at hm
  tauto

structure Port (G : SimpleGraph V) (a b c x y u : V) : Prop where
  e : G.Adj a u
  nb : u ≠ b
  nc : u ≠ c
  nx : u ≠ x
  ny : u ≠ y
  only : ∀ t, G.Adj a t → t = b ∨ t = c ∨ t = x ∨ t = y ∨ t = u

theorem Base.port (p : Base G x a b c) (q : Base G y a b c) (xy : x ≠ y)
    (d : G.degree a = 5) : ∃ u, Port G a b c x y u := by
  obtain ⟨u,e,nb,nc,nx,ny,f⟩ := extra5 d p.ab p.ac p.xa.symm q.xa.symm
    p.bc.ne p.xb.ne.symm q.xb.ne.symm p.xc.ne.symm q.xc.ne.symm xy
  exact ⟨u,e,nb,nc,nx,ny,f⟩

theorem Port.conflict {u v : V} (p : Base G x a b c) (q : Base G y a b c)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (hb : Port G b c a x y u) (hc : Port G c a b x y v) :
    G.Adj a u ∨ G.Adj a v ∨ G.Adj x u ∨ G.Adj x v := by
  by_contra! no
  obtain ⟨n1,n2,n3,n4⟩ := no
  have ny : Thin G {y,u,v} := by
    apply (Thin.two G u v).insert_leaf
    intro s es ys t et yt
    have eq := q.single (u := u) (v := v)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    have f : G.Adj y u → G.Adj y v → u = v :=
      fun i j => eq i j hb.nc hb.e.ne.symm hb.nb hc.nb hc.nc hc.e.ne.symm
    grind
  have na : Thin G {a,y,u,v} := by
    apply ny.insert_leaf
    intro s es e t et f
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    grind
  have nx : Thin G {x,a,y,u,v} := by
    apply na.insert_leaf
    intro s es e t et f
    have ne := p.nonadj q r h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    grind
  apply h.smallBoundary hn {b,c} _ ⟨b,by simp⟩ nx
  · intro z ez
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ez ⊢
    have := p.xb.ne
    have := p.xc.ne
    have := q.xb.ne
    have := q.xc.ne
    have := p.ab.ne
    have := p.ac.ne
    have := hb.nb
    have := hc.nc
    have := hb.e.ne
    have := hc.e.ne
    grind
  · grw [Set.ncard_union_le]
    repeat grw [Set.ncard_insert_le]
    simp
  · intro z ez t e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez ⊢
    rcases ez with rfl|rfl
    · have := hb.only _ e
      tauto
    · have := hc.only _ e
      tauto

theorem Port.same {u : V} (p : Base G x a b c) (q : Base G y a b c)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (ha : Port G a b c x y u) (hb : Port G b c a x y u) (hc : Port G c a b x y u) :
    False := by
  have nt : Thin G {x,y,u} := by
    apply (Thin.two G y u).insert_leaf
    intro s es e t et f
    have ne := p.nonadj q r h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    grind
  apply h.smallBoundary hn {a,b,c} _ ⟨a,by simp⟩ nt
  · intro z ez
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ez ⊢
    have := p.xa.ne
    have := p.xb.ne
    have := p.xc.ne
    have := q.xa.ne
    have := q.xb.ne
    have := q.xc.ne
    have := ha.e.ne
    have := hb.e.ne
    have := hc.e.ne
    grind
  · grw [Set.ncard_union_le]
    repeat grw [Set.ncard_insert_le]
    simp
  · intro z ez t e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez ⊢
    rcases ez with rfl|rfl|rfl
    · have := ha.only _ e
      tauto
    · have := hb.only _ e
      tauto
    · have := hc.only _ e
      tauto

theorem Port.forced {u v w : V} (p : Base G x a b c) (q : Base G y a b c)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (ha : Port G a b c x y u) (hb : Port G b c a x y v) (hc : Port G c a b x y w) :
    (u = v ∨ u = w) ∨ G.Adj x v ∨ G.Adj x w := by
  rcases Port.conflict p q r h hn hb hc with e|e|e
  · have eq := ha.only _ e
    have := hb.nb
    have := hb.nx
    have := hb.ny
    have := hb.e.ne
    grind
  · have eq := ha.only _ e
    have := hc.nc
    have := hc.nx
    have := hc.ny
    have := hc.e.ne
    grind
  · exact .inr e

theorem Port.avoid {u v w : V} (p : Base G x a b c) (q : Base G y a b c)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (ha : Port G a b c x y u) (hb : Port G b c a x y v) (hc : Port G c a b x y w) :
    ¬ G.Adj x u := by
  intro e
  have ne1 : u ≠ v := by
    rintro rfl
    exact ha.nc (p.noMore r h e ha.e.symm hb.e.symm)
  have ne2 : u ≠ w := by
    rintro rfl
    exact ha.nb (p.flip.noMore r h e ha.e.symm hc.e.symm)
  rcases Port.forced p q r h hn ha hb hc with (e'|e')|e'|e'
  · contradiction
  · contradiction
  · exact ne1 (p.single e e' ha.e.ne.symm ha.nb ha.nc hb.nc hb.e.ne.symm hb.nb)
  · exact ne2 (p.single e e' ha.e.ne.symm ha.nb ha.nc hc.nb hc.nc hc.e.ne.symm)

theorem Base.noDouble (p : Base G x a b c) (q : Base G y a b c) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 5) : False := by
  obtain ⟨u,ha⟩ := p.port q xy da
  obtain ⟨v,hb⟩ := p.rot.port q.rot xy db
  obtain ⟨w,hc⟩ := p.rot.rot.port q.rot.rot xy dc
  have f1 := Port.forced p q r h hn ha hb hc
  have f2 := Port.forced p.rot q.rot r h hn hb hc ha
  have f3 := Port.forced p.rot.rot q.rot.rot r h hn hc ha hb
  have g1 := Port.avoid p q r h hn ha hb hc
  have g2 := Port.avoid p.rot q.rot r h hn hb hc ha
  have g3 := Port.avoid p.rot.rot q.rot.rot r h hn hc ha hb
  have eq : u = v ∧ v = w := by grind
  obtain ⟨rfl,rfl⟩ := eq
  exact Port.same p q r h hn ha hb hc

theorem Base.three (p : Base G x a b c) (q : Base G y a b c) (s : Base G d a b c)
    (xy : x ≠ y) (dx : d ≠ x) (dy : d ≠ y) (r : Irred G) (h : Strong G)
    (hn : 8 ≤ Fintype.card V) (da : G.degree a = 5) (db : G.degree b = 5) : False := by
  obtain ⟨u,ha⟩ := p.port q xy da
  obtain ⟨v,hb⟩ := p.rot.port q.rot xy db
  have e1 := ha.only d s.xa.symm
  have e2 := hb.only d s.xb.symm
  have := s.xa.ne
  have := s.xb.ne
  have := s.xc.ne
  have eu : d = u := by grind
  have ev : d = v := by grind
  subst u v
  have ht : Thin G {x,y,d,c} := by
    have hy : Thin G {y,d,c} := by
      apply (Thin.two G d c).insert_leaf
      intro i ei f j ej g
      have ne := q.nonadj s r h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ei ej
      grind
    apply hy.insert_leaf
    intro i ei f j ej g
    have ne := p.nonadj s r h
    have ne' := p.nonadj q r h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ei ej
    grind
  apply h.smallBoundary hn {a,b} _ ⟨a,by simp⟩ ht
  · intro z ez
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ez ⊢
    have := p.xa.ne
    have := p.xb.ne
    have := q.xa.ne
    have := q.xb.ne
    have := p.ac.ne
    have := p.bc.ne
    grind
  · grw [Set.ncard_union_le]
    repeat grw [Set.ncard_insert_le]
    simp
  · intro z ez t e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez ⊢
    rcases ez with rfl|rfl
    · have := ha.only _ e
      tauto
    · have := hb.only _ e
      tauto
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e : V}

def Hit (G : SimpleGraph V) [DecidableRel G.Adj] (x a : V) : Prop := ∃ b c, Base G x a b c
def Share (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop :=
  G.degree a = 5 ∧ G.degree b = 5 ∧ ∃ x c, Base G x a b c ∧ ∀ y, Hit G y b → y = x

theorem Base.five (p : Base G x a b c) (da : G.degree a = 5)
    (xy : x ≠ y) (dy : G.degree y = 4) (ya : G.Adj y a) :
    ∃ t, G.Adj a t ∧ ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = x ∨ z = y ∨ z = t := by
  have db := p.db
  have dc := p.dc
  obtain ⟨t,et,_,_,_,_,f⟩ := extra5 da p.ab p.ac p.xa.symm ya.symm p.bc.ne
    p.xb.ne.symm (by grind) p.xc.ne.symm (by grind) xy
  exact ⟨t,et,f⟩

theorem Base.overlap (p : Base G x a b c) (q : Base G y a d e) (da : G.degree a = 5)
    (xy : x ≠ y) : d = b ∨ d = c ∨ e = b ∨ e = c := by
  obtain ⟨t,_,f⟩ := p.five da xy q.low q.xa
  have hd := f _ q.ab
  have he := f _ q.ac
  have := q.bc.ne
  have := q.db
  have := q.dc
  have := p.low
  have := q.low
  grind

theorem Base.limited (p : Base G x a b c) (q : Base G y a b d)
    (da : G.degree a = 5) (xy : x ≠ y) (cd : c ≠ d)
    {z : V} (dz : G.degree z = 4) (za : G.Adj z a) : z = x ∨ z = y := by
  obtain ⟨t,_,f⟩ := p.five da xy q.low q.xa
  have hd := f _ q.ac
  have hz := f _ za.symm
  have := q.bc.ne
  have := p.db
  have := p.dc
  have := q.dc
  have := p.low
  have := q.low
  grind

theorem Base.share (p : Base G x a b c) (q : Base G y a b d)
    (r : Irred G) (h : Strong G)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 5)
    (xy : x ≠ y) (cd : c ≠ d) : Share G a c := by
  refine ⟨da,dc,x,b,p.flip,?_⟩
  rintro z ⟨m,n,g⟩
  by_contra zx
  have ov := p.rot.rot.overlap g dc (Ne.symm zx)
  have ze : z = x ∨ z = y := by
    rcases ov with rfl|rfl|rfl|rfl
    · exact p.limited q da xy cd g.low g.xb
    · exact p.sw.limited q.sw db xy cd g.low g.xb
    · exact p.limited q da xy cd g.low g.xc
    · exact p.sw.limited q.sw db xy cd g.low g.xc
  obtain rfl := ze.resolve_left zx
  exact cd (q.noMore r h g.xa p.ac.symm p.bc.symm)

theorem Base.splitAux (p : Base G x a b c) (q : Base G y a b d) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V) (da : G.degree a = 5)
    (no : ∀ t, G.Adj a t → G.degree t < 6) :
    ∃ i j, i ≠ j ∧ Share G a i ∧ Share G a j := by
  have db : G.degree b = 5 := by have := no _ p.ab; have := p.db; omega
  have dc : G.degree c = 5 := by have := no _ p.ac; have := p.dc; omega
  have dd : G.degree d = 5 := by have := no _ q.ac; have := q.dc; omega
  have cd : c ≠ d := by
    rintro rfl
    exact p.noDouble q xy r h hn da db dc
  exact ⟨c,d,cd,p.share q r h da db dc xy cd,q.share p r h da db dd xy.symm cd.symm⟩

theorem Base.split (p : Base G x a b c) (q : Base G y a d e) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V) (da : G.degree a = 5)
    (no : ∀ t, G.Adj a t → G.degree t < 6) :
    ∃ i j, i ≠ j ∧ Share G a i ∧ Share G a j := by
  rcases p.overlap q da xy with rfl|rfl|rfl|rfl
  · exact p.splitAux q xy r h hn da no
  · exact p.flip.splitAux q xy r h hn da no
  · exact p.splitAux q.flip xy r h hn da no
  · exact p.flip.splitAux q.flip xy r h hn da no

theorem Base.align (p : Base G x a b c) (q : Base G y a d e) (da : G.degree a = 5)
    {z : V} (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (dz : G.degree z = 4) (za : G.Adj z a) :
    Base G y a b c := by
  obtain ⟨t,_,f⟩ := p.five da xy q.low q.xa
  have ft := f _ za.symm
  have fd := f _ q.ab
  have fe := f _ q.ac
  have := p.db
  have := p.dc
  have := p.low
  have := q.db
  have := q.dc
  have := q.low
  have := q.bc.ne
  have or : (d = b ∧ e = c) ∨ (d = c ∧ e = b) := by grind
  rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q
  · exact q.flip
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e : V}

def Fund (G : SimpleGraph V) [DecidableRel G.Adj] (x a : V) : Prop :=
  Hit G x a ∨ (G.degree x = 5 ∧ 6 ≤ G.degree a ∧ G.Adj x a)

theorem Fund.adj (m : Fund G x a) : G.Adj x a := by
  rcases m with ⟨b,c,p⟩|e
  · exact p.xa
  · exact e.2.2

theorem Base.partner (p : Base G x a b c) (q : Base G x a d e)
    (r : Irred G) (h : Strong G) : d = b ∨ d = c := by
  by_cases hd : d = b
  · exact .inl hd
  by_cases he : e = b
  · subst e
    exact .inr (p.noMore r h q.xb q.ab.symm q.bc)
  by_cases hf : e = c
  · subst e
    exact .inl (p.flip.noMore r h q.xb q.ab.symm q.bc)
  by_contra! no
  exact q.bc.ne (p.single q.xb q.xc q.ab.ne.symm hd no.2 q.ac.ne.symm he hf)

theorem Base.heavy (p : Base G x a b c) (q : Base G y a d e)
    {z i j : V} (s : Base G z a i j) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V) (da : G.degree a = 5) :
    6 ≤ G.degree b ∧ 6 ≤ G.degree c := by
  have q' := p.align q da xy xz.symm yz.symm s.low s.xa
  have s' := p.align s da xz xy.symm yz q.low q.xa
  constructor
  · by_contra! le
    have := p.db
    exact p.three q' s' xy xz.symm yz.symm r h hn da (by omega)
  · by_contra! le
    have := p.dc
    exact p.flip.three q'.flip s'.flip xy xz.symm yz.symm r h hn da (by omega)

theorem share_in [DecidableRel (Fund G)] [DecidableRel (Share G)] (r : Irred G)
    (h : Strong G) (v : V) (n : (univ.bipartiteBelow (Share G) v).Nonempty) :
    G.degree v = 5 ∧ (univ.bipartiteBelow (Fund G) v).card ≤ 1 ∧
      (univ.bipartiteBelow (Share G) v).card ≤ 2 := by
  classical
  obtain ⟨w,hw⟩ := n
  obtain ⟨_,_,dv,x,c,p,hu⟩ := (mem_bipartiteBelow _).mp hw
  refine ⟨dv,?_,?_⟩
  · have aux (y : V) (hy : y ∈ univ.bipartiteBelow (Fund G) v) : y = x :=
      hu y (((mem_bipartiteBelow _).mp hy).2.resolve_right (by omega))
    exact card_le_one.mpr (fun y hy z hz => (aux y hy).trans (aux z hz).symm)
  · have sub : univ.bipartiteBelow (Share G) v ⊆ ({w,c} : Finset V) := by
      intro a ha
      obtain ⟨_,_,_,y,b,q,_⟩ := (mem_bipartiteBelow _).mp ha
      have e := hu y ⟨a,b,q.sw⟩
      subst y
      simpa using p.sw.partner q.sw r h
    exact (card_le_card sub).trans (by simp [p.ac.ne])

end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e : V}

theorem Base.saturated (p : Base G x a b c) (q : Base G y a b d)
    (da : G.degree a = 5) (xy : x ≠ y) (cd : c ≠ d) :
    ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = x ∨ z = y ∨ z = d := by
  obtain ⟨t,_,f⟩ := p.five da xy q.low q.xa
  have eq := f d q.ac
  have := q.bc.ne
  have := q.dc
  have := p.low
  have := q.low
  have e : t = d := by grind
  rwa [e] at f

theorem Base.noDiamond (p : Base G x a b c) (q : Base G y a b d)
    (xy : x ≠ y) (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (da : G.degree a = 5) (db : G.degree b = 5) : c = d := by
  by_contra cd
  have xd : ¬G.Adj x d := fun e => cd (p.noMore r h e q.ac.symm q.bc.symm).symm
  have yc : ¬G.Adj y c := fun e => cd (q.noMore r h e p.ac.symm p.bc.symm)
  have nxy : ¬G.Adj x y := by
    intro e
    have eq := p.noMore r h e q.xa q.xb
    have := p.dc
    have := q.low
    grind
  have ht : Thin G {x,y,c,d} := by
    have hy : Thin G {y,c,d} := by
      apply (Thin.two G c d).insert_leaf
      intro s es adj t et adj'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at es et
      grind
    apply hy.insert_leaf
    intro s es adj t et adj'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at es et
    grind
  apply h.smallBoundary hn {a,b} _ ⟨a,by simp⟩ ht
  · intro z ez
    have := p.xa.ne
    have := p.xb.ne
    have := q.xa.ne
    have := q.xb.ne
    have := p.ac.ne
    have := p.bc.ne
    have := q.ac.ne
    have := q.bc.ne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ez ⊢
    grind
  · grw [Set.ncard_union_le]
    repeat grw [Set.ncard_insert_le]
    simp
  · intro z ez t e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez ⊢
    rcases ez with rfl|rfl
    · have := p.saturated q da xy cd _ e
      tauto
    · have := p.sw.saturated q.sw db xy cd _ e
      tauto

def Due (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop :=
  G.degree a = 5 ∧ 6 ≤ G.degree b ∧
  ∃ x y c d, x ≠ y ∧ Base G x a b c ∧ Base G y a b d

def Pay (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop :=
  Hit G a b ∨ Due G a b

theorem Base.dueAux (p : Base G x a b c) (q : Base G y a b d)
    (xy : x ≠ y) (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (da : G.degree a = 5) : ∃ w, Due G a w := by
  by_cases hb : 6 ≤ G.degree b
  · exact ⟨b,da,hb,x,y,c,d,xy,p,q⟩
  have db : G.degree b = 5 := by have := p.db; omega
  obtain rfl := p.noDiamond q xy r h hn da db
  have dc : 6 ≤ G.degree c := by
    by_contra! lt
    have := p.dc
    exact p.noDouble q xy r h hn da db (by omega)
  exact ⟨c,da,dc,x,y,b,b,xy,p.flip,q.flip⟩

theorem Base.due (p : Base G x a b c) (q : Base G y a d e)
    (xy : x ≠ y) (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (da : G.degree a = 5) : ∃ w, Due G a w := by
  rcases p.overlap q da xy with rfl|rfl|rfl|rfl
  · exact p.dueAux q xy r h hn da
  · exact p.flip.dueAux q xy r h hn da
  · exact p.dueAux q.flip xy r h hn da
  · exact p.flip.dueAux q.flip xy r h hn da

theorem Pay.adj (p : Pay G x a) : G.Adj x a := by
  rcases p with ⟨_,_,m⟩|⟨_,_,_,_,_,_,_,m,_⟩
  · exact m.xa
  · exact m.ab

theorem Pay.le (p : Pay G x a) : G.degree x ≤ 5 ∧ 5 ≤ G.degree a := by
  rcases p with ⟨_,_,m⟩|⟨d,e,_⟩
  · exact ⟨by have := m.low; omega,m.da⟩
  · omega

end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Transfer (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Prop :=
  G.Adj v w ∧ ((G.degree v = 4 ∧ 5 ≤ G.degree w ∧
    ∃ a b, G.Adj w a ∧ G.Adj w b ∧ G.Adj a b ∧ G.Adj v a ∧ G.Adj v b ∧
      5 ≤ G.degree a ∧ 5 ≤ G.degree b) ∨ (G.degree v = 5 ∧ 6 ≤ G.degree w))

theorem Irred.lows (r : Irred G) (h : Strong G) (hn : 7 ≤ Fintype.card V)
    {S : Set V} (hs : ∀ t ∈ S, G.degree t = 4) : Thin G S := by
  intro T ht hc v hv
  have dv := hs v (ht hv)
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc,da,db,dc⟩ := r.triangle h hn dv
  obtain ⟨x,hx,y,hy,e,vx,vy⟩ := hc v hv
  have dx := hs x (ht hx)
  have dy := hs y (ht hy)
  have all := exhaust4 dv va vb vc vx ab.ne ac.ne (by grind) bc.ne (by grind) (by grind)
  rcases all y vy with rfl|rfl|rfl|rfl <;> first | contradiction | omega

theorem Irred.highExit (r : Irred G) (h : Strong G) (hn : 7 ≤ Fintype.card V)
    {v : V} (dv : G.degree v = 5) (L : Finset V) (dl : L.card = 3)
    (hl : ∀ x ∈ L, Transfer G x v) :
    ∃ w, G.Adj v w ∧ 6 ≤ G.degree w := by
  classical
  have info (x : V) (hx : x ∈ L) :
      G.Adj v x ∧ G.degree x = 4 ∧
      ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj x a ∧ G.Adj x b ∧
        5 ≤ G.degree a ∧ 5 ≤ G.degree b := by
    obtain ⟨e,f⟩ := hl x hx
    obtain ⟨dx,_,w⟩ := f.resolve_right (by omega)
    exact ⟨e.symm,dx,w⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨_,_,a,b,va,vb,ab,_,_,da,db⟩ := info x hx
  by_contra! nh
  have eq5a : G.degree a = 5 := by have := nh _ va; omega
  have eq5b : G.degree b = 5 := by have := nh _ vb; omega
  have out (z : V) (dz : G.degree z = 5) : z ∉ L := by
    intro ez
    have := (info z ez).2.1
    omega
  have full (s t u : V) (ds : G.degree s = 5) (dt : G.degree t = 5) (du : G.degree u = 5)
      (st : G.Adj s t) (su : G.Adj s u) (tu : G.Adj t u)
      (all : ∀ z ∈ L, G.Adj s z) (z : V) (adj : G.Adj s z) :
      z = t ∨ z = u ∨ z ∈ L := by
    have sub : insert t (insert u L) ⊆ G.neighborFinset s := by
      intro i hi
      rw [mem_neighborFinset]
      simp only [mem_insert] at hi
      rcases hi with rfl|rfl|hi
      · exact st
      · exact su
      · exact all _ hi
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [card_neighborFinset_eq_degree, ds,card_insert_of_notMem (by simp [tu.ne,out _ dt]),
          card_insert_of_notMem (out _ du),dl])
    have ez := (G.mem_neighborFinset s z).mpr adj
    rw [← eq,mem_insert,mem_insert] at ez
    exact ez
  have fv := full v a b dv eq5a eq5b va vb ab (fun t e => (info t e).1)
  have both (t : V) (et : t ∈ L) : G.Adj a t ∧ G.Adj b t := by
    obtain ⟨_,_,c,d,vc,vd,cd,tc,td,dc,dd⟩ := info t et
    have aux (z : V) (e : G.Adj v z) (dz : 5 ≤ G.degree z) : z = a ∨ z = b := by
      rcases fv z e with ze|ze|ze
      · exact .inl ze
      · exact .inr ze
      · have := (info z ze).2.1
        omega
    have e := cd.ne
    rcases aux c vc dc with rfl|rfl <;> rcases aux d vd dd with rfl|rfl <;>
      first | contradiction | exact ⟨tc.symm,td.symm⟩ | exact ⟨td.symm,tc.symm⟩
  have fa := full a v b eq5a dv eq5b va.symm ab vb (fun t e => (both t e).1)
  have fb := full b v a eq5b dv eq5a vb.symm ab.symm va (fun t e => (both t e).2)
  have ht : Thin G (L : Set V) := r.lows h hn (fun t e => (info t e).2.1)
  let P (z : V) := z = v ∨ G.Adj v z
  have step (s t : V) (es : s ∉ L) (et : t ∉ L) (adj : G.Adj s t) (ps : P s) : P t := by
    rcases ps with rfl|ad
    · exact .inr adj
    rcases fv s ad with rfl|rfl|e
    · rcases fa t adj with e|rfl|e
      · exact .inl e
      · exact .inr vb
      · contradiction
    · rcases fb t adj with e|rfl|e
      · exact .inl e
      · exact .inr va
      · contradiction
    · contradiction
  have flat : ∀ s ∉ (L : Set V), ∀ t ∉ (L : Set V), G.Adj s t → (P s ↔ P t) :=
    fun s es t et adj => ⟨step s t es et adj,step t s et es adj.symm⟩
  have nu := (G.degree_lt_card_sub_one v).mp (by omega)
  apply nu
  intro z vz
  by_cases ez : z ∈ L
  · exact (info _ ez).1
  exact ((h _ ht P flat v (out v dv) z ez).mp (.inl rfl)).resolve_left vz.symm

end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e v : V}

theorem Base.boundPair (p : Base G x a v b) (q : Base G y a v b) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (da : G.degree a = 5) (db : G.degree b = 5)
    {z : V} (g : Hit G z a) : z = x ∨ z = y := by
  by_contra! ne
  obtain ⟨i,j,s⟩ := g
  have := (p.heavy q s xy ne.1.symm ne.2.symm r h hn da).2
  omega

theorem Base.noClosedPair (p : Base G x a v b) (q : Base G y a v b) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (dv : G.degree v = 6) (all : ∀ z, G.Adj v z → Pay G z v) : False := by
  classical
  have da : G.degree a = 5 := le_antisymm (all _ p.ab.symm).le.1 p.da
  have db : G.degree b = 5 := le_antisymm (all _ p.bc).le.1 p.dc
  have only (z : V) (hz : Hit G z v) : z = x ∨ z = y := by
    obtain ⟨i,j,s⟩ := hz
    by_contra! nz
    have skip (t : V) (et : Hit G z t) : t ≠ a ∧ t ≠ b := by
      constructor
      · rintro rfl
        exact (p.boundPair q xy r h hn da db et).elim nz.1 nz.2
      · rintro rfl
        exact (p.rot.rot.flip.boundPair q.rot.rot.flip xy r h hn db da et).elim nz.1 nz.2
    obtain ⟨ia,ib⟩ := skip i ⟨_,_,s.sw⟩
    obtain ⟨ja,jb⟩ := skip j ⟨_,_,s.rot.rot⟩
    have sub : ({x,y,z,a,b,i,j} : Finset V) ⊆ G.neighborFinset v := by
      intro t et
      simp only [mem_insert,mem_singleton] at et
      rw [mem_neighborFinset]
      rcases et with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact p.xb.symm
      · exact q.xb.symm
      · exact s.xa.symm
      · exact p.ab.symm
      · exact p.bc
      · exact s.ab
      · exact s.ac
    have neq (u t : V) (du : G.degree u = 4) (dt : 5 ≤ G.degree t) : u ≠ t := by
      rintro rfl
      omega
    have le := card_le_card sub
    rw [card_neighborFinset_eq_degree,dv] at le
    simp [xy,nz.1.symm,nz.2.symm,p.ac.ne,ia.symm,ib.symm,ja.symm,jb.symm,s.bc.ne,
      neq _ _ p.low p.da,neq _ _ p.low p.dc,neq _ _ p.low s.db,neq _ _ p.low s.dc,
      neq _ _ q.low p.da,neq _ _ q.low p.dc,neq _ _ q.low s.db,neq _ _ q.low s.dc,
      neq _ _ s.low p.da,neq _ _ s.low p.dc,neq _ _ s.low s.db,neq _ _ s.low s.dc] at le
  have sub : G.neighborFinset v ⊆ ({x,y,a,b} : Finset V) := by
    intro z hz
    have pay := all z ((G.mem_neighborFinset v z).mp hz)
    simp only [mem_insert,mem_singleton]
    rcases pay with hz'|⟨_,_,i,j,k,l,_,g,_⟩
    · exact (only _ hz').imp_right Or.inl
    have eq : z = a ∨ z = b := by
      rcases only i ⟨z,k,g.sw⟩ with rfl|rfl
      · exact p.sw.partner g.sw r h
      · exact q.sw.partner g.sw r h
    tauto
  have le := card_le_card sub
  have ux := card_insert_le x ({y,a,b} : Finset V)
  have uy := card_insert_le y ({a,b} : Finset V)
  have ua := card_insert_le a ({b} : Finset V)
  rw [card_singleton] at ua
  rw [card_neighborFinset_eq_degree,dv] at le
  omega

theorem Irred.heavyEscape (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (dv : G.degree v = 6) (all : ∀ z, G.Adj v z → Pay G z v) : False := by
  let S := {t | G.Adj v t ∧ G.degree t = 4}
  let A := {t | t = v ∨ G.Adj v t ∧ G.degree t = 5}
  have subset (t : V) (vt : G.Adj v t) : t ∈ A ∪ S := by
    rcases all t vt with ⟨_,_,p⟩ | q
    · exact .inr ⟨vt,p.low⟩
    · exact .inl (.inr ⟨vt,q.1⟩)
  have vt : v ∈ A := .inl rfl
  have small : (A ∪ S).ncard ≤ 7 := by
    have sub : A ∪ S ⊆ insert v (G.neighborSet v) := by
      rintro t ((e|⟨e,_⟩)|⟨e,_⟩)
      · exact .inl e
      · exact .inr e
      · exact .inr e
    have := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
    rwa [ncard_neighborSet,dv] at this
  have dis : ∀ z ∈ A, z ∉ S := by
    rintro z (rfl|⟨_,e⟩) ⟨_,d⟩ <;> omega
  have thin : Thin G S := r.lows h (by omega) (fun _ e => e.2)
  apply h.smallBoundary hn A S ⟨v,vt⟩ thin dis small
  rintro z (rfl|⟨vz,dz⟩) t adj
  · exact subset _ adj
  rcases all z vz with ⟨_,_,p⟩ | ⟨_,_,x,y,b,c,xy,p,q⟩
  · have := p.low
    omega
  by_cases e : b = c
  · subst c
    exact (p.noClosedPair q xy r h hn dv all).elim
  rcases p.saturated q dz xy e t adj with rfl|rfl|rfl|rfl|rfl
  · exact .inl vt
  · exact subset _ p.bc
  · exact subset _ p.xb.symm
  · exact subset _ q.xb.symm
  · exact subset _ q.bc
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e v : V}

def Arm (G : SimpleGraph V) [DecidableRel G.Adj] (v x a : V) := ∃ b, Base G x v a b

theorem Hit.dx (m : Hit G x v) : G.degree x = 4 := by
  obtain ⟨_,_,p⟩ := m
  exact p.low

theorem Arm.high (m : Arm G v x a) : 5 ≤ G.degree a ∧ G.Adj v a := by
  obtain ⟨_,p⟩ := m
  exact ⟨p.db,p.ab⟩

theorem Arm.hit (m : Arm G v x a) : Hit G x v := by
  obtain ⟨b,p⟩ := m
  exact ⟨a,b,p⟩

theorem Arm.alt (m : Arm G v x a) : ∃ b, b ≠ a ∧ Arm G v x b := by
  obtain ⟨b,p⟩ := m
  exact ⟨b,p.bc.ne.symm,a,p.flip⟩

theorem Due.arms (m : Due G a v) : ∃ x y, x ≠ y ∧ Arm G v x a ∧ Arm G v y a := by
  obtain ⟨_,_,x,y,b,c,xy,p,q⟩ := m
  exact ⟨x,y,xy,⟨b,p.sw⟩,⟨c,q.sw⟩⟩

noncomputable def group (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V := by
  classical
  exact univ.bipartiteBelow (Hit G) v

theorem mem_group : x ∈ group G v ↔ Hit G x v := by
  classical
  simp [group]

theorem group_bound (v : V) (U : Finset V) (sub : ∀ a ∈ U, 5 ≤ G.degree a ∧ G.Adj v a) :
    (group G v).card + U.card ≤ G.degree v := by
  classical
  have dis : Disjoint (group G v) U := by
    rw [Finset.disjoint_left]
    intro i e f
    have := (mem_group.mp e).dx
    have := (sub _ f).1
    omega
  have sb : group G v ∪ U ⊆ G.neighborFinset v := by
    intro i hi
    rw [mem_neighborFinset]
    rcases mem_union.mp hi with h|h
    · exact (Pay.adj (.inl (mem_group.mp h))).symm
    · exact (sub i h).2
  have le := card_le_card sb
  rwa [card_union_of_disjoint dis,card_neighborFinset_eq_degree] at le

theorem group_le (dv : G.degree v = 6) : (group G v).card ≤ 4 := by
  classical
  by_cases hl : (group G v).Nonempty
  · obtain ⟨x,hx⟩ := hl
    obtain ⟨a,b,p⟩ := mem_group.mp hx
    have le := group_bound (G := G) v {a,b} (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨p.db,p.ab⟩
      · exact ⟨p.dc,p.ac⟩)
    simp only [card_insert_of_notMem (show a ∉ ({b} : Finset V) by simp [p.bc.ne]),
      card_singleton] at le
    omega
  rw [not_nonempty_iff_eq_empty.mp hl,card_empty]
  decide

theorem Base.shared (p : Base G x v a b) (q : Base G y v c d)
    (dv : G.degree v = 6) (hl : 3 ≤ (group G v).card) :
    c = a ∨ c = b ∨ d = a ∨ d = b := by
  classical
  by_contra! ne
  obtain ⟨ca,cb,da,db⟩ := ne
  have le := group_bound (G := G) v {c,d,a,b} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨q.db,q.ab⟩
    · exact ⟨q.dc,q.ac⟩
    · exact ⟨p.db,p.ab⟩
    · exact ⟨p.dc,p.ac⟩)
  simp [ca,cb,da,db,p.bc.ne,q.bc.ne] at le
  omega

theorem Hit.independent (m : Hit G x v) (n : Hit G y v)
    (r : Irred G) (h : Strong G) (dv : G.degree v = 6) (hl : 3 ≤ (group G v).card) :
    ¬ G.Adj x y := by
  obtain ⟨a,b,p⟩ := m
  obtain ⟨c,d,q⟩ := n
  intro xy
  have dy := q.low
  have da := p.db
  have db := p.dc
  rcases p.shared q dv hl with rfl|rfl|rfl|rfl
  · have := p.noMore r h xy q.xa q.xb
    grind
  · have := p.flip.noMore r h xy q.xa q.xb
    grind
  · have := p.noMore r h xy q.xa q.xc
    grind
  · have := p.flip.noMore r h xy q.xa q.xc
    grind

theorem due_le [DecidableRel (Due G)] (r : Irred G) (h : Strong G) (v : V) :
    (univ.bipartiteBelow (Due G) v).card ≤ (group G v).card := by
  classical
  let L := group G v
  let D := univ.bipartiteBelow (Due G) v
  let R := Arm G v
  have lo (a : V) (e : a ∈ D) : 2 ≤ (L.bipartiteBelow R a).card := by
    obtain ⟨x,y,xy,p,q⟩ := ((mem_bipartiteBelow _).mp e).2.arms
    exact one_lt_card.mpr ⟨x,(mem_bipartiteBelow _).mpr ⟨mem_group.mpr p.hit,p⟩,
      y,(mem_bipartiteBelow _).mpr ⟨mem_group.mpr q.hit,q⟩,xy⟩
  have hi (x : V) (e : x ∈ L) : (D.bipartiteAbove R x).card ≤ 2 := by
    obtain ⟨a,b,p⟩ := mem_group.mp e
    have sub : D.bipartiteAbove R x ⊆ ({a,b} : Finset V) := by
      intro t ht
      obtain ⟨_,c,q⟩ := (mem_bipartiteAbove _).mp ht
      simpa using p.partner q r h
    exact (card_le_card sub).trans (by simp [p.bc.ne])
  have left := sum_le_sum lo
  have right := sum_le_sum hi
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at right
  have le := left.trans right
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at le
  change D.card ≤ L.card
  omega
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e v : V}

theorem Base.fourHeavy (p : Base G x v a b)
    (dv : G.degree v = 6) (l : (group G v).card = 4) : 6 ≤ G.degree a := by
  classical
  have high (t : V) (dt : 5 ≤ G.degree t) (et : G.Adj v t) : t = a ∨ t = b := by
    by_contra! n
    have le := group_bound (G := G) v {t,a,b} (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact ⟨dt,et⟩
      · exact ⟨p.db,p.ab⟩
      · exact ⟨p.dc,p.ac⟩)
    simp [n.1,n.2,p.bc.ne] at le
    omega
  have sub : group G v ⊆ group G a := by
    intro i e
    obtain ⟨j,k,q⟩ := mem_group.mp e
    have f := high j q.db q.ab
    have g := high k q.dc q.ac
    apply mem_group.mpr
    rcases f with rfl|rfl <;> rcases g with rfl|rfl
    · exact (q.bc.ne rfl).elim
    · exact ⟨_,_,q.sw⟩
    · exact ⟨_,_,q.rot.rot⟩
    · exact (q.bc.ne rfl).elim
  have le := group_bound (G := G) a {v,b} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨p.da,p.ab.symm⟩
    · exact ⟨p.dc,p.bc⟩)
  simp [p.ac.ne] at le
  have := card_le_card sub
  omega

theorem Base.dueOnly (p : Base G x a v b) (q : Base G y a v b) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (l : (group G v).card = 3)
    (d : Due G c v) : c = a ∨ c = b := by
  classical
  obtain ⟨i,j,ij,hi,hj⟩ := d.arms
  have check (z : V) (e : Arm G v z c) : z = x ∨ z = y → c = a ∨ c = b := by
    obtain ⟨k,u⟩ := e
    rintro (rfl|rfl)
    · exact p.sw.partner u r h
    · exact q.sw.partner u r h
  by_contra n
  have ei : ¬(i = x ∨ i = y) := fun e => n (check _ hi e)
  have ej : ¬(j = x ∨ j = y) := fun e => n (check _ hj e)
  push Not at ei ej
  have sub : ({i,j,x,y} : Finset V) ⊆ group G v := by
    intro t et
    simp only [mem_insert,mem_singleton] at et
    apply mem_group.mpr
    rcases et with rfl|rfl|rfl|rfl
    · exact hi.hit
    · exact hj.hit
    · exact ⟨_,_,p.sw⟩
    · exact ⟨_,_,q.sw⟩
  have le := card_le_card sub
  simp [l,ij,ei.1,ei.2,ej.1,ej.2,xy] at le

theorem Base.forbidRepeat [DecidableRel (Due G)]
    (p : Base G x a v b) (q : Base G y a v b) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (dv : G.degree v = 6) (l : (group G v).card = 3)
    (ds : 2 ≤ (univ.bipartiteBelow (Due G) v).card) : False := by
  classical
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp ds
  have di := ((mem_bipartiteBelow _).mp hi).2
  have dj := ((mem_bipartiteBelow _).mp hj).2
  have ii := p.dueOnly q xy r h l di
  have jj := p.dueOnly q xy r h l dj
  have := di.1
  have := dj.1
  have da : G.degree a = 5 := by grind
  have db : G.degree b = 5 := by grind
  have sub : group G v ⊆ ({x,y} : Finset V) := by
    intro z ez
    obtain ⟨k,u,s⟩ := mem_group.mp ez
    rw [mem_insert,mem_singleton]
    have f := p.boundPair q xy r h hn da db (z := z)
    have g := p.rot.rot.flip.boundPair q.rot.rot.flip xy r h hn db da (z := z)
    rcases p.sw.shared s dv l.ge with rfl|rfl|rfl|rfl
    · exact f ⟨_,_,s.sw⟩
    · exact g ⟨_,_,s.sw⟩
    · exact f ⟨_,_,s.rot.rot⟩
    · exact g ⟨_,_,s.rot.rot⟩
  have le := card_le_card sub
  simp [l,xy] at le

theorem Irred.six [DecidableRel (Due G)] (r : Irred G) (h : Strong G)
    (hn : 9 ≤ Fintype.card V) (dv : G.degree v = 6) :
    (group G v).card + (univ.bipartiteBelow (Due G) v).card ≤ 4 := by
  classical
  let L := group G v
  let D := univ.bipartiteBelow (Due G) v
  have info (z : V) (e : z ∈ D) : Due G z v := ((mem_bipartiteBelow _).mp e).2
  change L.card + D.card ≤ 4
  have dd : D.card ≤ L.card := due_le r h v
  have hl : L.card ≤ 4 := group_le dv
  by_contra! large
  have eq : (group G v).card = 3 := by
    change L.card = 3
    by_contra ne
    have l : (group G v).card = 4 := show L.card = 4 by omega
    obtain ⟨a,ea⟩ := card_pos.mp (show 0 < D.card by omega)
    have m := info _ ea
    obtain ⟨x,_,_,⟨b,p⟩,_⟩ := m.arms
    have := p.fourHeavy dv l
    have := m.1
    omega
  have le : L.card = 3 := eq
  have ds : 2 ≤ D.card := by omega
  have dis : Disjoint L D := by
    rw [Finset.disjoint_left]
    intro i li di
    have := (mem_group.mp li).dx
    have := (info i di).1
    omega
  have sub : L ∪ D ⊆ G.neighborFinset v := by
    intro t e
    rw [mem_neighborFinset]
    rcases mem_union.mp e with f|f
    · exact (Pay.adj (.inl (mem_group.mp f))).symm
    · exact (Pay.adj (.inr (info t f))).symm
  have one : (G.neighborFinset v \ (L ∪ D)).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,card_neighborFinset_eq_degree]
    omega
  let S := {t | G.Adj v t ∧ t ∉ D}
  let A := {t | t = v ∨ t ∈ D}
  have empty (t : V) (e : t ∈ S) (n : ¬ Hit G t v) : t ∈ G.neighborFinset v \ (L ∪ D) :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset v t).mpr e.1,fun m =>
      (mem_union.mp m).elim (fun l => n (mem_group.mp l)) e.2⟩
  have thin : Thin G S := by
    intro T st hc t et
    have none (i : V) (ei : i ∈ T) : ¬ Hit G i v := by
      intro hit
      obtain ⟨j,ej,k,ek,ne,ij,ik⟩ := hc i ei
      exact ne (card_le_one.mp one j (empty _ (st ej) (fun e =>
        hit.independent e r h dv eq.ge ij)) k (empty _ (st ek) (fun e =>
        hit.independent e r h dv eq.ge ik)))
    obtain ⟨j,ej,k,ek,ne,_,_⟩ := hc t et
    exact ne (card_le_one.mp one j (empty _ (st ej) (none _ ej)) k (empty _ (st ek) (none _ ek)))
  have cover (t : V) (vt : G.Adj v t) : t ∈ A ∪ S := by
    by_cases m : t ∈ D
    · exact .inl (.inr m)
    exact .inr ⟨vt,m⟩
  have va : v ∈ A := .inl rfl
  apply h.smallBoundary (by omega) A S ⟨v,va⟩ thin
  · rintro z (rfl|e) ⟨vt,ed⟩
    · exact vt.ne rfl
    · contradiction
  · have sub' : A ∪ S ⊆ insert v (G.neighborSet v) := by
      rintro z ((e|e)|e)
      · exact .inl e
      · exact .inr (Pay.adj (.inr (info z e))).symm
      · exact .inr e.1
    have := (Set.ncard_le_ncard sub').trans (Set.ncard_insert_le ..)
    rwa [ncard_neighborSet,dv] at this
  · rintro z (rfl|e) t adj
    · exact cover _ adj
    obtain ⟨dz,_,x,y,b,c,xy,p,q⟩ := info _ e
    have bc : b ≠ c := by
      rintro rfl
      exact p.forbidRepeat q xy r h (by omega) dv eq ds
    rcases p.saturated q dz xy bc t adj with rfl|rfl|rfl|rfl|rfl
    · exact .inl va
    · exact cover _ p.bc
    · exact cover _ p.xb.symm
    · exact cover _ q.xb.symm
    · exact cover _ q.bc
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e v : V}

def Extra (G : SimpleGraph V) [DecidableRel G.Adj] (x v : V) := Hit G x v ∧ 6 ≤ G.degree v
def Solo (G : SimpleGraph V) [DecidableRel G.Adj] (x v : V) :=
  6 ≤ G.degree v ∧ ∃ a b, Base G x v a b ∧ G.degree a = 5 ∧ G.degree b = 5

theorem Solo.hit (m : Solo G x v) : Hit G x v := by
  obtain ⟨_,a,b,p,_⟩ := m
  exact ⟨a,b,p⟩

theorem Arm.due (m : Arm G v x a) (n : Arm G v y a)
    (dv : G.degree v = 6) (da : G.degree a = 5) (xy : x ≠ y) : Due G a v := by
  obtain ⟨b,p⟩ := m
  obtain ⟨c,q⟩ := n
  exact ⟨da,dv.ge,x,y,b,c,xy,p.sw,q.sw⟩

theorem Base.twoSolo [DecidableRel (Due G)]
    (p : Base G x v a b) (q : Base G y v a c) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V)
    (dv : G.degree v = 6) (l : (group G v).card = 3)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 5) : False := by
  classical
  have le := r.six h hn dv
  have atMost : (univ.bipartiteBelow (Due G) v).card ≤ 1 := by omega
  have ma : Due G a v := ⟨da,dv.ge,x,y,b,c,xy,p.sw,q.sw⟩
  have none (t : V) (dt : G.degree t = 5) (ta : t ≠ a)
      {w z : V} (wz : w ≠ z) (i : Arm G v w t) (j : Arm G v z t) : False := by
    have mt := i.due j dv dt wz
    exact ta (card_le_one.mp atMost t ((mem_bipartiteBelow _).mpr ⟨mem_univ _,mt⟩)
      a ((mem_bipartiteBelow _).mpr ⟨mem_univ _,ma⟩))
  have bc : b ≠ c := by
    rintro rfl
    exact none _ db p.bc.ne.symm xy ⟨_,p.flip⟩ ⟨_,q.flip⟩
  have fresh : ∃ z ∈ group G v, z ≠ x ∧ z ≠ y := by
    by_contra! all
    have sub : group G v ⊆ ({x,y} : Finset V) := by
      intro z ez
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (all z ez)
    have le := card_le_card sub
    simp [l,xy] at le
  obtain ⟨z,ez,zx,zy⟩ := fresh
  obtain ⟨i,j,s⟩ := mem_group.mp ez
  have other : ∃ t, t ≠ a ∧ Arm G v z t := by
    by_cases e : i = a
    · subst i
      exact ⟨_,s.bc.ne.symm,_,s.flip⟩
    · exact ⟨_,e,_,s⟩
  obtain ⟨t,ta,f⟩ := other
  have tb : t ≠ b := by
    rintro rfl
    exact none _ db p.bc.ne.symm zx f ⟨_,p.flip⟩
  have tc : t ≠ c := by
    rintro rfl
    exact none _ dc q.bc.ne.symm zy f ⟨_,q.flip⟩
  have lower := group_bound (G := G) v {t,a,b,c} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact f.high
    · exact ⟨p.db,p.ab⟩
    · exact ⟨p.dc,p.ac⟩
    · exact ⟨q.dc,q.ac⟩)
  simp [ta,tb,tc,p.bc.ne,q.bc.ne,bc,l,dv] at lower

theorem Irred.soloIn [DecidableRel (Solo G)] [DecidableRel (Due G)]
    (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V) (dv : G.degree v = 6) :
    3 * (group G v).card + 2 * (univ.bipartiteBelow (Due G) v).card +
      (univ.bipartiteBelow (Solo G) v).card ≤ 12 := by
  classical
  have cap := r.six h hn dv
  have sub : univ.bipartiteBelow (Solo G) v ⊆ group G v := fun _ e =>
    mem_group.mpr (((mem_bipartiteBelow _).mp e).2.hit)
  have le := card_le_card sub
  by_cases eq : (group G v).card = 4
  · have empty : univ.bipartiteBelow (Solo G) v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t et
      obtain ⟨_,_,a,b,p,da,_⟩ := (mem_bipartiteBelow _).mp et
      have := p.fourHeavy dv eq
      omega
    rw [empty,card_empty]
    omega
  by_cases eq3 : (group G v).card = 3
  · have upper : (univ.bipartiteBelow (Solo G) v).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra xy
      obtain ⟨_,_,a,b,p,da,db⟩ := (mem_bipartiteBelow _).mp hx
      obtain ⟨_,_,c,d,q,dc,dd⟩ := (mem_bipartiteBelow _).mp hy
      rcases p.shared q dv eq3.ge with rfl|rfl|rfl|rfl
      · exact p.twoSolo q xy r h hn dv eq3 da db dd
      · exact p.flip.twoSolo q xy r h hn dv eq3 db da dd
      · exact p.twoSolo q.flip xy r h hn dv eq3 da db dc
      · exact p.flip.twoSolo q.flip xy r h hn dv eq3 db da dc
    omega
  omega
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem decLower {x y : V} (e : x ≠ y) :
    G.degree x ≤ (G.deleteIncidenceSet y).degree x + 1 := by
  have sub : G.neighborSet x ⊆ insert y ((G.deleteIncidenceSet y).neighborSet x) := by
    intro z hz
    by_cases eq : z = y
    · exact .inl eq
    exact .inr (deleteIncidenceSet_adj.mpr ⟨hz,e,eq⟩)
  have le := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
  rwa [ncard_neighborSet,ncard_neighborSet] at le

theorem ec_dec (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.deleteIncidenceSet v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  rw [card_edgeFinset_deleteIncidenceSet,Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]

theorem Irred.four (r : Irred G) {x a b c : V}
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (dx : 4 ≤ G.degree x) (da : 5 ≤ G.degree a) (db : 5 ≤ G.degree b) (dc : 5 ≤ G.degree c)
    (ge : G ≤ H) (cost : H.edgeFinset.card ≤ G.edgeFinset.card + 1)
    (hs : Strong (H.induce {x,a,b,c}ᶜ)) : False := by
  let U : Set V := {x,a,b,c}ᶜ
  let H1 := H.deleteIncidenceSet x
  let H2 := H1.deleteIncidenceSet a
  let H3 := H2.deleteIncidenceSet b
  let H4 := H3.deleteIncidenceSet c
  have d0 := dx.trans (dmono ge x)
  have d1 : 4 ≤ H1.degree a := by
    have := (da.trans (dmono ge a)).trans (decLower xa.symm)
    unfold H1
    omega
  have d2 : 3 ≤ H2.degree b := by
    have f : 5 ≤ H1.degree b + 1 := (db.trans (dmono ge b)).trans (decLower xb.symm)
    have g : H1.degree b ≤ H2.degree b + 1 := decLower ab.symm
    omega
  have d3 : 2 ≤ H3.degree c := by
    have f : 5 ≤ H1.degree c + 1 := (dc.trans (dmono ge c)).trans (decLower xc.symm)
    have g : H1.degree c ≤ H2.degree c + 1 := decLower ac.symm
    have j : H2.degree c ≤ H3.degree c + 1 := decLower bc.symm
    omega
  have e0 : H1.edgeFinset.card + H.degree x = H.edgeFinset.card := ec_dec H x
  have e1 : H2.edgeFinset.card + H1.degree a = H1.edgeFinset.card := ec_dec H1 a
  have e2 : H3.edgeFinset.card + H2.degree b = H2.edgeFinset.card := ec_dec H2 b
  have e3 : H4.edgeFinset.card + H3.degree c = H3.edgeFinset.card := ec_dec H3 c
  have su : H4.support ⊆ U := by
    intro z hz
    obtain ⟨h3,nc⟩ := H3.support_deleteIncidenceSet_subset c hz
    obtain ⟨h2,nb⟩ := H2.support_deleteIncidenceSet_subset b h3
    obtain ⟨h1,na⟩ := H1.support_deleteIncidenceSet_subset a h2
    obtain ⟨_,nx⟩ := H.support_deleteIncidenceSet_subset x h1
    exact fun e => e.elim nx (fun f => f.elim na (fun g => g.elim nb nc))
  have eq : H4.induce U = H.induce U := by
    exact (H3.induce_deleteIncidenceSet_of_notMem (by simp [U] : c ∉ U)).trans
      ((H2.induce_deleteIncidenceSet_of_notMem (by simp [U] : b ∉ U)).trans
      ((H1.induce_deleteIncidenceSet_of_notMem (by simp [U] : a ∉ U)).trans
      (H.induce_deleteIncidenceSet_of_notMem (by simp [U] : x ∉ U))))
  have hc : Fintype.card ↥({x,a,b,c}ᶜ : Set V) = Fintype.card V - 4 := by
    rw [Fintype.card_compl_set,Set.fintypeCard_eq_ncard,
      Set.ncard_insert_of_notMem (by simp [xa,xb,xc]),
      Set.ncard_insert_of_notMem (by simp [ab,ac]),Set.ncard_pair bc]
  have hv := G.degree_lt_card_verts a
  apply r _ (by rw [hc]; omega) _ hs
  rw [hc,← ec_eq eq,card_edgeFinset_induce_of_support_subset su]
  omega
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} {G H : SimpleGraph V} {U S : Set V} {p : V → Prop}
def BadAt (G : SimpleGraph V) (U S : Set V) (p : V → Prop) (t : V) (P : Prop) :=
  ∃ z ∈ U, z ∉ S ∧ G.Adj t z ∧ ¬(p z ↔ P)

theorem prefer {t : V} (same : ∀ i ∈ U, i ∉ S → G.Adj t i →
    ∀ j ∈ U, j ∉ S → G.Adj t j → (p i ↔ p j)) :
    ∃ P, ¬BadAt G U S p t P := by
  refine ⟨∃ i ∈ U, i ∉ S ∧ G.Adj t i ∧ p i, ?_⟩
  rintro ⟨z,uz,sz,tz,n⟩
  apply n
  refine ⟨fun e => ⟨z,uz,sz,tz,e⟩,?_⟩
  rintro ⟨y,uy,sy,ty,e⟩
  exact (same z uz sz tz y uy sy ty).mpr e

theorem vote {a b c : V}
    (ha : ∃ P, ¬BadAt G U S p a P) (hb : ∃ P, ¬BadAt G U S p b P)
    (hc : ∃ P, ¬BadAt G U S p c P) :
    ∃ P z, ∀ t, t = a ∨ t = b ∨ t = c → BadAt G U S p t P → t = z := by
  obtain ⟨A,ea⟩ := ha
  obtain ⟨B,eb⟩ := hb
  obtain ⟨C,ec⟩ := hc
  by_cases e : A = B
  · subst B
    exact ⟨A,c,by grind⟩
  by_cases f : A = C
  · subst C
    exact ⟨A,b,by grind⟩
  have eq : B = C := propext (by
    have h1 : ¬(A ↔ B) := fun h => e (propext h)
    have h2 : ¬(A ↔ C) := fun h => f (propext h)
    tauto)
  subst C
  exact ⟨B,a,by grind⟩

theorem Thin.twoExtra {D : Set V} (ht : Thin G S) {z w : V}
    (subset : ∀ t ∈ D, t = z ∨ t = w)
    (none : z ∈ D → ∀ i ∈ S, ¬G.Adj z i)
    (one : ∀ t ∈ D, ∀ i ∈ S, G.Adj t i → ∀ j ∈ S, G.Adj t j → i = j) :
    Thin G (S ∪ D) := by
  intro T sub core
  have nz : z ∈ D → z ∉ T := by
    intro dz tz
    have aux (i : V) (ei : i ∈ T) (e : G.Adj z i) : i = w := by
      have di := (sub ei).resolve_left (fun si => none dz _ si e)
      exact (subset _ di).resolve_left e.ne.symm
    obtain ⟨i,hi,j,hj,n,e,f⟩ := core z tz
    exact n ((aux i hi e).trans (aux j hj f).symm)
  apply ht T _ core
  intro t et
  apply (sub et).resolve_right
  intro dt
  have tw : t = w := (subset t dt).resolve_left (by rintro rfl; exact nz dt et)
  have aux (i : V) (ei : i ∈ T) (e : G.Adj t i) : i ∈ S := by
    apply (sub ei).resolve_right
    intro di
    rcases subset _ di with rfl|rfl
    · exact nz di ei
    · exact e.ne tw
  obtain ⟨i,hi,j,hj,n,e,f⟩ := core t et
  exact n (one t dt i (aux i hi e) e j (aux j hj f) f)

def SmallFront (G : SimpleGraph V) (U : Set V) (t : V) :=
  ∃ i j, ∀ z ∈ U, G.Adj t z → z = i ∨ z = j

theorem smallFront_one {t : V} (f : SmallFront G U t) (sub : S ⊆ U)
    {P : Prop} (bad : BadAt G U S p t P) :
    ∀ i ∈ S, G.Adj t i → ∀ j ∈ S, G.Adj t j → i = j := by
  obtain ⟨a,b,h⟩ := f
  obtain ⟨v,hv,sv,tv,_⟩ := bad
  intro i ei e j ej d
  have := h v hv tv
  have := h i (sub ei) e
  have := h j (sub ej) d
  grind

theorem smallFront_none {t : V} (f : SmallFront G U t) (sub : S ⊆ U)
    (bad : ¬∃ P, ¬BadAt G U S p t P) : ∀ i ∈ S, ¬G.Adj t i := by
  obtain ⟨a,b,h⟩ := f
  intro i ei e
  apply bad
  apply prefer
  intro j uj sj d k uk sk g
  have := h i (sub ei) e
  have := h j uj d
  have := h k uk g
  have eq : j = k := by grind
  rw [eq]

theorem Strong.majority (h : Strong G) (ge : G ≤ H)
    {x a b c : V} (cover : ∀ t ∉ U, t = x ∨ t = a ∨ t = b ∨ t = c)
    (front : ∀ t ∉ U, SmallFront G U t)
    (one : ∀ i ∈ U, G.Adj x i → ∀ j ∈ U, G.Adj x j → i = j)
    (ca : H.IsClique {z ∈ U | G.Adj a z})
    (cb : H.IsClique {z ∈ U | G.Adj b z}) : Strong (H.induce U) := by
  classical
  apply h.of_lift
  intro S sub ht p hf
  have like (t : V) (hc : H.IsClique {z ∈ U | G.Adj t z}) : ∃ P, ¬BadAt G U S p t P := by
    apply prefer
    intro i ui si ti j uj sj tj
    by_cases eq : i = j
    · rw [eq]
    exact hf ui uj si sj (hc ⟨ui,ti⟩ ⟨uj,tj⟩ eq)
  have cx : H.IsClique {z ∈ U | G.Adj x z} :=
    fun _ hi _ hj e => (e (one _ hi.1 hi.2 _ hj.1 hj.2)).elim
  let D (P : Prop) := {t | t ∉ U ∧ BadAt G U S p t P}
  have choose : ∃ P z w, (∀ t ∈ D P, t = z ∨ t = w) ∧
      (z ∈ D P → ∀ i ∈ S, ¬G.Adj z i) := by
    by_cases ok : ∃ P, ¬BadAt G U S p c P
    · obtain ⟨P,w,v⟩ := vote (like a ca) (like b cb) ok
      refine ⟨P,x,w,?_,?_⟩
      · intro t e
        exact (cover t e.1).imp_right (fun k => v t k e.2)
      · rintro ⟨_,i,ui,si,xi,_⟩ j sj xj
        exact si ((one i ui xi j (sub sj) xj).symm ▸ sj)
    · obtain ⟨P,w,v⟩ := vote (like x cx) (like a ca) (like b cb)
      refine ⟨P,c,w,?_,fun e => smallFront_none (front _ e.1) sub ok⟩
      intro t e
      have := cover t e.1
      by_cases eq : t = c
      · exact .inl eq
      exact .inr (v t (by tauto) e.2)
  obtain ⟨P,z,w,subset,none⟩ := choose
  have thin : Thin G (S ∪ D P) := (ht.anti ge).twoExtra subset none
    (fun t e => smallFront_one (front t e.1) sub e.2)
  let q (t : V) := if t ∈ U then p t else P
  have cross (i j : V) (ui : i ∉ U) (uj : j ∈ U)
      (si : i ∉ S ∪ D P) (sj : j ∉ S ∪ D P) (e : G.Adj i j) : q i ↔ q j := by
    simp only [q,if_neg ui,if_pos uj]
    symm
    by_contra n
    exact si (.inr ⟨ui,j,uj,fun a => sj (.inl a),e,n⟩)
  refine ⟨_,q,thin,?_,?_⟩
  · intro i j _ _ si sj e
    by_cases ui : i ∈ U <;> by_cases uj : j ∈ U
    · simp only [q,if_pos ui,if_pos uj]
      exact hf ui uj (fun a => si (.inl a)) (fun a => sj (.inl a)) (ge e)
    · exact (cross _ _ uj ui sj si e.symm).symm
    · exact cross _ _ ui uj si sj e
    · simp [q,ui,uj]
  · intro t ut st
    exact ⟨fun e => (e.resolve_left st).1 ut, by simp [q,ut]⟩
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} {G : SimpleGraph V} {U D : Set V} {z x a b c : V}

def PortSet (G : SimpleGraph V) (U : Set V) (a : V) := {t ∈ U | G.Adj a t}

def Quiet (G : SimpleGraph V) (U : Set V) (a : V) : Prop :=
  ∀ i ∈ PortSet G U a, ∀ j ∈ PortSet G U a, ¬G.Adj i j

theorem SmallFront.card (s : SmallFront G U a) [Finite V] : (PortSet G U a).ncard ≤ 2 := by
  obtain ⟨i,j,h⟩ := s
  have sub : PortSet G U a ⊆ ({i,j} : Set V) := fun t ht => h t ht.1 ht.2
  have le := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
  rwa [Set.ncard_singleton] at le

theorem SmallFront.other (s : SmallFront G U a) (e : z ∈ PortSet G U a)
    {i j : V} (ei : i ∈ PortSet G U a) (ej : j ∈ PortSet G U a)
    (ni : i ≠ z) (nj : j ≠ z) : i = j := by
  obtain ⟨l,k,h⟩ := s
  have := h _ e.1 e.2
  have := h _ ei.1 ei.2
  have := h _ ej.1 ej.2
  grind

theorem thinStar (sub : D ⊆ U) (q : Quiet G U c)
    (matching : ∀ i ∈ D, ∀ j ∈ D, G.Adj i j → ∀ k ∈ D, G.Adj i k → j = k) :
    Thin G (insert c D) := by
  intro T ht core t et
  have near (i : V) (hi : i ∈ T) (ni : i ≠ c) : G.Adj c i := by
    obtain ⟨j,hj,k,hk,n,e,f⟩ := core i hi
    rcases ht hj with rfl | dj
    · exact e.symm
    rcases ht hk with rfl | dk
    · exact f.symm
    exact (n (matching i ((ht hi).resolve_left ni) _ dj e _ dk f)).elim
  have only (i : V) (hi : i ∈ T) (ni : i ≠ c) : False := by
    have aux (j : V) (hj : j ∈ T) (e : G.Adj i j) : j = c := by
      by_contra nj
      exact q i ⟨sub ((ht hi).resolve_left ni),near _ hi ni⟩
        j ⟨sub ((ht hj).resolve_left nj),near _ hj nj⟩ e
    obtain ⟨j,hj,k,hk,n,e,f⟩ := core i hi
    exact n ((aux j hj e).trans (aux k hk f).symm)
  by_cases eq : t = c
  · subst t
    obtain ⟨j,hj,k,hk,n,e,f⟩ := core _ et
    exact only j hj e.ne.symm
  exact only t et eq

theorem thinShared (sa : SmallFront G U a) (sb : SmallFront G U b)
    (qa : Quiet G U a) (qb : Quiet G U b) (qc : Quiet G U c)
    (za : z ∈ PortSet G U a) (zb : z ∈ PortSet G U b) :
    Thin G (insert c (PortSet G U a ∪ PortSet G U b)) := by
  apply thinStar (U := U) (by rintro i (e|e) <;> exact e.1) qc
  intro i hi j hj ij k hk ik
  rcases hi with ai|bi
  · have bj := hj.resolve_left (fun e => qa _ ai _ e ij)
    have bk := hk.resolve_left (fun e => qa _ ai _ e ik)
    apply sb.other zb bj bk
    · rintro rfl
      exact qa _ ai _ za ij
    · rintro rfl
      exact qa _ ai _ za ik
  · have aj := hj.resolve_right (fun e => qb _ bi _ e ij)
    have ak := hk.resolve_right (fun e => qb _ bi _ e ik)
    apply sa.other za aj ak
    · rintro rfl
      exact qb _ bi _ zb ij
    · rintro rfl
      exact qb _ bi _ zb ik

theorem thinLeafSet (h : Thin G D) (F : Set V)
    (leaf : ∀ i ∈ F, ∀ j ∈ D ∪ F, G.Adj i j → ∀ k ∈ D ∪ F, G.Adj i k → j = k) :
    Thin G (D ∪ F) := by
  intro T ht hc
  apply h T _ hc
  intro i hi
  apply (ht hi).resolve_right
  intro e
  obtain ⟨j,hj,k,hk,n,p,q⟩ := hc i hi
  exact n (leaf i e j (ht hj) p k (ht hk) q)

theorem Thin.pair [Finite V] (G : SimpleGraph V) (a b : V) : Thin G {a,b} := by
  intro T ht hc x hx
  have hl := hc.three ⟨x,hx⟩
  have hu := (Set.ncard_le_ncard ht).trans (Set.ncard_insert_le ..)
  rw [Set.ncard_singleton] at hu
  omega

theorem thinApart [Finite V] {u : V} (qc : Quiet G U c)
    (ua : ¬G.Adj a u) (ub : ¬G.Adj b u)
    (dis : ∀ i ∈ PortSet G U c, G.Adj a i → ¬G.Adj b i)
    (un : u ∈ PortSet G U c ∨ ∀ i ∈ PortSet G U c, ¬G.Adj a i ∧ ¬G.Adj b i) :
    Thin G (({a,b} : Set V) ∪ (insert u (PortSet G U c))) := by
  rcases un with e|e
  · rw [Set.insert_eq_of_mem e]
    apply thinLeafSet (Thin.pair G a b)
    intro i hi j hj ij k hk ik
    have je := hj.resolve_right (fun f => qc _ hi _ f ij)
    have ke := hk.resolve_right (fun f => qc _ hi _ f ik)
    have := dis _ hi
    have := ij.symm
    have := ik.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at je ke
    grind
  rw [Set.union_insert]
  have init : Thin G (insert u ({a,b} : Set V)) := by
    apply (Thin.pair G a b).insert_leaf
    intro i ei p j ej q
    have := p.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ei
    grind
  rw [← Set.insert_union]
  apply thinLeafSet init
  intro i hi j hj ij k hk ik
  have je := hj.resolve_right (fun f => qc _ hi _ f ij)
  have ke := hk.resolve_right (fun f => qc _ hi _ f ik)
  have := e _ hi
  have := ij.symm
  have := ik.symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at je ke
  grind

variable [Fintype V]

theorem Strong.pairBoundary (h : Strong G) (hn : 9 ≤ Fintype.card V)
    (i j : V) {S : Set V} (ht : Thin G S)
    (ei : i ∉ S) (ej : j ∉ S) (size : S.ncard ≤ 6)
    (step : ∀ t, G.Adj i t ∨ G.Adj j t → t ∉ S → t = i ∨ t = j) : False := by
  let P (z : V) := z = i ∨ z = j
  have f (s t : V) (et : t ∉ S) (adj : G.Adj s t) (ps : P s) : P t := by
    apply step _ _ et
    rcases ps with rfl|rfl
    · exact .inl adj
    · exact .inr adj
  have flat : ∀ s ∉ S, ∀ t ∉ S, G.Adj s t → (P s ↔ P t) :=
    fun s es t et adj => ⟨f _ _ et adj,f _ _ es adj.symm⟩
  have sub : Set.univ ⊆ insert i (insert j S) := by
    intro t _
    by_cases e : t ∈ S
    · exact .inr (.inr e)
    exact ((h S ht P flat i ei t e).mp (.inl rfl)).imp_right Or.inl
  have le := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at le
  have := Set.ncard_insert_le j S
  omega

structure Block (G : SimpleGraph V) (U : Set V) (x a b c u : V) : Prop where
  xu : G.Adj x u
  ux : u ∈ U
  unique : ∀ t ∈ U, G.Adj x t → t = u
  only : ∀ t ∉ U, t = x ∨ t = a ∨ t = b ∨ t = c
  nx : x ∉ U
  na : a ∉ U
  nb : b ∉ U
  nc : c ∉ U
  xa : x ≠ a
  xb : x ≠ b
  xc : x ≠ c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  sa : SmallFront G U a
  sb : SmallFront G U b
  sc : SmallFront G U c
  qa : Quiet G U a
  qb : Quiet G U b
  qc : Quiet G U c

variable {u : V}

theorem Block.rot (p : Block G U x a b c u) : Block G U x b c a u :=
  ⟨p.xu,p.ux,p.unique,fun t e => by have := p.only t e; tauto,
   p.nx,p.nb,p.nc,p.na,p.xb,p.xc,p.xa,p.bc,p.ab.symm,p.ac.symm,
   p.sb,p.sc,p.sa,p.qb,p.qc,p.qa⟩

theorem Block.disjoint (p : Block G U x a b c u) (h : Strong G)
    (hn : 9 ≤ Fintype.card V) (na : ¬G.Adj a u) (nb : ¬G.Adj b u)
    {t : V} (ut : t ∈ U) (at' : G.Adj a t) (bt : G.Adj b t) : False := by
  let D := PortSet G U a ∪ PortSet G U b
  have du : D ⊆ U := by rintro z (e|e) <;> exact e.1
  have th : Thin G (insert c D) := thinShared p.sa p.sb p.qa p.qb p.qc ⟨ut,at'⟩ ⟨ut,bt⟩
  have ht : Thin G (insert x (insert c D)) := by
    have aux (i : V) (ei : i ∈ insert c D) (xi : G.Adj x i) : i = c := by
      rcases ei with rfl|di
      · rfl
      obtain rfl := p.unique i (du di) xi
      rcases di with e|e
      · exact (na e.2).elim
      · exact (nb e.2).elim
    apply th.insert_leaf
    exact fun i ei xi j ej xj => (aux i ei xi).trans (aux j ej xj).symm
  apply h.pairBoundary hn a b ht
  · exact fun e => e.elim p.xa.symm (fun f => f.elim p.ac (fun d => p.na (du d)))
  · exact fun e => e.elim p.xb.symm (fun f => f.elim p.bc (fun d => p.nb (du d)))
  · have sz : D.ncard ≤ 4 := (Set.ncard_union_le ..).trans (Nat.add_le_add p.sa.card p.sb.card)
    grw [Set.ncard_insert_le,Set.ncard_insert_le,sz]
  · intro i ei si
    by_cases ui : i ∈ U
    · exact (si (.inr (.inr (ei.imp (fun e => ⟨ui,e⟩) (fun e => ⟨ui,e⟩))))).elim
    have := p.only i ui
    simp only [Set.mem_insert_iff] at si
    tauto

theorem Block.apart (p : Block G U x a b c u) (h : Strong G)
    (hn : 9 ≤ Fintype.card V) (na : ¬G.Adj a u) (nb : ¬G.Adj b u) : False := by
  have dis : ∀ i ∈ PortSet G U c, G.Adj a i → ¬G.Adj b i :=
    fun _ e a b => p.disjoint h hn na nb e.1 a b
  have un : u ∈ PortSet G U c ∨ ∀ i ∈ PortSet G U c, ¬G.Adj a i ∧ ¬G.Adj b i := by
    by_cases nc : G.Adj c u
    · exact .inl ⟨p.ux,nc⟩
    exact .inr (fun _ e => ⟨fun f => p.rot.rot.disjoint h hn nc na e.1 e.2 f,
      fun f => p.rot.disjoint h hn nb nc e.1 f e.2⟩)
  have ht := thinApart p.qc na nb dis un
  apply h.pairBoundary hn x c ht
  · rintro ((e|e)|e|e)
    · exact p.xa e
    · exact p.xb e
    · exact p.xu.ne e
    · exact p.nx e.1
  · rintro ((e|e)|e|e)
    · exact p.ac.symm e
    · exact p.bc.symm e
    · exact p.nc (e.symm ▸ p.ux)
    · exact p.nc e.1
  · grw [Set.ncard_union_le,Set.ncard_insert_le,Set.ncard_insert_le,p.sc.card]
    simp
  · intro i ei si
    by_cases ui : i ∈ U
    · apply False.elim
      apply si
      exact .inr (ei.imp (p.unique i ui) (fun e => ⟨ui,e⟩))
    have := p.only i ui
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at si
    tauto
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {U : Set V} {x a b c : V}

theorem Base.short (p : Base G x a b c) (da : G.degree a = 5)
    (nx : x ∉ U) (nb : b ∉ U) (nc : c ∉ U) : SmallFront G U a := by
  have ex : ∃ d, G.Adj a d ∧ d ≠ x ∧ d ≠ b ∧ d ≠ c := by
    by_contra! n
    have sub : G.neighborSet a ⊆ ({x,b,c} : Set V) := by
      intro t e
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      specialize n t e
      tauto
    have ht := Set.ncard_le_ncard sub
    rw [ncard_neighborSet,da] at ht
    have f := Set.ncard_insert_le x ({b,c} : Set V)
    rw [Set.ncard_pair p.bc.ne] at f
    omega
  obtain ⟨d,ad,dx,db,dc⟩ := ex
  obtain ⟨e,_,_,_,_,_,f⟩ := extra5 da p.xa.symm p.ab p.ac ad p.xb.ne p.xc.ne
    dx.symm p.bc.ne db.symm dc.symm
  refine ⟨d,e,?_⟩
  intro t ut at'
  rcases f t at' with rfl|rfl|rfl|e
  · contradiction
  · contradiction
  · contradiction
  · exact e

theorem Base.quiet (p : Base G x a b c) (r : Irred G) (h : Strong G)
    (eq : U = ({x,a,b,c}ᶜ : Set V)) (da : G.degree a = 5) (db : G.degree b = 5)
    (dc : G.degree c = 5) : Quiet G U a := by
  classical
  have nx : x ∉ U := by simp [eq]
  have na : a ∉ U := by simp [eq]
  have nb : b ∉ U := by simp [eq]
  have nc : c ∉ U := by simp [eq]
  have sa := p.short da nx nb nc
  have sb := p.rot.short db nx nc na
  have sc := p.rot.rot.short dc nx na nb
  have sx (i : V) (ui : i ∈ U) (xi : G.Adj x i) (j : V) (uj : j ∈ U)
      (xj : G.Adj x j) : i = j :=
    p.single xi xj (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have cov : ∀ t ∉ U, t = x ∨ t = a ∨ t = b ∨ t = c := by
    simp only [eq,Set.mem_compl_iff,not_not,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have front : ∀ t ∉ U, SmallFront G U t := by
    intro t et
    rcases cov t et with e|e|e|e <;> subst t
    · by_cases ex : ∃ i ∈ U, G.Adj x i
      · obtain ⟨i,ui,e⟩ := ex
        exact ⟨i,i,fun j uj f => .inl (sx j uj f i ui e)⟩
      push Not at ex
      exact ⟨x,x,fun j uj f => (ex j uj f).elim⟩
    · exact sa
    · exact sb
    · exact sc
  intro i ei j ej ij
  have ca : G.IsClique {z ∈ U | G.Adj a z} := by
    obtain ⟨s,t,f⟩ := sa
    intro k ek l el ne
    have h1 := f i ei.1 ei.2
    have h2 := f j ej.1 ej.2
    have h3 := f k ek.1 ek.2
    have h4 := f l el.1 el.2
    have := ij.ne
    have := ij.symm
    grind
  obtain ⟨s,t,f⟩ := sb
  let H := G ⊔ edge s t
  have ge : G ≤ H := le_sup_left
  have cb : H.IsClique {z ∈ U | G.Adj b z} := by
    intro k ek l el ne
    have h3 := f k ek.1 ek.2
    have h4 := f l el.1 el.2
    exact .inr ((edge_adj ..).mpr ⟨by grind,ne⟩)
  have ecount : (@SimpleGraph.edgeFinset V H H.fintypeEdgeSet).card ≤ G.edgeFinset.card + 1 := by
    by_cases e : s = t
    · have e' : H = G := by simp [H,e]
      simp only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard, e']; omega
    exact add_cost (H := H) (G := G) e rfl
  have hh := h.majority (x := x) (a := a) (b := b) (c := c) ge cov front sx (ca.mono ge) cb
  rw [eq] at hh
  exact r.four p.xa.ne p.xb.ne p.xc.ne p.ab.ne p.ac.ne p.bc.ne p.low.ge p.da p.db p.dc
    ge ecount hh

theorem Base.big (p : Base G x a b c) (r : Irred G) (h : Strong G)
    (hn : 9 ≤ Fintype.card V) :
    6 ≤ G.degree a ∨ 6 ≤ G.degree b ∨ 6 ≤ G.degree c := by
  by_contra! lo
  have da : G.degree a = 5 := le_antisymm (by omega) p.da
  have db : G.degree b = 5 := le_antisymm (by omega) p.db
  have dc : G.degree c = 5 := le_antisymm (by omega) p.dc
  let U : Set V := {x,a,b,c}ᶜ
  have nx : x ∉ U := by simp [U]
  have na : a ∉ U := by simp [U]
  have nb : b ∉ U := by simp [U]
  have nc : c ∉ U := by simp [U]
  have sa := p.short da nx nb nc
  have sb := p.rot.short db nx nc na
  have sc := p.rot.rot.short dc nx na nb
  have qa := p.quiet r h (show U = _ from rfl) da db dc
  have qb := p.rot.quiet r h (U := U) (by ext; simp only [U,Set.mem_compl_iff, Set.mem_insert_iff,Set.mem_singleton_iff]; tauto) db dc da
  have qc := p.rot.rot.quiet r h (U := U) (by ext; simp only [U,Set.mem_compl_iff, Set.mem_insert_iff,Set.mem_singleton_iff]; tauto) dc da db
  obtain ⟨u,xu,ua,ub,uc⟩ := fourth (a := a) (b := b) (c := c) p.low
  have ui : u ∈ U := by simp [U,xu.ne.symm,ua,ub,uc]
  have cov : ∀ t ∉ U, t = x ∨ t = a ∨ t = b ∨ t = c := by
    simp only [U,Set.mem_compl_iff,not_not,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have unique (t : V) (ut : t ∈ U) (xt : G.Adj x t) : t = u :=
    p.single xt xu (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) ua ub uc
  have m : Block G U x a b c u := ⟨xu,ui,unique,cov,nx,na,nb,nc,p.xa.ne,p.xb.ne,p.xc.ne,
    p.ab.ne,p.ac.ne,p.bc.ne,sa,sb,sc,qa,qb,qc⟩
  by_cases au : G.Adj a u
  · apply m.rot.apart h hn
    · exact fun bu => uc (p.noMore r h xu au.symm bu.symm)
    · exact fun cu => ub (p.flip.noMore r h xu au.symm cu.symm)
  by_cases bu : G.Adj b u
  · exact m.rot.rot.apart h hn (fun cu => ua (p.rot.noMore r h xu bu.symm cu.symm)) au
  exact m.apart h hn au bu
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem handBound {d : ℕ} (hd : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d ≤ 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hd v)

theorem small (h : Strong G) (h4 : Fintype.card V ≤ 4) :
    3 * Fintype.card V ≤ G.edgeFinset.card + 6 := by
  have hm : ∀ v, Fintype.card V - 1 ≤ G.degree v := by
    intro v
    rcases h.degree v with hd | ⟨hd,_⟩ <;> omega
  have hsum := handBound hm
  generalize Fintype.card V = n at *
  interval_cases n <;> omega

theorem Strong.bound {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] (h : Strong H) :
    3 * Fintype.card W ≤ H.edgeFinset.card + 6 ∨ 2 * Fintype.card W ≤ H.edgeFinset.card := by
  classical
  by_cases hs : Fintype.card W ≤ 4
  · exact .inl (small h hs)
  by_cases hd : ∀ v, 4 ≤ H.degree v
  · have := handBound hd
    omega
  push Not at hd
  obtain ⟨v,hv⟩ := hd
  obtain ⟨hl, hc⟩ := (h.degree v).resolve_left (by omega)
  have hcard : Fintype.card ↥({v}ᶜ : Set W) = Fintype.card W - 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique (↥({v} : Set W)) _ _]
  have ih := Strong.bound (h.erase (hc (by omega)))
  rw [hcard, H.card_edgeFinset_induce_compl_singleton v, H.card_edgeFinset_deleteIncidenceSet] at ih
  omega
termination_by Fintype.card W
decreasing_by rw [hcard]; omega

theorem partialBound (h : G.edgeFinset.card + 6 < 3 * Fintype.card V)
    (h2 : G.edgeFinset.card < 2 * Fintype.card V) :
    ∃ S, IsForestCut G S := by
  by_contra hn
  have := (strong_of_no_cut hn).bound
  omega

theorem upToSix (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) (hn : n ≤ 6) :
    ∃ S, IsForestCut G S := by
  apply partialBound <;> simp only [Fintype.card_fin] <;> omega
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Inc (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Prop :=
  G.degree v = 4 ∧ 5 ≤ G.degree w ∧ G.Adj v w ∧
  ∃ a b, G.Adj w a ∧ G.Adj w b ∧ a ≠ b ∧ 5 ≤ G.degree a ∧ 5 ≤ G.degree b

theorem Inc.upper [DecidableRel (Inc G)] {w : V}
    (hw : (univ.bipartiteBelow (Inc G) w).Nonempty) :
    5 ≤ G.degree w ∧ (univ.bipartiteBelow (Inc G) w).card + 2 ≤ G.degree w := by
  classical
  let L := univ.bipartiteBelow (Inc G) w
  obtain ⟨v,hv⟩ := hw
  obtain ⟨_,_,d,_,a,b,ha,hb,ab,da,db⟩ := (mem_bipartiteBelow _).mp hv
  have aux (t : V) (ht : t ∈ L) : G.degree t = 4 ∧ G.Adj w t := by
    obtain ⟨_,e,_,f,_⟩ := (mem_bipartiteBelow _).mp ht
    exact ⟨e,f.symm⟩
  have na : a ∉ insert b L := by
    intro h
    have hm := (mem_insert.mp h).resolve_left ab
    have := (aux _ hm).1
    omega
  have nb : b ∉ L := by
    intro h
    have := (aux _ h).1
    omega
  have sub : insert a (insert b L) ⊆ G.neighborFinset w := by
    intro t ht
    rw [mem_neighborFinset]
    rcases mem_insert.mp ht with rfl|h
    · exact ha
    rcases mem_insert.mp h with rfl|h
    · exact hb
    exact (aux _ h).2
  have hc := card_le_card sub
  rw [card_insert_of_notMem na,card_insert_of_notMem nb,card_neighborFinset_eq_degree] at hc
  exact ⟨d,hc⟩

theorem Irred.outgoing [DecidableRel (Inc G)] (r : Irred G) (h : Strong G)
    (hn : 7 ≤ Fintype.card V) (v : V) (dv : G.degree v = 4) :
    3 ≤ (univ.bipartiteAbove (Inc G) v).card := by
  classical
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc,da,db,dc⟩ := r.triangle h hn dv
  have sub : ({a,b,c} : Finset V) ⊆ univ.bipartiteAbove (Inc G) v := by
    intro t ht
    rw [mem_bipartiteAbove]
    refine ⟨mem_univ _, ?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨dv,da,va,b,c,ab,ac,bc.ne,db,dc⟩
    · exact ⟨dv,db,vb,a,c,ab.symm,bc,ac.ne,da,dc⟩
    · exact ⟨dv,dc,vc,a,b,ac.symm,bc.symm,ab.ne,da,db⟩
  have hc := card_le_card sub
  simpa [ab.ne,ac.ne,bc.ne] using hc

theorem Irred.count (r : Irred G) (h : Strong G) (hn : 7 ≤ Fintype.card V) :
    9 * Fintype.card V ≤ 4 * G.edgeFinset.card := by
  classical
  have per (v : V) : 27 + (univ.bipartiteBelow (Inc G) v).card ≤
      6 * G.degree v + (univ.bipartiteAbove (Inc G) v).card := by
    by_cases hi : (univ.bipartiteBelow (Inc G) v).Nonempty
    · obtain ⟨d,e⟩ := Inc.upper hi
      omega
    rw [not_nonempty_iff_eq_empty.mp hi, card_empty]
    have d := r.min h (by omega) v
    by_cases dv : G.degree v = 4
    · have := r.outgoing h hn v dv
      omega
    omega
  have sum := sum_le_sum (s := univ) (fun v _ => per v)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
    ← mul_sum, G.sum_degrees_eq_twice_card_edges,
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at sum
  omega

theorem Strong.improved {W : Type u} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
    (h : Strong J) :
    3 * Fintype.card W ≤ J.edgeFinset.card + 6 ∨ 9 * Fintype.card W ≤ 4 * J.edgeFinset.card := by
  by_cases hn : 7 ≤ Fintype.card W
  · by_cases r : Irred J
    · exact .inr (r.count h hn)
    unfold Irred at r
    push Not at r
    obtain ⟨X,inst,K,dec,lt,le,hk,_⟩ := r
    have ih := Strong.improved hk
    omega
  have := h.bound
  omega
termination_by Fintype.card W

theorem nineFourths (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) (hs : 4 * G.edgeFinset.card < 9 * n) :
    ∃ S, IsForestCut G S := by
  by_contra hn
  have hi := (strong_of_no_cut hn).improved
  rw [Fintype.card_fin] at hi
  omega

theorem upToNine (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) (hn : n ≤ 9) :
    ∃ S, IsForestCut G S :=
  nineFourths n G h (by omega)

end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Irred.send4 [DecidableRel (Pay G)] (r : Irred G) (h : Strong G)
    (hn : 8 ≤ Fintype.card V) (v : V) (dv : G.degree v = 4) :
    3 ≤ (univ.bipartiteAbove (Pay G) v).card := by
  classical
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc,da,db,dc⟩ := r.triangle h (by omega) dv
  have p : Base G v a b c := ⟨dv,da,db,dc,va,vb,vc,ab,ac,bc⟩
  have sub : ({a,b,c} : Finset V) ⊆ univ.bipartiteAbove (Pay G) v := by
    intro t ht
    refine (mem_bipartiteAbove _).mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact .inl ⟨b,c,p⟩
    · exact .inl ⟨c,a,p.rot⟩
    · exact .inl ⟨a,b,p.rot.rot⟩
  simpa [ab.ne,ac.ne,bc.ne] using card_le_card sub

theorem Irred.send5 [DecidableRel (Pay G)]
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V) (v : V) (dv : G.degree v = 5)
    (L : Finset V) (hl : ∀ t ∈ L, Hit G t v) (n : 1 < L.card) :
    L.card ≤ 1 + (univ.bipartiteAbove (Pay G) v).card := by
  classical
  have send (w : V) (m : Due G v w) : w ∈ univ.bipartiteAbove (Pay G) v :=
    (mem_bipartiteAbove _).mpr ⟨mem_univ _,.inr m⟩
  by_cases g : 2 < L.card
  · obtain ⟨x,xl,y,yl,z,zl,xy,xz,yz⟩ := two_lt_card.mp g
    obtain ⟨b,c,p⟩ := hl x xl
    obtain ⟨d,e,q⟩ := hl y yl
    obtain ⟨i,j,s⟩ := hl z zl
    obtain ⟨db,dc⟩ := p.heavy q s xy xz yz r h hn dv
    have q' := p.align q dv xy xz.symm yz.symm s.low s.xa
    have out := one_lt_card.mpr
      ⟨b,send _ ⟨dv,db,x,y,c,c,xy,p,q'⟩,c,send _ ⟨dv,dc,x,y,b,b,xy,p.flip,q'.flip⟩,p.bc.ne⟩
    have low (t : V) (et : t ∈ L) : G.degree t = 4 := by
      obtain ⟨_,_,w⟩ := hl t et
      exact w.low
    have nb : b ∉ insert c L := by
      intro u
      have := low _ ((mem_insert.mp u).resolve_left p.bc.ne)
      omega
    have nc : c ∉ L := by intro u; have := low _ u; omega
    have sub : insert b (insert c L) ⊆ G.neighborFinset v := by
      intro t ht
      rw [mem_neighborFinset]
      simp only [mem_insert] at ht
      rcases ht with rfl|rfl|et
      · exact p.ab
      · exact p.ac
      · obtain ⟨_,_,m⟩ := hl t et
        exact m.xa.symm
    have le := card_le_card sub
    rw [card_insert_of_notMem nb,card_insert_of_notMem nc,card_neighborFinset_eq_degree] at le
    omega
  obtain ⟨x,xl,y,yl,xy⟩ := one_lt_card.mp n
  obtain ⟨b,c,p⟩ := hl x xl
  obtain ⟨d,e,q⟩ := hl y yl
  obtain ⟨w,dw⟩ := p.due q xy r h hn dv
  have pos := card_pos.mpr (show (univ.bipartiteAbove (Pay G) v).Nonempty from ⟨w,send _ dw⟩)
  omega

theorem Irred.units [DecidableRel (Pay G)] (r : Irred G) (h : Strong G)
    (hn : 8 ≤ Fintype.card V) (v : V) :
    19 + (univ.bipartiteBelow (Pay G) v).card ≤
    4 * G.degree v + (univ.bipartiteAbove (Pay G) v).card := by
  classical
  let L := univ.bipartiteBelow (Pay G) v
  change 19 + L.card ≤ _
  have minD := r.min h (by omega) v
  have info (t : V) (e : t ∈ L) : Pay G t v := ((mem_bipartiteBelow _).mp e).2
  by_cases dv : G.degree v = 4
  · have e : L = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t et
      have := (info t et).le.2
      omega
    have zero : L.card = 0 := by rw [e,card_empty]
    have := r.send4 h hn v dv
    omega
  by_cases d5 : G.degree v = 5
  · by_cases n : 1 < L.card
    · have hit (t : V) (e : t ∈ L) : Hit G t v := by
        rcases info t e with p|⟨_,d,_⟩
        · exact p
        · omega
      have := r.send5 h hn v d5 L hit n
      omega
    omega
  have sub : L ⊆ G.neighborFinset v := fun t e => (G.mem_neighborFinset v t).mpr (info t e).adj.symm
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree] at le
  by_cases d6 : G.degree v = 6
  · have strict : L.card < G.degree v := by
      by_contra! eq
      have same := Finset.eq_of_subset_of_card_le sub (by rwa [card_neighborFinset_eq_degree])
      apply r.heavyEscape h hn d6
      intro z vz
      apply info
      rw [same,mem_neighborFinset]
      exact vz
    omega
  omega

theorem Irred.nineteen (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V) :
    19 * Fintype.card V ≤ 8 * G.edgeFinset.card := by
  classical
  have sum := sum_le_sum (s := univ) (fun v _ => r.units h hn v)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,
    G.sum_degrees_eq_twice_card_edges,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at sum
  omega

theorem Strong.nineteen {W : Type u} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
    (h : Strong J) :
    3 * Fintype.card W ≤ J.edgeFinset.card + 6 ∨ 19 * Fintype.card W ≤ 8 * J.edgeFinset.card := by
  by_cases hn : 8 ≤ Fintype.card W
  · by_cases r : Irred J
    · exact .inr (r.nineteen h hn)
    unfold Irred at r
    push Not at r
    obtain ⟨X,inst,K,dec,lt,le,hk,_⟩ := r
    have ih := Strong.nineteen hk
    omega
  have := h.improved
  omega
termination_by Fintype.card W

theorem forestCut19 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) (hs : 8 * G.edgeFinset.card < 19 * n) :
    ∃ S, IsForestCut G S := by
  by_contra hn
  have hi := (strong_of_no_cut hn).nineteen
  rw [Fintype.card_fin] at hi
  omega

theorem upToEleven (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) (hn : n ≤ 11) :
    ∃ S, IsForestCut G S :=
  forestCut19 n G h (by omega)
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e v : V}

theorem Base.fiveHeavy (p : Base G x v a b)
    (dv : G.degree v = 7) (l : 5 ≤ (group G v).card) : 6 ≤ G.degree a := by
  classical
  have high (t : V) (dt : 5 ≤ G.degree t) (et : G.Adj v t) : t = a ∨ t = b := by
    by_contra! n
    have le := group_bound (G := G) v {t,a,b} (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact ⟨dt,et⟩
      · exact ⟨p.db,p.ab⟩
      · exact ⟨p.dc,p.ac⟩)
    simp [n.1,n.2,p.bc.ne] at le
    omega
  have sub : group G v ⊆ group G a := by
    intro i e
    obtain ⟨j,k,q⟩ := mem_group.mp e
    have f := high j q.db q.ab
    have g := high k q.dc q.ac
    apply mem_group.mpr
    rcases f with rfl|rfl <;> rcases g with rfl|rfl
    · exact (q.bc.ne rfl).elim
    · exact ⟨_,_,q.sw⟩
    · exact ⟨_,_,q.rot.rot⟩
    · exact (q.bc.ne rfl).elim
  have le := group_bound (G := G) a {v,b} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨p.da,p.ab.symm⟩
    · exact ⟨p.dc,p.bc⟩)
  simp [p.ac.ne] at le
  have := card_le_card sub
  omega

theorem Irred.more [DecidableRel (Extra G)] [DecidableRel (Solo G)] (r : Irred G)
    (h : Strong G) (hn : 9 ≤ Fintype.card V) (v : V) (dv : G.degree v = 4) :
    2 ≤ (univ.bipartiteAbove (Extra G) v).card + (univ.bipartiteAbove (Solo G) v).card := by
  classical
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc,da,db,dc⟩ := r.triangle h (by omega) dv
  have p : Base G v a b c := ⟨dv,da,db,dc,va,vb,vc,ab,ac,bc⟩
  let E := univ.bipartiteAbove (Extra G) v
  let S := univ.bipartiteAbove (Solo G) v
  change 2 ≤ E.card + S.card
  have go {x y z : V} (q : Base G v x y z) (dx : 6 ≤ G.degree x) : 2 ≤ E.card + S.card := by
    have ex : x ∈ E := (mem_bipartiteAbove _).mpr ⟨mem_univ _,⟨_,_,q⟩,dx⟩
    by_cases dy : 6 ≤ G.degree y
    · have ey : y ∈ E := (mem_bipartiteAbove _).mpr ⟨mem_univ _,⟨_,_,q.rot⟩,dy⟩
      have := one_lt_card.mpr ⟨x,ex,y,ey,q.ab.ne⟩
      omega
    by_cases dz : 6 ≤ G.degree z
    · have ez : z ∈ E := (mem_bipartiteAbove _).mpr ⟨mem_univ _,⟨_,_,q.rot.rot⟩,dz⟩
      have := one_lt_card.mpr ⟨x,ex,z,ez,q.ac.ne⟩
      omega
    have sx : x ∈ S := (mem_bipartiteAbove _).mpr
      ⟨mem_univ _,dx,y,z,q,le_antisymm (by omega) q.db,le_antisymm (by omega) q.dc⟩
    have := card_pos.mpr (show E.Nonempty from ⟨_,ex⟩)
    have := card_pos.mpr (show S.Nonempty from ⟨_,sx⟩)
    omega
  rcases p.big r h hn with e|e|e
  · exact go p e
  · exact go p.rot e
  · exact go p.rot.rot e

theorem Irred.receive [DecidableRel (Extra G)] [DecidableRel (Solo G)] [DecidableRel (Pay G)]
    (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V) (v : V) (hv : 6 ≤ G.degree v) :
    48 + 2 * (univ.bipartiteBelow (Pay G) v).card + (univ.bipartiteBelow (Extra G) v).card +
      (univ.bipartiteBelow (Solo G) v).card ≤ 10 * G.degree v := by
  classical
  let P := univ.bipartiteBelow (Pay G) v
  let E := univ.bipartiteBelow (Extra G) v
  let S := univ.bipartiteBelow (Solo G) v
  let D := univ.bipartiteBelow (Due G) v
  change 48 + 2 * P.card + E.card + S.card ≤ _
  have eq : P = group G v ∪ D := by
    ext t
    simp [P,D,mem_group,Pay]
  have e : E.card ≤ (group G v).card := card_le_card (fun _ ht =>
    mem_group.mpr (((mem_bipartiteBelow _).mp ht).2.1))
  have s : S.card ≤ (group G v).card := card_le_card (fun _ ht =>
    mem_group.mpr (((mem_bipartiteBelow _).mp ht).2.hit))
  have pc : P.card ≤ (group G v).card + D.card := eq ▸ card_union_le _ _
  by_cases dv : G.degree v = 6
  · have := r.soloIn h hn dv
    change 3 * (group G v).card + 2 * D.card + S.card ≤ 12 at this
    omega
  have sub : P ⊆ G.neighborFinset v :=
    fun z ez => (G.mem_neighborFinset v z).mpr (((mem_bipartiteBelow _).mp ez).2.adj.symm)
  have gp : group G v ⊆ P := by rw [eq]; exact subset_union_left
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree] at le
  have := card_le_card gp
  by_cases d7 : G.degree v = 7
  · by_cases ne : S.Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨_,_,a,b,p,da,_⟩ := (mem_bipartiteBelow _).mp hx
      have bound : (group G v).card < 5 := by
        by_contra! hl
        have := p.fiveHeavy d7 hl
        omega
      omega
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    omega
  omega
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem Irred.twins (r : Irred G) {x a b c : V}
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (dx : 4 ≤ G.degree x) (da : 4 ≤ G.degree a) (non : ¬ H.Adj a x) (db : 5 ≤ G.degree b) (dc : 5 ≤ G.degree c)
    (ge : G ≤ H) (cost : H.edgeFinset.card ≤ G.edgeFinset.card + 1)
    (hs : Strong (H.induce {x,a,b,c}ᶜ)) : False := by
  let U : Set V := {x,a,b,c}ᶜ
  let H1 := H.deleteIncidenceSet x
  let H2 := H1.deleteIncidenceSet a
  let H3 := H2.deleteIncidenceSet b
  let H4 := H3.deleteIncidenceSet c
  have d0 := dx.trans (dmono ge x)
  have d1 : 4 ≤ H1.degree a := by
    have sub : G.neighborSet a ⊆ H1.neighborSet a := by
      intro t e
      have h : H.Adj a t := ge e
      exact deleteIncidenceSet_adj.mpr ⟨h,xa.symm,by rintro rfl; contradiction⟩
    rw [← G.ncard_neighborSet] at da
    rw [← H1.ncard_neighborSet]
    exact da.trans (Set.ncard_le_ncard sub)
  have d2 : 3 ≤ H2.degree b := by
    have f : 5 ≤ H1.degree b + 1 := (db.trans (dmono ge b)).trans (decLower xb.symm)
    have g : H1.degree b ≤ H2.degree b + 1 := decLower ab.symm
    omega
  have d3 : 2 ≤ H3.degree c := by
    have f : 5 ≤ H1.degree c + 1 := (dc.trans (dmono ge c)).trans (decLower xc.symm)
    have g : H1.degree c ≤ H2.degree c + 1 := decLower ac.symm
    have j : H2.degree c ≤ H3.degree c + 1 := decLower bc.symm
    omega
  have e0 : H1.edgeFinset.card + H.degree x = H.edgeFinset.card := ec_dec H x
  have e1 : H2.edgeFinset.card + H1.degree a = H1.edgeFinset.card := ec_dec H1 a
  have e2 : H3.edgeFinset.card + H2.degree b = H2.edgeFinset.card := ec_dec H2 b
  have e3 : H4.edgeFinset.card + H3.degree c = H3.edgeFinset.card := ec_dec H3 c
  have su : H4.support ⊆ U := by
    intro z hz
    obtain ⟨h3,nc⟩ := H3.support_deleteIncidenceSet_subset c hz
    obtain ⟨h2,nb⟩ := H2.support_deleteIncidenceSet_subset b h3
    obtain ⟨h1,na⟩ := H1.support_deleteIncidenceSet_subset a h2
    obtain ⟨_,nx⟩ := H.support_deleteIncidenceSet_subset x h1
    exact fun e => e.elim nx (fun f => f.elim na (fun g => g.elim nb nc))
  have eq : H4.induce U = H.induce U := by
    exact (H3.induce_deleteIncidenceSet_of_notMem (by simp [U] : c ∉ U)).trans
      ((H2.induce_deleteIncidenceSet_of_notMem (by simp [U] : b ∉ U)).trans
      ((H1.induce_deleteIncidenceSet_of_notMem (by simp [U] : a ∉ U)).trans
      (H.induce_deleteIncidenceSet_of_notMem (by simp [U] : x ∉ U))))
  have hc : Fintype.card ↥({x,a,b,c}ᶜ : Set V) = Fintype.card V - 4 := by
    rw [Fintype.card_compl_set,Set.fintypeCard_eq_ncard,
      Set.ncard_insert_of_notMem (by simp [xa,xb,xc]),
      Set.ncard_insert_of_notMem (by simp [ab,ac]),Set.ncard_pair bc]
  have hv := G.degree_lt_card_verts a
  apply r _ (by rw [hc]; omega) _ hs
  rw [hc,← ec_eq eq,card_edgeFinset_induce_of_support_subset su]
  omega
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} {G H : SimpleGraph V} {U : Set V} {x y a b v i j : V}

theorem Strong.twins (h : Strong G) (ge : G ≤ H)
    (cov : ∀ t ∉ U, t = x ∨ t = y ∨ t = a ∨ t = b)
    (uv : v ∈ U) (ui : i ∈ U) (uj : j ∈ U)
    (ea : ∀ t ∈ U, G.Adj a t → t = v ∨ t = i)
    (eb : ∀ t ∈ U, G.Adj b t → t = v ∨ t = j)
    (single : ∀ t ∉ U, ∀ k ∈ U, G.Adj t k → k ≠ v → ∀ l ∈ U, G.Adj t l → l ≠ v → k = l)
    (nxy : ¬G.Adj x y) (vi : H.Adj v i) (ij : i = j ∨ H.Adj i j) :
    Strong (H.induce U) := by
  classical
  apply h.of_lift
  intro S sub ht p hf
  let P := if v ∉ S then p v else if i ∉ S then p i else p j
  let D := {t | t ∉ U ∧ BadAt G U S p t P}
  have goodv : v ∉ S → (p v ↔ P) := fun e => by simp [P,e]
  have goodi : i ∉ S → (p i ↔ P) := by
    intro si
    by_cases sv : v ∉ S
    · exact (hf uv ui sv si vi).symm.trans (goodv sv)
    simp only [P,if_neg sv,if_pos si]
  have goodj (sv : v ∈ S) (sj : j ∉ S) : p j ↔ P := by
    by_cases si : i ∉ S
    · rcases ij with rfl|e
      · exact goodi si
      · exact (hf ui uj si sj e).symm.trans (goodi si)
    simp [P,sv,si]
  have na : a ∉ D := by
    rintro ⟨_,t,ut,st,e,n⟩
    rcases ea _ ut e with rfl|rfl
    · exact n (goodv st)
    · exact n (goodi st)
  have nb (sv : v ∈ S) : b ∉ D := by
    rintro ⟨_,t,ut,st,e,n⟩
    rcases eb _ ut e with rfl|rfl
    · contradiction
    · exact n (goodj sv st)
  have ext (t : V) (et : t ∈ D) (u : V) (su : u ∈ S) (tu : G.Adj t u) : u = v := by
    by_contra un
    obtain ⟨nt,w,uw,sw,tw,n⟩ := et
    have wn : w ≠ v := by rintro rfl; exact n (goodv sw)
    exact sw ((single t nt w uw tw wn u (sub su) tu un).symm ▸ su)
  have leaves (t : V) (et : t ∈ D) (tx : t = x ∨ t = y)
      (u : V) (eu : u ∈ S ∪ D) (tu : G.Adj t u) :
      u = v ∧ v ∈ S ∨ u = b ∧ v ∉ S := by
    rcases eu with su|du
    · have e := ext _ et _ su tu
      exact .inl ⟨e,e ▸ su⟩
    have nn := tu.ne
    have nn' := tu.symm
    rcases cov _ du.1 with rfl|rfl|rfl|eq
    · grind
    · grind
    · contradiction
    · subst u
      exact .inr ⟨rfl,fun sv => nb sv du⟩
  have thin : Thin G (S ∪ D) := by
    intro T st hc
    have nlow (t : V) (et : t ∈ T) (dt : t ∈ D) (tx : t = x ∨ t = y) : False := by
      obtain ⟨u,eu,w,ew,n,f,g⟩ := hc t et
      have := leaves _ dt tx _ (st eu) f
      have := leaves _ dt tx _ (st ew) g
      grind
    apply (ht.anti ge) T _ hc
    intro t et
    apply (st et).resolve_right
    intro dt
    have aux (w : V) (ew : w ∈ T) (dw : w ∈ D) : w = b := by
      rcases cov w dw.1 with rfl|rfl|rfl|e
      · exact (nlow _ ew dw (.inl rfl)).elim
      · exact (nlow _ ew dw (.inr rfl)).elim
      · contradiction
      · exact e
    have e := aux t et dt
    subst t
    obtain ⟨u,eu,w,ew,n,f,g⟩ := hc _ et
    have su := (st eu).resolve_right (fun d => f.ne.symm (aux _ eu d))
    exact nb (ext _ dt _ su f ▸ su) dt
  let q (t : V) := if t ∈ U then p t else P
  have cross (k l : V) (uk : k ∉ U) (ul : l ∈ U)
      (sk : k ∉ S ∪ D) (sl : l ∉ S ∪ D) (e : G.Adj k l) : q k ↔ q l := by
    simp only [q,if_neg uk,if_pos ul]
    symm
    by_contra n
    exact sk (.inr ⟨uk,l,ul,fun f => sl (.inl f),e,n⟩)
  refine ⟨_,q,thin,?_,?_⟩
  · intro k l _ _ sk sl e
    by_cases uk : k ∈ U <;> by_cases ul : l ∈ U
    · simp only [q,if_pos uk,if_pos ul]
      exact hf uk ul (fun f => sk (.inl f)) (fun f => sl (.inl f)) (ge e)
    · exact (cross _ _ ul uk sl sk e.symm).symm
    · exact cross _ _ uk ul sk sl e
    · simp [q,uk,ul]
  · intro t ut st
    exact ⟨fun e => (e.resolve_left st).1 ut, by simp [q,ut]⟩
end FC
open SimpleGraph Arxiv.«2409.17724»
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b v i j : V}

theorem Base.commonPort (p : Base G x a b v) (q : Base G y a b v)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (pa : Port G a b v x y i) (ni : ¬G.Adj v i)
    (xi : G.Adj x i) (yi : G.Adj y i) : False := by
  have fx := exhaust4 p.low p.xa p.xb p.xc xi p.ab.ne p.ac.ne pa.e.ne p.bc.ne pa.nb.symm pa.nc.symm
  have fy := exhaust4 q.low q.xa q.xb q.xc yi q.ab.ne q.ac.ne pa.e.ne q.bc.ne pa.nb.symm pa.nc.symm
  have ht : Thin G {v,i,b} := by
    apply (Thin.two G i b).insert_leaf
    intro s es e t et f
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    grind
  apply h.smallBoundary hn {x,y,a} _ ⟨x,by simp⟩ ht
  · intro z ez
    have := p.xb.ne
    have := p.xc.ne
    have := q.xb.ne
    have := q.xc.ne
    have := xi.ne
    have := yi.ne
    have := pa.e.ne
    have := p.ab.ne
    have := p.ac.ne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ez ⊢
    grind
  · grw [Set.ncard_union_le]
    repeat grw [Set.ncard_insert_le]
    simp
  · intro z ez t e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez ⊢
    rcases ez with rfl|rfl|rfl
    · have := fx _ e
      tauto
    · have := fy _ e
      tauto
    · have := pa.only _ e
      tauto

theorem Base.ports (p : Base G x a b v) (q : Base G y a b v)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (pa : Port G a b v x y i) (pb : Port G b a v x y j)
    (ni : ¬G.Adj v i) (nj : ¬G.Adj v j) : G.Adj i j := by
  by_contra ij
  have ht : Thin G {x,y,v} := by
    apply (Thin.two G y v).insert_leaf
    intro s es e t et f
    have := p.nonadj q r h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at es et
    grind
  have hs : Thin G (({x,y,v} : Set V) ∪ {i,j}) := by
    apply thinLeafSet ht
    intro z ez s es zs t et zt
    have f := p.commonPort q r h hn pa ni
    have g := p.sw.commonPort q.sw r h hn pb nj
    have := zs.symm
    have := zt.symm
    have := zs.ne
    have := zt.ne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez es et
    grind
  apply h.smallBoundary hn {a,b} _ ⟨a,by simp⟩ hs
  · intro z ez
    have := p.xa.ne
    have := p.xb.ne
    have := q.xa.ne
    have := q.xb.ne
    have := p.ac.ne
    have := p.bc.ne
    have := pa.e.ne
    have := pa.nb
    have := pb.e.ne
    have := pb.nb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez ⊢
    grind
  · repeat grw [Set.ncard_union_le]
    repeat grw [Set.ncard_insert_le]
    simp
  · intro z ez t e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_union] at ez ⊢
    rcases ez with rfl|rfl
    · have := pa.only _ e
      tauto
    · have := pb.only _ e
      tauto

theorem Base.twinReduce {H : SimpleGraph V} [DecidableRel H.Adj] (p : Base G x a b v)
    (q : Base G y a b v) (xy : x ≠ y) (r : Irred G) (h : Strong G)
    (pa : Port G a b v x y i) (pb : Port G b a v x y j)
    (ge : G ≤ H) (cost : H.edgeFinset.card ≤ G.edgeFinset.card + 1)
    (non : ¬ H.Adj y x) (vi : H.Adj v i) (ij : i = j ∨ H.Adj i j) : False := by
  classical
  let U : Set V := {x,y,a,b}ᶜ
  have uv : v ∈ U := by simp [U,p.xc.ne.symm,q.xc.ne.symm,p.ac.ne.symm,p.bc.ne.symm]
  have ui : i ∈ U := by simp [U,pa.nx,pa.ny,pa.e.ne.symm,pa.nb]
  have uj : j ∈ U := by simp [U,pb.nx,pb.ny,pb.e.ne.symm,pb.nb]
  have cov : ∀ t ∉ U, t = x ∨ t = y ∨ t = a ∨ t = b := by
    simp only [U,Set.mem_compl_iff,not_not,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have ea (t : V) (ut : t ∈ U) (at' : G.Adj a t) : t = v ∨ t = i := by
    have := pa.only _ at'
    simp only [U,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at ut
    tauto
  have eb (t : V) (ut : t ∈ U) (bt : G.Adj b t) : t = v ∨ t = j := by
    have := pb.only _ bt
    simp only [U,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at ut
    tauto
  have single : ∀ t ∉ U, ∀ k ∈ U, G.Adj t k → k ≠ v → ∀ l ∈ U,
      G.Adj t l → l ≠ v → k = l := by
    intro t nt k uk tk nk l ul tl nl
    rcases cov _ nt with e|e|e|e <;> subst t
    · simp only [U,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at uk ul
      exact p.single tk tl (by tauto) (by tauto) nk (by tauto) (by tauto) nl
    · simp only [U,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at uk ul
      exact q.single tk tl (by tauto) (by tauto) nk (by tauto) (by tauto) nl
    · exact ((ea _ uk tk).resolve_left nk).trans ((ea _ ul tl).resolve_left nl).symm
    · exact ((eb _ uk tk).resolve_left nk).trans ((eb _ ul tl).resolve_left nl).symm
  have hh := h.twins ge cov uv ui uj ea eb single (p.nonadj q r h) vi ij
  exact r.twins xy p.xa.ne p.xb.ne q.xa.ne q.xb.ne p.ab.ne p.low.ge q.low.ge non p.da p.db ge cost hh

theorem Base.noTwins (p : Base G x a b v) (q : Base G y a b v) (xy : x ≠ y)
    (r : Irred G) (h : Strong G) (hn : 8 ≤ Fintype.card V)
    (da : G.degree a = 5) (db : G.degree b = 5) : False := by
  classical
  obtain ⟨i,pa⟩ := p.port q xy da
  obtain ⟨j,pb⟩ := p.sw.port q.sw xy db
  have n : ¬G.Adj y x := fun e => p.nonadj q r h e.symm
  have nn (u w : V) (ux : u ≠ x) (uy : u ≠ y) : ¬(G ⊔ edge u w).Adj y x := by
    rw [sup_adj,edge_adj]
    grind
  by_cases ij : i = j
  · subst j
    have vi : (G ⊔ edge v i).Adj v i :=
      .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,pa.nc.symm⟩)
    exact p.twinReduce (H := G ⊔ edge v i) q xy r h pa pb le_sup_left (add_cost pa.nc.symm rfl)
      (nn _ _ p.xc.ne.symm q.xc.ne.symm) vi (.inl rfl)
  have e : (G ⊔ edge i j).Adj i j :=
    .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ij⟩)
  by_cases vi : G.Adj v i
  · exact p.twinReduce (H := G ⊔ edge i j) q xy r h pa pb le_sup_left (add_cost ij rfl)
      (nn _ _ pa.nx pa.ny) (.inl vi) (.inr e)
  by_cases vj : G.Adj v j
  · exact p.sw.twinReduce (H := G ⊔ edge i j) q.sw xy r h pb pa le_sup_left (add_cost ij rfl)
      (nn _ _ pa.nx pa.ny) (.inl vj) (.inr e.symm)
  exact p.twinReduce (H := G ⊔ edge v i) q xy r h pa pb le_sup_left (add_cost pa.nc.symm rfl)
    (nn _ _ p.xc.ne.symm q.xc.ne.symm)
    (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,pa.nc.symm⟩))
    (.inr (.inl (p.ports q r h hn pa pb vi vj)))
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e v : V}

def Bonus (G : SimpleGraph V) [DecidableRel G.Adj] (x v : V) :=
  6 ≤ G.degree v ∧ ∃ a, G.degree a = 5 ∧ Arm G v x a

theorem Bonus.hit (m : Bonus G x v) : Hit G x v := by
  obtain ⟨_,a,_,f⟩ := m
  exact f.hit

theorem Base.unsaturated (p : Base G x v a b) (q : Base G y v c d)
    (l : G.degree v ≤ (group G v).card + 3) :
    Arm G v y a ∨ Arm G v y b := by
  classical
  by_contra! n
  have ca : c ≠ a := by rintro rfl; exact n.1 ⟨_,q⟩
  have cb : c ≠ b := by rintro rfl; exact n.2 ⟨_,q⟩
  have da : d ≠ a := by rintro rfl; exact n.1 ⟨_,q.flip⟩
  have db : d ≠ b := by rintro rfl; exact n.2 ⟨_,q.flip⟩
  have le := group_bound (G := G) v {c,d,a,b} (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨q.db,q.ab⟩
    · exact ⟨q.dc,q.ac⟩
    · exact ⟨p.db,p.ab⟩
    · exact ⟨p.dc,p.ac⟩)
  simp [ca,cb,da,db,p.bc.ne,q.bc.ne] at le
  omega

theorem Base.uniqueArm (p : Base G x v a b) (da : G.degree a = 5) (db : G.degree b = 5)
    (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V)
    {j k : V} (jx : j ≠ x) (kx : k ≠ x) (ej : Arm G v j a) (ek : Arm G v k a) : j = k := by
  obtain ⟨c,q⟩ := ej
  obtain ⟨d,s⟩ := ek
  by_contra jk
  have := (p.sw.heavy q.sw s.sw jx.symm kx.symm jk r h (by omega) da).2
  omega

theorem Base.soloLimit [DecidableRel (Due G)] (p : Base G x v a b)
    (da : G.degree a = 5) (db : G.degree b = 5)
    (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V)
    (dv : 6 ≤ G.degree v) (l : G.degree v ≤ (group G v).card + 3) :
    (group G v).card ≤ 3 ∧
    (group G v).card ≤ 1 + (univ.bipartiteBelow (Due G) v).card := by
  classical
  let L := group G v
  let D := univ.bipartiteBelow (Due G) v
  let R (y z : V) := Arm G v y z
  let A := ({a,b} : Finset V) ∩ D
  have left (y : V) (ey : y ∈ L.erase x) : 1 ≤ (A.bipartiteAbove R y).card := by
    obtain ⟨yx,et⟩ := mem_erase.mp ey
    obtain ⟨c,d,q⟩ := mem_group.mp et
    rcases p.unsaturated q l with m|m
    · obtain ⟨i,f⟩ := m
      have due : Due G a v := ⟨da,dv,x,y,b,i,yx.symm,p.sw,f.sw⟩
      exact card_pos.mpr ⟨a,(mem_bipartiteAbove _).mpr ⟨mem_inter.mpr ⟨by simp,
        (mem_bipartiteBelow _).mpr ⟨mem_univ _,due⟩⟩,i,f⟩⟩
    · obtain ⟨i,f⟩ := m
      have due : Due G b v := ⟨db,dv,x,y,a,i,yx.symm,p.flip.sw,f.sw⟩
      exact card_pos.mpr ⟨b,(mem_bipartiteAbove _).mpr ⟨mem_inter.mpr ⟨by simp,
        (mem_bipartiteBelow _).mpr ⟨mem_univ _,due⟩⟩,i,f⟩⟩
  have right (z : V) (ez : z ∈ A) : ((L.erase x).bipartiteBelow R z).card ≤ 1 := by
    apply card_le_one.mpr
    intro j ej k ek
    obtain ⟨jj,fj⟩ := (mem_bipartiteBelow _).mp ej
    obtain ⟨kk,fk⟩ := (mem_bipartiteBelow _).mp ek
    have jx := (mem_erase.mp jj).1
    have kx := (mem_erase.mp kk).1
    have e := (mem_inter.mp ez).1
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact p.uniqueArm da db r h hn jx kx fj fk
    · exact p.flip.uniqueArm db da r h hn jx kx fj fk
  have lo := sum_le_sum left
  have hi := sum_le_sum right
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at lo
  have le := lo.trans hi
  have xl : x ∈ L := mem_group.mpr ⟨_,_,p⟩
  simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem xl] at le
  have le1 : A.card ≤ D.card := card_le_card inter_subset_right
  have le2 : A.card ≤ 2 := (card_le_card (show A ⊆ {a,b} from inter_subset_left)).trans (by simp [p.bc.ne])
  change L.card ≤ 3 ∧ L.card ≤ 1 + D.card
  omega
end FC
open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y a b c d e v : V}

theorem Due.both [DecidableEq V] (m : Due G a v) (eq : group G v = {x,y}) :
    Arm G v x a ∧ Arm G v y a := by
  obtain ⟨i,j,n,fi,fj⟩ := m.arms
  have ie := mem_group.mpr fi.hit
  have je := mem_group.mpr fj.hit
  rw [eq,mem_insert,mem_singleton] at ie je
  grind

theorem Arm.base (p : Arm G v x a) (q : Arm G v x b) (ab : a ≠ b)
    (r : Irred G) (h : Strong G) : Base G x a b v := by
  obtain ⟨t,e⟩ := p
  obtain ⟨u,f⟩ := q
  have eq := (e.partner f r h).resolve_left ab.symm
  subst t
  exact e.rot

theorem Irred.sparsity [DecidableRel (Due G)] (r : Irred G) (h : Strong G)
    (hn : 9 ≤ Fintype.card V) (l : (group G v).card = 2) :
    (univ.bipartiteBelow (Due G) v).card ≤ 1 := by
  classical
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp l
  apply card_le_one.mpr
  intro a ea b eb
  by_contra ab
  have ma := ((mem_bipartiteBelow _).mp ea).2
  have mb := ((mem_bipartiteBelow _).mp eb).2
  obtain ⟨ia,ja⟩ := ma.both e
  obtain ⟨ib,jb⟩ := mb.both e
  exact (ia.base ib ab r h).noTwins (ja.base jb ab r h) n r h (by omega) ma.1 mb.1

theorem group_limit {v : V} (dv : 6 ≤ G.degree v) :
    (group G v).card + 2 ≤ G.degree v := by
  classical
  by_cases hl : (group G v).Nonempty
  · obtain ⟨x,hx⟩ := hl
    obtain ⟨a,b,p⟩ := mem_group.mp hx
    have le := group_bound (G := G) v {a,b} (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨p.db,p.ab⟩
      · exact ⟨p.dc,p.ac⟩)
    simpa [p.bc.ne] using le
  rw [not_nonempty_iff_eq_empty.mp hl,card_empty]
  omega

theorem Irred.cap29 [DecidableRel (Extra G)] [DecidableRel (Solo G)] [DecidableRel (Pay G)]
    [DecidableRel (Bonus G)] (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V)
    (v : V) (hv : 6 ≤ G.degree v) :
    87 + 3 * (univ.bipartiteBelow (Pay G) v).card + 2 * (univ.bipartiteBelow (Extra G) v).card +
      (univ.bipartiteBelow (Bonus G) v).card + 3 * (univ.bipartiteBelow (Solo G) v).card ≤
      18 * G.degree v := by
  classical
  let P := univ.bipartiteBelow (Pay G) v
  let E := univ.bipartiteBelow (Extra G) v
  let S := univ.bipartiteBelow (Solo G) v
  let B := univ.bipartiteBelow (Bonus G) v
  let D := univ.bipartiteBelow (Due G) v
  change 87 + 3 * P.card + 2 * E.card + B.card + 3 * S.card ≤ _
  have eq : P = group G v ∪ D := by
    ext t
    simp [P,D,mem_group,Pay]
  have e : E.card ≤ (group G v).card := card_le_card (fun _ ht =>
    mem_group.mpr (((mem_bipartiteBelow _).mp ht).2.1))
  have s : S.card ≤ (group G v).card := card_le_card (fun _ ht =>
    mem_group.mpr (((mem_bipartiteBelow _).mp ht).2.hit))
  have b : B.card ≤ (group G v).card := card_le_card (fun _ ht =>
    mem_group.mpr (((mem_bipartiteBelow _).mp ht).2.hit))
  have pc : P.card ≤ (group G v).card + D.card := eq ▸ card_union_le _ _
  have solo (pos : 0 < S.card) (l : G.degree v ≤ (group G v).card + 3) :
      (group G v).card ≤ 3 ∧ (group G v).card ≤ 1 + D.card := by
    obtain ⟨t,et⟩ := card_pos.mp pos
    obtain ⟨_,_,a,c,p,da,dc⟩ := (mem_bipartiteBelow _).mp et
    exact p.soloLimit da dc r h hn hv l
  have sub : P ⊆ G.neighborFinset v :=
    fun z ez => (G.mem_neighborFinset v z).mpr (((mem_bipartiteBelow _).mp ez).2.adj.symm)
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree] at le
  have gl := group_limit hv
  by_cases d6 : G.degree v = 6
  · have c : (group G v).card + D.card ≤ 4 := r.six h hn d6
    have dd : D.card ≤ (group G v).card := due_le r h v
    have d2 : (group G v).card = 2 → D.card ≤ 1 := r.sparsity h hn
    have s3 : 3 ≤ (group G v).card → S.card = 0 := by
      intro l
      by_contra! pos
      have := solo (by omega) (by omega)
      omega
    have b4 : (group G v).card = 4 → B.card = 0 := by
      intro l
      by_contra! pos
      obtain ⟨t,et⟩ := card_pos.mp (show 0 < B.card by omega)
      obtain ⟨_,_,a,da,c,p⟩ := (mem_bipartiteBelow _).mp et
      have := p.fourHeavy d6 l
      omega
    omega
  by_cases d7 : G.degree v = 7
  · by_cases big : 4 ≤ (group G v).card
    · have zero : S.card = 0 := by
        by_contra! nz
        have := solo (by omega) (by omega)
        omega
      omega
    omega
  by_cases d8 : G.degree v = 8
  · by_cases big : 5 ≤ (group G v).card
    · have zero : S.card = 0 := by
        by_contra! nz
        have := solo (by omega) (by omega)
        omega
      omega
    omega
  omega
end FC

open SimpleGraph Arxiv.«2409.17724» Finset
namespace FC
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Irred.more29 [DecidableRel (Extra G)] [DecidableRel (Solo G)] [DecidableRel (Bonus G)]
    (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V) (v : V) (dv : G.degree v = 4) :
    6 ≤ 2 * (univ.bipartiteAbove (Extra G) v).card + (univ.bipartiteAbove (Bonus G) v).card +
      3 * (univ.bipartiteAbove (Solo G) v).card := by
  classical
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc,da,db,dc⟩ := r.triangle h (by omega) dv
  have p : Base G v a b c := ⟨dv,da,db,dc,va,vb,vc,ab,ac,bc⟩
  let E := univ.bipartiteAbove (Extra G) v
  let S := univ.bipartiteAbove (Solo G) v
  let B := univ.bipartiteAbove (Bonus G) v
  change 6 ≤ 2 * E.card + B.card + 3 * S.card
  have ext {x y z : V} (q : Base G v x y z) (dx : 6 ≤ G.degree x) : x ∈ E :=
    (mem_bipartiteAbove _).mpr ⟨mem_univ _,⟨_,_,q⟩,dx⟩
  have bon {x y z : V} (q : Base G v x y z) (dx : 6 ≤ G.degree x)
      (dy : G.degree y = 5) : x ∈ B :=
    (mem_bipartiteAbove _).mpr ⟨mem_univ _,dx,y,dy,z,q⟩
  have mix {x y z : V} (q : Base G v x y z) (dx : 6 ≤ G.degree x)
      (dy : G.degree y = 5) : 6 ≤ 2 * E.card + B.card + 3 * S.card := by
    have ex := ext q dx
    have bx := bon q dx dy
    by_cases dz : 6 ≤ G.degree z
    · have ez := ext q.rot.rot dz
      have bz := bon q.rot.rot.flip dz dy
      have := one_lt_card.mpr ⟨_,ex,_,ez,q.ac.ne⟩
      have := one_lt_card.mpr ⟨_,bx,_,bz,q.ac.ne⟩
      omega
    have sx : x ∈ S := (mem_bipartiteAbove _).mpr
      ⟨mem_univ _,dx,y,z,q,dy,le_antisymm (by omega) q.dc⟩
    have := card_pos.mpr (show E.Nonempty from ⟨_,ex⟩)
    have := card_pos.mpr (show B.Nonempty from ⟨_,bx⟩)
    have := card_pos.mpr (show S.Nonempty from ⟨_,sx⟩)
    omega
  have go {x y z : V} (q : Base G v x y z) (dx : 6 ≤ G.degree x) :
      6 ≤ 2 * E.card + B.card + 3 * S.card := by
    by_cases dy : 6 ≤ G.degree y
    · by_cases dz : 6 ≤ G.degree z
      · have sub : ({x,y,z} : Finset V) ⊆ E := by
          intro t ht
          simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl|rfl|rfl
          · exact ext q dx
          · exact ext q.rot dy
          · exact ext q.rot.rot dz
        have le : 3 ≤ E.card := by simpa [q.ab.ne,q.ac.ne,q.bc.ne] using card_le_card sub
        omega
      exact mix q.flip dx (le_antisymm (by omega) q.dc)
    exact mix q dx (le_antisymm (by omega) q.db)
  rcases p.big r h hn with e|e|e
  · exact go p e
  · exact go p.rot e
  · exact go p.rot.rot e

theorem Irred.balance29 [DecidableRel (Extra G)] [DecidableRel (Solo G)] [DecidableRel (Pay G)]
    [DecidableRel (Bonus G)] (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V)
    (v : V) :
    87 + 3 * (univ.bipartiteBelow (Pay G) v).card + 2 * (univ.bipartiteBelow (Extra G) v).card +
      (univ.bipartiteBelow (Bonus G) v).card + 3 * (univ.bipartiteBelow (Solo G) v).card ≤
      18 * G.degree v + 3 * (univ.bipartiteAbove (Pay G) v).card +
      2 * (univ.bipartiteAbove (Extra G) v).card + (univ.bipartiteAbove (Bonus G) v).card +
      3 * (univ.bipartiteAbove (Solo G) v).card := by
  classical
  by_cases high : 6 ≤ G.degree v
  · have := r.cap29 h hn v high
    omega
  have e : univ.bipartiteBelow (Extra G) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun t et => high (((mem_bipartiteBelow _).mp et).2.2)
  have s : univ.bipartiteBelow (Solo G) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun t et => high (((mem_bipartiteBelow _).mp et).2.1)
  have b : univ.bipartiteBelow (Bonus G) v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun t et => high (((mem_bipartiteBelow _).mp et).2.1)
  rw [e,s,b,card_empty]
  have low := r.min h (by omega) v
  have old := r.units h (by omega) v
  by_cases d4 : G.degree v = 4
  · have := r.more29 h hn v d4
    omega
  omega

theorem Irred.count29 (r : Irred G) (h : Strong G) (hn : 9 ≤ Fintype.card V) :
    29 * Fintype.card V ≤ 12 * G.edgeFinset.card := by
  classical
  have sum := sum_le_sum (s := univ) (fun v _ => r.balance29 h hn v)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum,
    G.sum_degrees_eq_twice_card_edges,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at sum
  omega

theorem Strong.count29 {W : Type u} [Fintype W] {J : SimpleGraph W} [DecidableRel J.Adj]
    (h : Strong J) :
    3 * Fintype.card W ≤ J.edgeFinset.card + 6 ∨ 29 * Fintype.card W ≤ 12 * J.edgeFinset.card := by
  by_cases hn : 9 ≤ Fintype.card W
  · by_cases r : Irred J
    · exact .inr (r.count29 h hn)
    unfold Irred at r
    push Not at r
    obtain ⟨X,inst,K,dec,lt,le,hk,_⟩ := r
    have ih := Strong.count29 hk
    omega
  have := h.nineteen
  omega
termination_by Fintype.card W

theorem forestCut29 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) (hs : 12 * G.edgeFinset.card < 29 * n) :
    ∃ S, IsForestCut G S := by
  by_contra hn
  have hi := (strong_of_no_cut hn).count29
  rw [Fintype.card_fin] at hi
  omega
end FC

namespace FC
open SimpleGraph Arxiv.«2409.17724»

theorem forestCut_large {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 11 ≤ n) (hs : 12 * G.edgeFinset.card < 29 * n) : ∃ S, IsForestCut G S :=
  forestCut29 n G (by omega) hs

theorem forestCut_small {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : n ≤ 11) (h : G.edgeFinset.card + 6 < 3 * n) : ∃ S, IsForestCut G S :=
  forestCut29 n G h (by omega)

theorem forestCut_recovers19 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 4 ≤ n) (h : 8 * G.edgeFinset.card + 28 < 19 * n) : ∃ S, IsForestCut G S :=
  forestCut29 n G (by omega) (by omega)

end FC
