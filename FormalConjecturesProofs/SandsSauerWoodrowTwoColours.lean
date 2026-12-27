/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Ke Zhang.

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
# Monochromatic reachability in 3-coloured tournaments with at most two colours per vertex

Matches `FormalConjectures/Other/SandsSauerWoodrow.lean:172` at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace Digraph

def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SandsSauerWoodrow

variable {V C : Type*}

def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

def HasRainbowTriangle (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    c x y ≠ c y z ∧ c y z ≠ c z x ∧ c z x ≠ c x y

end SandsSauerWoodrow

/-!
# Monochromatic reachability with a missing colour at each vertex

Label each vertex by one missing colour and keep the arcs joining distinct
labels. Every walk in this smaller graph can be replaced by a monochromatic
one. Indeed a change of colour allows a shortcut, since a directed triangle
on three distinct labels would be rainbow.

Choose a vertex maximal for reachability in the smaller graph. It reaches
all vertices of other labels. Let S consist of all vertices of its own label
that also reach every other label. Every vertex in S reaches every vertex
outside S in the smaller graph. Within S we use the two available colours
and a finite maximality argument for two transitive relations.
-/

open SandsSauerWoodrow Relation

namespace LocalPalette

variable {V : Type}

/-- In a finite nonempty set we can pick a vertex whose forward set under a
reflexive transitive relation is maximal. -/
theorem maximalForward [Fintype V] (S : V → Prop) (hne : ∃ x, S x)
    (R : V → V → Prop) (hr : ∀ x, R x x)
    (ht : ∀ ⦃x y z⦄, R x y → R y z → R x z) :
    ∃ x, S x ∧ ∀ y, S y → R y x → R x y := by
  classical
  let F (x : V) := Finset.univ.filter (R x)
  have mem (x y : V) : y ∈ F x ↔ R x y := by simp [F]
  have hs : (Finset.univ.filter S).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (fun x => (F x).card) hs
  refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
  intro y hy hyx
  have sub : F x ⊆ F y := by
    intro z hz
    exact (mem y z).mpr (ht hyx ((mem x z).mp hz))
  have heq : F x = F y := Finset.eq_of_subset_of_card_le sub
    (hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))
  apply (mem x y).mp
  rw [heq]
  exact (mem y y).mpr (hr y)

/-- Two reflexive transitive relations that together compare every pair
in a finite nonempty set have a common source for their union. -/
theorem twoRelations [Fintype V] (S : V → Prop) (hne : ∃ x, S x)
    (R B : V → V → Prop)
    (hr : ∀ x, R x x) (rt : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (hb : ∀ x, B x x) (bt : ∀ ⦃x y z⦄, B x y → B y z → B x z)
    (cover : ∀ x y, S x → S y → ¬ (R x y ∨ B x y) → R y x ∨ B y x) :
    ∃ x, S x ∧ ∀ y, S y → R x y ∨ B x y := by
  -- Restrict to vertices which can return every incoming red path in some colour.
  let T (x : V) := S x ∧ ∀ z, S z → R z x → R x z ∨ B x z
  have hT : ∃ x, T x := by
    obtain ⟨x, hx, hm⟩ := maximalForward S hne R hr rt
    exact ⟨x, hx, fun z hz hzx => Or.inl (hm z hz hzx)⟩
  obtain ⟨x, hx, hm⟩ := maximalForward T hT B hb bt
  refine ⟨x, hx.1, ?_⟩
  intro w hw
  by_contra hwx
  -- Choose a red-maximal vertex among those missed by x.
  let U (y : V) := S y ∧ ¬ (R x y ∨ B x y)
  obtain ⟨y, hy, hn⟩ := maximalForward U ⟨w, hw, hwx⟩ R hr rt
  have hyx : B y x := (cover x y hx.1 hy.1 hy.2).resolve_left
    (fun h => hy.2 (hx.2 y hy.1 h))
  have hyt : T y := by
    refine ⟨hy.1, ?_⟩
    intro z hz hzy
    by_cases h : R x z ∨ B x z
    · have hxz : B x z := h.resolve_left (fun r => hy.2 (.inl (rt r hzy)))
      exact .inr (bt hyx hxz)
    · exact .inl (hn z ⟨hz, h⟩ hzy)
  exact hy.2 (.inr (hm y hyt hyx))

/-- The third colour is determined by the other two. -/
theorem thirdUnique : ∀ a b i j : Fin 3, a ≠ b → i ≠ a → i ≠ b →
    j ≠ a → j ≠ b → i = j := by decide

variable {G : Digraph V} {c : V → V → Fin 3} {m : V → Fin 3}
    {x y z : V}

/-- The label of each vertex is a colour missing on all its incident arcs. -/
def Missing (G : Digraph V) (c : V → V → Fin 3) (m : V → Fin 3) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → c a b ≠ m a ∧ c a b ≠ m b

/-- Keep only the arcs joining different labels. -/
def Cross (G : Digraph V) (m : V → Fin 3) (a b : V) : Prop :=
  G.Adj a b ∧ m a ≠ m b

/-- On three distinct labels a directed triangle would be rainbow. -/
theorem crossShortcut (hG : G.IsTournament) (hc : ¬ HasRainbowTriangle G c)
    (hm : Missing G c m) (hxy : Cross G m x y) (hyz : Cross G m y z)
    (hxz : m x ≠ m z) : Cross G m x z := by
  have ne : x ≠ z := fun e => hxz (congrArg m e)
  refine ⟨(hG.2 x z ne).mpr ?_, hxz⟩
  intro hzx
  have e₁ := thirdUnique _ _ _ _ hxy.2 (hm hxy.1).1 (hm hxy.1).2 hxz.symm hyz.2.symm
  have e₂ := thirdUnique _ _ _ _ hyz.2 (hm hyz.1).1 (hm hyz.1).2 hxy.2 hxz
  have e₃ := thirdUnique _ _ _ _ hxz.symm (hm hzx).1 (hm hzx).2 hyz.2 hxy.2.symm
  apply hc
  refine ⟨x, y, z, fun e => hxy.2 (congrArg m e), fun e => hyz.2 (congrArg m e),
    ne.symm, hxy.1, hyz.1, hzx, ?_⟩
  rw [e₁, e₂, e₃]
  exact ⟨hxz.symm, hxy.2, hyz.2⟩

/-- If z misses the colour of a whole cross-arc path and its last vertex
points to z, every vertex on the path points to z. -/
theorem crossCollapse (hG : G.IsTournament) (hc : ¬ HasRainbowTriangle G c)
    (hm : Missing G c m)
    (hxy : ReflTransGen (fun a b => Cross G m a b ∧ c a b = m z) x y)
    (hyz : Cross G m y z) : Cross G m x z := by
  induction hxy using ReflTransGen.head_induction_on with
  | refl => exact hyz
  | head hab _ ih =>
    apply crossShortcut hG hc hm hab.1 ih
    exact fun e => (hm hab.1.1).1 (hab.2.trans e.symm)

/-- A walk of cross arcs can be replaced by a monochromatic walk. Each
change of colour lets us collapse the preceding monochromatic segment. -/
theorem crossReach (hG : G.IsTournament) (hc : ¬ HasRainbowTriangle G c)
    (hm : Missing G c m) (h : ReflTransGen (Cross G m) x y) :
    MonoReachable G c x y := by
  have aux : ∃ i, i ≠ m y ∧
      ReflTransGen (fun a b => Cross G m a b ∧ c a b = i) x y := by
    induction h with
    | refl =>
      have hex : ∀ j : Fin 3, ∃ i, i ≠ j := by decide
      obtain ⟨i, hi⟩ := hex (m x)
      exact ⟨i, hi, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨i, hi, path⟩ := ih
      have hcol := hm hab.1
      by_cases e : i = c a b
      · subst i
        exact ⟨c a b, hcol.2, path.tail ⟨hab, rfl⟩⟩
      · have he : i = m b := by
          by_contra hne
          exact e (thirdUnique _ _ _ _ hab.2 hi hne hcol.1 hcol.2)
        subst i
        have hxb := crossCollapse hG hc hm path hab
        -- The shortcut may use a different colour from the last edge.
        exact ⟨c x b, (hm hxb.1).2, .single ⟨hxb, rfl⟩⟩
  obtain ⟨i, _, path⟩ := aux
  exact ⟨i, ReflTransGen.mono (fun _ _ he => ⟨he.1.1, he.2⟩) _ _ path⟩

/-- On any nonempty set of vertices with a common missing colour, the two
remaining colours suffice. The paths are allowed to leave the set. -/
theorem sameLabelSource [Fintype V] (hG : G.IsTournament) (hm : Missing G c m)
    (S : V → Prop) (hne : ∃ x, S x) (j : Fin 3) (hj : ∀ x, S x → m x = j) :
    ∃ x, S x ∧ ∀ y, S y → MonoReachable G c x y := by
  have colors : ∀ k : Fin 3, ∃ r b : Fin 3, ∀ i : Fin 3, i ≠ k → i = r ∨ i = b := by
    decide
  obtain ⟨r, b, hrb⟩ := colors j
  let P (i : Fin 3) := ReflTransGen (fun a d => G.Adj a d ∧ c a d = i)
  have edge (x y : V) (hx : S x) (hxy : G.Adj x y) : P r x y ∨ P b x y := by
    have ne : c x y ≠ j := (hj x hx) ▸ (hm hxy).1
    rcases hrb _ ne with h | h
    · exact .inl (.single ⟨hxy, h⟩)
    · exact .inr (.single ⟨hxy, h⟩)
  have cover (x y : V) (hx : S x) (hy : S y) (h : ¬ (P r x y ∨ P b x y)) :
      P r y x ∨ P b y x := by
    have ne : y ≠ x := by
      rintro rfl
      exact h (.inl .refl)
    exact edge y x hy ((hG.2 y x ne).mpr fun e => h (edge x y hx e))
  obtain ⟨x, hx, reach⟩ := twoRelations S hne (P r) (P b)
    (fun _ => .refl) (fun ⦃_ _ _⦄ h k => h.trans k)
    (fun _ => .refl) (fun ⦃_ _ _⦄ h k => h.trans k) cover
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases reach y hy with h | h
  · exact ⟨r, h⟩
  · exact ⟨b, h⟩

/-- The tournament has a vertex reaching all others by monochromatic walks,
even when the missing colour varies from vertex to vertex. -/
theorem twoColoursAtEachVertex [Fintype V] [Nonempty V]
    (G : Digraph V) (c : V → V → Fin 3) (hG : G.IsTournament)
    (hcyc : ¬ HasRainbowTriangle G c)
    (hv : ∀ x, ∃ i, ∀ y, (G.Adj x y → c x y ≠ i) ∧ (G.Adj y x → c y x ≠ i)) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  choose m h using hv
  have hm : Missing G c m := fun a b e => ⟨(h a b).1 e, (h b a).2 e⟩
  let R := ReflTransGen (Cross G m)
  have reverse (a b : V) (hab : m a ≠ m b) (hn : ¬ R a b) : R b a := by
    have ne : b ≠ a := fun e => hab.symm (congrArg m e)
    have e := (hG.2 b a ne).mpr fun e => hn (.single ⟨e, hab⟩)
    exact .single ⟨e, hab.symm⟩
  -- A maximal vertex for cross-arc reachability reaches every other label.
  obtain ⟨x, _, maxX⟩ := maximalForward (fun _ : V => True)
    ⟨Classical.arbitrary V, trivial⟩ R (fun _ => .refl) (fun ⦃_ _ _⦄ p q => p.trans q)
  let S (a : V) := m a = m x ∧ ∀ b, m b ≠ m x → R a b
  have hx : S x := by
    refine ⟨rfl, fun b hb => ?_⟩
    by_contra hn
    exact hn (maxX b trivial (reverse x b hb.symm hn))
  obtain ⟨v, hvs, inside⟩ := sameLabelSource hG hm S ⟨x, hx⟩ (m x) (fun _ ha => ha.1)
  refine ⟨v, fun w => ?_⟩
  by_cases reach : R v w
  · exact crossReach hG hcyc hm reach
  -- If v misses w by cross arcs, w has the same label and must point
  -- to every vertex of a different label. In particular w belongs to S.
  · have he : m w = m x := by
      by_contra hn
      exact reach (hvs.2 w hn)
    refine inside w ⟨he, fun b hb => ?_⟩
    by_contra hn
    have hw : m w ≠ m b := fun e => hb (e.symm.trans he)
    exact reach ((hvs.2 b hb).trans (reverse w b hw hn))

end LocalPalette

namespace SandsSauerWoodrow

theorem sands_sauer_woodrow.variants.two_colours_at_each_vertex {V : Type} [Fintype V]
    [Nonempty V] (G : Digraph V) (c : V → V → Fin 3) (hG : G.IsTournament)
    (hcyc : ¬ HasRainbowTriangle G c)
    (hv : ∀ x, ∃ i, ∀ y, (G.Adj x y → c x y ≠ i) ∧ (G.Adj y x → c y x ≠ i)) :
    ∃ v, ∀ w, MonoReachable G c v w :=
  LocalPalette.twoColoursAtEachVertex G c hG hcyc hv

end SandsSauerWoodrow
