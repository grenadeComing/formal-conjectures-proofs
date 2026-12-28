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
# Acyclicity of forced incidences in a bipartite graph

The forest size definition comes from Formal Conjectures at d3dbc6f,
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Induced.lean.
The proof below is extracted from the fourth discovery lane. It treats
a subproblem of Written on the Wall II, Conjecture 40. The final wrapper
states the result directly for a minimum feedback vertex set.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

end SimpleGraph

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open SimpleGraph Finset
namespace Wall40

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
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

omit [DecidableEq V] in
theorem lower_f {S : Finset V} (h : (G.induce S).IsAcyclic) :
    S.card ≤ G.largestInducedForestSize := by
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨T, _, ht⟩ => ht ▸ T.card_le_univ⟩
  · exact ⟨S, h, rfl⟩

end Wall40

open SimpleGraph Finset
namespace Wall40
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

end Wall40

open SimpleGraph Finset
namespace Wall40.Flow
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
end Wall40.Flow

namespace Wall40.Flow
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

end Wall40.Flow
open SimpleGraph Finset
namespace Wall40.Flow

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
end Wall40.Flow
open SimpleGraph Finset
namespace Wall40.Flow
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
end Wall40.Flow
open SimpleGraph Finset
namespace Wall40.Flow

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

end Wall40.Flow
open SimpleGraph Finset
namespace Wall40.Flow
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

end Wall40.Flow

open SimpleGraph Finset
namespace Wall40.Flow
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {F D : Finset V} {u v : V}

def Selection (G : SimpleGraph V) (D F : Finset V) (u v : V) (J : V → Finset V) : Prop :=
  (∀ a ∈ D, (J a).card = 2) ∧ (∀ a ∈ D, ∀ y ∈ J a, y ∈ F ∧ G.Adj a y) ∧
    ∀ y ∈ F, load D J y ≤ if y = u ∨ y = v then 1 else 2

def forcedCore (G : SimpleGraph V) (D F : Finset V) (u v : V) : SimpleGraph V where
  Adj x y := (x ∈ D ∧ y ∈ F ∧ x ≠ y ∧ ∀ J, Selection G D F u v J → y ∈ J x) ∨
    (y ∈ D ∧ x ∈ F ∧ y ≠ x ∧ ∀ J, Selection G D F u v J → x ∈ J y)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.2.1 rfl) (fun h => h.2.2.1 rfl)⟩

variable {k : V → Fin 2} {r : Fin 2 → V}

def sides (D : Finset V) (k : V → Fin 2) (i : Fin 2) := D.filter (fun x => k x = i)

theorem combine (hzone : ∀ a ∈ D, ∀ y ∈ F, G.Adj a y → k a = k y)
    (hc : ∀ y ∈ F, cap (r (k y)) y = if y = u ∨ y = v then 1 else 2)
    (J : Fin 2 → V → Finset V)
    (hj : ∀ i, Feasible G (sides D k i) F (r i) (J i)) :
    Selection G D F u v (fun a => J (k a) a) := by
  have hs : ∀ a ∈ D, a ∈ sides D k (k a) := fun a ha => mem_filter.mpr ⟨ha,rfl⟩
  refine ⟨fun a ha => (hj _).two a (hs a ha), fun a ha => (hj _).allowed a (hs a ha), ?_⟩
  intro y hy
  rw [← hc y hy]
  apply le_trans _ ((hj (k y)).bound y hy)
  apply card_le_card
  intro a ha
  obtain ⟨ha, hya⟩ := mem_filter.mp ha
  have he := hzone a ha y hy ((hj _).allowed a (hs a ha) y hya).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,he⟩, by simpa only [← he] using hya⟩

omit [DecidableEq V] in
theorem zone_acyclic (k : V → Fin 2) (L : Fin 2 → SimpleGraph V)
    (ha : ∀ i, (L i).IsAcyclic)
    (h : ∀ x y, H.Adj x y → k x = k y ∧ (L (k x)).Adj x y) : H.IsAcyclic := by
  have const : ∀ {u v}, (p : H.Walk u v) → ∀ z ∈ p.support, k u = k z := by
    intro u v p
    induction p with
    | nil => simp
    | cons e p ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact (h _ _ e).1.trans (ih _ hz)
  intro a p hp
  have hs : ∀ e ∈ p.edges, e ∈ (L (k a)).edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      rw [const p x (p.fst_mem_support_of_mem_edges he)]
      exact (h x y (p.adj_of_mem_edges he)).2
  exact ha (k a) (p.transfer _ hs) (hp.transfer hs)

theorem core_from_sides (hzone : ∀ a ∈ D, ∀ y ∈ F, G.Adj a y → k a = k y)
    (hc : ∀ y ∈ F, cap (r (k y)) y = if y = u ∨ y = v then 1 else 2)
    (hside : ∀ i, (∃ J, Feasible G (sides D k i) F (r i) J) ∧
      (forcedGraph G (sides D k i) F (r i)).IsAcyclic) :
    (∃ J, Selection G D F u v J) ∧ (forcedCore G D F u v).IsAcyclic := by
  classical
  choose J hj using fun i => (hside i).1
  have hsel := combine hzone hc J hj
  refine ⟨⟨_,hsel⟩,?_⟩
  let L := fun i => forcedGraph G (sides D k i) F (r i)
  have aux : ∀ x ∈ D, ∀ y ∈ F, x ≠ y →
      (∀ M, Selection G D F u v M → y ∈ M x) → k x = k y ∧ (L (k x)).Adj x y := by
    intro x hx y hy hne hall
    have he := (hsel.2.1 x hx y (hall (fun a => J (k a) a) hsel)).2
    refine ⟨hzone x hx y hy he, Or.inl ⟨mem_filter.mpr ⟨hx,rfl⟩,hy,hne,?_⟩⟩
    intro M hm
    let J' := Function.update J (k x) M
    have hj' : ∀ i, Feasible G (sides D k i) F (r i) (J' i) := by
      intro i
      by_cases hi : i = k x
      · subst i; simpa [J'] using hm
      · simpa [J', hi] using hj i
    simpa [J'] using hall _ (combine hzone hc J' hj')
  apply zone_acyclic k L (fun i => (hside i).2)
  intro x y e
  rcases e with ⟨hx,hy,hne,h⟩ | ⟨hy,hx,hne,h⟩
  · exact aux x hx y hy hne h
  · obtain ⟨he,hadj⟩ := aux y hy x hx hne h
    exact ⟨he.symm, by rw [← he]; exact hadj.symm⟩

variable [Fintype V]

theorem bipartite_forced_core (hb : G.IsBipartite) (hf : (G.induce F).IsAcyclic)
    (hm : F.card = G.largestInducedForestSize) (_hu : u ∈ F) (_hv : v ∈ F) (e : G.Adj u v) :
    (∃ J, Selection G (univ \ F) F u v J) ∧
      (forcedCore G (univ \ F) F u v).IsAcyclic := by
  obtain ⟨c⟩ := hb
  let k := fun x => if x ∈ F then c x else (1 : Fin 2) - c x
  let r := fun i => if i = c u then u else v
  have hz : ∀ a ∈ univ \ F, ∀ y ∈ F, G.Adj a y → k a = k y := by
    intro a ha y hy h
    have ne := c.valid h
    simp only [k, ite_eq_right (mem_sdiff.mp ha).2, ite_eq_left hy]
    revert ne
    generalize c a = i
    generalize c y = j
    fin_cases i <;> fin_cases j <;> decide
  have hcap : ∀ y ∈ F, cap (r (k y)) y = if y = u ∨ y = v then 1 else 2 := by
    intro y hy
    have hne := c.valid e
    simp only [k, ite_eq_left hy, cap, r]
    split <;> split <;> split <;> grind
  apply core_from_sides hz hcap
  intro i
  have hd : Disjoint (sides (univ \ F) k i) F :=
    Finset.disjoint_left.mpr fun a ha => (mem_sdiff.mp (mem_filter.mp ha).1).2
  have hi : G.IsIndepSet (↑(sides (univ \ F) k i) : Set V) := by
    intro a ha b hb _ e'
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    simp only [k, ite_eq_right (mem_sdiff.mp ha).2, ite_eq_right (mem_sdiff.mp hb).2] at ha' hb'
    exact c.valid e' (sub_right_inj.mp (ha'.trans hb'.symm))
  exact forced_forest hi hd hf hm (r i)
end Wall40.Flow

namespace Wall40.Flow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- A minimum feedback vertex set, with the size condition made explicit. -/
def MinimumFVS (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (↑(univ \ S) : Set V)).IsAcyclic ∧
    ∀ T : Finset V, (G.induce (↑(univ \ T) : Set V)).IsAcyclic → S.card ≤ T.card

/-- Given any edge in the residual forest, feasible selections exist and
the edges common to all feasible selections form a forest. No connectivity
assumption is needed. This does not assert that one selection is acyclic. -/
theorem forced_core_of_minimum_fvs (hb : G.IsBipartite)
    {S : Finset V} (hs : MinimumFVS G S) {u v : V}
    (hu : u ∈ univ \ S) (hv : v ∈ univ \ S) (e : G.Adj u v) :
    (∃ J, Selection G S (univ \ S) u v J) ∧
      (forcedCore G S (univ \ S) u v).IsAcyclic := by
  have comp (X : Finset V) : univ \ (univ \ X) = X := by ext; simp
  have hm : (univ \ S).card = G.largestInducedForestSize := by
    refine le_antisymm (Wall40.lower_f hs.1) ?_
    unfold SimpleGraph.largestInducedForestSize
    apply csSup_le'
    rintro _ ⟨T, ht, rfl⟩
    have h := hs.2 (univ \ T) (by rw [comp]; exact ht)
    rw [card_sdiff_of_subset (subset_univ T)] at h
    rw [card_sdiff_of_subset (subset_univ S)]
    have ht' := T.card_le_univ
    rw [card_univ] at h ⊢
    omega
  have h := bipartite_forced_core hb hs.1 hm hu hv e
  rw [comp] at h
  exact h

end Wall40.Flow

