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
# The `k = 1` case of the Enomoto–Ota conjecture (Ore 1960)

Matches `FormalConjectures/Paper/EnomotoOtaConjecture.lean:114` at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace EnomotoOtaConjecture

def OreDegreeCondition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → b ≤ G.degree u + G.degree v

def IsEndvertexPathPartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) : Prop :=
  (∀ i, p i ⟨0, hm i⟩ = v i) ∧
  (∀ i (j : ℕ) (hj : j + 1 < m i),
    G.Adj (p i ⟨j, Nat.lt_of_succ_lt hj⟩) (p i ⟨j + 1, hj⟩)) ∧
  Function.Bijective (fun x : Σ i : Fin k, Fin (m i) => p x.1 x.2)

end EnomotoOtaConjecture

/-!
# The one-path case of the Enomoto–Ota conjecture

Maximize the number of adjacent consecutive pairs in a cyclic ordering with
the prescribed first vertex. If the step after `a` is missing, Ore's bound
gives a second cut `b` where we can reconnect the two parts using two edges.
Reversing the segment between the cuts keeps position zero fixed and
strictly improves the count. Dropping the closing step gives the path.
-/

open SimpleGraph EnomotoOtaConjecture Finset

namespace OreTour

variable {n : ℕ} {V : Type}

/-- The position following i in a cyclic order, including the wrap back to zero. -/
def succPos (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩

theorem succPos_injective : Function.Injective (succPos (n := n)) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  simp only [succPos] at hval
  split_ifs at hval <;> omega

theorem succPos_ne (hn : 1 < n) (i : Fin n) : i ≠ succPos i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [succPos] at hval
  split_ifs at hval <;> omega

section Counting

variable (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- With any cyclic ordering f and a missing edge after a, we can find another
cut b so that joining the two left ends and the two right ends gives edges. -/
theorem crossing (hore : OreDegreeCondition G (Fintype.card V))
    (hn : 1 < n) (f : Fin n ≃ V) (a : Fin n)
    (hbad : ¬ G.Adj (f a) (f (succPos a))) :
    ∃ b : Fin n, G.Adj (f a) (f b) ∧ G.Adj (f (succPos a)) (f (succPos b)) := by
  let S := univ.filter fun i => G.Adj (f a) (f i)
  let T := univ.filter fun i => G.Adj (f (succPos a)) (f (succPos i))
  have hs : S.card = G.degree (f a) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_equiv f (by simp [S])
  have ht : T.card = G.degree (f (succPos a)) := by
    rw [← G.card_neighborFinset_eq_degree]
    let e : Fin n ≃ Fin n := Equiv.ofBijective succPos
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨succPos_injective, rfl⟩)
    exact card_equiv (e.trans f) (by simp [T, e])
  have hsum := hore (f.injective.ne (succPos_ne hn a)) hbad
  -- Both sets omit a, so the degree sum forces a common position.
  have hlt : (S ∪ T).card < Fintype.card V := by
    rw [← Fintype.card_congr f, ← card_univ]
    apply card_lt_card
    apply (ssubset_iff_of_subset (subset_univ _)).mpr
    exact ⟨a, mem_univ _, by simp [S, T]⟩
  have heq := card_union_add_card_inter S T
  have hpos : 0 < (S ∩ T).card := by omega
  simpa [Finset.Nonempty, S, T] using card_pos.mp hpos

end Counting

/-- Reflect positions in the closed interval [l,r], fixing everything outside. -/
def reflect (l r : ℕ) (hr : r < n) (i : Fin n) : Fin n :=
  ⟨if l ≤ i.val ∧ i.val ≤ r then l + r - i.val else i.val, by split <;> omega⟩

theorem reflect_involutive (l r : ℕ) (hr : r < n) :
    Function.Involutive (reflect l r hr) := by
  intro i
  apply Fin.ext
  simp only [reflect]
  split_ifs <;> omega

/-- Cut after a and after b. Reverse the vertices in (a,b]. -/
def vertexFlip (a b : Fin n) := reflect (a.val + 1) b.val b.isLt

/-- The corresponding edge positions strictly between the two cuts reverse. -/
def edgeFlip (a b : Fin n) := reflect (a.val + 1) (b.val - 1) (n := n) (by omega)

theorem vertexFlip_zero (a b : Fin n) (hn : 0 < n) :
    vertexFlip a b ⟨0, hn⟩ = ⟨0, hn⟩ := by
  simp [vertexFlip, reflect]

theorem flip_left {a b : Fin n} (hab : a < b) :
    edgeFlip a b a = a ∧ vertexFlip a b a = a ∧ vertexFlip a b (succPos a) = b := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;>
    simp only [vertexFlip, edgeFlip, reflect, succPos] <;> split_ifs <;> omega

theorem flip_right {a b : Fin n} (hab : a < b) :
    edgeFlip a b b = b ∧ vertexFlip a b b = succPos a ∧
      vertexFlip a b (succPos b) = succPos b := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;>
    simp only [vertexFlip, edgeFlip, reflect, succPos] <;> split_ifs <;> omega

theorem flip_inside {a b i : Fin n} (hai : a < i) (hib : i < b) :
    vertexFlip a b (edgeFlip a b i) = succPos i ∧
      vertexFlip a b (succPos (edgeFlip a b i)) = i := by
  constructor <;> apply Fin.ext <;>
    simp only [vertexFlip, edgeFlip, reflect, succPos] <;> split_ifs <;> omega

theorem flip_outside {a b i : Fin n} (hout : i < a ∨ b < i) :
    edgeFlip a b i = i ∧ vertexFlip a b i = i ∧
      vertexFlip a b (succPos i) = succPos i := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;>
    simp only [vertexFlip, edgeFlip, reflect, succPos] <;> split_ifs <;> omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge positions realized by the given ordering, including its last-to-first step. -/
def good (f : Fin n ≃ V) : Finset (Fin n) :=
  univ.filter fun i => G.Adj (f i) (f (succPos i))

theorem mem_good (f : Fin n ≃ V) (i : Fin n) :
    i ∈ good G f ↔ G.Adj (f i) (f (succPos i)) := by
  simp [good]

/-- The reversal realizes both cuts and retains all previous good positions
after reindexing. Since at least one cut was bad, the score strictly increases. -/
theorem improve (hn : 0 < n) (f : Fin n ≃ V) {a b : Fin n} (hab : a < b)
    (hleft : G.Adj (f a) (f b)) (hright : G.Adj (f (succPos a)) (f (succPos b)))
    (hbad : a ∉ good G f ∨ b ∉ good G f) :
    ∃ g : Fin n ≃ V, g ⟨0, hn⟩ = f ⟨0, hn⟩ ∧ (good G f).card < (good G g).card := by
  let e := Function.Involutive.toPerm (vertexFlip a b) (reflect_involutive _ _ _)
  let g := e.trans f
  refine ⟨g, ?_, ?_⟩
  · exact congrArg f (vertexFlip_zero a b hn)
  let S := insert a (insert b (good G f))
  have hsub : good G f ⊂ S := by
    apply (ssubset_iff_of_subset (by intro i hi; simp [S, hi])).mpr
    rcases hbad with ha | hb
    · exact ⟨a, by simp [S], ha⟩
    · exact ⟨b, by simp [S], hb⟩
  have hmap : S.image (edgeFlip a b) ⊆ good G g := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    rw [mem_good]
    change G.Adj (f (vertexFlip a b (edgeFlip a b i)))
      (f (vertexFlip a b (succPos (edgeFlip a b i))))
    by_cases hia : i = a
    · subst i
      obtain ⟨h₁, h₂, h₃⟩ := flip_left hab
      rwa [h₁, h₂, h₃]
    by_cases hib : i = b
    · subst i
      obtain ⟨h₁, h₂, h₃⟩ := flip_right hab
      rwa [h₁, h₂, h₃]
    have hi' : G.Adj (f i) (f (succPos i)) := by
      simpa [S, hia, hib, mem_good] using hi
    by_cases hout : i < a ∨ b < i
    · obtain ⟨h₁, h₂, h₃⟩ := flip_outside hout
      rwa [h₁, h₂, h₃]
    · obtain ⟨h₁, h₂⟩ := flip_inside (a := a) (b := b) (i := i) (by omega) (by omega)
      rw [h₁, h₂]
      exact hi'.symm
  have hinj : Function.Injective (edgeFlip a b) := (reflect_involutive _ _ _).injective
  have hle := card_le_card hmap
  rw [card_image_of_injective _ hinj] at hle
  exact lt_of_lt_of_le (card_lt_card hsub) hle

variable [Fintype V]

/-- An ordering maximizing the number of realized adjacencies cannot have
a missing edge if it has at least two vertices. -/
theorem exists_order (v : V) (hn : 0 < n) (hcard : n = Fintype.card V)
    (hore : OreDegreeCondition G (Fintype.card V)) :
    ∃ f : Fin n ≃ V, f ⟨0, hn⟩ = v ∧
      (1 < n → ∀ i : Fin n, G.Adj (f i) (f (succPos i))) := by
  classical
  let orders := univ.filter fun f : Fin n ≃ V => f ⟨0, hn⟩ = v
  have hnonempty : orders.Nonempty := by
    let e : Fin n ≃ V := Fintype.equivOfCardEq (by simpa using hcard)
    exact ⟨e.setValue ⟨0, hn⟩ v, by simp [orders]⟩
  obtain ⟨f, hf, hmax⟩ := exists_max_image orders (fun f => (good G f).card) hnonempty
  have hfirst : f ⟨0, hn⟩ = v := (mem_filter.mp hf).2
  refine ⟨f, hfirst, ?_⟩
  intro hn' a
  by_contra hbad
  obtain ⟨b, hleft, hright⟩ := crossing G hore hn' f a hbad
  have ha : a ∉ good G f := mt (mem_good G f a).mp hbad
  have hne : a ≠ b := f.injective.ne_iff.mp hleft.ne
  have hbetter : ∃ g : Fin n ≃ V, g ⟨0, hn⟩ = f ⟨0, hn⟩ ∧
      (good G f).card < (good G g).card := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact improve G hn f hab hleft hright (Or.inl ha)
    · exact improve G hn f hba hleft.symm hright.symm (Or.inr ha)
  obtain ⟨g, hg, hlt⟩ := hbetter
  exact (not_lt_of_ge (hmax g (mem_filter.mpr ⟨mem_univ _, hg.trans hfirst⟩))) hlt

end OreTour

/-- A spanning path from the prescribed vertex, with the original dependent
indexing of the partition. For one vertex the adjacency condition is vacuous. -/
theorem ore_one_partition :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p := by
  intro V _ G _ v m hm hsum hore
  have hcard (i : Fin 1) : m i = Fintype.card V := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa using hsum
  choose f hfirst hcyc using fun i => OreTour.exists_order G (v i) (hm i) (hcard i) hore
  refine ⟨fun i => f i, hfirst, ?_, ?_, ?_⟩
  · intro i j hj
    have h := hcyc i (by omega) ⟨j, Nat.lt_of_succ_lt hj⟩
    simpa [OreTour.succPos, hj] using h
  · rintro ⟨i, x⟩ ⟨i', y⟩ hxy
    obtain rfl : i = i' := Subsingleton.elim _ _
    have heq : x = y := (f i).injective hxy
    subst y
    rfl
  · intro w
    exact ⟨⟨0, (f 0).symm w⟩, (f 0).apply_symm_apply w⟩

namespace EnomotoOtaConjecture

theorem enomoto_ota_conjecture.variants.k_eq_one :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p :=
  ore_one_partition

end EnomotoOtaConjecture
