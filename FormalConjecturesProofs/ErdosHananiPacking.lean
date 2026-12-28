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
# Full statement for `ErdosHanani.erdos_hanani_packing`

Research review copy. The proof was produced with an AI agent and checked using LeanDiff.
Definitions and any reproduced target statement are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
- `FormalConjectures/Wikipedia/ErdosHananiConjecture.lean`
-/

@[expose] public section


namespace ErdosHanani

/--
`IsPacking n k r F` means that `F` is a family of `k`-element subsets of `{0, …, n - 1}`
such that every `r`-element subset is contained in at most one member of `F`. Such a
family is called a *packing* (or *partial Steiner system*).
-/
def IsPacking (n k r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ s ∈ F, s.card = k) ∧
    ∀ t : Finset (Fin n), t.card = r → (F.filter fun s => t ⊆ s).card ≤ 1

/--
`IsCovering n k r F` means that `F` is a family of `k`-element subsets of `{0, …, n - 1}`
such that every `r`-element subset is contained in at least one member of `F`. Such a
family is called a *covering*.
-/
def IsCovering (n k r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ s ∈ F, s.card = k) ∧
    ∀ t : Finset (Fin n), t.card = r → ∃ s ∈ F, t ⊆ s

/--
`maxPacking n k r` is the quantity $m(n, k, r)$: the maximum size of a family of
`k`-element subsets of `{0, …, n - 1}` in which every `r`-element subset is contained in
at most one member. The supremum is over a nonempty (the empty family is a packing) and
bounded (a packing has at most $2^n$ members) set, so it is attained.
-/
noncomputable def maxPacking (n k r : ℕ) : ℕ :=
  sSup {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N}

/--
`minCovering n k r` is the quantity $M(n, k, r)$: the minimum size of a family of
`k`-element subsets of `{0, …, n - 1}` containing every `r`-element subset in at least one
member. For $r \leq k \leq n$ a covering exists (take all `k`-element subsets); when no
covering exists, `sInf` takes the junk value `0`, which does not affect the asymptotic
statements below.
-/
noncomputable def minCovering (n k r : ℕ) : ℕ :=
  sInf {N | ∃ F : Finset (Finset (Fin n)), IsCovering n k r F ∧ F.card = N}
theorem isPacking_empty (n k r : ℕ) : IsPacking n k r ∅ := by
  refine ⟨by simp, fun t ht => ?_⟩
  simp
end ErdosHanani

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

open Finset
noncomputable section
namespace RandomPack

variable {α β : Type} [DecidableEq α]
abbrev Law (α : Type) := (Finset α → ℝ) →ₗ[ℝ] ℝ

def Valid (G : Finset α → Prop) (L : Law α) : Prop :=
  ∀ (f : Finset α → ℝ) (c : ℝ), (∀ U, G U → c ≤ f U) → c ≤ L f

def event (S U : Finset α) : ℝ := if S ⊆ U then 1 else 0

def prob (L : Law α) (S : Finset α) := L (event S)

variable {G : Finset α → Prop} {L : Law α} {V : Finset α}

theorem prob_bounds (v : Valid G L) (S : Finset α) : 0 ≤ prob L S ∧ prob L S ≤ 1 := by
  refine ⟨v _ _ (by intro U _; unfold event; split <;> norm_num), ?_⟩
  have h := v (-event S) (-1) (by
    intro U _
    simp only [Pi.neg_apply, event]
    split <;> norm_num)
  rw [map_neg, neg_le_neg_iff] at h
  exact h

def attempt (e U : Finset α) : Finset α := if e ⊆ U then U \ e else U

def update (B : Finset β) (W : β → Finset α) (w : ℝ) (L : Law α) : Law α where
  toFun f := (1 - w * B.card) * L f + w * ∑ b ∈ B, L (fun U => f (attempt (W b) U))
  map_add' f g := by
    simp only [map_add, Pi.add_apply]
    have h (b : β) :
        L (fun U => f (attempt (W b) U) + g (attempt (W b) U)) =
        L (fun U => f (attempt (W b) U)) + L (fun U => g (attempt (W b) U)) :=
      map_add L (fun U => f (attempt (W b) U)) (fun U => g (attempt (W b) U))
    simp only [h, sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    have h (b : β) :
        L (fun U => c * f (attempt (W b) U)) = c * L (fun U => f (attempt (W b) U)) :=
      map_smul L c (fun U => f (attempt (W b) U))
    simp only [h, ← mul_sum]
    ring

variable {B : Finset β} {W : β → Finset α} {w : ℝ}

theorem valid_update (v : Valid G L)
    (closed : ∀ b ∈ B, ∀ U, G U → W b ⊆ U → G (U \ W b))
    (hw : 0 ≤ w) (hs : w * B.card ≤ 1) :
    Valid G (update B W w L) := by
  intro f c hf
  have h (b) (hb : b ∈ B) : c ≤ L (fun U => f (attempt (W b) U)) := by
    refine v _ _ (fun U hU => hf _ ?_)
    unfold attempt
    split
    · exact closed b hb U hU ‹_›
    · exact hU
  change c ≤ (1 - w * B.card) * L f + w * ∑ b ∈ B, L (fun U => f (attempt (W b) U))
  calc
    c = (1 - w * B.card) * c + w * ∑ _b ∈ B, c := by simp; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (v f c hf) (by linarith))
      (mul_le_mul_of_nonneg_left (sum_le_sum h) hw)

theorem event_attempt (S e : Finset α) :
    (fun U => event S (attempt e U)) =
      event S - (if Disjoint S e then 0 else event (S ∪ e)) := by
  funext U
  have h : S ⊆ U \ e ↔ S ⊆ U ∧ Disjoint S e := by
    simp only [Finset.subset_iff, mem_sdiff, Finset.disjoint_left]
    grind
  by_cases hd : Disjoint S e
  · simp [hd, attempt, event]
    split <;> simp_all
  · simp only [hd, ite_false, Pi.sub_apply, attempt, event, union_subset_iff]
    split <;> simp_all

theorem recurrence (B : Finset β) (W : β → Finset α) (w : ℝ) (L : Law α)
    (S : Finset α) :
    prob (update B W w L) S = prob L S - w *
      ∑ b ∈ B, if Disjoint S (W b) then 0 else prob L (S ∪ W b) := by
  change (1 - w * B.card) * L (event S) +
      w * ∑ b ∈ B, L (fun U => event S (attempt (W b) U)) = _
  simp only [event_attempt, map_sub, apply_ite L, map_zero, sum_sub_distrib, sum_const,
    nsmul_eq_mul, prob]
  ring

theorem lower_of_valid (v : Valid G L) {c : ℝ}
    (low : ∀ U, G U → c ≤ (U.card : ℝ)) (sub : ∀ U, G U → U ⊆ V) :
    c ≤ ∑ x ∈ V, prob L {x} := by
  unfold prob
  rw [← map_sum]
  refine v _ _ ?_
  intro U hU
  rw [Finset.sum_apply]
  have he : V.filter (fun x => x ∈ U) = U := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => sub U hU hx))
  simp only [event, singleton_subset_iff, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  exact low U hU

end RandomPack
end

open Finset
noncomputable section
namespace RandomPack

variable {α β : Type} [DecidableEq α]
variable {V S : Finset α} {B : Finset β} {W : β → Finset α}
variable {m : ℕ} {d δ a z q : ℝ}

def star (B : Finset β) (W : β → Finset α) (x : α) := B.filter fun b => x ∈ W b

structure Regular (V : Finset α) (B : Finset β) (W : β → Finset α) (m : ℕ) (d δ : ℝ) : Prop where
  sub : ∀ b ∈ B, W b ⊆ V
  size : ∀ b ∈ B, (W b).card = m + 1
  degree : ∀ x ∈ V, ((star B W x).card : ℝ) = d
  pair : ∀ x ∈ V, ∀ y ∈ V, y ≠ x →
    ((star (star B W x) W y).card : ℝ) ≤ d * δ

def share (p : Finset α → ℝ) (S e : Finset α) := p (S ∪ e) / (S ∩ e).card

theorem sum_share (p : Finset α → ℝ) (S : Finset α) (B : Finset β) (W : β → Finset α) :
    (∑ b ∈ B, if Disjoint S (W b) then 0 else p (S ∪ W b)) =
      ∑ x ∈ S, ∑ b ∈ star B W x, share p S (W b) := by
  simp only [star, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b hb
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, share]
  by_cases h : Disjoint S (W b)
  · rw [ite_eq_left h, disjoint_iff_inter_eq_empty.mp h]
    simp
  · rw [ite_eq_right h]
    have hn : (S ∩ W b).card ≠ 0 := by simpa [disjoint_iff_inter_eq_empty] using h
    field_simp

theorem share_bounds {p : Finset α → ℝ} (hp : ∀ T, 0 ≤ p T ∧ p T ≤ 1)
    (S e : Finset α) {x : α} (hx : x ∈ S) (he : x ∈ e) :
    0 ≤ share p S e ∧ share p S e ≤ 1 := by
  have hc : (1 : ℝ) ≤ (S ∩ e).card := by
    exact_mod_cast (card_pos.mpr ⟨x, mem_inter.mpr ⟨hx,he⟩⟩ : 1 ≤ (S ∩ e).card)
  unfold share
  exact ⟨div_nonneg (hp _).1 (by linarith), div_le_self (hp _).1 hc |>.trans (hp _).2⟩

def Close (V : Finset α) (p : Finset α → ℝ) (q a z : ℝ) : Prop :=
  ∀ S ⊆ V, |p S - q ^ S.card| ≤ a * z ^ S.card

theorem share_error {p : Finset α → ℝ}
    (hp : ∀ T, 0 ≤ p T ∧ p T ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hc : Close V p q a z)
    (hS : S ⊆ V) {e : Finset α} (heV : e ⊆ V) (hec : e.card = m + 1)
    {x : α} (hx : x ∈ S) (he : x ∈ e) :
    |share p S e - q ^ (S.card + m)| ≤
      a * z ^ (S.card + m) + ∑ y ∈ S.erase x, if y ∈ e then (1 : ℝ) else 0 := by
  by_cases h : ∃ y ∈ S.erase x, y ∈ e
  · obtain ⟨y, hy, hy'⟩ := h
    have h1 : (1 : ℝ) ≤ ∑ y ∈ S.erase x, if y ∈ e then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hy'⟩⟩ :
        1 ≤ ((S.erase x).filter fun y => y ∈ e).card)
    have h2 := share_bounds hp S e hx he
    have h3 := pow_le_one₀ hq.1 hq.2 (n := S.card + m)
    have h4 := pow_nonneg hq.1 (S.card + m)
    have h5 : 0 ≤ a * z ^ (S.card + m) := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have hi : S ∩ e = {x} := by
      ext y
      simp only [mem_inter, mem_singleton]
      simp only [mem_erase] at h
      grind
    have ht : (S ∪ e).card = S.card + m := by
      have hh := card_union_add_card_inter S e
      rw [hi, card_singleton, hec] at hh
      omega
    have h0 := hc (S ∪ e) (union_subset hS heV)
    rw [ht] at h0
    rw [share, hi, card_singleton, Nat.cast_one, div_one]
    exact h0.trans (le_add_of_nonneg_right (sum_nonneg (by intros; split <;> norm_num)))

theorem star_error (R : Regular V B W m d δ) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    {p : Finset α → ℝ} (hp : ∀ T, 0 ≤ p T ∧ p T ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hc : Close V p q a z)
    (hS : S ⊆ V) {x : α} (hx : x ∈ S) :
    |(∑ b ∈ star B W x, share p S (W b)) - d * q ^ (S.card + m)| ≤
      d * (a * z ^ (S.card + m) + S.card * δ) := by
  have hdeg := R.degree x (hS hx)
  have bad :
      (∑ b ∈ star B W x, ∑ y ∈ S.erase x, if y ∈ W b then (1 : ℝ) else 0) ≤
        S.card * (d * δ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _y ∈ S.erase x, d * δ := by
        refine sum_le_sum ?_
        intro y hy
        obtain ⟨hne, hy⟩ := mem_erase.mp hy
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact R.pair x (hS hx) y (hS hy) hne
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset x S))
          (mul_nonneg hd hδ)
  have hconst : d * q ^ (S.card + m) =
      ∑ _b ∈ star B W x, q ^ (S.card + m) := by rw [sum_const, nsmul_eq_mul, hdeg]
  rw [hconst, ← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ star B W x, |share p S (W b) - q ^ (S.card + m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ star B W x, (a * z ^ (S.card + m) +
          ∑ y ∈ S.erase x, if y ∈ W b then (1 : ℝ) else 0) := by
      refine sum_le_sum ?_
      intro b hb
      obtain ⟨hb, he⟩ := mem_filter.mp hb
      exact share_error hp hq ha hz hc hS (R.sub b hb) (R.size b hb) hx he
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hdeg]
      linarith only [bad]

theorem incidence_error (R : Regular V B W m d δ) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    {p : Finset α → ℝ} (hp : ∀ T, 0 ≤ p T ∧ p T ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hc : Close V p q a z)
    (hS : S ⊆ V) :
    |(∑ b ∈ B, if Disjoint S (W b) then 0 else p (S ∪ W b)) -
      S.card * (d * q ^ (S.card + m))| ≤
      S.card * (d * (a * z ^ (S.card + m) + S.card * δ)) := by
  rw [sum_share]
  have hconst : (S.card : ℝ) * (d * q ^ (S.card + m)) =
      ∑ _x ∈ S, d * q ^ (S.card + m) := by rw [sum_const, nsmul_eq_mul]
  rw [hconst, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, d * (a * z ^ (S.card + m) + S.card * δ) :=
      sum_le_sum fun x hx => star_error R hd hδ hp hq ha hz hc hS hx
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end RandomPack
end

noncomputable section
namespace RandomPack

variable {a z h q δ : ℝ}

def advance (m : ℕ) (h q : ℝ) := q * (1 - h * q ^ m)

def speed (m : ℕ) : ℝ := 3 * (3 ^ m + 2)

theorem speed_pos (m : ℕ) : 0 < speed m := by unfold speed; positivity

theorem advance_bounds (m : ℕ) (hh : 0 ≤ h ∧ h ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    0 ≤ advance m h q ∧ advance m h q ≤ q := by
  have ht := mul_le_of_le_one_right hh.1 (pow_le_one₀ hq.1 hq.2 (n := m))
  have ht' := mul_nonneg hh.1 (pow_nonneg hq.1 m)
  exact ⟨mul_nonneg hq.1 (by linarith), mul_le_of_le_one_right hq.1 (by linarith)⟩

theorem bernoulli_error {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (s : ℕ) :
    |(1-u)^s - (1 - s*u)| ≤ (s*u)^2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, pow_succ,
      show (1-u)^s * (1-u) - (1 - (↑s+1)*u) =
        ((1-u)^s - (1 - s*u)) * (1-u) + (s:ℝ)*u^2 by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1-u by linarith),
      abs_of_nonneg (show 0 ≤ (s:ℝ)*u^2 by positivity)]
    have he := mul_le_of_le_one_right (abs_nonneg ((1-u)^s - (1 - s*u)))
      (show 1-u ≤ 1 by linarith)
    linarith only [he, ih, show 0 ≤ (s:ℝ)*u^2 by positivity, sq_nonneg u]

theorem advance_error (m s : ℕ) (hh : 0 ≤ h ∧ h ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    |advance m h q ^ s - (q^s - h * s * q^(s+m))| ≤ (s*h)^2 := by
  have hu := mul_nonneg hh.1 (pow_nonneg hq.1 m)
  have hu' := mul_le_of_le_one_right hh.1 (pow_le_one₀ hq.1 hq.2 (n := m))
  rw [advance, mul_pow, pow_add, show q^s * (1-h*q^m)^s - (q^s - h*s*(q^s*q^m)) =
    q^s * ((1-h*q^m)^s - (1 - s*(h*q^m))) by ring, abs_mul, abs_of_nonneg (pow_nonneg hq.1 s)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq.1 hq.2)).trans ?_
  apply (bernoulli_error hu (hu'.trans hh.2) s).trans
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hu)
    (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)) 2

theorem growth_bound (m s : ℕ) (hz : 2 ≤ z ∧ z ≤ 3) (ha : 0 ≤ a)
    (hh : 0 ≤ h ∧ h ≤ a) (hδ : 0 ≤ δ ∧ δ ≤ a) :
    a * z^s + h * s * (a * z^(s+m) + s*δ) + (s*h)^2 ≤
      a * (z + speed m * h)^s := by
  have hz0 : 0 ≤ z := by linarith [hz.1]
  have hs : (s : ℝ) ≤ z ^ s := by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) s
    norm_num at h1
    exact le_trans (by linarith : (s:ℝ) ≤ 2^s) (pow_le_pow_left₀ (by norm_num) hz.1 s)
  have h₁ : a * z^(s+m) ≤ a * z^s * 3^m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz.2 _) (by positivity)
  have h₂ : (s:ℝ)*δ ≤ a*z^s := by
    rw [mul_comm a]
    exact mul_le_mul hs hδ.2 hδ.1 (by positivity)
  have h₃ : (s:ℝ)*h ≤ a*z^s := by
    rw [mul_comm a]
    exact mul_le_mul hs hh.2 hh.1 (by positivity)
  have h₄ : a * z^(s+m) + s*δ + s*h ≤ a*z^s * (3^m+2) := by
    linarith only [h₁,h₂,h₃]
  let u := (3^m+2)*h
  have hu : 0 ≤ u := mul_nonneg (by positivity) hh.1
  have hz' : z*(1+u) ≤ z + speed m*h := by
    have he := mul_le_mul_of_nonneg_right hz.2 hu
    unfold speed
    dsimp [u] at *
    linarith only [he]
  calc
    _ = a*z^s + h*s*(a*z^(s+m) + s*δ + s*h) := by ring
    _ ≤ a*z^s + h*s*(a*z^s * (3^m+2)) := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left h₄ (mul_nonneg hh.1 (Nat.cast_nonneg _))
    _ = a*z^s * (1 + s*u) := by dsimp [u]; ring
    _ ≤ a*z^s * (1+u)^s :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) s) (by positivity)
    _ = a * (z*(1+u))^s := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz' s) ha

theorem restart_bound {x : ℝ} (s : ℕ) (ha : 0 ≤ a)
    (hx : x ≤ 1) (hx' : x ≤ a^2 * 3^s) : x ≤ a * 2^s := by
  rcases le_total 1 (a * 2^s) with h|h
  · exact hx.trans h
  · have ht : a^2 * 3^s ≤ (a*2^s)^2 := by
      rw [mul_pow, ← pow_mul, mul_comm s, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (sq_nonneg _)
    exact (hx'.trans ht).trans (by rw [sq]; exact mul_le_of_le_one_right (by positivity) h)

end RandomPack
end

open Finset
noncomputable section
namespace RandomPack

variable {α β : Type} [DecidableEq α]
variable {V : Finset α} {B : Finset β} {W : β → Finset α}
variable {G : Finset α → Prop} {L : Law α}
variable {m : ℕ} {d δ a z q h w : ℝ}

theorem close_step (R : Regular V B W m d δ) (hd : 0 ≤ d)
    (hδ : 0 ≤ δ ∧ δ ≤ a) (hz : 2 ≤ z ∧ z ≤ 3)
    (hh : 0 ≤ h ∧ h ≤ 1) (hha : h ≤ a)
    (hw : 0 ≤ w) (hwd : w * d = h) (hq : 0 ≤ q ∧ q ≤ 1)
    (v : Valid G L) (hc : Close V (prob L) q a z) :
    Close V (prob (update B W w L)) (advance m h q) a (z + speed m * h) := by
  intro S hS
  have ha := hh.1.trans hha
  have hi := incidence_error R hd hδ.1 (prob_bounds v) hq ha
    (by linarith [hz.1]) hc hS
  let I := ∑ b ∈ B, if Disjoint S (W b) then 0 else prob L (S ∪ W b)
  let s := S.card
  have hi' : |w * (I - s * (d * q^(s+m)))| ≤ h*s*(a*z^(s+m) + s*δ) := by
    rw [abs_mul, abs_of_nonneg hw, ← hwd]
    calc
      _ ≤ w * (s * (d * (a*z^(s+m) + s*δ))) := mul_le_mul_of_nonneg_left hi hw
      _ = _ := by ring
  have he : prob (update B W w L) S - advance m h q ^ s =
      ((prob L S - q^s) - w * (I - s * (d * q^(s+m)))) -
        (advance m h q ^ s - (q^s - h*s*q^(s+m))) := by
    rw [recurrence, ← hwd]
    change prob L S - w * I - _ = _
    ring
  rw [he]
  apply (abs_sub _ _).trans
  refine le_trans (add_le_add ((abs_sub _ _).trans (add_le_add (hc S hS) hi'))
    (advance_error m s hh hq)) ?_
  exact growth_bound m s hz ha ⟨hh.1, hha⟩ hδ

theorem close_restart (v : Valid G L) (hq : 0 ≤ q ∧ q ≤ 1) (ha : 0 ≤ a)
    (hc : Close V (prob L) q (a^2) 3) : Close V (prob L) q a 2 := by
  intro S hS
  apply restart_bound S.card ha _ (hc S hS)
  have hp := prob_bounds v S
  have h1 := pow_le_one₀ hq.1 hq.2 (n := S.card)
  have h0 := pow_nonneg hq.1 S.card
  rw [abs_le]
  constructor <;> linarith

end RandomPack
end

open Finset
noncomputable section
namespace RandomPack

variable {α β : Type} [DecidableEq α]
variable {V : Finset α} {B : Finset β} {W : β → Finset α}
variable {G : Finset α → Prop} {L : Law α}
variable {m : ℕ} {d δ a q h w : ℝ}

def Stable (G : Finset α → Prop) (B : Finset β) (W : β → Finset α) :=
  ∀ b ∈ B, ∀ U, G U → W b ⊆ U → G (U \ W b)

theorem telescope (m : ℕ) {x y z t u : ℝ} (ht : 0 ≤ t)
    (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : x + t*x^(m+1) ≤ z) (hstep : y + u*y^(m+1) ≤ x) :
    y + (t+u)*y^(m+1) ≤ z := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx (m+1)) ht
  linarith only [he,hx,hstep]

theorem run_steps (R : Regular V B W m d δ) (hd : 0 ≤ d)
    (hδ : 0 ≤ δ ∧ δ ≤ a) (hh : 0 ≤ h ∧ h ≤ 1) (hha : h ≤ a)
    (hw : 0 ≤ w) (hwd : w * d = h) (hwB : w * B.card ≤ 1)
    (closed : Stable G B W) (v : Valid G L)
    (hq : 0 ≤ q ∧ q ≤ 1) (hc : Close V (prob L) q a 2)
    (i : ℕ) (hi : speed m * (i * h) ≤ 1) :
    ∃ (L' : Law α) (q' : ℝ), Valid G L' ∧ (0 ≤ q' ∧ q' ≤ q) ∧
      q' + (i*h)*q'^(m+1) ≤ q ∧ Close V (prob L') q' a (2 + speed m * (i*h)) := by
  have hs := speed_pos m
  have hh0 := hh.1
  induction i with
  | zero =>
    exact ⟨L, q, v, ⟨hq.1, le_rfl⟩, by simp, by simpa using hc⟩
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul, mul_add] at hi
    have hi' : speed m * (i*h) ≤ 1 := by linarith [mul_nonneg hs.le hh0]
    obtain ⟨L₀, x, v₀, ⟨hx,hxq⟩, htime, hclose⟩ := ih hi'
    have hx1 := hxq.trans hq.2
    obtain ⟨hy,hyx⟩ := advance_bounds m hh ⟨hx,hx1⟩
    refine ⟨update B W w L₀, advance m h x, valid_update v₀ closed hw hwB,
      ⟨hy, hyx.trans hxq⟩, ?_, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul]
      apply telescope m (by positivity) hy hyx htime
      calc
        _ ≤ advance m h x + h*x^(m+1) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx _) hh0)
        _ = x := by rw [advance, pow_succ]; ring
    · have hz : 2 ≤ 2 + speed m * (i*h) ∧ 2 + speed m * (i*h) ≤ 3 :=
        ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
      rw [Nat.cast_succ, add_mul, one_mul, mul_add, ← add_assoc]
      exact close_step R hd hδ hz hh hha hw hwd ⟨hx,hx1⟩ v₀ hclose

def span (m : ℕ) : ℝ := 1 / speed m

theorem span_pos (m : ℕ) : 0 < span m := one_div_pos.mpr (speed_pos m)

theorem step_size (m b : ℕ) (hd : 0 < d) (ha : 0 < a) :
    ∃ (i : ℕ) (h w : ℝ), (0 ≤ h ∧ h ≤ 1) ∧ h ≤ a ∧ 0 ≤ w ∧ w*d = h ∧
      w*b ≤ 1 ∧ (i:ℝ)*h = span m := by
  let u := min 1 (min a (d / ((b:ℝ)+1)))
  have hu : 0 < u := by dsimp [u]; positivity
  have ht := span_pos m
  obtain ⟨i,hi⟩ := exists_nat_gt (span m / u)
  have hi0 : 0 < (i:ℝ) := lt_trans (by positivity) hi
  let h := span m / i
  have h0 : 0 < h := by dsimp [h]; positivity
  have hu' : h ≤ u := by
    rw [show h = span m / i from rfl, div_le_iff₀ hi0, mul_comm]
    exact ((div_lt_iff₀ hu).mp hi).le
  obtain ⟨h1,ha',hb⟩ := (show h ≤ 1 ∧ h ≤ a ∧ h ≤ d / ((b:ℝ)+1) by
    simpa only [u, le_min_iff] using hu')
  refine ⟨i,h,h/d,⟨h0.le,h1⟩,ha',by positivity,div_mul_cancel₀ _ hd.ne',?_,?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd, one_mul]
    linarith [(le_div_iff₀ (show (0:ℝ) < b+1 by positivity)).mp hb]
  · dsimp [h]
    field_simp

theorem run_round (R : Regular V B W m d δ) (hd : 0 < d)
    (hδ : 0 ≤ δ ∧ δ ≤ a^2) (ha : 0 < a)
    (closed : Stable G B W) (v : Valid G L)
    (hq : 0 ≤ q ∧ q ≤ 1) (hc : Close V (prob L) q (a^2) 2) :
    ∃ (L' : Law α) (q' : ℝ), Valid G L' ∧ (0 ≤ q' ∧ q' ≤ q) ∧
      q' + span m * q'^(m+1) ≤ q ∧ Close V (prob L') q' a 2 := by
  obtain ⟨i,h,w,hh,hha,hw,hwd,hwB,he⟩ := step_size m B.card hd (pow_pos ha 2)
  have htime : speed m * (i*h) = 1 := by
    rw [he, span, mul_one_div, div_self (speed_pos m).ne']
  obtain ⟨L',y,v',hy,hyq,hyc⟩ :=
    run_steps R hd.le hδ hh hha hw hwd hwB closed v hq hc i htime.le
  rw [he] at hyq
  rw [htime, show (2:ℝ)+1 = 3 by norm_num] at hyc
  exact ⟨L', y, v', hy, hyq, close_restart v' ⟨hy.1, hy.2.trans hq.2⟩ ha.le hyc⟩

def start (V : Finset α) : Law α where
  toFun f := f V
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def budget (i : ℕ) : ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) id (fun _ f a => min (a^2) (f (a^2))) i

theorem budget_pos (i : ℕ) (ha : 0 < a) : 0 < budget i a := by
  induction i generalizing a with
  | zero => exact ha
  | succ i ih => exact lt_min (pow_pos ha 2) (ih (pow_pos ha 2))

theorem run_rounds (R : Regular V B W m d δ) (hd : 0 < d)
    (hδ : 0 ≤ δ) (closed : Stable G B W) (hv : G V)
    (i : ℕ) (ha : 0 < a) (hsmall : δ ≤ budget i a) :
    ∃ (L : Law α) (q : ℝ), Valid G L ∧ (0 ≤ q ∧ q ≤ 1) ∧
      q + (i * span m)*q^(m+1) ≤ 1 ∧ Close V (prob L) q a 2 := by
  induction i generalizing a with
  | zero =>
    refine ⟨start V,1,(fun f c hf => hf V hv),⟨by norm_num, le_rfl⟩,by simp,?_⟩
    intro S hS
    change |event S V - 1 ^ S.card| ≤ _
    simp only [event, ite_eq_left hS, one_pow, sub_self, abs_zero]
    positivity
  | succ i ih =>
    change δ ≤ min (a^2) (budget i (a^2)) at hsmall
    rw [le_min_iff] at hsmall
    obtain ⟨L,x,v,hx,hxt,hxc⟩ := ih (pow_pos ha 2) hsmall.2
    obtain ⟨L',y,v',hy,hyt,hyc⟩ :=
      run_round R hd ⟨hδ,hsmall.1⟩ ha closed v hx hxc
    refine ⟨L',y,v',⟨hy.1,hy.2.trans hx.2⟩,?_,hyc⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact telescope m (mul_nonneg (Nat.cast_nonneg _) (span_pos _).le) hy.1 hy.2 hxt hyt

end RandomPack
end

open Finset
noncomputable section
namespace RandomPack

theorem small_remainder (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {α β : Type} [DecidableEq α] {V : Finset α} {B : Finset β}
        {W : β → Finset α} {G : Finset α → Prop} {d : ℝ},
        Regular V B W m d δ → 0 < d → Stable G B W → G V →
        (∀ U, G U → U ⊆ V) → ∃ U, G U ∧ (U.card : ℝ) ≤ ε * V.card := by
  classical
  have hs := span_pos m
  have he2 : 0 < ε/2 := by positivity
  have he4 : 0 < ε/4 := by positivity
  obtain ⟨i,hi⟩ := exists_nat_gt (1 / (span m * (ε/2)^(m+1)))
  have hb := budget_pos i he4
  refine ⟨budget i (ε/4), hb, ?_⟩
  intro α β _ V B W G d R hd closed hv sub
  obtain ⟨L,q,v,hq,htime,hc⟩ := run_rounds R hd hb.le closed hv i he4 le_rfl
  have hq' : q ≤ ε/2 := by
    by_contra! h
    have h1 := (div_lt_iff₀ (show 0 < span m * (ε/2)^(m+1) by positivity)).mp hi
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he2.le h.le (m+1))
      (show 0 ≤ (i:ℝ)*span m by positivity)
    linarith only [h1,h2,htime,hq.1]
  have bound (x : α) (hx : x ∈ V) : prob L {x} ≤ ε := by
    have hu := (abs_le.mp (hc {x} (singleton_subset_iff.mpr hx))).2
    rw [card_singleton, pow_one, pow_one] at hu
    linarith
  let T := V.powerset.filter G
  have hvT : V ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hv⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_image T Finset.card ⟨V,hvT⟩
  refine ⟨U,(mem_filter.mp hU).2,?_⟩
  have low (Y : Finset α) (hY : G Y) : (U.card : ℝ) ≤ Y.card := by
    exact_mod_cast hmin Y (mem_filter.mpr ⟨mem_powerset.mpr (sub Y hY),hY⟩)
  calc
    _ ≤ ∑ x ∈ V, prob L {x} := lower_of_valid v low sub
    _ ≤ ∑ _x ∈ V, ε := sum_le_sum bound
    _ = ε * V.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

end RandomPack
end

open Finset ErdosHanani
noncomputable section
namespace RandomPack

def level (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k

theorem level_card (n k : ℕ) : (level n k).card = n.choose k := by
  simp [level]

variable {n k r : ℕ} {F : Finset (Finset (Fin n))}

theorem packing_bdd (n k r : ℕ) :
    BddAbove {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N} := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro N ⟨F,_,rfl⟩
  exact F.card_le_univ

theorem packing_le (hF : IsPacking n k r F) : F.card ≤ maxPacking n k r :=
  le_csSup (packing_bdd n k r) ⟨F,hF,rfl⟩

theorem double_count (hF : IsPacking n k r F) :
    F.card * k.choose r ≤ n.choose r := by
  calc
    _ = ∑ _b ∈ F, k.choose r := by simp
    _ = ∑ b ∈ F, ∑ x ∈ level n r, if x ⊆ b then 1 else 0 := by
      refine sum_congr rfl ?_
      intro b hb
      have hid : (level n r).filter (fun x => x ⊆ b) = b.powersetCard r := by
        ext x
        simp [level, and_comm]
      rw [← sum_filter, hid, sum_const, card_powersetCard, hF.1 b hb]
      simp
    _ ≤ ∑ _x ∈ level n r, 1 := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro x hx
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact hF.2 x (mem_powersetCard.mp hx).2
    _ = _ := by simp [level_card]

theorem packing_upper (n k r : ℕ) : maxPacking n k r * k.choose r ≤ n.choose r := by
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem (s := {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N})
    ⟨0, ∅, isPacking_empty n k r, rfl⟩ (packing_bdd n k r)
  unfold maxPacking
  rw [← hcard]
  exact double_count hF

def remainder (n k r : ℕ) (U : Finset (Finset (Fin n))) : Prop :=
  U ⊆ level n r ∧ ∃ F, IsPacking n k r F ∧
    (∀ x ∈ U, ∀ b ∈ F, ¬ x ⊆ b) ∧ U.card + F.card * k.choose r = n.choose r

theorem rem_start (n k r : ℕ) : remainder n k r (level n r) := by
  exact ⟨Subset.rfl, ∅, isPacking_empty n k r, by simp, by simp [level_card]⟩

theorem rem_step (hrk : r ≤ k) (b : Finset (Fin n)) (hb : b ∈ level n k)
    (U : Finset (Finset (Fin n))) (hU : remainder n k r U) (hsub : b.powersetCard r ⊆ U) :
    remainder n k r (U \ b.powersetCard r) := by
  obtain ⟨hUV,F,hF,hfree,hcount⟩ := hU
  have hbk := (mem_powersetCard.mp hb).2
  have hc : (b.powersetCard r).card = k.choose r := by rw [card_powersetCard, hbk]
  have hbF : b ∉ F := by
    intro hb'
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (b.powersetCard r).card by
      rw [hc]; exact Nat.choose_pos hrk)
    exact hfree x (hsub hx) b hb' (mem_powersetCard.mp hx).1
  refine ⟨Subset.trans sdiff_subset hUV, insert b F, ⟨?_,?_⟩,?_,?_⟩
  · intro c hc'
    rcases mem_insert.mp hc' with rfl|hc'
    · exact hbk
    · exact hF.1 c hc'
  · intro x hx
    rw [filter_insert]
    split
    next hxb =>
      have hxu := hsub (mem_powersetCard.mpr ⟨hxb,hx⟩)
      rw [filter_eq_empty_iff.mpr (fun c hc' => hfree x hxu c hc')]
      simp
    next => exact hF.2 x hx
  · intro x hx c hc'
    obtain ⟨hxU,hx'⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp hc' with rfl | hc'
    · exact fun hxc => hx' (mem_powersetCard.mpr ⟨hxc,(mem_powersetCard.mp (hUV hxU)).2⟩)
    · exact hfree x hxU c hc'
  · have hle := card_le_card hsub
    rw [card_insert_of_notMem hbF, card_sdiff_of_subset hsub, hc, Nat.add_mul, one_mul]
    rw [hc] at hle
    omega

end RandomPack
end

open Finset
noncomputable section
namespace RandomPack

variable {n k r : ℕ} {δ : ℝ}

theorem codegree_ratio (hrk : r < k) (hkn : k ≤ n)
    (hδ : ((k-r : ℕ) : ℝ) ≤ ((n-r : ℕ) : ℝ) * δ) :
    ((n-r-1).choose (k-r-1) : ℝ) ≤ ((n-r).choose (k-r) : ℝ) * δ := by
  have hid : (n-r).choose (k-r) * (k-r) = (n-r) * (n-r-1).choose (k-r-1) := by
    simpa only [Nat.choose_one_right] using
      (Nat.choose_mul (n := n-r) (k := k-r) (s := 1) (by omega))
  have he : ((n-r).choose (k-r) : ℝ) * ((k-r : ℕ) : ℝ) =
      ((n-r : ℕ) : ℝ) * ((n-r-1).choose (k-r-1) : ℝ) := by exact_mod_cast hid
  have hp : (0:ℝ) < ((n-r : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-r by omega)
  apply le_of_mul_le_mul_left _ hp
  rw [← he]
  calc
    _ ≤ ((n-r).choose (k-r) : ℝ) * (((n-r : ℕ) : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)
    _ = _ := by ring

theorem superset_count (x : Finset (Fin n)) (hx : x.card ≤ k) :
    ((level n k).filter (fun b => x ⊆ b)).card = (n - x.card).choose (k - x.card) := by
  unfold level
  rw [card_filter_powersetCard_subset x univ k x.subset_univ hx]
  simp

theorem level_regular (hrk : r < k) (hkn : k ≤ n)
    (hδ : ((k-r : ℕ) : ℝ) ≤ ((n-r : ℕ) : ℝ) * δ) :
    Regular (level n r) (level n k) (fun b => b.powersetCard r)
      (k.choose r - 1) ((n-r).choose (k-r)) δ := by
  constructor
  · intro b hb x hx
    exact mem_powersetCard.mpr ⟨x.subset_univ, (mem_powersetCard.mp hx).2⟩
  · intro b hb
    rw [card_powersetCard, (mem_powersetCard.mp hb).2, Nat.sub_add_cancel (Nat.choose_pos hrk.le)]
  · intro x hx
    have hx' := (mem_powersetCard.mp hx).2
    have hid : star (level n k) (fun b => b.powersetCard r) x =
        (level n k).filter (fun b => x ⊆ b) := by
      ext b
      simp [star, hx']
    rw [hid, superset_count x (hx'.le.trans hrk.le), hx']
  · intro x hx y hy hne
    have hx' := (mem_powersetCard.mp hx).2
    have hy' := (mem_powersetCard.mp hy).2
    obtain ⟨u,huy,hux⟩ := Finset.not_subset.mp
      (show ¬ y ⊆ x from fun h => hne (eq_of_subset_of_card_le h (by omega)))
    have hc : (insert u x).card = r+1 := by rw [card_insert_of_notMem hux, hx']
    have hs : star (star (level n k) (fun b => b.powersetCard r) x)
        (fun b => b.powersetCard r) y ⊆ (level n k).filter (fun b => insert u x ⊆ b) := by
      intro b hb
      obtain ⟨hb',hyb⟩ := mem_filter.mp hb
      obtain ⟨hb'',hxb⟩ := mem_filter.mp hb'
      exact mem_filter.mpr ⟨hb'', insert_subset ((mem_powersetCard.mp hyb).1 huy)
        (mem_powersetCard.mp hxb).1⟩
    apply le_trans _ (codegree_ratio hrk hkn hδ)
    have hi := card_le_card hs
    rw [superset_count _ (by omega), hc, ← Nat.sub_sub, ← Nat.sub_sub] at hi
    exact_mod_cast hi

end RandomPack
end

open Finset ErdosHanani Filter
noncomputable section
namespace RandomPack

theorem eventual_lower {k r : ℕ} (hrk : r < k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1-ε) * (n.choose r : ℝ) ≤ (maxPacking n k r : ℝ) * (k.choose r : ℝ) := by
  obtain ⟨δ,hδ,small⟩ := small_remainder (k.choose r - 1) he
  obtain ⟨N,hN⟩ := exists_nat_gt (((k-r : ℕ) : ℝ) / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (N+r)] with n hkn hn
  have hratio : ((k-r : ℕ) : ℝ) ≤ ((n-r : ℕ) : ℝ) * δ := by
    apply (div_le_iff₀ hδ).mp
    exact hN.le.trans (by exact_mod_cast (show N ≤ n-r by omega))
  have hd : (0:ℝ) < ((n-r).choose (k-r) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k-r ≤ n-r by omega)
  obtain ⟨U,hU,hle⟩ := small (G := remainder n k r)
    (level_regular hrk hkn hratio) hd (rem_step hrk.le) (rem_start n k r) (fun _ h => h.1)
  obtain ⟨F,hF,_,hcount⟩ := hU.2
  rw [level_card] at hle
  have hcount' : (U.card : ℝ) + F.card * (k.choose r : ℝ) = n.choose r := by
    exact_mod_cast hcount
  have hmax : (F.card : ℝ) * k.choose r ≤ (maxPacking n k r : ℝ) * k.choose r := by
    exact_mod_cast Nat.mul_le_mul_right (k.choose r) (packing_le hF)
  linarith only [hcount',hle,hmax]

theorem packing_limit (k r : ℕ) (_hr : 2 ≤ r) (hk : r < k) :
    Filter.Tendsto
      (fun n => (maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))
      Filter.atTop (nhds 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have he : 0 < (1-b)/2 := by linarith
    filter_upwards [eventual_lower hk he, eventually_ge_atTop r] with n hn hnr
    have hp : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hnr
    rw [div_div_eq_mul_div, lt_div_iff₀ hp]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hp) hn
  · intro b hb
    filter_upwards [eventually_ge_atTop r] with n hnr
    have hp : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hnr
    refine lt_of_le_of_lt ?_ hb
    rw [div_div_eq_mul_div, div_le_iff₀ hp, one_mul]
    exact_mod_cast packing_upper n k r

end RandomPack
end

namespace ErdosHanani

theorem erdos_hanani_packing (k r : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    Filter.Tendsto
      (fun n => (maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))
      Filter.atTop (nhds 1) := by
  exact RandomPack.packing_limit k r hr hk

end ErdosHanani
