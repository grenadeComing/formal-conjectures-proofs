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
# Full statement for `PostCorrespondenceProblem.pcp_two_decidable`

Research review copy. The proof was produced with an AI agent and checked using LeanDiff.
Definitions and any reproduced target statement are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
- `FormalConjectures/Wikipedia/PostCorrespondenceProblem.lean`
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
end PostCorrespondenceProblem

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

namespace BPC
abbrev W := List Bool
abbrev M := Bool → W
def E (f : M) (x : W) := x.flatMap f
@[simp] theorem e0 (f : M) : E f [] = [] := rfl
@[simp] theorem ec (f : M) (i : Bool) (x : W) : E f (i::x) = f i ++ E f x := rfl
@[simp] theorem ea (f : M) (x y : W) : E f (x++y) = E f x ++ E f y :=
  List.flatMap_append
def Mark (f : M) : Prop := (∀ i, f i ≠ []) ∧
  ∀ i j x y, f i ++ x = f j ++ y → i = j
def Sol (f g : M) (a b w : W) := w ≠ [] ∧
  ∃ z : W, a ++ E f w = z ++ a ∧ b ++ E g w = z ++ b
def MinSol (f g : M) (a b w : W) := Sol f g a b w ∧
  ∀ v, Sol f g a b v → w.length ≤ v.length
theorem low {f : M} (h : Mark f) (x : W) : x.length ≤ (E f x).length := by
  induction x with
  | nil => simp
  | cons i x ih =>
    have := List.length_pos_of_ne_nil (h.1 i)
    simp only [ec,List.length_append,List.length_cons]
    omega
theorem high {f : M} {n : ℕ} (h : ∀ i, (f i).length ≤ n) (x : W) :
    (E f x).length ≤ x.length * n := by
  induction x with
  | nil => simp
  | cons i x ih =>
    specialize h i
    simp only [ec,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def rep (x : W) : ℕ → W := Nat.rec [] (fun _ t => x ++ t)
@[simp] theorem rep0 (x : W) : rep x 0 = [] := rfl
theorem rs (x : W) (n : ℕ) : rep x (n+1) = x ++ rep x n := rfl
@[simp] theorem rl (x : W) (n : ℕ) : (rep x n).length = n * x.length := by
  induction n <;> simp [rs, *, Nat.succ_mul, Nat.add_comm]
@[simp] theorem er (f : M) (x : W) (n : ℕ) : E f (rep x n) = rep (E f x) n := by
  induction n <;> simp [rs, *]
theorem ra (x : W) (m n : ℕ) : rep x (m+n) = rep x m ++ rep x n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,rs,ih,rs,List.append_assoc]
theorem rlast (x : W) (n : ℕ) : rep x (n+1) = rep x n ++ x := by
  rw [ra]; simp [rs]
theorem commute (x y : W) (h : x ++ y = y ++ x) :
    ∃ u : W, ∃ m n, x = rep u m ∧ y = rep u n := by
  induction k : x.length + y.length using Nat.strong_induction_on generalizing x y with
  | ind k ih =>
    by_cases hx : x = []
    · exact ⟨y,0,1,hx,by simp [rs]⟩
    by_cases hy : y = []
    · exact ⟨x,1,0,by simp [rs],hy⟩
    have lx := List.length_pos_of_ne_nil hx
    have ly := List.length_pos_of_ne_nil hy
    rcases List.append_eq_append_iff.mp h with ⟨t,rfl,h'⟩|⟨t,rfl,h'⟩
    · simp only [List.length_append] at k
      obtain ⟨u,m,n,rfl,rfl⟩ := ih (t.length+x.length) (by omega) t x h'.symm rfl
      exact ⟨u,n,n+m,rfl,(ra _ _ _).symm⟩
    · simp only [List.length_append] at k
      obtain ⟨u,m,n,rfl,rfl⟩ := ih (t.length+y.length) (by omega) t y h'.symm rfl
      exact ⟨u,n+m,n,(ra _ _ _).symm,rfl⟩

theorem rot_root (a x z : W) (n : ℕ) (h : a ++ rep x (n+1) = z ++ a) :
    ∃ t : W, a ++ x = t ++ a ∧ z = rep t (n+1) := by
  by_cases hx : x = []
  · subst x
    have l := congrArg List.length h
    simp at l
    exact ⟨[],by simp, List.length_eq_zero_iff.mp (by simpa using l) |>.trans
      (List.length_eq_zero_iff.mp (by simp)).symm⟩
  have lx := List.length_pos_of_ne_nil hx
  have main : ∃ t : W, a ++ x = t ++ a := by
    induction k : a.length using Nat.strong_induction_on generalizing a with
    | ind k ih =>
      rw [rlast,←List.append_assoc] at h
      rcases List.append_eq_append_iff.mp h with ⟨d,h₁,h₂⟩|⟨d,h₁,h₂⟩
      · subst x
        exact ⟨a++d,by simp⟩
      · subst a
        simp only [List.length_append] at k
        have e : d ++ rep x (n+1) = z ++ d := by
          rw [rs,←List.append_assoc,h₁]
        obtain ⟨t,ht⟩ := ih d.length (by omega) d e rfl
        exact ⟨t,by rw [ht,List.append_assoc,ht]⟩
  obtain ⟨t,ht⟩ := main
  have aux (j : ℕ) : a ++ rep x j = rep t j ++ a := by
    induction j with
    | zero => simp
    | succ j ih => rw [rs,← List.append_assoc,ht,List.append_assoc,ih,rs,List.append_assoc]
  exact ⟨t,ht,List.append_cancel_right (h.symm.trans (aux _))⟩

theorem rep_eq {x y : W} {n : ℕ} (h : rep x (n+1) = rep y (n+1)) : x = y := by
  have l := congrArg List.length h
  simp only [rl] at l
  rw [rs,rs] at h
  exact (List.append_inj h (Nat.eq_of_mul_eq_mul_left (by omega) l)).1

def Aperiod (w : W) := ∀ u : W, ∀ n : ℕ, w = rep u (n+1) → w.length ≤ u.length
theorem aperiod {f g : M} {a b w : W} (h : MinSol f g a b w) : Aperiod w := by
  intro u n e
  subst w
  obtain ⟨⟨hw,z,hz,hz'⟩,hm⟩ := h
  rw [er] at hz hz'
  obtain ⟨s,hs,rfl⟩ := rot_root _ _ _ _ hz
  obtain ⟨t,ht,he⟩ := rot_root _ _ _ _ hz'
  have := rep_eq he
  subst t
  exact hm u ⟨by intro hu; subst u; exact hw (List.length_eq_zero_iff.mp (by simp)),s,hs,ht⟩

theorem no_commute {w : W} (h : Aperiod w) (v : W) (hv : v ≠ [])
    (e : w ++ v = v ++ w) : w.length ≤ v.length := by
  obtain ⟨u,m,n,rfl,rfl⟩ := commute w v e
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => contradiction
    | succ n => exact (h u m rfl).trans (by rw [rs,List.length_append]; omega)
end BPC
namespace BPC
open List
def hd (x : W) := x.headD false
def Sharp (f : M) := (∀ i, f i ≠ []) ∧ Function.Injective (fun i => hd (f i))
theorem hdapp {x : W} (h : x ≠ []) (y : W) : hd (x ++ y) = hd x := by
  cases x <;> first | contradiction | rfl
theorem Sharp.mark {f : M} (h : Sharp f) : Mark f := by
  refine ⟨h.1,?_⟩
  intro i j x y e
  have := congrArg hd e
  rw [hdapp (h.1 i),hdapp (h.1 j)] at this
  exact h.2 this

theorem epref {f : M} (hf : Sharp f) {x y : W} (h : E f x <+: E f y) : x <+: y := by
  induction x generalizing y with
  | nil => simp
  | cons i x ih =>
    cases y with
    | nil => simp [hf.1 i] at h
    | cons j y =>
      obtain ⟨r,hr⟩ := h
      rw [ec,ec,append_assoc] at hr
      have := hf.mark.2 _ _ _ _ hr
      subst j
      exact cons_prefix_cons.mpr ⟨rfl,ih ⟨_,append_cancel_left hr⟩⟩

theorem eeq {f : M} (hf : Sharp f) {x y : W} (h : E f x = E f y) : x = y :=
  (epref hf (h ▸ prefix_rfl : E f x <+: E f y)).eq_of_length_le
    (epref hf (h ▸ prefix_rfl : E f y <+: E f x)).length_le

def Hit (f : M) (a x z : W) := ∃ p : W, p <+: x ∧ a ++ E f p = z
def Clear (f g : M) (a b x y : W) (n : ℕ) :=
  ∀ t : W, Hit f a x t → Hit g b y t → t.length < n → False

theorem fork {x y : W} (l : x.length ≤ y.length) (h : ¬ x <+: y) :
    ∃ (t : W) (i j : Bool), i ≠ j ∧ t ++ [i] <+: x ∧ t ++ [j] <+: y := by
  induction x generalizing y with
  | nil => simp at h
  | cons i x ih =>
    cases y with
    | nil => simp at l
    | cons j y =>
      by_cases e : i = j
      · subst j
        obtain ⟨t,u,v,h₁,h₂,h₃⟩ := ih (y:=y) (by simpa using l) (by simpa using h)
        exact ⟨i::t,u,v,h₁,cons_prefix_cons.mpr ⟨rfl,h₂⟩,cons_prefix_cons.mpr ⟨rfl,h₃⟩⟩
      · exact ⟨[],i,j,e,by simp,by simp⟩

theorem forkStrip {a t x y : W} {i j : Bool} (d : i ≠ j)
    (h : t ++ [i] <+: a ++ x) (k : t ++ [j] <+: a ++ y) :
    ∃ u : W, t = a ++ u ∧ u ++ [i] <+: x ∧ u ++ [j] <+: y := by
  by_cases l : t.length < a.length
  · have e : t ++ [i] <+: a := prefix_of_prefix_length_le h (prefix_append _ _) (by simp; omega)
    have e' : t ++ [j] <+: a := prefix_of_prefix_length_le k (prefix_append _ _) (by simp; omega)
    have := (prefix_of_prefix_length_le e e' (by simp)).eq_of_length (by simp)
    simp [d] at this
  have p : a <+: t := prefix_of_prefix_length_le (prefix_append _ _)
    ((prefix_append _ _).trans h) (by omega)
  obtain ⟨u,rfl⟩ := p
  exact ⟨u,rfl,by simpa using h,by simpa using k⟩

theorem forkHit {f : M} (hf : Sharp f) {x y a t : W} {i j : Bool} (d : i ≠ j)
    (h : t ++ [i] <+: a ++ E f x) (k : t ++ [j] <+: a ++ E f y) : Hit f a x t := by
  induction x generalizing y a t with
  | nil =>
    obtain ⟨u,_,e,_⟩ := forkStrip d h k
    simp at e
  | cons m x ih =>
    obtain ⟨u,rfl,e,e'⟩ := forkStrip d h k
    by_cases hu : u = []
    · subst u; exact ⟨[],by simp,rfl⟩
    cases y with
    | nil => simp at e'
    | cons n y =>
      have eq : m = n := by
        obtain ⟨r,hr⟩ := e
        obtain ⟨s,hs⟩ := e'
        simp only [ec,append_assoc] at hr hs
        have hm := congrArg hd hr
        have hn := congrArg hd hs
        rw [hdapp hu,hdapp (hf.1 m)] at hm
        rw [hdapp hu,hdapp (hf.1 n)] at hn
        exact hf.2 (hm.symm.trans hn)
      subst n
      obtain ⟨p,hp,hp'⟩ := ih (a:=f m) (y:=y) e e'
      exact ⟨m::p,cons_prefix_cons.mpr ⟨rfl,hp⟩,by rw [ec,hp']⟩

theorem forced {f g : M} (hf : Sharp f) (hg : Sharp g) {a b x y x' y' z z' : W}
    (h₁ : z <+: a ++ E f x) (h₂ : z <+: b ++ E g y)
    (k₁ : z' <+: a ++ E f x') (k₂ : z' <+: b ++ E g y')
    (l : z.length ≤ z'.length) (c : Clear f g a b x y z.length) : z <+: z' := by
  by_contra hn
  obtain ⟨t,i,j,d,h,k⟩ := fork l hn
  have := h.length_le
  simp at this
  exact c t (forkHit hf d (h.trans h₁) (k.trans k₁))
    (forkHit hg d (h.trans h₂) (k.trans k₂)) (by omega)

def pool (f : M) (a : W) : Finset W :=
  a.tails.toFinset ∪ (f false).tail.tails.toFinset ∪ (f true).tail.tails.toFinset
theorem inpool {f : M} {a r : W} :
    r ∈ pool f a ↔ r <:+ a ∨ ∃ i, r <:+ (f i).tail := by
  simp [pool,mem_tails,Bool.exists_bool,or_assoc]
theorem cut {f : M} {a x z : W} (h : z <+: a ++ E f x) :
    ∃ p t r : W, x = p ++ t ∧ a ++ E f p = z ++ r ∧
      ((p = [] ∧ r <:+ a) ∨ ∃ i, r <:+ (f i).tail) := by
  induction x generalizing z a with
  | nil =>
    simp only [e0,append_nil] at h
    obtain ⟨r,rfl⟩ := h
    exact ⟨[],[],r,rfl,by simp,.inl ⟨rfl,z,rfl⟩⟩
  | cons i x ih =>
    by_cases l : z.length ≤ a.length
    · obtain ⟨r,rfl⟩ := prefix_of_prefix_length_le h (prefix_append _ _) l
      exact ⟨[],i::x,r,rfl,by simp,.inl ⟨rfl,z,rfl⟩⟩
    obtain ⟨u,rfl⟩ := prefix_of_prefix_length_le (prefix_append _ _) h (by omega)
    simp only [ec,prefix_append_right_inj] at h
    obtain ⟨p,t,r,e,d,hr⟩ := ih h
    refine ⟨i::p,t,r,by rw [e];rfl,by rw [ec,d,append_assoc],.inr ?_⟩
    rcases hr with ⟨rfl,hr⟩|hr
    · refine ⟨i, suffix_of_suffix_length_le hr (tail_suffix _) ?_⟩
      have := congrArg List.length d
      simp only [e0,length_append,length_nil,length_tail] at this l ⊢
      omega
    · exact hr

theorem cover {f : M} {a x z : W} (h : z <+: a ++ E f x) :
    ∃ p t r : W, x = p ++ t ∧ a ++ E f p = z ++ r ∧ r ∈ pool f a := by
  obtain ⟨p,t,r,e,d,hr⟩ := cut h
  exact ⟨p,t,r,e,d,inpool.mpr (hr.imp And.right id)⟩

theorem Hit.up {f : M} {a p x z r u : W} (h : Hit f r x u) (e : a ++ E f p = z ++ r) :
    Hit f a (p++x) (z++u) := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨p++q,by simpa using hq,by rw [ea,← append_assoc,e,append_assoc]⟩

def First (f g : M) (a b x y : W) :=
  a ++ E f x = b ++ E g y ∧ Clear f g a b x y (a ++ E f x).length

theorem first_unique {f g : M} (hf : Sharp f) (hg : Sharp g)
    {a b x y x' y' : W} (h : First f g a b x y) (k : First f g a b x' y') :
    x = x' ∧ y = y' := by
  have aux {s t u v : W} (H : First f g a b s t) (K : First f g a b u v)
      (l : (a ++ E f s).length ≤ (a ++ E f u).length) :
      s = u ∧ t = v := by
    have p := forced hf hg (x:=s) (y:=t) (x':=u) (y':=v)
      prefix_rfl (by rw [H.1]) prefix_rfl (by rw [K.1]) l H.2
    have q := p
    rw [H.1,K.1] at q
    have ps := epref hf ((prefix_append_right_inj a).mp p)
    have pt := epref hg ((prefix_append_right_inj b).mp q)
    have l' : (a ++ E f u).length ≤ (a ++ E f s).length := by
      by_contra! lt
      exact K.2 _ ⟨s,ps,rfl⟩ ⟨t,pt,H.1.symm⟩ lt
    have eq := p.eq_of_length_le l'
    refine ⟨eeq hf (append_cancel_left eq),eeq hg (append_cancel_left (as:=b) ?_)⟩
    exact H.1.symm.trans (eq.trans K.1)
  rcases Nat.le_total (a ++ E f x).length (a ++ E f x').length with l|l
  · exact aux h k l
  · have := aux k h l; exact ⟨this.1.symm,this.2.symm⟩

theorem first_cut {f g : M} (hf : Sharp f)
    {a b p x y : W} (hx : x ≠ []) (h : a ++ E f (p++x) = b ++ E g y)
    (c : ∀ t : W, Hit f a (p++x) t → Hit g b y t → (a ++ E f p).length ≤ t.length →
      t.length < (a ++ E f (p++x)).length → False) :
    ∃ r v : W, r ∈ pool g b ∧ First f g [] r x v := by
  rw [ea,←append_assoc] at h
  obtain ⟨q,v,r,rfl,e,hr⟩ := cover (f:=g) (a:=b) (x:=y)
    (z:=a ++ E f p) (by rw [← h]; simp)
  rw [ea,←append_assoc,e,append_assoc (a++E f p) r] at h
  refine ⟨r,v,hr,by simpa using append_cancel_left h,?_⟩
  intro t ht kt lt
  apply c _ (ht.up (p:=p) (a:=a) (z:=a++E f p) (by simp)) (kt.up e)
  · simp
  · simp only [ea,length_append,nil_append] at lt ⊢
    omega
end BPC
namespace BPC
open List

variable {f g F G : M} {a b x y p q : W}
theorem First.symm (h : First f g a b x y) : First g f b a y x :=
  ⟨h.1.symm,fun t u v l => h.2 t v u (by rw [h.1];exact l)⟩

def Block (f g : M) (x y : W) := x ≠ [] ∧ y ≠ [] ∧ E f x = E g y ∧
  ∀ t, Hit f [] x t → Hit g [] y t → 0 < t.length → t.length < (E f x).length → False
theorem Block.symm (h : Block f g x y) : Block g f y x :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun t u v k l => h.2.2.2 t v u k (by rw [h.2.2.1];exact l)⟩

theorem block_first (hf : Sharp f) {i} (h : Block f g (i::x) y) :
    First f g (f i) [] x y := by
  refine ⟨h.2.2.1,?_⟩
  intro t ht kt lt
  obtain ⟨s,hs,rfl⟩ := ht
  exact h.2.2.2 _ ⟨i::s,cons_prefix_cons.mpr ⟨rfl,hs⟩,rfl⟩ kt
    (by have := length_pos_of_ne_nil (hf.1 i); simp only [length_append,ec];omega) lt

theorem block_unique (hf : Sharp f) (hg : Sharp g)
    {u v : W} (h : Block f g x y) (k : Block f g u v) (e : hd x = hd u) :
    x = u ∧ y = v := by
  have hx := h.1
  have hu := k.1
  cases x with
  | nil => contradiction
  | cons i x =>
    cases u with
    | nil => contradiction
    | cons j u =>
      change i = j at e
      subst j
      obtain ⟨rfl,rfl⟩ := first_unique hf hg (block_first hf h) (block_first hf k)
      exact ⟨rfl,rfl⟩

theorem pool_mono (hf : Sharp f) (hg : Sharp g) (k : First f g a b p q)
    (hb : ∀ i, Block f g (F i) (G i)) :
    (pool F p).card ≤ (pool g b).card := by
  classical
  have all (u : W) (hu : u ∈ pool F p) :
      ∃ r : W, r ∈ pool g b ∧ ∃ v : W, First f g [] r u v := by
    by_cases eu : u = []
    · subst u
      refine ⟨[],inpool.mpr (.inl (nil_suffix)),[],rfl,?_⟩
      intro t _ _ l
      simp at l
    rcases inpool.mp hu with ⟨d,rfl⟩|⟨i,hi⟩
    · obtain ⟨r,v,hr,c⟩ := first_cut hf eu k.1 (fun t ht kt _ => k.2 t ht kt)
      exact ⟨r,hr,v,c⟩
    · have h := hb i
      have l := hi.length_le
      have l' := length_pos_of_ne_nil h.1
      rw [length_tail] at l
      obtain ⟨d,e⟩ := hi.trans (tail_suffix _)
      rw [← e] at h l'
      rw [length_append] at l'
      have ld : d ≠ [] := by
        intro hd
        rw [← e,hd,nil_append] at l
        simp only [hd,length_nil] at l';omega
      have he : [] ++ E f (d++u) = [] ++ E g (G i) := h.2.2.1
      obtain ⟨r,v,hr,c⟩ := first_cut hf eu he (fun t ht kt m =>
        h.2.2.2 t ht kt (lt_of_lt_of_le (lt_of_lt_of_le (length_pos_of_ne_nil ld)
          (low hf.mark d)) m))
      have hr' : r ∈ pool g b := by
        rcases inpool.mp hr with he|he
        · rw [eq_nil_of_suffix_nil he];exact inpool.mpr (.inl nil_suffix)
        · exact inpool.mpr (.inr he)
      exact ⟨r,hr',v,c⟩
  choose! R hR hR' using all
  apply Finset.card_le_card_of_injOn R
  · exact fun x hx => hR x hx
  · intro s hs t ht e
    obtain ⟨v,hv⟩ := hR' s hs
    obtain ⟨w,hw⟩ := hR' t ht
    change R s = R t at e
    rw [e] at hv
    exact (first_unique hf hg hv hw).1

theorem findFirst {u v z : W} (hx : Hit f a u z) (hy : Hit g b v z) :
    ∃ p q : W, p <+: u ∧ q <+: v ∧ First f g a b p q := by
  classical
  let P (n : ℕ) := ∃ t : W, Hit f a u t ∧ Hit g b v t ∧ t.length = n
  have ex : ∃ n, P n := ⟨_,z,hx,hy,rfl⟩
  obtain ⟨t,⟨p,hp,e⟩,⟨q,hq,d⟩,l⟩ := Nat.find_spec ex
  refine ⟨p,q,hp,hq,e.trans d.symm,?_⟩
  rintro s ⟨i,hi,rfl⟩ ⟨j,hj,ej⟩ lt
  rw [e,l] at lt
  exact Nat.find_min ex lt ⟨_,⟨i,hi.trans hp,rfl⟩,⟨j,hj.trans hq,ej⟩,rfl⟩

theorem findBlock (hf : Sharp f) (hg : Sharp g) (e : E f x = E g y) (ne : x ≠ []) :
    ∃ u v : W, u <+: x ∧ v <+: y ∧ Block f g u v := by
  classical
  let P (n : ℕ) := ∃ t : W, Hit f [] x t ∧ Hit g [] y t ∧ 0 < t.length ∧ t.length = n
  have ex : ∃ n, P n := ⟨_,_,⟨x,prefix_rfl,rfl⟩,⟨y,prefix_rfl,e.symm⟩,
    lt_of_lt_of_le (length_pos_of_ne_nil ne) (low hf.mark _),rfl⟩
  obtain ⟨t,⟨p,hp,ep⟩,⟨q,hq,eq⟩,pos,l⟩ := Nat.find_spec ex
  simp only [nil_append] at ep eq
  refine ⟨p,q,hp,hq,?_,?_,ep.trans eq.symm,?_⟩
  · rintro rfl; simp [←ep] at pos
  · rintro rfl; simp [←eq] at pos
  · rintro s ⟨i,hi,rfl⟩ ⟨j,hj,ej⟩ k lt
    rw [ep,l] at lt
    exact Nat.find_min ex lt ⟨_,⟨i,hi.trans hp,rfl⟩,⟨j,hj.trans hq,ej⟩,k,rfl⟩

theorem factor (hf : Sharp f) (hg : Sharp g) (e : E f x = E g y) :
    ∃ (F G : M) (w : W), x = E F w ∧ y = E G w ∧
      ∀ i ∈ w, Block f g (F i) (G i) ∧ hd (F i) = i := by
  classical
  have avail (i : Bool) (h : ∃ u v : W, Block f g u v ∧ hd u = i) :
      ∃ u v : W, Block f g u v ∧ hd u = i := h
  choose! F G h using avail
  refine ⟨F,G,?_⟩
  induction n : x.length using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hx : x = []
    · subst x
      have := eeq hg (x:=[]) e
      subst y
      exact ⟨[],rfl,rfl,by simp⟩
    obtain ⟨u,v,⟨s,rfl⟩,⟨t,rfl⟩,b⟩ := findBlock hf hg e hx
    rw [ea,ea,b.2.2.1] at e
    have lu := length_pos_of_ne_nil b.1
    rw [length_append] at n
    obtain ⟨w,rfl,rfl,hw⟩ := ih s.length (by omega) (x:=s) (y:=t) (append_cancel_left e) rfl
    have hh := h (hd u) ⟨_,_,b,rfl⟩
    obtain ⟨hu,hv⟩ := block_unique hf hg hh.1 b hh.2
    refine ⟨hd u :: w,by rw [ec,hu],by rw [ec,hv],?_⟩
    intro i hi
    rcases mem_cons.mp hi with rfl|hi
    · exact hh
    · exact hw i hi

theorem sharp_blocks (hf : Sharp f) (hg : Sharp g)
    (h : ∀ i, Block f g (F i) (G i) ∧ hd (F i) = i) : Sharp F ∧ Sharp G := by
  refine ⟨⟨fun i => (h i).1.1,?_⟩,⟨fun i => (h i).1.2.1,?_⟩⟩
  · intro i j e
    exact (h i).2.symm.trans (e.trans (h j).2)
  · intro i j e
    obtain ⟨_,d⟩ := block_unique hg hf (h i).1.symm (h j).1.symm e
    exact (h i).2.symm.trans ((congrArg hd d).trans (h j).2)

theorem pool_bound (f : M) (a : W) :
    a.length < (pool f a).card ∧ ∀ i, (f i).length ≤ (pool f a).card := by
  have aux (t : W) (h : ∀ r, r <:+ t → r ∈ pool f a) : t.length < (pool f a).card := by
    have hh : (Finset.range (t.length + 1)).card ≤ (pool f a).card := by
      apply Finset.card_le_card_of_injOn (fun n => t.drop n)
      · exact fun n _ => h _ (drop_suffix _ _)
      · intro m hm n hn e
        have := congrArg List.length e
        simp only [length_drop] at this
        have := Finset.mem_range.mp hm
        have := Finset.mem_range.mp hn
        omega
    simpa using hh
  refine ⟨aux _ (fun r hr => inpool.mpr (.inl hr)),fun i => ?_⟩
  have := aux (f i).tail (fun r hr => inpool.mpr (.inr ⟨i,hr⟩))
  rw [length_tail] at this
  omega
end BPC
namespace BPC
open List
variable {f g : M} {a b p q w z : W}

theorem first_bound (hf : Sharp f) (hg : Sharp g) (k : First f g a b p q) :
    p.length ≤ (pool g b).card := by
  classical
  have all (i : ℕ) (hi : i ∈ Finset.range p.length) :
      ∃ r : W, r ∈ pool g b ∧ ∃ v : W, First f g [] r (p.drop i) v := by
    have h := k
    rw [← take_append_drop i p] at h
    have l := Finset.mem_range.mp hi
    have hn : p.drop i ≠ [] := by simp;omega
    obtain ⟨r,v,hr,c⟩ := first_cut hf hn h.1 (fun t ht kt _ => h.2 t ht kt)
    exact ⟨r,hr,v,c⟩
  choose! R hR hR' using all
  rw [← Finset.card_range p.length]
  apply Finset.card_le_card_of_injOn R
  · exact fun x hx => hR x hx
  · intro s hs t ht e
    obtain ⟨v,hv⟩ := hR' s hs
    obtain ⟨u,hu⟩ := hR' t ht
    change R s = R t at e
    rw [e] at hv
    have := congrArg List.length (first_unique hf hg hv hu).1
    rw [length_drop,length_drop] at this
    have := Finset.mem_range.mp hs
    have := Finset.mem_range.mp ht
    omega

theorem rotdist (hw : Aperiod w) {m n : ℕ} (hm : m < w.length) (hn : n < w.length)
    (e : w.drop m ++ w.take m = w.drop n ++ w.take n) : m = n := by
  have aux (i j : ℕ) (li : i < j) (lj : j < w.length)
      (he : w.drop i ++ w.take i = w.drop j ++ w.take j) : False := by
    obtain ⟨r,hr⟩ := prefix_of_prefix_length_le (take_prefix i w) (take_prefix j w)
      (by simp only [length_take];omega)
    let u := w.drop i ++ w.take i
    have eq (k : ℕ) : w.take k ++ (w.drop k ++ w.take k) = w ++ w.take k := by
      rw [← append_assoc,take_append_drop]
    have comm : u ++ r = r ++ u := by
      apply append_cancel_left (as:=w.take i)
      unfold u
      rw [← append_assoc,eq,append_assoc,hr,←append_assoc,hr]
      exact (eq j).symm.trans (by rw [he])
    have l := congrArg List.length hr
    simp only [length_append,length_take] at l
    have lu : u.length = w.length := by simp [u];omega
    have hu : Aperiod u := by
      intro v n d
      have de := eq i
      change w.take i ++ u = _ at de
      rw [d] at de
      obtain ⟨t,ht,hz⟩ := rot_root _ _ _ _ de
      have := hw t n hz
      have := congrArg List.length ht
      simp only [length_append] at this
      omega
    have := no_commute hu r (by intro h;rw [h,length_nil] at l;omega) comm
    omega
  exact le_antisymm (le_of_not_gt (fun h => aux _ _ h hm e.symm))
    (le_of_not_gt (fun h => aux _ _ h hn e))

theorem triple (h : a ++ E f w = z ++ a) :
    a ++ E f (w++w++w) = (z++z++z) ++ a := by
  simp only [ea]
  rw [←append_assoc,←append_assoc,h,append_assoc z,h,←append_assoc,
    append_assoc (z++z),h,←append_assoc]

theorem has_first (hf : Sharp f) (hg : Sharp g) (h : Sol f g a b w) (ap : Aperiod w)
    (la : (pool f a).card < w.length) (lb : (pool g b).card < w.length) :
    ∃ p q : W, p <+: w ∧ q <+: w ∧ First f g a b p q := by
  classical
  obtain ⟨_,z,ef,eg⟩ := h
  have lz := congrArg List.length ef
  simp only [length_append] at lz
  have lw := low hf.mark w
  have la' := (pool_bound f a).1
  let u := w++w++w
  by_contra hn
  have nc (t : W) (ht : Hit f a u t) (kt : Hit g b u t) : False := by
    obtain ⟨p,q,hp,hq,k⟩ := findFirst ht kt
    exact hn ⟨p,q,prefix_of_prefix_length_le hp
      ((prefix_append w w).trans (prefix_append _ _)) ((first_bound hf hg k).trans lb.le),
      prefix_of_prefix_length_le hq ((prefix_append w w).trans (prefix_append _ _))
        ((first_bound hg hf k.symm).trans la.le),k⟩
  let rot (i : ℕ) := w.drop i ++ w.take i
  have lr (i : ℕ) : (E f (rot i)).length = z.length := by
    have := congrArg List.length (ea f (w.take i) (w.drop i))
    rw [take_append_drop,length_append] at this
    simp only [rot,ea,length_append];omega
  have all (i : ℕ) (hi : i ∈ Finset.range w.length) :
      ∃ r : W, r ∈ pool g b ∧ ∃ v : W, E f (rot i) <+: r ++ E g v ∧
        Clear f g [] r (rot i) v (E f (rot i)).length := by
    let s := w.take i
    let t := w.drop i
    let d := a ++ E f s
    have eu : u = s ++ (rot i ++ (t ++ w)) := by
      unfold u s rot t
      simp only [← append_assoc,take_append_drop]
      rw [append_assoc w (take i w),take_append_drop]
    have ep : d ++ E f (rot i) <+: a ++ E f u := by
      rw [eu]
      simp [d]
    have hp : d ++ E f (rot i) <+: b ++ E g u := by
      have eh : a ++ E f u = z++z++z++a := triple ef
      rw [eh] at ep
      have el : d.length ≤ a.length + (E f w).length := by
        unfold d s
        rw [length_append]
        have eq := congrArg List.length (ea f (w.take i) (w.drop i))
        rw [take_append_drop,length_append] at eq
        omega
      have hh := prefix_of_prefix_length_le ep (prefix_append _ _)
        (by simp only [length_append,lr];omega)
      rw [show b ++ E g u = _ from triple eg]
      exact prefix_append_of_prefix hh
    obtain ⟨j,v,r,ej,er,hr⟩ := cover (f:=g) (a:=b) (x:=u)
      ((prefix_append _ _).trans hp)
    rw [ej,ea g,←append_assoc b,er,append_assoc d] at hp
    refine ⟨r,hr,v,(prefix_append_right_inj _).mp hp,?_⟩
    intro c hc kc _
    refine nc (d++c) ?_ ?_
    · rw [eu]
      obtain ⟨i,hi,rfl⟩ := hc
      exact ⟨s++i,(prefix_append_right_inj _).mpr (prefix_append_of_prefix hi),
        by simp [d]⟩
    · rw [ej]
      exact kc.up er
  choose! R hR V hv hc using all
  have : (Finset.range w.length).card ≤ (pool g b).card := by
    apply Finset.card_le_card_of_injOn R
    · exact fun x hx => hR x hx
    · intro i hi j hj e
      change R i = R j at e
      have hj' := hv j hj
      rw [←e] at hj'
      have eq := (lr i).trans (lr j).symm
      have d := forced hf hg (x:=rot i) (x':=rot j)
        prefix_rfl (hv i hi) prefix_rfl hj' eq.le (hc i hi)
      exact rotdist ap (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
        (eeq hf (d.eq_of_length eq))
  rw [Finset.card_range] at this
  omega
end BPC
namespace BPC
open List
variable {f g F G : M} {a b p q w z r x y : W} {n : ℕ}

def Good (f g : M) (a b r w : W) := Sol f g a b w ∧ r <:+ w
def Least (f g : M) (a b r w : W) := Good f g a b r w ∧
  ∀ v, Good f g a b r v → w.length ≤ v.length

theorem minimum (h : Good f g a b r w) : ∃ x, Least f g a b r x := by
  classical
  have he : ∃ n, ∃ v, Good f g a b r v ∧ v.length = n := ⟨_,w,h,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec he
  exact ⟨x,hx,fun v hv => e.le.trans (Nat.find_min' he ⟨_,hv,rfl⟩)⟩

theorem rot_rep (h : a ++ x = z ++ a) (k : ℕ) : a ++ rep x k = rep z k ++ a := by
  induction k with
  | zero => simp
  | succ k ih => rw [rs,←append_assoc,h,append_assoc,ih,rs,append_assoc]

theorem least_ap (h : Least f g a b r w) (l : 2*r.length < w.length) : Aperiod w := by
  intro u k d
  cases k with
  | zero => simp [d,rs]
  | succ k =>
    subst w
    obtain ⟨⟨⟨hw,z,hz,hz'⟩,hr⟩,hm⟩ := h
    rw [er] at hz hz'
    obtain ⟨s,hs,rfl⟩ := rot_root _ _ _ _ hz
    obtain ⟨t,ht,he⟩ := rot_root _ _ _ _ hz'
    have := rep_eq he
    subst t
    have hw' := length_pos_of_ne_nil hw
    have hu : u.length > 0 := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hw'
    rw [rs u (k+1)] at hr l hw' ⊢
    simp only [length_append,rl,Nat.succ_mul] at l hw' ⊢
    have hsu : r <:+ rep u (k+1) := suffix_of_suffix_length_le hr (suffix_append _ _)
      (by rw [rl,Nat.succ_mul];omega)
    have ll := hm (rep u (k+1)) ⟨⟨by
      apply ne_nil_of_length_pos
      rw [rl,Nat.succ_mul];omega,rep s (k+1),by rw [er];exact rot_rep hs _,
        by rw [er];exact rot_rep ht _⟩,hsu⟩
    rw [rs u (k+1),length_append] at ll
    rw [rl,Nat.succ_mul] at ll
    omega

theorem sides (e : a ++ E f w = z ++ a) : (E f w).length = z.length := by
  have := congrArg List.length e
  simp only [length_append] at this;omega

theorem sol_split (hf : Sharp f) (hg : Sharp g) (h : Sol f g a b w) (k : First f g a b p q)
    (hp : p <+: w) (hq : q <+: w) :
    ∃ (F G : M) (x : W), p ++ E F x = w ++ p ∧ q ++ E G x = w ++ q ∧
      ∀ i ∈ x, Block f g (F i) (G i) ∧ hd (F i) = i := by
  obtain ⟨_,z,ef,eg⟩ := h
  obtain ⟨s,es⟩ := hp
  obtain ⟨t,et⟩ := hq
  have aux {a p s : W} {f : M} (e : p ++ s = w) (he : a ++ E f w = z ++ a) :
      (a ++ E f p) ++ E f (s ++ p) = z ++ (a ++ E f p) := by
    rw [ea,←append_assoc,append_assoc a,←ea,e,he,append_assoc]
  have eq := aux es ef
  rw [k.1,←aux et eg] at eq
  obtain ⟨F,G,x,e,d,hx⟩ := factor hf hg (append_cancel_left eq)
  exact ⟨F,G,x,by rw [←e,←append_assoc,es],by rw [←d,←append_assoc,et],hx⟩

theorem epower (u : W) (i : Bool) (h : ∀ j ∈ u, j = i) : u = rep [i] u.length := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    have := h j mem_cons_self
    subst j
    rw [length_cons,rs]
    exact congrArg (List.cons i) (ih (fun j hj => h j (mem_cons_of_mem _ hj)))

theorem block_bound (hf : Sharp f) (hg : Sharp g) (h : Block f g x y) :
    x.length ≤ (pool g b).card + 1 := by
  have := h.1
  cases x with
  | nil => contradiction
  | cons i x =>
    have l := first_bound hf hg (block_first hf h)
    have hs : pool g [] ⊆ pool g b := by
      intro r hr
      rcases inpool.mp hr with d|d
      · rw [eq_nil_of_suffix_nil d];exact inpool.mpr (.inl nil_suffix)
      · exact inpool.mpr (.inr d)
    exact Nat.succ_le_succ (l.trans (Finset.card_le_card hs))

theorem mixed (hf : Sharp f) (hg : Sharp g) (hw : Aperiod w) (lw : (pool g b).card + 1 < w.length)
    (ep : p ++ E F x = w ++ p) (hs : ∀ i ∈ x, Block f g (F i) (G i) ∧ hd (F i) = i) :
    ∀ i, i ∈ x := by
  intro i
  by_contra hi
  have he := epower x (!i) (by
    intro j hj
    have : j ≠ i := fun e => hi (e ▸ hj)
    cases i <;> cases j <;> first | rfl | contradiction)
  cases x with
  | nil => simp at ep;subst w;simp at lw
  | cons j x =>
    have dj : j = !i := by
      have : j ≠ i := fun e => hi (e ▸ mem_cons_self)
      cases i <;> cases j <;> first | rfl | contradiction
    subst j
    have hb := block_bound (b:=b) hf hg (hs _ mem_cons_self).1
    rw [he,er,length_cons] at ep
    obtain ⟨t,ht,e⟩ := rot_root _ _ _ _ ep
    have lt := hw t _ e
    have := congrArg List.length ht
    simp only [length_append,ec,e0,append_nil] at this
    omega

theorem E_suf {x y : W} (h : x <:+ y) (f : M) : E f x <:+ E f y := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨E f t,(ea _ _ _).symm⟩

theorem ending (hf : Sharp f) (e : a ++ E f w = z ++ a)
    (l : a.length ≤ r.length) (hr : r <:+ w) (hv : r <:+ y) :
    ∃ z' : W, a ++ E f y = z' ++ a := by
  have hs : a <:+ a ++ E f w := ⟨z,e.symm⟩
  have he : E f r <:+ a ++ E f w := suffix_append_of_suffix (E_suf hr f)
  have ha : a <:+ E f r := suffix_of_suffix_length_le hs he (l.trans (low hf.mark r))
  obtain ⟨t,ht⟩ := ha.trans (E_suf hv f)
  exact ⟨a ++ t,by rw [append_assoc,ht]⟩

theorem lift_sol (hf : Sharp f) (hg : Sharp g) (hF : Sharp F)
    (k : First f g a b p q) (hb : ∀ i, Block f g (F i) (G i))
    (h : Sol f g a b w) (hr : r <:+ w) (hv : r <:+ y)
    (la : a.length ≤ r.length) (lb : b.length ≤ r.length)
    (hx : x ≠ []) (ep : p ++ E F x = y ++ p) (eq : q ++ E G x = y ++ q) :
    Sol f g a b y := by
  obtain ⟨_,z,ef,eg⟩ := h
  obtain ⟨s,hs⟩ := ending hf ef la hr hv
  obtain ⟨t,ht⟩ := ending hg eg lb hr hv
  have aux {f F : M} {a p s : W} (e : p ++ E F x = y ++ p)
      (d : a ++ E f y = s ++ a) :
      (a ++ E f p) ++ E f (E F x) = s ++ (a ++ E f p) := by
    rw [append_assoc,←ea,e,ea,←append_assoc,d,append_assoc]
  have ce : E f (E F x) = E g (E G x) := by
    clear * - hb
    induction x with
    | nil => rfl
    | cons i u ih => rw [ec,ec,ea,ea,(hb i).2.2.1,ih]
  have m := aux ep hs
  rw [ce,k.1,aux eq ht] at m
  have := append_cancel_right m
  subst t
  refine ⟨?_,s,hs,ht⟩
  have := sides ep
  exact ne_nil_of_length_pos (this ▸ lt_of_lt_of_le (length_pos_of_ne_nil hx) (low hF.mark x))

theorem preserve {v t : W} (hp : p ++ E F x = w ++ p) (hp' : p ++ E F v = y ++ p)
    (h : t <:+ x) (h' : t <:+ v) (l : r.length + p.length ≤ (E F t).length)
    (hr : r <:+ w) : r <:+ y := by
  have aux {x w : W} (he : p ++ E F x = w ++ p) (hs : t <:+ x) :
      E F t <:+ w ++ p := he ▸ suffix_append_of_suffix (l₂:=p) (E_suf hs F)
  have hz := aux hp h
  have hz' := aux hp' h'
  obtain ⟨d,ed⟩ := hr
  have hs : r ++ p <:+ w ++ p := ⟨d,by rw [← append_assoc,ed]⟩
  have ls : r ++ p <:+ E F t := suffix_of_suffix_length_le hs hz (by simpa using l)
  obtain ⟨d',e'⟩ := ls.trans hz'
  exact ⟨d',append_cancel_right (bs:=p) (by rw [append_assoc];exact e')⟩

def words : ℕ → List W := Nat.rec [[]] (fun _ L =>
  [] :: (L.map (List.cons false) ++ L.map (List.cons true)))
theorem mem_words (w : W) (n : ℕ) : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    change w ∈ [] :: ((words n).map (List.cons false) ++ (words n).map (List.cons true)) ↔ _
    cases w with
    | nil => simp
    | cons i w =>
      cases i <;> simp [ih]
def ws (n : ℕ) := (words n).toFinset
theorem mem_ws {w : W} {n : ℕ} : w ∈ ws n ↔ w.length ≤ n := by simp [ws,mem_words]
theorem ws_card (n : ℕ) : (ws n).card ≤ (words n).length := List.toFinset_card_le _

def Bal (f g : M) := ∀ i, (f i).length = (g i).length
theorem bal_len (h : Bal f g) (v : W) : (E f v).length = (E g v).length := by
  induction v with
  | nil => rfl
  | cons i x ih => simp only [ec,length_append,h i,ih]

theorem dichotomy (hf : Sharp f) (hg : Sharp g) (hm : ∀ i, i ∈ x)
    (hl : (E f x).length = (E g x).length) : Bal f g ∨
      ∀ v, 3 * v.length ≤ (E f v).length + (E g v).length := by
  have aux (i : Bool) (h : (f i).length = (g i).length) : Bal f g := by
    have cmp (F G : M) (hle : ∀ j, (F j).length ≤ (G j).length)
        (eq : (E F x).length = (E G x).length) : Bal F G := by
      suffices ∀ j ∈ x, (F j).length = (G j).length from fun j => this _ (hm j)
      clear * - hle eq
      induction x with
      | nil => simp
      | cons j x ih =>
        have le : (E F x).length ≤ (E G x).length := by
          clear * - hle
          induction x with
          | nil => simp
          | cons k x ht => simp only [ec,length_append];exact Nat.add_le_add (hle k) ht
        have := hle j
        simp only [ec,length_append] at eq
        intro k hk
        rcases mem_cons.mp hk with rfl|hk
        · omega
        · exact ih (by omega) k hk
    rcases Nat.le_total (f (!i)).length (g (!i)).length with l|l
    · exact cmp f g (fun j => by cases i <;> cases j <;> simp_all only [Bool.not_true,
        Bool.not_false,le_refl] <;> omega) hl
    · have hh := cmp g f (fun j => by cases i <;> cases j <;> simp_all only [Bool.not_true,
        Bool.not_false,le_refl] <;> omega) hl.symm
      exact fun j => (hh j).symm
  by_cases h : Bal f g
  · exact .inl h
  right
  intro v
  induction v with
  | nil => simp
  | cons i v ih =>
    have l := length_pos_of_ne_nil (hf.1 i)
    have l' := length_pos_of_ne_nil (hg.1 i)
    have ne : (f i).length ≠ (g i).length := fun eq => h (aux i eq)
    simp only [ec,length_append,length_cons]
    omega

theorem split_state (e : a ++ E f w = z ++ a) (i : ℕ) :
    ∃ u : W, u.length = a.length ∧
      a ++ E f (w.take i) = z.take (E f (w.take i)).length ++ u ∧
      u ++ E f (w.drop i) = z.drop (E f (w.take i)).length ++ a := by
  have eq := ea f (w.take i) (w.drop i)
  rw [take_append_drop] at eq
  have l := sides e
  rw [eq,length_append] at l
  rw [eq,←append_assoc] at e
  let k := (E f (w.take i)).length
  have lk : (z.take k).length = k := by rw [length_take,Nat.min_eq_left (by unfold k;omega)]
  have hp : z.take k <+: a ++ E f (w.take i) := prefix_of_prefix_length_le
    ((take_prefix k z).trans (prefix_append z a)) (by rw [←e];simp)
    (by rw [lk,length_append];unfold k;omega)
  obtain ⟨u,hu⟩ := hp
  have lu := congrArg List.length hu
  rw [length_append,lk,length_append] at lu
  refine ⟨u,by unfold k at lu;omega,hu.symm,?_⟩
  apply append_cancel_left (as:=z.take k)
  rw [←append_assoc,hu,e,←append_assoc,take_append_drop]

def pump (n : ℕ) := (words n).length * (words n).length + 3*n + 1
theorem balanced_small (hf : Sharp f) (hg : Sharp g) (hb : Bal f g)
    (h : Least f g a b r w) (la : a.length ≤ n) (lb : b.length ≤ n)
    (lr : r.length ≤ 3*n) : w.length ≤ pump n := by
  obtain ⟨⟨⟨_,z,ef,eg⟩,hr⟩,hm⟩ := h
  choose U lu pre post using split_state ef
  choose V lv pre' post' using split_state eg
  have cn (i j : ℕ) (li : i < j) (lj : j < w.length - 3*n)
      (e : (U i,V i) = (U j,V j)) : False := by
    have aux {f : M} {a : W} (u : ℕ → W)
        (p : a ++ E f (w.take i) = z.take (E f (w.take i)).length ++ u i)
        (q : u j ++ E f (w.drop j) = z.drop (E f (w.take j)).length ++ a)
        (e : u i = u j) :
        a ++ E f (w.take i ++ w.drop j) =
          z.take (E f (w.take i)).length ++ z.drop (E f (w.take j)).length ++ a := by
      rw [ea,←append_assoc,p,append_assoc,e,q,append_assoc]
    have g' := aux V (pre' i) (post' j) (congrArg Prod.snd e)
    rw [←bal_len hb,←bal_len hb] at g'
    have hs : r <:+ w.drop j := suffix_of_suffix_length_le hr (drop_suffix _ _)
      (by rw [length_drop];omega)
    have l := hm _ ⟨⟨ne_nil_of_length_pos (by
      simp only [length_append,length_drop];omega),_,
      aux U (pre i) (post j) (congrArg Prod.fst e),g'⟩,suffix_append_of_suffix hs⟩
    simp only [length_append,length_take,length_drop] at l
    omega
  have c : (Finset.range (w.length - 3*n)).card ≤ ((ws n) ×ˢ (ws n)).card := by
    apply Finset.card_le_card_of_injOn (fun i => (U i,V i))
    · exact fun i _ => Finset.mem_product.mpr
        ⟨mem_ws.mpr ((lu i).le.trans la),mem_ws.mpr ((lv i).le.trans lb)⟩
    · intro i hi j hj e
      rcases lt_trichotomy i j with h|h|h
      · exact (cn _ _ h (Finset.mem_range.mp hj) e).elim
      · exact h
      · exact (cn _ _ h (Finset.mem_range.mp hi) e.symm).elim
  rw [Finset.card_range,Finset.card_product] at c
  have := c.trans (Nat.mul_le_mul (ws_card n) (ws_card n))
  unfold pump;omega
end BPC
namespace BPC
open List
variable {f g F G : M} {a b p q w z r x y : W} {n : ℕ}

def Valid (n : ℕ) (f g : M) (a b r w : W) := Sharp f ∧ Sharp g ∧
  (pool f a).card ≤ n ∧ (pool g b).card ≤ n ∧ r.length = 2*n ∧ Least f g a b r w

def base (n : ℕ) := pump n * n + 5*n + 2

theorem step (h : Valid n f g a b r w) (l : base n < w.length) :
    ∃ (F G : M) (p q t v : W), Valid n F G p q t v ∧
      v.length < w.length ∧ w.length ≤ v.length * n := by
  obtain ⟨hf,hg,lf,lg,lr,hm⟩ := h
  unfold base at l
  have ap := least_ap hm (by omega)
  obtain ⟨p,q,hp,hq,k⟩ := has_first hf hg hm.1.1 ap (by omega) (by omega)
  obtain ⟨F,G,x,ep,eq,hs⟩ := sol_split hf hg hm.1.1 k hp hq
  have all := mixed (b:=b) hf hg ap (by omega) ep hs
  have hh := fun i => hs i (all i)
  obtain ⟨hF,hG⟩ := sharp_blocks hf hg hh
  have hb := fun i => (hh i).1
  have lF := (pool_mono hf hg k hb).trans lg
  have lG := (pool_mono hg hf k.symm (fun i => (hb i).symm)).trans lf
  have lp := (pool_bound F p).1.trans_le lF
  have lq := (pool_bound G q).1.trans_le lG
  have la := (pool_bound f a).1.trans_le lf
  have lb := (pool_bound g b).1.trans_le lg
  have Fbound := fun i => ((pool_bound F p).2 i).trans lF
  have lx : pump n < x.length := by
    have m := high Fbound x
    rw [sides ep] at m
    by_contra! hn
    have := m.trans (Nat.mul_le_mul_right n hn)
    omega
  have sx : Sol F G p q x := ⟨ne_nil_of_length_pos (by omega),w,ep,eq⟩
  have red (m : ℕ) (lm : m ≤ 3*n)
      (hc : ∀ t : W, t.length = m → 3*n ≤ (E F t).length ∨ 3*n ≤ (E G t).length) :
      ∃ t v : W, t.length = m ∧ Least F G p q t v ∧ v.length ≤ x.length ∧
        w.length ≤ v.length * n := by
    let t := x.drop (x.length - m)
    have le : t.length = m := by unfold t;rw [length_drop];unfold pump at lx;omega
    have ht : t <:+ x := drop_suffix _ _
    obtain ⟨v,hv⟩ := minimum (r:=t) ⟨sx,ht⟩
    refine ⟨t,v,le,hv,hv.2 _ ⟨sx,ht⟩,?_⟩
    obtain ⟨vne,y,ey,ey'⟩ := hv.1.1
    have hr : r <:+ y := by
      rcases hc t le with big|big
      · exact preserve ep ey ht hv.1.2 (by omega) hm.1.2
      · exact preserve eq ey' ht hv.1.2 (by omega) hm.1.2
    have sy := lift_sol hf hg hF k hb hm.1.1 hm.1.2 hr (by omega) (by omega) vne ey ey'
    exact (hm.2 y ⟨sy,hr⟩).trans ((sides ey).ge.trans (high Fbound v))
  rcases dichotomy hF hG all ((sides ep).trans (sides eq).symm) with bal|dbl
  · obtain ⟨t,v,ltv,hv,_,le⟩ := red (3*n) le_rfl (fun t e =>
      Or.inl (e ▸ low hF.mark t))
    have ht := balanced_small hF hG bal hv lp.le lq.le ltv.le
    have := le.trans (Nat.mul_le_mul_right n ht)
    omega
  · obtain ⟨t,v,ltv,hv,le,le'⟩ := red (2*n) (by omega) (fun t e => by
      have := dbl t
      omega)
    refine ⟨F,G,p,q,t,v,⟨hF,hG,lF,lG,ltv,hv⟩,?_,le'⟩
    have m := dbl x
    rw [sides ep,sides eq] at m
    omega

abbrev Code := W × W × W × W × W × W × W
def code (f g : M) (a b r : W) : Code := (f false,f true,g false,g true,a,b,r)
def codes (n : ℕ) : Finset Code :=
  ws n ×ˢ ws n ×ˢ ws n ×ˢ ws n ×ˢ ws n ×ˢ ws n ×ˢ ws (2*n)
def countCodes (n : ℕ) := (words n).length * ((words n).length * ((words n).length *
  ((words n).length * ((words n).length * ((words n).length * (words (2*n)).length)))))
theorem codes_bound (n : ℕ) : (codes n).card ≤ countCodes n := by
  simp only [codes,countCodes,Finset.card_product]
  repeat' first | exact ws_card _ | apply Nat.mul_le_mul

theorem code_mem (h : Valid n f g a b r w) : code f g a b r ∈ codes n := by
  obtain ⟨_,_,lf,lg,lr,_⟩ := h
  simp only [code,codes,Finset.mem_product,mem_ws]
  have hf := pool_bound f a
  have hg := pool_bound g b
  exact ⟨(hf.2 _).trans lf,(hf.2 _).trans lf,(hg.2 _).trans lg,(hg.2 _).trans lg,
    hf.1.le.trans lf,hg.1.le.trans lg,lr.le⟩

theorem cost_unique {s : W} (h : Valid n f g a b r w) (h' : Valid n F G p q s x)
    (e : code f g a b r = code F G p q s) : w.length ≤ x.length := by
  simp only [code,Prod.mk.injEq] at e
  obtain ⟨e₁,e₂,e₃,e₄,rfl,rfl,rfl⟩ := e
  have df : f = F := funext fun i => by cases i <;> assumption
  have dg : g = G := funext fun i => by cases i <;> assumption
  subst F G
  exact h.2.2.2.2.2.2 x h'.2.2.2.2.2.1

def grow (n : ℕ) : ℕ → ℕ := Nat.rec (base n) (fun _ b => b * (n+1))
theorem grow_base (n k : ℕ) : base n ≤ grow n k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => change base n ≤ grow n k * (n+1);rw [Nat.mul_succ];omega

theorem descent (k : ℕ) (S : Finset Code) (hs : S.card ≤ k) (h : Valid n f g a b r w)
    (hc : ∀ (F G : M) (p q t v : W), Valid n F G p q t v → v.length ≤ w.length →
      code F G p q t ∈ S) : w.length ≤ grow n k := by
  classical
  induction k generalizing S f g a b r w with
  | zero =>
    have := Finset.card_pos.mpr ⟨_,hc _ _ _ _ _ _ h le_rfl⟩
    omega
  | succ k ih =>
    by_cases small : w.length ≤ base n
    · exact small.trans (grow_base _ _)
    obtain ⟨F,G,p,q,t,v,hv,lt,le⟩ := step h (by omega)
    have m := hc _ _ _ _ _ _ h le_rfl
    have hh := ih (S.erase (code f g a b r))
      (by rw [Finset.card_erase_of_mem m];omega) hv (by
        intro F' G' p' q' t' v' h' l
        exact Finset.mem_erase.mpr ⟨fun e => (not_le_of_gt (lt_of_le_of_lt l lt))
          (cost_unique h h' e.symm),hc _ _ _ _ _ _ h' (l.trans lt.le)⟩)
    exact le.trans (Nat.mul_le_mul hh (Nat.le_succ n))

def bound (n : ℕ) := grow n (countCodes n)
theorem marked (hf : Sharp f) (hg : Sharp g) (lf : (pool f a).card ≤ n)
    (lg : (pool g b).card ≤ n) (h : Sol f g a b w) :
    ∃ x : W, Sol f g a b x ∧ x.length ≤ bound n := by
  by_cases l : w.length ≤ 2*n
  · exact ⟨w,h,l.trans (le_trans (b:=base n) (by unfold base;omega) (grow_base _ _))⟩
  let r := w.drop (w.length - 2*n)
  obtain ⟨x,hx⟩ := minimum (r:=r) ⟨h,drop_suffix _ _⟩
  have hv : Valid n f g a b r x :=
    ⟨hf,hg,lf,lg,by unfold r;rw [length_drop];omega,hx⟩
  exact ⟨x,hx.1.1,descent _ _ (codes_bound n) hv (fun _ _ _ _ _ _ h' _ => code_mem h')⟩
end BPC
namespace BPC
open List
variable {f g F G : M} {a b p q w z r x y d : W} {n : ℕ}

def size (f : M) := (f false).length + (f true).length
def Com (f : M) := f false ++ f true = f true ++ f false
def Shift (f F : M) (a : W) := Sharp F ∧ a.length ≤ size f ∧
  ∀ w, a ++ E F w = E f w ++ a

theorem mark_fork {t : W} {i j : Bool} (ne : i ≠ j)
    (u : t ++ [i] <+: f false ++ f true) (v : t ++ [j] <+: f true ++ f false) :
    ∃ (F : M) (a : W), Sharp F ∧ a.length = t.length ∧
      ∀ k, a ++ F k = f k ++ a := by
  induction t generalizing f with
  | nil =>
    simp only [nil_append] at u v
    have nd : ¬ Com f := by
      intro he
      unfold Com at he
      rw [he] at u
      have := (prefix_of_prefix_length_le u v le_rfl).eq_of_length rfl
      simp [ne] at this
    have hf : ∀ k, f k ≠ [] := by
      intro k h
      cases k <;> exact nd (by simp [Com,h])
    have hh {k l s} (p : [s] <+: f k ++ f l) : hd (f k) = s := by
      obtain ⟨r,hr⟩ := p
      rw [←hdapp (hf k) (f l),←hr];rfl
    have hl := hh u
    have hr := hh v
    refine ⟨f,[],⟨hf,?_⟩,rfl,by simp⟩
    intro k l e
    change hd (f k) = hd (f l) at e
    cases k <;> cases l <;> simp_all only [hl,hr,ne,Ne.symm ne,not_false_eq_true]
  | cons c t ih =>
    have nd : ¬ Com f := by
      intro he
      unfold Com at he
      rw [he] at u
      have := (prefix_of_prefix_length_le u v (by simp)).eq_of_length (by simp)
      simp [ne] at this
    have hf : ∀ k, f k ≠ [] := by
      intro k h
      cases k <;> exact nd (by simp [Com,h])
    have hh {k l s} (p : (c::t) ++ [s] <+: f k ++ f l) : f k = c :: (f k).tail := by
      cases e : f k with
      | nil => exact (hf k e).elim
      | cons m x =>
        rw [e] at p
        have := (cons_prefix_cons.mp p).1
        rw [this];rfl
    have hl := hh u
    have hr := hh v
    let g : M := fun k => (f k).tail ++ [c]
    have eq (k) : [c] ++ g k = f k ++ [c] := by
      change (c :: (f k).tail) ++ [c] = _
      cases k
      · rw [←hl]
      · rw [←hr]
    have aux {k l s} (h : (c::t) ++ [s] <+: f k ++ f l) :
        t ++ [s] <+: g k ++ g l := by
      have e : [c] ++ (g k ++ g l) = f k ++ f l ++ [c] := by
        rw [←append_assoc,eq,append_assoc,eq,append_assoc]
      apply (prefix_append_right_inj [c]).mp
      rw [e]
      exact prefix_append_of_prefix h
    obtain ⟨F,a,hF,la,ha⟩ := ih (aux u) (aux v)
    refine ⟨F,[c]++a,hF,by simp [la,Nat.add_comm],fun k => ?_⟩
    rw [append_assoc,ha,←append_assoc,eq,append_assoc]

theorem mark_shift (h : ¬Com f) : ∃ F a, Shift f F a := by
  obtain ⟨t,i,j,d,u,v⟩ := fork (x:=f false ++ f true) (y:=f true ++ f false)
    (by simp [Nat.add_comm]) (fun e => h (e.eq_of_length (by simp [Nat.add_comm])))
  obtain ⟨F,a,H,L,e⟩ := mark_fork d u v
  refine ⟨F,a,H,?_,?_⟩
  · have := u.length_le
    simp only [length_append,length_singleton] at this
    unfold size;omega
  · intro w
    induction w with
    | nil => simp
    | cons k w ih => rw [ec,ec,←append_assoc,e,append_assoc,ih,append_assoc]

theorem shift_limit (h : Shift f F a) : (pool F a).card ≤ 2*size f + 3 := by
  have hl (i) : (F i).length = (f i).length := by simpa using sides (h.2.2 [i])
  have le (x : W) : x.tails.toFinset.card ≤ x.length + 1 :=
    (toFinset_card_le _).trans (length_tails x).le
  have m := (Finset.card_union_le
    (a.tails.toFinset ∪ (F false).tail.tails.toFinset) (F true).tail.tails.toFinset).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (le a) (le (F false).tail))) (le (F true).tail))
  have := h.2.1
  simp only [length_tail,hl] at m
  unfold pool size
  unfold size at this
  omega

theorem com_rep (h : Com f) : ∃ d : W, d.length ≤ size f ∧ ∀ x, ∃ n, E f x = rep d n := by
  obtain ⟨u,m,n,em,en⟩ := commute _ _ h
  by_cases hz : m = 0 ∧ n = 0
  · obtain ⟨rfl,rfl⟩ := hz
    refine ⟨[],by simp,fun x => ⟨0,?_⟩⟩
    induction x with
    | nil => rfl
    | cons i x ih => cases i <;> simp [em,en,ih]
  refine ⟨u,?_,?_⟩
  · unfold size
    rw [em,en,rl,rl]
    cases m <;> cases n <;> simp only [Nat.succ_mul,Nat.zero_mul] <;> omega
  · intro x
    induction x with
    | nil => exact ⟨0,rfl⟩
    | cons i x ih =>
      obtain ⟨k,hk⟩ := ih
      cases i
      · exact ⟨m+k,by rw [ec,em,hk,ra]⟩
      · exact ⟨n+k,by rw [ec,en,hk,ra]⟩

theorem rotate_rep (d : W) (k i : ℕ) :
    (rep d k).rotate i = (rep d k).rotate (i % d.length) := by
  have h : (rep d k).rotate d.length = rep d k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [rs,rotate_append_length_eq]
      exact (rlast _ _).symm
  have aux (n : ℕ) : (rep d k).rotate (d.length * n) = rep d k := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←rotate_rotate,ih,h]
  calc
    _ = (rep d k).rotate (d.length * (i/d.length) + i % d.length) := by
      rw [Nat.add_comm,Nat.mod_add_div]
    _ = _ := by rw [←rotate_rotate,aux]

theorem shift_rotate (h : a ++ x = z ++ a) (l : a.length ≤ z.length) :
    x = z.rotate a.length := by
  obtain ⟨d,hd⟩ := prefix_of_prefix_length_le
    (show a <+: z ++ a from ⟨x,h⟩) (prefix_append z a) l
  subst z
  rw [rotate_append_length_eq]
  rw [append_assoc] at h
  exact append_cancel_left h

theorem periodic_small (hf : Sharp f) (ap : Aperiod w) {k : ℕ}
    (e : a ++ E f w = rep d k ++ a) : w.length ≤ a.length + d.length := by
  by_cases h : w.length ≤ a.length
  · omega
  have l := sides e
  have lw := low hf.mark w
  have ld : 0 < d.length := by
    by_contra! hz
    rw [rl,Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at l
    omega
  have eq := shift_rotate e (by omega)
  let R (i : ℕ) := (a.length + (E f (w.take i)).length) % d.length
  have aux (i : ℕ) :
      E f (w.drop i ++ w.take i) = (rep d k).rotate (R i) := by
    have rot : E f (w.drop i ++ w.take i) = (E f w).rotate (E f (w.take i)).length := by
      calc
        _ = (E f (w.take i) ++ E f (w.drop i)).rotate (E f (w.take i)).length := by
          rw [rotate_append_length_eq,ea]
        _ = _ := by rw [←ea,take_append_drop]
    rw [rot,eq,rotate_rotate]
    exact rotate_rep d k _
  have c : (Finset.range w.length).card ≤ (Finset.range d.length).card := by
    apply Finset.card_le_card_of_injOn R
    · exact fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ ld)
    · intro i hi j hj e'
      change R i = R j at e'
      exact rotdist ap (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
        (eeq hf (by rw [aux,aux,e']))
  simp only [Finset.card_range] at c
  omega

theorem mixed_com (hf : ¬Com f) (hg : Com g) (ap : Aperiod w) (e : E f w = E g w) :
    w.length ≤ size f + size g := by
  obtain ⟨F,a,m⟩ := mark_shift hf
  obtain ⟨d,l,h⟩ := com_rep hg
  obtain ⟨k,ek⟩ := h w
  have he := m.2.2 w
  rw [e,ek] at he
  exact (periodic_small m.1 ap he).trans (Nat.add_le_add m.2.1 l)

theorem com_all (hf : Com f) (x y : W) : E f x ++ E f y = E f y ++ E f x := by
  obtain ⟨d,_,h⟩ := com_rep hf
  obtain ⟨i,hi⟩ := h x
  obtain ⟨j,hj⟩ := h y
  rw [hi,hj,←ra,←ra,Nat.add_comm]

theorem com_same {u v : W} (hz : z ≠ []) (hu : u ++ z = z ++ u) (hv : v ++ z = z ++ v)
    (l : u.length = v.length) : u = v := by
  have aux (x : W) (h : x ++ z = z ++ x) : x <+: rep z x.length := by
    have lh := length_pos_of_ne_nil hz
    have e := rot_rep h x.length
    exact prefix_of_prefix_length_le (show x <+: rep z x.length ++ x from ⟨_,e⟩)
      (prefix_append _ _) (by rw [rl];exact Nat.le_mul_of_pos_right _ lh)
  have hp := aux u hu
  rw [l] at hp
  exact (prefix_of_prefix_length_le hp (aux v hv) l.le).eq_of_length l

theorem length_order (h : ∀ i, (f i).length < (g i).length) (hw : w ≠ []) :
    (E f w).length < (E g w).length := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    have h' := h i
    by_cases he : w = []
    · simp [he,h']
    · specialize ih he
      simp only [ec,length_append];omega

theorem length_match (hw : w ≠ []) (e : (E f w).length = (E g w).length) :
    ∃ x : W, x ≠ [] ∧ (E f x).length = (E g x).length ∧ x.length ≤ size f + size g + 1 := by
  by_cases he : ∃ i, (f i).length = (g i).length
  · obtain ⟨i,hi⟩ := he
    exact ⟨[i],by simp,by simp [hi],by simp⟩
  push Not at he
  have h₁ : ∃ i, (f i).length < (g i).length := by
    by_contra! h
    exact (length_order (f:=g) (g:=f) (fun i => lt_of_le_of_ne (h i) (Ne.symm (he i))) hw).ne e.symm
  have h₂ : ∃ j, (g j).length < (f j).length := by
    by_contra! h
    exact (length_order (f:=f) (g:=g) (fun i => lt_of_le_of_ne (h i) (he i)) hw).ne e
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hi.le
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hj.le
  refine ⟨rep [i] t ++ rep [j] s,?_,?_,?_⟩
  · apply ne_nil_of_length_pos
    simp only [length_append,rl,length_singleton,Nat.mul_one];omega
  · simp only [ea,er,rl,length_append,ec,e0,append_nil,hs,ht]
    ring
  · simp only [length_append,rl,length_singleton,Nat.mul_one,size]
    cases i <;> cases j <;> omega

theorem both_com (hf : Com f) (hg : Com g) (hw : w ≠ []) (e : E f w = E g w) :
    ∃ x : W, x ≠ [] ∧ E f x = E g x ∧ x.length ≤ size f + size g + 1 := by
  by_cases z : E f w = []
  · cases w with
    | nil => contradiction
    | cons i w =>
      have z' := e.symm.trans z
      simp only [ec,append_eq_nil_iff] at z z'
      exact ⟨[i],by simp,by simp [z.1,z'.1],by simp⟩
  obtain ⟨x,hx,l,m⟩ := length_match hw (congrArg List.length e)
  exact ⟨x,hx,com_same z (com_all hf x w) (by rw [e];exact com_all hg x w) l,m⟩

def limit (n : ℕ) := bound (2*n+3) + n + 1
theorem small_sol (hw : w ≠ []) (e : E f w = E g w) :
    ∃ x : W, x ≠ [] ∧ E f x = E g x ∧ x.length ≤ limit (size f + size g) := by
  have good : Good f g [] [] [] w := ⟨⟨hw,E f w,by simp,by simp [e]⟩,nil_suffix⟩
  obtain ⟨v,hv⟩ := minimum good
  have ap := aperiod (w:=v) (f:=f) (g:=g) (a:=[]) (b:=[])
    ⟨hv.1.1,fun x hx => hv.2 x ⟨hx,nil_suffix⟩⟩
  obtain ⟨ne,z,ez,dz⟩ := hv.1.1
  have eq : E f v = E g v := by simpa using ez.trans dz.symm
  unfold limit
  by_cases cf : Com f
  · by_cases cg : Com g
    · obtain ⟨x,hx,d,l⟩ := both_com cf cg hw e
      exact ⟨x,hx,d,by omega⟩
    · have := mixed_com cg cf ap eq.symm
      exact ⟨v,ne,eq,by omega⟩
  by_cases cg : Com g
  · have := mixed_com cf cg ap eq
    exact ⟨v,ne,eq,by omega⟩
  obtain ⟨F,a,hF⟩ := mark_shift cf
  obtain ⟨G,b,hG⟩ := mark_shift cg
  have lf := shift_limit hF
  have lg := shift_limit hG
  have sol : Sol F G a b w := ⟨hw,E f w,hF.2.2 w,by rw [e,hG.2.2]⟩
  obtain ⟨x,⟨hn,t,u,v'⟩,l⟩ := marked (n:=2*(size f + size g)+3) hF.1 hG.1
    (by omega) (by omega) sol
  rw [hF.2.2] at u
  rw [hG.2.2] at v'
  exact ⟨x,hn,(append_cancel_right u).trans (append_cancel_right v').symm,by omega⟩
end BPC
namespace BPC
open PostCorrespondenceProblem
abbrev Pairs := List (W × W)
def tile (p : Pairs) (i : Bool) : W × W :=
  bif i then p.getD 1 ([],[]) else p.getD 0 ([],[])
def top (p : Pairs) : M := fun i => (tile p i).1
def bot (p : Pairs) : M := fun i => (tile p i).2

def idx (i : Bool) : ℕ := bif i then 1 else 0
def bit (i : ℕ) : Bool := decide (i = 1)
theorem to_index (p : Pairs) (w : W) (f : W × W → W) :
    (w.map idx).flatMap (fun i => f (p.getD i ([],[]))) = E (fun i => f (tile p i)) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,List.flatMap_cons,ih,ec]
    cases i <;> rfl

theorem pcp_iff (p : Pairs) (h : p.length = 2) :
    HasPCPSolution p ↔ ∃ x : W, x ≠ [] ∧ E (top p) x = E (bot p) x := by
  constructor
  · rintro ⟨u,hu,hv,he⟩
    have eq : (u.map bit).map idx = u := by
      rw [List.map_map]
      refine (List.map_congr_left ?_).trans (List.map_id u)
      intro i hi
      have := hv i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl <;> rfl
    refine ⟨u.map bit,by simpa,?_⟩
    unfold top bot
    rw [←to_index p _ Prod.fst,←to_index p _ Prod.snd,eq]
    exact he
  · rintro ⟨x,hx,he⟩
    refine ⟨x.map idx,by simpa,?_,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      rw [h]
      cases j <;> decide
    · rw [to_index p x Prod.fst,to_index p x Prod.snd]
      exact he

theorem prim_words : Primrec words := by
  unfold words
  apply Primrec.nat_rec₁
  change Primrec (fun p : ℕ × List W => ([] : W) :: (p.2.map (List.cons false) ++ p.2.map (List.cons true)))
  exact Primrec.list_cons.comp (Primrec.const []) (Primrec.list_append.comp
    (Primrec.list_map Primrec.snd ((Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂))
    (Primrec.list_map Primrec.snd ((Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)))

theorem prim_limit : Primrec limit := by
  have count : Primrec (fun n => (words n).length) := Primrec.list_length.comp prim_words
  have two : Primrec (fun n : ℕ => 2*n) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have pc : Primrec countCodes := by
    unfold countCodes
    exact Primrec.nat_mul.comp count (Primrec.nat_mul.comp count (Primrec.nat_mul.comp count
      (Primrec.nat_mul.comp count (Primrec.nat_mul.comp count
        (Primrec.nat_mul.comp count (count.comp two))))))
  have pp : Primrec pump := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp count count)
      (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)) (Primrec.const 1)
  have pb : Primrec base := Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp pp Primrec.id)
      (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)) (Primrec.const 2)
  have pbd : Primrec bound := by
    unfold bound grow
    exact Primrec.nat_rec' (h:=fun n t => t.2 * (n+1)) pc pb
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))).to₂
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (pbd.comp (Primrec.nat_add.comp two (Primrec.const 3))) Primrec.id)
    (Primrec.const 1)

theorem ptile : Primrec₂ tile :=
  (Primrec.cond Primrec.snd
    ((Primrec.list_getD ([],[])).comp Primrec.fst (Primrec.const 1))
    ((Primrec.list_getD ([],[])).comp Primrec.fst (Primrec.const 0))).to₂

theorem prim_size (f : Pairs → M) (h : Primrec₂ f) : Primrec fun p => size (f p) :=
  Primrec.nat_add.comp (Primrec.list_length.comp (h.comp Primrec.id (Primrec.const false)))
    (Primrec.list_length.comp (h.comp Primrec.id (Primrec.const true)))

theorem prim_E (f : Pairs → M) (h : Primrec₂ f) : Primrec fun p : W × Pairs => E (f p.2) p.1 :=
  Primrec.list_flatMap (g:=fun p i => f p.2 i) Primrec.fst
    (h.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

def test (w : W) (p : Pairs) := w ≠ [] ∧ E (top p) w = E (bot p) w

theorem decidable_two : ComputablePred (HasFixedSizePCPSolution 2) := by
  have pt : Primrec₂ top :=
    (Primrec.fst.comp (ptile.comp Primrec.fst Primrec.snd)).to₂
  have pb : Primrec₂ bot :=
    (Primrec.snd.comp (ptile.comp Primrec.fst Primrec.snd)).to₂
  have pr : PrimrecRel test :=
    (Primrec.eq.comp Primrec.fst (Primrec.const [])).not.and
      (Primrec.eq.comp (prim_E top pt) (prim_E bot pb))
  have ps := prim_words.comp (prim_limit.comp
    (Primrec.nat_add.comp (prim_size top pt) (prim_size bot pb)))
  have pred := (Primrec.eq.comp (Primrec.list_length (α:=W × W)) (Primrec.const 2)).and
    (pr.exists_mem_list.comp ps Primrec.id)
  refine pred.computablePred.of_eq fun p => ?_
  constructor
  · rintro ⟨h,w,_,hw⟩
    exact ⟨h,(pcp_iff p h).mpr ⟨w,hw⟩⟩
  · rintro ⟨h,hs⟩
    obtain ⟨w,hw,e⟩ := (pcp_iff p h).mp hs
    obtain ⟨x,hx,he,l⟩ := small_sol hw e
    exact ⟨h,x,(mem_words x _).mpr l,hx,he⟩
end BPC

namespace PostCorrespondenceProblem

theorem pcp_two_decidable : ComputablePred (HasFixedSizePCPSolution 2) := by
  exact BPC.decidable_two 

end PostCorrespondenceProblem
