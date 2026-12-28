/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Ke Zhang.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib
public import FormalConjecturesProofs.TensorRankGtCritical

/-!
# Maximal rank of 2 × m × n complex 3-tensors (`Arxiv.«0805.3777».isMaxRank_two`)

Standalone Lean 4 / Mathlib formalization matching
`FormalConjectures/Arxiv/0805.3777/TensorRank.lean` at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace Arxiv.«0805.3777»

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r
end Arxiv.«0805.3777»

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

noncomputable section
namespace PairRank
open Module Submodule
set_option maxHeartbeats 1500000

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

def Pure (z : Y × Y) : Prop := ∃ (a b : ℂ) (v : Y), z = (a • v, b • v)

def Cover (P : Submodule ℂ (Y × Y)) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → Y × Y),
    Fintype.card ι ≤ r ∧ (∀ i, Pure (v i)) ∧ P ≤ span ℂ (Set.range v)

theorem Cover.mono {P Q : Submodule ℂ (Y × Y)} {r s : ℕ}
    (h : Cover Q r) (hPQ : P ≤ Q) (hrs : r ≤ s) : Cover P s := by
  obtain ⟨ι, F, v, hv, hp, hQ⟩ := h
  exact ⟨ι, F, v, hv.trans hrs, hp, hPQ.trans hQ⟩

theorem Cover.sup {P Q : Submodule ℂ (Y × Y)} {r s : ℕ}
    (h : Cover P r) (g : Cover Q s) : Cover (P ⊔ Q) (r+s) := by
  obtain ⟨ι, F, v, hv, hp, hP⟩ := h
  obtain ⟨κ, G, w, hw, hq, hQ⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim v w, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hv hw
  · rintro (i|j)
    · exact hp i
    · exact hq j
  · rw [Set.Sum.elim_range, span_union]
    exact sup_le_sup hP hQ

theorem cover_line {z : Y × Y} (h : Pure z) : Cover (ℂ ∙ z) 1 := by
  refine ⟨Unit, inferInstance, fun _ => z, by simp, fun _ => h, ?_⟩
  exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨(), rfl⟩)

theorem cover_map (U : Submodule ℂ Y) [FiniteDimensional ℂ U] (f : Y →ₗ[ℂ] Y × Y)
    (hf : ∀ x, Pure (f x)) : Cover (U.map f) (finrank ℂ U) := by
  let b := finBasis ℂ U
  refine ⟨Fin (finrank ℂ U), inferInstance, f ∘ U.subtype ∘ b, by simp, fun _ => hf _, ?_⟩
  rw [Set.range_comp, Set.range_comp, ← map_span, ← map_span, b.span_eq, map_subtype_top]

abbrev Vec (n : ℕ) := Fin n → ℂ
variable {m n r : ℕ}

def pos (i : Fin 2) (j : Fin m) (k : Fin n) : HolorIndex [2,m,n] :=
  ⟨[i.val,j.val,k.val], by simp; omega⟩

def row (T : Holor ℂ [2,m,n]) (j : Fin m) : Vec n × Vec n :=
  (fun k => T (pos 0 j k), fun k => T (pos 1 j k))

def rows (T : Holor ℂ [2,m,n]) := span ℂ (Set.range (row T))

theorem row_mem (T : Holor ℂ [2,m,n]) (j : Fin m) : row T j ∈ rows T :=
  subset_span ⟨j, rfl⟩

theorem ext_row {S T : Holor ℂ [2,m,n]} (h : ∀ j, row S j = row T j) : S = T := by
  funext ⟨l,hl⟩
  obtain ⟨i, l1, hi, h1, rfl⟩ := List.forall₂_cons_right_iff.mp hl
  obtain ⟨j, l2, hj, h2, rfl⟩ := List.forall₂_cons_right_iff.mp h1
  obtain ⟨k, l3, hk, h3, rfl⟩ := List.forall₂_cons_right_iff.mp h2
  obtain rfl := List.forall₂_nil_right_iff.mp h3
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact congrFun (congrArg Prod.fst (h ⟨j,hj⟩)) ⟨k,hk⟩
  · exact congrFun (congrArg Prod.snd (h ⟨j,hj⟩)) ⟨k,hk⟩

theorem realize (v : Fin m → Vec n × Vec n) : ∃ T : Holor ℂ [2,m,n], row T = v := by
  let e : Fin 2 × Fin m × Fin n → HolorIndex [2,m,n] := fun z => pos z.1 z.2.1 z.2.2
  have he : Function.Injective e := by
    rintro ⟨i,j,k⟩ ⟨p,q,s⟩ h
    have hv := congrArg (fun x : HolorIndex [2,m,n] => x.val) h
    simp [e,pos] at hv
    exact Prod.ext (Fin.ext hv.1) (Prod.ext (Fin.ext hv.2.1) (Fin.ext hv.2.2))
  let f : Fin 2 × Fin m × Fin n → ℂ := fun z =>
    if z.1 = 0 then (v z.2.1).1 z.2.2 else (v z.2.1).2 z.2.2
  refine ⟨Function.extend e f 0, ?_⟩
  funext j
  apply Prod.ext <;> funext k
  · exact he.extend_apply f 0 (0,j,k)
  · exact he.extend_apply f 0 (1,j,k)

theorem cover_of_rankMax (T : Holor ℂ [2,m,n]) (h : Holor.CPRankMax r T) :
    Cover (rows T) r := by
  induction r generalizing T with
  | zero =>
    cases h
    refine ⟨Empty, inferInstance, Empty.elim, by simp, fun i => i.elim, span_le.mpr ?_⟩
    rintro _ ⟨j,rfl⟩
    exact Submodule.zero_mem _
  | succ r ih =>
    cases h with
    | succ _ A B hA hB =>
      cases hA with
      | cons u C hC =>
        cases hC with
        | cons v w hw =>
          let a := u ⟨[0], by simp⟩
          let b := u ⟨[1], by simp⟩
          let y : Vec n := fun k => w ⟨[k.val], by simp⟩
          let z := (a • y, b • y)
          have hz : Pure z := ⟨a,b,y,rfl⟩
          refine ((ih B hB).sup (cover_line hz)).mono (span_le.mpr ?_) le_rfl
          rintro _ ⟨j,rfl⟩
          let c := v ⟨[j.val], by simp⟩
          refine mem_sup.mpr ⟨row B j, row_mem B j, c • z, mem_span_singleton.mpr ⟨c,rfl⟩, ?_⟩
          apply Prod.ext <;> funext k
          · change (row B j).1 k + c * (a * y k) = a * (c * y k) + (row B j).1 k
            ring
          · change (row B j).2 k + c * (b * y k) = b * (c * y k) + (row B j).2 k
            ring

theorem cover_rank (T : Holor ℂ [2,m,n]) : Cover (rows T) T.cprank := by
  classical
  exact cover_of_rankMax T (Nat.find_spec (p := fun k => Holor.CPRankMax k T)
    (H := ⟨[2,m,n].prod, Holor.cprankMax_upper_bound T⟩))

def asVec (x : Vec n) : Holor ℂ [n] := fun z =>
  if h : z.val.headD 0 < n then x ⟨_, h⟩ else 0

theorem asVec_apply (x : Vec n) (i : Fin n) :
    asVec x ⟨[i.val], by simp⟩ = x i := by simp [asVec]

theorem pure_term (z : Vec n × Vec n) (hz : Pure z) (c : Vec m) :
    ∃ T : Holor ℂ [2,m,n], Holor.CPRankMax 1 T ∧ ∀ j, row T j = c j • z := by
  obtain ⟨a,b,v,rfl⟩ := hz
  refine ⟨Holor.mul (asVec ![a,b]) (Holor.mul (asVec c)
    (Holor.mul (asVec v) (fun _ : HolorIndex [] => (1 : ℂ)))), ?_, ?_⟩
  · exact Holor.cprankMax_1 (Holor.CPRankMax1.cons _ _
        (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _))))
  intro j
  have h (i : Fin 2) (k : Fin n) :
      asVec ![a,b] ⟨[i.val], by simp; omega⟩ * (asVec c ⟨[j.val], by simp⟩ *
      (asVec v ⟨[k.val], by simp⟩ * 1)) = c j * (![a,b] i * v k) := by
    rw [asVec_apply, asVec_apply, asVec_apply]
    ring
  apply Prod.ext <;> funext k
  · exact h 0 k
  · exact h 1 k

theorem rank_of_cover (T : Holor ℂ [2,m,n]) (h : Cover (rows T) r) : T.cprank ≤ r := by
  classical
  obtain ⟨ι, F, v, hv, hp, hT⟩ := h
  choose c hc using fun j => (mem_span_range_iff_exists_fun ℂ).mp (hT (row_mem T j))
  choose A hA he using fun i => pure_term (v i) (hp i) (fun j => c j i)
  have eq : T = ∑ i, A i := by
    apply ext_row
    intro j
    let f : Holor ℂ [2,m,n] →+ (Vec n × Vec n) := ⟨⟨fun S => row S j, rfl⟩, fun _ _ => rfl⟩
    change row T j = f (∑ i, A i)
    rw [map_sum, ← hc j]
    exact Finset.sum_congr rfl fun i _ => (he i j).symm
  have bound : Holor.CPRankMax (Fintype.card ι) T := by
    rw [eq]
    simpa only [Finset.card_univ, mul_one] using
      Holor.cprankMax_sum (n := 1) Finset.univ A fun i _ => hA i
  unfold Holor.cprank
  exact (Nat.find_min' _ bound).trans hv

theorem rank_iff (T : Holor ℂ [2,m,n]) : T.cprank ≤ r ↔ Cover (rows T) r :=
  ⟨fun h => (cover_rank T).mono le_rfl h, rank_of_cover T⟩

end PairRank
end

noncomputable section
namespace PairRank
open Module Submodule
set_option maxHeartbeats 1500000
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

theorem obstruction {P : Submodule ℂ (Y × Y)} {r : ℕ} (h : Cover P r) :
    ∃ U W : Submodule ℂ Y, finrank ℂ (U ⊔ W : Submodule ℂ Y) +
      finrank ℂ (U ⊓ W : Submodule ℂ Y) ≤ r ∧
      ∀ z ∈ P, z.1 ∈ U ∧ z.2 ∈ U ⊔ W ∧ (z.1 = 0 → z.2 ∈ W) := by
  obtain ⟨ι, F, v, hv, hp, hP⟩ := h
  let Q := span ℂ (Set.range v)
  let f := (LinearMap.fst ℂ Y Y).domRestrict Q
  let g := (LinearMap.snd ℂ Y Y).domRestrict Q
  let U := LinearMap.range f
  let W := f.ker.map g
  have hfst (z : Y × Y) (hz : z ∈ Q) : z.1 ∈ U := ⟨⟨z,hz⟩, rfl⟩
  have hzero (z : Y × Y) (hz : z ∈ Q) (he : z.1 = 0) : z.2 ∈ W :=
    mem_map.mpr ⟨⟨z,hz⟩, LinearMap.mem_ker.mpr he, rfl⟩
  refine ⟨U,W,?_,?_⟩
  · rw [finrank_sup_add_finrank_inf_eq]
    have hdim : finrank ℂ Q ≤ Fintype.card ι := finrank_range_le_card v
    exact (Nat.add_le_add_left (finrank_map_le g f.ker) (finrank ℂ U)).trans
      (f.finrank_range_add_finrank_ker.le.trans (hdim.trans hv))
  have hsnd : Q ≤ (U ⊔ W).comap (LinearMap.snd ℂ Y Y) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : v i ∈ Q := subset_span ⟨i,rfl⟩
    change (v i).2 ∈ U ⊔ W
    by_cases h0 : (v i).1 = 0
    · exact (show W ≤ U ⊔ W from le_sup_right) (hzero _ hi h0)
    apply (show U ≤ U ⊔ W from le_sup_left)
    obtain ⟨a,b,y,he⟩ := hp i
    have hu := hfst _ hi
    rw [he] at hu h0 ⊢
    have ha : a ≠ 0 := fun ha => h0 (by simp [ha])
    exact U.smul_mem b ((U.smul_mem_iff ha).mp hu)
  intro z hz
  exact ⟨hfst z (hP hz), hsnd (hP hz), hzero z (hP hz)⟩

variable {n m k : ℕ}

theorem count_coords (U : Submodule ℂ (Vec n)) (a d : ℕ) (h : a+d ≤ n)
    (hu : ∀ j : Fin n, a ≤ j.val → j.val < a+d → Pi.basisFun ℂ (Fin n) j ∈ U) :
    d ≤ finrank ℂ U := by
  let e : Fin d → Fin n := fun i => ⟨a + i.val, by omega⟩
  have he : Function.Injective e := fun i j hij => Fin.ext
    (Nat.add_left_cancel (congrArg Fin.val hij))
  have hi := (Pi.basisFun ℂ (Fin n)).linearIndependent.comp e he
  have hs : span ℂ (Set.range (Pi.basisFun ℂ (Fin n) ∘ e)) ≤ U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hu (e i) (by simp [e]) (by simp [e])
  simpa only [finrank_span_eq_card hi, Fintype.card_fin] using finrank_mono hs

theorem shifted_lower (hmn : m ≤ n) (hk : k ≤ m) (hn : 2*k ≤ n) :
    ∃ T : Holor ℂ [2,m,n], m + k ≤ T.cprank := by
  let b := Pi.basisFun ℂ (Fin n)
  let A : Fin m → Vec n := fun i =>
    if h : i.val < k then b ⟨k+i.val, by omega⟩ else 0
  let B : Fin m → Vec n := fun i => b ⟨i.val, by omega⟩
  obtain ⟨T,hT⟩ := realize (fun i => (A i,B i))
  refine ⟨T, ?_⟩
  obtain ⟨U,W,hd,huw⟩ := obstruction (cover_rank T)
  have hi (i : Fin m) : A i ∈ U ∧ B i ∈ U ⊔ W ∧ (A i = 0 → B i ∈ W) := by
    have hz := huw _ (row_mem T i)
    rwa [hT] at hz
  have hU (j : Fin n) (hj : k ≤ j.val) (hj' : j.val < 2*k) : b j ∈ U := by
    let i : Fin m := ⟨j.val - k, by omega⟩
    have hil : i.val < k := by dsimp [i]; omega
    have he : A i = b j := by
      rw [show A i = _ from dif_pos hil]
      exact congrArg b (Fin.ext (by dsimp [i]; omega))
    exact he ▸ (hi i).1
  have hsup : max m (2*k) ≤ finrank ℂ (U ⊔ W : Submodule ℂ (Vec n)) := by
    apply count_coords _ 0 _ (by omega)
    intro j _ hj
    by_cases hm : j.val < m
    · exact (hi ⟨j.val,hm⟩).2.1
    exact (show U ≤ U ⊔ W from le_sup_left) (hU j (by omega) (by omega))
  have hinf : min m (2*k) - k ≤ finrank ℂ (U ⊓ W : Submodule ℂ (Vec n)) := by
    apply count_coords _ k _ (by omega)
    intro j hj hj'
    refine ⟨hU j hj (by omega), ?_⟩
    exact (hi ⟨j.val,by omega⟩).2.2 (dif_neg (Nat.not_lt.mpr hj))
  omega

theorem lower (hmn : m ≤ n) :
    ∃ T : Holor ℂ [2,m,n], m + min m (n/2) ≤ T.cprank :=
  shifted_lower hmn (min_le_left _ _) (by omega)

end PairRank
end

noncomputable section
namespace PairRank
open Module Submodule
set_option maxHeartbeats 1500000

variable {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem common_line (F G : V →ₗ[ℂ] Y)
    (hd : ∀ v, ¬LinearIndependent ℂ ![F v,G v])
    (x : V) (hx : F x ≠ 0) (hg : G x = 0) (hne : ∃ z, G z ≠ 0) :
    ∀ v, F v ∈ ℂ ∙ F x ∧ G v ∈ ℂ ∙ F x := by
  have ha (v : V) (hv : G v ≠ 0) : F v ∈ ℂ ∙ G v := by
    have h := hd v
    rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' hv] at h
    exact mem_span_singleton.mpr (not_forall_not.mp h)
  have hb (v : V) (hv : G v ≠ 0) : F v ∈ ℂ ∙ F x ∧ G v ∈ ℂ ∙ F x := by
    have h := ha (x+v) (by simpa only [map_add, hg, zero_add] using hv)
    rw [map_add, map_add, hg, zero_add] at h
    have hxv : F x ∈ ℂ ∙ G v := (Submodule.add_mem_iff_left _ (ha v hv)).mp h
    obtain ⟨c,hc⟩ := mem_span_singleton.mp hxv
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      exact hx hc.symm
    have hgv : G v ∈ ℂ ∙ F x := ((ℂ ∙ F x).smul_mem_iff hc0).mp
      (hc.symm ▸ mem_span_singleton_self (F x))
    exact ⟨(span_singleton_le_iff_mem _ _).mpr hgv (ha v hv), hgv⟩
  intro v
  by_cases hv : G v = 0
  · obtain ⟨z,hz⟩ := hne
    have h := (hb (v+z) (by simpa only [map_add,hv,zero_add] using hz)).1
    rw [map_add] at h
    exact ⟨(Submodule.add_mem_iff_left _ (hb z hz).1).mp h, hv.symm ▸ zero_mem _⟩
  exact hb v hv

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ Y]

theorem no_small_space (f g : V →ₗ[ℂ] Y) (hf : Function.Injective f)
    (hg : ∀ c : ℂ, Function.Injective (g - c • f))
    (T : Submodule ℂ Y) (hd : finrank ℂ T ≤ finrank ℂ V) (hv : 0 < finrank ℂ V)
    (ht : ∀ v, f v ∈ T ∧ g v ∈ T) : False := by
  have hft : LinearMap.range f ≤ T := by
    rintro _ ⟨v,rfl⟩
    exact (ht v).1
  have he : LinearMap.range f = T :=
    eq_of_le_of_finrank_le hft (hd.trans (LinearMap.finrank_range_of_inj hf).ge)
  let e := LinearEquiv.ofInjective f hf
  let G := g.codRestrict (LinearMap.range f) (fun v => he.symm ▸ (ht v).2)
  let A : End ℂ V := e.symm.toLinearMap.comp G
  letI : Nontrivial V := finrank_pos_iff.mp hv
  obtain ⟨c,hc⟩ := A.exists_eigenvalue
  obtain ⟨v,heig⟩ := hc.exists_hasEigenvector
  have hfg : f (A v) = g v := congrArg Subtype.val (e.apply_symm_apply (G v))
  rw [heig.apply_eq_smul, map_smul] at hfg
  apply heig.2
  apply hg c
  rw [map_zero]
  exact sub_eq_zero.mpr hfg.symm

theorem exists_outside (f : V →ₗ[ℂ] Y) (hf : Function.Injective f)
    (S : Submodule ℂ Y) (hs : finrank ℂ S < finrank ℂ V) :
    ∃ x, S.mkQ (f x) ≠ 0 := by
  by_contra! h
  have he : LinearMap.range f ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp (h x)
  exact hs.not_ge ((LinearMap.finrank_range_of_inj hf).ge.trans (finrank_mono he))

theorem lift_line (S : Submodule ℂ Y) (x y : Y) (hy : S.mkQ y ∈ ℂ ∙ S.mkQ x) :
    y ∈ S ⊔ ℂ ∙ x := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hy
  refine mem_sup.mpr ⟨y - a • x, ?_, a • x, mem_span_singleton.mpr ⟨a,rfl⟩, sub_add_cancel _ _⟩
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (y - a • x) = 0
  rw [map_sub, map_smul, ha, sub_self]

theorem independent_mod (f g : V →ₗ[ℂ] Y) (hf : Function.Injective f)
    (hg : ∀ c : ℂ, Function.Injective (g - c • f))
    (S : Submodule ℂ Y) (hs : finrank ℂ S < finrank ℂ V) :
    ∃ x, LinearIndependent ℂ ![S.mkQ (f x), S.mkQ (g x)] := by
  by_contra! hd
  obtain ⟨x,hx⟩ := exists_outside f hf S hs
  have hx' := hd x
  rw [LinearIndependent.pair_iff' hx] at hx'
  obtain ⟨c,hc⟩ := not_forall_not.mp hx'
  let F := S.mkQ.comp f
  let G := S.mkQ.comp (g - c • f)
  have he (v : V) : c • F v + G v = S.mkQ (g v) := by
    change c • S.mkQ (f v) + S.mkQ (g v - c • f v) = _
    rw [map_sub, map_smul, add_sub_cancel]
  have hdep (v : V) : ¬LinearIndependent ℂ ![F v, G v] := by
    rw [← LinearIndependent.pair_add_smul_right_iff c, he]
    exact hd v
  have hG : G x = 0 := by
    change S.mkQ (g x - c • f x) = 0
    rw [map_sub, map_smul, hc, sub_self]
  have hline := common_line F G hdep x hx hG (exists_outside _ (hg c) S hs)
  apply no_small_space f g hf hg (S ⊔ ℂ ∙ f x) _ (by omega)
  · intro v
    obtain ⟨hv,hw⟩ := hline v
    refine ⟨lift_line S _ _ hv, lift_line S _ _ ?_⟩
    rw [← he]
    exact add_mem (smul_mem _ c hv) hw
  · have hn : f x ∉ S := fun h => hx ((Submodule.Quotient.mk_eq_zero S).mpr h)
    rw [finrank_sup_span_singleton hn]
    exact hs

theorem grow_disjoint (f g : V →ₗ[ℂ] Y) (H : Submodule ℂ V)
    (hd : Disjoint (H.map f) (H.map g)) (x : V)
    (hx : LinearIndependent ℂ ![(H.map f ⊔ H.map g).mkQ (f x),
      (H.map f ⊔ H.map g).mkQ (g x)]) :
    x ∉ H ∧ Disjoint ((H ⊔ ℂ ∙ x).map f) ((H ⊔ ℂ ∙ x).map g) := by
  let S := H.map f ⊔ H.map g
  have hf (u : V) (hu : u ∈ H) : S.mkQ (f u) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr ((show H.map f ≤ S from le_sup_left)
      (mem_map_of_mem hu))
  have hg (v : V) (hv : v ∈ H) : S.mkQ (g v) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr ((show H.map g ≤ S from le_sup_right)
      (mem_map_of_mem hv))
  refine ⟨fun h => hx.ne_zero 0 (hf x h), disjoint_def.mpr ?_⟩
  intro z hz hw
  obtain ⟨u,hu,huz⟩ := mem_map.mp hz
  obtain ⟨v,hv,hvz⟩ := mem_map.mp hw
  obtain ⟨p,hp,r,hr,rfl⟩ := mem_sup.mp hu
  obtain ⟨q,hq,s,hs,rfl⟩ := mem_sup.mp hv
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hs
  have he := congrArg S.mkQ (huz.trans hvz.symm)
  simp only [map_add, map_smul, hf p hp, hg q hq, zero_add] at he
  have hab : a = 0 ∧ b = 0 := by
    have he' := hx.eq_zero_of_pair (s := a) (t := -b) (by
      change a • S.mkQ (f x) + (-b) • S.mkQ (g x) = 0
      rw [neg_smul, he, add_neg_cancel])
    exact ⟨he'.1, neg_eq_zero.mp he'.2⟩
  rw [hab.1, zero_smul, add_zero] at huz
  rw [hab.2, zero_smul, add_zero] at hvz
  exact disjoint_def.mp hd z (mem_map.mpr ⟨p,hp,huz⟩) (mem_map.mpr ⟨q,hq,hvz⟩)

theorem disjoint_images (f g : V →ₗ[ℂ] Y) (hf : Function.Injective f)
    (hg : ∀ c : ℂ, Function.Injective (g - c • f))
    (k : ℕ) (hk : 2*k ≤ finrank ℂ V + 1) :
    ∃ H : Submodule ℂ V, finrank ℂ H = k ∧ Disjoint (H.map f) (H.map g) := by
  induction k with
  | zero => exact ⟨⊥, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨H,hh,hd⟩ := ih (by omega)
    have hs : finrank ℂ (H.map f ⊔ H.map g : Submodule ℂ Y) < finrank ℂ V := by
      have hu := finrank_add_le_finrank_add_finrank (H.map f) (H.map g)
      have h1 := finrank_map_le f H
      have h2 := finrank_map_le g H
      omega
    obtain ⟨x,hx⟩ := independent_mod f g hf hg _ hs
    obtain ⟨hn,hnew⟩ := grow_disjoint f g H hd x hx
    exact ⟨H ⊔ ℂ ∙ x, by rw [finrank_sup_span_singleton hn,hh], hnew⟩

end PairRank
end

noncomputable section
namespace PairRank
open Module Submodule
set_option maxHeartbeats 1800000

variable {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ Y]

theorem disjoint_cost {A B X : Submodule ℂ Y} (ha : A ≤ X) (hb : B ≤ X)
    (hd : Disjoint A B) : finrank ℂ A + finrank ℂ B ≤ finrank ℂ X := by
  rw [← finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]
  exact finrank_mono (sup_le ha hb)

theorem projection_cover (f g : V →ₗ[ℂ] Y) (K : Submodule ℂ V)
    (hD : K.map g ≤ LinearMap.range f)
    (hd : Disjoint (K.map g) (K.map (f-g))) :
    Cover (LinearMap.range (f.prod g)) (finrank ℂ V + (finrank ℂ V - finrank ℂ K)) := by
  let X := LinearMap.range f
  let D := K.map g
  obtain ⟨E,hE,hc⟩ := hd.symm.exists_isCompl
  let p := D.projection E hc.symm
  let B := X ⊓ E
  let R := g - p.comp f
  have hK : K ≤ LinearMap.ker R := by
    intro v hv
    have hvD : g v ∈ D := mem_map_of_mem hv
    have hvE : f v - g v ∈ E := hE (mem_map_of_mem hv)
    have he : p (f v - g v) = 0 := projection_apply_of_mem_right hc.symm hvE
    have hp : p (g v) = g v := projection_apply_of_mem_left hc.symm hvD
    rw [map_sub,hp,sub_eq_zero] at he
    change g v - p (f v) = 0
    rw [he, sub_self]
  have hDB : finrank ℂ D + finrank ℂ B ≤ finrank ℂ V :=
    (disjoint_cost hD (show B ≤ X from inf_le_left)
      (hc.symm.disjoint.mono_right inf_le_right)).trans f.finrank_range_le
  have hR : finrank ℂ (LinearMap.range R) ≤ finrank ℂ V - finrank ℂ K := by
    have := finrank_mono hK
    have := R.finrank_range_add_finrank_ker
    omega
  let diag : Y →ₗ[ℂ] Y × Y := LinearMap.id.prod LinearMap.id
  have hdiag := cover_map D diag (fun y => ⟨1,1,y,by simp [diag]⟩)
  have hhor := cover_map B (LinearMap.inl ℂ Y Y) (fun y => ⟨1,0,y,by simp⟩)
  have hver := cover_map (LinearMap.range R) (LinearMap.inr ℂ Y Y)
    (fun y => ⟨0,1,y,by simp⟩)
  refine ((hdiag.sup hhor).sup hver).mono ?_ (Nat.add_le_add hDB hR)
  rintro _ ⟨v,rfl⟩
  have hvD : p (f v) ∈ D := projection_apply_mem hc.symm _
  have hvB : f v - p (f v) ∈ B :=
    ⟨X.sub_mem (LinearMap.mem_range_self f v) (hD hvD), sub_projection_mem hc.symm _⟩
  refine mem_sup.mpr ⟨(p (f v),p (f v)) + (f v - p (f v),0), ?_, (0,R v),
    mem_map.mpr ⟨R v, LinearMap.mem_range_self R v,rfl⟩, ?_⟩
  · exact mem_sup.mpr ⟨_,mem_map.mpr ⟨_,hvD,rfl⟩,_,mem_map.mpr ⟨_,hvB,rfl⟩,rfl⟩
  · apply Prod.ext <;> simp [R]

theorem cover_pencil (f g : V →ₗ[ℂ] Y) (hg : Function.Injective g)
    (hf : ∀ c : ℂ, Function.Injective (f - c • g)) :
    Cover (LinearMap.range (f.prod g)) (finrank ℂ V + finrank ℂ Y / 2) := by
  let X := LinearMap.range f
  let q := X.mkQ.comp g
  let L := LinearMap.ker q
  let k := finrank ℂ V - finrank ℂ Y / 2
  have hfi : Function.Injective f := by simpa using hf 0
  have hk : 2*k ≤ finrank ℂ L + 1 := by
    have h1 : finrank ℂ X = finrank ℂ V := LinearMap.finrank_range_of_inj hfi
    have h2 := X.finrank_quotient_add_finrank
    have h3 := q.finrank_range_add_finrank_ker
    have h4 := (LinearMap.range q).finrank_le
    unfold k L
    omega
  have hgi : Function.Injective (g.domRestrict L) := hg.comp L.subtype_injective
  have hdi (c : ℂ) : Function.Injective ((f-g).domRestrict L - c • g.domRestrict L) := by
    have he : (f-g).domRestrict L - c • g.domRestrict L =
        (f - (1+c) • g).domRestrict L := by
      ext v
      change f v - g v - c • g v = f v - (1+c) • g v
      rw [add_smul, one_smul, sub_add_eq_sub_sub]
    rw [he]
    exact (hf (1+c)).comp L.subtype_injective
  obtain ⟨H,hh,hd⟩ := disjoint_images _ _ hgi hdi k hk
  let K := H.map L.subtype
  have hK : finrank ℂ K = k := (finrank_map_subtype_eq L H).trans hh
  have hD : K.map g ≤ X := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    obtain ⟨u,_,rfl⟩ := mem_map.mp hv
    exact (Submodule.Quotient.mk_eq_zero X).mp (LinearMap.mem_ker.mp u.property)
  have hdis : Disjoint (K.map g) (K.map (f-g)) := by
    unfold K
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact hd
  apply (projection_cover f g K hD hdis).mono le_rfl
  rw [hK]
  unfold k
  omega

theorem cover_without_pure (P : Submodule ℂ (Y × Y))
    (hp : ∀ z ∈ P, Pure z → z = 0) :
    Cover P (finrank ℂ P + finrank ℂ Y / 2) := by
  let f := (LinearMap.fst ℂ Y Y).domRestrict P
  let g := (LinearMap.snd ℂ Y Y).domRestrict P
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    apply hp v.val v.property
    refine ⟨1,0,v.val.1,?_⟩
    exact Prod.ext (one_smul ℂ _).symm (hv.trans (zero_smul ℂ _).symm)
  have hf (c : ℂ) : Function.Injective (f - c • g) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    apply hp v.val v.property
    exact ⟨c,1,v.val.2, Prod.ext (sub_eq_zero.mp hv) (one_smul ℂ _).symm⟩
  exact (cover_pencil f g hg hf).mono (fun z hz => ⟨⟨z,hz⟩, rfl⟩) le_rfl

theorem cover_all (P : Submodule ℂ (Y × Y)) :
    Cover P (finrank ℂ P + finrank ℂ Y / 2) := by
  generalize hd : finrank ℂ P = d
  induction d using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    by_cases h : ∃ z ∈ P, Pure z ∧ z ≠ 0
    · obtain ⟨z,hz,hp,hn⟩ := h
      obtain ⟨Q,hdis,hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq
        ((span_singleton_le_iff_mem _ _).mpr hz)
      have he := finrank_sup_add_finrank_inf_eq (ℂ ∙ z) Q
      rw [hs, hd, hdis.eq_bot, finrank_bot, finrank_span_singleton hn] at he
      have hQ := ih (finrank ℂ Q) (by omega) Q rfl
      exact ((cover_line hp).sup hQ).mono hs.ge (by omega)
    · rw [← hd]
      apply cover_without_pure
      intro z hz hp
      exact by_contra fun hn => h ⟨z,hz,hp,hn⟩

theorem upper {m n : ℕ} (T : Holor ℂ [2,m,n]) :
    T.cprank ≤ m + min m (n/2) := by
  have hrow : finrank ℂ (rows T) ≤ m := by
    exact (finrank_range_le_card (R := ℂ) (row T)).trans (Fintype.card_fin m).le
  have h1 := rank_of_cover T (cover_all (rows T))
  have h2 := Holor.cprank_le_dropLast_prod T
  have h3 : T.cprank ≤ 2*m := by simpa using h2
  rw [show finrank ℂ (Vec n) = n from finrank_fin_fun ℂ] at h1
  omega

end PairRank
end

open Arxiv.«0805.3777»

theorem maximalRankTwo {m n : ℕ} (_hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  obtain ⟨T, hT⟩ := PairRank.lower hmn
  refine ⟨⟨T, le_antisymm (PairRank.upper T) hT⟩, ?_⟩
  rintro _ ⟨S,rfl⟩
  exact PairRank.upper S

namespace Arxiv.«0805.3777»

theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  exact maximalRankTwo hm hmn

end Arxiv.«0805.3777»
