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
# Generic rank of critical complex 3-tensors (`Arxiv.«0805.3777».isGenericRank_of_eq_critical`)

Standalone Lean 4 / Mathlib formalization matching
`FormalConjectures/Arxiv/0805.3777/TensorRank.lean` at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open Filter Topology MvPolynomial

namespace RankProofEq
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem analytic_eval (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => aeval v p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x)

theorem poly_zero_of_nhds (p : MvPolynomial ι ℂ) {x : ι → ℂ}
    (h : ∀ᶠ v in 𝓝 x, aeval v p = 0) : p = 0 := by
  have ha : AnalyticOnNhd ℂ (fun v : ι → ℂ => aeval v p) Set.univ :=
    fun v _ => analytic_eval p v
  have hb : AnalyticOnNhd ℂ (fun _ : ι → ℂ => (0 : ℂ)) Set.univ :=
    fun _ _ => analyticAt_const
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ
    (Set.mem_univ x) h
  apply MvPolynomial.funext
  intro v
  rw [map_zero, ← aeval_eq_eval]
  exact hh (Set.mem_univ v)

theorem poly_dense (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    Dense {v : ι → ℂ | aeval v p ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x, hx⟩
  by_contra h
  apply hp
  apply poly_zero_of_nhds (x := x)
  filter_upwards [ho.mem_nhds hx] with y hy
  exact by_contra fun hn => h ⟨y, hy, hn⟩

open PrimeSpectrum in
theorem exists_basic {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hfp : f.FinitePresentation) (hinj : ∀ r, f r = 0 → r = 0) :
    ∃ p : R, p ≠ 0 ∧ ∀ Q : PrimeSpectrum R, p ∉ Q.asIdeal → Q ∈ Set.range (PrimeSpectrum.comap f) := by
  obtain ⟨D, hD⟩ := exists_constructibleSetData_iff.mpr (isConstructible_range_comap hfp)
  let P : PrimeSpectrum S := ⟨⊥, inferInstance⟩
  have hP : PrimeSpectrum.comap f P ∈ D.toSet := hD.symm ▸ Set.mem_range_self P
  obtain ⟨B, hB, hg, hp⟩ := Set.mem_iUnion₂.mp hP
  refine ⟨B.f, ?_, ?_⟩
  · intro he
    apply hp
    rw [mem_zeroLocus, Set.singleton_subset_iff, he]
    exact Ideal.zero_mem _
  intro Q hQ
  rw [← hD]
  refine Set.mem_iUnion₂.mpr ⟨B, hB, ?_, ?_⟩
  · rw [mem_zeroLocus] at hg ⊢
    intro r hr
    have h0 : f r ∈ (⊥ : Ideal S) := hg hr
    rw [hinj r (Ideal.mem_bot.mp h0)]
    exact Ideal.zero_mem _
  · rw [mem_zeroLocus, Set.singleton_subset_iff]
    exact hQ

theorem prime_has_point (Q : PrimeSpectrum (MvPolynomial ι ℂ)) :
    ∃ x : ι → ℂ, ∀ p ∈ Q.asIdeal, aeval x p = 0 := by
  by_contra h
  apply Q.isPrime.ne_top
  apply top_unique
  intro r _
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q.asIdeal]
  exact mem_vanishingIdeal_iff.mpr fun x hx => (h ⟨x, mem_zeroLocus_iff.mp hx⟩).elim

theorem poly_generic (P : κ → MvPolynomial ι ℂ) (F : (ι → ℂ) → κ → ℂ)
    (he : ∀ x i, aeval x (P i) = F x i)
    {y : κ → ℂ} (hy : Set.range F ∈ 𝓝 y) :
    ∃ U : Set (κ → ℂ), IsOpen U ∧ Dense U ∧ U ⊆ Set.range F := by
  let f := (bind₁ P).toRingHom
  have hfp : f.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial κ ℂ))
    rw [show f.comp (algebraMap ℂ (MvPolynomial κ ℂ)) = _ from
      (bind₁ P).comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have h0 : ∀ r, f r = 0 → r = 0 := by
    intro r hr
    apply poly_zero_of_nhds (x := y)
    filter_upwards [hy] with z hz
    obtain ⟨x, rfl⟩ := hz
    have hx : (fun i => aeval x (P i)) = F x := funext (he x)
    rw [← hx, ← aeval_bind₁]
    change aeval x (f r) = 0
    rw [hr, map_zero]
  obtain ⟨p, hp, hu⟩ := exists_basic f hfp h0
  refine ⟨{v | aeval v p ≠ 0}, ?_, poly_dense p hp, ?_⟩
  · have hcont : Continuous (fun v : κ → ℂ => aeval v p) :=
      continuous_iff_continuousAt.mpr fun v => (analytic_eval p v).continuousAt
    exact isOpen_ne_fun hcont continuous_const
  intro v hv
  let Q : PrimeSpectrum (MvPolynomial κ ℂ) :=
    ⟨RingHom.ker (aeval v : MvPolynomial κ ℂ →ₐ[ℂ] ℂ), RingHom.ker_isPrime _⟩
  obtain ⟨S, hS⟩ := hu Q hv
  obtain ⟨x, hx⟩ := prime_has_point S
  refine ⟨x, ?_⟩
  funext i
  have hi : X i - C (v i) ∈ Q.asIdeal := by
    apply RingHom.mem_ker.mpr
    simp
  rw [← hS, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hi
  have hi' := hx _ hi
  change aeval x (bind₁ P (X i - C (v i))) = 0 at hi'
  rw [← he x i]
  simpa [aeval_bind₁, sub_eq_zero] using hi'

end RankProofEq

namespace RankProofEq
noncomputable section
open MvPolynomial

abbrev Vars (a b c : ℕ) := Fin c × (Fin a ⊕ Fin b ⊕ Fin c)
abbrev Entry (a b c : ℕ) := (Fin a × Fin b) × Fin c
abbrev PairIx (m n : ℕ) := Fin (m + 1) × Fin (n + 1)
abbrev Assign (m n r : ℕ) := Fin m × Fin n ↪ Fin r

variable {m n r : ℕ}

def centered {a b c : ℕ} (u : Vars a b c → ℂ) : Vars a b c → ℂ
  | (t, .inl i) => u (t, .inl i)
  | (t, .inr (.inl j)) => u (t, .inr (.inl j))
  | (t, .inr (.inr k)) => if t = k then 1 else 0

def block {R : Type} [CommRing R] (e : Assign m n r)
    (u : Vars (m+1) (n+1) (r+1) → R) (k : Fin (r+1)) :
    Matrix (PairIx m n) (PairIx m n) R :=
  Matrix.of fun z w =>
    Fin.cases (motive := fun _ => R)
      (u (k, .inl z.1) * (if z.2 = w.2 then 1 else 0))
      (fun i => Fin.cases (motive := fun _ => R)
        ((if z.1 = i.succ then 1 else 0) * u (k, .inr (.inl z.2)))
        (fun j =>
          let t := k.succAbove (e (i,j))
          u (t, .inl z.1) * u (t, .inr (.inl z.2))) w.2) w.1

theorem block_one (e : Assign m n r) (k : Fin (r+1)) :
    ∃ u : Vars (m+1) (n+1) (r+1) → ℂ, block e u k = 1 := by
  let s : Fin m × Fin n → Fin (r+1) := fun ij => k.succAbove (e ij)
  have hs : Function.Injective s := Fin.succAbove_right_injective.comp e.injective
  let L : Fin (r+1) → PairIx m n :=
    Function.extend s (fun ij => (ij.1.succ,ij.2.succ)) (fun _ => (0,0))
  have hL (i : Fin m) (j : Fin n) : L (k.succAbove (e (i,j))) = (i.succ, j.succ) :=
    hs.extend_apply _ _ (i,j)
  have hk : L k = (0,0) := Function.extend_apply' _ _ _ (by
    rintro ⟨ij, h⟩
    exact Fin.succAbove_ne k (e ij) h)
  let u : Vars (m+1) (n+1) (r+1) → ℂ
    | (t, .inl i) => if i = (L t).1 then 1 else 0
    | (t, .inr (.inl j)) => if j = (L t).2 then 1 else 0
    | (_, .inr (.inr _)) => 0
  refine ⟨u, ?_⟩
  ext ⟨a,b⟩ ⟨i,j⟩
  cases i using Fin.cases with
  | zero => simp [block, u, hk, Matrix.one_apply, ite_and]; split_ifs <;> grind
  | succ i =>
    cases j using Fin.cases <;> simp [block, u, hk, hL, Matrix.one_apply, ite_and] <;> split_ifs <;> grind

theorem block_eval (e : Assign m n r) (k : Fin (r+1))
    (u : Vars (m+1) (n+1) (r+1) → ℂ) :
    eval u (block e X k).det = (block e u k).det := by
  rw [RingHom.map_det]
  congr 1
  ext z ⟨i,j⟩
  cases i using Fin.cases with
  | zero => simp [RingHom.mapMatrix_apply, block]; split <;> simp
  | succ i => cases j using Fin.cases <;> simp [RingHom.mapMatrix_apply, block]; split <;> simp

theorem all_blocks (e : Assign m n r) :
    ∃ u : Vars (m+1) (n+1) (r+1) → ℂ, ∀ k, IsUnit (block e u k) := by
  let d : Fin (r+1) → MvPolynomial (Vars (m+1) (n+1) (r+1)) ℂ :=
    fun k => (block e X k).det
  have h : ∏ k, d k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    obtain ⟨u, hu⟩ := block_one e k
    intro hz
    have hh := block_eval e k u
    change eval u (d k) = _ at hh
    rw [hz, map_zero, hu, Matrix.det_one] at hh
    exact zero_ne_one hh
  rw [Ne, MvPolynomial.funext_iff, not_forall] at h
  obtain ⟨u, hu⟩ := h
  rw [map_prod, map_zero, ← ne_eq, Finset.prod_ne_zero_iff] at hu
  refine ⟨u, fun k => ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← block_eval]
  exact hu k (Finset.mem_univ k)

end
end RankProofEq

namespace RankProofEq
noncomputable section
variable {a b c m n r : ℕ}

def sums {R : Type} [CommRing R] (u : Vars a b c → R) (z : Entry a b c) : R :=
  ∑ t : Fin c, u (t, .inl z.1.1) * u (t, .inr (.inl z.1.2)) * u (t, .inr (.inr z.2))

def jac (u : Vars a b c → ℂ) : (Vars a b c → ℂ) →L[ℂ] (Entry a b c → ℂ) :=
  let pr := ContinuousLinearMap.proj (φ := fun _ : Vars a b c => ℂ) (R := ℂ)
  ContinuousLinearMap.pi fun z => ∑ t : Fin c,
    ((u (t, .inl z.1.1) * u (t, .inr (.inl z.1.2))) • pr (t, .inr (.inr z.2)) +
    u (t, .inr (.inr z.2)) •
      (u (t, .inl z.1.1) • pr (t, .inr (.inl z.1.2)) +
       u (t, .inr (.inl z.1.2)) • pr (t, .inl z.1.1)))

theorem strict_sums (u : Vars a b c → ℂ) :
    HasStrictFDerivAt sums (jac u) u := by
  let h (v : Vars a b c) := hasStrictFDerivAt_apply (𝕜 := ℂ) v u
  unfold sums jac
  refine hasStrictFDerivAt_pi.mpr ?_
  intro z
  refine HasStrictFDerivAt.fun_sum ?_
  intro t _
  exact ((h (t, .inl z.1.1)).fun_mul (h (t, .inr (.inl z.1.2)))).fun_mul
    (h (t, .inr (.inr z.2)))

theorem jac_centered (u v : Vars a b c → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
    jac (centered u) v ((i,j),k) =
      (∑ t : Fin c, u (t, .inl i) * u (t, .inr (.inl j)) * v (t, .inr (.inr k))) +
      (u (k, .inl i) * v (k, .inr (.inl j)) + u (k, .inr (.inl j)) * v (k, .inl i)) := by
  simp only [jac, ContinuousLinearMap.pi_apply, sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp [centered, Finset.sum_add_distrib]

def vary (e : Assign m n r) (k : Fin (r+1)) (w : PairIx m n) :
    Vars (m+1) (n+1) (r+1) → ℂ :=
  let v : Vars (m+1) (n+1) (r+1) :=
    Fin.cases (motive := fun _ => Vars (m+1) (n+1) (r+1))
      (k, .inr (.inl w.2))
      (fun i => Fin.cases (motive := fun _ => Vars (m+1) (n+1) (r+1))
        (k, .inl i.succ)
        (fun j => (k.succAbove (e (i,j)), .inr (.inr k))) w.2) w.1
  Pi.single v 1

theorem jac_column (e : Assign m n r) (u : Vars (m+1) (n+1) (r+1) → ℂ)
    (k : Fin (r+1)) (w z : PairIx m n) (l : Fin (r+1)) :
    jac (centered u) (vary e k w) (z,l) = if l = k then block e u k z w else 0 := by
  obtain ⟨a,b⟩ := z
  obtain ⟨i,j⟩ := w
  rw [jac_centered]
  by_cases h : l = k
  · subst l
    cases i using Fin.cases with
    | zero => simp [vary, Pi.single_apply, block]
    | succ i => cases j using Fin.cases <;> simp [vary, Pi.single_apply, block]
  cases i using Fin.cases with
  | zero => simp [vary, h]
  | succ i =>
    cases j using Fin.cases <;> simp [vary, h]

theorem jac_onto (e : Assign m n r) (u : Vars (m+1) (n+1) (r+1) → ℂ)
    (hu : ∀ k, IsUnit (block e u k)) :
    Function.Surjective (jac (centered u)) := by
  intro y
  choose v hv using fun k => Matrix.mulVec_surjective_iff_isUnit.mpr (hu k) (fun z => y (z,k))
  refine ⟨∑ k, ∑ w, v k w • vary e k w, ?_⟩
  funext ⟨z,l⟩
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jac_column]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun (hv l) z

open Filter Topology in
theorem local_range (e : Assign m n r) :
    ∃ y : Entry (m+1) (n+1) (r+1) → ℂ, Set.range sums ∈ 𝓝 y := by
  obtain ⟨u, hu⟩ := all_blocks e
  refine ⟨sums (centered u), ?_⟩
  rw [← (strict_sums (centered u)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (jac_onto e u hu))]
  exact range_mem_map

end
end RankProofEq

open Arxiv.«0805.3777»

namespace RankProofEq
noncomputable section
variable {a b c m n r : ℕ}

def idx (z : Entry a b c) : HolorIndex [a,b,c] :=
  ⟨[z.1.1.val, z.1.2.val, z.2.val], by simp⟩

theorem idx_bijective : Function.Bijective (idx (a := a) (b := b) (c := c)) := by
  constructor
  · rintro ⟨⟨i,j⟩,k⟩ ⟨⟨l,p⟩,q⟩ h
    have hv := congrArg (fun x : HolorIndex [a,b,c] => x.val) h
    simp [idx] at hv
    exact Prod.ext (Prod.ext (Fin.ext hv.1) (Fin.ext hv.2.1)) (Fin.ext hv.2.2)
  · rintro ⟨l,hl⟩
    obtain ⟨i, l1, hi, h1, rfl⟩ := List.forall₂_cons_right_iff.mp hl
    obtain ⟨j, l2, hj, h2, rfl⟩ := List.forall₂_cons_right_iff.mp h1
    obtain ⟨k, l3, hk, h3, rfl⟩ := List.forall₂_cons_right_iff.mp h2
    obtain rfl := List.forall₂_nil_right_iff.mp h3
    exact ⟨((⟨i,hi⟩,⟨j,hj⟩),⟨k,hk⟩), rfl⟩

def coords : Holor ℂ [a,b,c] ≃ₜ (Entry a b c → ℂ) :=
  (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (Equiv.ofBijective idx idx_bijective)).symm

theorem coords_apply (T : Holor ℂ [a,b,c]) (z : Entry a b c) :
    coords T z = T (idx z) := by
  let e := Equiv.ofBijective (idx (a := a) (b := b) (c := c)) idx_bijective
  let H := Homeomorph.piCongrLeft (Y := fun _ => ℂ) e
  have hh := Homeomorph.piCongrLeft_apply_apply (Y := fun _ => ℂ) e (H.symm T) z
  change H (H.symm T) (e z) = H.symm T z at hh
  exact hh.symm.trans (congrFun (H.apply_symm_apply T) (e z))

def asVec (x : Fin a → ℂ) : Holor ℂ [a] := fun z =>
  if h : z.val.headD 0 < a then x ⟨_, h⟩ else 0

theorem asVec_apply (x : Fin a → ℂ) (i : Fin a) :
    asVec x ⟨[i.val], by simp⟩ = x i := by simp [asVec]

def summand (u : Vars a b c → ℂ) (t : Fin c) : Holor ℂ [a,b,c] :=
  Holor.mul (asVec fun i : Fin a => u (t, .inl i))
    (Holor.mul (asVec fun j : Fin b => u (t, .inr (.inl j)))
      (Holor.mul (asVec fun k : Fin c => u (t, .inr (.inr k)))
        (fun _ : HolorIndex [] => (1 : ℂ))))

theorem summand_entry (u : Vars a b c → ℂ) (t : Fin c) (z : Entry a b c) :
    summand u t (idx z) =
    u (t, .inl z.1.1) * u (t, .inr (.inl z.1.2)) * u (t, .inr (.inr z.2)) := by
  change asVec (fun i : Fin a => u (t, .inl i)) ⟨[z.1.1.val], by simp⟩ *
    (asVec (fun j : Fin b => u (t, .inr (.inl j))) ⟨[z.1.2.val], by simp⟩ *
    (asVec (fun k : Fin c => u (t, .inr (.inr k))) ⟨[z.2.val], by simp⟩ * 1)) = _
  simp only [asVec_apply, mul_one, mul_assoc]

theorem rank_bound (T : Holor ℂ [a,b,c]) (h : coords T ∈ Set.range sums) :
    T.cprank ≤ c := by
  classical
  obtain ⟨u, hu⟩ := h
  have eq : T = ∑ t, summand u t := by
    apply coords.injective
    rw [← hu]
    funext z
    rw [coords_apply]
    let atZ : Holor ℂ [a,b,c] →+ ℂ := ⟨⟨fun A => A (idx z), rfl⟩, fun _ _ => rfl⟩
    change sums u z = atZ (∑ t, summand u t)
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => (summand_entry u t z).symm
  rw [eq]
  have hr : Holor.CPRankMax c (∑ t, summand u t) := by
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
      Holor.cprankMax_sum (n := 1) Finset.univ (summand u) fun t _ =>
        Holor.cprankMax_1 (Holor.CPRankMax1.cons _ _
          (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _))))
  unfold Holor.cprank
  exact Nat.find_min' _ hr

theorem generic_upper (e : Assign m n r) :
    ∃ U : Set (Holor ℂ [m+1,n+1,r+1]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r+1 := by
  obtain ⟨y, hy⟩ := local_range e
  let P : Entry (m+1) (n+1) (r+1) → MvPolynomial (Vars (m+1) (n+1) (r+1)) ℂ :=
    sums MvPolynomial.X
  have he (u : Vars (m+1) (n+1) (r+1) → ℂ) (z : Entry (m+1) (n+1) (r+1)) :
      MvPolynomial.aeval u (P z) = sums u z := by simp [P, sums]
  obtain ⟨U, ho, hd, hU⟩ := poly_generic P sums he hy
  refine ⟨coords ⁻¹' U, ho.preimage coords.continuous, hd.preimage coords.isOpenMap, ?_⟩
  exact fun T hT => rank_bound T (hU hT)

end
end RankProofEq
open Arxiv.«0805.3777» RankProofEq

namespace CriticalRank
noncomputable section
variable {a b c r : ℕ}

abbrev Param (a b c r : ℕ) := Fin r × (Fin a ⊕ Fin b ⊕ Fin c)

def expandSum {R : Type} [CommRing R] (u : Param a b c r → R) (z : Entry a b c) : R :=
  ∑ t : Fin r, u (t, .inl z.1.1) * u (t, .inr (.inl z.1.2)) * u (t, .inr (.inr z.2))

theorem param_of_rankMax {d : ℕ} (T : Holor ℂ [a,b,c]) (h : Holor.CPRankMax d T) (hr : d ≤ r) :
    ∃ u : Param a b c r → ℂ, expandSum u = coords T := by
  induction d generalizing T r with
  | zero =>
    cases h
    refine ⟨fun _ => 0, ?_⟩
    funext z
    rw [coords_apply]
    change expandSum _ z = (0 : ℂ)
    simp [expandSum]
  | succ d ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases h with
      | succ _ P S hp hs =>
        obtain ⟨v, hv⟩ := ih S hs (Nat.succ_le_succ_iff.mp hr)
        cases hp with
        | cons x yz hyz =>
          cases hyz with
          | cons y z _ =>
            let w : Fin a ⊕ Fin b ⊕ Fin c → ℂ
              | .inl i => x ⟨[i.val], by simp⟩
              | .inr (.inl j) => y ⟨[j.val], by simp⟩
              | .inr (.inr k) => z ⟨[k.val], by simp⟩
            let u : Param a b c (r+1) → ℂ :=
              fun p => Fin.cases (motive := fun _ => ℂ) (w p.2) (fun t => v (t,p.2)) p.1
            refine ⟨u, ?_⟩
            funext e
            have he := congrFun hv e
            rw [coords_apply] at he ⊢
            unfold expandSum
            rw [Fin.sum_univ_succ]
            simp only [u, Fin.cases_zero, Fin.cases_succ]
            change w (.inl e.1.1) * w (.inr (.inl e.1.2)) * w (.inr (.inr e.2)) +
              expandSum v e = _
            rw [he, mul_assoc]
            rfl

theorem rank_of_param (T : Holor ℂ [a,b,c]) (u : Param a b c r → ℂ)
    (hu : expandSum u = coords T) : T.cprank ≤ r := by
  classical
  let term : Fin r → Holor ℂ [a,b,c] := fun t =>
    Holor.mul (asVec fun i : Fin a => u (t, .inl i))
      (Holor.mul (asVec fun j : Fin b => u (t, .inr (.inl j)))
        (Holor.mul (asVec fun k : Fin c => u (t, .inr (.inr k)))
          (fun _ : HolorIndex [] => (1 : ℂ))))
  have eq : T = ∑ t, term t := by
    apply coords.injective
    rw [← hu]
    funext z
    rw [coords_apply]
    let atZ : Holor ℂ [a,b,c] →+ ℂ := ⟨⟨fun A => A (idx z), rfl⟩, fun _ _ => rfl⟩
    change expandSum u z = atZ (∑ t, term t)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    change _ = asVec (fun i : Fin a => u (t, .inl i)) ⟨[z.1.1.val], by simp⟩ *
      (asVec (fun j : Fin b => u (t, .inr (.inl j))) ⟨[z.1.2.val], by simp⟩ *
      (asVec (fun k : Fin c => u (t, .inr (.inr k))) ⟨[z.2.val], by simp⟩ * 1))
    simp only [asVec_apply, mul_one, mul_assoc]
  rw [eq]
  have hr : Holor.CPRankMax r (∑ t, term t) := by
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
      Holor.cprankMax_sum (n := 1) Finset.univ term fun t _ =>
        Holor.cprankMax_1 (Holor.CPRankMax1.cons _ _
          (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.cons _ _ (Holor.CPRankMax1.nil _))))
  unfold Holor.cprank
  exact Nat.find_min' _ hr

theorem rank_iff_param (T : Holor ℂ [a,b,c]) :
    T.cprank ≤ r ↔ ∃ u : Param a b c r → ℂ, expandSum u = coords T := by
  classical
  constructor
  · exact param_of_rankMax T (Nat.find_spec (p := fun k => Holor.CPRankMax k T)
      (H := ⟨[a,b,c].prod, Holor.cprankMax_upper_bound T⟩))
  · rintro ⟨u, hu⟩
    exact rank_of_param T u hu

end
end CriticalRank
namespace CriticalRank
open MvPolynomial

theorem dependence {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : κ → MvPolynomial ι ℂ) (h : Fintype.card ι < Fintype.card κ) :
    ∃ p : MvPolynomial κ ℂ, p ≠ 0 ∧ ∀ u : ι → ℂ, aeval (fun k => aeval u (P k)) p = 0 := by
  have hdep : ¬ AlgebraicIndependent ℂ P := by
    intro hi
    have hle := hi.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
      Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le] at hle
    exact h.not_ge hle
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨p, hz, hp⟩ := hdep
  refine ⟨p, hp, fun u => ?_⟩
  change bind₁ P p = 0 at hz
  rw [← aeval_bind₁, hz, map_zero]

end CriticalRank
open RankProofEq MvPolynomial Filter Topology

namespace CriticalRank
noncomputable section

variable {m n c r : ℕ}

def chart {R : Type} [CommRing R] (v : Param m n c r → R) :
    Param (m+1) (n+1) c r → R
  | (t, .inl i) => Fin.cases (motive := fun _ => R) 1 (fun l => v (t, .inl l)) i
  | (t, .inr (.inl j)) => Fin.cases (motive := fun _ => R) 1 (fun l => v (t, .inr (.inl l))) j
  | (t, .inr (.inr k)) => v (t, .inr (.inr k))

theorem chart_aeval (v : Param m n c r → ℂ) (w : Param (m+1) (n+1) c r) :
    aeval v (chart (R := MvPolynomial (Param m n c r) ℂ) X w) = chart v w := by
  rcases w with ⟨t, i | j | k⟩
  · cases i using Fin.cases <;> simp [chart]
  · cases j using Fin.cases <;> simp [chart]
  · simp [chart]

theorem in_chart (u : Param (m+1) (n+1) c r → ℂ)
    (ha : ∀ t, u (t, .inl 0) ≠ 0) (hb : ∀ t, u (t, .inr (.inl 0)) ≠ 0) :
    ∃ v : Param m n c r → ℂ, expandSum (chart v) = expandSum u := by
  let v : Param m n c r → ℂ
    | (t, .inl i) => u (t, .inl i.succ) / u (t, .inl 0)
    | (t, .inr (.inl j)) => u (t, .inr (.inl j.succ)) / u (t, .inr (.inl 0))
    | (t, .inr (.inr k)) => u (t, .inl 0) * u (t, .inr (.inl 0)) * u (t, .inr (.inr k))
  refine ⟨v, ?_⟩
  funext z
  apply Finset.sum_congr rfl
  intro t _
  have hi (i : Fin (m+1)) : chart v (t, .inl i) = u (t, .inl i) / u (t, .inl 0) := by
    cases i using Fin.cases <;> simp [chart, v, ha t]
  have hj (j : Fin (n+1)) :
      chart v (t, .inr (.inl j)) = u (t, .inr (.inl j)) / u (t, .inr (.inl 0)) := by
    cases j using Fin.cases <;> simp [chart, v, hb t]
  rw [hi, hj]
  simp only [chart, v]
  field_simp [ha t, hb t]

theorem chart_extend (p : MvPolynomial (Entry (m+1) (n+1) c) ℂ)
    (h : ∀ v : Param m n c r → ℂ, aeval (expandSum (chart v)) p = 0) :
    ∀ u : Param (m+1) (n+1) c r → ℂ, aeval (expandSum u) p = 0 := by
  let q : MvPolynomial (Param (m+1) (n+1) c r) ℂ := bind₁ (expandSum X) p
  have hq (u : Param (m+1) (n+1) c r → ℂ) : aeval u q = aeval (expandSum u) p := by
    dsimp only [q]
    rw [aeval_bind₁]
    simp [expandSum]
    rfl
  have hzero : q = 0 := by
    let x : Param (m+1) (n+1) c r → ℂ := fun _ => 1
    apply poly_zero_of_nhds q (x := x)
    have hn : ∀ᶠ u in 𝓝 x, ∀ w, u w ≠ 0 := by
      rw [eventually_all]
      intro w
      exact (continuous_apply w).continuousAt.eventually_ne one_ne_zero
    filter_upwards [hn] with u hu
    obtain ⟨v, hv⟩ := in_chart u (fun _ => hu _) (fun _ => hu _)
    rw [hq, ← hv, h]
  intro u
  rw [← hq, hzero, map_zero]

theorem equation (h : r * (m + n + c) < (m+1) * (n+1) * c) :
    ∃ p : MvPolynomial (Entry (m+1) (n+1) c) ℂ, p ≠ 0 ∧
      ∀ T : Holor ℂ [m+1,n+1,c], T.cprank ≤ r → aeval (coords T) p = 0 := by
  let P : Entry (m+1) (n+1) c → MvPolynomial (Param m n c r) ℂ := expandSum (chart X)
  obtain ⟨p, hp, hz⟩ := dependence P (by simpa [Param, Entry, add_assoc] using h)
  have hn (v : Param m n c r → ℂ) : aeval (expandSum (chart v)) p = 0 := by
    have he := hz v
    simp only [P, expandSum, map_sum, map_mul, chart_aeval] at he
    exact he
  refine ⟨p, hp, ?_⟩
  intro T ht
  obtain ⟨u, hu⟩ := (rank_iff_param T).mp ht
  rw [← hu]
  exact chart_extend p hn u

end
end CriticalRank
open Arxiv.«0805.3777» RankProofEq MvPolynomial

namespace CriticalRank

theorem count_lower {m n c r : ℕ} (h : r * (m + n + c) < (m+1) * (n+1) * c) :
    ∃ U : Set (Holor ℂ [m+1,n+1,c]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, r+1 ≤ T.cprank := by
  obtain ⟨p, hp, hz⟩ := equation h
  let V := {y : Entry (m+1) (n+1) c → ℂ | aeval y p ≠ 0}
  have ho : IsOpen V := by
    have hc : Continuous (fun y : Entry (m+1) (n+1) c → ℂ => aeval y p) :=
      continuous_iff_continuousAt.mpr fun y => (analytic_eval p y).continuousAt
    exact isOpen_ne_fun hc continuous_const
  refine ⟨coords ⁻¹' V, ho.preimage coords.continuous,
    (poly_dense p hp).preimage coords.isOpenMap, ?_⟩
  intro T hT
  exact Nat.lt_of_not_ge (fun hle => hT (hz T hle))

theorem boundary_lower (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ U : Set (Holor ℂ [m+1,n+1,m*n]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, m*n+1 ≤ T.cprank := by
  apply count_lower
  rw [mul_comm (m*n), show (m+1)*(n+1) = m+n+m*n+1 by ring]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hm hn)

end CriticalRank
open Arxiv.«0805.3777» RankProofEq

namespace CriticalRank

theorem project_upper {a b c d r : ℕ} (f : Fin c ↪ Fin d)
    (h : ∃ U : Set (Holor ℂ [a,b,d]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ r) :
    ∃ V : Set (Holor ℂ [a,b,c]), IsOpen V ∧ Dense V ∧ ∀ T ∈ V, T.cprank ≤ r := by
  obtain ⟨U, ho, hd, hr⟩ := h
  let e : Entry a b c → Entry a b d := fun z => (z.1, f z.2)
  have he : Function.Injective e := by
    rintro ⟨ij,k⟩ ⟨ij',k'⟩ h
    simpa [e] using h
  let L : (Entry a b d → ℂ) →L[ℂ] (Entry a b c → ℂ) :=
    ContinuousLinearMap.pi fun z =>
      ContinuousLinearMap.proj (φ := fun _ : Entry a b d => ℂ) (e z)
  have hL : Function.Surjective L := by
    intro y
    refine ⟨Function.extend e y (fun _ => 0), ?_⟩
    funext z
    exact he.extend_apply y (fun _ => 0) z
  let F : Holor ℂ [a,b,d] → Holor ℂ [a,b,c] := coords.symm ∘ L ∘ coords
  have hF : Function.Surjective F := coords.symm.surjective.comp (hL.comp coords.surjective)
  have hc : Continuous F := coords.symm.continuous.comp (L.continuous.comp coords.continuous)
  have hop : IsOpenMap F := coords.symm.isOpenMap.comp ((L.isOpenMap hL).comp coords.isOpenMap)
  refine ⟨F '' U, hop U ho, hF.denseRange.dense_image hc hd, ?_⟩
  rintro _ ⟨T, ht, rfl⟩
  obtain ⟨u, hu⟩ := (rank_iff_param T).mp (hr T ht)
  let v : Param a b c r → ℂ
    | (t, .inl i) => u (t, .inl i)
    | (t, .inr (.inl j)) => u (t, .inr (.inl j))
    | (t, .inr (.inr k)) => u (t, .inr (.inr (f k)))
  apply rank_of_param _ v
  change expandSum v = coords (coords.symm (L (coords T)))
  rw [Homeomorph.apply_symm_apply, ← hu]
  rfl

theorem boundary_upper (m n : ℕ) :
    ∃ V : Set (Holor ℂ [m+1,n+1,m*n]), IsOpen V ∧ Dense V ∧ ∀ T ∈ V, T.cprank ≤ m*n+1 := by
  obtain ⟨e⟩ : Nonempty (Assign m n (m*n)) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  exact project_upper (Fin.castLEEmb (Nat.le_succ _)) (generic_upper e)

end CriticalRank

open Arxiv.«0805.3777» CriticalRank

theorem genericRank_eq_critical {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₁₂ : m₁ ≤ m₂) :
    IsGenericRank [m₁, m₂, (m₁ - 1) * (m₂ - 1)] ((m₁ - 1) * (m₂ - 1) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
  change IsGenericRank [m+1,n+1,m*n] (m*n+1)
  obtain ⟨U, ho, hd, hu⟩ := boundary_upper m n
  obtain ⟨V, vo, vd, hv⟩ := boundary_lower m n (by omega) (by omega)
  refine ⟨U ∩ V, ho.inter vo, hd.inter_of_isOpen_right vd vo, ?_⟩
  exact fun T ht => le_antisymm (hu T ht.1) (hv T ht.2)

namespace Arxiv.«0805.3777»

theorem isGenericRank_of_eq_critical {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₁₂ : m₁ ≤ m₂) :
    IsGenericRank [m₁, m₂, (m₁ - 1) * (m₂ - 1)] ((m₁ - 1) * (m₂ - 1) + 1) := by
  exact genericRank_eq_critical h₁ h₁₂

end Arxiv.«0805.3777»
