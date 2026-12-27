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
# Generic rank of supercritical complex 3-tensors (`Arxiv.«0805.3777».isGenericRank_of_gt_critical`)

Standalone Lean 4 / Mathlib formalization of Friedland (2012, Eq. (5.1); arXiv:0805.3777) and
Catalisano–Geramita–Gimigliano (2002): for all `1 ≤ m₁ ≤ m₂ ≤ m₃` with `(m₁ - 1) * (m₂ - 1) < m₃`,
the generic CP rank of complex 3-tensors of format `[m₁, m₂, m₃]` is `min m₃ (m₁ * m₂)`.

Matches `FormalConjectures/Arxiv/0805.3777/TensorRank.lean:204` at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace Holor

private theorem cprankMax1_singleton {R : Type} [MulOneClass R] {d : ℕ}
    (T : Holor R [d]) : CPRankMax1 T := by
  let S : Holor R [] := fun _ => 1
  have h : T.mul S = T := by
    funext i
    change T i.take * 1 = T i
    rw [mul_one]
    congr 1
    apply Subtype.ext
    obtain ⟨l, hl⟩ := i
    cases hl
    rename_i hl
    cases hl
    rfl
  exact h ▸ CPRankMax1.cons T S (CPRankMax1.nil S)

private theorem cprankMax_dropLast_prod {R : Type} [Semiring R] :
    ∀ {ds : List ℕ} (T : Holor R ds), CPRankMax ds.dropLast.prod T
  | [], T => cprankMax_nil T
  | [d], T => cprankMax_1 (cprankMax1_singleton T)
  | d :: e :: ds, T => by
    let n := (e :: ds).dropLast.prod
    have hv (i : {j // j ∈ Finset.range d}) :
        CPRankMax n ((unitVec d i.val).mul (slice T i.val (Finset.mem_range.mp i.property))) :=
      cprankMax_mul _ _ _ (cprankMax_dropLast_prod (slice T i.val (Finset.mem_range.mp i.property)))
    have h := cprankMax_sum (Finset.range d).attach
      (fun i => (unitVec d i.val).mul (slice T i.val (Finset.mem_range.mp i.property)))
      (fun i _ => hv i)
    simpa only [Finset.card_attach, Finset.card_range, sum_unitVec_mul_slice,
      List.dropLast_cons_cons, List.prod_cons] using h

theorem cprank_le_dropLast_prod {R : Type} [Ring R] {ds : List ℕ}
    (T : Holor R ds) : T.cprank ≤ ds.dropLast.prod := by
  classical
  unfold cprank
  exact Nat.find_min' _ (cprankMax_dropLast_prod T)

end Holor

namespace Arxiv.«0805.3777»

/-- The space of complex tensors of a fixed format, topologised as the finite-dimensional complex
vector space that it is. -/
noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

/-- `IsGenericRank ds r` says that `r` is the generic rank of complex tensors of format `ds`: the
tensors of rank `r` contain a dense open set. -/
def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

end Arxiv.«0805.3777»

/-! A polynomial map of complex affine spaces whose range contains a neighborhood
has range containing a dense open subset. -/

open Filter Topology MvPolynomial

namespace RankProof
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

end RankProof

/- Square submatrices of the derivative, one for each slice. -/

namespace RankProof
noncomputable section
open MvPolynomial

abbrev Vars (a b c : ℕ) := Fin c × (Fin a ⊕ Fin b ⊕ Fin c)
abbrev Entry (a b c : ℕ) := (Fin a × Fin b) × Fin c
abbrev PairIx (m n : ℕ) := Fin (m + 1) × Fin (n + 1)
abbrev Assign (m n r : ℕ) := Fin m × Fin n ↪ Fin r

variable {m n r : ℕ}

/-- Keep the first two vectors in each summand. Set its third vector to the
corresponding standard basis vector. -/
def centered {a b c : ℕ} (u : Vars a b c → ℂ) : Vars a b c → ℂ
  | (t, .inl i) => u (t, .inl i)
  | (t, .inr (.inl j)) => u (t, .inr (.inl j))
  | (t, .inr (.inr k)) => if t = k then 1 else 0

/-- For slice k, use the variations of its second factor, all but the first
coordinate of its first factor, and selected third-factor variations in other
summands. Columns are indexed by the positions they occupy at a special point. -/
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

/-- The individual specializations need not be compatible. The product of the
determinants is a nonzero polynomial and admits a nonvanishing specialization. -/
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
end RankProof

/- Full differential of the sum of decomposable tensors. -/

namespace RankProof
noncomputable section
variable {a b c m n r : ℕ}

/-- Coordinates of a sum of c decomposable tensors. -/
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

/-- The coordinate variation for column w of the block corresponding to k. -/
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
end RankProof

/- Reindexing arrays and bounding their CP rank in the Holor representation. -/
open Arxiv.«0805.3777»

namespace RankProof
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
end RankProof

/- Flattening lower bound and reduction from the supplied checked partial results. -/
namespace RankProof
open Arxiv.«0805.3777»
open Filter Topology
set_option maxHeartbeats 1200000
theorem genericLower (a b c r : ℕ) (hr : r ≤ a*b) (hc : r ≤ c) :
    ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, r ≤ T.cprank := by
  classical
  obtain ⟨p⟩ : Nonempty (Fin r ↪ Fin a × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  let q : Fin r ↪ Fin c := Fin.castLEEmb hc
  let e : Fin r × Fin r → HolorIndex [a,b,c] := fun ij =>
    ⟨[(p ij.1).1.val, (p ij.1).2.val, (q ij.2).val], by simp⟩
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hv := congrArg (fun x : HolorIndex [a,b,c] => x.val) h
    simp [e] at hv
    exact Prod.ext (p.injective (Prod.ext (Fin.ext hv.1) (Fin.ext hv.2.1)))
      (q.injective (Fin.ext hv.2.2))
  let F : Holor ℂ [a,b,c] → Matrix (Fin r) (Fin r) ℂ :=
    fun T => Matrix.of fun i j => T (e (i,j))
  have subadd (A B : Matrix (Fin r) (Fin r) ℂ) : (A+B).rank ≤ A.rank + B.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have pureRank (T : Holor ℂ [a,b,c]) (h : Holor.CPRankMax1 T) : (F T).rank ≤ 1 := by
    cases h with
    | cons x y hy =>
      cases hy with
      | cons z w hw =>
        let u : Fin r → ℂ := fun i =>
          x ⟨[(p i).1.val], by simp⟩ * z ⟨[(p i).2.val], by simp⟩
        let v : Fin r → ℂ := fun j => w ⟨[(q j).val], by simp⟩
        have eq : F (Holor.mul x (Holor.mul z w)) = Matrix.vecMulVec u v := by
          ext i j
          rw [Matrix.vecMulVec_apply]
          dsimp only [u, v]
          rw [mul_assoc]
          rfl
        rw [eq]
        exact Matrix.rank_vecMulVec_le _ _
  have bound (n : ℕ) (T : Holor ℂ [a,b,c]) (h : Holor.CPRankMax n T) :
      (F T).rank ≤ n := by
    induction n generalizing T with
    | zero =>
      cases h
      exact le_of_eq Matrix.rank_zero
    | succ n ih =>
      cases h with
      | succ _ x y hx hy =>
        change (F x + F y).rank ≤ n+1
        exact (subadd _ _).trans ((Nat.add_le_add (pureRank x hx) (ih y hy)).trans
          (by omega))
  refine ⟨{T | IsUnit (F T)}, ?_, ?_, ?_⟩
  · have hF : Continuous F := by
      apply continuous_matrix
      intro i j
      exact continuous_apply (A := fun _ : HolorIndex [a,b,c] => ℂ) (e (i,j))
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact isOpen_ne_fun hF.matrix_det continuous_const
  · intro T
    let D : Holor ℂ [a,b,c] := Function.extend e
      (fun ij => (1 : Matrix (Fin r) (Fin r) ℂ) ij.1 ij.2) (fun _ => 0)
    have hD (i j : Fin r) : D (e (i,j)) = (1 : Matrix (Fin r) (Fin r) ℂ) i j :=
      he.extend_apply _ _ (i,j)
    let f : ℂ → Holor ℂ [a,b,c] := fun t x => t * D x + T x
    have hf : Continuous f := by
      change Continuous (show ℂ → HolorIndex [a,b,c] → ℂ from f)
      exact continuous_pi fun x => (continuous_id.mul continuous_const).add continuous_const
    have hd := dense_univ.sdiff_finite (Matrix.finite_spectrum (-F T))
    have hz : f 0 = T := by funext x; simp [f]
    apply closure_mono _ (image_closure_subset_closure_image hf ⟨0, hd 0, hz⟩)
    rintro _ ⟨t,ht,rfl⟩
    have hu := spectrum.notMem_iff.mp ht.2
    rw [Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] at hu
    have eq : F (f t) = t • (1 : Matrix (Fin r) (Fin r) ℂ) + F T := by
      ext i j
      change t * D (e (i,j)) + T (e (i,j)) = _
      rw [hD]
      rfl
    change IsUnit (F (f t))
    rwa [eq]
  · intro T hT
    have hb := bound T.cprank T (Nat.find_spec (p := fun k => Holor.CPRankMax k T)
      (H := ⟨[a,b,c].prod, Holor.cprankMax_upper_bound T⟩))
    rwa [Matrix.rank_of_isUnit _ hT, Fintype.card_fin] at hb

theorem reduction (a b c : ℕ) :
    IsGenericRank [a,b,c] (min c (a*b)) ↔
    ∃ U : Set (Holor ℂ [a,b,c]), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank ≤ c := by
  constructor
  · rintro ⟨U,hU,dU,rU⟩
    exact ⟨U,hU,dU,fun T ht => (rU T ht).le.trans (min_le_left _ _)⟩
  · rintro ⟨U,hU,dU,rU⟩
    obtain ⟨V,hV,dV,rV⟩ := genericLower a b c (min c (a*b)) (min_le_right _ _) (min_le_left _ _)
    refine ⟨U ∩ V,hU.inter hV,dU.inter_of_isOpen_right dV hV,?_⟩
    intro T ht
    exact le_antisymm (le_min (rU T ht.1) (by simpa using Holor.cprank_le_dropLast_prod T))
      (rV T ht.2)


end RankProof

open Arxiv.«0805.3777»

theorem genericRank_gt_critical {m₁ m₂ m₃ : ℕ} (h₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
    (h : (m₁ - 1) * (m₂ - 1) < m₃) :
    IsGenericRank [m₁, m₂, m₃] (min m₃ (m₁ * m₂)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₃ ≠ 0)
  have hmn : m * n ≤ r := Nat.lt_succ_iff.mp (by simpa using h)
  obtain ⟨e⟩ : Nonempty (RankProof.Assign m n r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hmn)
  exact (RankProof.reduction _ _ _).mpr (RankProof.generic_upper e)

namespace Arxiv.«0805.3777»

theorem isGenericRank_of_gt_critical {m₁ m₂ m₃ : ℕ}
    (h₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (h : (m₁ - 1) * (m₂ - 1) < m₃) :
    IsGenericRank [m₁, m₂, m₃] (min m₃ (m₁ * m₂)) :=
  genericRank_gt_critical h₁ h₁₂ h₂₃ h

end Arxiv.«0805.3777»
