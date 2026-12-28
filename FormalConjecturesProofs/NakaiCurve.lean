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
# Full statement for `NakaiConjecture.mount_villamayor_curve_theorem`

Research review copy. The proof was produced with an AI agent and checked using LeanDiff.
Definitions and any reproduced target statement are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
- `FormalConjectures/Wikipedia/NakaiConjecture.lean`
-/

@[expose] public section


namespace NakaiConjecture

/-- Grothendieck's order-$k$ filtration $\mathcal{D}^k_{\mathbb{C}}(R) \subseteq
\operatorname{End}_{\mathbb{C}}(R)$ of algebraic linear differential operators on a commutative
$\mathbb{C}$-algebra $R$. -/
def grothendieckDiffOps (R : Type*) [CommRing R] [Algebra ℂ R] : ℕ → Set (Module.End ℂ R)
  | 0 => Set.range (LinearMap.mulLeft ℂ : R → Module.End ℂ R)
  | k + 1 =>
      {P : Module.End ℂ R | ∀ r : R,
        P.comp (LinearMap.mulLeft ℂ r) - (LinearMap.mulLeft ℂ r).comp P ∈
          grothendieckDiffOps R k}

/-- Predicate that $\bigcup_{k \ge 0} \mathcal{D}^k_{\mathbb{C}}(R)$ is generated as a subring
of $\operatorname{End}_{\mathbb{C}}(R)$ by left $R$-multiplications and $\mathbb{C}$-linear
derivations of $R$ (i.e. generated as an $R$-algebra by $\operatorname{Der}_{\mathbb{C}}(R, R)$). -/
def IsDiffOpsGeneratedByDerivations (R : Type*) [CommRing R] [Algebra ℂ R] : Prop :=
  (⋃ k : ℕ, grothendieckDiffOps R k) ⊆
    (Subring.closure
      (Set.range (LinearMap.mulLeft ℂ : R → Module.End ℂ R) ∪
        Set.range (Derivation.toLinearMap : Derivation ℂ R R → Module.End ℂ R)) :
      Set (Module.End ℂ R))
end NakaiConjecture

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

open scoped nonZeroDivisors
open KaehlerDifferential
namespace Curve
variable {A K : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
  [Field K] [Algebra ℂ K]

theorem extendFrac (K : Type*) [Field K] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K]
    [IsFractionRing A K] (d : Derivation ℂ A A) :
    ∃ D : Derivation ℂ K K, ∀ a, D (algebraMap A K a) = algebraMap A K (d a) := by
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) A⁰
  let f := ((Algebra.linearMap A K).comp d.liftKaehlerDifferential).liftBaseChange K
  let e := tensorKaehlerEquivOfFormallyEtale ℂ A K
  refine ⟨(f.comp e.symm.toLinearMap).compDer (D ℂ K), fun a => ?_⟩
  change f (e.symm (D ℂ K (algebraMap A K a))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [f, LinearMap.liftBaseChange_tmul]

noncomputable def comm (b : K) (f : K → K) : ℕ → K → K
  | 0 => f
  | k + 1 => fun x => comm b f k (b * x) - b * comm b f k x

theorem comm_comp (d : Derivation ℂ K K) (b : K) (f : K → K) (k : ℕ) (x : K) :
    comm b (d ∘ f) (k+1) x =
      d (comm b f (k+1) x) + (k+1 : K) * d b * comm b f k x := by
  induction k generalizing x with
  | zero =>
    simp [comm, Derivation.leibniz]
    ring
  | succ k ih =>
    rw [comm]
    dsimp only
    rw [ih, ih]
    conv_rhs => rw [comm]
    dsimp only
    conv_rhs => rw [map_sub, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    simp only [comm]
    ring

theorem comm_top (d : Derivation ℂ K K) (b : K) (n : ℕ) (x : K) :
    comm b (d^[n]) n x = (n.factorial : K) * x * d b ^ n := by
  induction n generalizing x with
  | zero => simp [comm]
  | succ n ih =>
    rw [Function.iterate_succ', comm_comp, comm]
    dsimp only
    rw [ih, ih, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, pow_succ]
    rw [show (n.factorial : K) * (b * x) * d b ^ n -
      b * ((n.factorial : K) * x * d b ^ n) = 0 by ring, map_zero]
    ring

theorem comm_mem (S : Subring K) (b : K) (hb : b ∈ S) (f : K → K) (n : ℕ)
    (x : K) (hx : ∀ i : ℕ, f (b ^ i * x) ∈ S) : comm b f n x ∈ S := by
  induction n generalizing x with
  | zero => simpa [comm] using hx 0
  | succ n ih =>
    rw [comm]
    refine S.sub_mem (ih _ fun i => ?_) (S.mul_mem hb (ih x hx))
    rw [← mul_assoc, ← pow_succ]
    exact hx _

variable [Algebra A K] [IsScalarTower ℂ A K] [IsFractionRing A K]

theorem derivative_normal [IsNoetherianRing A] [IsIntegrallyClosed A]
    (d : Derivation ℂ K K) (b : A) (c : A) (hc : c ≠ 0)
    (h : ∀ n i : ℕ, d^[n] ((algebraMap A K b) ^ i * algebraMap A K c) ∈
      (algebraMap A K).range) :
    d (algebraMap A K b) ∈ (algebraMap A K).range := by
  apply (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed A)
  apply IsAlmostIntegral.isIntegral
  refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc, fun n => ?_⟩
  have hm := comm_mem (algebraMap A K).range _ (RingHom.mem_range_self _ b)
    (d^[n]) n (algebraMap A K c) (h n)
  rw [comm_top, mul_assoc] at hm
  have hi := (algebraMap A K).range.mul_mem
    (RingHom.mem_range_self (algebraMap A K) (algebraMap ℂ A (n.factorial : ℂ)⁻¹)) hm
  have hn : (n.factorial : K) ≠ 0 := by
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn] at hi
  rwa [Algebra.smul_def]
end Curve
open NakaiConjecture
namespace Curve
variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

def condIdeal : Ideal B where
  carrier := {x | ∀ y : B, x * y ∈ (algebraMap A B).range}
  zero_mem' := by intro y; rw [zero_mul]; exact zero_mem _
  add_mem' := by
    intro x y hx hy z
    rw [add_mul]
    exact (algebraMap A B).range.add_mem (hx z) (hy z)
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul, mul_comm r, mul_assoc]
    exact hx _

theorem cond_range {b : B} (hb : b ∈ condIdeal A B) :
    b ∈ (algebraMap A B).range := by
  simpa using (show b * 1 ∈ (algebraMap A B).range from hb 1)

variable {A B} [IsDomain A] [IsDomain B] [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]
  [IsNoetherianRing B] [IsIntegrallyClosed B]
variable (K : Type*) [Field K] [Algebra ℂ K] [Algebra A K] [Algebra B K]
  [IsScalarTower ℂ A K] [IsScalarTower ℂ B K] [IsScalarTower A B K]
  [IsFractionRing A K] [IsFractionRing B K]

include K in
theorem cond_stable (hc : condIdeal A B ≠ ⊥) (d : Derivation ℂ A A) (x : A)
    (hx : algebraMap A B x ∈ condIdeal A B) :
    algebraMap A B (d x) ∈ condIdeal A B := by
  obtain ⟨D, hd⟩ := extendFrac K d
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  have ht (a : A) : algebraMap B K (algebraMap A B a) = algebraMap A K a :=
    (IsScalarTower.algebraMap_apply _ _ _ _).symm
  have hi (n : ℕ) (a : A) : D^[n] (algebraMap A K a) = algebraMap A K (d^[n] a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hd]
  intro b
  have hb : D (algebraMap B K b) ∈ (algebraMap B K).range := by
    apply derivative_normal D b c hc0
    intro n i
    obtain ⟨a, ha⟩ := hc (b ^ i)
    rw [← map_pow, ← map_mul, mul_comm (b ^ i), ← ha, ht, hi]
    exact ⟨_, ht _⟩
  obtain ⟨z, hz⟩ := hb
  obtain ⟨y, hy⟩ := hx b
  obtain ⟨w, hw⟩ := hx z
  refine ⟨d y - w, (IsFractionRing.injective B K) ?_⟩
  have he := hd y
  rw [← ht y, hy, map_mul, ht, Derivation.leibniz, hd, ← hz, smul_eq_mul, smul_eq_mul] at he
  rw [map_sub, map_sub, ht, ← he, hw, map_mul, ht, map_mul, ht]
  ring

omit [IsDomain A] in
theorem gen_stable (hg : IsDiffOpsGeneratedByDerivations A) (I : Ideal A)
    (hs : ∀ (d : Derivation ℂ A A) (x : A), x ∈ I → d x ∈ I)
    {P : Module.End ℂ A} (hP : P ∈ ⋃ k, grothendieckDiffOps A k) :
    ∀ x ∈ I * I, P x ∈ I * I := by
  have hm := hg hP
  clear hP
  induction hm using Subring.closure_induction with
  | mem f hf =>
    rcases hf with (⟨a, rfl⟩ | ⟨d, rfl⟩)
    · exact fun _ hx => Ideal.mul_mem_left _ _ hx
    intro x hx
    change d x ∈ I * I
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_mul ha (hs d b hb)) (Ideal.mul_mem_mul hb (hs d a ha))
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb
  | zero => exact fun _ _ => zero_mem _
  | one => exact fun _ hx => hx
  | add f g _ _ hf hg => exact fun x hx => add_mem (hf x hx) (hg x hx)
  | neg f _ hf => exact fun x hx => neg_mem (hf x hx)
  | mul f g _ _ hf hg => exact fun x hx => hf _ (hg x hx)
end Curve
namespace Curve
open NakaiConjecture
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem op_add {n : ℕ} {P Q : Module.End ℂ B} (hp : P ∈ grothendieckDiffOps B n)
    (hq : Q ∈ grothendieckDiffOps B n) : P + Q ∈ grothendieckDiffOps B n := by
  induction n generalizing P Q with
  | zero =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, by ext; simp [add_mul]⟩
  | succ n ih =>
    intro r
    convert ih (hp r) (hq r) using 1
    ext
    simp
    ring

theorem op_mul {n : ℕ} {P : Module.End ℂ B} (hp : P ∈ grothendieckDiffOps B n)
    (b : B) : (LinearMap.mulLeft ℂ b).comp P ∈ grothendieckDiffOps B n := by
  induction n generalizing P with
  | zero =>
    obtain ⟨x, rfl⟩ := hp
    exact ⟨b * x, by ext; simp [mul_assoc]⟩
  | succ n ih =>
    intro r
    convert ih (hp r) using 1
    ext
    simp
    ring

theorem op_der {n : ℕ} {P : Module.End ℂ B} (hp : P ∈ grothendieckDiffOps B n)
    (d : Derivation ℂ B B) : d.toLinearMap.comp P ∈ grothendieckDiffOps B (n+1) := by
  induction n generalizing P with
  | zero =>
    obtain ⟨x, rfl⟩ := hp
    intro r
    refine ⟨x * d r, ?_⟩
    ext
    simp [Derivation.leibniz]
    ring
  | succ n ih =>
    intro r
    convert op_add (ih (hp r)) (op_mul hp (d r)) using 1
    ext
    simp [Derivation.leibniz]
    ring

theorem op_pow (d : Derivation ℂ B B) (n : ℕ) :
    d.toLinearMap ^ n ∈ grothendieckDiffOps B n := by
  induction n with
  | zero => exact ⟨1, by ext; simp⟩
  | succ n ih =>
    rw [pow_succ']
    exact op_der ih d

variable [Algebra A B] [IsScalarTower ℂ A B]

theorem op_restrict (hi : Function.Injective (algebraMap A B)) {n : ℕ}
    {Q : Module.End ℂ B} (hq : Q ∈ grothendieckDiffOps B n)
    (P : Module.End ℂ A) (hp : ∀ x, algebraMap A B (P x) = Q (algebraMap A B x)) :
    P ∈ grothendieckDiffOps A n := by
  induction n generalizing Q P with
  | zero =>
    obtain ⟨b, rfl⟩ := hq
    refine ⟨P 1, ?_⟩
    ext x
    apply hi
    simp [hp]
  | succ n ih =>
    intro r
    apply ih (hq (algebraMap A B r))
    intro x
    simp [hp]

theorem op_cond (hi : Function.Injective (algebraMap A B)) {n : ℕ}
    {Q : Module.End ℂ B} (hq : Q ∈ grothendieckDiffOps B n) (c : B) (hc : c ∈ condIdeal A B) :
    ∃ P ∈ grothendieckDiffOps A n, ∀ x, algebraMap A B (P x) = c * Q (algebraMap A B x) := by
  let f := (IsScalarTower.toAlgHom ℂ A B).toLinearMap
  let g := (LinearMap.mulLeft ℂ c).comp Q
  let P := (LinearEquiv.ofInjective f hi).symm.toLinearMap.comp
    ((g.comp f).codRestrict (LinearMap.range f) fun x => hc (Q (f x)))
  have hp (x : A) : algebraMap A B (P x) = g (algebraMap A B x) :=
    LinearEquiv.ofInjective_symm_apply f (h := hi) _
  exact ⟨P, op_restrict hi (op_mul hq c) P hp, hp⟩

variable [IsDomain A] [IsDedekindDomain B]
variable (K : Type*) [Field K] [Algebra ℂ K] [Algebra A K] [Algebra B K]
  [IsScalarTower ℂ A K] [IsScalarTower ℂ B K] [IsScalarTower A B K]
  [IsFractionRing A K] [IsFractionRing B K]

include K in
theorem cond_iter (hg : IsDiffOpsGeneratedByDerivations A)
    (hc : condIdeal A B ≠ ⊥) (d : Derivation ℂ B B) (n : ℕ) (x : A)
    (hx : algebraMap A B x ∈ condIdeal A B) :
    d^[n] (algebraMap A B (x*x)) ∈ condIdeal A B := by
  let C := condIdeal A B
  let I := C.comap (algebraMap A B)
  have hi : Function.Injective (algebraMap A B) := by
    intro a b hab
    apply IsFractionRing.injective A K
    rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K, hab]
  have hle : I * I ≤ Ideal.comap (algebraMap A B) (C * C) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_mul]
    exact mul_le_mul' Ideal.map_comap_le Ideal.map_comap_le
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    ← mul_dvd_mul_iff_left (show C ≠ 0 from hc), Ideal.dvd_iff_le, Ideal.mul_le]
  intro c hc' z hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨P, hP, hPQ⟩ := op_cond hi (op_pow d n) c hc'
  have hm := gen_stable hg I (cond_stable K hc) (Set.mem_iUnion.mpr ⟨n, hP⟩)
    _ (Ideal.mul_mem_mul hx hx)
  have hcm : algebraMap A B (P (x*x)) ∈ C * C := hle hm
  rw [hPQ, Module.End.pow_apply] at hcm
  rw [← mul_assoc]
  exact Ideal.mul_mem_right _ _ hcm
end Curve
namespace Curve
variable {B : Type*} [CommRing B] [Algebra ℂ B] (d : Derivation ℂ B B) (p : Ideal B)

theorem iter_add (n : ℕ) (x y : B) :
    d^[n] (x+y) = d^[n] x + d^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

def coreIdeal : Ideal B where
  carrier := {x | ∀ n : ℕ, d^[n] x ∈ p}
  zero_mem' := by
    intro n
    rw [Function.iterate_fixed (map_zero d)]
    exact zero_mem _
  add_mem' := by
    intro x y hx hy n
    rw [iter_add]
    exact add_mem (hx n) (hy n)
  smul_mem' := by
    intro x y hy n
    rw [smul_eq_mul]
    change ∀ i : ℕ, d^[i] y ∈ p at hy
    induction n generalizing x y with
    | zero => exact p.mul_mem_left _ (hy 0)
    | succ n ih =>
      rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        iter_add, mul_comm y]
      exact add_mem (ih x (fun i => hy (i+1))) (ih _ hy)

theorem core_stable (x : B) (hx : x ∈ coreIdeal d p) : d x ∈ coreIdeal d p :=
  fun i => hx (i+1)

theorem rad_stable (x : B) (hx : x ∈ (coreIdeal d p).radical) :
    d x ∈ (coreIdeal d p).radical := by
  let I := coreIdeal d p
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hn
    exact Ideal.le_radical (by
      simpa using I.mul_mem_left (d x) hn)
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rw [pow_one] at hn
      exact Ideal.le_radical (core_stable d p x hn)
    have hd := core_stable d p _ hn
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul] at hd
    have hunit : IsUnit (((n+1 : ℕ) : B)) := by
      simpa using (isUnit_iff_ne_zero.mpr (show ((n+1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr n.succ_ne_zero)).map
        (algebraMap ℂ B)
    have ht : x ^ n * d x ∈ I := (I.unit_mul_mem_iff_mem hunit).mp hd
    have hh : (x * d x) ^ n ∈ I := by
      rw [mul_pow]
      exact I.mem_of_dvd (mul_dvd_mul_left _ (dvd_pow_self _ h)) ht
    have hh' := ih _ hh
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hh'
    have hr : x ∈ I.radical := ⟨_, hn⟩
    have hs : d x * d x ∈ I.radical :=
      (I.radical.add_mem_iff_right (I.radical.mul_mem_right _ hr)).mp hh'
    exact I.radical_isRadical ⟨2, by rwa [sq]⟩

theorem rad_mul {x y : B} (h : x * y ∈ (coreIdeal d p).radical) (n : ℕ) :
    d^[n] x * y ∈ (coreIdeal d p).radical := by
  let J := (coreIdeal d p).radical
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize d^[n] x = z at *
    have hd := rad_stable d p _ ih
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
    refine (coreIdeal d p).radical_isRadical ⟨2, ?_⟩
    have ht := J.sub_mem (J.mul_mem_left y hd) (J.mul_mem_left (d y) ih)
    convert J.mul_mem_left (d z) ht using 1
    ring

theorem core_prime [hp : p.IsPrime] : (coreIdeal d p).IsPrime := by
  have hle : coreIdeal d p ≤ p := fun _ hx => hx 0
  have hr : (coreIdeal d p).radical ≤ p := hp.isRadical.radical_le_iff.mpr hle
  refine ⟨ne_top_of_le_ne_top hp.ne_top hle, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ coreIdeal d p
  · exact Or.inl hx
  change ¬ ∀ n : ℕ, d^[n] x ∈ p at hx
  obtain ⟨n, hn⟩ := not_forall.mp hx
  right
  intro m
  have hh := rad_mul d p (Ideal.le_radical hxy) n
  rw [mul_comm] at hh
  exact (hp.mem_or_mem (hr (rad_mul d p hh m))).resolve_right hn

theorem maximal_stable [IsDedekindDomain B] [hp : p.IsMaximal]
    {z : B} (hz : z ≠ 0) (h : ∀ n : ℕ, d^[n] z ∈ p) (y : B) (hy : y ∈ p) : d y ∈ p := by
  have hle : coreIdeal d p ≤ p := fun _ hx => hx 0
  have hne : coreIdeal d p ≠ ⊥ := by
    intro he
    have h' : z ∈ coreIdeal d p := h
    rw [he] at h'
    exact hz h'
  have he := ((core_prime d p).isMaximal_of_ne_bot hne).eq_of_le hp.ne_top hle
  rw [← he] at hy ⊢
  exact core_stable d p y hy
end Curve
namespace Curve
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem scaled_deriv [IsDomain A] (f : B →ₐ[ℂ] A) (hf : Function.Injective f)
    (d : Derivation ℂ A A) (a r : A) (ha : a ≠ 0)
    (hd : ∀ x : B, ∃ y, a * f y = r * d (f x)) :
    ∃ e : Derivation ℂ B B, ∀ x, a * f (e x) = r * d (f x) := by
  choose e he using hd
  let l : B →ₗ[ℂ] B := {
    toFun := e
    map_add' := by
      intro x y
      apply hf
      apply mul_left_cancel₀ ha
      rw [he, map_add, map_add, mul_add, map_add, mul_add, he, he]
    map_smul' := by
      intro c x
      apply hf
      apply mul_left_cancel₀ ha
      rw [he, map_smul, Derivation.map_smul, map_smul, RingHom.id_apply,
        mul_smul_comm, mul_smul_comm, he] }
  refine ⟨Derivation.mk' l ?_, he⟩
  intro x y
  apply hf
  apply mul_left_cancel₀ ha
  change a * f (e (x*y)) = a * f (x * e y + y * e x)
  rw [he, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    mul_add a, mul_left_comm a, he, mul_left_comm a, he]
  ring

variable [IsDedekindDomain B] [Algebra.FiniteType ℂ B]

theorem moves (p : Ideal B) [hp : p.IsMaximal]
    (d : Derivation ℂ B B) (t : B) (ht : d t ≠ 0) :
    ∃ (e : Derivation ℂ B B) (b : B), b ∈ p ∧ e b ∉ p := by
  by_contra! h
  have hh (e : Derivation ℂ B B) (b : B) : e b ∈ p := by
    letI := Ideal.Quotient.field p
    haveI := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ p)
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
      (Ideal.Quotient.mk p b)
    have hmem : b - algebraMap ℂ B c ∈ p := Ideal.Quotient.eq.mp hc.symm
    simpa using h e _ hmem
  let J := Ideal.span (Set.range d)
  have hj (b : B) : d b ∈ J := Ideal.subset_span (Set.mem_range_self b)
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr (hj t))
  have hl : J * L ≤ Ideal.span {d t} * p := by
    rw [mul_comm J, Ideal.mul_le]
    intro r hr
    have hex (b : B) : ∃ y, d t * y = r * d b := by
      have hm : r * d b ∈ Ideal.span {d t} := by
        rw [hL, mul_comm r]
        exact Ideal.mul_mem_mul (hj _) hr
      exact (Ideal.mem_span_singleton.mp hm).imp fun _ h' => h'.symm
    obtain ⟨e, he⟩ := scaled_deriv (AlgHom.id ℂ B) Function.injective_id d (d t) r ht hex
    intro z hz
    refine Submodule.span_induction (p := fun z _ => r * z ∈ Ideal.span {d t} * p)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, rfl⟩
      exact Ideal.mem_span_singleton_mul.mpr ⟨e x, hh _ _, he x⟩
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact add_mem hx hy
    · intro a x _ hx
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ hx
  rw [← hL] at hl
  obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp (hl (Ideal.subset_span (Set.mem_singleton _)))
  have hz' := mul_left_cancel₀ ht (he.trans (mul_one _).symm)
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (hz' ▸ hz))
end Curve
namespace Curve
open scoped nonZeroDivisors
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]
  [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K]
  [IsDomain A] [IsDomain B] [IsFractionRing A K] [IsFractionRing B K]

theorem cond_nonzero (A B K : Type*) [CommRing A] [CommRing B] [Field K]
    [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K]
    [IsDomain A] [IsDomain B] [IsFractionRing A K] [IsFractionRing B K]
    [Module.Finite A B] : condIdeal A B ≠ ⊥ := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := B)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples A⁰ Finset.univ
    (fun i => algebraMap B K (s i))
  have hm : algebraMap A B (c : A) ∈ condIdeal A B := by
    intro b
    have hb : b ∈ Submodule.span A (Set.range s) := by rw [hs]; exact Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      obtain ⟨a, ha⟩ := hc i (Finset.mem_univ _)
      refine ⟨a, IsFractionRing.injective B K ?_⟩
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      rwa [Algebra.smul_def] at ha
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, mul_left_comm]
      exact (algebraMap A B).range.mul_mem (RingHom.mem_range_self _ _) hx
  intro he
  rw [he, Ideal.mem_bot] at hm
  apply mem_nonZeroDivisors_iff_ne_zero.mp c.property
  apply IsFractionRing.injective A K
  rw [IsScalarTower.algebraMap_apply A B K, hm, map_zero, map_zero]

variable [Algebra ℂ B] [Algebra ℂ K] [IsScalarTower ℂ B K]

theorem descend [hf : Algebra.FiniteType ℂ B] (d : Derivation ℂ K K)
    (t : B) (ht : d (algebraMap B K t) ≠ 0) : ∃ e : Derivation ℂ B B, e t ≠ 0 := by
  obtain ⟨s, hs⟩ := hf.out
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples B⁰ s
    (fun x => d (algebraMap B K x))
  let f := IsScalarTower.toAlgHom ℂ B K
  let a := algebraMap B K (r : B)
  have hm (x : B) : a * d (f x) ∈ (algebraMap B K).range := by
    have hx : x ∈ Algebra.adjoin ℂ (s : Set B) := by rw [hs]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have hy := hr x hx
      rw [Algebra.smul_def] at hy
      exact hy
    | algebraMap c => rw [f.commutes, d.map_algebraMap, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, map_add, mul_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        mul_left_comm a, mul_left_comm a]
      exact add_mem ((algebraMap B K).range.mul_mem (RingHom.mem_range_self _ _) hy)
        ((algebraMap B K).range.mul_mem (RingHom.mem_range_self _ _) hx)
  have he (x : B) : ∃ y, (1 : K) * f y = a * d (f x) := by
    simp only [one_mul]
    exact hm x
  obtain ⟨e, he⟩ := scaled_deriv f (IsFractionRing.injective B K) d 1 a one_ne_zero he
  refine ⟨e, fun h => ?_⟩
  have ht' := he t
  rw [h, map_zero, mul_zero] at ht'
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp r.property)
  exact mul_ne_zero ha ht ht'.symm
end Curve
namespace Curve
open NakaiConjecture

theorem regular_of_finite_normalization {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (B K : Type*) [CommRing B] [IsDedekindDomain B] [Field K]
    [Algebra ℂ B] [Algebra ℂ K] [Algebra A B] [Algebra A K] [Algebra B K]
    [IsScalarTower ℂ A B] [IsScalarTower ℂ B K] [IsScalarTower ℂ A K] [IsScalarTower A B K]
    [Module.Finite A B] [IsFractionRing A K] [IsFractionRing B K]
    (d : Derivation ℂ K K) (t : A) (ht : d (algebraMap A K t) ≠ 0)
    (hg : IsDiffOpsGeneratedByDerivations A) : IsRegularRing A := by
  haveI : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ A) inferInstance
  rw [IsScalarTower.algebraMap_apply A B K] at ht
  obtain ⟨D, hD⟩ := descend d _ ht
  have hc := cond_nonzero A B K
  have htop : condIdeal A B = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨e, b, hb, hbe⟩ := moves p D _ hD
    obtain ⟨c, hcm, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    obtain ⟨x, rfl⟩ := cond_range A B hcm
    have hne : algebraMap A B (x*x) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hc0 hc0
    exact hbe (maximal_stable e p hne (fun n => hle (cond_iter K hg hc e n x hcm)) b hb)
  have hi : Function.Injective (algebraMap A B) := by
    intro a b hab
    apply IsFractionRing.injective A K
    rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K, hab]
  have hs : Function.Surjective (algebraMap A B) := fun b =>
    cond_range A B (htop.symm ▸ (show b ∈ (⊤ : Ideal B) from Submodule.mem_top))
  exact IsRegularRing.of_ringEquiv (RingEquiv.ofBijective _ ⟨hi, hs⟩).symm
end Curve
namespace Curve
open Differential

theorem extendFinite {F : Type*} [Field F] [Algebra ℂ F]
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra F K] [IsScalarTower ℂ F K]
    [FiniteDimensional F K] (d : Derivation ℂ F F) :
    ∃ D : Derivation ℂ K K, ∀ a, D (algebraMap F K a) = algebraMap F K (d a) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  letI : Differential F := ⟨d.restrictScalars ℤ⟩
  letI : Differential K := differentialFiniteDimensional F K
  haveI : DifferentialAlgebra F K := differentialAlgebraFiniteDimensional
  have h (a : F) : (algebraMap F K a)′ = algebraMap F K (d a) := deriv_algebraMap a
  let l : K →ₗ[ℂ] K := {
    toFun := fun x => Differential.deriv x
    map_add' := fun x y => map_add Differential.deriv x y
    map_smul' := by
      intro c x
      rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℂ F K, Derivation.leibniz,
        h, d.map_algebraMap, map_zero, smul_zero, add_zero, smul_eq_mul] }
  exact ⟨Derivation.mk' l (fun x y => Differential.deriv.leibniz x y), h⟩
end Curve
namespace Curve

theorem normalization (P A F K : Type*) [CommRing P] [IsDomain P] [IsNoetherianRing P]
    [IsIntegrallyClosed P] [CommRing A] [IsDomain A] [Ring.DimensionLEOne A]
    [Field F] [Field K] [Algebra P A] [Module.Finite P A]
    [Algebra P F] [IsFractionRing P F] [Algebra A K] [IsFractionRing A K]
    [Algebra P K] [IsScalarTower P A K] [Algebra F K] [IsScalarTower P F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    Module.Finite A (integralClosure A K) ∧ IsDedekindDomain (integralClosure A K) ∧
      IsFractionRing (integralClosure A K) K := by
  let B := integralClosure A K
  haveI : IsIntegralClosure B P K := by
    refine ⟨IsIntegralClosure.algebraMap_injective B A K, ?_⟩
    intro x
    rw [← IsIntegralClosure.isIntegral_iff (A := B) (R := A)]
    exact ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans (R := P) _ hx⟩
  haveI : Module.Finite P B := IsIntegralClosure.finite P F K B
  haveI : Module.Finite A B := Module.Finite.of_restrictScalars_finite P A B
  haveI : IsFractionRing B K := IsIntegralClosure.isFractionRing_of_finite_extension P F K B
  haveI : IsNoetherianRing B := IsIntegralClosure.isNoetherianRing P F K B
  haveI : IsIntegrallyClosed B := (isIntegrallyClosed_iff K).mpr fun {x} hx =>
    (IsIntegralClosure.isIntegral_iff (A := B) (R := A)).mp (isIntegral_trans (R := A) _ hx)
  haveI : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_isIntegral A B
  haveI : IsDedekindDomain B := { }
  exact ⟨inferInstanceAs (Module.Finite A B), inferInstanceAs (IsDedekindDomain B),
    inferInstanceAs (IsFractionRing B K)⟩
end Curve

namespace Curve
open NakaiConjecture

theorem from_polynomial_subring (P A : Type*) [CommRing P] [IsDomain P]
    [Algebra ℂ P] [IsNoetherianRing P] [IsIntegrallyClosed P]
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [Ring.DimensionLEOne A] [Algebra P A] [IsScalarTower ℂ P A]
    [Module.Finite P A] [Module.IsTorsionFree P A]
    (d : Derivation ℂ P P) (t : P) (ht : d t = 1)
    (hg : IsDiffOpsGeneratedByDerivations A) : IsRegularRing A := by
  let F := FractionRing P
  let K := FractionRing A
  letI : Algebra F K := FractionRing.liftAlgebra P K
  haveI : IsScalarTower ℂ P K := IsScalarTower.to₁₂₄ ℂ P A K
  haveI : IsScalarTower ℂ F K := IsScalarTower.to₁₃₄ ℂ P F K
  haveI : FiniteDimensional F K := inferInstanceAs
    (FiniteDimensional (FractionRing P) (FractionRing A))
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨hf, hb, hk⟩ := normalization P A F K
  obtain ⟨dF, hF⟩ := extendFrac F d
  obtain ⟨dK, hK⟩ := extendFinite K dF
  have hne : dK (algebraMap A K (algebraMap P A t)) ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply P F K, hK, hF,
      ht, map_one, map_one]
    exact one_ne_zero
  exact regular_of_finite_normalization (integralClosure A K) K dK _ hne hg

theorem mount_villamayor (R : Type*) [CommRing R] [IsDomain R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] (hdim : ringKrullDim R = 1)
    (hgen : IsDiffOpsGeneratedByDerivations R) : IsRegularRing R := by
  haveI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [hdim, Nat.cast_one])
  haveI : Ring.DimensionLEOne R := ⟨fun h hp => hp.isMaximal_of_ne_bot h⟩
  obtain ⟨s, g, hi, hf⟩ := exists_finite_inj_algHom_of_fg ℂ R
  let P := MvPolynomial (Fin s) ℂ
  letI : Algebra P R := g.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ P R := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  haveI : Module.Finite P R := hf
  haveI : Module.IsTorsionFree P R := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  cases isEmpty_or_nonempty (Fin s) with
  | inl he =>
    have hp : IsField P :=
      (MvPolynomial.isEmptyAlgEquiv ℂ (Fin s)).toMulEquiv.isField (Field.toIsField ℂ)
    have hr : IsField R := (Algebra.IsIntegral.isField_iff_isField (R := P) (S := R) hi).mp hp
    exact (zero_ne_one ((ringKrullDim_eq_zero_of_isField hr).symm.trans hdim)).elim
  | inr he =>
    obtain ⟨i⟩ := he
    exact from_polynomial_subring P R (MvPolynomial.pderiv i) (MvPolynomial.X i)
      (MvPolynomial.pderiv_X_self _) hgen
end Curve

namespace NakaiConjecture

theorem mount_villamayor_curve_theorem
    (R : Type*) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hdim : ringKrullDim R = 1)
    (hgen : IsDiffOpsGeneratedByDerivations R) :
    IsRegularRing R := by
  exact Curve.mount_villamayor R hdim hgen

end NakaiConjecture
