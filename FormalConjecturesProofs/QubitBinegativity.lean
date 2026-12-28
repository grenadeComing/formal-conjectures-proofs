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
# Full statement for `OpenQuantumProblem18.qubit_binegativity`

Research review copy. The proof was produced with an AI agent and checked using LeanDiff.
Definitions and any reproduced target statement are adapted from
google-deepmind/formal-conjectures at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
- `FormalConjectures/OpenQuantumProblems/18.lean`
-/

@[expose] public section


open scoped Matrix ComplexOrder

namespace OpenQuantumProblem18

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^{T_2}$ on the second factor, defined by
$(A \otimes B)^{T_2} = A \otimes B^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

theorem partialTranspose_partialTranspose (X : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext i j
  simp [partialTranspose]
theorem IsHermitian.partialTranspose {X : Matrix (n × m) (n × m) ℂ} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simpa [OpenQuantumProblem18.partialTranspose] using hX.apply (i.1, j.2) (j.1, i.2)
end OpenQuantumProblem18

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

open Matrix OpenQuantumProblem18
open scoped ComplexOrder Matrix

namespace QubitProof
noncomputable section

abbrev Ix := Fin 2 × Fin 2
abbrev Mat := Matrix Ix Ix ℂ
abbrev Vec := Ix → ℂ

def pairD (u v : ℝ) : Vec := fun i =>
  if i.1 = i.2 then if i.1 = 0 then u else v else 0

def proj (x : Vec) : Mat := vecMulVec x (star x)

def weight (M : Mat) (f : Ix → ℝ) : Mat :=
  fun i j => (f i : ℂ) * M i j * (f j : ℂ)

lemma weight_psd {M : Mat} (h : M.PosSemidef) (f : Ix → ℝ) : (weight M f).PosSemidef := by
  have eq : weight M f = diagonal (fun i => (f i : ℂ)) * M * (diagonal (fun i => (f i : ℂ)))ᴴ := by
    ext i j
    simp [weight, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_def]
  rw [eq]
  exact h.mul_mul_conjTranspose_same _

def flipD (i : Ix) : Ix := if i.1 = i.2 then (1-i.1, 1-i.2) else i

def diagW (s q : ℝ) (i : Ix) : ℝ := if i.1 = i.2 then s else q
def signW (i : Ix) : ℝ := if i.1 = 0 then 1 else -1
def evenW (i : Ix) : ℝ := (diagW 1 0 i) * signW i
def oddW (i : Ix) : ℝ := (diagW 0 1 i) * signW i

def certificate (M : Mat) (s t u v : ℝ) : Mat :=
  let p := t*u*v
  let q := s-p
  let F := Mᵀ.submatrix flipD flipD
  p • weight M (diagW s q) +
  q • weight F (diagW (-s) q) +
  (s*p*q) • weight M oddW +
  (s^2*p) • weight F evenW +
  (s^2*t*(s*(u-v)^2+2*p*u*v)) • weight 1 (diagW 1 0)

lemma certificate_psd {M : Mat} (h : M.PosSemidef) {s t u v : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 < s-t*u*v) :
    (certificate M s t u v).PosSemidef := by
  have hF := h.transpose.submatrix flipD
  unfold certificate
  refine .add (.add (.add (.add ?_ ?_) ?_) ?_) ?_
  · exact (weight_psd h _).smul (by positivity)
  · exact (weight_psd hF _).smul (by positivity)
  · exact (weight_psd h _).smul (by positivity)
  · exact (weight_psd hF _).smul (by positivity)
  · exact (weight_psd PosSemidef.one _).smul (by positivity)

set_option maxHeartbeats 4000000 in
lemma certificate_eq {M : Mat} {s t u v : ℝ}
    (huv : u + v = 1)
    (ha : M (0,0) (0,0) = ↑s - ↑t * ↑u)
    (hb : M (1,1) (1,1) = ↑s - ↑t * ↑v)
    (hc : M (0,1) (1,0) = -(s : ℂ))
    (hd : M (1,0) (0,1) = -(s : ℂ))
    (he : M (0,0) (0,1) = -M (0,1) (1,1))
    (hf : M (0,0) (1,0) = -M (1,0) (1,1))
    (hg : M (0,1) (0,0) = -M (1,1) (0,1))
    (hh : M (1,0) (0,0) = -M (1,1) (1,0)) :
    certificate M s t u v =
      (s^2*(s-t*u*v)) • (M + (2*t) • partialTranspose (proj (pairD u v))) := by
  have hv : v = 1-u := by linarith
  subst v
  have two (a : Fin 2) : a = 0 ∨ a = 1 := by omega
  ext ⟨i,j⟩ ⟨k,l⟩
  rcases two i with rfl|rfl <;>
    rcases two j with rfl|rfl <;>
    rcases two k with rfl|rfl <;>
    rcases two l with rfl|rfl <;>
    norm_num [certificate, weight, diagW, evenW, oddW, signW, flipD, pairD, proj, vecMulVec_apply,
      partialTranspose, Matrix.one_apply, Complex.real_smul, Pi.star_def,
      ha,hb,hc,hd,he,hf,hg,hh] <;> ring

lemma filtered {M : Mat} (h : M.PosSemidef) {t u v : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (heig : partialTranspose M *ᵥ pairD 1 1 = (-t) • pairD u v) :
    (M + (2*t) • partialTranspose (proj (pairD u v))).PosSemidef := by
  have h0 := congrFun heig (0,0)
  have h1 := congrFun heig (0,1)
  have h2 := congrFun heig (1,0)
  have h3 := congrFun heig (1,1)
  norm_num [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    partialTranspose, pairD, Complex.real_smul] at h0 h1 h2 h3
  let s := (M (0,0) (0,0)).re + t*u
  have ha : M (0,0) (0,0) = ↑s - ↑t * ↑u := by
    have hz := (Complex.nonneg_iff.mp (h.diag_nonneg (i := (0,0)))).2
    apply Complex.ext <;> simp [s, ← hz]
  have hc : M (0,1) (1,0) = -(s : ℂ) := by
    linear_combination h0 - ha
  have hd : M (1,0) (0,1) = -(s : ℂ) := by
    rw [← h.1.apply (1,0) (0,1), hc]
    simp
  have hb : M (1,1) (1,1) = ↑s - ↑t * ↑v := by
    linear_combination h3 - hd
  have he := eq_neg_of_add_eq_zero_left h1
  have hh := eq_neg_of_add_eq_zero_left h2
  have hf : M (0,0) (1,0) = -M (1,0) (1,1) := by
    rw [← h.1.apply (0,0) (1,0), hh, star_neg, h.1.apply]
  have hg : M (0,1) (0,0) = -M (1,1) (0,1) := by
    rw [← h.1.apply (0,1) (0,0), he, star_neg, h.1.apply]
  have hsa : 0 ≤ s - t*u := by
    have ha' := (Complex.nonneg_iff.mp (h.diag_nonneg (i := (0,0)))).1
    rw [ha] at ha'
    simpa using ha'
  have hsb : 0 ≤ s - t*v := by
    have hb' := (Complex.nonneg_iff.mp (h.diag_nonneg (i := (1,1)))).1
    rw [hb] at hb'
    simpa using hb'
  have hs : 0 < s := by nlinarith [congrArg (t * ·) huv]
  have hq : 0 < s - t*u*v := by
    have hmax : u*v ≤ 1/4 := by nlinarith [sq_nonneg (u-v), congrArg (· ^ 2) huv]
    nlinarith [congrArg (t * ·) huv, mul_le_mul_of_nonneg_left hmax ht.le]
  have hp := certificate_psd h hs ht hu hv hq
  rw [certificate_eq huv ha hb hc hd he hf hg hh] at hp
  have hpos : 0 < s^2*(s-t*u*v) := by positivity
  simpa only [inv_smul_smul₀ hpos.ne'] using hp.smul (inv_pos.mpr hpos).le

end
end QubitProof

open Matrix OpenQuantumProblem18
open scoped ComplexOrder Matrix

namespace QubitProof
noncomputable section

abbrev Small := Matrix (Fin 2) (Fin 2) ℂ
def reshape (x : Vec) : Small := fun i j => x (i,j)

lemma singular_prod {x : Vec} (h : (reshape x).det = 0) :
    ∃ a b : Fin 2 → ℂ, ∀ i j, x (i,j) = a i * b j := by
  by_cases hz : x = 0
  · exact ⟨0,0, by simp [hz]⟩
  obtain ⟨⟨k,l⟩, hn⟩ := Function.ne_iff.mp hz
  change x (k,l) ≠ 0 at hn
  refine ⟨fun i => x (i,l), fun j => x (k,j) / x (k,l), ?_⟩
  intro i j
  rw [← mul_div_assoc, eq_div_iff hn]
  rw [det_fin_two] at h
  unfold reshape at h
  have two (a : Fin 2) : a = 0 ∨ a = 1 := by omega
  rcases two i with rfl|rfl <;>
    rcases two j with rfl|rfl <;>
    rcases two k with rfl|rfl <;>
    rcases two l with rfl|rfl <;>
    first | ring1 | linear_combination h | linear_combination -h

lemma singular_nonneg {M : Mat} (h : M.PosSemidef) {x : Vec} (hx : (reshape x).det = 0) :
    0 ≤ star x ⬝ᵥ (partialTranspose M *ᵥ x) := by
  obtain ⟨a,b,hx⟩ := singular_prod hx
  let y : Vec := fun i => a i.1 * star (b i.2)
  suffices star x ⬝ᵥ (partialTranspose M *ᵥ x) = star y ⬝ᵥ (M *ᵥ y) by
    rw [this]
    exact h.dotProduct_mulVec_nonneg _
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply, hx, y, star_mul,
    star_star, partialTranspose, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma singular_combination (x y : Vec) (hy : (reshape y).det ≠ 0) :
    ∃ z : ℂ, (reshape (x + z • y)).det = 0 := by
  let b := x (0,0)*y (1,1) + y (0,0)*x (1,1) - x (0,1)*y (1,0) - y (0,1)*x (1,0)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (discrim (reshape y).det b (reshape x).det) (by decide : 0 < 2)
  rw [sq] at hw
  let z := (-b+w)/(2*(reshape y).det)
  have he := (quadratic_eq_zero_iff hy hw.symm z).mpr (Or.inl rfl)
  refine ⟨z, ?_⟩
  simp only [det_fin_two, reshape, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b] at he ⊢
  linear_combination he

abbrev ev {A : Mat} (h : A.IsHermitian) (i : Ix) : Vec := ⇑(h.eigenvectorBasis i)

lemma ev_inner {A : Mat} (h : A.IsHermitian) (i j : Ix) :
    star (ev h i) ⬝ᵥ (ev h j) = if i = j then 1 else 0 := by
  rw [dotProduct_comm]
  exact (EuclideanSpace.inner_eq_star_dotProduct (h.eigenvectorBasis i) (h.eigenvectorBasis j)).symm.trans
    (orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal i j)

lemma nonsingular_neg {M : Mat} (hm : M.PosSemidef) (h : (partialTranspose M).IsHermitian)
    {i : Ix} (hi : h.eigenvalues i < 0) : (reshape (ev h i)).det ≠ 0 := by
  intro hd
  have hn := (Complex.nonneg_iff.mp (singular_nonneg hm hd)).1
  rw [show partialTranspose M *ᵥ ev h i = h.eigenvalues i • ev h i from
    h.mulVec_eigenvectorBasis i, dotProduct_smul, ev_inner] at hn
  simp [Complex.real_smul] at hn
  exact hi.not_ge hn

lemma unique_neg {M : Mat} (hm : M.PosSemidef) (h : (partialTranspose M).IsHermitian)
    {i j : Ix} (hi : h.eigenvalues i < 0) (hj : h.eigenvalues j < 0) : i = j := by
  by_contra hij
  obtain ⟨z,hz⟩ := singular_combination (ev h i) (ev h j) (nonsingular_neg hm h hj)
  have hn := (Complex.nonneg_iff.mp (singular_nonneg hm hz)).1
  have he (k : Ix) : partialTranspose M *ᵥ ev h k = h.eigenvalues k • ev h k :=
    h.mulVec_eigenvectorBasis k
  simp only [mulVec_add, mulVec_smul, he, star_add, star_smul, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, ev_inner, ite_eq_right hij, ite_eq_right (Ne.symm hij), ite_true,
    mul_zero, add_zero, zero_add, Complex.real_smul, smul_eq_mul, mul_one] at hn
  have heq (r : ℝ) : z * ((r : ℂ) * star z) = ↑(Complex.normSq z) * (r : ℂ) := by
    rw [← Complex.mul_conj]
    simp only [Complex.star_def]
    ring
  rw [heq] at hn
  simp at hn
  nlinarith [Complex.normSq_nonneg z]

end
end QubitProof

open Matrix OpenQuantumProblem18
open scoped ComplexOrder Matrix

namespace QubitProof
noncomputable section

lemma spectral_step {M : Mat} (hm : M.PosSemidef) :
    cfc (fun x : ℝ => |x|) (partialTranspose M) = partialTranspose M ∨
    ∃ (t : ℝ) (x : Vec), 0 < t ∧ star x ⬝ᵥ x = 1 ∧ (reshape x).det ≠ 0 ∧
      partialTranspose M *ᵥ x = (-t) • x ∧
      cfc (fun r : ℝ => |r|) (partialTranspose M) = partialTranspose M + (2*t) • proj x := by
  have h := OpenQuantumProblem18.IsHermitian.partialTranspose hm.1
  by_cases hneg : ∃ i, h.eigenvalues i < 0
  · right
    obtain ⟨i,hi⟩ := hneg
    refine ⟨-h.eigenvalues i, ev h i, neg_pos.mpr hi, by rw [ev_inner]; simp,
      nonsingular_neg hm h hi, ?_, ?_⟩
    · rw [neg_neg]
      exact h.mulVec_eigenvectorBasis i
    let d : Ix → ℂ := fun j => if j = i then ↑(2 * -h.eigenvalues i) else 0
    have heq : (RCLike.ofReal ∘ (fun r : ℝ => |r|) ∘ h.eigenvalues : Ix → ℂ) =
        (fun j => (RCLike.ofReal ∘ h.eigenvalues) j + d j) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [d, abs_of_neg hi]
        <;> ring
      · have hj' : 0 ≤ h.eigenvalues j := le_of_not_gt fun hj' => hj (unique_neg hm h hj' hi)
        simp [d, hj, abs_of_nonneg hj']
    rw [h.cfc_eq, Matrix.IsHermitian.cfc, heq, ← diagonal_add (RCLike.ofReal ∘ h.eigenvalues) d, map_add, ← h.spectral_theorem]
    congr 1
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [mul_diagonal, conjTranspose_apply, d, ite_true, Matrix.IsHermitian.eigenvectorUnitary_apply,
        Matrix.smul_apply, Complex.real_smul, proj, vecMulVec_apply, ev, Pi.star_apply]
      ring
    · intro j _ hj
      simp [mul_diagonal, d, hj]
    · simp
  · left
    push Not at hneg
    have heq : (RCLike.ofReal ∘ (fun r : ℝ => |r|) ∘ h.eigenvalues : Ix → ℂ) =
        RCLike.ofReal ∘ h.eigenvalues := by
      funext j
      simp [abs_of_nonneg (hneg j)]
    rw [h.cfc_eq, Matrix.IsHermitian.cfc, heq, ← h.spectral_theorem]

end
end QubitProof

open Matrix OpenQuantumProblem18
open scoped ComplexOrder Matrix

namespace QubitProof
noncomputable section

lemma pt_add_smul (M N : Mat) (t : ℝ) :
    partialTranspose (M + t • N) = partialTranspose M + t • partialTranspose N := by
  ext i j
  rfl

lemma reduction {M : Mat} (hm : M.PosSemidef)
    (step : ∀ (t : ℝ) (x : Vec), 0 < t → star x ⬝ᵥ x = 1 → (reshape x).det ≠ 0 →
      partialTranspose M *ᵥ x = (-t) • x →
      (M + (2*t) • partialTranspose (proj x)).PosSemidef) :
    (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose M))).PosSemidef := by
  rcases spectral_step hm with h | ⟨t, x, ht, hx, hd, he, h⟩
  · rw [h, partialTranspose_partialTranspose]
    exact hm
  · rw [h, pt_add_smul, partialTranspose_partialTranspose]
    exact step t x ht hx hd he

end
end QubitProof

open Matrix OpenQuantumProblem18
open scoped ComplexOrder Matrix Kronecker

namespace QubitProof
noncomputable section

def dual (A Y : Small) : Mat := A ⊗ₖ Yᴴᵀ

lemma pt_local (A Y : Small) (M : Mat) :
    partialTranspose ((A ⊗ₖ Y) * M * (A ⊗ₖ Y)ᴴ) =
      dual A Y * partialTranspose M * (dual A Y)ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [dual, partialTranspose, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul,
    conjTranspose_apply, kronecker_apply, transpose_apply, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma pt_proj_local (A Y : Small) (x : Vec) :
    (A ⊗ₖ Y) * partialTranspose (proj x) * (A ⊗ₖ Y)ᴴ =
      partialTranspose (proj (dual A Y *ᵥ x)) := by
  have h := pt_local A Y (partialTranspose (proj x))
  rw [partialTranspose_partialTranspose, proj, mul_vecMulVec, vecMulVec_mul, ← star_mulVec] at h
  exact congrArg partialTranspose h

lemma undo_local (B M : Mat) (hb : B.det ≠ 0)
    (h : (B * M * Bᴴ).PosSemidef) : M.PosSemidef := by
  have h' := h.mul_mul_conjTranspose_same B⁻¹
  have he := B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hb)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, he, Matrix.conjTranspose_one, Matrix.mul_one] at h'

lemma reshape_inj : Function.Injective reshape := by
  intro x y h
  funext ⟨i,j⟩
  exact congrArg (fun M : Small => M i j) h

lemma reshape_kron (A Y : Small) (x : Vec) :
    reshape ((A ⊗ₖ Y) *ᵥ x) = A * reshape x * Yᵀ := by
  ext i j
  simp only [reshape, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    kronecker_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma reshape_pair (a : Fin 2 → ℝ) :
    reshape (pairD (a 0) (a 1)) = diagonal (RCLike.ofReal ∘ a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairD, reshape, diagonal]

lemma reshape_one : reshape (pairD 1 1) = 1 := by
  ext i j
  simp [reshape, pairD, Matrix.one_apply]

lemma transform_pair (A : Small) (x : Vec) (hA : Aᴴ * A = 1) :
    (dual A (A * reshape x))ᴴ *ᵥ pairD 1 1 = x := by
  apply reshape_inj
  unfold dual
  rw [conjTranspose_kronecker, reshape_kron, reshape_one, Matrix.mul_one,
    Matrix.conjTranspose_transpose, ← Matrix.transpose_conjTranspose, transpose_transpose, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, hA, Matrix.one_mul]

lemma transform_eigen (A : Small) (x : Vec) (a : Fin 2 → ℝ)
    (hA : A * (reshape x * (reshape x)ᴴ) * Aᴴ = diagonal (RCLike.ofReal ∘ a)) :
    dual A (A * reshape x) *ᵥ x = pairD (a 0) (a 1) := by
  apply reshape_inj
  unfold dual
  rw [reshape_kron, transpose_transpose, conjTranspose_mul, reshape_pair,
    ← Matrix.mul_assoc, Matrix.mul_assoc A, hA]

end
end QubitProof

open Matrix OpenQuantumProblem18
open scoped ComplexOrder Matrix Kronecker

namespace QubitProof
noncomputable section

lemma trace_reshape (x : Vec) :
    (reshape x * (reshape x)ᴴ).trace = star x ⬝ᵥ x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, reshape,
    dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  simp only [mul_comm]

lemma diag_small (X : Small) (h : (X * Xᴴ).trace = 1) :
    ∃ (A : Small) (a : Fin 2 → ℝ), Aᴴ * A = 1 ∧ (∀ i, 0 ≤ a i) ∧ a 0 + a 1 = 1 ∧
      A * (X * Xᴴ) * Aᴴ = diagonal (RCLike.ofReal ∘ a) := by
  have hp := posSemidef_self_mul_conjTranspose X
  let H := hp.isHermitian
  let U : Small := H.eigenvectorUnitary
  refine ⟨Uᴴ, H.eigenvalues, ?_, hp.eigenvalues_nonneg, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose]
    exact H.eigenvectorUnitary.property.2
  · have ht := H.trace_eq_sum_eigenvalues
    rw [h, Fin.sum_univ_two] at ht
    simpa using congrArg Complex.re ht.symm
  · rw [conjTranspose_conjTranspose]
    have ht := H.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at ht
    exact ht

lemma filter_exists (x : Vec) (hx : star x ⬝ᵥ x = 1) (hd : (reshape x).det ≠ 0) :
    ∃ (A Y : Small) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ (A ⊗ₖ Y).det ≠ 0 ∧
      (dual A Y)ᴴ *ᵥ pairD 1 1 = x ∧ dual A Y *ᵥ x = pairD u v := by
  obtain ⟨A, a, hA, ha, hs, he⟩ := diag_small (reshape x) ((trace_reshape x).trans hx)
  refine ⟨A, A * reshape x, a 0, a 1, ha 0, ha 1, hs, ?_,
    transform_pair A x hA, transform_eigen A x a he⟩
  have hda := Matrix.det_ne_zero_of_left_inverse hA
  rw [det_kronecker, det_mul]
  exact mul_ne_zero (pow_ne_zero _ hda) (pow_ne_zero _ (mul_ne_zero hda hd))

end
end QubitProof

open Matrix OpenQuantumProblem18
open scoped ComplexOrder Matrix Kronecker

namespace QubitProof
noncomputable section

lemma correction {M : Mat} (hm : M.PosSemidef) (t : ℝ) (x : Vec)
    (ht : 0 < t) (hx : star x ⬝ᵥ x = 1) (hd : (reshape x).det ≠ 0)
    (he : partialTranspose M *ᵥ x = (-t) • x) :
    (M + (2*t) • partialTranspose (proj x)).PosSemidef := by
  obtain ⟨A, Y, u, v, hu, hv, huv, hdet, hleft, hright⟩ := filter_exists x hx hd
  have hM := hm.mul_mul_conjTranspose_same (A ⊗ₖ Y)
  have hpair : partialTranspose ((A ⊗ₖ Y) * M * (A ⊗ₖ Y)ᴴ) *ᵥ pairD 1 1 =
      (-t) • pairD u v := by
    rw [pt_local, ← Matrix.mulVec_mulVec, hleft, ← Matrix.mulVec_mulVec,
      he, Matrix.mulVec_smul, hright]
  apply undo_local (A ⊗ₖ Y) _ hdet
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, pt_proj_local, hright]
  exact filtered hM ht hu hv huv hpair

end
end QubitProof

open Matrix OpenQuantumProblem18
open scoped Matrix ComplexOrder

theorem qubit_binegativity_proved :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  intro σ hσ
  exact QubitProof.reduction hσ.1 (QubitProof.correction hσ.1)

namespace OpenQuantumProblem18

theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  exact qubit_binegativity_proved 

end OpenQuantumProblem18
