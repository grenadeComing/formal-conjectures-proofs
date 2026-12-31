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
# Counterexample to MathOverflow 430710, formal-conjectures PR 13278

Use P = Q = Gaussian(16,2), R = Gaussian(4,2), S = Gaussian(5,1).
The quotient polynomials have coefficients 0 and 1 respectively in degree three.
-/

@[expose] public section

namespace Mathoverflow430710
open Polynomial
noncomputable section

private def bracket (n : ℕ) := ∑ j ∈ Finset.range n, (X : ℚ[X]) ^ j
private def fac (n : ℕ) := ∏ i ∈ Finset.Icc 1 n, bracket i
private def G (n k : ℕ) := fac n / (fac k * fac (n - k))

private lemma step (n : ℕ) : fac (n+1) = fac n * bracket (n+1) :=
  Finset.prod_Icc_succ_top (Nat.succ_pos _) _

private lemma nz (n : ℕ) : fac n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi he
  have h := congrArg (Polynomial.eval (1 : ℚ)) he
  have := (Finset.mem_Icc.mp hi).1
  simp [bracket, eval_finsetSum] at h
  omega

private def W : ℚ[X] := (1 + X^4) * (1 + X^8)
private def R : ℚ[X] := (1 + X^2) * (1 + X + X^2)
private def S : ℚ[X] := 1 + X + X^2 + X^3 + X^4
private def U : ℚ[X] := (1 + X^2) * W * (1 + X^5 + X^10)
private def V : ℚ[X] := W * (1 + X^3 + X^6 + X^9 + X^12)

private lemma f1 : fac 1 = 1 := by simp [fac, bracket]
private lemma f2 : fac 2 = 1 + X := by
  rw [step 1, f1]
  simp [bracket, Finset.sum_range_succ]

private lemma g4 : G 4 2 = R := by
  apply Eq.symm
  apply EuclideanDomain.eq_div_of_mul_eq_left (mul_ne_zero (nz 2) (nz (4-2)))
  change R * (fac 2 * fac 2) = fac 4
  rw [step 3, step 2, f2]
  simp [R, bracket, Finset.sum_range_succ]
  ring

private lemma g5 : G 5 1 = S := by
  apply Eq.symm
  apply EuclideanDomain.eq_div_of_mul_eq_left (mul_ne_zero (nz 1) (nz (5-1)))
  change S * (fac 1 * fac 4) = fac 5
  rw [step 4, f1]
  simp [S, bracket, Finset.sum_range_succ]
  ring

set_option maxHeartbeats 1800000 in
private lemma g16 : G 16 2 = (1 + X^2) * W * bracket 15 := by
  apply Eq.symm
  apply EuclideanDomain.eq_div_of_mul_eq_left (mul_ne_zero (nz 2) (nz (16-2)))
  have b16 : bracket 16 = (1 + X) * (1 + X^2) * W := by
    simp [bracket, W, Finset.sum_range_succ]
    ring
  change (1 + X^2) * W * bracket 15 * (fac 2 * fac 14) = fac 16
  rw [step 15, step 14, f2, b16]
  ring

set_option maxHeartbeats 1800000 in
private lemma exactU : G 16 2 = S * U := by
  have b15 : bracket 15 = S * (1 + X^5 + X^10) := by
    simp [bracket, S, Finset.sum_range_succ]
    ring
  rw [g16, b15]
  unfold U
  ring

set_option maxHeartbeats 1800000 in
private lemma exactV : G 16 2 = R * V := by
  have b15 : bracket 15 = (1 + X + X^2) * (1 + X^3 + X^6 + X^9 + X^12) := by
    simp [bracket, Finset.sum_range_succ]
    ring
  rw [g16, b15]
  unfold R V
  ring

private lemma ge (i : ℕ) : S.coeff i ≤ R.coeff i := by
  rw [show R = S + X^2 by unfold R S; ring, coeff_add, coeff_X_pow]
  split <;> norm_num

private lemma degrees (p : ℚ[X]) : (p * R).natDegree = (p * S).natDegree := by
  have h1 : R.natDegree = 4 := by unfold R; compute_degree!
  have h2 : S.natDegree = 4 := by unfold S; compute_degree!
  by_cases h : p = 0
  · simp [h]
  have hr : R ≠ 0 := by intro e; simp [e] at h1
  have hs : S ≠ 0 := by intro e; simp [e] at h2
  rw [natDegree_mul h hr, natDegree_mul h hs, h1, h2]

private lemma coeff3U : U.coeff 3 = 0 := by
  unfold U W
  ring_nf
  norm_num [coeff_add, coeff_X_pow, coeff_one]

private lemma coeff3V : V.coeff 3 = 1 := by
  unfold V W
  ring_nf
  norm_num [coeff_add, coeff_X_pow, coeff_one]

theorem not_quotient_difference : ¬ (
    ∀ A B a b D E d e : ℕ, B ≤ A → b ≤ a → E ≤ D → e ≤ d →
      let fac := fun n : ℕ ↦ ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range i, (X : ℚ[X]) ^ j
      let gaussian := fun n k : ℕ ↦ fac n / (fac k * fac (n - k))
      let P := gaussian A B
      let Q := gaussian a b
      let R := gaussian D E
      let S := gaussian d e
      (∀ i, Q.coeff i ≤ P.coeff i) → (∀ i, S.coeff i ≤ R.coeff i) →
      (P * R).natDegree = (Q * S).natDegree →
      ∀ U V : ℚ[X], P = S * U → Q = R * V → ∀ i, V.coeff i ≤ U.coeff i) := by
  intro h
  specialize h 16 2 16 2 4 2 5 1 (by decide) (by decide) (by decide) (by decide)
  change (∀ i, (G 16 2).coeff i ≤ (G 16 2).coeff i) →
    (∀ i, (G 5 1).coeff i ≤ (G 4 2).coeff i) →
    (G 16 2 * G 4 2).natDegree = (G 16 2 * G 5 1).natDegree →
    ∀ u v, G 16 2 = G 5 1 * u → G 16 2 = G 4 2 * v → ∀ i, v.coeff i ≤ u.coeff i at h
  rw [g4, g5] at h
  have hf := h (fun _ => le_rfl) ge (degrees _) U V exactU exactV 3
  rw [coeff3U, coeff3V] at hf
  norm_num at hf

#print axioms not_quotient_difference
end
end Mathoverflow430710
