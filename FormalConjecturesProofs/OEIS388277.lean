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
# Counterexample to the multiples-of-three conjecture in OEIS A388277

The definition A matches FormalConjectures/OEIS/388277.lean, PR 13248.
Source https://oeis.org/A388277
We evaluate both divisor functions multiplicatively on prime powers.
This avoids enumerating 49,545,216 divisors. All computations are kernel checked.
-/

@[expose] public section

namespace OeisA388277

/-- Cancel the greatest common divisor to compute the numerator of the reduced fraction. -/
def A (k : ℕ) : Prop :=
  k % 2 = 1 ∧
    let s := (2 * k).divisors.sum id
    s / s.gcd (2 * k) ≤ (2 * k).divisors.card

open ArithmeticFunction

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomSum p e + p ^ (e + 1)

private theorem geomSum_eq (p e : ℕ) :
    geomSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [geomSum, ih, Finset.sum_range_succ _ (e + 1)]

private def divisorData (n s t : ℕ) : Prop :=
  sigma 1 n = s ∧ sigma 0 n = t

private theorem divisorData_mul (p e : ℕ) {n s t : ℕ} (hp : Nat.Prime p)
    (hc : (p ^ e).gcd n = 1) (h : divisorData n s t) :
    divisorData (p ^ e * n) (geomSum p e * s) ((e + 1) * t) := by
  unfold divisorData
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_one_apply_prime_pow hp, sigma_zero_apply_prime_pow hp,
      geomSum_eq, h.1, h.2]
  exact ⟨rfl, rfl⟩

private theorem mem_of_data {k s t : ℕ} (hd : divisorData (2 * k) s t)
    (hodd : k % 2 = 1) (hle : s / s.gcd (2 * k) ≤ t) : A k := by
  refine ⟨hodd, ?_⟩
  change (∑ d ∈ (2 * k).divisors, d) /
    Nat.gcd (∑ d ∈ (2 * k).divisors, d) (2 * k) ≤ (2 * k).divisors.card
  rw [← sigma_one_apply, ← sigma_zero_apply, hd.1, hd.2]
  exact hle

private theorem witness_data :
    divisorData (2 * 44571806950127812955280323324376651719811996869796875)
      282362972414305588852665024626662099207464026112000000 49545216 := by
  have h0 : divisorData 1 1 1 :=
    ⟨isMultiplicative_sigma.map_one, isMultiplicative_sigma.map_one⟩
  have h1 := divisorData_mul 19531 1 (by norm_num) rfl h0
  have h2 := divisorData_mul 1201 1 (by norm_num) rfl h1
  have h3 := divisorData_mul 601 1 (by norm_num) rfl h2
  have h4 := divisorData_mul 307 1 (by norm_num) rfl h3
  have h5 := divisorData_mul 257 1 (by norm_num) rfl h4
  have h6 := divisorData_mul 181 1 (by norm_num) rfl h5
  have h7 := divisorData_mul 137 2 (by norm_num) rfl h6
  have h8 := divisorData_mul 73 1 (by norm_num) rfl h7
  have h9 := divisorData_mul 43 3 (by norm_num) rfl h8
  have h10 := divisorData_mul 37 3 (by norm_num) rfl h9
  have h11 := divisorData_mul 19 3 (by norm_num) rfl h10
  have h12 := divisorData_mul 17 2 (by norm_num) rfl h11
  have h13 := divisorData_mul 13 1 (by norm_num) rfl h12
  have h14 := divisorData_mul 11 2 (by norm_num) rfl h13
  have h15 := divisorData_mul 7 7 (by norm_num) rfl h14
  have h16 := divisorData_mul 5 6 (by norm_num) rfl h15
  have h17 := divisorData_mul 2 1 (by norm_num) rfl h16
  exact h17

theorem witness_numbers :
    let k := 44571806950127812955280323324376651719811996869796875
    let n := 2 * k
    let s := n.divisors.sum id
    k % 2 = 1 ∧ k % 3 = 2 ∧ s / s.gcd n = 37748736 ∧
    n / s.gcd n = 11917493 ∧ n.divisors.card = 49545216 := by
  let n := 2 * 44571806950127812955280323324376651719811996869796875
  have hs : n.divisors.sum id = 282362972414305588852665024626662099207464026112000000 := by
    simpa [sigma_one_apply] using witness_data.1
  have ht : n.divisors.card = 49545216 := by
    simpa [sigma_zero_apply] using witness_data.2
  dsimp only
  rw [hs, ht]
  decide +kernel

theorem witness_mem : A 44571806950127812955280323324376651719811996869796875 := by
  exact mem_of_data witness_data (by decide +kernel) (by decide +kernel)

theorem not_three_dvd : ¬ (∀ k : ℕ, A k → 3 ∣ k) := by
  intro h
  exact (by decide +kernel : ¬ 3 ∣ 44571806950127812955280323324376651719811996869796875) (h _ witness_mem)

#print axioms not_three_dvd
#print axioms witness_mem
#print axioms witness_numbers

end OeisA388277
