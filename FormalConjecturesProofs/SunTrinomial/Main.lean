module

public import FormalConjecturesProofs.SunTrinomial.Conj2_2_i
public import FormalConjecturesProofs.SunTrinomial.Conj2_3_i
public import FormalConjecturesProofs.SunTrinomial.Conj2_4_i
public import FormalConjecturesProofs.SunTrinomial.Conj2_11_i
public import FormalConjecturesProofs.SunTrinomial.Conj2_12_i

/-!
# Five Type-X Integrality & Parity Conjectures from Zhi-Wei Sun (`arXiv:2603.29973v3`)

This top-level file re-exports all five formalized theorems from Section 2 of
Zhi-Wei Sun, *Various conjectural series identities*, `arXiv:2603.29973v3`,
together with verbatim wrappers matching `Arxiv.«2603.29973».integrality_one` and
`Arxiv.«2603.29973».integrality_two` in `google-deepmind/formal-conjectures`,
and prints the exact axioms each proof depends on.

All five statements are stated directly in terms of `Arxiv.«2603.29973».T`
(defined in `FormalConjecturesProofs/SunTrinomial/Defs.lean`) and standard Mathlib definitions
(`Nat.centralBinom`, `Nat.choose`, `Finset.range`, `Odd`).
-/

@[expose] public section

open Arxiv.«2603.29973»

namespace SunTrinomialProofs

/-- **Conjecture 2.2(i)** (`arXiv:2603.29973v3`):
For every integer `n > 1`,
`(1 / (n * C(2n, n))) * ∑_{k=0}^{n-1} (24k + 5) * 76^(2(n-1-k)) * C(2k, k) * T_k(1, -12) * T_{2k}(8, -3)`
is a positive integer, and is odd if and only if `n = 2^a + 1` for some `a : ℕ`. -/
theorem conjecture_2_2_i (n : ℕ) (hn : 1 < n) :
    ∃ z : ℤ, 0 < z ∧
      (∑ k ∈ Finset.range n, (24 * k + 5 : ℤ) * 76 ^ (2 * (n - 1 - k)) *
        ((Nat.centralBinom k : ℤ) * T k 1 (-12) * T (2 * k) 8 (-3))) =
      (n * Nat.centralBinom n : ℤ) * z ∧
      (Odd z ↔ ∃ a : ℕ, n = 2 ^ a + 1) :=
  SunTrinomialProofs.Conj2_2_i.sun_two_two_i n hn

/-- **Conjecture 2.3(i)** (`arXiv:2603.29973v3`):
For every integer `n > 0`,
`(1 / (2n * C(2n, n))) * ∑_{k=0}^{n-1} (-1)^k (585k + 136) * 85^(2(n-1-k)) * C(2k, k) * T_k(8, -9) * T_{2k}(7, -9)`
is a positive integer, and is odd if and only if `n = 2^a` for some `a > 0`. -/
theorem conjecture_2_3_i (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, 0 < z ∧
      (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
        ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9))) =
      (2 * n * Nat.centralBinom n : ℤ) * z ∧
      (Odd z ↔ ∃ a : ℕ, 0 < a ∧ n = 2 ^ a) :=
  SunTrinomialProofs.Conj2_3_i.Trin.sun_parity_proved n hn

/-- **Conjecture 2.4(i)** (`arXiv:2603.29973v3`):
For every integer `n > 0`,
`(3 / (n * C(2n-1, n-1))) * ∑_{k=0}^{n-1} (-1)^k (16k + 3) * 202^(2(n-1-k)) * C(2k, k) * T_k(19, -20) * T_{2k}(9, -5)`
is always a positive odd integer. -/
theorem conjecture_2_4_i (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, 0 < z ∧
      (3 : ℤ) * (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (16 * k + 3 : ℤ) * 202 ^ (2 * (n - 1 - k)) *
        ((Nat.centralBinom k : ℤ) * T k 19 (-20) * T (2 * k) 9 (-5))) =
      (n * Nat.choose (2 * n - 1) (n - 1) : ℤ) * z ∧
      Odd z :=
  SunTrinomialProofs.Conj2_4_i.sun24_proved n hn

/-- **Conjecture 2.11(i)** (`arXiv:2603.29973v3`):
For every integer `n > 1`,
`(1 / (3n * C(2n-1, n-1))) * ∑_{k=0}^{n-1} (76k + 35) * 2700^(n-1-k) * C(2k, k) * T_k(31, -32) * T_{2k}(7, 1)`
is always an odd integer. -/
theorem conjecture_2_11_i (n : ℕ) (hn : 1 < n) :
    ∃ z : ℤ,
      (∑ k ∈ Finset.range n, (76 * k + 35 : ℤ) * 2700 ^ (n - 1 - k) *
        ((Nat.centralBinom k : ℤ) * T k 31 (-32) * T (2 * k) 7 1)) =
      (3 * n * Nat.choose (2 * n - 1) (n - 1) : ℤ) * z ∧
      Odd z :=
  SunTrinomialProofs.Conj2_11_i.Eleven.sun211_proved n hn

/-- **Conjecture 2.12(i)** (`arXiv:2603.29973v3`):
For every integer `n > 0`,
`(1 / (n * C(2n-1, n-1))) * ∑_{k=0}^{n-1} (96k + 25) * 22^(2(n-1-k)) * C(2k, k) * T_k(37, 36) * T_{2k}(5, 9)`
is always an odd integer. -/
theorem conjecture_2_12_i (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ,
      (∑ k ∈ Finset.range n, (96 * k + 25 : ℤ) * 22 ^ (2 * (n - 1 - k)) *
        ((Nat.centralBinom k : ℤ) * T k 37 36 * T (2 * k) 5 9)) =
      (n * Nat.choose (2 * n - 1) (n - 1) : ℤ) * z ∧
      Odd z :=
  SunTrinomialProofs.Conj2_12_i.sun212_proved n hn

end SunTrinomialProofs

namespace Arxiv.«2603.29973»

/-- Verbatim statement matching `FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean`
(`integrality_one`, part of Conjecture 2.2(i)). -/
theorem integrality_one (n : ℕ) (hn : 1 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (24 * k + 5 : ℤ) * 76 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 1 (-12) * T (2 * k) 8 (-3)) =
    (n * Nat.centralBinom n : ℤ) * z := by
  obtain ⟨z, hz, heq, _⟩ := SunTrinomialProofs.conjecture_2_2_i n hn
  exact ⟨z, hz, heq⟩

/-- Verbatim statement matching `FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean`
(`integrality_two`, part of Conjecture 2.3(i)). -/
theorem integrality_two (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) =
    (2 * n * Nat.centralBinom n : ℤ) * z := by
  obtain ⟨z, hz, heq, _⟩ := SunTrinomialProofs.conjecture_2_3_i n hn
  exact ⟨z, hz, heq⟩

end Arxiv.«2603.29973»

#print axioms SunTrinomialProofs.conjecture_2_2_i
#print axioms SunTrinomialProofs.conjecture_2_3_i
#print axioms SunTrinomialProofs.conjecture_2_4_i
#print axioms SunTrinomialProofs.conjecture_2_11_i
#print axioms SunTrinomialProofs.conjecture_2_12_i
#print axioms Arxiv.«2603.29973».integrality_one
#print axioms Arxiv.«2603.29973».integrality_two
