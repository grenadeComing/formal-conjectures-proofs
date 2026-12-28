module

public import Mathlib

/-!
# Challenge: Integrality and positivity of Zhi-Wei Sun's Type X trinomial partial sum

Statement-only module matching `FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean`
(`Arxiv.«2603.29973».integrality_two`, Conjecture 2.3 (i) of arXiv:2603.29973) at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

open Polynomial

namespace Arxiv.«2603.29973»

/-- The generalized central trinomial coefficient $T_n(b, c)$: the coefficient of $x^n$ in
$(x^2 + b \cdot x + c)^n$. -/
noncomputable def T (n : ℕ) (b c : ℤ) : ℤ :=
  ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n

end Arxiv.«2603.29973»

namespace Arxiv2603_29973

open Arxiv.«2603.29973»

/-- Part of Conjecture 2.3 (i) of Zhi-Wei Sun (arXiv:2603.29973): for every positive integer $n$,
the scaled alternating partial sum of the second Type X trinomial series is a positive integer
multiple of $2 n \binom{2n}{n}$. Canonical-identifier Comparator wrapper for
`Arxiv.«2603.29973».integrality_two`. -/
theorem integrality_two (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) =
    (2 * n * Nat.centralBinom n : ℤ) * z := by
  sorry

end Arxiv2603_29973
