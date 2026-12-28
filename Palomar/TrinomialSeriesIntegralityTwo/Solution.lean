module

public import FormalConjecturesProofs.TrinomialSeriesIntegralityTwo

/-!
# Proved Solution: Integrality and positivity of Zhi-Wei Sun's Type X trinomial partial sum

Re-exports `Arxiv.«2603.29973».integrality_two` under the canonical Comparator identifier
`Arxiv2603_29973.integrality_two`.
-/

@[expose] public section

namespace Arxiv2603_29973

open Arxiv.«2603.29973»

theorem integrality_two (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) =
    (2 * n * Nat.centralBinom n : ℤ) * z :=
  Arxiv.«2603.29973».integrality_two n hn

end Arxiv2603_29973
