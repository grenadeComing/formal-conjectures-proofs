module

public import FormalConjecturesProofs.TensorRankEqCritical
public import FormalConjecturesProofs.TensorRankMaxTwo

/-!
# Proved Solution: Critical Generic Rank and 2 × m × n Maximal Rank of Complex 3-Tensors

Re-exports `Arxiv.«0805.3777».isGenericRank_of_eq_critical` and
`Arxiv.«0805.3777».isMaxRank_two` under canonical Comparator identifiers.
-/

@[expose] public section

namespace Arxiv0805_3777

open Arxiv.«0805.3777»

theorem isGenericRank_of_eq_critical {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₁₂ : m₁ ≤ m₂) :
    IsGenericRank [m₁, m₂, (m₁ - 1) * (m₂ - 1)] ((m₁ - 1) * (m₂ - 1) + 1) :=
  Arxiv.«0805.3777».isGenericRank_of_eq_critical h₁ h₁₂

theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) :=
  Arxiv.«0805.3777».isMaxRank_two hm hmn

end Arxiv0805_3777
