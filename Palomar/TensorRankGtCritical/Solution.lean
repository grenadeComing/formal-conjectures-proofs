module

public import FormalConjecturesProofs.TensorRankGtCritical

/-!
# Proved Solution: Generic rank of supercritical complex 3-tensors

Re-exports `Arxiv.«0805.3777».isGenericRank_of_gt_critical` under the canonical
Comparator identifier `Arxiv0805_3777.isGenericRank_of_gt_critical`.
-/

@[expose] public section

namespace Arxiv0805_3777

open Arxiv.«0805.3777»

theorem isGenericRank_of_gt_critical {m₁ m₂ m₃ : ℕ}
    (h₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (h : (m₁ - 1) * (m₂ - 1) < m₃) :
    IsGenericRank [m₁, m₂, m₃] (min m₃ (m₁ * m₂)) :=
  Arxiv.«0805.3777».isGenericRank_of_gt_critical h₁ h₁₂ h₂₃ h

end Arxiv0805_3777
