module

public import Mathlib

/-!
# Challenge: Critical Generic Rank and 2 × m × n Maximal Rank of Complex 3-Tensors

Statement-only module matching `Arxiv.«0805.3777».isGenericRank_of_eq_critical` and
`Arxiv.«0805.3777».isMaxRank_two` in `FormalConjectures/Arxiv/0805.3777/TensorRank.lean` at
commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace Arxiv.«0805.3777»

noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

end Arxiv.«0805.3777»

namespace Arxiv0805_3777

open Arxiv.«0805.3777»

/-- Generic CP rank of complex 3-tensors at the critical third dimension `m₃ = (m₁ - 1)(m₂ - 1)`
for `3 ≤ m₁ ≤ m₂` (Lickteig 1985; Strassen 1983; Friedland 2012, arXiv:0805.3777).
Canonical-identifier Comparator wrapper for `Arxiv.«0805.3777».isGenericRank_of_eq_critical`. -/
theorem isGenericRank_of_eq_critical {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₁₂ : m₁ ≤ m₂) :
    IsGenericRank [m₁, m₂, (m₁ - 1) * (m₂ - 1)] ((m₁ - 1) * (m₂ - 1) + 1) := by
  sorry

/-- Maximal CP rank of `2 × m × n` complex 3-tensors for `2 ≤ m ≤ n` (Ja'Ja' 1979;
Grigoriev 1978; Friedland 2012, arXiv:0805.3777). Canonical-identifier Comparator wrapper for
`Arxiv.«0805.3777».isMaxRank_two`. -/
theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  sorry

end Arxiv0805_3777
