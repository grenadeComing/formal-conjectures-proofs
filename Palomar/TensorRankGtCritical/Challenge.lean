module

public import Mathlib

/-!
# Challenge: Generic rank of supercritical complex 3-tensors

Statement-only module matching `FormalConjectures/Arxiv/0805.3777/TensorRank.lean:204`
at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace Arxiv.«0805.3777»

noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

end Arxiv.«0805.3777»

namespace Arxiv0805_3777

open Arxiv.«0805.3777»

/-- Generic CP rank of supercritical complex 3-tensors (Friedland 2012, Eq. (5.1);
Catalisano–Geramita–Gimigliano 2002). Canonical-identifier Comparator wrapper for
`Arxiv.«0805.3777».isGenericRank_of_gt_critical`. -/
theorem isGenericRank_of_gt_critical {m₁ m₂ m₃ : ℕ}
    (h₁ : 1 ≤ m₁) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) (h : (m₁ - 1) * (m₂ - 1) < m₃) :
    IsGenericRank [m₁, m₂, m₃] (min m₃ (m₁ * m₂)) := by
  sorry

end Arxiv0805_3777
