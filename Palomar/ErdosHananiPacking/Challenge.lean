module

public import Mathlib

/-!
# Challenge: Erdős–Hanani Packing Conjecture (Rödl's Theorem, 1985)

Statement-only module matching `FormalConjectures/Wikipedia/ErdosHananiConjecture.lean`
(`ErdosHanani.erdos_hanani_packing`) at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`
verbatim.
-/

@[expose] public section

namespace ErdosHanani

/-- `IsPacking n k r F` means that `F` is a family of `k`-element subsets of `{0, …, n - 1}`
such that every `r`-element subset is contained in at most one member of `F`. -/
def IsPacking (n k r : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ s ∈ F, s.card = k) ∧
    ∀ t : Finset (Fin n), t.card = r → (F.filter fun s => t ⊆ s).card ≤ 1

/-- `maxPacking n k r` is the maximum size `m(n, k, r)` of a `(n, k, r)` packing. -/
noncomputable def maxPacking (n k r : ℕ) : ℕ :=
  sSup {N | ∃ F : Finset (Finset (Fin n)), IsPacking n k r F ∧ F.card = N}

/-- Rödl's theorem (1985), resolving the Erdős–Hanani packing conjecture (1963): for fixed
`2 ≤ r < k`, `m(n, k, r) / (C(n, r) / C(k, r)) → 1` as `n → ∞`. -/
theorem erdos_hanani_packing (k r : ℕ) (hr : 2 ≤ r) (hk : r < k) :
    Filter.Tendsto
      (fun n => (maxPacking n k r : ℝ) / ((n.choose r : ℝ) / (k.choose r : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end ErdosHanani
