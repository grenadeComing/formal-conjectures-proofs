module

public import Mathlib

/-!
# Challenge: The `k = 1` case of the Enomoto–Ota conjecture (Ore 1960)

Statement-only module matching `FormalConjectures/Paper/EnomotoOtaConjecture.lean:114`
at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace EnomotoOtaConjecture

def OreDegreeCondition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → b ≤ G.degree u + G.degree v

def IsEndvertexPathPartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) : Prop :=
  (∀ i, p i ⟨0, hm i⟩ = v i) ∧
  (∀ i (j : ℕ) (hj : j + 1 < m i),
    G.Adj (p i ⟨j, Nat.lt_of_succ_lt hj⟩) (p i ⟨j + 1, hj⟩)) ∧
  Function.Bijective (fun x : Σ i : Fin k, Fin (m i) => p x.1 x.2)

theorem enomoto_ota_conjecture.variants.k_eq_one :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p := by
  sorry

end EnomotoOtaConjecture
