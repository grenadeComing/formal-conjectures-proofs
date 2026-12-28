module

public import Mathlib

/-!
# Challenge: Binegativity of Two-Qubit Density Matrices (Open Quantum Problem 18)

Statement-only module matching `FormalConjectures/OpenQuantumProblems/18.lean`
(`OpenQuantumProblem18.qubit_binegativity`) at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem18

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^{T_2}$ on the second factor, defined by
$(A \otimes B)^{T_2} = A \otimes B^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- For every two-qubit density matrix `σ`, `(|σ^{T_2}|)^{T_2}` is positive semidefinite
(Ishizaka 2004; Audenaert–Plenio–Eisert 2003). -/
theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  sorry

end OpenQuantumProblem18
