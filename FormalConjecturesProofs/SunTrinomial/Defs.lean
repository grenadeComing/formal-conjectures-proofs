module

public import Mathlib

/-!
# Generalized Central Trinomial Coefficients

Definition of `T n b c`, matching Zhi-Wei Sun, *Various conjectural series identities*,
`arXiv:2603.29973v3` (and `FormalConjectures.Arxiv.«2603.29973».TrinomialSeries`).
-/

@[expose] public section

open Polynomial

namespace Arxiv.«2603.29973»

/-- The generalized central trinomial coefficient $T_n(b, c)$: the coefficient of $x^n$ in
$(x^2 + b \cdot x + c)^n$. -/
noncomputable def T (n : ℕ) (b c : ℤ) : ℤ :=
  ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n

end Arxiv.«2603.29973»
