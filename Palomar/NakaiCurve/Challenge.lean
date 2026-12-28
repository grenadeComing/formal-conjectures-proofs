module

public import Mathlib

/-!
# Challenge: Mount–Villamayor Curve Theorem (Nakai's Conjecture in Dimension 1)

Statement-only module matching `FormalConjectures/Wikipedia/NakaiConjecture.lean`
(`NakaiConjecture.mount_villamayor_curve_theorem`) at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace NakaiConjecture

/-- Grothendieck's order-$k$ filtration $\mathcal{D}^k_{\mathbb{C}}(R) \subseteq
\operatorname{End}_{\mathbb{C}}(R)$ of algebraic linear differential operators on a commutative
$\mathbb{C}$-algebra $R$. -/
def grothendieckDiffOps (R : Type*) [CommRing R] [Algebra ℂ R] : ℕ → Set (Module.End ℂ R)
  | 0 => Set.range (LinearMap.mulLeft ℂ : R → Module.End ℂ R)
  | k + 1 =>
      {P : Module.End ℂ R | ∀ r : R,
        P.comp (LinearMap.mulLeft ℂ r) - (LinearMap.mulLeft ℂ r).comp P ∈
          grothendieckDiffOps R k}

/-- Predicate that $\bigcup_{k \ge 0} \mathcal{D}^k_{\mathbb{C}}(R)$ is generated as a subring
of $\operatorname{End}_{\mathbb{C}}(R)$ by left $R$-multiplications and $\mathbb{C}$-linear
derivations of $R$. -/
def IsDiffOpsGeneratedByDerivations (R : Type*) [CommRing R] [Algebra ℂ R] : Prop :=
  (⋃ k : ℕ, grothendieckDiffOps R k) ⊆
    (Subring.closure
      (Set.range (LinearMap.mulLeft ℂ : R → Module.End ℂ R) ∪
        Set.range (Derivation.toLinearMap : Derivation ℂ R R → Module.End ℂ R)) :
      Set (Module.End ℂ R))

/-- Mount–Villamayor theorem (1973): Nakai's conjecture holds for all complex algebraic curves
(finitely generated integral `ℂ`-algebras of Krull dimension 1). -/
theorem mount_villamayor_curve_theorem
    (R : Type*) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hdim : ringKrullDim R = 1)
    (hgen : IsDiffOpsGeneratedByDerivations R) :
    IsRegularRing R := by
  sorry

end NakaiConjecture
