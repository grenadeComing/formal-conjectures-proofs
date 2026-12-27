module

public import Mathlib

/-!
# Challenge: Sands–Sauer–Woodrow 3-coloured tournaments with ≤ 2 colours at each vertex

Statement-only module matching `FormalConjectures/Other/SandsSauerWoodrow.lean:172`
at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` verbatim.
-/

@[expose] public section

namespace Digraph

def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace SandsSauerWoodrow

variable {V C : Type*}

def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

def HasRainbowTriangle (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    c x y ≠ c y z ∧ c y z ≠ c z x ∧ c z x ≠ c x y

theorem sands_sauer_woodrow.variants.two_colours_at_each_vertex {V : Type} [Fintype V]
    [Nonempty V] (G : Digraph V) (c : V → V → Fin 3) (hG : G.IsTournament)
    (hcyc : ¬ HasRainbowTriangle G c)
    (hv : ∀ x, ∃ i, ∀ y, (G.Adj x y → c x y ≠ i) ∧ (G.Adj y x → c y x ≠ i)) :
    ∃ v, ∀ w, MonoReachable G c v w := by
  sorry

end SandsSauerWoodrow
