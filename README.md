# Formal Conjectures — Lean 4 Proofs

A collection of machine-verified proofs and counterexamples for [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

All proofs use Lean 4 (`v4.36.0`) and Mathlib, with no `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Built and audited with [LeanDiff](https://github.com/grenadeComing/LeanDiff).

## All Proofs

| Problem | Result | Proof |
|---|---|---|
| [Sun — Trinomial Series (`arXiv:2603.29973`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean) | ✅ Both integrality conjectures proved (with parity), plus 3 related Section 2 conjectures | [Lean](FormalConjecturesProofs/SunTrinomial/Main.lean) |
| [MathOverflow 430710](https://github.com/google-deepmind/formal-conjectures/pull/13278) | ❌ Disproved by a polynomial counterexample | [Lean](FormalConjecturesProofs/MathOverflow430710.lean) |
| [OEIS A388277](https://github.com/google-deepmind/formal-conjectures/pull/13248) | ❌ Disproved by a 53-digit counterexample | [Lean](FormalConjecturesProofs/OEIS388277.lean) |
| [Graph Conjecture 40 (WoW II)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean) | 🟡 Partial: `Lemma A°` and unconditional bounds | [Lemma A°](FormalConjecturesProofs/GraphConjecture40LemmaA.lean) · [Bounds](FormalConjecturesProofs/GraphConjecture40Bounds.lean) |
| [Forest Cuts (`arXiv:2409.17724`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2409.17724/ForestCuts.lean) | 🟡 Partial: improved edge-density bound (`29n / 12`) | [Lean](FormalConjecturesProofs/ForestCuts29Twelfths.lean) |
| [2-Pair Post Correspondence Problem (`PCP(2)`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PostCorrespondenceProblem.lean) | ✅ Formalized | [Lean](FormalConjecturesProofs/PCPTwoDecidable.lean) |
| [Erdős–Hanani Packing Theorem](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ErdosHananiConjecture.lean) | ✅ Formalized | [Lean](FormalConjecturesProofs/ErdosHananiPacking.lean) |
| [Nakai's Conjecture for Curves](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/NakaiConjecture.lean) | ✅ Formalized | [Lean](FormalConjecturesProofs/NakaiCurve.lean) |
| [Complex 3-Tensor Rank (`arXiv:0805.3777`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/0805.3777/TensorRank.lean) | ✅ Formalized (`gt_critical`, `eq_critical`, `isMaxRank_two`) | [gt](FormalConjecturesProofs/TensorRankGtCritical.lean) · [eq](FormalConjecturesProofs/TensorRankEqCritical.lean) · [max2](FormalConjecturesProofs/TensorRankMaxTwo.lean) |
| [Two-Qubit Binegativity (OQP 18)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/18.lean) | ✅ Formalized | [Lean](FormalConjecturesProofs/QubitBinegativity.lean) |
| [Enomoto–Ota Conjecture (`k = 1`)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/EnomotoOtaConjecture.lean) | ✅ Formalized | [Lean](FormalConjecturesProofs/EnomotoOtaKEqOne.lean) |
| [Sands–Sauer–Woodrow (≤ 2 Colours per Vertex)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/SandsSauerWoodrow.lean) | ✅ Formalized | [Lean](FormalConjecturesProofs/SandsSauerWoodrowTwoColours.lean) |

## Verification

Verify any proof individually without rebuilding the full collection:

```bash
lake exe cache get
lake build FormalConjecturesProofs.MathOverflow430710
lake build FormalConjecturesProofs.OEIS388277
lake build FormalConjecturesProofs.SunTrinomial.Main
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)). AI provenance and per-entry attribution are documented in file headers and `Palomar/` packages.
