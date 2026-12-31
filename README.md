# Formal Conjectures — Lean 4 Proofs

Machine-verified Lean 4 (`v4.36.0`, Mathlib only) proofs for declarations in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (pinned at [`d3dbc6f`](https://github.com/google-deepmind/formal-conjectures/tree/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63)).

Every proof below contains zero `sorry`s and depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Built and audited with [LeanDiff](https://github.com/grenadeComing/LeanDiff).

## All Proofs

| Problem | Original Statement | Proof | Palomar |
|---|---|---|---|
| **Sun — Trinomial Series, Conj. 2.2(i)** (`arXiv:2603.29973`, `research open`) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean#L73-L78) | [Lean Proof](FormalConjecturesProofs/SunTrinomial/Main.lean#L95-L100) | — |
| **Sun — Trinomial Series, Conj. 2.3(i)** (`arXiv:2603.29973`, `research open`) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean#L83-L88) | [Lean Proof](FormalConjecturesProofs/SunTrinomial/Main.lean#L104-L109) | Pending |
| **2-Pair Post Correspondence Problem (`PCP(2)`)** (Ehrenfeucht–Karhumäki–Rozenberg 1982) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/PostCorrespondenceProblem.lean#L148-L150) | [Lean Proof](FormalConjecturesProofs/PCPTwoDecidable.lean#L1456-L1457) | Pending |
| **Erdős–Hanani Packing Theorem** (Rödl 1985) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/ErdosHananiConjecture.lean#L96-L101) | [Lean Proof](FormalConjecturesProofs/ErdosHananiPacking.lean#L839-L843) | Pending |
| **Mount–Villamayor Curve Theorem** (Nakai's Conjecture, dim 1) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/NakaiConjecture.lean#L135-L141) | [Lean Proof](FormalConjecturesProofs/NakaiCurve.lean#L718-L723) | — |
| **Complex 3-Tensor Generic Rank (Supercritical)** (`arXiv:0805.3777`) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/0805.3777/TensorRank.lean#L203-L207) | [Lean Proof](FormalConjecturesProofs/TensorRankGtCritical.lean#L595-L598) | Pending |
| **Complex 3-Tensor Generic Rank (Critical)** (`arXiv:0805.3777`) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/0805.3777/TensorRank.lean#L276-L279) | [Lean Proof](FormalConjecturesProofs/TensorRankEqCritical.lean#L681-L683) | — |
| **Complex `2 × m × n` Tensor Maximal Rank** (`arXiv:0805.3777`) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/0805.3777/TensorRank.lean#L298-L301) | [Lean Proof](FormalConjecturesProofs/TensorRankMaxTwo.lean#L619-L621) | — |
| **Two-Qubit Binegativity** (Open Quantum Problem 18) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OpenQuantumProblems/18.lean#L81-L85) | [Lean Proof](FormalConjecturesProofs/QubitBinegativity.lean#L517-L521) | — |
| **Enomoto–Ota Conjecture (`k = 1`)** (Ore 1960) | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/EnomotoOtaConjecture.lean#L113-L121) | [Lean Proof](FormalConjecturesProofs/EnomotoOtaKEqOne.lean#L268-L275) | Pending |
| **Sands–Sauer–Woodrow (≤ 2 Colours per Vertex)** | [Statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/SandsSauerWoodrow.lean#L171-L177) | [Lean Proof](FormalConjecturesProofs/SandsSauerWoodrowTwoColours.lean#L265-L270) | Pending |

*(Notes: `SunTrinomial/Main.lean` additionally proves the exact parity characterizations for Conj. 2.2(i) & 2.3(i) and three related Section 2 conjectures (2.4(i), 2.11(i), 2.12(i)); the three $1/\pi$ series evaluations in `TrinomialSeries.lean` remain open. Earlier partial-result modules for Graph Conjecture 40 and Forest Cuts remain in the repository strictly for pinned `Palomar/` submission compatibility.)*

## Verification

Verify any proof independently without rebuilding the full collection:

```bash
lake exe cache get
lake build FormalConjecturesProofs.SunTrinomial.Main
lake build FormalConjecturesProofs.PCPTwoDecidable
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)). AI provenance and per-entry attribution are documented in file headers and `Palomar/` packages.
