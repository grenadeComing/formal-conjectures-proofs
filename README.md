# formal-conjectures-proofs

Standalone, kernel-checked **Lean 4** (`v4.36.0` + `Mathlib`) formalizations of theorems and open-problem advances from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), structured for direct submission to the [Palomar Registry](https://palomar-registry.org/).

Built and independently audited alongside [**LeanDiff**](https://github.com/grenadeComing/LeanDiff).

## Formalized Results

All theorems below compile cleanly in pure Mathlib (`v4.36.0`) with `autoImplicit = false`, contain zero `sorry`s, and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Full-statement entries match their pinned `google-deepmind/formal-conjectures` signatures verbatim (`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`); partial-frontier entries state their exact scope honestly and note that the parent open conjectures remain open.

### Open Research Conjectures & Frontier Advances

| Problem | Target / Scope | Module | Palomar Package | Notes |
|---|---|---|---|---|
| **Zhi-Wei Sun Type X Trinomial Partial-Sum Integrality & Positivity** (`arXiv:2603.29973`, Conj. 2.3(i)) | [`Arxiv.«2603.29973».integrality_two`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean#L81) (`research open`) | [`FormalConjecturesProofs/TrinomialSeriesIntegralityTwo.lean`](FormalConjecturesProofs/TrinomialSeriesIntegralityTwo.lean) | [`Palomar/TrinomialSeriesIntegralityTwo/`](Palomar/TrinomialSeriesIntegralityTwo/) | Full proof of integrality & positivity for all `n > 0` via quadratic Lyapunov energy bounds + bivariate Laurent creative telescoping over `ZMod (8d)` and `ZMod 8` (separate parity clause omitted, matching upstream docstring) |
| **Forest Cuts Below `29n / 12` Edges** (Kaneko 2003; `arXiv:2409.17724`) | Partial threshold toward [`Arxiv.«2409.17724».forest_cut_of_edges_lt`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2409.17724/ForestCuts.lean#L51) | [`FormalConjecturesProofs/ForestCuts29Twelfths.lean`](FormalConjecturesProofs/ForestCuts29Twelfths.lean) | [`Palomar/ForestCuts29Twelfths/`](Palomar/ForestCuts29Twelfths/) | Proves `m < min(3n - 6, 29n / 12)`, `n ≤ 11` full conjecture, and strict recovery of Bogdanov et al. (`arXiv:2505.16179`, `(19n - 28)/8`); full `3n - 6` conjecture remains open |
| **WoW II Conjecture 40 — Unconditional Bounds & 14-Vertex Signature** | Partial progress toward [`WrittenOnTheWallII.GraphConjecture40.conjecture40`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean) | [`FormalConjecturesProofs/GraphConjecture40Bounds.lean`](FormalConjecturesProofs/GraphConjecture40Bounds.lean) | [`Palomar/GraphConjecture40Bounds/`](Palomar/GraphConjecture40Bounds/) | Unconditionally proves `f ≤ 8`, `b ≤ 13`, `α ≤ 6`, `n ≤ 13`, `n ≤ f + 4`, `b ≤ f + 3`, `f ≤ p + 3`, and pins any `≤ 14`-vertex counterexample to bipartite `(n, b, f, p) = (14, 14, 9, 4)` (Conjecture 40 itself remains open) |
| **WoW II Conjecture 40 — `Lemma A°` (Forced Incidence Core)** | Open subproblem [`Lemma A°`](https://github.com/cozuya/wowii-conjecture-40/blob/290d1b28fd70038824fbba736e1bf47dd83aed01/paper/paper.tex#L499-L506) (`Wall40.Flow.forced_core_of_minimum_fvs`) | [`FormalConjecturesProofs/GraphConjecture40LemmaA.lean`](FormalConjecturesProofs/GraphConjecture40LemmaA.lean) | [`Palomar/GraphConjecture40LemmaA/`](Palomar/GraphConjecture40LemmaA/) | Standalone pure-Mathlib proof of existence + acyclic forced incidence core for arbitrary finite bipartite graphs with a minimum FVS (crediting `cozuya/wowii-conjecture-40` for the subproblem; Conjecture 40 itself remains open) |

### Research Theorems (Complete Verbatim Formalizations)

| Problem | Upstream Declaration | Module | Palomar Package | Notes |
|---|---|---|---|---|
| **2-Pair Post Correspondence Problem (`PCP(2)`) Decidability** (Ehrenfeucht–Karhumäki–Rozenberg 1982) | [`PostCorrespondenceProblem.pcp_two_decidable`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/PostCorrespondenceProblem.lean) | [`FormalConjecturesProofs/PCPTwoDecidable.lean`](FormalConjecturesProofs/PCPTwoDecidable.lean) | [`Palomar/PCPTwoDecidable/`](Palomar/PCPTwoDecidable/) | Constructive `PrimrecRel` + explicit primitive-recursive solution-length bound witnessing `ComputablePred` |
| **Erdős–Hanani Packing Theorem** (Rödl's Nibble, 1985) | [`ErdosHanani.erdos_hanani_packing`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/ErdosHananiConjecture.lean) | [`FormalConjecturesProofs/ErdosHananiPacking.lean`](FormalConjecturesProofs/ErdosHananiPacking.lean) | [`Palomar/ErdosHananiPacking/`](Palomar/ErdosHananiPacking/) | Full probabilistic nibble proof for all fixed `2 ≤ r < k` |
| **Mount–Villamayor Curve Theorem** (Nakai's Conjecture, dim 1, 1973) | [`NakaiConjecture.mount_villamayor_curve_theorem`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/NakaiConjecture.lean) | [`FormalConjecturesProofs/NakaiCurve.lean`](FormalConjecturesProofs/NakaiCurve.lean) | [`Palomar/NakaiCurve/`](Palomar/NakaiCurve/) | Universe-polymorphic proof via Noether normalization and derivation extension |
| **Supercritical Generic Rank of Complex 3-Tensors** (Friedland 2012, Eq. 5.1) | [`Arxiv.«0805.3777».isGenericRank_of_gt_critical`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/0805.3777/TensorRank.lean#L204) | [`FormalConjecturesProofs/TensorRankGtCritical.lean`](FormalConjecturesProofs/TensorRankGtCritical.lean) | [`Palomar/TensorRankGtCritical/`](Palomar/TensorRankGtCritical/) | Full supercritical range `(m₁ - 1)(m₂ - 1) < m₃`; includes reusable `RankProof.poly_generic` |
| **Critical Generic Rank & `2 × m × n` Maximal Rank of Complex 3-Tensors** (`arXiv:0805.3777`) | `Arxiv.«0805.3777».isGenericRank_of_eq_critical` & `isMaxRank_two` | [`TensorRankEqCritical.lean`](FormalConjecturesProofs/TensorRankEqCritical.lean) & [`TensorRankMaxTwo.lean`](FormalConjecturesProofs/TensorRankMaxTwo.lean) | [`Palomar/TensorRankCriticalAndMaxTwo/`](Palomar/TensorRankCriticalAndMaxTwo/) | Completes the 3-theorem general-dimension complex 3-tensor rank suite (`3 ≤ m₁ ≤ m₂`, `2 ≤ m ≤ n`) |
| **Two-Qubit Binegativity** (Open Quantum Problem 18; Audenaert–Plenio–Eisert 2003) | [`OpenQuantumProblem18.qubit_binegativity`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OpenQuantumProblems/18.lean) | [`FormalConjecturesProofs/QubitBinegativity.lean`](FormalConjecturesProofs/QubitBinegativity.lean) | [`Palomar/QubitBinegativity/`](Palomar/QubitBinegativity/) | Local `SL(2, ℂ) ⊗ SL(2, ℂ)` filtering + continuous functional calculus proof |
| **Enomoto–Ota Conjecture (`k = 1` / Ore 1960)** | [`EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/EnomotoOtaConjecture.lean#L114) | [`FormalConjecturesProofs/EnomotoOtaKEqOne.lean`](FormalConjecturesProofs/EnomotoOtaKEqOne.lean) | [`Palomar/EnomotoOtaKEqOne/`](Palomar/EnomotoOtaKEqOne/) | 2-opt cyclic reversal maximization preserving the prescribed start vertex |
| **Sands–Sauer–Woodrow (≤ 2 Colours per Vertex)** | [`SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/SandsSauerWoodrow.lean#L172) | [`FormalConjecturesProofs/SandsSauerWoodrowTwoColours.lean`](FormalConjecturesProofs/SandsSauerWoodrowTwoColours.lean) | [`Palomar/SandsSauerWoodrowTwoColours/`](Palomar/SandsSauerWoodrowTwoColours/) | Induction-free finite maximality + cross-arc path collapse |

## Repository Structure

```text
formal-conjectures-proofs/
├── FormalConjecturesProofs/          # Standalone Mathlib-only proof modules
├── Palomar/                          # Per-entry Palomar packages (Challenge/Solution/comparator.json/formalization.yaml)
├── AxiomAudit.lean                   # Transitive #print axioms check for every theorem
├── FormalConjecturesProofs.lean      # Root library import
├── lean-toolchain                    # leanprover/lean4:v4.36.0
├── lakefile.toml                     # Pure Mathlib v4.36.0 configuration
└── lake-manifest.json                # Locked dependency revisions
```

## Verification

```bash
lake exe cache get
lake build
```

## Attribution & Disclosure

Proof search and Lean 4 formalization were conducted with autonomous AI coding agents (`gpt-6.3-astra`, `xhigh` reasoning effort via Codex CLI) using [LeanDiff](https://github.com/grenadeComing/LeanDiff)'s modular verification harness, followed by independent cold Lean 4.36.0 compilation and `#print axioms` audits. Exact per-entry provenance (offline cold-start vs. Wave-1 inheritance vs. manuscript consultation) is disclosed in each entry's `formalization.yaml`.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
