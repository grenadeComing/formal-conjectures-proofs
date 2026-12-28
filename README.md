# formal-conjectures-proofs

Standalone, kernel-checked **Lean 4** (`v4.36.0` + `Mathlib`) formalizations of statements from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), structured for direct submission to the [Palomar Registry](https://palomar-registry.org/).

Built and independently audited alongside [**LeanDiff**](https://github.com/grenadeComing/LeanDiff).

## Formalized Results

Three results below match their upstream `google-deepmind/formal-conjectures` signatures verbatim (pinned at `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`), and the fourth formalizes the open subproblem `Lemma A°` from the cited bipartite approach to Graph Conjecture 40 (leaving Conjecture 40 itself open). All four compile cleanly with `autoImplicit = false`, contain zero `sorry`s, and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Problem | Upstream Declaration | Module | Palomar Package | Notes |
|---|---|---|---|---|
| **Supercritical Generic Rank of Complex 3-Tensors** (Friedland 2012, Eq. 5.1; Catalisano–Geramita–Gimigliano 2002) | [`Arxiv.«0805.3777».isGenericRank_of_gt_critical`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/0805.3777/TensorRank.lean#L204) | [`FormalConjecturesProofs/TensorRankGtCritical.lean`](FormalConjecturesProofs/TensorRankGtCritical.lean) | [`Palomar/TensorRankGtCritical/`](Palomar/TensorRankGtCritical/) | Full supercritical range `(m₁ - 1)(m₂ - 1) < m₃`; includes reusable `RankProof.poly_generic` (ring-level Chevalley + Nullstellensatz → Euclidean dense open image) |
| **Enomoto–Ota Conjecture (`k = 1` / Ore 1960)** | [`EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/EnomotoOtaConjecture.lean#L114) | [`FormalConjecturesProofs/EnomotoOtaKEqOne.lean`](FormalConjecturesProofs/EnomotoOtaKEqOne.lean) | [`Palomar/EnomotoOtaKEqOne/`](Palomar/EnomotoOtaKEqOne/) | 2-opt cyclic reversal maximization preserving the prescribed start vertex |
| **Sands–Sauer–Woodrow (≤ 2 Colours per Vertex)** (Galeana-Sánchez–Rojas-Monroy 2005; Georgakopoulos–Sprüssel 2009) | [`SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/SandsSauerWoodrow.lean#L172) | [`FormalConjecturesProofs/SandsSauerWoodrowTwoColours.lean`](FormalConjecturesProofs/SandsSauerWoodrowTwoColours.lean) | [`Palomar/SandsSauerWoodrowTwoColours/`](Palomar/SandsSauerWoodrowTwoColours/) | Induction-free finite maximality + cross-arc path collapse |
| **Acyclicity of the Forced Incidence Core (`Lemma A°` for WoW II Conjecture 40)** | Open subproblem [`Lemma A°`](https://github.com/cozuya/wowii-conjecture-40/blob/290d1b28fd70038824fbba736e1bf47dd83aed01/paper/paper.tex#L499-L506) (`Wall40.Flow.forced_core_of_minimum_fvs`) | [`FormalConjecturesProofs/GraphConjecture40LemmaA.lean`](FormalConjecturesProofs/GraphConjecture40LemmaA.lean) | [`Palomar/GraphConjecture40LemmaA/`](Palomar/GraphConjecture40LemmaA/) | Standalone pure-Mathlib proof of existence + acyclic forced incidence core for arbitrary finite bipartite graphs with a minimum FVS (crediting `cozuya/wowii-conjecture-40` for the subproblem; Conjecture 40 itself remains open) |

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

Proof search and Lean 4 formalization were conducted with autonomous AI coding agents (`gpt-6.3-astra`, `xhigh` reasoning effort via Codex CLI) using [LeanDiff](https://github.com/grenadeComing/LeanDiff)'s modular verification harness, followed by independent cold Lean 4.36.0 compilation and `#print axioms` audits.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
