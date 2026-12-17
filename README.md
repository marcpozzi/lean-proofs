# Lean proofs for four papers

A Lean 4 library for exploring local recovery on graphs, counting homomorphisms into finite groups, separating covers and maximal independent sets. Start with the [index of 616 declarations](Theorems.tsv) or follow one of the examples below. Each row names its paper, file and Lean declaration.

[Marcos Pozzi](https://marcospozzi.com/) · Math Genesis · Apache 2.0 · Lean 4.36.0

## What is formalized?

| Paper | Entry points | Indexed |
|---|---|---:|
| [Guessing numbers and abelian rigidity](https://marcospozzi.com/guessing-numbers/) | [Albert graph equality cases](MathDiscovery/GuessingNumbers/GammaFamilyRigidity.lean), [Higman–Sims and related graph bounds](MathDiscovery/BreakthroughPaths/SRGAndQuantumStorage.lean), [Clebsch rigidity](MathDiscovery/StorageCodeRigidity.lean) | 158 |
| [Homomorphisms to finite groups](https://marcospozzi.com/finite-group-maps/) | [Binary presentations](MathDiscovery/GroupMaps/Binary.lean), [machine reductions](MathDiscovery/GroupMaps/Machine/Simulate.lean), [prime powers](MathDiscovery/GroupMaps/PrimePower.lean) | 455 |
| [The sharp quadratic threshold](https://marcospozzi.com/separating-covers/) | [Moving free mass](MathDiscovery/CoverTransfer.lean) proves a transfer lemma. The global threshold and counting arguments use additional written proofs and [separate computations](https://marcospozzi.com/separating-covers/ThresholdChecks.zip). | 1 |
| [Small maximal independent sets](https://marcospozzi.com/maximal-independent-sets/) | [Rational recovery](MathDiscovery/FrozenReports.lean) proves local maximality in two formulations. The asymptotic construction and extremal conclusions remain written arguments. | 2 |

The counts refer to declarations in the index. They include supporting lemmas. Some modules contain further results. The papers are AI-assisted preprints. The Lean statements specify precisely what was checked. Correspondence with the paper, novelty and priority require separate review.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The first run needs internet access for the Lean toolchain, pinned packages and Mathlib cache.

```sh
git clone https://github.com/marcpozzi/lean-proofs.git
cd lean-proofs
lake exe cache get
python3 -B verify.py
```

The [checker](verify.py) builds the library, runs [Audit.lean](Audit.lean) and checks all 616 axiom reports. It rejects missing results, duplicate declarations and axioms outside `propext`, `Classical.choice` and `Quot.sound`. To inspect the reports directly, run `lake env lean Audit.lean` after building. For a smaller first test, run `lake env lean MathDiscovery/FrozenReports.lean` after fetching the cache.

## Try a proof

For a local check of the algebra behind maximality, create a file named Example.lean at the repository root after building the library.

```lean
import MathDiscovery.FrozenReports

#check FrozenReports.profileMaximal
#print axioms FrozenReports.profileMaximal
```

Run `lake env lean Example.lean`. The statement asks what happens when a different vector is proposed at one vertex. Under the stated recovery equations and matching edge profiles, at least one neighbor detects the change.

## Provenance

The first two collections retain the original source modules from [GuessingNumbers 1.1.0](https://doi.org/10.5281/zenodo.25311347) and [FiniteGroupMaps](https://doi.org/10.5281/zenodo.25309451). Each archive includes its own computational checks and replay records. This project combines their imports and keeps one copy of each shared module. The two shorter modules accompany the other papers. The collection uses a common [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json).

The graph archive proves attainment on odd alphabets for Higman–Sims and the upper bound for all alphabets. It does not establish necessity of odd order on that graph.

## Contributing

For a suspected mismatch, open an issue with the paper section, declaration name, exact hypotheses and a minimal example. For a proposed change, include the Lean statement and its axiom report. Check the build against the pinned dependencies. Keep the declaration index and audit in sync. Avoid proof placeholders and additional axioms.

The author used OpenAI Codex, Claude and Gemini during research and preparation. See the individual preprints for attribution and the [license](LICENSE) for reuse.
