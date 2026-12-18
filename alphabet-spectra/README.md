# Exact alphabet spectra for undirected guessing games

Marcos Pozzi · Proof and software supplement · 1.0.0

## Reproduction

Extract into an empty directory. From the directory containing this README, with Python 3.9 or later and Elan installed, run

    python3 check.py
    lake exe cache get
    lake env python3 rebuild.py

The first command works offline. The other commands need the pinned Lean 4.36.0 toolchain, Mathlib and its dependencies, downloaded on first use. Run without Python optimization. No project binaries are supplied or needed. The last command checks hashes, rebuilds all nine local Lean modules into a new temporary directory, then requests the axioms of the headline theorem. Expect PASS and only propext, Classical.choice and Quot.sound. The included replay.log records the local run with the same pinned dependencies already cached. Linter warnings in UniversalBinaryGraphFields concern style, deprecated syntax, unused simplification arguments and section parameters. gate.json records the original verification, including the actual statement and source hashes. Its Git reference identifies the base checkout. Use the bundled files identified by hashes for reproduction.

## Reading guide

- MathDiscovery/InformationForcedAlgebra/AG34MatroidEmergence.lean defines IsRecoverableCode in the PureGraphF4Rigidity namespace. Only agreement on neighbors is required.
- MathDiscovery/InformationForcedAlgebra/UniversalBinaryGraphFields.lean gives the even graph ag3Graph, order, bound and criterion. The four-element case also uses AG34MatroidEmergence and PureGraphF4Rigidity.
- MathDiscovery/AgreementCalculus/UniversalOddGraphFields.lean defines symPG2Graph, proves the order in card_nonIsoPt and develops the polar geometry.
- MathDiscovery/AgreementCalculus/UniversalAllOddGraphFields.lean completes odd characteristic. Read symPG2_all_odd_optimal_code_exists_iff_pow and then universal_all_prime_power_pure_graph_forcing. This last theorem quantifies over the graph and bound before the alphabet. The explicit orders come from the construction results, and the independence numbers follow from the orthogonal axes and linear construction. The formal criterion allows a singleton with exponent zero. The paper takes at least two symbols.
- check.py verifies the finite geometric cases in the manuscript independently. Its results are not imported into Lean. The formal proof uses alternate geometric arguments. Connectivity and the index-coding consequence are in the paper only.

All local imports are included intact, including background results and development comments. Only the stated spectrum result is the subject of this release. No novelty assessment is implied by source comments. This is AI-assisted work with Gemini and OpenAI Codex. See the paper for attribution.
