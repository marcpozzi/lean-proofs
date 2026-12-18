# Five questions about what local rules can tell us

Can five neighbors recover a missing symbol? Can pairwise checks stop every possible addition to a set? These five AI-assisted preprints by [Marcos Pozzi](https://marcospozzi.com/) explore how much you can deduce from limited information.

**[Run the checks](#reproduce-the-checks)** · [Browse 616 declarations from the first four papers](Theorems.tsv) · [Try one proof](#try-a-proof) · Lean 4.36.0 · [Apache 2.0](LICENSE)

The papers have not been peer reviewed. The index includes supporting lemmas. Each section identifies what Lean checks and what still depends on a written argument.

## Choose a project

| Project | What to look for |
| --- | --- |
| [Alphabet spectra](alphabet-spectra/) | Nine Lean modules and independent finite checks |
| [Guessing numbers](guessing-numbers/) | 158 indexed declarations on recovery and rigidity |
| [Finite group maps](finite-group-maps/) | 455 indexed declarations on decision and counting |
| [Separating covers](separating-covers/) | One weight transfer lemma |
| [Maximal independent sets](maximal-independent-sets/) | Two local maximality lemmas |

## When does a larger alphabet hurt?

On one graph with 81 players, each player sees only their neighbors’ symbols. The team wins if everyone guesses their own symbol. Three mutually nonadjacent players force an upper bound of $s^{78}$ winning assignments over an alphabet of size $s$. Can the team reach it?

| Symbols | 3 | 9 | 27 | 81 | 243 | 729 |
| --- | --- | --- | --- | --- | --- | --- |
| Reach the bound? | No | **Yes** | No | **Yes** | No | **Yes** |

The graph detects **powers of nine**. More generally, for every prime power $q \ge 4$, there is a graph whose bound is attained precisely at positive powers of $q$ among alphabets of size at least two. Players can use arbitrary rules.

[Try the example](https://marcospozzi.com/alphabet-spectra/) · [Read the Lean proof](alphabet-spectra/MathDiscovery/AgreementCalculus/UniversalAllOddGraphFields.lean) · [Reproduce the result](alphabet-spectra/README.md) · [Archived supplement](https://doi.org/10.5281/zenodo.25367035)

The Lean theorem establishes the alphabet criterion. Connectivity and the index-coding consequence are written arguments.

## Can more symbols make a perfect strategy impossible?

Imagine a network of storage devices. Each must be able to reconstruct its own lost symbol by reading only its neighbors. How many different messages can you store this way? In the equivalent guessing game, each player sees their neighbors’ symbols and tries to guess their own. A message counts when **everyone is right**.

![Two rows of players on Albert graphs. With 24 players only the binary alphabet reaches its bound among the two choices. With 28 players only the ternary alphabet does.](figures/alphabet.png)

On Albert’s graphs with $4m$ players, at most $q^{3m-2}$ messages work over $q$ symbols. The surprise is **when equality is possible**. For $m \ge 4$ and $q \ge 2$, every prime factor of $q$ must divide $m-4$, and that condition suffices. With 24 players the relevant number is 2. With 28 it is 3. Each alphabet is measured against its own bound.

Why should primes matter? At equality, even arbitrary guessing rules hide an addition law. Relabel the symbols separately at each vertex and the winning messages obey a single abelian group’s neighbor-sum equations.

The paper also narrows the upper bound on the 100-player Higman–Sims graph from $q^{78}$ to **$q^{77}$**, matching a construction for every odd alphabet size. The binary optimum is still open in this work.

**Lean · 158 indexed declarations.** Inspect the [two reversals and prime test](MathDiscovery/GuessingNumbers/GammaFamilyRigidity.lean#L2822-L2873), [Clebsch rigidity](MathDiscovery/StorageCodeRigidity.lean) and [graph bounds](MathDiscovery/BreakthroughPaths/SRGAndQuantumStorage.lean).

[Play the 16-player game](https://marcospozzi.com/guessing-numbers/) · [Read the paper](https://marcospozzi.com/guessing-numbers/GuessingNumbers.pdf)

## Why is reaching all eight symmetries harder than reaching one?

Take the eight symmetries of a square. Follow corner **A** through a clockwise quarter-turn and a reflection in the vertical axis. Swap the order and A ends up in the opposite corner. Mathematicians call a group where order can matter *nonabelian*.

![Starting with A at top left, rotating clockwise then reflecting leaves A at top left. Reflecting then rotating sends A to bottom right.](figures/square.png)

Now someone gives you generators and equations. Can you assign a symmetry to each generator so all the equations hold? Sending everything to the identity always works. Two small changes to that question give different complexity classifications.

| What must the assigned elements generate? | For the square | For a fixed finite target in general |
|---|---|---|
| More than the identity | Polynomial time | Polynomial time for solvable groups, NP-complete otherwise |
| The entire target | NP-complete | Polynomial time for abelian groups, NP-complete otherwise |

The square’s group is solvable but nonabelian. **Changing only the coverage requirement** moves it across the boundary. The input that grows is the list of generators and relations. The target always has eight elements in this example.

**Lean · 455 indexed declarations.** Explore the [solvable case](MathDiscovery/GroupMaps/Decision/Solvable.lean), [hardness reductions](MathDiscovery/GroupMaps/Decision/SATResult.lean) and [counting modulo prime powers](MathDiscovery/GroupMaps/PrimePower.lean). The paper explains how the operation counts translate to bit costs.

[Try the square](https://marcospozzi.com/finite-group-maps/) · [Read the paper](https://marcospozzi.com/finite-group-maps/FiniteGroupMaps.pdf)

## How much does a broken pattern cost?

Two switches can both be off, but they cannot both be on. “A on” conflicts with “A off” and with “B on”. Yet “A off” and “B on” can be true together. This three-statement pattern prevents conflicts from behaving like groups of mutually exclusive answers.

![The middle statement conflicts with both ends, which are compatible. If each statement occurs with probability at least ten percent, the excess is at least 0.01 nats.](figures/conflicts.png)

Suppose each state reports every true statement, and every pair of distinct states has conflicting statements separating them. Charge $-\ln p$ for reporting a statement of probability $p$. The excess $\Delta$ is the average bill minus the entropy of the state.

If all three statements in such a pattern occur with probability at least $t$, the paper gives **$\Delta \ge t^2$**, with best possible universal coefficient 1. Read it backwards. Below 0.01 nats, statements occurring at least 10% of the time must fall into groups with all conflicts inside groups and none between them.

A separate counting result gives a concrete gap. On 12 vertices, the largest possible number of maximal independent sets of size three is **64**, and the next largest is **60**. Three disjoint four-vertex cliques give 64 choices. One edge between cliques spoils four. The harder part is ruling out 61, 62 and 63 for *every* graph.

**Lean · 1 indexed lemma.** [Moving weight between reports](MathDiscovery/CoverTransfer.lean#L55) is formalized. The full threshold uses a written proof and exact computations. The counting argument is in the paper.

[Read the paper](https://marcospozzi.com/separating-covers/ThresholdRevised.pdf) · [Run both exact checks](https://marcospozzi.com/separating-covers/ThresholdChecks.zip) · [Instructions](https://marcospozzi.com/separating-covers/)

## How many ways can a small set block every other choice?

Pick vertices with no edge between them. The set is **maximal** when you cannot add even one more vertex. In this toy example, neighboring columns connect dots with different letters. Pick all three A’s and check what happens to every other dot.

![Three columns each contain A, B and C. The chosen A vertices are independent. Every unchosen vertex is joined to a chosen A by a highlighted edge.](figures/maximal.png)

How many such sets of exactly 16 vertices can a triangle-free graph on $n$ vertices have? A conjectured upper bound grew like $n^8$. The paper proposes examples with **at least $n^{10-o(1)}$** such sets, contradicting that prediction.

The bridge back to the guessing game is recovery. Replace letters with vectors and start with many assignments in which each vector is determined by its neighbors. Fix certain inner products along edges. Those pairwise checks rule out every alternative at a single position. This turns recoverable messages into maximal sets. The little diagram illustrates blocking only. The large count comes from the vector construction.

**Lean · 2 indexed lemmas.** [Local maximality](MathDiscovery/FrozenReports.lean#L48) and its [profile formulation](MathDiscovery/FrozenReports.lean#L71) exclude a compatible replacement. The graph construction and asymptotic count have written proofs.

[See the 16-part example](https://marcospozzi.com/maximal-independent-sets/) · [Read the argument on pages 2–3](https://marcospozzi.com/maximal-independent-sets/FrozenReports.pdf#page=2)

## Reproduce the checks

The original four projects share [MathDiscovery](MathDiscovery/). Each folder includes its own Lean entry point, declaration index and standalone source package. Alphabet spectra has an independent build with its original source hashes.

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The first run needs internet access for the Lean toolchain, pinned packages and Mathlib cache.

```sh
git clone https://github.com/marcpozzi/math.git
cd math
lake exe cache get
python3 -B verify.py

cd alphabet-spectra
python3 check.py
lake exe cache get
lake env python3 rebuild.py
```

For the first four papers, the [checker](verify.py) builds the library, runs [Audit.lean](Audit.lean) and checks all 616 axiom reports. It rejects missing results, duplicate declarations and axioms outside `propext`, `Classical.choice` and `Quot.sound`. To inspect the reports directly, run `lake env lean Audit.lean` after building. For a smaller first test, run `lake env lean MathDiscovery/FrozenReports.lean` after fetching the cache.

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
