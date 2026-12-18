# Guessing numbers on Albert’s graphs

[Paper and example](https://marcospozzi.com/guessing-numbers/) · [Lean entry point](Proofs.lean) · [Declaration index](Theorems.tsv) · [Standalone Lean project](guessing-numbers.zip)

## Can more symbols make a perfect strategy impossible?

Imagine a network of storage devices. Each must be able to reconstruct its own lost symbol by reading only its neighbors. How many different messages can you store this way? In the equivalent guessing game, each player sees their neighbors’ symbols and tries to guess their own. A message counts when **everyone is right**.

![Two rows of players on Albert graphs. With 24 players only the binary alphabet reaches its bound among the two choices. With 28 players only the ternary alphabet does.](../figures/alphabet.png)

On Albert’s graphs with $4m$ players, at most $q^{3m-2}$ messages work over $q$ symbols. The surprise is **when equality is possible**. For $m \ge 4$ and $q \ge 2$, every prime factor of $q$ must divide $m-4$, and that condition suffices. With 24 players the relevant number is 2. With 28 it is 3. Each alphabet is measured against its own bound.

Why should primes matter? At equality, even arbitrary guessing rules hide an addition law. Relabel the symbols separately at each vertex and the winning messages obey a single abelian group’s neighbor-sum equations.

The paper also narrows the upper bound on the 100-player Higman–Sims graph from $q^{78}$ to **$q^{77}$**, matching a construction for every odd alphabet size. The binary optimum is still open in this work.

**Lean · 158 indexed declarations.** Inspect the [two reversals and prime test](../MathDiscovery/GuessingNumbers/GammaFamilyRigidity.lean#L2822-L2873), [Clebsch rigidity](../MathDiscovery/StorageCodeRigidity.lean) and [graph bounds](../MathDiscovery/BreakthroughPaths/SRGAndQuantumStorage.lean).

[Play the 16-player game](https://marcospozzi.com/guessing-numbers/) · [Read the paper](https://marcospozzi.com/guessing-numbers/GuessingNumbers.pdf)

## Check this paper

From the repository root, using [Elan](https://github.com/leanprover/elan) and the pinned Lean toolchain, run

```sh
lake exe cache get
lake build MathDiscovery
lake env lean guessing-numbers/Proofs.lean
```

This prints the axiom dependencies of the 158 indexed declarations for this paper. The [shared source library](../MathDiscovery/) keeps imports stable across papers.

For an independent build, extract [guessing-numbers.zip](guessing-numbers.zip) in an empty directory. Run `lake exe cache get` and then `python3 -B verify.py` there. The archive includes all 64 local source modules needed by this project.

[All five projects](../README.md) · AI-assisted preprint, awaiting peer review.
