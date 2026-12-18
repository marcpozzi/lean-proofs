# Separating covers

[Paper and example](https://marcospozzi.com/separating-covers/) · [Lean entry point](Proofs.lean) · [Declaration index](Theorems.tsv) · [Standalone Lean project](separating-covers.zip)

## How much does a broken pattern cost?

Two switches can both be off, but they cannot both be on. “A on” conflicts with “A off” and with “B on”. Yet “A off” and “B on” can be true together. This three-statement pattern prevents conflicts from behaving like groups of mutually exclusive answers.

![The middle statement conflicts with both ends, which are compatible. If each statement occurs with probability at least ten percent, the excess is at least 0.01 nats.](../figures/conflicts.png)

Suppose each state reports every true statement, and every pair of distinct states has conflicting statements separating them. Charge $-\ln p$ for reporting a statement of probability $p$. The excess $\Delta$ is the average bill minus the entropy of the state.

If all three statements in such a pattern occur with probability at least $t$, the paper gives **$\Delta \ge t^2$**, with best possible universal coefficient 1. Read it backwards. Below 0.01 nats, statements occurring at least 10% of the time must fall into groups with all conflicts inside groups and none between them.

A separate counting result gives a concrete gap. On 12 vertices, the largest possible number of maximal independent sets of size three is **64**, and the next largest is **60**. Three disjoint four-vertex cliques give 64 choices. One edge between cliques spoils four. The harder part is ruling out 61, 62 and 63 for *every* graph.

**Lean · 1 indexed lemma.** [Moving weight between reports](../MathDiscovery/CoverTransfer.lean#L55) is formalized. The full threshold uses a written proof and exact computations. The counting argument is in the paper.

[Read the paper](https://marcospozzi.com/separating-covers/ThresholdRevised.pdf) · [Run both exact checks](https://marcospozzi.com/separating-covers/ThresholdChecks.zip) · [Instructions](https://marcospozzi.com/separating-covers/)

## Check this paper

From the repository root, using [Elan](https://github.com/leanprover/elan) and the pinned Lean toolchain, run

```sh
lake exe cache get
lake build MathDiscovery
lake env lean separating-covers/Proofs.lean
```

This prints the axiom dependencies of the 1 indexed declaration for this paper. The [shared source library](../MathDiscovery/) keeps imports stable across papers.

For an independent build, extract [separating-covers.zip](separating-covers.zip) in an empty directory. Run `lake exe cache get` and then `python3 -B verify.py` there. The archive includes the local source code needed by this project.

[All five projects](../README.md) · AI-assisted preprint, awaiting peer review.
