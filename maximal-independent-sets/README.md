# Maximal independent sets

[Paper and example](https://marcospozzi.com/maximal-independent-sets/) · [Lean entry point](Proofs.lean) · [Declaration index](Theorems.tsv) · [Standalone Lean project](maximal-independent-sets.zip)

## How many ways can a small set block every other choice?

Pick vertices with no edge between them. The set is **maximal** when you cannot add even one more vertex. In this toy example, neighboring columns connect dots with different letters. Pick all three A’s and check what happens to every other dot.

![Three columns each contain A, B and C. The chosen A vertices are independent. Every unchosen vertex is joined to a chosen A by a highlighted edge.](../figures/maximal.png)

How many such sets of exactly 16 vertices can a triangle-free graph on $n$ vertices have? A conjectured upper bound grew like $n^8$. The paper proposes examples with **at least $n^{10-o(1)}$** such sets, contradicting that prediction.

The bridge back to the guessing game is recovery. Replace letters with vectors and start with many assignments in which each vector is determined by its neighbors. Fix certain inner products along edges. Those pairwise checks rule out every alternative at a single position. This turns recoverable messages into maximal sets. The little diagram illustrates blocking only. The large count comes from the vector construction.

**Lean · 2 indexed lemmas.** [Local maximality](../MathDiscovery/FrozenReports.lean#L48) and its [profile formulation](../MathDiscovery/FrozenReports.lean#L71) exclude a compatible replacement. The graph construction and asymptotic count have written proofs.

[See the 16-part example](https://marcospozzi.com/maximal-independent-sets/) · [Read the argument on pages 2–3](https://marcospozzi.com/maximal-independent-sets/FrozenReports.pdf#page=2)

## Check this paper

From the repository root, using [Elan](https://github.com/leanprover/elan) and the pinned Lean toolchain, run

```sh
lake exe cache get
lake build MathDiscovery
lake env lean maximal-independent-sets/Proofs.lean
```

This prints the axiom dependencies of the 2 indexed declarations for this paper. The [shared source library](../MathDiscovery/) keeps imports stable across papers.

For an independent build, extract [maximal-independent-sets.zip](maximal-independent-sets.zip) in an empty directory. Run `lake exe cache get` and then `python3 -B verify.py` there. The archive includes the local source code needed by this project.

[All five projects](../README.md) · AI-assisted preprint, awaiting peer review.
