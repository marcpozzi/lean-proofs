# Maps to finite groups

[Paper and example](https://marcospozzi.com/finite-group-maps/) · [Lean entry point](Proofs.lean) · [Declaration index](Theorems.tsv) · [Standalone Lean project](finite-group-maps.zip)

## Why is reaching all eight symmetries harder than reaching one?

Take the eight symmetries of a square. Follow corner **A** through a clockwise quarter-turn and a reflection in the vertical axis. Swap the order and A ends up in the opposite corner. Mathematicians call a group where order can matter *nonabelian*.

![Starting with A at top left, rotating clockwise then reflecting leaves A at top left. Reflecting then rotating sends A to bottom right.](../figures/square.png)

Now someone gives you generators and equations. Can you assign a symmetry to each generator so all the equations hold? Sending everything to the identity always works. Two small changes to that question give different complexity classifications.

| What must the assigned elements generate? | For the square | For a fixed finite target in general |
|---|---|---|
| More than the identity | Polynomial time | Polynomial time for solvable groups, NP-complete otherwise |
| The entire target | NP-complete | Polynomial time for abelian groups, NP-complete otherwise |

The square’s group is solvable but nonabelian. **Changing only the coverage requirement** moves it across the boundary. The input that grows is the list of generators and relations. The target always has eight elements in this example.

**Lean · 455 indexed declarations.** Explore the [solvable case](../MathDiscovery/GroupMaps/Decision/Solvable.lean), [hardness reductions](../MathDiscovery/GroupMaps/Decision/SATResult.lean) and [counting modulo prime powers](../MathDiscovery/GroupMaps/PrimePower.lean). The paper explains how the operation counts translate to bit costs.

[Try the square](https://marcospozzi.com/finite-group-maps/) · [Read the paper](https://marcospozzi.com/finite-group-maps/FiniteGroupMaps.pdf)

## Check this paper

From the repository root, using [Elan](https://github.com/leanprover/elan) and the pinned Lean toolchain, run

```sh
lake exe cache get
lake build MathDiscovery
lake env lean finite-group-maps/Proofs.lean
```

This prints the axiom dependencies of the 455 indexed declarations for this paper. The [shared source library](../MathDiscovery/) keeps imports stable across papers.

For an independent build, extract [finite-group-maps.zip](finite-group-maps.zip) in an empty directory. Run `lake exe cache get` and then `python3 -B verify.py` there. The archive includes all 124 local source modules needed by this project.

[All five projects](../README.md) · AI-assisted preprint, awaiting peer review.
