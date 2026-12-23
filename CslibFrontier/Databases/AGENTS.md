# Databases Guide (`CslibFrontier/Databases/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md), and
[policy/taste.md](../../policy/taste.md). For a worked introduction, read the
[Finite Relational Queries](https://www.cslib.io/cslib-frontier/guide/Finite-Relational-Queries/)
chapter.

## Canonical Spines

Declarations are in `Cslib.Database`.

| Sub-area | Module | Key APIs / Headline Results |
|---|---|---|
| Finite relations | [Relational/Basic.lean](Relational/Basic.lean) | `Row`, `Table`, `Compatible`, `project`, `join`, `semijoin`; `mem_join`, `semijoin_eq_project_join`, `join_semijoin_left` |
| Join trees | [Relational/JoinTree.lean](Relational/JoinTree.lean) | `JoinTree`, `JoinTree.bag`, `JoinTree.graph`; `JoinTree.preconnected_bag` (running intersection), `JoinTree.exists_iso_of_isTree` |
| Yannakakis' algorithm | [Relational/Yannakakis.lean](Relational/Yannakakis.lean) | `JoinTree.Tables`, `JoinTree.reduce`, `JoinTree.evaluate`; `JoinTree.mem_evaluate_reduce` (exactly the answers), `JoinTree.table_reduce` (full reducer) |

## Conventions & Scope

- **Sets, not bags:** a `Table` is a `Finset` of rows, so duplicates carry no multiplicity. SQL's
  bag semantics, `NULL` and three-valued logic are a separate development in
  [Languages/SQL/](../Languages/SQL/Query.lean); no theorem connects the two yet.
- **Schemas are in the types:** a `Row D S` gives each attribute `a ∈ S` a value in `D a`. Tables are
  finite, but the value types need not be.
- **Reason by membership:** use `mem_project`, `mem_join`, `mem_semijoin` and `mem_evaluate` instead
  of unfolding the operations.
- **`JoinTree` is separate from tree decompositions:** the module docstring of
  [JoinTree.lean](Relational/JoinTree.lean) explains why. `exists_iso_of_isTree` turns any finite
  tree with running intersection into a `JoinTree`.
- **What is proved:** correctness for full conjunctive queries, where every attribute is in the
  output, with the join tree given as input. Finding a join tree, projecting the answers, running
  time and the sizes of intermediate joins are not covered; do not cite these results for them.

## Golden-Path Exemplars

- **Finite tables checked by `decide`:**
  [Relational.lean](../../CslibFrontierTests/Databases/Relational.lean), including empty tables,
  disjoint schemas and columns of different types.
- **Running the algorithm:** [Yannakakis.lean](../../CslibFrontierTests/Databases/Yannakakis.lean).
  The bodies of `evaluate`, `bottomUp`, `topDown` and `reduce` are not exposed, so this `module` file
  uses `import all` to let `decide` evaluate them.
