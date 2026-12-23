/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/
import VersoManual
import CslibFrontier.Databases.Relational.Yannakakis

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Finite Relational Queries" =>
%%%
tag := "databases"
%%%

A database relation has finitely many rows even when its columns range over infinite types.
{name}`Cslib.Database.Row` assigns each attribute in a finite schema a value of its column type;
{name}`Cslib.Database.Table` is a finite set of these rows. Different columns can have different
value types. Duplicate rows have no multiplicity: these are set semantics, not SQL bag semantics.

```lean -show
open Cslib.Database
```

# Join and Semijoin
%%%
tag := "relational-joins"
%%%

{name}`Cslib.Database.join` combines pairs that agree on shared attributes.
Its result has the union of the input schemas. {name}`Cslib.Database.mem_join` characterizes
membership independently: both restrictions of a result row must belong to the input tables.
{name}`Cslib.Database.semijoin` only filters the left input, retaining a row when a compatible
right row exists. The result therefore keeps the left schema.

Consider tables on attributes `{0, 1}` and `{1, 2}`. The rows with shared value 20 match, while
the left row with shared value 99 is discarded. Values range over the infinite type `Nat`.

```lean
def leftSchema : Finset Nat := {0, 1}
def rightSchema : Finset Nat := {1, 2}

def leftRow (a b : Nat) : Row (fun _ : Nat => Nat) leftSchema :=
  fun i => if i.val = 0 then a else b

def rightRow (b c : Nat) : Row (fun _ : Nat => Nat) rightSchema :=
  fun i => if i.val = 1 then b else c

def leftTable : Table (fun _ : Nat => Nat) leftSchema :=
  {leftRow 10 20, leftRow 11 99}

def rightTable : Table (fun _ : Nat => Nat) rightSchema :=
  {rightRow 20 30}

example : semijoin leftTable rightTable = {leftRow 10 20} := by
  decide

example : join (semijoin leftTable rightTable) rightTable =
    join leftTable rightTable :=
  join_semijoin_left leftTable rightTable
```

The last proof applies a general identity: filtering away unmatched left rows cannot change the
join result. It does not depend on the particular natural-number values in this example.

An empty right input removes every left row. Disjoint schemas impose no equality conditions,
but a matching right row must still exist. The
[complete test client](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/Databases/Relational.lean)
also checks these cases, nullary schemas, and heterogeneous column types.

# Join Trees and Yannakakis' Algorithm
%%%
tag := "yannakakis"
%%%

Joining many tables in an arbitrary order can build large intermediate results whose rows
disappear later. This motivates the algorithm: when the query has a join tree, semijoins first
remove every input row that contributes to no result. The theorems below concern the rows of the
input tables, not the sizes of intermediate joins.

A {name}`Cslib.Database.JoinTree` is built from single schemas by attaching child subtrees to the
root. Each attachment asks for a proof that attributes shared by the two parts lie in both
endpoint schemas. This is the running-intersection property:
{name}`Cslib.Database.JoinTree.preconnected_bag` shows that the nodes containing a given attribute
form a subgraph that is empty or connected, and
{name}`Cslib.Database.JoinTree.exists_iso_of_isTree` shows that every finite tree
with that property arises this way.

{name}`Cslib.Database.JoinTree.Tables` is the input of a query: one table for each node. It is
built along the tree, and its `table` field reads the table at a node.

```lean
abbrev pair : JoinTree leftSchema (leftSchema ∪ rightSchema) :=
  .attach (.leaf leftSchema) (.leaf rightSchema) (by decide)

def tables : pair.Tables (fun _ => Nat) :=
  .attach (.leaf leftTable) (.leaf {rightRow 20 30, rightRow 50 60})

example : (pair.reduce tables).table (.inl ()) = {leftRow 10 20} := by
  decide

example : (pair.reduce tables).table (.inr ()) = {rightRow 20 30} := by
  decide
```

{name}`Cslib.Database.JoinTree.reduce` filters parents by their children from the leaves up, then
children by their parents from the root down. Here it removes the unmatched row on each side.
{name}`Cslib.Database.JoinTree.mem_evaluate_reduce` states that joining the reduced tables returns
exactly the rows whose restriction to every node lies in that node's input table.
{name}`Cslib.Database.JoinTree.table_reduce` states that the table left at each node after the two
passes is exactly the projection of the full result.

# Source and Scope
%%%
tag := "relational-source"
%%%

The algorithm is due to Yannakakis, *Algorithms for Acyclic Database Schemes* (VLDB 1981). The
statements are this library's own formulation; the paper's text was not consulted. The development
covers full queries, in which every attribute is part of the output, and takes the
join tree as input. It proves correctness only: there is no running-time bound.
