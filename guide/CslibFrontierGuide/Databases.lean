/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/
import VersoManual
import CslibFrontier.Databases.Relational.Basic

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
