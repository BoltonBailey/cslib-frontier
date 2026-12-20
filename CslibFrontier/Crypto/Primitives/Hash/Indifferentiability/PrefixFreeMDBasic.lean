/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PlainMD
public import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding

/-!
# Prefix-Free Merkle–Damgård Foundations

This module defines the prefix-free Merkle–Damgård construction (`prefixFreeMDConstruction`), its
explicit tree-tracking simulator (`MDIndiffSimState`, `simPrefixFreeMD`), the compression-call cost
model (`mdIndiffCost`, `mdIndiffCountH`, `mdIndiffCountP`, `mdIndiffPayloadLenLe`), and the
simulator per-call query bound (`simPrefixFreeMD_queryBounded`).

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers and simulators are arbitrary
  probabilistic oracle programs with no computational runtime bounds.
* **Simulator query bound (no runtime bound):** `simPrefixFreeMD` is `noncomputable` and carries no
  computational runtime bound; `simPrefixFreeMD_queryBounded` certifies only
  `(simPrefixFreeMD iv pfInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query **per
  `P`-call**, ignoring private uniform draws).
* **Citation status (unregistered step):** `[CoronDodisMalinaudPuniya2005]` is cited as background
  from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected locally, so
  internal theorem, section, and page locators or `CslibFrontierResults/` entries are omitted
  (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.prefixFreeMDConstruction`: oracle prefix-free Merkle–Damgård construction.
* `Cslib.Crypto.MDIndiffSimState`, `Cslib.Crypto.simPrefixFreeMD`: tree-tracking simulator.
* `Cslib.Crypto.mdIndiffCost`: compression-call cost model
  (`H(m) ↦ (pf m).length`, `P(h, b) ↦ 1`).
* `Cslib.Crypto.mdIndiffCountH`, `Cslib.Crypto.mdIndiffCountP`,
  `Cslib.Crypto.mdIndiffPayloadLenLe`: hash/primitive query counters and block-length predicate.

## Main results

* `Cslib.Crypto.simPrefixFreeMD_queryBounded`: `simPrefixFreeMD` makes at most `1` `F`-query per
  `P`-call.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.PRF

/-! ### Construction, simulator, query bound, and cost model -/

/-- Prefix-free Merkle–Damgård construction: apply prefix-free encoding `pf : M → List B`
and iterate the compression oracle from `iv`. -/
@[expose] def prefixFreeMDConstruction {M H B : Type} (iv : H) (pf : M → List B) :
    IndiffConstruction M H (H × B) H :=
  fun m => mdIter iv (pf m)

/-- State of the tree-tracking simulator `simPrefixFreeMD`: recorded compression table `table`
and partial path map `tree` assigning block sequences to reachable non-leaf chaining values. -/
structure MDIndiffSimState (H B : Type) where
  /-- Recorded compression input-output pairs. -/
  table : List ((H × B) × H)
  /-- Path label for each non-leaf node reachable from `iv`. -/
  tree : H → Option (List B)

/-- Explicit tree-tracking simulator (`noncomputable`, with no computational runtime bound) for
prefix-free Merkle–Damgård: on a fresh compression query `(h, b)`, if `h` lies in the tree with
prefix `pref` and `pfInv (pref ++ [b]) = some m`, query `F(m)`; otherwise sample a fresh uniform
digest `y ← U_H` and extend `tree` when `h` was in `tree`. -/
@[expose] noncomputable def simPrefixFreeMD {M H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) : IndiffSimulator M H (H × B) H where
  State := MDIndiffSimState H B
  init := ⟨[], fun h => if h = iv then some [] else none⟩
  sim p st :=
    match st.table.lookup p with
    | some y => pure (y, st)
    | none =>
      match st.tree p.1 with
      | some pref =>
        let blks := pref ++ [p.2]
        match pfInv blks with
        | some m => do
          let y ← ProbOracleComp.query (spec := fun _ : M => H) m
          pure (y, ⟨(p, y) :: st.table, st.tree⟩)
        | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          let tree' := match st.tree y with
            | some _ => st.tree
            | none => Function.update st.tree y (some blks)
          pure (y, ⟨(p, y) :: st.table, tree'⟩)
      | none => do
        let y ← ProbOracleComp.sample (ProbComp.uniform H)
        pure (y, ⟨(p, y) :: st.table, st.tree⟩)

/-- `simPrefixFreeMD` makes at most `1` ideal-functionality `F`-query per `P`-call, ignoring
private coin draws (with no computational runtime bound). -/
theorem simPrefixFreeMD_queryBounded {M H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pfInv : List B → Option M) :
    (simPrefixFreeMD iv pfInv).QueryBounded 1 := by
  intro p (st : MDIndiffSimState H B)
  dsimp only [simPrefixFreeMD]
  split
  · exact .pure _ 1
  · split
    · split
      · exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : M => H) _).bind
          fun y => .pure (y, _) 0
      · exact ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => H)
          (ProbComp.uniform H)).bind fun y => .pure (y, _) 0).mono (by decide)
    · exact ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => H)
        (ProbComp.uniform H)).bind fun y => .pure (y, _) 0).mono (by decide)

/-- Compression-call cost of each distinguisher query in prefix-free Merkle–Damgård:
each `H(m)` call costs `(pf m).length` compression calls, and each `P(h, b)` call costs `1`. -/
@[expose] def mdIndiffCost {M H B : Type} (pf : M → List B) : M ⊕ (H × B) → ℕ
  | .inl m => (pf m).length
  | .inr _ => 1

/-! ### Instantiation with `Cslib.Crypto.PRF.stopBitEncode` -/

/-- Cost function counting hash queries (`H`) in an indifferentiability distinguisher. -/
@[expose] def mdIndiffCountH {HQuery PQuery : Type} : HQuery ⊕ PQuery → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost function counting primitive queries (`P`) in an indifferentiability distinguisher. -/
@[expose] def mdIndiffCountP {HQuery PQuery : Type} : HQuery ⊕ PQuery → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Query predicate bounding the block length of every nonempty payload hash query by `L`. -/
@[expose] def mdIndiffPayloadLenLe {n : ℕ} {PQuery : Type} (L : ℕ) :
    {m : List (BitString n) // m ≠ []} ⊕ PQuery → Prop
  | .inl m => m.val.length ≤ L
  | .inr _ => True

end Cslib.Crypto
