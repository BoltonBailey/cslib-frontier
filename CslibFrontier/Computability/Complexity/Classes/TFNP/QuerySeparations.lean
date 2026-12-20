/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.PFunctor.Basic
public import CslibFrontier.Foundations.Data.PFunctor.Free.Depth
public import CslibFrontier.Foundations.Data.PFunctor.Free.Eval
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Lonely
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Mod3Tseitin

import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.FunctionalPigeonhole
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Field.ZMod

/-!
# Black-box `TFNP` query separations via Nullstellensatz degree

This module formalizes black-box query reductions to canonical `TFNP` subclasses using
`(PFunctor.monomial Q R).FreeM` query trees, together with direct query-decision-tree to
Nullstellensatz simulations and explicit linear query-depth separations:

- **`PPA^{dt} ⊄ PPAD^{dt}`**: the partner-oracle `Lonely_{2m+1}` problem ([BeameEtAl1998, §2.5])
  admits a depth-`1` black-box `PPA` reduction on `2 * (2 * m + 1)` vertices
  (`exists_blackBoxPPAReduction_lonely`), while every black-box `PPAD` reduction solving
  `Lonely_{2m+1}` has query depth `d` satisfying `m ≤ 5 * d` (`lonely_ppad_depth_lower_bound`),
  proved by compiling `PPAD^{dt}` to `NS(ℚ)` refutations of `lonelyPolys m ℚ` of degree
  `≤ 5 * d + 1` (`ns_refutableInDegree_lonelyPolys_of_ppad`, following the flow-telescoping
  observation of [GoosKamathRobereSokolov2019, §4.2, Remark 9]; cf. [BeameEtAl1998, §3.1,
  Theorem 3] for the type-2 non-reducibility of `LONELY` to `PIGEON`).
- **`PPP^{dt} ⊄ PPAD^{dt}`**: the function-oracle pigeonhole problem `Pigeon(n + 1, n)`
  ([BeameEtAl1998, §2.2 & §3.2]) admits a depth-`1` black-box `PPP` reduction on `n + 1` vertices
  (`exists_blackBoxPPPReduction_pigeon`), while every black-box `PPAD` reduction solving
  `Pigeon(n + 1, n)` (`n ≥ 2`) has query depth `d` satisfying `n + 1 ≤ 5 * d`
  (`pigeon_ppad_depth_lower_bound`), proved by compiling `PPAD^{dt}` to `NS(ℚ)` refutations of
  `algFPHP (n + 1) n ℚ` (`ns_refutableInDegree_algFPHP_of_ppad`) and applying
  `NS.not_refutableInDegree_algFPHP` (cf. [BeameEtAl1998, §3.2] for the type-2 separation of
  `PIGEON` from `SINK`).
- **`PPA_3^{dt} ⊄ PPA^{dt}`**: any black-box `PPA` reduction of depth `d` solving a CNF search
  problem `φ` with duplicate-free clause variables compiles to an `NS(K)` refutation of degree at
  most `7 * d` over any characteristic-`2` commutative ring `K`
  (`ns_refutableInDegree_cnf_of_ppa`, formalizing the simulation direction of
  [GoosKamathRobereSokolov2019, §1.3, Theorem 4]; the converse `NS`-to-`PPA^{dt}` direction is not
  proved here). Applied to `CNF.mod3TseitinFormula` on `Multigraph.exists_expander`, `Mod3Tseitin`
  admits a constant-depth (`≤ 240`) canonical degree-`3` black-box `PPA_3` reduction on
  `n * max 1 k` vertices (`exists_blackBoxPPA3Reduction_mod3Tseitin`, whose totality is proved in
  `BlackBoxPPA3Reduction.exists_solution`), while every black-box `PPA` reduction requires depth
  `d` satisfying `n ≤ 126000 * d` (`exists_expander_mod3Tseitin_ppa_depth_lower_bound`).

## Main definitions

- `Cslib.Complexity.ppaEdge`, `Cslib.Complexity.ppaOddDeg`: reciprocated undirected edge and
  odd-degree predicates for a degree-`≤ 2` query-tree graph.
- `Cslib.Complexity.ppa3ActiveWeight`: oriented `ZMod 3` port weight on a reciprocated edge of a
  degree-`3` query-tree port graph.
- `Cslib.Complexity.BlackBoxPPADReduction`, `Cslib.Complexity.BlackBoxPPAReduction`,
  `Cslib.Complexity.BlackBoxPPPReduction`, `Cslib.Complexity.BlackBoxPPA3Reduction`: black-box
  query reductions to `EndOfLine`, `Leaf`, `Pigeon`, and canonical degree-`3` `Mod3Flow`.
- `Cslib.Complexity.lonelyQueryProblem`, `Cslib.Complexity.pigeonQueryProblem`,
  `Cslib.Complexity.cnfQueryProblem`: the three black-box total search problems.

## Main results

- `Cslib.Complexity.BlackBoxPPA3Reduction.sum_activeWeight_eq_zero`,
  `Cslib.Complexity.BlackBoxPPA3Reduction.exists_solution`: totality of `BlackBoxPPA3Reduction`.
- `Cslib.Complexity.ns_refutableInDegree_lonelyPolys_of_ppad`,
  `Cslib.Complexity.lonely_ppad_depth_lower_bound`,
  `Cslib.Complexity.exists_blackBoxPPAReduction_lonely`.
- `Cslib.Complexity.ns_refutableInDegree_algFPHP_of_ppad`,
  `Cslib.Complexity.pigeon_ppad_depth_lower_bound`,
  `Cslib.Complexity.exists_blackBoxPPPReduction_pigeon`.
- `Cslib.Complexity.ns_refutableInDegree_cnf_of_ppa`,
  `Cslib.Complexity.mod3Tseitin_ppa_depth_lower_bound`,
  `Cslib.Complexity.exists_expander_mod3Tseitin_ppa_depth_lower_bound`,
  `Cslib.Complexity.exists_blackBoxPPA3Reduction_mod3Tseitin`.

## References

* [P. Beame, S. Cook, J. Edmonds, R. Impagliazzo, T. Pitassi, *The Relative Complexity of NP
  Search Problems*, J. Comput. Syst. Sci. 57(1), 3–19 (author copy `NPsearch.ps`, §2.2, §2.5,
  §3.1–§3.3)][BeameEtAl1998]
* [M. Göös, P. Kamath, R. Robere, D. Sokolov, *Adventures in Monotone Complexity and TFNP*,
  ITCS 2019, LIPIcs 124, 38:1–38:19, §1.3 Theorem 4 & §4.2 Remark 9][GoosKamathRobereSokolov2019]
-/

public section

namespace Cslib.Complexity

open MvPolynomial Cslib.Logic.PL Cslib.Logic.PL.Algebraic
open Cslib.ForMathlib.PFunctor.FreeM

/-! ### Black-box `TFNP` reductions -/

/-- A **black-box `PPAD` reduction** of query depth at most `d` solving `Problem`: each vertex
`v : Fin numVerts` has predecessor, successor, and solution-decoding query trees of depth `≤ d`,
and every `EndOfLine` solution relative to `0 : Fin numVerts` decodes to a valid solution. -/
structure BlackBoxPPADReduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices in the target directed `EndOfLine` graph (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`, ensuring the canonical source `0 : Fin numVerts` exists. -/
  numVerts_pos : 0 < numVerts
  /-- Predecessor query tree for each vertex. -/
  pred : Fin numVerts → (PFunctor.monomial Q R).FreeM (Fin numVerts)
  /-- Successor query tree for each vertex. -/
  succ : Fin numVerts → (PFunctor.monomial Q R).FreeM (Fin numVerts)
  /-- Solution-decoding query tree for each vertex. -/
  decode : Fin numVerts → (PFunctor.monomial Q R).FreeM Sol
  /-- Depth bound on predecessor trees. -/
  pred_depth : ∀ v, depth (pred v) ≤ d
  /-- Depth bound on successor trees. -/
  succ_depth : ∀ v, depth (succ v) ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ v, depth (decode v) ≤ d
  /-- Soundness: every unbalanced vertex (or source with no active outgoing edge) decodes to a
  solution of `Problem`. -/
  sound : ∀ (oracle : Q → R) (v : Fin numVerts),
    (let v₀ : Fin numVerts := ⟨0, numVerts_pos⟩
     let p (u : Fin numVerts) := PFunctor.FreeM.eval oracle (pred u)
     let s (u : Fin numVerts) := PFunctor.FreeM.eval oracle (succ u)
     let hasIn := v ≠ v₀ ∧ p v ≠ v ∧ s (p v) = v
     let hasOut := s v ≠ v ∧ s v ≠ v₀ ∧ p (s v) = v
     (v = v₀ ∧ ¬ hasOut) ∨ (v ≠ v₀ ∧ hasIn ≠ hasOut)) →
    Problem oracle (PFunctor.FreeM.eval oracle (decode v))

-- Non-vacuity and boundary witness for `BlackBoxPPADReduction`: depth-`1` oracle-reading reduction
-- for canonical black-box `EndOfLine` on `Fin (n + 2)` and a `3`-vertex path `0 → 1 → 2` showing
-- that source `0` and balanced interior vertex `1` fail the `sound` premise while sink `2` holds.
private example :
    let endOfLine (n : ℕ) (oracle : Fin (n + 2) → Fin (n + 2) × Fin (n + 2))
        (v : Fin (n + 2)) : Prop :=
      let p u := (oracle u).1
      let s u := (oracle u).2
      let hasIn := v ≠ 0 ∧ p v ≠ v ∧ s (p v) = v
      let hasOut := s v ≠ v ∧ s v ≠ 0 ∧ p (s v) = v
      (v = 0 ∧ ¬ hasOut) ∨ (v ≠ 0 ∧ hasIn ≠ hasOut)
    let mkRed (n : ℕ) : BlackBoxPPADReduction (Fin (n + 2)) (Fin (n + 2) × Fin (n + 2))
        (Fin (n + 2)) (endOfLine n) 1 := {
      numVerts := n + 2
      numVerts_pos := Nat.succ_pos _
      pred := fun u => .liftBind u fun r => .pure r.1
      succ := fun u => .liftBind u fun r => .pure r.2
      decode := fun u => .pure u
      pred_depth := fun _ => depth_liftBind_le fun _ => Nat.zero_le _
      succ_depth := fun _ => depth_liftBind_le fun _ => Nat.zero_le _
      decode_depth := fun _ => Nat.zero_le _
      sound := fun _ _ h => h }
    let path3 : Fin 3 → Fin 3 × Fin 3
      | 0 => (0, 1)
      | 1 => (0, 2)
      | 2 => (1, 2)
    (∀ n u, depth ((mkRed n).pred u) = 1 ∧ depth ((mkRed n).succ u) = 1) ∧
      (∀ n oracle u, PFunctor.FreeM.eval oracle ((mkRed n).pred u) = (oracle u).1 ∧
        PFunctor.FreeM.eval oracle ((mkRed n).succ u) = (oracle u).2) ∧
      (¬ endOfLine 1 path3 0 ∧ ¬ endOfLine 1 path3 1 ∧ endOfLine 1 path3 2) := by
  intro endOfLine mkRed path3
  refine ⟨fun _ _ => by simp [mkRed, depth], fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  simp [endOfLine, path3]

/-- Whether vertices `u` and `w` share a reciprocated undirected edge in a degree-`≤ 2`
query-tree graph under `oracle`. -/
@[expose] def ppaEdge {Q R : Type*} {numVerts : ℕ}
    (nbr₁ nbr₂ : Fin numVerts → (PFunctor.monomial Q R).FreeM (Fin numVerts))
    (oracle : Q → R) (u w : Fin numVerts) : Bool :=
  let n₁ (z : Fin numVerts) := PFunctor.FreeM.eval oracle (nbr₁ z)
  let n₂ (z : Fin numVerts) := PFunctor.FreeM.eval oracle (nbr₂ z)
  decide (u ≠ w ∧ (n₁ u = w ∨ n₂ u = w) ∧ (n₁ w = u ∨ n₂ w = u))

/-- Whether vertex `v` has odd degree in the reciprocated degree-`≤ 2` graph under `oracle`. -/
@[expose] def ppaOddDeg {Q R : Type*} {numVerts : ℕ}
    (nbr₁ nbr₂ : Fin numVerts → (PFunctor.monomial Q R).FreeM (Fin numVerts))
    (oracle : Q → R) (v : Fin numVerts) : Bool :=
  let n₁ := PFunctor.FreeM.eval oracle (nbr₁ v)
  let n₂ := PFunctor.FreeM.eval oracle (nbr₂ v)
  ppaEdge nbr₁ nbr₂ oracle v n₁ != (ppaEdge nbr₁ nbr₂ oracle v n₂ && decide (n₂ ≠ n₁))

/-- A **black-box `PPA` reduction** of query depth at most `d` solving `Problem`: each vertex
`v : Fin numVerts` has two neighbor trees and a decoding tree of depth `≤ d`, and every `Leaf`
solution relative to `0 : Fin numVerts` decodes to a valid solution. -/
structure BlackBoxPPAReduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices in the target undirected degree-`≤ 2` graph (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`, ensuring the canonical vertex `0 : Fin numVerts` exists. -/
  numVerts_pos : 0 < numVerts
  /-- First neighbor query tree for each vertex. -/
  nbr₁ : Fin numVerts → (PFunctor.monomial Q R).FreeM (Fin numVerts)
  /-- Second neighbor query tree for each vertex. -/
  nbr₂ : Fin numVerts → (PFunctor.monomial Q R).FreeM (Fin numVerts)
  /-- Solution-decoding query tree for each vertex. -/
  decode : Fin numVerts → (PFunctor.monomial Q R).FreeM Sol
  /-- Depth bound on first neighbor trees. -/
  nbr₁_depth : ∀ v, depth (nbr₁ v) ≤ d
  /-- Depth bound on second neighbor trees. -/
  nbr₂_depth : ∀ v, depth (nbr₂ v) ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ v, depth (decode v) ≤ d
  /-- Soundness: every `Leaf` solution (even-degree `0` or odd-degree `v ≠ 0`) decodes to a
  solution of `Problem`. -/
  sound : ∀ (oracle : Q → R) (v : Fin numVerts),
    (ppaOddDeg nbr₁ nbr₂ oracle v == decide (v ≠ ⟨0, numVerts_pos⟩)) = true →
    Problem oracle (PFunctor.FreeM.eval oracle (decode v))

/-- A **black-box `PPP` reduction** of query depth at most `d` solving `Problem`: each vertex
`v : Fin numVerts` has a pigeonhole map query tree of depth `≤ d`, and every preimage of `0` or
collision `(u, v)` decodes to a valid solution. -/
structure BlackBoxPPPReduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices in the target pigeonhole map (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`, ensuring the distinguished hole `0 : Fin numVerts` exists. -/
  numVerts_pos : 0 < numVerts
  /-- Pigeonhole map query tree for each vertex. -/
  mapTree : Fin numVerts → (PFunctor.monomial Q R).FreeM (Fin numVerts)
  /-- Solution-decoding query tree for a pair of vertices. -/
  decode : Fin numVerts → Fin numVerts → (PFunctor.monomial Q R).FreeM Sol
  /-- Depth bound on pigeonhole map trees. -/
  mapTree_depth : ∀ v, depth (mapTree v) ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ u v, depth (decode u v) ≤ d
  /-- Soundness: every preimage of `0` or collision decodes to a solution of `Problem`. -/
  sound : ∀ (oracle : Q → R) (u v : Fin numVerts),
    (PFunctor.FreeM.eval oracle (mapTree u) = ⟨0, numVerts_pos⟩ ∨
      (u ≠ v ∧ PFunctor.FreeM.eval oracle (mapTree u) = PFunctor.FreeM.eval oracle (mapTree v))) →
    Problem oracle (PFunctor.FreeM.eval oracle (decode u v))

/-- The active oriented `ZMod 3` weight on port `(u, j)` of a degree-`3` port graph under `oracle`:
the declared port weight when the target port is distinct and reciprocates with opposite weight,
and `0` otherwise. -/
@[expose] def ppa3ActiveWeight {Q R : Type*} {numVerts : ℕ}
    (portTarget : Fin numVerts → Fin 3 → (PFunctor.monomial Q R).FreeM (Fin numVerts × Fin 3))
    (portWeight : Fin numVerts → Fin 3 → (PFunctor.monomial Q R).FreeM (ZMod 3))
    (oracle : Q → R) (u : Fin numVerts) (j : Fin 3) : ZMod 3 :=
  let tgt := PFunctor.FreeM.eval oracle (portTarget u j)
  let c := PFunctor.FreeM.eval oracle (portWeight u j)
  if tgt ≠ (u, j) ∧ PFunctor.FreeM.eval oracle (portTarget tgt.1 tgt.2) = (u, j) ∧
      PFunctor.FreeM.eval oracle (portWeight tgt.1 tgt.2) = -c then c else 0

private theorem ppa3ActiveWeight_eq {Q R : Type*} {numVerts : ℕ}
    {pt : Fin numVerts → Fin 3 → (PFunctor.monomial Q R).FreeM (Fin numVerts × Fin 3)}
    {pw : Fin numVerts → Fin 3 → (PFunctor.monomial Q R).FreeM (ZMod 3)}
    {oracle : Q → R} {u u' : Fin numVerts} {j j' : Fin 3} {c : ZMod 3}
    (htgt : PFunctor.FreeM.eval oracle (pt u j) = (u', j'))
    (hwt : PFunctor.FreeM.eval oracle (pw u j) = c)
    (hne : (u', j') ≠ (u, j))
    (hbt : PFunctor.FreeM.eval oracle (pt u' j') = (u, j))
    (hbw : PFunctor.FreeM.eval oracle (pw u' j') = -c) :
    ppa3ActiveWeight pt pw oracle u j = c := by
  dsimp only [ppa3ActiveWeight]; rw [htgt, hwt, hbt, hbw, ite_eq_left ⟨hne, rfl, rfl⟩]

/-- A **black-box `PPA_3` reduction** of query depth at most `d` solving `Problem`: a canonical
degree-`3` (`Fin 3` ports per vertex) `ZMod 3`-weighted multigraph on `Fin numVerts` where every
vertex whose net active `ZMod 3` divergence differs from `if v = 0 then 1 else 0` decodes to a
valid solution. Because the port degree is fixed to `3`, verifying a vertex's divergence uses at
most `12 * d` oracle queries. -/
structure BlackBoxPPA3Reduction (Q R Sol : Type*) (Problem : (Q → R) → Sol → Prop)
    (d : ℕ) [Fintype R] where
  /-- Number of vertices (`≥ 1`). -/
  numVerts : ℕ
  /-- Positivity of `numVerts`. -/
  numVerts_pos : 0 < numVerts
  /-- Target port `(w, j')` referenced by port `(u, j)` (`j : Fin 3`). -/
  portTarget : Fin numVerts → Fin 3 → (PFunctor.monomial Q R).FreeM (Fin numVerts × Fin 3)
  /-- Oriented `ZMod 3` weight declared on port `(u, j)` (`j : Fin 3`). -/
  portWeight : Fin numVerts → Fin 3 → (PFunctor.monomial Q R).FreeM (ZMod 3)
  /-- Solution-decoding query tree for each vertex. -/
  decode : Fin numVerts → (PFunctor.monomial Q R).FreeM Sol
  /-- Depth bound on port-target trees. -/
  portTarget_depth : ∀ v j, depth (portTarget v j) ≤ d
  /-- Depth bound on port-weight trees. -/
  portWeight_depth : ∀ v j, depth (portWeight v j) ≤ d
  /-- Depth bound on decoding trees. -/
  decode_depth : ∀ v, depth (decode v) ≤ d
  /-- Soundness: every vertex with unexpected `ZMod 3` divergence decodes to a solution. -/
  sound : ∀ (oracle : Q → R) (v : Fin numVerts),
    (∑ j : Fin 3, ppa3ActiveWeight portTarget portWeight oracle v j) ≠
      (if v = ⟨0, numVerts_pos⟩ then 1 else 0) →
    Problem oracle (PFunctor.FreeM.eval oracle (decode v))

namespace BlackBoxPPA3Reduction

/-- Active oriented port weights pair up with opposite signs, so their total sum in `ZMod 3` is
always `0`. -/
theorem sum_activeWeight_eq_zero {Q R Sol : Type*} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    [Fintype R] (red : BlackBoxPPA3Reduction Q R Sol Problem d) (oracle : Q → R) :
    ∑ u : Fin red.numVerts, ∑ j : Fin 3,
      ppa3ActiveWeight red.portTarget red.portWeight oracle u j = 0 := by
  let tgt (p : Fin red.numVerts × Fin 3) := PFunctor.FreeM.eval oracle (red.portTarget p.1 p.2)
  let wt (p : Fin red.numVerts × Fin 3) := PFunctor.FreeM.eval oracle (red.portWeight p.1 p.2)
  let act (p : Fin red.numVerts × Fin 3) : Prop :=
    tgt p ≠ p ∧ tgt (tgt p) = p ∧ wt (tgt p) = -wt p
  let inv (p : Fin red.numVerts × Fin 3) := if act p then tgt p else p
  have hact_tgt : ∀ {p}, act p → act (tgt p) := fun {p} ⟨hne, hback, hwt⟩ =>
    ⟨hback.symm ▸ hne.symm, by rw [hback], by rw [hback, hwt, neg_neg]⟩
  have hinv_invol : Function.Involutive inv := fun p => by
    dsimp only [inv]
    split_ifs with hp htp
    · rcases hp with ⟨_, hback, _⟩; exact hback
    · exact absurd (hact_tgt hp) htp
    · rfl
  have hw_inv : ∀ p, ppa3ActiveWeight red.portTarget red.portWeight oracle (inv p).1 (inv p).2 =
      -ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2 := fun p => by
    dsimp only [inv, ppa3ActiveWeight]
    change (if act (if act p then tgt p else p) then wt (if act p then tgt p else p) else 0) =
      -(if act p then wt p else 0)
    split_ifs with hp htp
    · rcases hp with ⟨_, _, hwt⟩; exact hwt
    · exact absurd (hact_tgt hp) htp
    · simp
  have hsum_neg : (∑ p : Fin red.numVerts × Fin 3,
        ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2) =
      -(∑ p : Fin red.numVerts × Fin 3,
        ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2) := by
    calc ∑ p : Fin red.numVerts × Fin 3,
          ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2
        = ∑ p : Fin red.numVerts × Fin 3,
            ppa3ActiveWeight red.portTarget red.portWeight oracle (inv p).1 (inv p).2 :=
          (Equiv.sum_comp hinv_invol.toPerm fun p =>
            ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2).symm
      _ = ∑ p : Fin red.numVerts × Fin 3,
            -ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2 :=
          Finset.sum_congr rfl fun p _ => hw_inv p
      _ = -(∑ p : Fin red.numVerts × Fin 3,
            ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2) := by
          rw [Finset.sum_neg_distrib]
  rw [← Fintype.sum_prod_type']
  have h3 : (3 : ZMod 3) = 0 := rfl
  linear_combination
    (∑ p : Fin red.numVerts × Fin 3,
      ppa3ActiveWeight red.portTarget red.portWeight oracle p.1 p.2) * h3 - hsum_neg

/-- **Totality of `BlackBoxPPA3Reduction`**: for every oracle, the net `ZMod 3` divergence sums to
`0 ≠ 1`, so some vertex has unexpected divergence and decodes to a valid solution of `Problem`. -/
theorem exists_solution {Q R Sol : Type*} {Problem : (Q → R) → Sol → Prop} {d : ℕ} [Fintype R]
    (red : BlackBoxPPA3Reduction Q R Sol Problem d) (oracle : Q → R) :
    ∃ v : Fin red.numVerts, Problem oracle (PFunctor.FreeM.eval oracle (red.decode v)) := by
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  have hne : ∃ v : Fin red.numVerts,
      (∑ j : Fin 3, ppa3ActiveWeight red.portTarget red.portWeight oracle v j) ≠
        (if v = v₀ then 1 else 0) := by
    by_contra hall
    push Not at hall
    have h01 : (0 : ZMod 3) = 1 := by
      calc (0 : ZMod 3)
          = ∑ u : Fin red.numVerts, ∑ j : Fin 3,
              ppa3ActiveWeight red.portTarget red.portWeight oracle u j :=
            (red.sum_activeWeight_eq_zero oracle).symm
        _ = ∑ u : Fin red.numVerts, (if u = v₀ then (1 : ZMod 3) else 0) :=
            Finset.sum_congr rfl fun u _ => hall u
        _ = 1 := by simp
    exact zero_ne_one h01
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, red.sound oracle v hv⟩

end BlackBoxPPA3Reduction

/-! ### The three canonical black-box search problems -/

/-- **Partner-oracle `Lonely_{2m+1}`** [BeameEtAl1998, §2.5]: given a partner map
`f : Fin (2 * m + 1) → Fin (2 * m + 1)`, find a vertex `u` that is not properly paired in a
matching involution (`f u = u` or `f (f u) ≠ u`). -/
@[expose] def lonelyQueryProblem (m : ℕ) (f : Fin (2 * m + 1) → Fin (2 * m + 1))
    (u : Fin (2 * m + 1)) : Prop :=
  f u = u ∨ f (f u) ≠ u

/-- **Function-oracle `Pigeon(n + 1, n)`** [BeameEtAl1998, §2.2 & §3.2]: given
`f : Fin (n + 1) → Fin n`, find two distinct pigeons colliding in the same hole. -/
@[expose] def pigeonQueryProblem (n : ℕ) (f : Fin (n + 1) → Fin n)
    (p : Fin (n + 1) × Fin (n + 1)) : Prop :=
  p.1 ≠ p.2 ∧ f p.1 = f p.2

/-- **CNF search problem `SearchCNF φ`** [GoosKamathRobereSokolov2019, §1.3]: given a Boolean
assignment `x : σ → Bool`, find a clause of `φ` falsified by `x`. -/
@[expose] def cnfQueryProblem {σ : Type*} (φ : CNF σ) (x : σ → Bool) (c : Clause σ) : Prop :=
  c ∈ φ ∧ c.eval x = false

/-! ### Shared polynomial-indicator and Nullstellensatz combinator infrastructure -/

section IndicatorInfrastructure

variable {Q R V K : Type*} [Fintype R] [CommRing K]

private abbrev HasNS (F : List (MvPolynomial V K)) (d : ℕ) (p : MvPolynomial V K) : Prop :=
  ∃ P, NS.IsProof F P p ∧ NS.degree F P ≤ d

private theorem HasNS.zero (F : List (MvPolynomial V K)) (d : ℕ) : HasNS F d 0 :=
  ⟨fun _ => 0, NS.IsProof.zero F, by simp [NS.degree_zero]⟩

private theorem HasNS.mono {F : List (MvPolynomial V K)} {d d' : ℕ} {p : MvPolynomial V K}
    (h : HasNS F d p) (hle : d ≤ d') : HasNS F d' p :=
  let ⟨P, hP, hPd⟩ := h; ⟨P, hP, hPd.trans hle⟩

private theorem HasNS.add {F : List (MvPolynomial V K)} {d : ℕ} {p q : MvPolynomial V K}
    (hp : HasNS F d p) (hq : HasNS F d q) : HasNS F d (p + q) := by
  obtain ⟨P, hP, hPd⟩ := hp; obtain ⟨Q, hQ, hQd⟩ := hq
  exact ⟨fun i => P i + Q i, hP.add hQ, (NS.degree_add_le F P Q).trans (max_le hPd hQd)⟩

private theorem HasNS.mul_left {F : List (MvPolynomial V K)} {d d' : ℕ} {p : MvPolynomial V K}
    (q : MvPolynomial V K) (hp : HasNS F d p) (hle : d + q.totalDegree ≤ d') :
    HasNS F d' (q * p) := by
  obtain ⟨P, hP, hPd⟩ := hp
  exact ⟨fun i => q * P i, hP.mul_left q,
    (NS.degree_mul_left_le F q P).trans ((Nat.add_le_add_right hPd _).trans hle)⟩

private theorem HasNS.sum {ι : Type*} {F : List (MvPolynomial V K)} {d : ℕ} (s : Finset ι)
    {p : ι → MvPolynomial V K} (h : ∀ t ∈ s, HasNS F d (p t)) : HasNS F d (∑ t ∈ s, p t) := by
  classical
  choose P hP hPd using fun t : s => h t.val t.property
  refine ⟨fun i => ∑ t ∈ s.attach, P t i, ?_, NS.degree_sum_le F s.attach P fun t _ => hPd t⟩
  exact (NS.IsProof.sum s.attach fun t _ => hP t).trans (Finset.sum_attach s p)

private theorem exists_mul_eq_prod_of_nodup_subset {α : Type*} (f : α → MvPolynomial V K)
    (hf : ∀ a, (f a).totalDegree ≤ 1) :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ a ∈ L₁, a ∈ L₂) →
      ∃ q : MvPolynomial V K, q.totalDegree + L₁.length ≤ L₂.length ∧
        (L₂.map f).prod = (L₁.map f).prod * q := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ _
    refine ⟨(L₂.map f).prod, ?_, by simp⟩
    have hsum : ∀ L : List α, ((L.map f).map MvPolynomial.totalDegree).sum ≤ L.length := fun L => by
      induction L with
      | nil => simp
      | cons a L ih => simpa [Nat.add_comm] using Nat.add_le_add (hf a) ih
    simpa using (MvPolynomial.totalDegree_list_prod (L₂.map f)).trans (hsum L₂)
  | cons a L₁ ih =>
    intro L₂ hnd hsub
    rw [List.nodup_cons] at hnd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub a (List.mem_cons_self ..))
    have hsub' : ∀ b ∈ L₁, b ∈ pre ++ post := fun b hb => by
      have hb₂ := hsub b (List.mem_cons_of_mem a hb)
      simp only [List.mem_append, List.mem_cons] at hb₂ ⊢
      rcases hb₂ with hpre | rfl | hpost
      · exact Or.inl hpre
      · exact absurd hb hnd.1
      · exact Or.inr hpost
    obtain ⟨q, hqdeg, hqeq⟩ := ih (pre ++ post) hnd.2 hsub'
    refine ⟨q, by simp only [List.length_append, List.length_cons] at hqdeg ⊢; omega, ?_⟩
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at hqeq ⊢
    rw [mul_left_comm (pre.map f).prod (f a), hqeq, ← mul_assoc]

private theorem HasNS.of_nodup_subset_mem {α : Type*} {F : List (MvPolynomial V K)}
    (f : α → MvPolynomial V K) (hf : ∀ a, (f a).totalDegree ≤ 1)
    {L₁ L₂ : List α} (hnd : L₁.Nodup) (hsub : ∀ a ∈ L₁, a ∈ L₂)
    {ax : MvPolynomial V K} (hmem : ax ∈ F) (c : K) (heq : (L₁.map f).prod = C c * ax)
    (hdeg : ax.totalDegree ≤ L₁.length) :
    HasNS F L₂.length (L₂.map f).prod := by
  obtain ⟨q, hqdeg, hqeq⟩ := exists_mul_eq_prod_of_nodup_subset f hf L₁ L₂ hnd hsub
  obtain ⟨idx, hidx⟩ := List.get_of_mem hmem
  refine ⟨Pi.single idx (C c * q), ?_, (NS.degree_single_le _ idx _).trans ?_⟩
  · rw [hqeq, heq, mul_assoc, mul_left_comm]
    exact hidx ▸ NS.IsProof.single_mul F idx (C c * q)
  · rw [hidx]
    have hcq := MvPolynomial.totalDegree_C_mul_le c q
    omega

/-- Degree-`≤ 1` branch-factor encoding of a query alphabet `(Q, R)` into `MvPolynomial V K`. -/
private structure QueryBranchEncoding (Q R V K : Type*) [Fintype R] [CommRing K] where
  factor : Q → R → MvPolynomial V K
  totalDegree_factor_le : ∀ q r, (factor q r).totalDegree ≤ 1

/-- Indicator polynomial of output `y` for a query tree under branch encoding `enc`. -/
private noncomputable def indicatorPoly {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) : (PFunctor.monomial Q R).FreeM γ → γ → MvPolynomial V K
  | .pure out, y => if out = y then 1 else 0
  | .liftBind q next, y => ∑ r : R, enc.factor q r * indicatorPoly enc (next r) y

@[simp] private theorem indicatorPoly_pure {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (out y : γ) :
    indicatorPoly enc (pure out) y = if out = y then 1 else 0 := rfl

private theorem indicatorPoly_bind {γ₁ γ₂ : Type*} [Fintype γ₁] [DecidableEq γ₁] [DecidableEq γ₂]
    (enc : QueryBranchEncoding Q R V K) (t : (PFunctor.monomial Q R).FreeM γ₁)
    (k : γ₁ → (PFunctor.monomial Q R).FreeM γ₂) (c : γ₂) :
    indicatorPoly enc (t.bind k) c =
      ∑ a : γ₁, indicatorPoly enc t a * indicatorPoly enc (k a) c := by
  induction t using PFunctor.FreeM.recOn with
  | pure out =>
    simp only [PFunctor.FreeM.bind, indicatorPoly, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | liftBind q next ih =>
    simp only [PFunctor.FreeM.bind, indicatorPoly, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by ring

private theorem indicatorPoly_map_decide {γ : Type*} [Finite γ] [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (t : (PFunctor.monomial Q R).FreeM γ) (x : γ) :
    indicatorPoly enc (t.map fun y => decide (y = x)) true = indicatorPoly enc t x := by
  let _ := Fintype.ofFinite γ
  rw [← PFunctor.FreeM.bind_pure_comp, indicatorPoly_bind]
  simp only [Function.comp_apply, indicatorPoly_pure, decide_eq_true_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem indicatorPoly_map_pair_left {γ₁ γ₂ : Type*} [DecidableEq γ₁] [DecidableEq γ₂]
    (enc : QueryBranchEncoding Q R V K) (t : (PFunctor.monomial Q R).FreeM γ₂) (b b' : γ₁)
    (y : γ₂) :
    indicatorPoly enc (t.map fun c => (b, c)) (b', y) =
      (if b = b' then 1 else 0) * indicatorPoly enc t y := by
  induction t using PFunctor.FreeM.recOn with
  | pure out =>
    by_cases hb : b = b' <;> by_cases ho : out = y <;>
      simp [PFunctor.FreeM.map, indicatorPoly_pure, hb, ho]
  | liftBind q next ih =>
    simp only [PFunctor.FreeM.map, indicatorPoly, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

private theorem totalDegree_indicatorPoly_le {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (t : (PFunctor.monomial Q R).FreeM γ) (y : γ) :
    (indicatorPoly enc t y).totalDegree ≤ depth t := by
  induction t using PFunctor.FreeM.recOn with
  | pure out =>
    simp only [indicatorPoly, depth]
    split_ifs <;> simp
  | liftBind q next ih =>
    refine MvPolynomial.totalDegree_finsetSum_le fun r _ => ?_
    have hm := MvPolynomial.totalDegree_mul (enc.factor q r) (indicatorPoly enc (next r) y)
    have hf := enc.totalDegree_factor_le q r
    have hih := ih r
    have hlt := depth_cont_lt (P := PFunctor.monomial Q R) q next r
    omega

private theorem one_sub_sum_indicatorPoly_ns {γ : Type*} [Fintype γ] [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) {F : List (MvPolynomial V K)}
    (hstep : ∀ q, HasNS F 1 (1 - ∑ r : R, enc.factor q r))
    (t : (PFunctor.monomial Q R).FreeM γ) :
    HasNS F (depth t) (1 - ∑ y : γ, indicatorPoly enc t y) := by
  induction t using PFunctor.FreeM.recOn with
  | pure out => simpa [indicatorPoly_pure] using HasNS.zero F 0
  | liftBind q next ih =>
    have hsum_eq : 1 - ∑ y : γ, indicatorPoly enc (.liftBind q next) y =
        (1 - ∑ r : R, enc.factor q r) +
          ∑ r : R, enc.factor q r * (1 - ∑ y : γ, indicatorPoly enc (next r) y) := by
      simp only [indicatorPoly]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    rw [hsum_eq]
    refine (hstep q).mono (by simp [depth]) |>.add (HasNS.sum Finset.univ fun r _ =>
      (ih r).mul_left (enc.factor q r) ?_)
    have hf := enc.totalDegree_factor_le q r
    have hlt := depth_cont_lt (P := PFunctor.monomial Q R) q next r
    omega

private theorem sum_indicatorPoly_eq_one {γ : Type*} [Fintype γ] [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (hsum : ∀ q, ∑ r : R, enc.factor q r = 1)
    (t : (PFunctor.monomial Q R).FreeM γ) :
    ∑ y : γ, indicatorPoly enc t y = 1 := by
  induction t using PFunctor.FreeM.recOn with
  | pure out => simp [indicatorPoly_pure]
  | liftBind q next ih =>
    simp only [indicatorPoly]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one, hsum]

private theorem indicatorPoly_eq_zero_of_notMem_leaves {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (t : (PFunctor.monomial Q R).FreeM γ) (c : γ)
    (hc : c ∉ leaves t) : indicatorPoly enc t c = 0 := by
  induction t using PFunctor.FreeM.recOn with
  | pure out =>
    have hne : out ≠ c := fun h => hc (by simp [leaves, h])
    simp [indicatorPoly_pure, hne]
  | liftBind q next ih =>
    exact Finset.sum_eq_zero fun r _ => by
      rw [ih r fun h => hc (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩), mul_zero]

private theorem sum_leaves_indicatorPoly_eq_one {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) (hsum : ∀ q, ∑ r : R, enc.factor q r = 1)
    (t : (PFunctor.monomial Q R).FreeM γ) :
    ∑ c ∈ leaves t, indicatorPoly enc t c = 1 := by
  induction t using PFunctor.FreeM.recOn with
  | pure out => simp [leaves, indicatorPoly_pure]
  | liftBind q next ih =>
    have hsub : ∀ r : R, ∑ c ∈ leaves (PFunctor.FreeM.liftBind (P := PFunctor.monomial Q R) q next),
        indicatorPoly enc (next r) c = 1 := fun r => by
      rw [← ih r, leaves_liftBind]
      symm
      exact Finset.sum_subset (Finset.subset_biUnion_of_mem (fun r' => leaves (next r'))
        (Finset.mem_univ r)) fun c _ hc =>
        indicatorPoly_eq_zero_of_notMem_leaves enc (next r) c hc
    simp only [indicatorPoly]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsub, mul_one, hsum]

private theorem exists_ns_prod_mul_indicatorPoly {γ : Type*} [DecidableEq γ]
    (enc : QueryBranchEncoding Q R V K) {F : List (MvPolynomial V K)}
    {Bad : (Q → R) → Prop} {y : γ} {B : ℕ}
    (hleaf : ∀ S : List (Q × R), S.length ≤ B →
      (∀ f : Q → R, (∀ p ∈ S, f p.1 = p.2) → Bad f) →
      HasNS F S.length ((S.map fun p => enc.factor p.1 p.2).prod)) :
    ∀ (t : (PFunctor.monomial Q R).FreeM γ) (S : List (Q × R)),
      S.length + depth t ≤ B →
      (∀ f : Q → R, (∀ p ∈ S, f p.1 = p.2) → PFunctor.FreeM.eval f t = y → Bad f) →
      HasNS F (S.length + depth t)
        ((S.map fun p => enc.factor p.1 p.2).prod * indicatorPoly enc t y) := by
  intro t
  induction t using PFunctor.FreeM.recOn with
  | pure out =>
    intro S hlen hsound
    by_cases hout : out = y
    · subst hout
      simp only [indicatorPoly, ↓reduceIte, mul_one, depth, add_zero] at hlen ⊢
      exact hleaf S hlen fun f hf => hsound f hf rfl
    · simpa [indicatorPoly_pure, hout] using HasNS.zero F (S.length + 0)
  | liftBind q next ih =>
    intro S hlen hsound
    rw [indicatorPoly, Finset.mul_sum]
    refine HasNS.sum Finset.univ fun r _ => ?_
    have hlt := depth_cont_lt (P := PFunctor.monomial Q R) q next r
    have hbr := ih r ((q, r) :: S) (by simp only [List.length_cons]; omega)
      fun f hf hev => hsound f (fun p hp => hf p (List.mem_cons_of_mem _ hp))
        (by rw [PFunctor.FreeM.eval_liftBind, hf (q, r) (List.mem_cons_self ..)]; exact hev)
    refine (hbr.mono (by simp only [List.length_cons]; omega)).imp fun P ⟨hP, hPd⟩ => ⟨?_, hPd⟩
    simpa only [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm] using hP

end IndicatorInfrastructure

/-! ### Generic `PPAD^{dt}` flow telescoping into Nullstellensatz -/

section PPADFlow

variable {Q R V K : Type*} [Fintype R] [CommRing K]

private def ppadHasInTree {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    (PFunctor.monomial Q R).FreeM Bool :=
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  if v = v₀ then .pure false
  else (red.pred v).bind fun u =>
    if u = v then .pure false else (red.succ u).map fun w => decide (w = v)

private def ppadHasOutTree {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    (PFunctor.monomial Q R).FreeM Bool :=
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  (red.succ v).bind fun w =>
    if w = v ∨ w = v₀ then .pure false else (red.pred w).map fun u => decide (u = v)

private def ppadJointTree {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    (PFunctor.monomial Q R).FreeM ((Bool × Bool) × Sol) :=
  (ppadHasInTree red v).bind fun bi =>
    (ppadHasOutTree red v).bind fun bo => (red.decode v).map fun s => ((bi, bo), s)

private theorem depth_ppadHasInTree_le {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    depth (ppadHasInTree red v) ≤ 2 * d := by
  dsimp only [ppadHasInTree]
  split_ifs
  · simp [depth]
  · have hp := red.pred_depth v
    have hb := depth_freeMBind_le (red.pred v)
      (fun u => if u = v then .pure false else (red.succ u).map fun w => decide (w = v))
      (d₂ := d) fun u => by split_ifs <;> simp [depth, red.succ_depth]
    omega

private theorem depth_ppadHasOutTree_le {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    depth (ppadHasOutTree red v) ≤ 2 * d := by
  have hs := red.succ_depth v
  have hb := depth_freeMBind_le (red.succ v)
    (fun w => if w = v ∨ w = ⟨0, red.numVerts_pos⟩ then .pure false
      else (red.pred w).map fun u => decide (u = v))
    (d₂ := d) fun w => by split_ifs <;> simp [depth, red.pred_depth]
  dsimp only [ppadHasOutTree]
  omega

private theorem depth_ppadJointTree_le {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) :
    depth (ppadJointTree red v) ≤ 5 * d := by
  have h1 := depth_ppadHasInTree_le red v
  have h2 := depth_ppadHasOutTree_le red v
  have h4 := depth_freeMBind_le (ppadHasInTree red v)
    (fun bi => (ppadHasOutTree red v).bind fun bo => (red.decode v).map fun s => ((bi, bo), s))
    (d₂ := 3 * d) fun bi =>
      (depth_freeMBind_le (ppadHasOutTree red v)
        (fun bo => (red.decode v).map fun s => ((bi, bo), s))
        (d₂ := d) fun _ => by simp [red.decode_depth]).trans (by omega)
  dsimp only [ppadJointTree]
  omega

private theorem ppadJointTree_sound {Sol : Type} {Problem : (Q → R) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPADReduction Q R Sol Problem d) (v : Fin red.numVerts) (bi bo : Bool)
    (a : Sol)
    (hcond : (v = ⟨0, red.numVerts_pos⟩ ∧ bi = false ∧ bo = false) ∨
      (v ≠ ⟨0, red.numVerts_pos⟩ ∧ bi ≠ bo))
    (f : Q → R) (hev : PFunctor.FreeM.eval f (ppadJointTree red v) = ((bi, bo), a)) :
    Problem f a := by
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  simp only [ppadJointTree, PFunctor.FreeM.eval_freeMBind, PFunctor.FreeM.eval_freeMMap,
    Prod.mk.injEq] at hev
  obtain ⟨⟨hbi, hbo⟩, ha_eq⟩ := hev
  rw [← ha_eq]
  refine red.sound f v ?_
  have hin_iff : PFunctor.FreeM.eval f (ppadHasInTree red v) = true ↔
      v ≠ v₀ ∧ PFunctor.FreeM.eval f (red.pred v) ≠ v ∧
        PFunctor.FreeM.eval f (red.succ (PFunctor.FreeM.eval f (red.pred v))) = v := by
    dsimp only [ppadHasInTree]
    split_ifs with hv
    · simp [v₀, hv]
    · simp only [v₀, hv, PFunctor.FreeM.eval_freeMBind, ne_eq, not_false_eq_true, true_and]
      by_cases hp : PFunctor.FreeM.eval f (red.pred v) = v <;> simp [hp]
  have hout_iff : PFunctor.FreeM.eval f (ppadHasOutTree red v) = true ↔
      PFunctor.FreeM.eval f (red.succ v) ≠ v ∧ PFunctor.FreeM.eval f (red.succ v) ≠ v₀ ∧
        PFunctor.FreeM.eval f (red.pred (PFunctor.FreeM.eval f (red.succ v))) = v := by
    dsimp only [ppadHasOutTree]
    simp only [PFunctor.FreeM.eval_freeMBind]
    by_cases hs : PFunctor.FreeM.eval f (red.succ v) = v ∨ PFunctor.FreeM.eval f (red.succ v) = v₀
    · rcases hs with h | h <;> simp [v₀, h]
    · push Not at hs
      simp [v₀, hs.1, hs.2]
  rcases hcond with ⟨hv, rfl, rfl⟩ | ⟨hv, hne⟩
  · exact Or.inl ⟨hv, fun hout => Bool.false_ne_true (hbo ▸ hout_iff.mpr hout)⟩
  · refine Or.inr ⟨hv, fun heq => hne ?_⟩
    rw [← hbi, ← hbo]
    cases h1 : PFunctor.FreeM.eval f (ppadHasInTree red v) <;>
      cases h2 : PFunctor.FreeM.eval f (ppadHasOutTree red v)
    · rfl
    · exact absurd (hin_iff.mpr (heq.mpr (hout_iff.mp h2))) (by simp [h1])
    · exact absurd (hout_iff.mpr (heq.mp (hin_iff.mp h1))) (by simp [h2])
    · rfl

/-- Flow-telescoping reduction: if every end-of-line solution leaf `((bi, bo), a)` of the
depth-`≤ 5d` joint tree `ppadJointTree red v` has a degree-`≤ 5d` NS proof from `F`, then `F` has a
degree-`≤ 5d` NS refutation. -/
private theorem ppad_ns_refutation_of_joint_leaves {Sol : Type} [Finite Sol] [DecidableEq Sol]
    {Problem : (Q → R) → Sol → Prop} {d : ℕ} {F : List (MvPolynomial V K)}
    (enc : QueryBranchEncoding Q R V K)
    (hstep : ∀ q, HasNS F 1 (1 - ∑ r : R, enc.factor q r))
    (red : BlackBoxPPADReduction Q R Sol Problem d)
    (hleaf : ∀ (v : Fin red.numVerts) (bi bo : Bool) (a : Sol),
      ((v = ⟨0, red.numVerts_pos⟩ ∧ bi = false ∧ bo = false) ∨
        (v ≠ ⟨0, red.numVerts_pos⟩ ∧ bi ≠ bo)) →
      HasNS F (5 * d) (indicatorPoly enc (ppadJointTree red v) ((bi, bo), a))) :
    NS.RefutableInDegree F (5 * d) := by
  classical
  let _ := Fintype.ofFinite Sol
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  let E' (a b : Fin red.numVerts) : MvPolynomial V K :=
    if a ≠ b ∧ b ≠ v₀ then
      indicatorPoly enc (red.succ a) b * indicatorPoly enc (red.pred b) a
    else 0
  let defect (v : Fin red.numVerts) : MvPolynomial V K :=
    (if v = v₀ then 1 else 0) + ∑ u : Fin red.numVerts, E' u v - ∑ w : Fin red.numVerts, E' v w
  have hsum_defect : ∑ v : Fin red.numVerts, defect v = 1 := by
    simp only [defect, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm (f := fun v u => E' u v), add_sub_cancel_right]
  rw [NS.RefutableInDegree, ← hsum_defect]
  refine HasNS.sum Finset.univ fun v _ => ?_
  let inT := ppadHasInTree red v
  let outT := ppadHasOutTree red v
  have hind_out : indicatorPoly enc outT true = ∑ w : Fin red.numVerts, E' v w := by
    dsimp only [outT, ppadHasOutTree]
    rw [indicatorPoly_bind]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [E', v₀]
    by_cases hw : w = v ∨ w = ⟨0, red.numVerts_pos⟩
    · rw [ite_eq_left hw, ite_eq_right (show ¬ (v ≠ w ∧ w ≠ ⟨0, red.numVerts_pos⟩) by tauto)]
      simp [indicatorPoly_pure]
    · rw [ite_eq_right hw, ite_eq_left (show v ≠ w ∧ w ≠ ⟨0, red.numVerts_pos⟩ by tauto),
        indicatorPoly_map_decide]
  have hind_in : indicatorPoly enc inT true = ∑ u : Fin red.numVerts, E' u v := by
    dsimp only [inT, ppadHasInTree]
    by_cases hv : v = v₀
    · simp [E', hv, v₀, indicatorPoly_pure]
    · rw [ite_eq_right hv, indicatorPoly_bind]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = v
      · simp [E', hu, indicatorPoly_pure]
      · simp only [E', hu, hv, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [indicatorPoly_map_decide, mul_comm]
  have hjoint (bi bo : Bool) (a : Sol) :
      indicatorPoly enc (ppadJointTree red v) ((bi, bo), a) =
        indicatorPoly enc inT bi * indicatorPoly enc outT bo *
          indicatorPoly enc (red.decode v) a := by
    simp only [ppadJointTree, inT, outT, indicatorPoly_bind, indicatorPoly_map_pair_left,
      Prod.mk.injEq, Fintype.sum_bool]
    cases bi <;> cases bo <;> simp [mul_assoc]
  have hPs := (one_sub_sum_indicatorPoly_ns enc hstep (red.decode v)).mono (red.decode_depth v)
  have hPi := (one_sub_sum_indicatorPoly_ns enc hstep inT).mono (depth_ppadHasInTree_le red v)
  have hPo := (one_sub_sum_indicatorPoly_ns enc hstep outT).mono (depth_ppadHasOutTree_le red v)
  have hpair (bi bo : Bool)
      (hc : (v = v₀ ∧ bi = false ∧ bo = false) ∨ (v ≠ v₀ ∧ bi ≠ bo)) :
      HasNS F (5 * d) (indicatorPoly enc inT bi * indicatorPoly enc outT bo) := by
    let c := indicatorPoly enc inT bi * indicatorPoly enc outT bo
    have hcdeg : c.totalDegree ≤ 4 * d := (MvPolynomial.totalDegree_mul _ _).trans <|
      (Nat.add_le_add
        ((totalDegree_indicatorPoly_le enc inT bi).trans (depth_ppadHasInTree_le red v))
        ((totalDegree_indicatorPoly_le enc outT bo).trans (depth_ppadHasOutTree_le red v))).trans
        (by omega)
    have hid : c = c * (1 - ∑ a : Sol, indicatorPoly enc (red.decode v) a) +
        ∑ a : Sol, indicatorPoly enc (ppadJointTree red v) ((bi, bo), a) := by
      simp_rw [hjoint, ← Finset.mul_sum]; ring
    change HasNS F (5 * d) c
    rw [hid]
    exact (hPs.mul_left c (by omega)).add (HasNS.sum Finset.univ fun a _ => hleaf v bi bo a hc)
  by_cases hv : v = v₀
  · have hin0 : indicatorPoly enc inT false = 1 := by
      simp [inT, ppadHasInTree, hv, v₀, indicatorPoly_pure]
    have hdef : defect v = (1 - ∑ b : Bool, indicatorPoly enc outT b) +
        indicatorPoly enc inT false * indicatorPoly enc outT false := by
      simp only [defect, hv, ↓reduceIte, hind_out, E', ne_eq, not_true_eq_false, and_false,
        Finset.sum_const_zero, add_zero, Fintype.sum_bool, hin0, one_mul]; ring
    rw [hdef]
    exact (hPo.mono (by omega)).add (hpair false false (Or.inl ⟨hv, rfl, rfl⟩))
  · let it := indicatorPoly enc inT true
    let ot := indicatorPoly enc outT true
    have hdef : defect v = it * (1 - ∑ b : Bool, indicatorPoly enc outT b) +
        (-ot) * (1 - ∑ b : Bool, indicatorPoly enc inT b) +
        (it * indicatorPoly enc outT false + (-1) * (indicatorPoly enc inT false * ot)) := by
      simp only [defect, hv, ↓reduceIte, zero_add, hind_in, hind_out, Fintype.sum_bool, it, ot]
      ring
    have dit : it.totalDegree ≤ 2 * d :=
      (totalDegree_indicatorPoly_le enc inT true).trans (depth_ppadHasInTree_le red v)
    have dot : (-ot).totalDegree ≤ 2 * d := (MvPolynomial.totalDegree_neg ot).le.trans
      ((totalDegree_indicatorPoly_le enc outT true).trans (depth_ppadHasOutTree_le red v))
    rw [hdef]
    exact ((hPo.mul_left it (by omega)).add (hPi.mul_left (-ot) (by omega))).add
      ((hpair true false (Or.inr ⟨hv, by decide⟩)).add
        ((hpair false true (Or.inr ⟨hv, by decide⟩)).mul_left (-1) (by simp)))

end PPADFlow

/-! ### 1. `PPA^{dt} ⊄ PPAD^{dt}` via `Lonely_{2m+1}` and `NS(ℚ)` -/

section LonelySeparation

variable {m : ℕ} {R : Type*} [CommRing R]

private noncomputable def lonelyBranchEncoding (m : ℕ) (R : Type*) [CommRing R] :
    QueryBranchEncoding (Fin (2 * m + 1)) (Fin (2 * m + 1)) (LonelyVar m) R where
  factor u r := if h : u = r then 0 else X (lonelyEdge u r h)
  totalDegree_factor_le u r := by
    split_ifs
    · simp
    · exact MvPolynomial.totalDegree_X_le _

private theorem one_sub_sum_lonelyBranchEncoding (u : Fin (2 * m + 1)) :
    1 - ∑ r : Fin (2 * m + 1), (lonelyBranchEncoding m R).factor u r = lonelyVertexPoly u := by
  classical
  rw [lonelyVertexPoly]; congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  simp only [lonelyBranchEncoding, ↓reduceDIte, add_zero]
  refine Finset.sum_bij (fun r hr => lonelyEdge u r (Finset.mem_erase.mp hr).1.symm)
    (fun r hr => lonelyEdge_mem_incidentEdges (Finset.mem_erase.mp hr).1.symm)
    (fun r₁ _ r₂ h₂ heq => (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (fun h => h.2)
      (fun h => absurd h.1 (Finset.mem_erase.mp h₂).1.symm))
    (fun e he => let hu := mem_incidentEdges.mp he
      ⟨hu.other, Finset.mem_erase.mpr ⟨Sym2.other_ne e.property hu, Finset.mem_univ _⟩,
        Subtype.ext (Sym2.other_spec hu)⟩)
    (fun r hr => by simp [(Finset.mem_erase.mp hr).1.symm])

/-- Convert a matching `M` on $K_{2m+1}$ into a total involution partner oracle. -/
private noncomputable def matchingInvolution (M : Finset (LonelyVar m)) :
    Fin (2 * m + 1) → Fin (2 * m + 1) :=
  open Classical in
  fun u => if h : ∃ e ∈ M, u ∈ e.val then (h.choose_spec.2).other else u

private theorem matchingInvolution_edge {M : Finset (LonelyVar m)} (hM : IsMatching M)
    {e : LonelyVar m} (he : e ∈ M) {u : Fin (2 * m + 1)} (hu : u ∈ e.val) :
    matchingInvolution M u = hu.other := by
  classical
  have hex : ∃ e' ∈ M, u ∈ e'.val := ⟨e, he, hu⟩
  simp only [matchingInvolution, hex, ↓reduceDIte]
  have heq : hex.choose = e := hM hex.choose hex.choose_spec.1 e he u hex.choose_spec.2 hu
  have hs1 : s(u, (hex.choose_spec.2).other) = e.val := heq ▸ Sym2.other_spec hex.choose_spec.2
  have hpair : s(u, (hex.choose_spec.2).other) = s(u, hu.other) :=
    hs1.trans (Sym2.other_spec hu).symm
  exact (Sym2.eq_iff.mp hpair).elim (fun h => h.2)
    (fun h => absurd h.1.symm (Sym2.other_ne e.property hu))

private theorem matchingInvolution_not_lonely {M : Finset (LonelyVar m)} (hM : IsMatching M)
    {a : Fin (2 * m + 1)} (ha : a ∈ coveredVerts M) :
    ¬ lonelyQueryProblem m (matchingInvolution M) a := by
  obtain ⟨e, he, hae⟩ := mem_coveredVerts.mp ha
  have hfa : matchingInvolution M a = hae.other := matchingInvolution_edge hM he hae
  have hffa : matchingInvolution M hae.other = a := by
    rw [matchingInvolution_edge hM he (Sym2.other_mem hae), Sym2.other_invol hae]
  rintro (h1 | h2)
  · exact Sym2.other_ne e.property hae (hfa.symm.trans h1)
  · exact h2 (by rw [hfa, hffa])

private theorem exists_matching_extend_cover {M : Finset (LonelyVar m)} (hM : IsMatching M)
    (hcard : M.card < m) (a : Fin (2 * m + 1)) :
    ∃ M' : Finset (LonelyVar m), IsMatching M' ∧ M ⊆ M' ∧ a ∈ coveredVerts M' := by
  classical
  by_cases ha : a ∈ coveredVerts M
  · exact ⟨M, hM, Finset.Subset.refl M, ha⟩
  · have hfree : ((Finset.univ \ coveredVerts M).erase a).card = 2 * (m - M.card) := by
      finset_card [card_coveredVerts_of_isMatching hM]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ \ coveredVerts M).erase a).card by
      omega)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hb_not : b ∉ coveredVerts M := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2
    let e : LonelyVar m := lonelyEdge a b hba.symm
    have heu : a ∈ e.val := Sym2.mem_mk_left a b
    have hoth : heu.other = b :=
      (Sym2.eq_iff.mp (Sym2.other_spec heu)).elim (fun h => h.2) (fun h => absurd h.1 hba.symm)
    exact ⟨insert e M, (isMatching_insert_iff hM ha heu).mpr (hoth ▸ hb_not),
      Finset.subset_insert _ _, mem_coveredVerts.mpr ⟨e, Finset.mem_insert_self _ _, heu⟩⟩

private theorem lonely_leaf_ns (hm : 0 < m) (a : Fin (2 * m + 1))
    (S : List (Fin (2 * m + 1) × Fin (2 * m + 1))) (hlen : S.length ≤ m - 1)
    (hsound : ∀ f, (∀ p ∈ S, f p.1 = p.2) → lonelyQueryProblem m f a) :
    HasNS (lonelyPolys m R) S.length
      ((S.map fun p => (lonelyBranchEncoding m R).factor p.1 p.2).prod) := by
  classical
  let enc := lonelyBranchEncoding m R
  by_cases hdiag : ∃ p ∈ S, p.1 = p.2
  · obtain ⟨p, hp, hpeq⟩ := hdiag
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, by simp [lonelyBranchEncoding, hpeq]⟩)]
    exact HasNS.zero _ _
  · push Not at hdiag
    let toEdge (p : {q // q ∈ S}) : LonelyVar m :=
      lonelyEdge p.val.1 p.val.2 (hdiag p.val p.property)
    let M : Finset (LonelyVar m) := S.attach.toFinset.image toEdge
    by_cases hM : IsMatching M
    · exfalso
      have hcard : M.card < m := by
        have h1 : M.card ≤ S.attach.toFinset.card := Finset.card_image_le
        have h2 : S.attach.toFinset.card ≤ S.length := by
          simpa using List.toFinset_card_le S.attach
        omega
      obtain ⟨M', hM', hsub, ha'⟩ := exists_matching_extend_cover hM hcard a
      refine matchingInvolution_not_lonely hM' ha' (hsound (matchingInvolution M') fun p hp => ?_)
      have heM' : toEdge ⟨p, hp⟩ ∈ M' :=
        hsub (Finset.mem_image.mpr ⟨⟨p, hp⟩, List.mem_toFinset.mpr (List.mem_attach S _), rfl⟩)
      have hmem : p.1 ∈ (toEdge ⟨p, hp⟩).val := Sym2.mem_mk_left p.1 p.2
      rw [matchingInvolution_edge hM' heM' hmem]
      exact (Sym2.eq_iff.mp (Sym2.other_spec hmem)).elim (fun h => h.2)
        (fun h => absurd h.1 (hdiag p hp))
    · unfold IsMatching at hM; push Not at hM
      obtain ⟨e₁, he₁, e₂, he₂, u, hu₁, hu₂, hne⟩ := hM
      obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂
      have hpne : p₁ ≠ p₂ := fun h => hne (by subst h; rfl)
      exact HasNS.of_nodup_subset_mem
        (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => enc.factor p.1 p.2)
        (fun p => enc.totalDegree_factor_le p.1 p.2) (L₁ := [p₁, p₂]) (by simp [hpne])
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> assumption)
        (lonelyConflict_mem_lonelyPolys (R := R) hne hu₁ hu₂) 1
        (by simp [enc, lonelyBranchEncoding, toEdge, hdiag p₁ hp₁, hdiag p₂ hp₂])
        (by total_degree)

/-- **Black-box `PPAD^{dt}` to `NS` simulation for `Lonely_{2m+1}`** (following the flow-telescoping
principle of [GoosKamathRobereSokolov2019, §4.2, Remark 9]): over every commutative ring `R`, any
black-box `PPAD` reduction of depth `d` solving `lonelyQueryProblem m` induces a Nullstellensatz
refutation of `lonelyPolys m R` of degree at most `5 * d + 1`. -/
theorem ns_refutableInDegree_lonelyPolys_of_ppad {m d : ℕ} (R : Type*) [CommRing R]
    (red : BlackBoxPPADReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) d) :
    NS.RefutableInDegree (lonelyPolys m R) (5 * d + 1) := by
  by_cases hsmall : 5 * d < m
  · have hstep : ∀ u : Fin (2 * m + 1), HasNS (lonelyPolys m R) 1
        (1 - ∑ r : Fin (2 * m + 1), (lonelyBranchEncoding m R).factor u r) := fun u => by
      obtain ⟨idx, hidx⟩ := List.get_of_mem (lonelyVertexPoly_mem_lonelyPolys (m := m) (R := R) u)
      refine ⟨Pi.single idx 1,
        one_sub_sum_lonelyBranchEncoding (R := R) u ▸ hidx ▸
          NS.IsProof.single (lonelyPolys m R) idx,
        (NS.degree_single_le _ idx 1).trans ?_⟩
      rw [hidx, MvPolynomial.totalDegree_one, add_zero]
      exact totalDegree_lonelyVertexPoly_le u
    have h5d : NS.RefutableInDegree (lonelyPolys m R) (5 * d) := by
      refine ppad_ns_refutation_of_joint_leaves (lonelyBranchEncoding m R) hstep red
        fun v bi bo a hcond => ?_
      have hdepth := depth_ppadJointTree_le red v
      simpa using (exists_ns_prod_mul_indicatorPoly (lonelyBranchEncoding m R)
        (lonely_leaf_ns (by omega) a) (ppadJointTree red v) [] (by simp; omega)
        (fun f _ hev => ppadJointTree_sound red v bi bo a hcond f hev)).mono (by simpa using hdepth)
    exact h5d.mono (List.Subset.refl _) (by omega)
  · exact (NS.refutableInDegree_lonelyPolys m R).mono (List.Subset.refl _) (by omega)

/-- **Linear `PPAD^{dt}` lower bound for `Lonely_{2m+1}`**: every black-box `PPAD` reduction of
depth `d` solving `lonelyQueryProblem m` satisfies `m ≤ 5 * d` (proved directly via
`ns_refutableInDegree_lonelyPolys_of_ppad` over `ℚ` and `NS.refutableInDegree_lonelyPolys_iff`;
witnesses `PPA^{dt} ⊄ PPAD^{dt}` together with `exists_blackBoxPPAReduction_lonely`; cf.
[BeameEtAl1998, §3.1, Theorem 3] for the type-2 non-reducibility of `LONELY` to `PIGEON`). -/
theorem lonely_ppad_depth_lower_bound {m d : ℕ}
    (red : BlackBoxPPADReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) d) : m ≤ 5 * d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · have href := ns_refutableInDegree_lonelyPolys_of_ppad ℚ red
    have hfac : ((2 ^ m * m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have hge := (NS.refutableInDegree_lonelyPolys_iff hm hfac).mp href
    omega

/-- **Depth-`1` black-box `PPA` upper bound for `Lonely_{2m+1}`**: `lonelyQueryProblem m` admits a
depth-`1` black-box `PPA` reduction on `2 * (2 * m + 1)` vertices, witnessing `PPA^{dt} ⊄ PPAD^{dt}`
together with `lonely_ppad_depth_lower_bound`. -/
theorem exists_blackBoxPPAReduction_lonely (m : ℕ) :
    ∃ red : BlackBoxPPAReduction (Fin (2 * m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 1))
      (lonelyQueryProblem m) 1, red.numVerts = 2 * (2 * m + 1) := by
  let flipPair (u : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
    if h : u.val = 0 then u else ⟨2 * m + 1 - u.val, by omega⟩
  have hflip_invol (u : Fin (2 * m + 1)) : flipPair (flipPair u) = u := by
    by_cases h : u.val = 0
    · simp only [flipPair, h, ↓reduceDIte]
    · have hu := u.isLt
      have h' : 2 * m + 1 - u.val ≠ 0 := by omega
      ext
      simp only [flipPair, h, h', ↓reduceDIte]
      omega
  have hflip_eq_iff (u : Fin (2 * m + 1)) : flipPair u = u ↔ u = 0 := by
    have hu := u.isLt
    dsimp only [flipPair]
    split_ifs with h0
    · exact ⟨fun _ => Fin.ext h0, fun _ => rfl⟩
    · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        fun h => absurd (congrArg Fin.val h) h0⟩
  let e : Fin 2 × Fin (2 * m + 1) ≃ Fin (2 * (2 * m + 1)) := finProdFinEquiv
  let nbr₁ (v : Fin (2 * (2 * m + 1))) :
      (PFunctor.monomial (Fin (2 * m + 1)) (Fin (2 * m + 1))).FreeM (Fin (2 * (2 * m + 1))) :=
    match e.symm v with
    | (0, u) => .pure (e (0, flipPair u))
    | (1, u) => .liftBind u fun w => .pure (e (1, w))
  let nbr₂ (v : Fin (2 * (2 * m + 1))) :
      (PFunctor.monomial (Fin (2 * m + 1)) (Fin (2 * m + 1))).FreeM (Fin (2 * (2 * m + 1))) :=
    let (b, u) := e.symm v
    .pure (e (if b = 0 then 1 else 0, u))
  let decode (v : Fin (2 * (2 * m + 1))) :
      (PFunctor.monomial (Fin (2 * m + 1)) (Fin (2 * m + 1))).FreeM (Fin (2 * m + 1)) :=
    .pure (e.symm v).2
  refine ⟨⟨2 * (2 * m + 1), by omega, nbr₁, nbr₂, decode, ?_,
    fun _ => by simp [nbr₂, depth],
    fun _ => by simp [decode, depth], ?_⟩, rfl⟩
  · intro v
    rcases e.surjective v with ⟨⟨b, u⟩, rfl⟩
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · simp [nbr₁]
    · dsimp only [nbr₁]
      rw [Equiv.symm_apply_apply]
      exact depth_liftBind_le (d := 0) fun _ => le_rfl
  · intro f v hleaf
    set v₀ : Fin (2 * (2 * m + 1)) := ⟨0, by omega⟩
    have hv₀ : v₀ = e (0, 0) := Fin.ext (by simp [v₀, e, finProdFinEquiv])
    have he2 : ppaEdge nbr₁ nbr₂ f v (PFunctor.FreeM.eval f (nbr₂ v)) = true ∧
        PFunctor.FreeM.eval f (nbr₂ v) ≠ PFunctor.FreeM.eval f (nbr₁ v) := by
      rcases e.surjective v with ⟨⟨b, u⟩, rfl⟩
      fin_cases b <;> simp [ppaEdge, nbr₁, nbr₂, PFunctor.FreeM.eval]
    dsimp only [ppaOddDeg] at hleaf
    rw [he2.1, decide_eq_true he2.2, Bool.and_true, Bool.bne_true] at hleaf
    rcases e.surjective v with ⟨⟨b, u⟩, rfl⟩
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hn1 : PFunctor.FreeM.eval f (nbr₁ (e (0, u))) = e (0, flipPair u) := by simp [nbr₁]
      have hback : PFunctor.FreeM.eval f (nbr₁ (PFunctor.FreeM.eval f (nbr₁ (e (0, u))))) =
          e (0, u) := by simp [nbr₁, hflip_invol]
      have hne_iff : e (0, u) ≠ PFunctor.FreeM.eval f (nbr₁ (e (0, u))) ↔ e (0, u) ≠ v₀ := by
        simp only [hn1, hv₀, ne_eq, e.injective.eq_iff, Prod.mk.injEq, true_and, eq_comm (a := u),
          hflip_eq_iff]
      have he1 : ppaEdge nbr₁ nbr₂ f (e (0, u)) (PFunctor.FreeM.eval f (nbr₁ (e (0, u)))) =
          decide (e (0, u) ≠ v₀) := by simp only [ppaEdge, hback, true_or, and_true, hne_iff]
      rw [he1] at hleaf
      cases decide (e (0, u) ≠ v₀) <;> simp at hleaf
    · have hne0 : e (1, u) ≠ v₀ := by simp [hv₀]
      simp only [hne0, ne_eq, not_false_eq_true, decide_true, beq_true, Bool.not_eq_true'] at hleaf
      change lonelyQueryProblem m f ((e.symm (e (1, u))).2)
      rw [Equiv.symm_apply_apply]
      dsimp only
      by_contra hnot
      unfold lonelyQueryProblem at hnot
      push Not at hnot
      have hn1 (w : Fin (2 * m + 1)) : PFunctor.FreeM.eval f (nbr₁ (e (1, w))) = e (1, f w) := by
        dsimp only [nbr₁]
        rw [Equiv.symm_apply_apply]
        rfl
      have ht : ppaEdge nbr₁ nbr₂ f (e (1, u)) (PFunctor.FreeM.eval f (nbr₁ (e (1, u)))) = true :=
        by simp [ppaEdge, hn1, hnot.1.symm, hnot.2]
      exact Bool.noConfusion (ht ▸ hleaf)

end LonelySeparation

/-! ### 2. `PPP^{dt} ⊄ PPAD^{dt}` via `algFPHP (n + 1) n ℚ` -/

section PigeonSeparation

variable {m n : ℕ} {R : Type*} [CommRing R]

private noncomputable def funcBranchEncoding (m n : ℕ) (R : Type*) [CommRing R] :
    QueryBranchEncoding (Fin m) (Fin n) (Fin m × Fin n) R where
  factor i j := X (i, j)
  totalDegree_factor_le i j := MvPolynomial.totalDegree_X_le (i, j)

private theorem exists_noncolliding_extension (hn : 2 ≤ n) (S : List (Fin (n + 1) × Fin n))
    (hpinj : ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p.2 = q.2) ∧ (p.2 = q.2 → p.1 = q.1))
    (a b : Fin (n + 1)) :
    ∃ f : Fin (n + 1) → Fin n, (∀ p ∈ S, f p.1 = p.2) ∧ ¬ pigeonQueryProblem n f (a, b) := by
  classical
  let h0 : Fin n := ⟨0, by omega⟩
  let h1 : Fin n := ⟨1, by omega⟩
  have h01 : h0 ≠ h1 := by intro h; simp [h0, h1, Fin.ext_iff] at h
  let other (j : Fin n) : Fin n := if j = h0 then h1 else h0
  have hother (j : Fin n) : other j ≠ j := by
    dsimp only [other]; split_ifs with hj <;> [exact hj ▸ h01.symm; exact Ne.symm hj]
  let val (i : Fin (n + 1)) : Option (Fin n) := if h : ∃ j, (i, j) ∈ S then some h.choose else none
  have hval_mem {i j} (h : val i = some j) : (i, j) ∈ S := by
    dsimp only [val] at h; split_ifs at h with hex; cases h; exact hex.choose_spec
  have hval_of_mem : ∀ p ∈ S, val p.1 = some p.2 := fun p hp => by
    have hex : ∃ j, (p.1, j) ∈ S := ⟨p.2, hp⟩
    simp only [val, hex, ↓reduceDIte, Option.some.injEq]
    exact (hpinj _ hex.choose_spec p hp).1 rfl
  let f (i : Fin (n + 1)) : Fin n :=
    match val i with
    | some j => j
    | none => if i = a then (val b).elim h0 other else if i = b then (val a).elim h1 other else h0
  refine ⟨f, fun p hp => by simp [f, hval_of_mem p hp], fun ⟨hab, hfab⟩ => ?_⟩
  cases ha : val a <;> cases hb : val b
  · exact h01 (by simpa [f, ha, hb, hab.symm] using hfab)
  · exact hother _ (by simpa [f, ha, hb] using hfab)
  · exact hother _ (by simpa [f, ha, hb, hab.symm] using hfab.symm)
  · exact hab ((hpinj _ (hval_mem ha) _ (hval_mem hb)).2 (by simpa [f, ha, hb] using hfab))

private theorem pigeon_leaf_ns (hn : 2 ≤ n) (solPair : Fin (n + 1) × Fin (n + 1))
    (S : List (Fin (n + 1) × Fin n))
    (hsound : ∀ f : Fin (n + 1) → Fin n, (∀ p ∈ S, f p.1 = p.2) →
      pigeonQueryProblem n f solPair) :
    HasNS (algFPHP (n + 1) n R) S.length
      ((S.map fun p => (funcBranchEncoding (n + 1) n R).factor p.1 p.2).prod) := by
  classical
  by_cases hconf_ex : ∃ p ∈ S, ∃ q ∈ S, (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  · obtain ⟨p, hp, q, hq, hconf⟩ := hconf_ex
    have hpq_ne : p ≠ q := hconf.elim (fun ⟨_, h2⟩ h => h2 (congrArg Prod.snd h))
      (fun ⟨h1, _⟩ h => h1 (congrArg Prod.fst h))
    have hmem_ax : (X p * X q : MvPolynomial (Fin (n + 1) × Fin n) R) ∈ algFPHP (n + 1) n R := by
      rcases hconf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show q = (p.1, q.2) from Prod.ext h1.symm rfl]
        exact algPHPFunctionalityAxiom_mem_algFPHP p.1 h2
      · rw [show q = (q.1, p.2) from Prod.ext rfl h2.symm]
        exact algPHP_sublist_algFPHP.subset (algPHPHoleAxiom_mem_algPHP h1 p.2)
    exact HasNS.of_nodup_subset_mem (fun r : Fin (n + 1) × Fin n => (X r : MvPolynomial _ R))
      (fun r => MvPolynomial.totalDegree_X_le r) (L₁ := [p, q]) (by simp [hpq_ne])
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> assumption)
      hmem_ax 1 (by simp) (by total_degree)
  · exfalso
    have hpinj : ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 → p.2 = q.2) ∧ (p.2 = q.2 → p.1 = q.1) :=
      fun p hp q hq =>
        ⟨fun h1 => Classical.byContradiction fun h2 => hconf_ex ⟨p, hp, q, hq, Or.inl ⟨h1, h2⟩⟩,
         fun h2 => Classical.byContradiction fun h1 => hconf_ex ⟨p, hp, q, hq, Or.inr ⟨h1, h2⟩⟩⟩
    obtain ⟨f, hfS, hnot⟩ := exists_noncolliding_extension hn S hpinj solPair.1 solPair.2
    exact hnot (hsound f hfS)

/-- **Black-box `PPAD^{dt}` to `NS` simulation for `Pigeon(n + 1, n)`** (following the
flow-telescoping principle of [GoosKamathRobereSokolov2019, §4.2, Remark 9]): for `2 ≤ n` and every
commutative ring `R`, any black-box `PPAD` reduction of depth `d` solving `pigeonQueryProblem n`
induces a Nullstellensatz refutation of `algFPHP (n + 1) n R` of degree at most `5 * d`. -/
theorem ns_refutableInDegree_algFPHP_of_ppad {n d : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R]
    (red : BlackBoxPPADReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) d) :
    NS.RefutableInDegree (algFPHP (n + 1) n R) (5 * d) := by
  have hstep : ∀ i : Fin (n + 1), HasNS (algFPHP (n + 1) n R) 1
      (1 - ∑ j : Fin n, (funcBranchEncoding (n + 1) n R).factor i j) := fun i => by
    obtain ⟨idx, hidx⟩ := List.get_of_mem
      (algPHP_sublist_algFPHP.subset (algPHPPigeonPoly_mem_algPHP (m := n + 1) (n := n) (R := R) i))
    refine ⟨Pi.single idx 1, ?_, (NS.degree_single_le _ idx 1).trans ?_⟩
    · change NS.IsProof (algFPHP (n + 1) n R) (Pi.single idx 1) (algPHPPigeonPoly i)
      exact hidx ▸ NS.IsProof.single (algFPHP (n + 1) n R) idx
    · rw [hidx, MvPolynomial.totalDegree_one, add_zero]
      exact totalDegree_algPHPPigeonPoly_le i
  refine ppad_ns_refutation_of_joint_leaves (funcBranchEncoding (n + 1) n R) hstep red
    fun v bi bo solPair hcond => ?_
  have hdepth := depth_ppadJointTree_le red v
  simpa using (exists_ns_prod_mul_indicatorPoly (funcBranchEncoding (n + 1) n R)
    (B := depth (ppadJointTree red v)) (fun S _ => pigeon_leaf_ns hn solPair S)
    (ppadJointTree red v) [] (by simp)
    (fun f _ hev => ppadJointTree_sound red v bi bo solPair hcond f hev)).mono
    (by simpa using hdepth)

/-- **Linear `PPAD^{dt}` lower bound for `Pigeon(n + 1, n)`**: for `2 ≤ n`, every black-box `PPAD`
reduction of depth `d` solving `pigeonQueryProblem n` satisfies `n + 1 ≤ 5 * d` (proved directly via
`ns_refutableInDegree_algFPHP_of_ppad` over `ℚ` and `NS.not_refutableInDegree_algFPHP`; witnesses
`PPP^{dt} ⊄ PPAD^{dt}` together with `exists_blackBoxPPPReduction_pigeon`; cf.
[BeameEtAl1998, §3.2] for the type-2 separation of `PIGEON` from `SINK`). -/
theorem pigeon_ppad_depth_lower_bound {n d : ℕ} (hn : 2 ≤ n)
    (red : BlackBoxPPADReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) d) : n + 1 ≤ 5 * d := by
  by_contra hlt
  have href := (ns_refutableInDegree_algFPHP_of_ppad hn ℚ red).mono (e := n) (List.Subset.refl _)
    (by omega)
  exact NS.not_refutableInDegree_algFPHP (by omega) (by positivity : (n.factorial : ℚ) ≠ 0) href

/-- **Depth-`1` black-box `PPP` upper bound for `Pigeon(n + 1, n)`**: `pigeonQueryProblem n` admits
a depth-`1` black-box `PPP` reduction on `n + 1` vertices, witnessing `PPP^{dt} ⊄ PPAD^{dt}`
together with `pigeon_ppad_depth_lower_bound`. -/
theorem exists_blackBoxPPPReduction_pigeon (n : ℕ) :
    ∃ red : BlackBoxPPPReduction (Fin (n + 1)) (Fin n) (Fin (n + 1) × Fin (n + 1))
      (pigeonQueryProblem n) 1, red.numVerts = n + 1 := by
  refine ⟨⟨n + 1, Nat.succ_pos n,
    fun u => .liftBind u fun j => .pure j.succ,
    fun u v => .pure (u, v),
    fun _ => depth_liftBind_le fun _ => le_rfl,
    fun _ _ => by simp [depth], ?_⟩, rfl⟩
  intro f u v h
  rcases h with h0 | ⟨hne, hcoll⟩
  · exact absurd h0 (Fin.succ_ne_zero (f u))
  · exact ⟨hne, Fin.succ_injective _ hcoll⟩

end PigeonSeparation

/-! ### 3. `PPA_3^{dt} ⊄ PPA^{dt}` via `Mod3Tseitin` and `NS(𝔽₂)` -/

section Mod3Separation

variable {σ R : Type*} [CommRing R]

private noncomputable def boolBranchEncoding (σ R : Type*) [CommRing R] :
    QueryBranchEncoding σ Bool σ R where
  factor v b := if b then X v else 1 - X v
  totalDegree_factor_le v b := by cases b <;> dsimp <;> total_degree

private theorem sum_boolBranchEncoding (v : σ) :
    ∑ b : Bool, (boolBranchEncoding σ R).factor v b = 1 := by
  simp [boolBranchEncoding]

private theorem two_eq_zero_mvPoly {K : Type*} [CommRing K] (h2 : (2 : K) = 0) :
    (2 : MvPolynomial σ K) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (σ := σ)), h2, map_zero]

private theorem clause_toBoolPoly_eq_prod_boolFactor (c : Clause σ) :
    c.toBoolPoly R = ((c.map fun l => (l.1, !l.2)).map
      fun p => (boolBranchEncoding σ R).factor p.1 p.2).prod := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [Clause.toBoolPoly_cons, List.map_cons, List.map_cons, List.prod_cons, ih]
    congr 1; rcases l with ⟨v, b⟩; cases b <;> simp [Literal.truthPoly, boolBranchEncoding]

private theorem cnf_leaf_ns [Fintype σ] {K : Type*} [CommRing K]
    {φ : CNF σ} (hnd : ∀ cl ∈ φ, (cl.map Prod.fst).Nodup) (c : Clause σ) (S : List (σ × Bool))
    (hsound : ∀ x : σ → Bool, (∀ p ∈ S, x p.1 = p.2) → cnfQueryProblem φ x c) :
    HasNS (φ.toBoolPolys K ++ boolAxioms σ K) S.length
      ((S.map fun p => (boolBranchEncoding σ K).factor p.1 p.2).prod) := by
  classical
  let enc := boolBranchEncoding σ K
  by_cases hinc : ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S
  · obtain ⟨v, ht, hf⟩ := hinc
    exact HasNS.of_nodup_subset_mem (fun p : σ × Bool => enc.factor p.1 p.2)
      (fun p => enc.totalDegree_factor_le p.1 p.2) (L₁ := [(v, true), (v, false)]) (by simp)
      (by simp [ht, hf]) (List.mem_append_right _ (boolAxiom_mem_boolAxioms (R := K) v)) (-1)
      (by simp [enc, boolBranchEncoding, boolAxiom]; ring) (totalDegree_boolAxiom_le (R := K) v)
  · push Not at hinc
    let x₀ : σ → Bool := fun v => decide ((v, true) ∈ S)
    have hx₀ : ∀ p ∈ S, x₀ p.1 = p.2 := fun ⟨v, b⟩ hp => by
      cases b <;> [exact decide_eq_false fun ht => hinc v ht hp; simp [x₀, hp]]
    have hc_mem : c ∈ φ := (hsound x₀ hx₀).1
    have hlits : ∀ l ∈ c, (l.1, !l.2) ∈ S := fun ⟨v, b⟩ hl => by
      by_contra hnot
      have hx₁ : ∀ p ∈ S, Function.update x₀ v b p.1 = p.2 := fun ⟨w, bw⟩ hp => by
        by_cases hw : w = v
        · subst hw
          cases b <;> cases bw <;> simp_all
        · simp [hw, hx₀ (w, bw) hp]
      exact Bool.noConfusion (((Clause.eval_eq_true_iff (Function.update x₀ v b) c).mpr
        ⟨(v, b), hl, by simp⟩).symm.trans (hsound _ hx₁).2)
    exact HasNS.of_nodup_subset_mem (fun p : σ × Bool => enc.factor p.1 p.2)
      (fun p => enc.totalDegree_factor_le p.1 p.2) (L₁ := c.map fun l => (l.1, !l.2))
      (List.Nodup.of_map Prod.fst <| by simpa [Function.comp_def] using hnd c hc_mem)
      (fun p hp => let ⟨l, hl, hEq⟩ := List.mem_map.mp hp; hEq ▸ hlits l hl)
      (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)) 1
      (by rw [map_one, one_mul, clause_toBoolPoly_eq_prod_boolFactor])
      (by simpa only [List.length_map] using Clause.totalDegree_toBoolPoly_le (R := K) c)

private theorem ppa_sum_defect_eq_one {K : Type*} [CommRing K] (h2 : (2 : K) = 0) {n : ℕ}
    (hn : 0 < n) (L : Fin n → Fin n → MvPolynomial σ K) :
    ∑ w : Fin n, ((if w = ⟨0, hn⟩ then (1 : MvPolynomial σ K) else 0) +
      ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w) = 1 := by
  classical
  let g (w u : Fin n) : MvPolynomial σ K := if w < u then L w u * L u w else 0
  have hdouble : ∑ w : Fin n, ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w =
      ∑ w : Fin n, ∑ u : Fin n, (g w u + g u w) :=
    Finset.sum_congr rfl fun w _ => (Finset.sum_filter ..).trans <|
      Finset.sum_congr rfl fun u _ => by
        rcases lt_trichotomy w u with h | rfl | h
        · simp [g, h, h.ne', not_lt.mpr h.le]
        · simp [g]
        · simp [g, h, h.ne, not_lt.mpr h.le, mul_comm]
  rw [Finset.sum_add_distrib, hdouble]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun w u => g u w)]
  linear_combination (∑ x : Fin n, ∑ y : Fin n, g x y) * two_eq_zero_mvPoly (σ := σ) h2

private def ppaListsTree {Sol : Type*} {Problem : (σ → Bool) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool Sol Problem d) (u z : Fin red.numVerts) :
    (PFunctor.monomial σ Bool).FreeM Bool :=
  (red.nbr₁ u).bind fun a => if a = z then .pure true else (red.nbr₂ u).map fun b => decide (b = z)

private def ppaEdge1Tree {Sol : Type*} {Problem : (σ → Bool) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool Sol Problem d) (w v₁ : Fin red.numVerts) :
    (PFunctor.monomial σ Bool).FreeM Bool :=
  if v₁ = w then .pure false else ppaListsTree red v₁ w

private def ppaEdge2Tree {Sol : Type*} {Problem : (σ → Bool) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool Sol Problem d) (w v₁ v₂ : Fin red.numVerts) :
    (PFunctor.monomial σ Bool).FreeM Bool :=
  if v₂ = w ∨ v₂ = v₁ then .pure false else ppaListsTree red v₂ w

private def ppaLeafCheck {Sol : Type*} {Problem : (σ → Bool) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool Sol Problem d) (w : Fin red.numVerts) :
    (PFunctor.monomial σ Bool).FreeM (Bool × Sol) :=
  let v₀ : Fin red.numVerts := ⟨0, red.numVerts_pos⟩
  (red.nbr₁ w).bind fun v₁ => (red.nbr₂ w).bind fun v₂ => (ppaEdge1Tree red w v₁).bind fun e₁ =>
    (ppaEdge2Tree red w v₁ v₂).bind fun e₂ =>
      (red.decode w).map fun c => (((e₁ != e₂) == decide (w ≠ v₀)), c)

private theorem depth_ppaLeafCheck_le {Sol : Type*} {Problem : (σ → Bool) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool Sol Problem d) (w : Fin red.numVerts) :
    depth (ppaLeafCheck red w) ≤ 7 * d := by
  have hle (u : Fin red.numVerts) (c : Prop) [Decidable c] :
      depth (if c then (.pure false : (PFunctor.monomial σ Bool).FreeM Bool)
        else ppaListsTree red u w) ≤ 2 * d := by
    split_ifs
    · simp [depth]
    · exact (depth_freeMBind_le _ _ (d₂ := d) fun _ => by
        split_ifs <;> simp [depth, red.nbr₂_depth]).trans
        (by have := red.nbr₁_depth u; omega)
  refine (depth_freeMBind_le _ _ (d₂ := 6 * d) fun v₁ =>
    (depth_freeMBind_le _ _ (d₂ := 5 * d) fun v₂ =>
      (depth_freeMBind_le _ _ (d₂ := 3 * d) fun _ =>
        (depth_freeMBind_le _ _ (d₂ := d) fun _ => by
          simpa [depth_freeMMap] using red.decode_depth w).trans
          (by have : depth (ppaEdge2Tree red w v₁ v₂) ≤ 2 * d := hle v₂ _; omega)).trans
        (by have : depth (ppaEdge1Tree red w v₁) ≤ 2 * d := hle v₁ _; omega)).trans
      (by have := red.nbr₂_depth w; omega)).trans (by have := red.nbr₁_depth w; omega)

private theorem ppa_defect_eq_sum_leafCheck {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {Sol : Type*} [DecidableEq Sol] {Problem : (σ → Bool) → Sol → Prop} {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool Sol Problem d) (w : Fin red.numVerts) :
    let enc := boolBranchEncoding σ K
    let L (u z : Fin red.numVerts) : MvPolynomial σ K :=
      indicatorPoly enc (ppaListsTree red u z) true
    (if w = ⟨0, red.numVerts_pos⟩ then (1 : MvPolynomial σ K) else 0) +
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ w), L w u * L u w =
      ∑ c ∈ leaves (red.decode w), indicatorPoly enc (ppaLeafCheck red w) (true, c) := by
  classical
  intro enc L
  have hsum1 (t : (PFunctor.monomial σ Bool).FreeM (Fin red.numVerts)) :
      ∑ y : Fin red.numVerts, indicatorPoly enc t y = 1 :=
    sum_indicatorPoly_eq_one enc (sum_boolBranchEncoding (σ := σ) (R := K)) t
  have hxor (t₁ t₂ : (PFunctor.monomial σ Bool).FreeM Bool) (b₀ : Bool) :
      (∑ e₁ : Bool, indicatorPoly enc t₁ e₁ *
        ∑ e₂ : Bool, indicatorPoly enc t₂ e₂ *
          (if ((e₁ != e₂) == b₀) = true then (1 : MvPolynomial σ K) else 0)) =
        (if b₀ then 0 else 1) + indicatorPoly enc t₁ true + indicatorPoly enc t₂ true := by
    have hbf (t : (PFunctor.monomial σ Bool).FreeM Bool) :
        indicatorPoly enc t false = 1 - indicatorPoly enc t true :=
      eq_sub_of_add_eq' (by
        simpa [Fintype.sum_bool] using
          sum_indicatorPoly_eq_one enc (sum_boolBranchEncoding (σ := σ) (R := K)) t)
    cases b₀ <;> simp only [Fintype.sum_bool, hbf, bne_self_eq_false, Bool.true_bne, Bool.false_bne,
      Bool.not_true, Bool.not_false, beq_self_eq_true, Bool.true_beq, Bool.false_beq,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    · linear_combination (indicatorPoly enc t₁ true * indicatorPoly enc t₂ true -
        indicatorPoly enc t₁ true - indicatorPoly enc t₂ true) * two_eq_zero_mvPoly (σ := σ) h2
    · linear_combination -(indicatorPoly enc t₁ true * indicatorPoly enc t₂ true) *
        two_eq_zero_mvPoly (σ := σ) h2
  have hpart (v₁ v₂ : Fin red.numVerts) :
      indicatorPoly enc (ppaEdge1Tree red w v₁) true +
        indicatorPoly enc (ppaEdge2Tree red w v₁ v₂) true =
      ∑ u ∈ Finset.univ.filter (fun u => u ≠ w),
        ((if v₁ = u then 1 else 0) +
          (if v₂ = u then (if v₂ = v₁ then 0 else 1) else 0)) * L u w := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1
    · by_cases h1 : v₁ = w <;> simp [h1, ppaEdge1Tree, indicatorPoly_pure, L]
    · by_cases h2w : v₂ = w <;> by_cases h21 : v₂ = v₁ <;>
        simp [h2w, h21, ppaEdge2Tree, indicatorPoly_pure, L]
  simp only [ppaLeafCheck, indicatorPoly_bind, indicatorPoly_map_pair_left, ← mul_assoc,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum,
    sum_leaves_indicatorPoly_eq_one enc (sum_boolBranchEncoding (σ := σ) (R := K)), mul_one]
  simp_rw [hxor, decide_eq_true_iff, ite_not, add_assoc, hpart]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one, one_mul]
  · rw [Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    dsimp only [L, ppaListsTree]
    rw [indicatorPoly_bind]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    by_cases hv₁ : v₁ = u
    · subst hv₁
      simp only [↓reduceIte, indicatorPoly,
        show ∀ v₂ : Fin red.numVerts,
          (if v₂ = v₁ then (if v₂ = v₁ then (0 : MvPolynomial σ K) else 1) else 0) = 0 from
          fun _ => by split_ifs <;> rfl,
        add_zero, mul_one, ← Finset.mul_sum, hsum1]
    · simp only [hv₁, ↓reduceIte, zero_add, indicatorPoly_map_decide]
      rw [Finset.sum_eq_single u (fun v₂ _ h => by simp [h]) (by simp)]
      simp [Ne.symm hv₁]

/-- **General `PPA^{dt}` to `NS(char 2)` simulation** (formalizing the simulation direction of
[GoosKamathRobereSokolov2019, §1.3, Theorem 4], p. 38:5; cf. [BeameEtAl1998, §3.3, Lemmas 7–9];
the converse `NS`-to-`PPA^{dt}` direction is not proved here): over any commutative ring `K` of
characteristic `2` (in particular `ZMod 2`), for any CNF formula `φ` on a finite variable type `σ`
whose clauses have pairwise distinct variables, any black-box `PPA` reduction of depth `d` solving
`cnfQueryProblem φ` compiles to an `NS(K)` refutation of `φ.toBoolPolys K ++ boolAxioms σ K` of
degree at most `7 * d`. -/
theorem ns_refutableInDegree_cnf_of_ppa [Fintype σ] {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {φ : CNF σ} (hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup) {d : ℕ}
    (red : BlackBoxPPAReduction σ Bool (Clause σ) (cnfQueryProblem φ) d) :
    NS.RefutableInDegree (φ.toBoolPolys K ++ boolAxioms σ K) (7 * d) := by
  classical
  let enc := boolBranchEncoding σ K
  rw [NS.RefutableInDegree, ← ppa_sum_defect_eq_one h2 red.numVerts_pos
    fun u z => indicatorPoly enc (ppaListsTree red u z) true]
  refine HasNS.sum Finset.univ fun w _ => ?_
  rw [ppa_defect_eq_sum_leafCheck h2 red w]
  refine HasNS.sum (leaves (red.decode w)) fun c _ => ?_
  have hsound : ∀ x : σ → Bool, (∀ p ∈ ([] : List (σ × Bool)), x p.1 = p.2) →
      PFunctor.FreeM.eval x (ppaLeafCheck red w) = (true, c) → cnfQueryProblem φ x c := by
    rintro x _ hev
    simp only [ppaLeafCheck, PFunctor.FreeM.eval_freeMBind, PFunctor.FreeM.eval_freeMMap,
      Prod.mk.injEq] at hev
    obtain ⟨hpar, rfl⟩ := hev
    refine red.sound x w ?_
    have hlists (u z : Fin red.numVerts) : PFunctor.FreeM.eval x (ppaListsTree red u z) =
        decide (PFunctor.FreeM.eval x (red.nbr₁ u) = z ∨
          PFunctor.FreeM.eval x (red.nbr₂ u) = z) := by
      by_cases h1 : PFunctor.FreeM.eval x (red.nbr₁ u) = z <;> simp [ppaListsTree, h1]
    set v₁ := PFunctor.FreeM.eval x (red.nbr₁ w)
    set v₂ := PFunctor.FreeM.eval x (red.nbr₂ w)
    have he1 :
        PFunctor.FreeM.eval x (ppaEdge1Tree red w v₁) = ppaEdge red.nbr₁ red.nbr₂ x w v₁ := by
      by_cases h1 : v₁ = w <;> simp [ppaEdge1Tree, ppaEdge, h1, Ne.symm, hlists, v₁]
    have he2 : PFunctor.FreeM.eval x (ppaEdge2Tree red w v₁ v₂) =
        (ppaEdge red.nbr₁ red.nbr₂ x w v₂ && decide (v₂ ≠ v₁)) := by
      by_cases h1 : v₂ = w <;> by_cases h2 : v₂ = v₁ <;>
        simp [ppaEdge2Tree, ppaEdge, h1, h2, Ne.symm, hlists, v₂]
    simpa [ppaOddDeg, he1, he2] using hpar
  simpa using (exists_ns_prod_mul_indicatorPoly enc (B := depth (ppaLeafCheck red w))
    (fun S _ => cnf_leaf_ns hnd c S) (ppaLeafCheck red w) [] (by simp) hsound).mono
    (by simpa using depth_ppaLeafCheck_le red w)

/-- **Cut-based `PPA^{dt}` lower bound for `Mod₃`-Tseitin formulas**: on any connected multigraph
with at least `2` vertices and any `ZMod 3` charge `χ`, every black-box `PPA` reduction of depth
`d` solving `cnfQueryProblem (CNF.mod3TseitinFormula ends χ)` satisfies
`Multigraph.minBalancedCut ends ≤ 7 * d` (combining `ns_refutableInDegree_cnf_of_ppa` over `ZMod 2`
with `Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree`). -/
theorem mod3Tseitin_ppa_depth_lower_bound {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV2 : 2 ≤ Fintype.card V) (χ : V → ZMod 3) {d : ℕ}
    (red : BlackBoxPPAReduction (E × Fin 2) Bool (Clause (E × Fin 2))
      (cnfQueryProblem (CNF.mod3TseitinFormula ends χ)) d) :
    Multigraph.minBalancedCut ends ≤ 7 * d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h3 : (3 : ZMod 2) ≠ 0 := one_ne_zero
  have hns := @ns_refutableInDegree_cnf_of_ppa (E × Fin 2) inferInstance (ZMod 2)
    (inferInstance : Field (ZMod 2)).toCommRing h2 _
    (fun c hc => CNF.nodup_vars_of_mem_mod3TseitinFormula hc) d red
  exact Tseitin.minBalancedCut_le_of_mod3Tseitin_ns_refutableInDegree hG hV2 h3 hns

/-- **Linear `PPA^{dt}` lower bound on constant-degree expanders**: for every `n ≥ 2`, there is a
connected multigraph on `Fin n` with at most `120 * n` edges and max degree `≤ 120` whose
`Mod₃`-Tseitin CNF requires black-box `PPA` depth `d` satisfying `n ≤ 126000 * d`. -/
theorem exists_expander_mod3Tseitin_ppa_depth_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ m ≤ 120 * n, ∃ ends : Fin m → Sym2 (Fin n),
      (∀ v, (Multigraph.incidence ends v).card ≤ 120) ∧
      (Multigraph.toSimpleGraph ends).Connected ∧
      ∀ {d : ℕ},
        BlackBoxPPAReduction (Fin m × Fin 2) Bool (Clause (Fin m × Fin 2))
          (cnfQueryProblem (CNF.mod3TseitinFormula ends
            (fun v : Fin n => if v = ⟨0, by omega⟩ then 1 else 0))) d →
        n ≤ 126000 * d := by
  obtain ⟨m, hm, ends, hdeg, hconn, hcut⟩ := Multigraph.exists_expander n hn
  refine ⟨m, hm, ends, hdeg, hconn, fun {d} red => ?_⟩
  have hle := mod3Tseitin_ppa_depth_lower_bound hconn (by simpa using hn)
    (fun v : Fin n => if v = ⟨0, by omega⟩ then 1 else 0) red
  have hle' : (n : ℕ∞) ≤ (126000 * d : ℕ) :=
    hcut.trans ((mul_le_mul_right hle 18000).trans_eq (by push_cast; ring))
  exact Nat.cast_le.mp hle'

/-- Query both Boolean variables `(e, 0)` and `(e, 1)` for every edge `e ∈ edges`, populating a
partial assignment in `2 * edges.length` queries. -/
private def queryEdgeAssign {E : Type*} [DecidableEq E] :
    List E → (E × Fin 2 → Bool) → (PFunctor.monomial (E × Fin 2) Bool).FreeM (E × Fin 2 → Bool)
  | [], a => .pure a
  | e :: rest, a =>
      .liftBind (e, 0) fun b0 => .liftBind (e, 1) fun b1 =>
        queryEdgeAssign rest fun p => if p = (e, 0) then b0 else if p = (e, 1) then b1 else a p

private theorem depth_queryEdgeAssign {E : Type*} [DecidableEq E] (edges : List E)
    (a : E × Fin 2 → Bool) : depth (queryEdgeAssign edges a) ≤ 2 * edges.length := by
  induction edges generalizing a with
  | nil => simp [queryEdgeAssign]
  | cons e rest ih =>
    simp only [queryEdgeAssign, List.length_cons]
    refine (depth_liftBind_le (d := 2 * rest.length + 1) fun _ =>
      depth_liftBind_le (d := 2 * rest.length) fun _ => ih _).trans (by omega)

private theorem eval_queryEdgeAssign {E : Type*} [DecidableEq E] (edges : List E)
    (a x : E × Fin 2 → Bool) (p : E × Fin 2) :
    PFunctor.FreeM.eval x (queryEdgeAssign edges a) p = if p.1 ∈ edges then x p else a p := by
  induction edges generalizing a with
  | nil => simp [queryEdgeAssign]
  | cons e rest ih =>
    simp only [queryEdgeAssign, PFunctor.FreeM.eval_liftBind, ih, List.mem_cons]
    by_cases hr : p.1 ∈ rest
    · simp [hr]
    · simp only [hr, or_false, ↓reduceIte]
      rcases p with ⟨e', i⟩
      by_cases he : e' = e
      · subst he; fin_cases i <;> simp
      · simp [he]

private noncomputable def mod3TseitinOtherEnd {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n)
    (ed : Fin m) : Fin n :=
  if h : v ∈ ends ed then h.other else v

private def mod3DecodeBits (b0 b1 : Bool) : ZMod 3 :=
  if b0 then 1 else if b1 then 2 else 0

private noncomputable def mod3PrefixSum {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n)
    (r : ℕ) (x : Fin m × Fin 2 → Bool) : ZMod 3 :=
  (((Multigraph.incidence ends v).toList.take r).map fun ed =>
    modQIncSign 3 ends v ed * mod3DecodeBits (x (ed, 0)) (x (ed, 1))).sum

private noncomputable def mod3EdgeWt {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n) (r : ℕ)
    (x : Fin m × Fin 2 → Bool) : ZMod 3 :=
  let incV := (Multigraph.incidence ends v).toList
  if hr : r < incV.length then
    modQIncSign 3 ends v incV[r] * mod3DecodeBits (x (incV[r], 0)) (x (incV[r], 1))
  else 0

private noncomputable def mod3PortTarget {n m M : ℕ} (hM : 0 < M) (ends : Fin m → Sym2 (Fin n))
    (u : Fin (n * M)) (j : Fin 3) :
    (PFunctor.monomial (Fin m × Fin 2) Bool).FreeM (Fin (n * M) × Fin 3) :=
  let v := (finProdFinEquiv.symm u).1
  let t := (finProdFinEquiv.symm u).2
  let incV := (Multigraph.incidence ends v).toList
  match j with
  | ⟨0, _⟩ =>
    if ht : t.val < incV.length then
      let ed := incV[t.val]
      let w := mod3TseitinOtherEnd ends v ed
      let incW := (Multigraph.incidence ends w).toList
      let j' : Fin M := if hj : incW.idxOf ed < M then ⟨incW.idxOf ed, hj⟩ else ⟨0, hM⟩
      .pure (finProdFinEquiv (w, j'), 0)
    else .pure (u, 0)
  | ⟨1, _⟩ =>
    if ht : 0 < t.val then .pure (finProdFinEquiv (v, ⟨t.val - 1, by omega⟩), 2) else .pure (u, 1)
  | ⟨2, _⟩ =>
    if ht : t.val + 1 < M then .pure (finProdFinEquiv (v, ⟨t.val + 1, ht⟩), 1) else .pure (u, 2)

private noncomputable def mod3PortWeight {n m M : ℕ} (ends : Fin m → Sym2 (Fin n))
    (χ : Fin n → ZMod 3) (u : Fin (n * M)) (j : Fin 3) :
    (PFunctor.monomial (Fin m × Fin 2) Bool).FreeM (ZMod 3) :=
  let v := (finProdFinEquiv.symm u).1
  let t := (finProdFinEquiv.symm u).2
  let incV := (Multigraph.incidence ends v).toList
  match j with
  | ⟨0, _⟩ =>
    if ht : t.val < incV.length then
      .liftBind (incV[t.val], 0) fun b0 => .liftBind (incV[t.val], 1) fun b1 =>
        .pure (modQIncSign 3 ends v incV[t.val] * mod3DecodeBits b0 b1)
    else .pure 0
  | ⟨1, _⟩ =>
    if 0 < t.val then
      (queryEdgeAssign (incV.take t.val) (fun _ => false)).map fun xL =>
        -(χ v - mod3PrefixSum ends v t.val xL)
    else .pure 0
  | ⟨2, _⟩ =>
    if t.val + 1 < M then
      (queryEdgeAssign (incV.take (t.val + 1)) (fun _ => false)).map fun xL =>
        χ v - mod3PrefixSum ends v (t.val + 1) xL
    else .pure 0

private noncomputable def mod3Decode {n m M : ℕ} (ends : Fin m → Sym2 (Fin n))
    (χ : Fin n → ZMod 3) (u : Fin (n * M)) :
    (PFunctor.monomial (Fin m × Fin 2) Bool).FreeM (Clause (Fin m × Fin 2)) :=
  let v := (finProdFinEquiv.symm u).1
  (queryEdgeAssign (Multigraph.incidence ends v).toList (fun _ => false)).map fun xL =>
    ((CNF.mod3TseitinFormula ends χ).find? fun c =>
      c.all (fun ⟨⟨ed, _⟩, _⟩ => decide (ed ∈ Multigraph.incidence ends v)) && !c.eval xL).getD []

private theorem mod3OtherEnd_spec {n m : ℕ} {ends : Fin m → Sym2 (Fin n)} {v : Fin n} {ed : Fin m}
    (he : ed ∈ Multigraph.incidence ends v) :
    mod3TseitinOtherEnd ends v ed ≠ v ∧
      ed ∈ Multigraph.incidence ends (mod3TseitinOtherEnd ends v ed) ∧
      mod3TseitinOtherEnd ends (mod3TseitinOtherEnd ends v ed) ed = v ∧
      mod3TseitinOtherEnd ends v ed ∈ ends ed := by
  obtain ⟨hv, hnd⟩ := Multigraph.mem_incidence.mp he
  have hoth_eq : mod3TseitinOtherEnd ends v ed = hv.other := by simp [mod3TseitinOtherEnd, hv]
  have hmem : hv.other ∈ ends ed := Sym2.other_mem hv
  rw [hoth_eq]
  exact ⟨Sym2.other_ne hnd hv, Multigraph.mem_incidence.mpr ⟨hmem, hnd⟩,
    by simp only [mod3TseitinOtherEnd, hmem, ↓reduceDIte]; exact Sym2.other_invol hv hmem, hmem⟩

private theorem mod3PrefixSum_eval_queryEdgeAssign {n m : ℕ} (ends : Fin m → Sym2 (Fin n))
    (v : Fin n) (r : ℕ) (x : Fin m × Fin 2 → Bool) :
    mod3PrefixSum ends v r
      (PFunctor.FreeM.eval x (queryEdgeAssign ((Multigraph.incidence ends v).toList.take r)
        (fun _ => false))) = mod3PrefixSum ends v r x := by
  dsimp only [mod3PrefixSum]
  congr 1
  exact List.map_congr_left fun ed hed => by simp [eval_queryEdgeAssign, hed]

private theorem mod3PrefixSum_succ {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (v : Fin n) (r : ℕ)
    (x : Fin m × Fin 2 → Bool) :
    mod3PrefixSum ends v (r + 1) x = mod3PrefixSum ends v r x + mod3EdgeWt ends v r x := by
  dsimp only [mod3PrefixSum, mod3EdgeWt]
  rw [List.take_add_one]
  by_cases hr : r < (Multigraph.incidence ends v).toList.length
  · rw [List.getElem?_eq_getElem hr]
    simp only [Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hr, ↓reduceDIte]
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.toList_none, List.append_nil, hr, ↓reduceDIte, add_zero]

private theorem depth_mod3PortWeight_le {n m M k : ℕ} {ends : Fin m → Sym2 (Fin n)}
    (hk : ∀ v, (Multigraph.incidence ends v).card ≤ k) (χ : Fin n → ZMod 3) (u : Fin (n * M))
    (j : Fin 3) : depth (mod3PortWeight (M := M) ends χ u j) ≤ 2 * k := by
  have hlen : (Multigraph.incidence ends (finProdFinEquiv.symm u).1).toList.length ≤ k := by
    simpa using hk (finProdFinEquiv.symm u).1
  fin_cases j <;> dsimp only [mod3PortWeight] <;> split_ifs with ht
  · exact (depth_liftBind_le (d := 1) fun _ =>
      depth_liftBind_le (d := 0) fun _ => le_rfl).trans (by omega)
  · simp [depth]
  · exact (depth_freeMMap _ _).le.trans
      ((depth_queryEdgeAssign _ _).trans (by simp only [List.length_take]; omega))
  · simp [depth]
  · exact (depth_freeMMap _ _).le.trans
      ((depth_queryEdgeAssign _ _).trans (by simp only [List.length_take]; omega))
  · simp [depth]

private theorem depth_mod3Decode_le {n m M k : ℕ} {ends : Fin m → Sym2 (Fin n)}
    (hk : ∀ v, (Multigraph.incidence ends v).card ≤ k) (χ : Fin n → ZMod 3) (u : Fin (n * M)) :
    depth (mod3Decode (M := M) ends χ u) ≤ 2 * k := by
  have hlen : (Multigraph.incidence ends (finProdFinEquiv.symm u).1).toList.length ≤ k := by
    simpa using hk (finProdFinEquiv.symm u).1
  exact (depth_freeMMap _ _).le.trans ((depth_queryEdgeAssign _ _).trans (by omega))

/-- **Constant-depth canonical degree-`3` black-box `PPA_3` upper bound for `Mod₃`-Tseitin**: on
any multigraph on `Fin n` (`n ≥ 1`) with max vertex degree at most `k` and unit charge at vertex
`0`, `cnfQueryProblem (CNF.mod3TseitinFormula ends χ)` admits a `BlackBoxPPA3Reduction` (with
fixed degree `3`, `Fin 3` ports) on `n * max 1 k` vertices of query depth at most `2 * k`. Combined
with `exists_expander_mod3Tseitin_ppa_depth_lower_bound`, this witnesses `PPA_3^{dt} ⊄ PPA^{dt}`
(`240` vs `Ω(n)`). -/
theorem exists_blackBoxPPA3Reduction_mod3Tseitin {n m k : ℕ} (hn : 1 ≤ n)
    (ends : Fin m → Sym2 (Fin n)) (hk : ∀ v, (Multigraph.incidence ends v).card ≤ k) :
    ∃ red : BlackBoxPPA3Reduction (Fin m × Fin 2) Bool (Clause (Fin m × Fin 2))
      (cnfQueryProblem (CNF.mod3TseitinFormula ends
        (fun v : Fin n => if v = ⟨0, by omega⟩ then 1 else 0))) (2 * k),
      red.numVerts = n * max 1 k := by
  classical
  let χ : Fin n → ZMod 3 := fun v => if v = ⟨0, by omega⟩ then 1 else 0
  let M : ℕ := max 1 k
  have hM_pos : 0 < M := by omega
  have hnum_pos : 0 < n * M := Nat.mul_pos hn hM_pos
  have hinc_len (v : Fin n) : (Multigraph.incidence ends v).toList.length ≤ k := by simpa using hk v
  refine ⟨⟨n * M, hnum_pos, mod3PortTarget hM_pos ends, mod3PortWeight (M := M) ends χ,
    mod3Decode (M := M) ends χ,
    fun u j => by fin_cases j <;> dsimp only [mod3PortTarget] <;> split_ifs <;>
      simp [depth],
    depth_mod3PortWeight_le hk χ, depth_mod3Decode_le hk χ, ?_⟩, rfl⟩
  intro x u hdiv
  rcases finProdFinEquiv.surjective u with ⟨⟨v, t⟩, rfl⟩
  let pt := mod3PortTarget hM_pos ends
  let pw := mod3PortWeight (M := M) ends χ
  have hchain (t₁ : Fin M) (hlt : t₁.val + 1 < M) :
      let t₂ : Fin M := ⟨t₁.val + 1, hlt⟩
      ppa3ActiveWeight pt pw x (finProdFinEquiv (v, t₁)) 2 = χ v - mod3PrefixSum ends v t₂.val x ∧
      ppa3ActiveWeight pt pw x (finProdFinEquiv (v, t₂)) 1 =
        -(χ v - mod3PrefixSum ends v t₂.val x) := by
    intro t₂
    have h1 :
        PFunctor.FreeM.eval x (pt (finProdFinEquiv (v, t₁)) 2) = (finProdFinEquiv (v, t₂), 1) ∧
        PFunctor.FreeM.eval x (pt (finProdFinEquiv (v, t₂)) 1) = (finProdFinEquiv (v, t₁), 2) :=
      ⟨by simp [pt, mod3PortTarget, hlt, t₂], by simp [pt, mod3PortTarget, t₂]⟩
    have h2 : PFunctor.FreeM.eval x (pw (finProdFinEquiv (v, t₁)) 2) =
          χ v - mod3PrefixSum ends v t₂.val x ∧
        PFunctor.FreeM.eval x (pw (finProdFinEquiv (v, t₂)) 1) =
          -(χ v - mod3PrefixSum ends v t₂.val x) :=
      ⟨by simp [pw, mod3PortWeight, hlt, t₂, mod3PrefixSum_eval_queryEdgeAssign],
       by simp [pw, mod3PortWeight, t₂, mod3PrefixSum_eval_queryEdgeAssign]⟩
    exact ⟨ppa3ActiveWeight_eq h1.1 h2.1 (by simp) h1.2 h2.2,
      ppa3ActiveWeight_eq h1.2 h2.2 (by simp) h1.1 (by rw [neg_neg]; exact h2.1)⟩
  have hpw0 (v' : Fin n) (t' : Fin M) :
      PFunctor.FreeM.eval x (pw (finProdFinEquiv (v', t')) 0) = mod3EdgeWt ends v' t'.val x := by
    dsimp only [pw, mod3PortWeight, mod3EdgeWt]
    rw [Equiv.symm_apply_apply]
    split_ifs <;> simp only [PFunctor.FreeM.eval]
  have hact0 : ppa3ActiveWeight pt pw x (finProdFinEquiv (v, t)) 0 = mod3EdgeWt ends v t.val x := by
    by_cases ht : t.val < (Multigraph.incidence ends v).toList.length
    · set ed := (Multigraph.incidence ends v).toList[t.val]
      have he_mem : ed ∈ Multigraph.incidence ends v := Finset.mem_toList.mp (List.getElem_mem ht)
      obtain ⟨hne_wv, he_w, hback, hw_ends⟩ := mod3OtherEnd_spec he_mem
      set w := mod3TseitinOtherEnd ends v ed
      have hj'_lt := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr he_w)
      let j' : Fin M := ⟨(Multigraph.incidence ends w).toList.idxOf ed,
        hj'_lt.trans_le ((hinc_len w).trans (le_max_right 1 k))⟩
      have hge : (Multigraph.incidence ends w).toList[j'.val]'hj'_lt = ed :=
        List.getElem_idxOf hj'_lt
      have ht_c : t.val < (Multigraph.incidence ends v).card := by simpa using ht
      have hj'_c : j'.val < (Multigraph.incidence ends w).card := by simpa using hj'_lt
      refine ppa3ActiveWeight_eq (u' := finProdFinEquiv (w, j')) (j' := 0)
        (by simp [pt, mod3PortTarget, ht_c, j'.isLt, ed, w, j']) (hpw0 v t) (by simp [hne_wv])
        (by simp [pt, mod3PortTarget, hj'_c, hge, hback,
              show (Multigraph.incidence ends v).toList.idxOf ed = t.val from
                (Finset.nodup_toList _).idxOf_getElem t.val ht, t.isLt, Fin.eta])
        ((hpw0 w j').trans (by
          simp [mod3EdgeWt, hj'_c, ht_c, hge, ed, modQIncSign_other_eq_neg 3 hne_wv.symm
            (Multigraph.mem_incidence.mp he_mem).1 hw_ends]))
    · simp [ppa3ActiveWeight, pt, mod3PortTarget, mod3EdgeWt,
        show ¬ t.val < (Multigraph.incidence ends v).card by simpa using ht]
  have hact1 : ppa3ActiveWeight pt pw x (finProdFinEquiv (v, t)) 1 =
      if 0 < t.val then -(χ v - mod3PrefixSum ends v t.val x) else 0 := by
    by_cases ht : 0 < t.val
    · simpa [ht, Nat.sub_add_cancel ht,
        show (⟨t.val - 1 + 1, by omega⟩ : Fin M) = t from Fin.ext (by dsimp; omega)]
        using (hchain ⟨t.val - 1, by omega⟩ (by dsimp; omega)).2
    · simp [ppa3ActiveWeight, pt, mod3PortTarget, ht]
  have hact2 : ppa3ActiveWeight pt pw x (finProdFinEquiv (v, t)) 2 =
      if t.val + 1 < M then χ v - mod3PrefixSum ends v (t.val + 1) x else 0 := by
    by_cases ht : t.val + 1 < M
    · simpa [ht] using (hchain t ht).1
    · simp [ppa3ActiveWeight, pt, mod3PortTarget, ht]
  change ∑ j : Fin 3, ppa3ActiveWeight pt pw x (finProdFinEquiv (v, t)) j ≠ _ at hdiv
  rw [Fin.sum_univ_three, hact0, hact1, hact2] at hdiv
  have hne_pref : mod3PrefixSum ends v M x ≠ χ v := by
    intro heq
    have hsucc := mod3PrefixSum_succ ends v t.val x
    have hv0 : (⟨0, hnum_pos⟩ : Fin (n * M)) = finProdFinEquiv (⟨0, by omega⟩, ⟨0, hM_pos⟩) :=
      Fin.ext (by simp [finProdFinEquiv])
    have h1 : (if 0 < t.val then -(χ v - mod3PrefixSum ends v t.val x) else 0) =
        mod3PrefixSum ends v t.val x - (if 0 < t.val then χ v else 0) := by
      split_ifs <;> [ring; simp [mod3PrefixSum, show t.val = 0 by omega]]
    have h2 : (if t.val + 1 < M then χ v - mod3PrefixSum ends v (t.val + 1) x else 0) =
        χ v - mod3PrefixSum ends v (t.val + 1) x := by
      split_ifs <;> [rfl; rw [show t.val + 1 = M by omega, heq, sub_self]]
    have h0 : (if finProdFinEquiv (v, t) = ⟨0, hnum_pos⟩ then (1 : ZMod 3) else 0) =
        if 0 < t.val then 0 else χ v := by
      simp only [hv0, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.ext_iff, χ]
      split_ifs <;> first | rfl | omega
    rw [h1, h2, h0] at hdiv
    exact hdiv (by split_ifs <;> linear_combination -hsucc)
  obtain ⟨c₀, hc₀_mem, hc₀_loc, hc₀_eval⟩ :=
    CNF.exists_local_falsified_clause_mod3TseitinFormula x v (by
      convert hne_pref
      dsimp only [mod3PrefixSum, mod3DecodeBits]
      rw [List.take_of_length_le ((hinc_len v).trans (le_max_right 1 k)),
        ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl)
  set xL := PFunctor.FreeM.eval x
    (queryEdgeAssign (Multigraph.incidence ends v).toList fun _ => false)
  let pred (c : Clause (Fin m × Fin 2)) : Bool :=
    c.all (fun ⟨⟨ed, _⟩, _⟩ => decide (ed ∈ Multigraph.incidence ends v)) && !c.eval xL
  have hpred (c : Clause (Fin m × Fin 2)) : pred c = true ↔
      (∀ ed j pol, ((ed, j), pol) ∈ c → ed ∈ Multigraph.incidence ends v) ∧ c.eval x = false := by
    simp only [pred, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Prod.forall]
    exact and_congr_right fun hl => by
      rw [Clause.eval_congr (σ := xL) (τ := x) (c := c) fun ⟨⟨ed, j⟩, pol⟩ h => by
        simp [xL, eval_queryEdgeAssign, hl ed j pol h]]
  rw [show PFunctor.FreeM.eval x (mod3Decode (M := M) ends χ (finProdFinEquiv (v, t))) =
    ((CNF.mod3TseitinFormula ends χ).find? pred).getD [] by simp [mod3Decode, xL, pred]]
  cases hf : (CNF.mod3TseitinFormula ends χ).find? pred with
  | none =>
    exact absurd ((hpred c₀).mpr ⟨hc₀_loc, hc₀_eval⟩) (List.find?_eq_none.mp hf c₀ hc₀_mem)
  | some c => exact ⟨List.mem_of_find?_eq_some hf, ((hpred c).mp (List.find?_some hf)).2⟩

end Mod3Separation

end Cslib.Complexity
