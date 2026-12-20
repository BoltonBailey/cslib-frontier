/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TowerPlan.Plan
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.PlayMoves
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TowerPlan.Capacity
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases

/-!
# The tower plan: units given, ever held, and left in the end

This file bounds the units given at each node (`unitsAt`, `sum_unitsAt_relay_le`,
`sum_unitsAt_vertex_le`), the units a party ever holds and its roles ever read (`heldCount`,
`channelEndCount`, `roleUnits`, `heldCount_add_sum_roleUnits_le`), and the units remaining after
all moves of the tower plan of [AnthropicVPVNP2026] (Theorem H.2). After all moves, every alive
current unit is done (`unitTarget_eq_done_of_mem_cur`), every done relay channel joins a chamber
to its parent (`channelHolders_of_target_eq_done`), the assigned units at a node are bounded by
the units between its chamber and parent (`card_assignedUnits_le`), and possible outcomes are good
(`towerPlan_good_of_possible`, `alive_eq_of_goodOutcome`).

## Main definitions

* `unitsAt`: the units given in a move at a node, once for each of its roles there.
* `heldCount`, `channelEndCount`, `roleUnits`: the units a party ever holds, channel ends at it,
  and units read by a role.
* `Relay.child`, `IsChild`, `assignedUnits`, `deadUnits`: child nodes on relay channels, assigned
  alive units, and the last unit of every channel.

## Main results

* `sum_unitsAt_relay_le`, `sum_unitsAt_vertex_le`: bounds on units given in relays and law moves
  at a node.
* `heldCount_add_sum_roleUnits_le`: bound on the units a node ever holds and reads.
* `unitTarget_eq_done_of_mem_cur`, `channelHolders_of_target_eq_done`, `card_assignedUnits_le`:
  structure and count of alive units at the end of the plan.
* `towerPlan_good_of_possible`, `alive_eq_of_goodOutcome`: possible outcomes are good, and the
  alive units of a good outcome.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Section H.2 (p. 45), Theorem H.2(b), (e) (p. 46), and its proof ("One stage", "Bounds",
  "For (e)", pp. 47–48); modules `Nc.Tow.Ever1`, `Nc.Tow.Ever2`, `Nc.Tow.Ever3`, `Nc.Tow.Ever4`,
  `Nc.Tow.Ever6`, `Nc.Tow.Ever7`, `Nc.Tow.EndA`, `Nc.Tow.EndB`, `Nc.Tow.EndC`
-/

/-! ## Units given at a node -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {lhat : ℕ}
  {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ} (hh : 0 < h)

variable (lhat n o) in
/-- The units given in the move `mv` at the node `P`: the number of units of the move, once for
each of its roles at `P`. -/
@[expose] noncomputable def unitsAt (P : T.Node) (mv : Move R ch FL) : ℕ :=
  ∑ p, if mv.party p = P then moveCount lhat n o mv else 0

/-! ### Relays -/

/-- The relays carry at most the load of a target on its channels with that target. -/
private theorem sum_relayAlive_le (τ : Target T m A) :
    ∑ x, ∑ d, (if x.target R ch d = τ then relayAlive lhat n o x d else 0) ≤
      load lhat n o τ := by
  rw [load_eq_sum]
  omega

/-- The channels of relays whose units lie on edges of the level `j`, with the weights `w` of the
edges. -/
private theorem sum_edge_target_le (j : Fin (J + 1)) (w : T.Ed j → ℕ) :
    ∑ x : Relay T m A, ∑ d, ∑ e, (if x.target R ch d = .edge j e then
      w e * relayAlive lhat n o x d else 0) ≤ ∑ e, w e * edgeLoads (load lhat n o) j e := by
  simp only [← mul_ite_zero]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  exact sum_le_sum fun _ _ => by
    simpa only [edgeLoads_of_lt _ j.isLt, ← mul_sum] using
      Nat.mul_le_mul_left _ (sum_relayAlive_le _)

/-- One channel of a relay whose units lie on an edge of the level `j`. -/
private theorem le_sum_edge_target {x : Relay T m A} {d : Bool} {j : Fin (J + 1)} {e : T.Ed j}
    (h : x.target R ch d = .edge j e) (w : T.Ed j → ℕ) :
    w e * relayAlive lhat n o x d ≤ ∑ d', ∑ e', (if x.target R ch d' = .edge j e' then
      w e' * relayAlive lhat n o x d' else 0) := by
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d))
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e))
  rw [ite_eq_left h]

/-- The number of ends of an edge of the level `j` at the node `P`. -/
private abbrev endsAt {j : ℕ} (hj : j ≤ J) (P : T.Node) (e : T.Ed j) : ℕ :=
  (if Tower.Node.ofChamber hj (T.e0 e) = P then 1 else 0) +
    if Tower.Node.ofChamber hj (T.e1 e) = P then 1 else 0

/-- Sum of a chamber function over the chambers of level `j` mapped to node `P`. -/
private abbrev atNode {j : ℕ} (hj : j ≤ J) (P : T.Node) (f : T.X j → ℕ) : ℕ :=
  ∑ c, if Tower.Node.ofChamber hj c = P then f c else 0

private theorem sum_endsAt_mul {j : ℕ} (hj : j ≤ J) (P : T.Node) (L : T.Ed j → ℕ) :
    ∑ e, endsAt hj P e * L e = atNode hj P (T.incidentSum L) := by
  rw [atNode, Tower.sum_ite_incidentSum]
  simp only [add_mul, ite_mul, one_mul, zero_mul]

/-- A channel carries at most the load of its target. -/
private theorem alive_le_load (ν : MoveChannel R ch FL) :
    alive lhat n o ν ≤ load lhat n o (ν.1.target ν.2) :=
  le_add_left ((ite_eq_left rfl).symm.trans_le (single_le_sum (f := fun ν' =>
    if ν'.1.target ν'.2 = ν.1.target ν.2 then aliveGiven o ν' (moveCount lhat n o ν'.1)
    else 0) (fun _ _ => Nat.zero_le _) (mem_univ ν)))

/-- With good outcomes, a channel of a relay carries all units of the relay. -/
private theorem relayAlive_eq_moveCount (hg : ∀ mv, GoodOutcome lhat n o mv) {x : Relay T m A}
    (hx : x.Occurs R ch) (d : Bool) :
    relayAlive lhat n o x d = moveCount lhat n o (.relay x hx) := by
  rw [relayAlive_of_occurs hx]
  exact ite_eq_left (hg (.relay x hx) d)

/-- With good outcomes, the second and the fourth step of the way of an edge use at most the
units of the third one. -/
private theorem relayAlive_middle_le_two (hg : ∀ mv, GoodOutcome lhat n o mv) (j : Fin J)
    (e : T.Ed j) {s : Fin 4} (hs : s = 1 ∨ s = 3) :
    relayAlive lhat n o (.middle j e s) false ≤ relayAlive lhat n o (.middle j e 2) false := by
  have h2 : (Relay.middle j e 2 : Relay T m A).Occurs R ch := ⟨nofun, nofun⟩
  by_cases hx : (Relay.middle j e s).Occurs R ch
  · rw [relayAlive_eq_moveCount hg hx, relayAlive_eq_moveCount hg h2]
    rcases hs with rfl | rfl
    · rw [← relayAlive_eq_moveCount hg hx true, relayAlive_of_occurs hx, moveCount_eq,
        countOfLoad, ite_eq_left (by simp [Relay.Active])]
      exact alive_le_load _
    · refine (moveCount_relay_le _ hx).trans ?_
      rw [← relayAlive_eq_moveCount hg h2 true]
      simp only [Relay.input, Fin.reduceEq, ↓reduceIte]
      refine (load_le_relayAlive (fun _ _ => by simp [Move.target]) (.middle j e 2) true
        fun x d h _ => by
          obtain ⟨rfl, h' | h' | h'⟩ := Relay.of_target_eq_relay_middle h
          exacts [absurd h'.1 (by decide), absurd h'.1 (by decide), ⟨h'.2, rfl⟩]).trans_eq ?_
      rw [initialLoad_eq_zero (by simp) (by simp only [Target.time, Relay.time]; omega), zero_add]
  · exact (relayAlive_of_not_occurs hx _).trans_le (Nat.zero_le _)

variable (lhat n o) in
/-- The units of the channel `false` of a relay, once for each of its roles at the node `P`. -/
private noncomputable def relayAt (P : T.Node) (x : Relay T m A) : ℕ :=
  ∑ q, if x.party R ch q = P then relayAlive lhat n o x false else 0

/-- The relays of the start: at most `2 m lhat` units at the chamber of a base party as the last
node of the routes, and on their first channels the loads of the edges of the level `0`. -/
private theorem start_le (P : T.Node) :
    ∑ a, ∑ c, ∑ γ, ∑ s, relayAt lhat n o P (.start a c γ s) ≤
      (if ∃ a, Tower.Node.ofChamber (Nat.zero_le J) (ch a) = P then 2 * m * lhat else 0) +
        atNode (Nat.zero_le J) P (T.parentUnits (edgeLoads (load lhat n o)) 0) := by
  have hsink (c : Fin A) :
      ∑ a, ∑ γ, ∑ s, relayAlive lhat n o (.start a c γ s : Relay T m A) false ≤ 2 * m * lhat := by
    refine (sum_le_sum fun a _ => sum_le_sum fun γ _ => sum_le_sum (g := fun _ : Fin (2 * m) =>
      if a = c then 0 else batchSize ch lhat n a c γ) fun s _ => by
        by_cases hx : (Relay.start a c γ s).Occurs R ch
        · rw [ite_eq_right hx.1]
          exact (relayAlive_of_occurs hx _).trans_le
            ((alive_le_moveCount _ hx _).trans (moveCount_start_le hx))
        · exact (relayAlive_of_not_occurs hx _).trans_le (Nat.zero_le _)).trans ?_
    rw [show (∑ a, ∑ γ, ∑ _s : Fin (2 * m), if a = c then 0 else batchSize ch lhat n a c γ) =
        2 * m * ∑ a, (if a = c then 0 else ∑ γ, batchSize ch lhat n a c γ) by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp [mul_sum]]
    gcongr
    by_cases hv : InitialBound lhat n
    · refine (sum_le_sum fun a _ => ?_).trans (hv c)
      simp only [batchSize, hv, ↓reduceIte]
      rw [← card_eq_sum_card_fiberwise fun k _ => mem_univ (batchChamber ch a k), card_range]
      split_ifs <;> omega
    · simp [batchSize, hv]
  have hsplit (a c γ s) : relayAt lhat n o P (.start a c γ s) ≤
      (if Tower.Node.ofChamber (Nat.zero_le J) (ch c) = P then
        relayAlive lhat n o (.start a c γ s) false else 0) +
      ∑ d, ∑ e : T.Ed 0, (if (Relay.start a c γ s).target R ch d = .edge 0 e then
        endsAt (Nat.zero_le J) P e * relayAlive lhat n o (.start a c γ s) d else 0) := by
    by_cases hx : (Relay.start a c γ s).Occurs R ch
    · obtain ⟨e, h1, h2, -⟩ := R.exists_edge (ch a) (ch c) γ (s := s) (by have := hx.2; omega)
      refine le_trans ?_ (Nat.add_le_add_left (le_sum_edge_target (lhat := lhat) (n := n)
        (o := o) (x := .start a c γ s) (d := false) (j := 0) (e := e)
        (by simp [Relay.target, stepTarget, h1, Option.elim]) _) _)
      simp only [relayAt, RelayRole.sum_univ, endsAt, add_mul, ite_mul, one_mul, zero_mul,
        Relay.party, RelayRole.elim]
      rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> grind
    · simp [relayAt, relayAlive_of_not_occurs hx]
  refine (sum_le_sum fun a _ => sum_le_sum fun c _ => sum_le_sum fun γ _ => sum_le_sum fun s _ =>
    hsplit a c γ s).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add ?_ (le_trans (by rw [Relay.sum_eq]; exact le_self_add)
    ((sum_edge_target_le 0 (endsAt (Nat.zero_le J) P)).trans_eq (sum_endsAt_mul _ P _)))
  rw [sum_comm]
  simp only [← ite_sum_zero]
  split_ifs with hP
  · obtain ⟨a₀, rfl⟩ := hP
    rw [Fintype.sum_eq_single a₀ fun c hc => ite_eq_right fun h =>
      hc (ch.injective (Tower.Node.ofChamber_inj.1 h)), ite_eq_left rfl]
    exact hsink a₀
  · exact (sum_eq_zero fun c _ => ite_eq_right fun h => hP ⟨c, h⟩).le

/-- The inner relays of an edge: at its ends, and at the parent of its first end. -/
private theorem inner_le (P : T.Node) (j : Fin J) (e : T.Ed j) :
    ∑ i, relayAt lhat n o P (.inner j i e) ≤
      ((if Tower.Node.ofChamber j.isLt.le (T.e0 e) = P then edgeLoads (load lhat n o) j e else 0) +
        if Tower.Node.ofChamber j.isLt.le (T.e1 e) = P then edgeLoads (load lhat n o) j e else 0) +
      ((if Tower.Node.ofChamber j.isLt (T.parentChamber hh (edgeLoads (load lhat n o)) (T.e0 e)) = P
          then edgeLoads (load lhat n o) j e else 0) +
        if Tower.Node.ofChamber j.isLt (T.parentChamber hh (edgeLoads (load lhat n o)) (T.e1 e)) = P
          then edgeLoads (load lhat n o) j e else 0) := by
  rw [sum_eq_single (T.chosenType hh (edgeLoads (load lhat n o)) j) (fun i _ hi => by
    have h1 := (relayAlive_inner_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) j i e
      false).trans_eq (ite_eq_right fun h => hi ((Tower.isChosenType_iff hh).1 h))
    simp [relayAt, Nat.eq_zero_of_le_zero h1]) (by simp)]
  have h1 := (relayAlive_inner_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) j _ e
    false).trans_eq (ite_eq_left (Tower.isChosenType_chosenType hh _ j))
  simp only [relayAt, RelayRole.sum_univ, Relay.party, RelayRole.elim, Tower.parentChamber]
  grind

/-- The relays of the way of an edge of the chosen type: at its ends, at the parents of its ends,
and at the images of its ends with the units of the third step. -/
private theorem middle_le (hg : ∀ mv, GoodOutcome lhat n o mv) (P : T.Node) (j : Fin J)
    (e : T.Ed j) : ∑ s, relayAt lhat n o P (.middle j e s) ≤
      4 * ((if Tower.Node.ofChamber j.isLt.le (T.e0 e) = P then edgeLoads (load lhat n o) j e
          else 0) +
        if Tower.Node.ofChamber j.isLt.le (T.e1 e) = P then edgeLoads (load lhat n o) j e else 0) +
      2 * ((if Tower.Node.ofChamber j.isLt
            (T.parentChamber hh (edgeLoads (load lhat n o)) (T.e0 e)) = P then
          edgeLoads (load lhat n o) j e else 0) +
        if Tower.Node.ofChamber j.isLt
            (T.parentChamber hh (edgeLoads (load lhat n o)) (T.e1 e)) = P then
          edgeLoads (load lhat n o) j e else 0) +
      2 * ((if Tower.Node.ofChamber j.isLt (T.π (T.e0 e)) = P then
          relayAlive lhat n o (.middle j e 2) false else 0) +
        if Tower.Node.ofChamber j.isLt (T.π (T.e1 e)) = P then
          relayAlive lhat n o (.middle j e 2) false else 0) := by
  have hM (s) := relayAlive_middle_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) j e s
    false
  have h1 := relayAlive_middle_le_two hg j e (s := 1) (by decide)
  have h3 := relayAlive_middle_le_two hg j e (s := 3) (by decide)
  simp only [Fin.sum_univ_four, relayAt, RelayRole.sum_univ, Relay.party, RelayRole.elim,
    Tower.parentChamber, Matrix.cons_val]
  by_cases ht : T.IsChosenType (edgeLoads (load lhat n o) j) (T.ty e)
  · simp only [ht, ↓reduceIte] at hM
    simp only [(Tower.isChosenType_iff hh).1 ht]
    grind
  · simp only [ht, ↓reduceIte, Nat.le_zero] at hM
    simp [hM]

/-- The relays of the third step put the units of the edges of the chosen type on the edges of
the next level: at the images of the ends of the edges, at most the units between the chambers of
the next level and their parents. -/
private theorem images_le (P : T.Node) (j : Fin J) :
    ∑ e : T.Ed j, ((if Tower.Node.ofChamber j.isLt (T.π (T.e0 e)) = P then
        relayAlive lhat n o (.middle j e 2) false else 0) +
      if Tower.Node.ofChamber j.isLt (T.π (T.e1 e)) = P then
        relayAlive lhat n o (.middle j e 2) false else 0) ≤
      atNode j.isLt P (T.parentUnits (edgeLoads (load lhat n o)) (j + 1)) := by
  refine (sum_le_sum_of_injOn (fun e => Relay.middle j e 2) (fun _ _ _ _ he => by cases he; rfl)
    (subset_univ _) (fun e _ => (le_of_eq ?_).trans (le_sum_edge_target (d := false)
      (j := j.succ) (e := T.πE e) rfl _)) fun _ _ _ => Nat.zero_le _).trans
    ((sum_edge_target_le j.succ (endsAt j.isLt P)).trans_eq (sum_endsAt_mul _ P _))
  simp only [endsAt, add_mul, ite_mul, one_mul, zero_mul]
  exact (Sym2.eq_iff.1 (T.π_ends j.isLt e)).elim (fun ⟨h3, h4⟩ => by rw [h3, h4])
    fun ⟨h3, h4⟩ => by rw [h3, h4, add_comm]

/-- The relays after the last stage: at the ends of an edge of the last level, and at the root. -/
private theorem final_le (P : T.Node) (e : T.Ed J) :
    relayAt lhat n o P (.final e) ≤
      ((if Tower.Node.ofChamber le_rfl (T.e0 e) = P then edgeLoads (load lhat n o) J e else 0) +
        if Tower.Node.ofChamber le_rfl (T.e1 e) = P then edgeLoads (load lhat n o) J e else 0) +
      if Tower.Node.root = P then edgeLoads (load lhat n o) J e else 0 := by
  have h1 := relayAlive_final_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) e false
  simp only [relayAt, RelayRole.sum_univ, Relay.party, RelayRole.elim]
  grind

/-- **The units given in the relays at a node**, for good outcomes: at most `2 m lhat` at the
chamber of a base party, and at most `8` times the units between a chamber and its parent and `3`
times those between its children and the chamber; at the root, at most the loads of the last
level. -/
theorem sum_unitsAt_relay_le (hg : ∀ mv, GoodOutcome lhat n o mv) (P : T.Node) :
    ∑ x, (if hx : x.Occurs R ch then unitsAt lhat n o P (.relay x hx) else 0) ≤
      (if ∃ a, Tower.Node.ofChamber (Nat.zero_le J) (ch a) = P then 2 * m * lhat else 0) +
        P.lift (fun j c => 8 * T.parentUnits (edgeLoads (load lhat n o)) j c +
          3 * T.childUnits hh (edgeLoads (load lhat n o)) j c)
          (∑ e, edgeLoads (load lhat n o) J e) := by
  let L := edgeLoads (load lhat n o)
  have h0 : (∑ x, if hx : x.Occurs R ch then unitsAt lhat n o P (.relay x hx) else 0) =
      ∑ x, relayAt lhat n o P x := sum_congr rfl fun x _ => by
    by_cases hx : x.Occurs R ch
    · simp only [hx, ↓reduceDIte, unitsAt, relayAt, relayAlive_eq_moveCount hg hx]
      rfl
    · simp [hx, relayAt, relayAlive_of_not_occurs hx]
  have hI : ∑ j : Fin J, ∑ i, ∑ e, relayAt lhat n o P (.inner j i e) ≤ ∑ j : Fin J,
      (atNode j.isLt.le P (T.parentUnits L j) +
        atNode (j := (j : ℕ) + 1) j.isLt P (T.childUnits hh L (j + 1))) :=
    sum_le_sum fun j _ => sum_comm.trans_le ((sum_le_sum fun e _ => inner_le hh P j e).trans_eq
      (by rw [atNode, atNode, Tower.sum_ite_childUnits, Tower.sum_ite_incidentSum,
        Tower.sum_ite_incidentSum, sum_add_distrib]))
  have hM : ∑ j : Fin J, ∑ e, ∑ s, relayAt lhat n o P (.middle j e s) ≤ ∑ j : Fin J,
      (4 * atNode j.isLt.le P (T.parentUnits L j) +
        2 * atNode (j := (j : ℕ) + 1) j.isLt P (T.childUnits hh L (j + 1)) +
        2 * atNode (j := (j : ℕ) + 1) j.isLt P (T.parentUnits L (j + 1))) :=
    sum_le_sum fun j _ => (sum_le_sum fun e _ => middle_le hh hg P j e).trans (by
      rw [atNode, atNode, Tower.sum_ite_childUnits, Tower.sum_ite_incidentSum,
        Tower.sum_ite_incidentSum]
      simp only [sum_add_distrib, ← mul_sum, L]
      have := sum_add_distrib.symm.trans_le
        (images_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) P j)
      omega)
  have hF : ∑ e, relayAt lhat n o P (.final e) ≤
      atNode le_rfl P (T.parentUnits L J) + if Tower.Node.root = P then ∑ e, L J e else 0 :=
    (sum_le_sum fun e _ => final_le P e).trans_eq
      (by rw [atNode, Tower.sum_ite_incidentSum, sum_add_distrib, ite_sum_zero])
  have hA := Tower.Node.sum_ofChamber_castSucc (T.parentUnits L) P
  have hB := Tower.Node.sum_ofChamber_succ (T.parentUnits L) P
  have hC := Tower.Node.sum_ofChamber_succ (T.childUnits hh L) P
  have hS := start_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) P
  have hL : P.lift (fun j c => 8 * T.parentUnits L j c + 3 * T.childUnits hh L j c) (∑ e, L J e) =
      8 * P.lift (T.parentUnits L) 0 + 3 * P.lift (T.childUnits hh L) 0 +
      if Tower.Node.root = P then ∑ e, L J e else 0 := by cases P <;> simp [Tower.Node.lift]
  simp only [sum_add_distrib, ← mul_sum, atNode, L] at hI hM hF hS
  dsimp only [L] at hA hB hC hL
  rw [sum_eq_zero fun _ _ => by simp [Tower.childUnits], zero_add] at hC
  rw [h0, Relay.sum_eq, hL]
  omega

/-! ### Law moves -/

/-- The units on the edge of a channel are at most the units between each end of the channel and
its parent. -/
private theorem load_edge_le_lift {ν : MoveChannel R ch FL} {j : Fin (J + 1)} {e : T.Ed j}
    (hν : ν.1.target ν.2 = .edge j e) (b : Bool) :
    load lhat n o (.edge j e) ≤ Tower.Node.lift (T.parentUnits (edgeLoads (load lhat n o))) 0
      (ν.1.party (ν.1.law.channelEnd ν.2 b)) := by
  have h1 := holders_target ν (by simp [hν])
  have h2 : ν.1.party (ν.1.law.channelEnd ν.2 b) ∈ channelHolders ν := by
    cases b <;> simp [channelHolders]
  rw [← h1, hν, Target.holders, Sym2.mem_iff] at h2
  refine (edgeLoads_of_lt _ j.isLt e).symm.trans_le ?_
  rcases h2 with h2 | h2 <;> rw [h2, Tower.Node.lift_ofChamber] <;>
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, by simp⟩)

/-- With good outcomes, a law move uses at most the units between each of its chambers and the
parent. -/
private theorem moveCount_vertex_le_lift (hg : ∀ mv, GoodOutcome lhat n o mv)
    (hnr : ∀ f : T.Fl, ∃ ν, T.cN ν = f ∨ T.dN ν = f) (l : VertexMove FL)
    (p : (FL.law l.kind).Role) : moveCount lhat n o (.vertex l) ≤
      Tower.Node.lift (T.parentUnits (edgeLoads (load lhat n o))) 0
        ((Move.vertex l : Move R ch FL).party p) := by
  obtain ⟨ν, b, rfl⟩ := FL.exists_channelEnd hnr l.kind p
  obtain ⟨hs, hc⟩ := hg (.vertex l)
  exact (hc ν).trans ((ite_eq_left hs).symm.trans_le ((alive_le_load ⟨.vertex l, ν⟩).trans
    (load_edge_le_lift (ν := ⟨.vertex l, ν⟩) rfl b)))

/-- **The units given in the law moves at a node**, for good outcomes and if every place is an
end of a near pair: at most the number of kinds of laws times the units between the chamber and
its parent. -/
theorem sum_unitsAt_vertex_le (hg : ∀ mv, GoodOutcome lhat n o mv)
    (hnr : ∀ f : T.Fl, ∃ ν, T.cN ν = f ∨ T.dN ν = f) (P : T.Node) :
    ∑ l : VertexMove FL, unitsAt lhat n o P (.vertex l) ≤
      Fintype.card FL.Kind * P.lift (T.parentUnits (edgeLoads (load lhat n o))) 0 := by
  set V := P.lift (T.parentUnits (edgeLoads (load lhat n o))) 0
  have h1 (l : VertexMove FL) : unitsAt lhat n o P (.vertex l) ≤
      if T.IsChosenType (edgeLoads (load lhat n o) l.stage) l.type then
        ∑ p, if (Move.vertex l : Move R ch FL).party p = P then V else 0 else 0 := by
    split_ifs with hi
    · exact sum_le_sum fun p _ => by
        split_ifs with hp
        · simpa only [hp, V] using moveCount_vertex_le_lift hg hnr l p
        · exact le_rfl
    · simp [unitsAt, moveCount_vertex_eq_zero (.inl hi)]
  have h2 (j : Fin J) (i : Fin h) (d : FL.Kind) :
      ∑ ω, ∑ p : (FL.law d).Role, (if Tower.Node.ofChamber j.isLt ((T.chamberEquiv j.isLt i).symm
        (ω, FL.place d p)) = P then V else 0) = atNode j.isLt P (fun _ => V) :=
    (Fintype.sum_prod_type' _).symm.trans <|
      (((Equiv.refl _).prodCongr (FL.place d)).sum_comp fun y =>
        if Tower.Node.ofChamber j.isLt ((T.chamberEquiv j.isLt i).symm y) = P then V else 0).trans
        ((T.chamberEquiv j.isLt i).symm.sum_comp fun c =>
          if Tower.Node.ofChamber j.isLt c = P then V else 0)
  have h3 (j : Fin J) : ∑ i, ∑ ω, ∑ d, (if T.IsChosenType (edgeLoads (load lhat n o) j) i then
      ∑ p : (FL.law d).Role, (if Tower.Node.ofChamber j.isLt ((T.chamberEquiv j.isLt i).symm
        (ω, FL.place d p)) = P then V else 0) else 0) ≤
      Fintype.card FL.Kind * atNode j.isLt P (fun _ => V) := by
    rw [sum_congr rfl fun i _ => show (∑ ω, ∑ d, if T.IsChosenType (edgeLoads (load lhat n o) j) i
        then _ else 0) = if T.IsChosenType (edgeLoads (load lhat n o) j) i then
        Fintype.card FL.Kind * atNode j.isLt P (fun _ => V) else 0 by
      split_ifs with hi
      · rw [sum_comm]
        simp [h2]
      · simp, ← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_le_one.2 fun a ha b hb =>
      (mem_filter.1 ha).2.unique (mem_filter.1 hb).2)).trans_eq (one_mul _)
  have h4 := Tower.Node.sum_ofChamber_succ (fun _ _ => V) P
  have h5 : P.lift (fun _ _ => V) 0 ≤ V := by cases P <;> simp [Tower.Node.lift, V]
  refine (VertexMove.sum_eq _).trans_le ((sum_le_sum fun j _ => (sum_le_sum fun i _ =>
    sum_le_sum fun ω _ => sum_le_sum fun d _ => h1 ⟨j, i, ω, d⟩).trans (h3 j)).trans ?_)
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (by
    change ∑ j : Fin J, ∑ c : T.X (j + 1), (if Tower.Node.ofChamber j.isLt c = P then V else 0) ≤ _
    omega)

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Units that a node ever holds -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' U0 U1 : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {Pl : Placement T ch A'}
  {lhat : ℕ}

section Move

variable {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ}

/-- A short outcome of a law move puts at most `lengthBound` times the units of the move on each
channel. -/
private theorem le_lengthBound_mul (hr : 0 < r) (hb : 0 < b) {l : VertexMove FL} {t : ℕ}
    (hs : l.OutcomeShort o t) (c : (FL.law l.kind).Channel) :
    o ⟨.vertex l, c⟩ ≤ FL.lengthBound * t :=
  (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
    (single_le_sum (f := fun c' => o ⟨.vertex l, c'⟩ ^ 2) (fun _ _ => Nat.zero_le _)
      (mem_univ c)).trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hb)).trans
        (hs.trans (Nat.mul_pow FL.lengthBound t 2 ▸
          Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero _))))

/-- The roles of a move at the node `P` read at most `1 + s` times the units given in the move at
`P`, if the law of the move has `s` slots. -/
private theorem sum_roles_le (P : T.Node) (mv : Move R ch FL) :
    ∑ q, (if mv.party q = P then (1 + Fintype.card (mv.law.SlotAt q)) * moveCount lhat n o mv
      else 0) ≤ (1 + Fintype.card mv.law.Slot) * unitsAt lhat n o P mv := by
  rw [unitsAt, mul_sum]
  exact sum_le_sum fun q _ => by
    split_ifs
    exacts [Nat.mul_le_mul_right _ (Nat.add_le_add_left (Fintype.card_subtype_le _) 1),
      Nat.zero_le _]

/-- With good outcomes, the channels of a relay carry at the node `P` at most twice the units
given in the relay at `P`. -/
private theorem relay_ends_le (hg : ∀ mv, GoodOutcome lhat n o mv) {x : Relay T m A}
    (hx : x.Occurs R ch) (P : T.Node) :
    (∑ c : Bool, ∑ d : Bool, if x.party R ch (relayChannelEnd c d) = P then
      o ⟨.relay x hx, c⟩ else 0) ≤
      2 * ∑ q : RelayRole, if x.party R ch q = P then moveCount lhat n o (.relay x hx)
        else 0 := by
  have hc (c : Bool) : o ⟨.relay x hx, c⟩ = moveCount lhat n o (.relay x hx) := hg (.relay x hx) c
  simp only [Fintype.sum_bool, relayChannelEnd, Bool.cond_true, Bool.cond_false,
    RelayRole.sum_univ, hc]
  grind

/-- With good outcomes, the channels of a law move carry at the node `P` at most
`2 |Nr| lengthBound` times the units given in the move at `P`. -/
private theorem vertex_ends_le (hr : 0 < r) (hb : 0 < b) (hg : ∀ mv, GoodOutcome lhat n o mv)
    (P : T.Node) (l : VertexMove FL) :
    (∑ c, ∑ d, if (Move.vertex l : Move R ch FL).party ((FL.law l.kind).channelEnd c d) = P then
      o ⟨.vertex l, c⟩ else 0) ≤
      2 * Fintype.card T.Nr * FL.lengthBound * unitsAt lhat n o P (.vertex l) := by
  refine (sum_le_sum fun c _ => sum_le_sum (g := fun _ : Bool =>
      FL.lengthBound * unitsAt lhat n o P (.vertex l)) fun d _ => by
    split_ifs with hq
    · exact (le_lengthBound_mul hr hb (hg (.vertex l)).1 c).trans (Nat.mul_le_mul_left _
        ((ite_eq_left hq).symm.trans_le (single_le_sum (f := fun q =>
          if (Move.vertex l : Move R ch FL).party q = P then moveCount lhat n o (.vertex l)
          else 0) (fun _ _ => Nat.zero_le _) (mem_univ _))))
    · exact Nat.zero_le _).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_bool, smul_eq_mul,
    Fintype.card_congr (FL.nearPair l.kind)]
  ring

end Move

variable (R FL Pl lhat) (n : Fin A → Fin A → Fin (U0 + 1))
  (o : (moves R FL Pl).Channel → Fin U1)

/-- The number of units that the party `p` ever holds: the units seen after all moves that it
holds. -/
@[expose] noncomputable def heldCount (p : Fin (A + A')) : ℕ :=
  ((Plan.seenAt n o (Fintype.card (Move R ch FL))).filter
    (Play.Holds (UnitId.holder (moves R FL Pl).channelParty) p)).card

/-- The number of ends of channels of the moves at the party `p`. -/
@[expose] noncomputable def channelEndCount (p : Fin (A + A')) : ℕ :=
  ∑ ν : (moves R FL Pl).Channel, ∑ d : Bool,
    if (moves R FL Pl).channelParty ν d = p then 1 else 0

/-- The units that the role `ρ` reads: the units of its move at each slot of the role, zeros
included, and once more the number of units of its move. -/
@[expose] noncomputable def roleUnits (ρ : (moves R FL Pl).Role) : ℕ :=
  (1 + Fintype.card (((moves R FL Pl).law ρ.1).SlotAt ρ.2)) *
    (towerPlan R FL Pl lhat U0 U1).count n o ρ.1

variable {R FL Pl lhat n o}

/-- The units that the party of a node holds: the initial units of a base party, and the units
of the channels at it. -/
private theorem heldCount_le {ℓf : ℕ} (P : T.Node)
    (hini : ∀ a, Tower.Node.ofChamber (Nat.zero_le J) (ch a) = P →
      ∑ c, ((n a c : ℕ) + n c a) ≤ ℓf) :
    heldCount R FL Pl n o (Pl.party P) ≤
      (if ∃ a, Tower.Node.ofChamber (Nat.zero_le J) (ch a) = P then ℓf else 0) +
        channelEndCount R FL Pl (Pl.party P) + ∑ ν, ∑ d,
          if (moves R FL Pl).channelParty ν d = Pl.party P then (o ν : ℕ) else 0 := by
  have hp (a : Fin A) :
      Pl.party P = Fin.castAdd A' a ↔ Tower.Node.ofChamber (Nat.zero_le J) (ch a) = P := by
    rw [← Pl.party_base, Pl.party.injective.eq_iff, eq_comm]
  rw [heldCount, Plan.card_filter_holds_seenAt, filter_true_of_mem fun ν _ => ν.1.isLt, add_assoc]
  refine add_le_add ?_ (le_of_eq ?_)
  · simp only [hp]
    split_ifs with hB
    · obtain ⟨a₀, rfl⟩ := hB
      simp only [Tower.Node.ofChamber_inj, ch.injective.eq_iff]
      refine le_trans (sum_le_sum fun a _ => sum_le_sum
        (g := fun c => (if a = a₀ then (n a c : ℕ) else 0) + if c = a₀ then (n a c : ℕ) else 0)
        fun c _ => by split_ifs <;> omega) ?_
      simpa [sum_add_distrib, sum_ite_eq'] using hini a₀ rfl
    · exact (sum_eq_zero fun a _ => sum_eq_zero fun c _ => ite_eq_right fun h =>
        hB (h.elim (fun h => ⟨a, h⟩) fun h => ⟨c, h⟩)).le
  · rw [channelEndCount, ← sum_add_distrib]
    exact sum_congr rfl fun ν _ => (sum_congr rfl fun d _ => by split_ifs <;> omega).trans
      sum_add_distrib

/-- **The units that a node ever holds** ([AnthropicVPVNP2026], Theorem H.2(e), p. 46): for
good outcomes, if every place is an end of a near pair, every law has at most `Sm` slots and a
base party has at most `ℓf` initial units, the party of a node ever holds and its roles read at
most `ℓf + 8 m lhat` units at a base party, one unit for every end of a channel at it, and
`4 + (2 |Nr| lengthBound + 1 + Sm) |Kind|` times `8` times the units between its chamber and the
parent and `3` times those between its children and the chamber (at the root: the loads of the
last level). -/
theorem heldCount_add_sum_roleUnits_le (hr : 0 < r) (hb : 0 < b) (hh : 0 < h)
    (hg : ∀ x, (towerPlan R FL Pl lhat U0 U1).Good n o x)
    (hnr : ∀ f : T.Fl, ∃ ν, T.cN ν = f ∨ T.dN ν = f) {Sm : ℕ}
    (hSm : ∀ d, Fintype.card (FL.law d).Slot ≤ Sm) {ℓf : ℕ} (P : T.Node)
    (hini : ∀ a, Tower.Node.ofChamber (Nat.zero_le J) (ch a) = P →
      ∑ c, ((n a c : ℕ) + n c a) ≤ ℓf) :
    heldCount R FL Pl n o (Pl.party P) + ∑ ρ, (if (moves R FL Pl).roleParty ρ = Pl.party P then
        roleUnits R FL Pl lhat n o ρ else 0) ≤
      (if ∃ a, Tower.Node.ofChamber (Nat.zero_le J) (ch a) = P then ℓf + 8 * m * lhat else 0) +
        channelEndCount R FL Pl (Pl.party P) +
        (4 + (2 * Fintype.card T.Nr * FL.lengthBound + 1 + Sm) * Fintype.card FL.Kind) *
          P.lift (fun j c =>
            8 * T.parentUnits (edgeLoads (load lhat (initialCounts n) (outcomeOf R FL Pl o))) j c +
            3 * T.childUnits hh (edgeLoads (load lhat (initialCounts n) (outcomeOf R FL Pl o))) j c)
            (∑ e, edgeLoads (load lhat (initialCounts n) (outcomeOf R FL Pl o)) J e) := by
  let n' := initialCounts n
  let o' := outcomeOf R FL Pl o
  set G := P.lift (fun j c => 8 * T.parentUnits (edgeLoads (load lhat n' o')) j c +
    3 * T.childUnits hh (edgeLoads (load lhat n' o')) j c)
    (∑ e, edgeLoads (load lhat n' o') J e)
  set K := 2 * Fintype.card T.Nr * FL.lengthBound + 1 + Sm
  have hg' (mv : Move R ch FL) : GoodOutcome lhat n' o' mv :=
    (moveOrder R ch FL).apply_symm_apply mv ▸ hg _
  have hch : (∑ ν, ∑ d, if (moves R FL Pl).channelParty ν d = Pl.party P then (o ν : ℕ) else 0) =
      ∑ mv : Move R ch FL, ∑ c, ∑ d, if mv.party (mv.law.channelEnd c d) = P then o' ⟨mv, c⟩
        else 0 :=
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      if_congr Pl.party.injective.eq_iff (by simp [o', outcomeOf]) rfl).trans
      (((moveChannelEquiv R FL Pl).sum_comp fun ν : MoveChannel R ch FL => ∑ d,
        if ν.1.party (ν.1.law.channelEnd ν.2 d) = P then o' ν else 0).trans (Fintype.sum_sigma _))
  have hro : (∑ ρ, if (moves R FL Pl).roleParty ρ = Pl.party P then
      roleUnits R FL Pl lhat n o ρ else 0) = ∑ mv : Move R ch FL, ∑ q, if mv.party q = P then
        (1 + Fintype.card (mv.law.SlotAt q)) * moveCount lhat n' o' mv else 0 :=
    (sum_congr rfl fun _ _ => if_congr Pl.party.injective.eq_iff rfl rfl).trans
      (((Equiv.sigmaCongrLeft (β := fun mv : Move R ch FL => mv.law.Role)
        (moveOrder R ch FL)).sum_comp fun y => if y.1.party y.2 = P then
          (1 + Fintype.card (y.1.law.SlotAt y.2)) * moveCount lhat n' o' y.1 else 0).trans
        (Fintype.sum_sigma _))
  have hmv : ∑ mv : Move R ch FL, ((∑ c, ∑ d, if mv.party (mv.law.channelEnd c d) = P then
      o' ⟨mv, c⟩ else 0) + ∑ q, if mv.party q = P then
        (1 + Fintype.card (mv.law.SlotAt q)) * moveCount lhat n' o' mv else 0) ≤
      4 * (∑ x, if hx : x.Occurs R ch then unitsAt lhat n' o' P (.relay x hx) else 0) +
      K * ∑ l, unitsAt lhat n' o' P (.vertex l) := by
    rw [Move.sum_eq, mul_sum, mul_sum]
    refine add_le_add (sum_le_sum fun x _ => ?_) (sum_le_sum fun l _ => ?_)
    · split_ifs with hx
      · have h1 : _ ≤ 2 * unitsAt lhat n' o' P (.relay x hx) := relay_ends_le hg' hx P
        refine (add_le_add h1 (sum_roles_le P (.relay x hx))).trans_eq ?_
        rw [show Fintype.card (Move.relay x hx : Move R ch FL).law.Slot = 1 from Fintype.card_unit]
        ring
      · exact le_rfl
    · exact (add_le_add (vertex_ends_le hr hb hg' P l) ((sum_roles_le P (.vertex l)).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hSm l.kind) 1)))).trans_eq (by ring)
  have h1 := heldCount_le (R := R) (FL := FL) (Pl := Pl) (n := n) (o := o) P hini
  have h2 := sum_unitsAt_relay_le hh hg' P
  have h4 : K * ∑ l, unitsAt lhat n' o' P (.vertex l) ≤ K * Fintype.card FL.Kind * G :=
    (Nat.mul_le_mul_left _ ((sum_unitsAt_vertex_le hg' hnr P).trans
      (Nat.mul_le_mul_left _ (by cases P <;> simp [Tower.Node.lift, G]; omega)))).trans_eq
      (mul_assoc ..).symm
  rw [hch] at h1
  rw [sum_add_distrib] at hmv
  rw [hro, add_mul]
  have h5 : 8 * m * lhat = 4 * (2 * m * lhat) := by ring
  split_ifs at h1 h2 ⊢ <;> omega

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Units in the end and possible outcomes -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' U0 U1 : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {Pl : Placement T ch A'}
  {lhat : ℕ}

/-! ### The tree -/

/-- The node below the parent on the channel `β` of a relay: the party at its outer end, the
source for `false` and the sink for `true`. -/
@[expose] def Relay.child (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (x : Relay T m A) (β : Bool) :
    T.Node :=
  x.party R ch (bif β then .sink else .source)

/-- The channel `ν` is a child channel of the node `P`: a channel of a relay whose units are done
and whose node below the parent is `P`. -/
@[expose] def IsChild (P : T.Node) : MoveChannel R ch FL → Prop
  | ⟨.relay x _, β⟩ => x.target R ch β = .done ∧ x.child R ch β = P
  | ⟨.vertex _, _⟩ => False

instance (P : T.Node) : DecidablePred (IsChild P : MoveChannel R ch FL → Prop)
  | ⟨.relay x _, β⟩ => inferInstanceAs (Decidable (x.target R ch β = .done ∧ x.child R ch β = P))
  | ⟨.vertex _, _⟩ => inferInstanceAs (Decidable False)

section Channels

variable {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ}

/-- The channels of a relay of a route are never done. -/
private theorem start_target_ne_done {a c : Fin A} {γ : T.X 0} {s : Fin (2 * m)}
    (hx : (Relay.start a c γ s).Occurs R ch) (β : Bool) :
    (Relay.start a c γ s : Relay T m A).target R ch β ≠ .done := by
  have hs := hx.2
  cases β
  · exact stepTarget_ne_done (by omega)
  · simp only [Relay.target]
    split_ifs
    · simp
    · exact stepTarget_ne_done hs

/-- **A done channel of a relay joins a chamber and its parent** ([AnthropicVPVNP2026],
Theorem H.2(b), p. 46): if a relay of the plan uses units and its channel `β` is done, the
channel joins the node below the parent on it and the parent of that node. -/
theorem channelHolders_of_target_eq_done (hh : 0 < h) {x : Relay T m A} (hx : x.Occurs R ch)
    {β : Bool} (hd : x.target R ch β = .done) (hne : moveCount lhat n o (.relay x hx) ≠ 0) :
    channelHolders (⟨.relay x hx, β⟩ : MoveChannel R ch FL) =
      s(x.child R ch β, (x.child R ch β).parent hh (edgeLoads (load lhat n o))) := by
  set L := edgeLoads (load lhat n o)
  have hpar {j : Fin J} (c : T.X j) : (Tower.Node.ofChamber j.isLt.le c).parent hh L =
      .ofChamber j.isLt (T.parentChamber hh L c) := dite_eq_left j.isLt
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e
  · exact absurd hd (start_target_ne_done hx β)
  · obtain rfl : i = T.chosenType hh L j := Decidable.byContradiction fun hi => hne <|
      (moveCount_eq _).trans (ite_eq_right fun h => hi ((Tower.isChosenType_iff hh).1 h))
    have h1 : T.vx (T.chosenType hh L j) (T.e0 e) = T.vx (T.chosenType hh L j) (T.e1 e) :=
      (T.nr_vx0 j.isLt.le _ ⟨e, hx⟩).trans (T.nr_vx1 j.isLt.le _ ⟨e, hx⟩).symm
    cases β <;> simp [channelHolders, Relay.child, Relay.party, Move.party, Move.law, relayLaw,
      relayChannelEnd, RelayRole.elim, hpar, Tower.parentChamber, Tower.hostOf, h1, Sym2.eq_swap]
  · have ht : T.ty e = T.chosenType hh L j :=
      Decidable.byContradiction fun ht => hne <| Nat.eq_zero_of_le_zero <|
        (moveCount_middle_le hx).trans_eq
          (ite_eq_right fun h => ht ((Tower.isChosenType_iff hh).1 h))
    cases β <;> fin_cases s <;> simp only [Relay.target] at hd <;> (try split_ifs at hd) <;>
      simp_all [channelHolders, Relay.child, Relay.party, Move.party, Move.law, relayLaw,
        relayChannelEnd, RelayRole.elim, Tower.parentChamber, Sym2.eq_swap]
  · have hJ (c : T.X J) : (Tower.Node.ofChamber le_rfl c).parent hh L = .root :=
      dite_eq_right (Nat.not_succ_le_self J)
    cases β <;> simp [channelHolders, Relay.child, Relay.party, Move.party, Move.law, relayLaw,
      relayChannelEnd, RelayRole.elim, hJ, Sym2.eq_swap]

/-- The done channels of the relays of an edge at one end carry at most the units on the edge:
the inner relay of the chosen type if the edge is of another type, and else the last relay of the
way of the edge. -/
private theorem sum_done_le_load (j : Fin J) (e : T.Ed j) (β : Bool) :
    (∑ i, relayAlive lhat n o (.inner j i e) β) + ∑ s, (if (Relay.middle j e s : Relay T m A).target
      R ch β = .done then relayAlive lhat n o (.middle j e s) β else 0) ≤
      edgeLoads (load lhat n o) j e := by
  have hh := (T.ty e).pos
  set i₀ := T.chosenType hh (edgeLoads (load lhat n o)) j
  have hI : ∑ i, relayAlive lhat n o (.inner j i e) β ≤
      if T.IsChosenType (edgeLoads (load lhat n o) j) (T.ty e) then 0
      else edgeLoads (load lhat n o) j e := by
    rw [sum_eq_single i₀ (fun i _ hi => Nat.eq_zero_of_le_zero
      ((relayAlive_inner_le j i e β).trans_eq
        (ite_eq_right fun h => hi ((Tower.isChosenType_iff hh).1 h)))) (by simp)]
    split_ifs with ht
    · exact (relayAlive_of_not_occurs (lhat := lhat) (n := n) (o := o)
        (fun hx : (Relay.inner j i₀ e).Occurs R ch => hx ((Tower.isChosenType_iff hh).1 ht)) β).le
    · exact (relayAlive_inner_le j i₀ e β).trans (by split_ifs <;> simp)
  have hM (s : Fin 4) := relayAlive_middle_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch)
    j e s β
  have h3 : T.π (T.e1 e) = T.hostOf (T.ty e) (T.e1 e) →
      relayAlive lhat n o (.middle j e 3) β = 0 := fun hq =>
    relayAlive_of_not_occurs (fun hx : (Relay.middle j e 3).Occurs R ch => hx.2 rfl hq) β
  rw [Fin.sum_univ_four]
  cases β <;> simp only [Relay.target, Fin.isValue, Matrix.cons_val] <;> split_ifs at * <;>
    simp_all [hM 0, hM 2, hM 3]

/-- The done channels of the relays of an edge at the node `P`: at most the units on the edge if an
end of the edge is `P`, and none otherwise. -/
private theorem sum_done_le (P : T.Node) (j : Fin J) (e : T.Ed j) (β : Bool) :
    (∑ i, if (Relay.inner j i e : Relay T m A).target R ch β = .done ∧
      (Relay.inner j i e).child R ch β = P then relayAlive lhat n o (.inner j i e) β else 0) +
    ∑ s, (if (Relay.middle j e s : Relay T m A).target R ch β = .done ∧
      (Relay.middle j e s).child R ch β = P then relayAlive lhat n o (.middle j e s) β else 0) ≤
      if Tower.Node.ofChamber j.isLt.le (bif β then T.e1 e else T.e0 e) = P then
        edgeLoads (load lhat n o) j e else 0 := by
  have hI (i : Fin h) : (Relay.inner j i e : Relay T m A).child R ch β =
      Tower.Node.ofChamber j.isLt.le (bif β then T.e1 e else T.e0 e) := by cases β <;> rfl
  have hM (s : Fin 4) : (Relay.middle j e s : Relay T m A).target R ch β = .done →
      (Relay.middle j e s).child R ch β =
        Tower.Node.ofChamber j.isLt.le (bif β then T.e1 e else T.e0 e) := by
    cases β <;> fin_cases s <;> simp [Relay.target, Relay.child, Relay.party, RelayRole.elim]
  split_ifs with hP
  · exact (add_le_add (sum_le_sum fun _ _ => by split_ifs <;> simp)
      (sum_le_sum fun _ _ => by split_ifs <;> simp_all)).trans (sum_done_le_load j e β)
  · exact Nat.le_zero.2 (Nat.add_eq_zero_iff.2 ⟨sum_eq_zero fun i _ => ite_eq_right fun h =>
      hP (h.2 ▸ hI i).symm, sum_eq_zero fun s _ => ite_eq_right fun h =>
        hP ((hM s h.1).symm.trans h.2)⟩)

/-- The alive units of the child channels of a node are at most the units between the node and
its parent. -/
private theorem sum_isChild_le (P : T.Node) :
    ∑ ν : MoveChannel R ch FL with IsChild P ν, alive lhat n o ν ≤
      P.lift (T.parentUnits (edgeLoads (load lhat n o))) 0 := by
  let L := edgeLoads (load lhat n o)
  set childSum : Relay T m A → ℕ := fun x =>
    ∑ β, if x.target R ch β = .done ∧ x.child R ch β = P then relayAlive lhat n o x β else 0
  rw [sum_filter, Fintype.sum_sigma, Move.sum_eq, sum_eq_zero (s := univ (α := VertexMove FL))
    fun _ _ => sum_eq_zero fun _ _ => ite_eq_right fun h => h.elim, add_zero]
  rw [show (∑ x, if hx : x.Occurs R ch then ∑ β, if IsChild P ⟨.relay x hx, β⟩ then
      alive lhat n o ⟨.relay x hx, β⟩ else 0 else 0) = ∑ x, childSum x from
    sum_congr rfl fun x _ => by
      by_cases hx : x.Occurs R ch
      · exact (dite_eq_left hx).trans (sum_congr rfl fun β _ =>
          if_congr Iff.rfl (relayAlive_of_occurs hx β).symm rfl)
      · simp [hx, childSum, relayAlive_of_not_occurs hx]]
  have hS : ∑ a, ∑ c, ∑ γ, ∑ s, childSum (.start a c γ s) = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun c _ => sum_eq_zero fun γ _ => sum_eq_zero fun s _ =>
      sum_eq_zero fun β _ => by
        by_cases hx : (Relay.start a c γ s).Occurs R ch
        · exact ite_eq_right fun h => start_target_ne_done hx β h.1
        · simp [relayAlive_of_not_occurs hx]
  have hIM (j : Fin J) :
      (∑ i, ∑ e, childSum (.inner j i e)) + (∑ e, ∑ s, childSum (.middle j e s)) ≤
        atNode j.isLt.le P (T.parentUnits L j) := by
    rw [atNode, Tower.sum_ite_incidentSum, sum_comm, ← sum_add_distrib]
    exact sum_le_sum fun e _ => (congrArg₂ (· + ·) sum_comm sum_comm).trans_le
      (sum_add_distrib.symm.trans_le ((sum_le_sum fun β _ => sum_done_le P j e β).trans_eq
        (by simp only [Fintype.sum_bool, Bool.cond_false, Bool.cond_true, add_comm, L])))
  have hF : ∑ e : T.Ed J, childSum (.final e) ≤ atNode le_rfl P (T.parentUnits L J) := by
    rw [atNode, Tower.sum_ite_incidentSum]
    refine sum_le_sum fun e _ => ?_
    have h0 := relayAlive_final_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) e false
    have h1 := relayAlive_final_le (lhat := lhat) (n := n) (o := o) (R := R) (ch := ch) e true
    simp only [childSum, Fintype.sum_bool, Relay.target, Relay.child, Relay.party, RelayRole.elim,
      true_and, Bool.cond_true, Bool.cond_false, L]
    split_ifs <;> omega
  rw [Relay.sum_eq, hS, zero_add, ← add_assoc, ← sum_add_distrib]
  exact (add_le_add (sum_le_sum fun j _ => hIM j) hF).trans_eq
    (Tower.Node.sum_ofChamber_castSucc (T.parentUnits L) P)

end Channels

/-! ### The current units in the end -/

/-- The target of a channel of a relay of the plan that is a relay is a relay of the plan that is
used and that is given the units with its own target. -/
private theorem Relay.occurs_of_target_eq_relay {x y : Relay T m A} (hx : x.Occurs R ch)
    {d : Bool} (h : x.target R ch d = .relay y) (L : Target T m A → ℕ) :
    y.Occurs R ch ∧ y.Active L ∧ y.input = .relay y := by
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e <;> cases d <;>
    (try fin_cases s) <;> simp only [Relay.target] at h <;> (try split_ifs at h) <;>
    first
    | (cases h; simp_all [Relay.Occurs, Relay.Active, Relay.input])
    | simp_all

/-- The target of an initial unit that is a relay is a relay of the plan that is used and that is
given the units with its own target. -/
private theorem occurs_of_initialTarget_eq_relay {a c : Fin A} {k : ℕ} {y : Relay T m A}
    (h : initialTarget R ch a c k = .relay y) (L : Target T m A → ℕ) :
    y.Occurs R ch ∧ y.Active L ∧ y.input = .relay y := by
  unfold initialTarget at h
  split_ifs at h with hac hs
  · cases h
    exact ⟨⟨hac, hs.2⟩, trivial, rfl⟩
  · simp at h

/-- The end segments of the outer steps of the way of an edge join different places. -/
private theorem not_isDiag_segment {j : ℕ} (hj : j < J) {i : Fin h} {c : T.X j}
    (hc : T.hostOf i c ≠ T.π c) : ¬ (s(T.co i (T.hostOf i c), T.co i c) : Sym2 T.Fl).IsDiag :=
  fun hd => hc ((T.vx_co hj i).1 (Prod.ext (by simp [T.host_vx hj, T.π_vx hj])
    (by simpa [T.π_co hj] using Sym2.mk_isDiag_iff.1 hd)))

variable {n : Fin A → Fin A → Fin (U0 + 1)} {o : (moves R FL Pl).Channel → Fin U1}

/-- An alive unit whose target is not done is given at a slot. -/
private theorem exists_mem_givenUnits {u : PlanUnit R FL Pl U0 U1}
    (hu : IsAlive R FL Pl lhat n o u) (hd : unitTarget R FL Pl u ≠ .done) :
    ∃ z : MoveSlot R ch FL, u ∈ givenUnits R FL Pl lhat n o z := by
  set L := load lhat (initialCounts n) (outcomeOf R FL Pl o)
  have relay {x : Relay T m A} (hx : x.Occurs R ch) (ha : x.Active L)
      (ht : unitTarget R FL Pl u = x.input) :
      ∃ z : MoveSlot R ch FL, u ∈ givenUnits R FL Pl lhat n o z :=
    ⟨⟨.relay x hx, ()⟩, mem_givenUnits_relay.2 ⟨ha, hu, ht⟩⟩
  rcases hτ : unitTarget R FL Pl u with _ | ⟨j, e⟩ | y | ⟨j, i, ω, q⟩
  · exact absurd hτ hd
  · have hh := (T.ty e).pos
    revert e
    refine Fin.lastCases (fun e hτ => relay (x := .final e) trivial trivial hτ) (fun j e hτ => ?_) j
    have hi := Tower.isChosenType_chosenType hh (edgeLoads L) j
    by_cases ht : T.ty e = T.chosenType hh (edgeLoads L) j
    · exact relay (x := .middle j e 0) ⟨nofun, nofun⟩ (fun _ => ht ▸ hi) (by simp [hτ, Relay.input])
    · exact relay (x := .inner j _ e) ht hi hτ
  · obtain ⟨hy₁, hy₂, hy₃⟩ : y.Occurs R ch ∧ y.Active L ∧ y.input = .relay y := by
      cases u with
      | init a c k => exact occurs_of_initialTarget_eq_relay hτ L
      | new ν k =>
        rcases hw : moveChannelEquiv R FL Pl ν with ⟨⟨x, hx⟩ | l, d⟩ <;> rw [unitTarget, hw] at hτ
        · exact Relay.occurs_of_target_eq_relay hx hτ L
        · cases hτ
    exact relay hy₁ hy₂ (hτ.trans hy₃.symm)
  · have hq : ¬ q.IsDiag := by
      cases u with
      | init a c k =>
        simp only [unitTarget, initialTarget] at hτ
        split_ifs at hτ
        simp at hτ
      | new ν k =>
        rcases hw : moveChannelEquiv R FL Pl ν with ⟨⟨x, hx⟩ | l, d⟩ <;> rw [unitTarget, hw] at hτ
        · obtain ⟨-, e, rfl, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩ := Relay.of_target_eq_segment hτ
          exacts [not_isDiag_segment j.isLt (hx.1 rfl), not_isDiag_segment j.isLt (hx.2 rfl).symm]
        · cases hτ
    obtain ⟨-, d₀, -⟩ := VertexMove.exists_fits (FL := FL) L j i ω
    obtain ⟨d, hd⟩ := VertexMove.exists_isPicked L (⟨j, i, ω, d₀⟩ : VertexMove FL)
    set t := (⟨j, i, ω, d⟩ : VertexMove FL).minUnits L
    have ht : moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) (.vertex ⟨j, i, ω, d⟩) = t :=
      (moveCount_eq _).trans (ite_eq_left hd)
    have hrk : unitRank R FL Pl lhat n o u < FL.slotCount d q * t := by
      have h := rk_lt (idx := unitIndex R FL Pl) (key := unitTarget R FL Pl) (mem_aliveUnits.2 hu)
      rw [hτ, ← load_eq_card] at h
      exact h.trans_le (hd.1 q hq)
    have htpos : 0 < t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrk
    obtain ⟨e, -, he1, he2⟩ := exists_rk (idx := fun e => (Fintype.equivFin (FL.law d).Slot e : ℕ))
      (key := FL.slotPair d) (fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)) univ q
      (w := unitRank R FL Pl lhat n o u / t) ((Nat.div_lt_iff_lt_mul htpos).2 hrk)
    refine ⟨⟨.vertex ⟨j, i, ω, d⟩, e⟩, mem_givenUnits_vertex.2 ⟨hd, hu, by rw [hτ, he1],
      ht ▸ (Nat.mul_le_mul_right t he2.le).trans (Nat.div_mul_le_self _ _), ?_⟩⟩
    rw [ht, show FL.slotRank d e = unitRank R FL Pl lhat n o u / t from he2, add_mul, one_mul]
    exact Nat.lt_div_mul_add htpos

/-- **The current units in the end** ([AnthropicVPVNP2026], Theorem H.2(b), p. 46): an alive unit
that is current after all moves is done. -/
theorem unitTarget_eq_done_of_mem_cur {u : PlanUnit R FL Pl U0 U1}
    (hu : u ∈ (towerPlan R FL Pl lhat U0 U1).cur n o (Fintype.card (Move R ch FL)))
    (ha : IsAlive R FL Pl lhat n o u) : unitTarget R FL Pl u = .done := by
  by_contra hd
  obtain ⟨z, hz⟩ := exists_mem_givenUnits ha hd
  exact (Plan.mem_cur.1 hu).2 ((moveSlotEquiv R FL Pl).symm z)
    ((moveSlotEquiv R FL Pl).symm z).1.isLt
    (show u ∈ givenUnits R FL Pl lhat n o _ by rwa [Equiv.apply_symm_apply])

/-! ### The units between the nodes and their parents -/

variable (R FL Pl lhat n o) in
/-- The alive units between the node `P` and its parent: the alive units of the child channels of
`P`. -/
noncomputable def assignedUnits (P : T.Node) : Finset (PlanUnit R FL Pl U0 U1) :=
  (aliveUnits R FL Pl lhat n o).filter fun u =>
    ∃ ν k, u = .new ν k ∧ IsChild P (moveChannelEquiv R FL Pl ν)

/-- The new units between the node `P` and its parent: the alive units of the child channels of
`P`. -/
@[simp]
theorem new_mem_assignedUnits {P : T.Node} {ν : (moves R FL Pl).Channel} {k : Fin U1} :
    (.new ν k : PlanUnit R FL Pl U0 U1) ∈ assignedUnits R FL Pl lhat n o P ↔
      (k : ℕ) < alive lhat (initialCounts n) (outcomeOf R FL Pl o) (moveChannelEquiv R FL Pl ν) ∧
        IsChild P (moveChannelEquiv R FL Pl ν) := by
  simp only [assignedUnits, mem_filter, mem_aliveUnits, IsAlive, UnitId.new.injEq]
  exact ⟨fun ⟨h1, _, _, ⟨rfl, rfl⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ν, k, ⟨rfl, rfl⟩, h2⟩⟩

/-- The initial units are not between a node and its parent. -/
@[simp]
theorem init_notMem_assignedUnits {P : T.Node} {a c : Fin A} {k : Fin U0} :
    (.init a c k : PlanUnit R FL Pl U0 U1) ∉ assignedUnits R FL Pl lhat n o P := by
  simp [assignedUnits]

/-- **The units between a node and its parent** ([AnthropicVPVNP2026], Theorem H.2(b), p. 46):
the alive units of the child channels of a node are at most the units between the node and its
parent. -/
theorem card_assignedUnits_le (P : T.Node) :
    (assignedUnits R FL Pl lhat n o P).card ≤
      P.lift (T.parentUnits (edgeLoads (load lhat (initialCounts n) (outcomeOf R FL Pl o)))) 0 := by
  set e := moveChannelEquiv R FL Pl
  set al := alive lhat (initialCounts n) (outcomeOf R FL Pl o)
  calc (assignedUnits R FL Pl lhat n o P).card ≤ ((univ.filter fun ν => IsChild P (e ν)).biUnion
        fun ν => (univ.filter fun k : Fin U1 => (k : ℕ) < al (e ν)).image (.new ν)).card :=
        card_le_card fun u hu => by
          obtain ⟨-, ν, k, rfl, -⟩ := mem_filter.mp hu
          simpa using (new_mem_assignedUnits.mp hu).symm
    _ ≤ ∑ ν ∈ univ.filter fun ν => IsChild P (e ν), al (e ν) :=
        card_biUnion_le.trans (sum_le_sum fun ν _ => card_image_le.trans
          (by rw [Fin.card_filter_val_lt]; exact min_le_right _ _))
    _ = ∑ ν with IsChild P ν, al ν :=
        sum_equiv e (fun _ => by simp) (fun _ _ => rfl)
    _ ≤ _ := sum_isChild_le P

variable (R FL Pl U0) in
/-- The dead units: the last unit of every channel, which is never moved again. -/
@[expose] noncomputable def deadUnits (o : (moves R FL Pl).Channel → Fin U1) :
    Finset (PlanUnit R FL Pl U0 U1) :=
  univ.image fun ν => .new ν (o ν)

/-! ### Possible outcomes -/

/-- An outcome of a move is good if it is the number of bits on its channels for an index for
every bit, over the number of bits of a unit. -/
private theorem goodOutcome_of_length {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ}
    {ub : ℕ} (hub : 0 < ub) {mv : Move R ch FL}
    (ι : Fin (moveCount lhat n o mv * ub) → mv.law.Index)
    (hι : ∀ ν, o ⟨mv, ν⟩ = (∑ k, (mv.law.labelLength + mv.law.length (ι k) ν)) / ub) :
    GoodOutcome lhat n o mv := by
  rcases mv with ⟨x, hx⟩ | l
  · intro ν
    rw [hι ν]
    simp [Move.law, relayLaw, Nat.mul_div_cancel _ hub]
  change l.OutcomeShort o (moveCount lhat n o (.vertex l)) ∧
    ∀ ν, moveCount lhat n o (.vertex l) ≤ o ⟨.vertex l, ν⟩
  revert ι
  generalize moveCount lhat n o (.vertex l) = t
  intro ι hι
  refine ⟨Nat.le_of_mul_le_mul_right (c := ub ^ 2) ?_ (by positivity), fun ν => ?_⟩
  · calc (r * b * ∑ ν, o ⟨.vertex l, ν⟩ ^ 2) * ub ^ 2 =
          r * b * ∑ ν, (o ⟨.vertex l, ν⟩ * ub) ^ 2 := by
          simp only [mul_pow, sum_mul, mul_assoc]
      _ ≤ r * b * ∑ ν, (t * ub) *
          ∑ k, ((FL.law l.kind).labelLength + (FL.law l.kind).length (ι k) ν) ^ 2 := by
          refine Nat.mul_le_mul_left _ (sum_le_sum fun ν _ => ?_)
          have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (t * ub))))
            (f := fun k => (FL.law l.kind).labelLength + (FL.law l.kind).length (ι k) ν)
          rw [card_univ, Fintype.card_fin] at hcs
          exact (Nat.pow_le_pow_left (hι ν ▸ Nat.div_mul_le_self _ _) 2).trans hcs
      _ = (t * ub) *
          ∑ k, r * b * ∑ ν, ((FL.law l.kind).labelLength + (FL.law l.kind).length (ι k) ν) ^ 2 := by
          sum_ring
      _ ≤ (t * ub) * ∑ _k : Fin (t * ub), FL.lengthBound :=
          Nat.mul_le_mul_left _ (sum_le_sum fun k _ => FL.sum_length_sq_le l.kind (ι k))
      _ = FL.lengthBound * t ^ 2 * ub ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  · rw [hι ν, Nat.le_div_iff_mul_le hub]
    exact (by simp : t * ub = ∑ _k : Fin (t * ub), 1).trans_le
      (sum_le_sum fun k _ => (FL.labelLength_pos l.kind).trans (Nat.le_add_right _ _))

/-- **Possible outcomes are good** ([AnthropicVPVNP2026], Section H.2, law moves, p. 45): an
outcome of a move of the tower plan that is possible for units of `ub > 0` bits is
good. -/
theorem towerPlan_good_of_possible {ub : ℕ} (hub : 0 < ub) {x : Fin (Fintype.card (Move R ch FL))}
    (hp : (towerPlan R FL Pl lhat U0 U1).Possible n o ub x) :
    (towerPlan R FL Pl lhat U0 U1).Good n o x := by
  obtain ⟨ι, hι⟩ := hp
  exact goodOutcome_of_length hub ι fun ν => (outcomeOf_moveOrder o x ν).trans (hι ν)

/-- For a good outcome, all units of a channel but the last are alive. -/
theorem alive_eq_of_goodOutcome {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ}
    {ν : MoveChannel R ch FL} (hg : GoodOutcome lhat n o ν.1) : alive lhat n o ν = o ν := by
  rcases ν with ⟨⟨x, hx⟩ | l, ν⟩
  · exact (ite_eq_left (hg ν)).trans (hg ν).symm
  · exact ite_eq_left hg.1

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end
