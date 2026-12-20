/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Moves
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TowerPlan.Laws
public import CslibFrontier.Foundations.Combinatorics.CoveringTower.Tree
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The tower plan: relays, moves, holders, loads, and sizes

The tower plan of [AnthropicVPVNP2026] (proof of Theorem H.2) moves the units of a network along a
covering tower until all of them join a node and its parent in the tree of the tower
(`Cslib.CoveringTower.Tower.Node`). This file defines the relays (`Relay`), targets (`Target`),
law moves (`VertexMove`), all moves (`Move`) ordered by non-decreasing time (`moveOrder`), node
placements (`Placement`), holders of units (`Target.holders`), alive units and loads (`moveCount`,
`alive`, `load`, `GoodOutcome`), the resulting `Cut.Plan` (`towerPlan`), and cardinality bounds for
the plan (`SizeBound`, `numUnits`) together with existence of a placement (`exists_placement`).

## Main definitions

* `Relay`, `Relay.party`, `Relay.Occurs`, `Relay.time`, `Target`, `Target.time`, `endTime`,
  `stepTarget`, `Relay.target`, `Relay.input`, `batchChamber`, `initialTarget`: relays, targets,
  and their times.
* `VertexMove`, `VertexMove.withKind`, `Move`, `Move.law`, `Move.party`, `Move.time`,
  `Move.target`, `Move.isVertex`, `Placement`, `moveOrder`, `moves`, `MoveChannel`, `MoveSlot`,
  `moveChannelEquiv`, `moveSlotEquiv`: the moves of the tower plan and their order.
* `Target.holders`, `channelHolders`, `initialHolders`: the two nodes holding units of a target.
* `InitialBound`, `initialLoad`, `VertexMove.OutcomeShort`, `aliveGiven`, `loadGiven`,
  `edgeLoads`, `Relay.Active`, `VertexMove.Fits`, `VertexMove.minUnits`, `VertexMove.IsPicked`,
  `countOfLoad`, `countBefore`, `moveCount`, `alive`, `load`, `GoodOutcome`: counts, loads, and
  allowed outcomes.
* `PlanUnit`, `initialCounts`, `outcomeOf`, `unitTarget`, `IsAlive`, `aliveUnits`, `unitIndex`,
  `unitRank`, `VertexLaws.slotRank`, `slotInput`, `givenUnits`, `towerPlan`: the tower plan as a
  `Cut.Plan`.
* `SizeBound`, `numUnits`: size bounds and unit counts of the play.

## Main results

* `Relay.sum_eq`, `Relay.party_injective`, `Relay.time_lt_time_target`, `Relay.time_input_le`:
  relay structure and timing.
* `VertexMove.sum_eq`, `Move.sum_eq`, `Move.party_injective`, `Move.time_lt_time_target`,
  `lt_of_time_moveOrder_lt`: move sums, injectivity, and time ordering.
* `holders_stepTarget`, `holders_initialTarget`, `holders_target`: holders match their targets.
* `moveCount_eq`, `VertexMove.kind_eq_of_isPicked`, `moveCount_congr`, `load_congr`,
  `goodOutcome_congr`: causal determination of move counts, loads, and good outcomes.
* `load_eq_card`: the load of a target equals the number of alive units with that target.
* `card_relay_le`, `card_vertexMove_le`, `card_move_le`, `card_moveChannel_le`,
  `card_moveSlot_le`, `card_role_le`, `card_target_le`, `card_planUnit`, `card_planUnit_le`,
  `card_node_le`, `Placement.card_node`, `exists_placement`: cardinality bounds and placement
  existence.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Theorem H.2(d), p. 46, and its proof ("Start", "One stage", "For (d)", pp. 46–48); modules
  `Nc.Tow.Net`, `Nc.Tow.Ends`, `Nc.Tow.Flow`, `Nc.Tow.Tree`, `Nc.Tow.Plan`, `Nc.Tow.Cards`,
  `Nc.Tow.PlaceE`
-/

/-! ## Relays and targets -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower

variable {h b D J r m Uu A : ℕ}

/-- The relays of the tower plan. -/
inductive Relay (T : Tower h b D J r) (m A : ℕ) where
  /-- Step `s` of the route of the units from the base party `a` to the base party `c` that are
  led through the chamber `γ`. -/
  | start (a c : Fin A) (γ : T.X 0) (s : Fin (2 * m))
  /-- The units on the edge `e` of the stage `j`, relayed through the host of type `i` of its
  ends. -/
  | inner (j : Fin J) (i : Fin h) (e : T.Ed j)
  /-- Step `s` of the way of the units on the edge `e` of the stage `j` through the hosts and
  the images of its ends in the next level. -/
  | middle (j : Fin J) (e : T.Ed j) (s : Fin 4)
  /-- The units on an edge of the last stage, relayed through the root. -/
  | final (e : T.Ed J)

/-- Equivalence decomposing `Relay T m A` into its four constructor families. -/
private def Relay.equiv (T : Tower h b D J r) (m A : ℕ) :
    Relay T m A ≃
      (Fin A × Fin A × T.X 0 × Fin (2 * m)) ⊕
      ((j : Fin J) × Fin h × T.Ed j) ⊕
      ((j : Fin J) × T.Ed j × Fin 4) ⊕
      T.Ed J where
  toFun
    | .start a c γ s => .inl (a, c, γ, s)
    | .inner j i e => .inr (.inl ⟨j, i, e⟩)
    | .middle j e s => .inr (.inr (.inl ⟨j, e, s⟩))
    | .final e => .inr (.inr (.inr e))
  invFun
    | .inl (a, c, γ, s) => .start a c γ s
    | .inr (.inl ⟨j, i, e⟩) => .inner j i e
    | .inr (.inr (.inl ⟨j, e, s⟩)) => .middle j e s
    | .inr (.inr (.inr e)) => .final e
  left_inv
    | .start .. | .inner .. | .middle .. | .final .. => rfl
  right_inv
    | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => rfl

@[no_expose] instance (T : Tower h b D J r) (m A : ℕ) : DecidableEq (Relay T m A) :=
  letI : DecidableEq ((j : Fin J) × T.Ed j × Fin 4 ⊕ T.Ed J) := instDecidableEqSum
  letI : DecidableEq ((j : Fin J) × Fin h × T.Ed j ⊕ (j : Fin J) × T.Ed j × Fin 4 ⊕ T.Ed J) :=
    instDecidableEqSum
  letI : DecidableEq
      (Fin A × Fin A × T.X 0 × Fin (2 * m) ⊕
        (j : Fin J) × Fin h × T.Ed j ⊕ (j : Fin J) × T.Ed j × Fin 4 ⊕ T.Ed J) :=
    instDecidableEqSum
  (Relay.equiv T m A).decidableEq

@[no_expose] instance (T : Tower h b D J r) (m A : ℕ) : Fintype (Relay T m A) :=
  Fintype.ofEquiv _ (Relay.equiv T m A).symm

/-- A sum over the relays, by their kinds. -/
theorem Relay.sum_eq {T : Tower h b D J r} {M : Type*} [AddCommMonoid M] (g : Relay T m A → M) :
    ∑ x, g x = (∑ a, ∑ c, ∑ γ, ∑ s, g (.start a c γ s)) + ((∑ j, ∑ i, ∑ e, g (.inner j i e)) +
      ((∑ j, ∑ e, ∑ s, g (.middle j e s)) + ∑ e, g (.final e))) := by
  rw [← (Relay.equiv T m A).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  rfl

/-- The targets: what becomes of the units of a channel. -/
inductive Target (T : Tower h b D J r) (m A : ℕ) where
  /-- The units stay between a node and its parent. -/
  | done
  /-- The units lie on an edge of the stage `j`. -/
  | edge (j : Fin (J + 1)) (e : T.Ed j)
  /-- The units are given in a relay. -/
  | relay (x : Relay T m A)
  /-- The units are end segments on the pair `q` of places of the vertex `ω`. -/
  | segment (j : Fin J) (i : Fin h) (ω : T.V (j + 1) i) (q : Sym2 T.Fl)

/-- Equivalence decomposing `Target T m A` into its four constructor families. -/
private def Target.equiv (T : Tower h b D J r) (m A : ℕ) :
    Target T m A ≃
      Unit ⊕
      ((j : Fin (J + 1)) × T.Ed j) ⊕
      Relay T m A ⊕
      ((j : Fin J) × (i : Fin h) × T.V (j + 1) i × Sym2 T.Fl) where
  toFun
    | .done => .inl ()
    | .edge j e => .inr (.inl ⟨j, e⟩)
    | .relay x => .inr (.inr (.inl x))
    | .segment j i ω q => .inr (.inr (.inr ⟨j, i, ω, q⟩))
  invFun
    | .inl () => .done
    | .inr (.inl ⟨j, e⟩) => .edge j e
    | .inr (.inr (.inl x)) => .relay x
    | .inr (.inr (.inr ⟨j, i, ω, q⟩)) => .segment j i ω q
  left_inv
    | .done | .edge .. | .relay .. | .segment .. => rfl
  right_inv
    | .inl () | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr _)) => rfl

@[no_expose] instance (T : Tower h b D J r) (m A : ℕ) : DecidableEq (Target T m A) :=
  letI : DecidableEq
      (Relay T m A ⊕ (j : Fin J) × (i : Fin h) × T.V (j + 1) i × Sym2 T.Fl) :=
    instDecidableEqSum
  letI : DecidableEq
      ((j : Fin (J + 1)) × T.Ed j ⊕
        Relay T m A ⊕ (j : Fin J) × (i : Fin h) × T.V (j + 1) i × Sym2 T.Fl) :=
    instDecidableEqSum
  letI : DecidableEq
      (Unit ⊕ (j : Fin (J + 1)) × T.Ed j ⊕
        Relay T m A ⊕ (j : Fin J) × (i : Fin h) × T.V (j + 1) i × Sym2 T.Fl) :=
    instDecidableEqSum
  (Target.equiv T m A).decidableEq

@[no_expose] instance (T : Tower h b D J r) (m A : ℕ) : Fintype (Target T m A) :=
  Fintype.ofEquiv _ (Target.equiv T m A).symm

variable {T : Tower h b D J r}

namespace Relay

variable (R : Routes T m Uu) (ch : Fin A ↪ T.X 0)

/-- The three parties of a relay: the units between `source` and `sink` are led through
`via`. -/
@[expose] def party : Relay T m A → RelayRole → T.Node
  | .start a c γ s => RelayRole.elim (.ofChamber (Nat.zero_le J) (R.pn (ch a) (ch c) γ s))
      (.ofChamber (Nat.zero_le J) (R.pn (ch a) (ch c) γ (s + 1)))
      (.ofChamber (Nat.zero_le J) (ch c))
  | .inner j i e => RelayRole.elim (.ofChamber j.isLt.le (T.e0 e))
      (.ofChamber j.isLt (T.hostOf i (T.e0 e))) (.ofChamber j.isLt.le (T.e1 e))
  | .middle j e s =>
    let host₀ : T.Node := .ofChamber j.isLt (T.hostOf (T.ty e) (T.e0 e))
    let host₁ : T.Node := .ofChamber j.isLt (T.hostOf (T.ty e) (T.e1 e))
    let image₀ : T.Node := .ofChamber j.isLt (T.π (T.e0 e))
    let image₁ : T.Node := .ofChamber j.isLt (T.π (T.e1 e))
    RelayRole.elim (![.ofChamber j.isLt.le (T.e0 e), host₀, image₀, image₁] s)
      (![host₀, image₀, image₁, host₁] s) (.ofChamber j.isLt.le (T.e1 e))
  | .final e => RelayRole.elim (.ofChamber le_rfl (T.e0 e)) .root (.ofChamber le_rfl (T.e1 e))

/-- The relay is a move of the plan: its three parties are different. A step of a route is
before the first visit of the last chamber, the host of an inner relay is of another type than
the edge, and trivial steps of the way of an edge are omitted. -/
@[expose] def Occurs : Relay T m A → Prop
  | .start a c γ s => a ≠ c ∧ s.val + 1 < R.pl (ch a) (ch c) γ
  | .inner _ i e => T.ty e ≠ i
  | .middle _ e s => (s = 1 → T.hostOf (T.ty e) (T.e0 e) ≠ T.π (T.e0 e)) ∧
      (s = 3 → T.π (T.e1 e) ≠ T.hostOf (T.ty e) (T.e1 e))
  | .final _ => True

instance : DecidablePred (Occurs R ch : Relay T m A → Prop)
  | .start .. => inferInstanceAs (Decidable (_ ∧ _))
  | .inner .. => inferInstanceAs (Decidable (_ ≠ _))
  | .middle .. => inferInstanceAs (Decidable (_ ∧ _))
  | .final _ => inferInstanceAs (Decidable True)

variable {R ch}

/-- The three parties of a relay of the plan are different. -/
theorem party_injective {x : Relay T m A} (hx : x.Occurs R ch) :
    Function.Injective (x.party R ch) := by
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e
  · obtain ⟨-, -, -, h3⟩ := R.exists_edge (ch a) (ch c) γ (s := s) (Nat.lt_of_succ_lt hx.2)
    exact RelayRole.elim_injective (by simpa using h3)
      (by simpa using R.pn_ne _ _ _ (Nat.lt_of_succ_lt hx.2))
      (by simpa using R.pn_ne _ _ _ hx.2)
  · exact RelayRole.elim_injective (Tower.Node.ofChamber_ne_of_ne (by omega))
      (by simpa using T.e_ne e) (Tower.Node.ofChamber_ne_of_ne (by omega))
  · have h3 {c : T.X j} {c' : T.X (j + 1)} :
        (.ofChamber j.isLt.le c : T.Node) ≠ .ofChamber j.isLt c' :=
      Tower.Node.ofChamber_ne_of_ne (by omega)
    rcases s with ⟨_ | _ | _ | _ | _, hs⟩
    exacts [RelayRole.elim_injective h3 (by simpa using T.e_ne e) h3.symm,
      RelayRole.elim_injective (by simpa using hx.1 rfl) h3.symm h3.symm,
      RelayRole.elim_injective (by simpa using T.π_ne j.isLt e) h3.symm h3.symm,
      RelayRole.elim_injective (by simpa using hx.2 rfl) h3.symm h3.symm, by omega]
  · exact RelayRole.elim_injective Tower.Node.ofChamber_ne_root (by simpa using T.e_ne e)
      Tower.Node.ofChamber_ne_root.symm

variable (m) in
/-- The time of a relay: the relays of the routes come first, then those of the stages. -/
@[expose] def time : Relay T m A → ℕ
  | .start _ _ _ s => s
  | .inner j _ _ => 2 * m + 6 * j
  | .middle j _ s => 2 * m + 6 * j + s
  | .final _ => 2 * m + 6 * J

end Relay

/-- The end of time: all moves are earlier. -/
@[expose] def endTime (J m : ℕ) : ℕ := 2 * m + 6 * J + 1

/-- The time until which all channels with a target have been made. -/
@[expose] def Target.time : Target T m A → ℕ
  | .done => endTime J m
  | .edge j _ => 2 * m + 6 * j
  | .relay x => x.time m
  | .segment j _ _ _ => 2 * m + 6 * j + 4

/-- The target of the units on step `s` of the route from `c` to `c'` through `γ`: the edge of
the step, if there is one. -/
@[expose] def stepTarget (R : Routes T m Uu) (c c' γ : T.X 0) (s : ℕ) : Target T m A :=
  ((R.path c c' γ)[s]?).elim .done (.edge 0)

private theorem two_mul_le_time_stepTarget (R : Routes T m Uu) (c c' γ : T.X 0) (s : ℕ) :
    2 * m ≤ (stepTarget R c c' γ s : Target T m A).time := by
  unfold stepTarget
  cases (R.path c c' γ)[s]? <;>
    simp only [Option.elim, Target.time, endTime, Fin.val_zero] <;> omega

namespace Relay

variable (R : Routes T m Uu) (ch : Fin A ↪ T.X 0)

/-- The targets of the two channels of a relay. -/
@[expose] def target : Relay T m A → Bool → Target T m A
  | .start a c γ s, false => stepTarget R (ch a) (ch c) γ s
  | .start a c γ s, true =>
    if hs : s.val + 1 < 2 * m ∧ s.val + 2 < R.pl (ch a) (ch c) γ then
      .relay (.start a c γ ⟨s.val + 1, hs.1⟩)
    else stepTarget R (ch a) (ch c) γ (s + 1)
  | .inner _ _ _, _ => .done
  | .middle j e s, false =>
    ![.done,
      .segment j (T.ty e) (T.πV (T.vx (T.ty e) (T.e0 e)))
        s(T.co (T.ty e) (T.hostOf (T.ty e) (T.e0 e)), T.co (T.ty e) (T.e0 e)),
      .edge j.succ (T.πE e),
      .segment j (T.ty e) (T.πV (T.vx (T.ty e) (T.e1 e)))
        s(T.co (T.ty e) (T.hostOf (T.ty e) (T.e1 e)), T.co (T.ty e) (T.e1 e))] s
  | .middle j e s, true =>
    ![if T.hostOf (T.ty e) (T.e0 e) ≠ T.π (T.e0 e) then .relay (.middle j e 1)
      else .relay (.middle j e 2),
      .relay (.middle j e 2),
      if T.π (T.e1 e) ≠ T.hostOf (T.ty e) (T.e1 e) then .relay (.middle j e 3) else .done,
      .done] s
  | .final _, _ => .done

/-- The target whose units are given in a relay. -/
@[expose] def input : Relay T m A → Target T m A
  | .inner j _ e => .edge j.castSucc e
  | .middle j e s => if s = 0 then .edge j.castSucc e else .relay (.middle j e s)
  | .final e => .edge (Fin.last J) e
  | x => .relay x

variable {R ch}

/-- The units of the channels of a relay are given later. -/
theorem time_lt_time_target (x : Relay T m A) (d : Bool) :
    x.time m < (x.target R ch d).time := by
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e
  · have hs := s.isLt
    have h1 := two_mul_le_time_stepTarget (A := A) R (ch a) (ch c) γ
    cases d
    · exact hs.trans_le (h1 s)
    · simp only [target]
      split_ifs
      · simp only [Target.time, Relay.time, Nat.lt_succ_self]
      · exact hs.trans_le (h1 _)
  · have := j.isLt
    simp only [target, Relay.time, Target.time, endTime]
    omega
  · have := j.isLt
    cases d <;> rcases s with ⟨_ | _ | _ | _ | _, hs⟩ <;>
      simp only [target, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go,
        eq_mpr_eq_cast, cast_eq] <;>
      try split_ifs
    all_goals simp only [Target.time, Relay.time, endTime, Fin.val_succ, Fin.val_one, Fin.val_two]
    all_goals omega
  · exact Nat.lt_succ_self _

/-- The units given in a relay are made earlier. -/
theorem time_input_le (x : Relay T m A) : x.input.time ≤ x.time m := by
  cases x <;> simp only [input] <;> try split_ifs
  all_goals simp only [Target.time, Relay.time, Fin.val_castSucc, Fin.val_last,
    Nat.le_add_right, le_rfl]

theorem time_lt_endTime (x : Relay T m A) : x.time m < endTime J m := by
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e <;> simp only [Relay.time, endTime] <;>
    omega

@[simp]
theorem input_ne_done {x : Relay T m A} : x.input ≠ .done := by
  cases x <;> simp only [input] <;> try split_ifs
  all_goals rintro ⟨⟩

@[simp]
theorem input_ne_segment {x : Relay T m A} {j : Fin J} {i : Fin h} {ω : T.V (j + 1) i}
    {q : Sym2 T.Fl} : x.input ≠ .segment j i ω q := by
  cases x <;> simp only [input] <;> try split_ifs
  all_goals rintro ⟨⟩

end Relay

/-- The chamber through which the unit `k` of the base party `a` is led: the units of a string
are divided into batches, one for every chamber of the level `0`. -/
@[expose] noncomputable def batchChamber (ch : Fin A ↪ T.X 0) (a : Fin A) (k : ℕ) : T.X 0 :=
  (Fintype.equivFin (T.X 0)).symm
    ⟨k % Fintype.card (T.X 0), Nat.mod_lt _ (Fintype.card_pos_iff.2 ⟨ch a⟩)⟩

/-- The target of the unit `k` of the string from the base party `a` to the base party `c`: it
is given in the first relay of its route, or it lies on the only edge of the route. -/
@[expose] noncomputable def initialTarget (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (a c : Fin A)
    (k : ℕ) : Target T m A :=
  if a = c then .done
  else if hs : 0 < 2 * m ∧ 1 < R.pl (ch a) (ch c) (batchChamber ch a k) then
    .relay (.start a c (batchChamber ch a k) ⟨0, hs.1⟩)
  else stepTarget R (ch a) (ch c) (batchChamber ch a k) 0

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Moves and placements -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' : ℕ} {T : Tower h b D J r}

/-- A law move of the plan: a law of the kind `kind` is applied at the chambers of the vertex
`vertex` of the level `stage + 1`. -/
structure VertexMove (FL : VertexLaws F T) where
  /-- The stage of the move: the vertex is in the next level. -/
  stage : Fin J
  /-- The type of the vertex. -/
  type : Fin h
  /-- The vertex. -/
  vertex : T.V (stage + 1) type
  /-- The kind of the law. -/
  kind : FL.Kind

/-- Equivalence decomposing `VertexMove FL` into a dependent tuple of its fields. -/
private def VertexMove.equiv (FL : VertexLaws F T) :
    VertexMove FL ≃ (j : Fin J) × (i : Fin h) × T.V (j + 1) i × FL.Kind where
  toFun l := ⟨l.stage, l.type, l.vertex, l.kind⟩
  invFun | ⟨j, i, ω, d⟩ => ⟨j, i, ω, d⟩
  left_inv _ := rfl
  right_inv | ⟨_, _, _, _⟩ => rfl

@[no_expose] instance (FL : VertexLaws F T) : DecidableEq (VertexMove FL) :=
  (VertexMove.equiv FL).decidableEq

@[no_expose] instance (FL : VertexLaws F T) : Fintype (VertexMove FL) :=
  Fintype.ofEquiv _ (VertexMove.equiv FL).symm

/-- A sum over the law moves, by their stages, types, vertices and kinds. -/
theorem VertexMove.sum_eq {FL : VertexLaws F T} {M : Type*} [AddCommMonoid M]
    (g : VertexMove FL → M) : ∑ l, g l = ∑ j, ∑ i, ∑ ω, ∑ d, g ⟨j, i, ω, d⟩ := by
  rw [← (VertexMove.equiv FL).symm.sum_comp]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

/-- The same vertex with another kind of law. -/
@[expose] def VertexMove.withKind {FL : VertexLaws F T} (l : VertexMove FL) (d : FL.Kind) :
    VertexMove FL :=
  { l with kind := d }

/-- The moves of the tower plan. -/
inductive Move (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (FL : VertexLaws F T) where
  /-- A relay of the plan. -/
  | relay (x : Relay T m A) (hx : x.Occurs R ch)
  /-- A law move at a vertex. -/
  | vertex (l : VertexMove FL)

/-- Equivalence decomposing `Move R ch FL` into occurring relays and vertex moves. -/
@[expose] def Move.equiv (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (FL : VertexLaws F T) :
    Move R ch FL ≃ {x : Relay T m A // x.Occurs R ch} ⊕ VertexMove FL where
  toFun
    | .relay x hx => .inl ⟨x, hx⟩
    | .vertex l => .inr l
  invFun
    | .inl ⟨x, hx⟩ => .relay x hx
    | .inr l => .vertex l
  left_inv
    | .relay .. | .vertex .. => rfl
  right_inv
    | .inl _ | .inr _ => rfl

instance (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (FL : VertexLaws F T) :
    DecidableEq (Move R ch FL) :=
  (Move.equiv R ch FL).decidableEq

instance (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (FL : VertexLaws F T) :
    Fintype (Move R ch FL) :=
  Fintype.ofEquiv _ (Move.equiv R ch FL).symm

namespace Move

variable {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T}

/-- A sum over the moves: the relays of the plan and the law moves. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (g : Move R ch FL → M) :
    ∑ mv, g mv = (∑ x, if hx : x.Occurs R ch then g (.relay x hx) else 0) + ∑ l, g (.vertex l) := by
  rw [← (Move.equiv R ch FL).symm.sum_comp, Fintype.sum_sum_type]
  congr 1
  symm
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun x _ => ⟨x.val, (Finset.mem_filter.1 x.property).2⟩)
    (fun _ _ => mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun x _ => ⟨⟨x.val, Finset.mem_filter.2 ⟨mem_univ _, x.property⟩⟩, mem_attach _ _, rfl⟩)
    fun _ _ => rfl

/-- The move is a law move at a vertex. -/
@[expose] def isVertex : Move R ch FL → Bool
  | .relay _ _ => false
  | .vertex _ => true

/-- The law of a move. -/
@[expose] def law : Move R ch FL → Law F
  | .relay _ _ => relayLaw F
  | .vertex l => FL.law l.kind

/-- The nodes at the roles of a move. -/
@[expose] noncomputable def party : (mv : Move R ch FL) → mv.law.Role → T.Node
  | .relay x _ => x.party R ch
  | .vertex l => fun p => .ofChamber l.stage.isLt
      ((T.chamberEquiv l.stage.isLt l.type).symm (l.vertex, FL.place l.kind p))

/-- The nodes at the roles of a move are different. -/
theorem party_injective (mv : Move R ch FL) : Function.Injective mv.party := by
  rcases mv with ⟨x, hx⟩ | l
  · exact Relay.party_injective hx
  · intro p q hpq
    have h1 := Tower.Node.ofChamber_inj (hj := l.stage.isLt) (hj' := l.stage.isLt) |>.1 hpq
    exact (FL.place l.kind).injective (by simpa using congrArg (T.co l.type) h1)

/-- The time of a move: the law moves of a stage come after its relays. -/
@[expose] def time : Move R ch FL → ℕ
  | .relay x _ => x.time m
  | .vertex l => 2 * m + 6 * l.stage + 4

/-- The targets of the channels of a move: the channels of a law move are the edges of the next
level at its vertex. -/
@[expose] noncomputable def target : (mv : Move R ch FL) → mv.law.Channel → Target T m A
  | .relay x _ => x.target R ch
  | .vertex l => fun ν => .edge l.stage.succ
      ((T.nr l.stage.isLt l.type).symm (l.vertex, FL.nearPair l.kind ν)).val

theorem time_lt_endTime (mv : Move R ch FL) : mv.time < endTime J m := by
  rcases mv with ⟨x, hx⟩ | l
  · exact x.time_lt_endTime
  · have := l.stage.isLt
    simp only [time, endTime]
    omega

/-- The units of the channels of a move are given later. -/
theorem time_lt_time_target (mv : Move R ch FL) (ν : mv.law.Channel) :
    mv.time < (mv.target ν).time := by
  rcases mv with ⟨x, hx⟩ | l
  · exact x.time_lt_time_target ν
  · simp only [time, target, Target.time, Fin.val_succ]
    omega

end Move

/-- Where the nodes of the tree are among the parties: the chambers of the base parties are at
the base parties. -/
structure Placement (T : Tower h b D J r) (ch : Fin A ↪ T.X 0) (A' : ℕ) where
  /-- The party of a node. -/
  party : T.Node ≃ Fin (A + A')
  party_base : ∀ a, party (.ofChamber (Nat.zero_le J) (ch a)) = Fin.castAdd A' a

section Moves

variable (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) (FL : VertexLaws F T)

/-- The order of the moves: their times do not decrease. -/
noncomputable def moveOrder : Fin (Fintype.card (Move R ch FL)) ≃ Move R ch FL :=
  (Tuple.sort (Move.time ∘ (Fintype.equivFin (Move R ch FL)).symm)).trans
    (Fintype.equivFin (Move R ch FL)).symm

variable {R ch FL} in
/-- A move with a smaller time comes earlier in the order. -/
theorem lt_of_time_moveOrder_lt {x y : Fin (Fintype.card (Move R ch FL))}
    (hxy : (moveOrder R ch FL x).time < (moveOrder R ch FL y).time) : x < y :=
  (Tuple.monotone_sort (Move.time ∘ (Fintype.equivFin (Move R ch FL)).symm)).reflect_lt hxy

/-- The channels of the moves, by their moves. -/
abbrev MoveChannel : Type := Σ mv : Move R ch FL, mv.law.Channel

/-- The slots of the moves, by their moves. -/
abbrev MoveSlot : Type := Σ mv : Move R ch FL, mv.law.Slot

variable {ch} (Pl : Placement T ch A')

/-- The moves of the tower plan, in their order, with the parties of the nodes at their
roles. -/
@[expose] noncomputable def moves : Moves F (A + A') (Fintype.card (Move R ch FL)) where
  law x := (moveOrder R ch FL x).law
  party x p := Pl.party ((moveOrder R ch FL x).party p)
  party_injective x := Pl.party.injective.comp (moveOrder R ch FL x).party_injective

/-- The channels of the moves of the play are the channels of the moves of the plan. -/
@[expose] noncomputable def moveChannelEquiv : (moves R FL Pl).Channel ≃ MoveChannel R ch FL :=
  Equiv.sigmaCongrLeft (β := fun mv : Move R ch FL => mv.law.Channel) (moveOrder R ch FL)

/-- The slots of the moves of the play are the slots of the moves of the plan. -/
@[expose] noncomputable def moveSlotEquiv : (moves R FL Pl).Slot ≃ MoveSlot R ch FL :=
  Equiv.sigmaCongrLeft (β := fun mv : Move R ch FL => mv.law.Slot) (moveOrder R ch FL)

variable {R FL Pl}

@[simp]
theorem fst_moveChannelEquiv (ν : (moves R FL Pl).Channel) :
    (moveChannelEquiv R FL Pl ν).1 = moveOrder R ch FL ν.1 := rfl

@[simp]
theorem fst_moveSlotEquiv (z : (moves R FL Pl).Slot) :
    (moveSlotEquiv R FL Pl z).1 = moveOrder R ch FL z.1 := rfl

/-- The parties at the ends of a slot are the parties of the nodes of its move. -/
theorem slotParty_moves (z : (moves R FL Pl).Slot) (d : Bool) :
    (moves R FL Pl).slotParty z d = Pl.party ((moveSlotEquiv R FL Pl z).1.party
      ((moveSlotEquiv R FL Pl z).1.law.slotEnd (moveSlotEquiv R FL Pl z).2 d)) := rfl

end Moves

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Holders of units -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T}

/-- The nodes that hold the units of a channel of a move: the nodes at its two ends. -/
@[expose] noncomputable def channelHolders (ν : MoveChannel R ch FL) : Sym2 T.Node :=
  s(ν.1.party (ν.1.law.channelEnd ν.2 false), ν.1.party (ν.1.law.channelEnd ν.2 true))

/-- The nodes that hold the units of the string between two base parties. -/
@[expose] def initialHolders (ch : Fin A ↪ T.X 0) (a c : Fin A) : Sym2 T.Node :=
  s(.ofChamber (Nat.zero_le J) (ch a), .ofChamber (Nat.zero_le J) (ch c))

/-- The nodes that hold the units with a target. -/
@[expose] noncomputable def Target.holders (R : Routes T m Uu) (ch : Fin A ↪ T.X 0) :
    Target T m A → Sym2 T.Node
  | .done => s(.root, .root)
  | .edge j e => s(.ofChamber (Nat.le_of_lt_succ j.isLt) (T.e0 e),
      .ofChamber (Nat.le_of_lt_succ j.isLt) (T.e1 e))
  | .relay x => s(x.party R ch .source, x.party R ch .sink)
  | .segment j i ω q => q.map fun f => .ofChamber j.isLt ((T.chamberEquiv j.isLt i).symm (ω, f))

/-- A step of a route before its end has units. -/
theorem stepTarget_ne_done {c c' γ : T.X 0} {s : ℕ} (hs : s < R.pl c c' γ) :
    (stepTarget R c c' γ s : Target T m A) ≠ .done := by
  obtain ⟨e, h1, -⟩ := R.exists_edge c c' γ hs
  simp [stepTarget, h1, Option.elim]

/-- The units on a step of a route are held by the chambers of the step. -/
theorem holders_stepTarget {c c' γ : T.X 0} {s : ℕ} (hs : s < R.pl c c' γ) :
    (stepTarget R c c' γ s : Target T m A).holders R ch =
      s(.ofChamber (Nat.zero_le J) (R.pn c c' γ s),
        .ofChamber (Nat.zero_le J) (R.pn c c' γ (s + 1))) := by
  obtain ⟨e, h1, h2, -⟩ := R.exists_edge c c' γ hs
  rw [stepTarget, h1]
  exact congrArg (Sym2.map (Tower.Node.ofChamber (Nat.zero_le J))) h2

/-- The initial units are held by the nodes of their target. -/
theorem holders_initialTarget {a c : Fin A} {k : ℕ} (hd : initialTarget R ch a c k ≠ .done) :
    (initialTarget R ch a c k).holders R ch = initialHolders ch a c := by
  unfold initialTarget at hd ⊢
  split_ifs at hd ⊢ with hac hs
  · exact absurd rfl hd
  · simp only [Target.holders, Relay.party, initialHolders, Routes.pn_zero]
    rfl
  · have hpos := R.pl_pos (fun hh => hac (ch.injective hh)) (batchChamber ch a k)
    have hle := (R.pl_le (ch a) (ch c) (batchChamber ch a k)).trans (R.length_path _ _ _)
    have h2 := (show R.pl (ch a) (ch c) (batchChamber ch a k) = 1 by omega) ▸
      R.pn_pl (ch a) (ch c) (batchChamber ch a k)
    rw [holders_stepTarget hpos, h2, Routes.pn_zero, initialHolders]

private theorem map_segment {j : ℕ} (hj : j < J) (i : Fin h) (c : T.X j) :
    (s(T.co i (T.hostOf i c), T.co i c) : Sym2 T.Fl).map (fun f =>
      Tower.Node.ofChamber hj ((T.chamberEquiv hj i).symm (T.πV (T.vx i c), f))) =
        s(.ofChamber hj (T.hostOf i c), .ofChamber hj (T.π c)) := by
  rw [Sym2.map_mk, ← T.host_vx hj i (T.vx i c), T.chamberEquiv_symm_vx_co,
    T.host_vx hj i (T.vx i c), ← T.π_vx hj i c, ← T.π_co hj i c, T.chamberEquiv_symm_vx_co]

private theorem Relay.holders_target {x : Relay T m A} (hx : x.Occurs R ch) {d : Bool}
    (hd : x.target R ch d ≠ .done) : (x.target R ch d).holders R ch =
      s(x.party R ch (relayChannelEnd d false), x.party R ch (relayChannelEnd d true)) := by
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e
  · have hle := (R.pl_le (ch a) (ch c) γ).trans (R.length_path _ _ _)
    cases d
    · exact holders_stepTarget (Nat.lt_of_succ_lt hx.2)
    · simp only [target]
      split_ifs with hs2
      · rfl
      · have h2 := (Nat.le_antisymm (Nat.not_lt.1 fun h => hs2 ⟨hx.2.trans_le hle, h⟩) hx.2) ▸
          R.pn_pl (ch a) (ch c) γ
        rw [holders_stepTarget hx.2, h2]
        rfl
  · exact absurd rfl hd
  · cases d <;> rcases s with ⟨_ | _ | _ | _ | _, hs⟩
    · exact absurd rfl hd
    · exact map_segment j.isLt (T.ty e) (T.e0 e)
    · exact congrArg (Sym2.map (Tower.Node.ofChamber j.isLt)) (T.π_ends j.isLt e)
    · exact (map_segment j.isLt (T.ty e) (T.e1 e)).trans Sym2.eq_swap
    · omega
    · dsimp only [target, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
      split_ifs with hh
      · rfl
      · exact congrArg (s(Tower.Node.ofChamber j.isLt ·, _)) (not_not.1 hh).symm
    · rfl
    · dsimp only [target, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction,
        Fin.induction.go] at hd ⊢
      split_ifs at hd ⊢
      exacts [rfl, absurd rfl hd]
    · exact absurd rfl hd
    · omega
  · exact absurd rfl hd

private theorem holders_target_vertex (l : VertexMove FL) (ν : (FL.law l.kind).Channel) :
    ((Move.vertex l : Move R ch FL).target ν).holders R ch =
      channelHolders (⟨.vertex l, ν⟩ : MoveChannel R ch FL) := by
  set p := (T.nr l.stage.isLt l.type).symm (l.vertex, FL.nearPair l.kind ν)
  have hp : T.nr l.stage.isLt l.type p = (l.vertex, FL.nearPair l.kind ν) :=
    Equiv.apply_symm_apply _ _
  have h2 := (FL.place_channelEnd l.kind ν).trans
    ((T.nr_co l.stage.isLt l.type p).trans (by rw [hp])).symm
  have he {c : T.X (l.stage + 1)} (hv : T.vx l.type c = l.vertex) :
      (T.chamberEquiv l.stage.isLt l.type).symm (l.vertex, T.co l.type c) = c := by
    rw [← hv]
    exact T.chamberEquiv_symm_vx_co _ _ _
  exact (congrArg₂ (fun x y => s(Tower.Node.ofChamber l.stage.isLt x, .ofChamber l.stage.isLt y))
    (he ((T.nr_vx0 l.stage.isLt l.type p).trans (congrArg Prod.fst hp)))
    (he ((T.nr_vx1 l.stage.isLt l.type p).trans (congrArg Prod.fst hp)))).symm.trans
    (congrArg (Sym2.map fun f => Tower.Node.ofChamber l.stage.isLt
      ((T.chamberEquiv l.stage.isLt l.type).symm (l.vertex, f))) h2).symm

/-- The units of a channel of a move are held by the nodes of their target. -/
theorem holders_target (ν : MoveChannel R ch FL) (hd : ν.1.target ν.2 ≠ .done) :
    (ν.1.target ν.2).holders R ch = channelHolders ν := by
  rcases ν with ⟨⟨x, hx⟩ | l, ν⟩
  · exact Relay.holders_target hx hd
  · exact holders_target_vertex l ν

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Numbers of units and loads -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A : ℕ} {T : Tower h b D J r}

section Loads

variable (L : Target T m A → ℕ)

/-- The loads of the edges of the level `j`, from the loads of the targets; `0` above the last
level. -/
@[expose] def edgeLoads (j : ℕ) : T.Ed j → ℕ :=
  fun e => if hj : j < J + 1 then L (.edge ⟨j, hj⟩ e) else 0

/-- The loads of the edges of a level `j ≤ J`. -/
theorem edgeLoads_of_lt {j : ℕ} (hj : j < J + 1) (e : T.Ed j) :
    edgeLoads L j e = L (.edge ⟨j, hj⟩ e) :=
  dite_eq_left hj

/-- The relay is used: an inner relay goes through the hosts of the chosen type of the loads of
the edges of its stage (`Cslib.CoveringTower.Tower.IsChosenType`), and the way through the next
level is taken by the edges of the chosen type. -/
@[expose] def Relay.Active : Relay T m A → Prop
  | .inner j i _ => T.IsChosenType (edgeLoads L j) i
  | .middle j e s => s = 0 → T.IsChosenType (edgeLoads L j) (T.ty e)
  | _ => True

instance : DecidablePred (Relay.Active L)
  | .start .. => inferInstanceAs (Decidable True)
  | .inner .. => inferInstanceAs (Decidable (Tower.IsChosenType ..))
  | .middle .. => inferInstanceAs (Decidable (_ → Tower.IsChosenType ..))
  | .final _ => inferInstanceAs (Decidable True)

variable {L} {L' : Target T m A → ℕ}

private theorem edgeLoads_congr {j : Fin J}
    (hL : ∀ e, L (.edge j.castSucc e) = L' (.edge j.castSucc e)) :
    edgeLoads L j = edgeLoads L' j :=
  funext fun e => (edgeLoads_of_lt L (by omega) e).trans
    ((hL e).trans (edgeLoads_of_lt L' (by omega) e).symm)

/-- Whether a relay is used depends on the loads of earlier targets only. -/
theorem Relay.active_congr {x : Relay T m A} (hL : ∀ τ, τ.time ≤ x.time m → L τ = L' τ) :
    x.Active L ↔ x.Active L' := by
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e
  · exact Iff.rfl
  · simp only [Relay.Active, edgeLoads_congr (j := j) fun e =>
      hL _ (by simp [Target.time, Relay.time])]
  · simp only [Relay.Active, edgeLoads_congr (j := j) fun e =>
      hL _ (by simp [Target.time, Relay.time])]
  · exact Iff.rfl

namespace VertexMove

variable {FL : VertexLaws F T} (L)

/-- The end segments at the vertex fit into `t` units at every slot of the law. -/
@[expose] def Fits (l : VertexMove FL) (t : ℕ) : Prop :=
  ∀ q : Sym2 T.Fl, ¬ q.IsDiag →
    L (.segment l.stage l.type l.vertex q) ≤ FL.slotCount l.kind q * t

instance (l : VertexMove FL) (t : ℕ) : Decidable (l.Fits L t) :=
  inferInstanceAs (Decidable (∀ q : Sym2 T.Fl, ¬ q.IsDiag → _ ≤ _))

/-- The number of units at a vertex: the least number into which the end segments fit, for some
kind of law. -/
@[expose] noncomputable def minUnits (l : VertexMove FL) : ℕ :=
  sInf {t | ∃ d, (l.withKind d).Fits L t}

/-- The kind of law that is used at a vertex: the first one into which the end segments fit with
the least number of units. -/
@[expose] def IsPicked (l : VertexMove FL) : Prop :=
  l.Fits L (l.minUnits L) ∧ ∀ d, Fintype.equivFin FL.Kind d < Fintype.equivFin FL.Kind l.kind →
    ¬ (l.withKind d).Fits L (l.minUnits L)

noncomputable instance (l : VertexMove FL) : Decidable (l.IsPicked L) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _, _ → ¬ _))

variable {L} {l : VertexMove FL}

private theorem minUnits_congr
    (hL : ∀ q, L (.segment l.stage l.type l.vertex q) = L' (.segment l.stage l.type l.vertex q)) :
    l.minUnits L = l.minUnits L' := by
  simp only [minUnits, Fits, withKind, hL]

/-- Which kind of law is used at a vertex depends on the end segments at the vertex only. -/
theorem isPicked_congr
    (hL : ∀ q, L (.segment l.stage l.type l.vertex q) = L' (.segment l.stage l.type l.vertex q)) :
    l.IsPicked L ↔ l.IsPicked L' := by
  simp only [IsPicked, minUnits, Fits, withKind, hL]

/-- The kind of law that is used at a vertex is unique. -/
theorem kind_eq_of_isPicked {d : FL.Kind} (h1 : l.IsPicked L) (h2 : (l.withKind d).IsPicked L) :
    l.kind = d := by
  rcases lt_trichotomy (Fintype.equivFin FL.Kind d) (Fintype.equivFin FL.Kind l.kind)
    with hlt | heq | hlt
  · exact absurd h2.1 (h1.2 d hlt)
  · exact ((Fintype.equivFin FL.Kind).injective heq).symm
  · exact absurd h1.1 (h2.2 l.kind hlt)

end VertexMove

end Loads

variable {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T}

/-- The number of units of a move, from the loads: a relay that is used takes the units of its
input, and the law move of the kind that is used takes the number of units at its vertex. -/
@[expose] noncomputable def countOfLoad (L : Target T m A → ℕ) : Move R ch FL → ℕ
  | .relay x _ => if x.Active L then L x.input else 0
  | .vertex l => if l.IsPicked L then l.minUnits L else 0

private theorem countOfLoad_congr {L L' : Target T m A → ℕ} {mv : Move R ch FL}
    (hL : ∀ τ, τ.time ≤ mv.time → L τ = L' τ) :
    countOfLoad L mv = countOfLoad L' mv := by
  rcases mv with ⟨x, hx⟩ | l
  · simp only [countOfLoad, Relay.active_congr hL, hL _ x.time_input_le]
  · have h1 q : L (.segment l.stage l.type l.vertex q) = L' (.segment l.stage l.type l.vertex q) :=
      hL _ le_rfl
    simp only [countOfLoad, VertexMove.isPicked_congr h1, VertexMove.minUnits_congr h1]

variable (R ch) (lhat : ℕ) (n : Fin A → Fin A → ℕ)

/-- Every base party has at most `lhat` units at the beginning. -/
@[expose] def InitialBound : Prop := ∀ a, ∑ c, (if c = a then 0 else n a c + n c a) ≤ lhat

instance : Decidable (InitialBound lhat n) :=
  inferInstanceAs (Decidable (∀ a, ∑ c, (if c = a then 0 else n a c + n c a) ≤ lhat))

/-- The number of initial units with the target `τ`; there are none if a base party has too many
units. -/
@[expose] noncomputable def initialLoad (τ : Target T m A) : ℕ :=
  if InitialBound lhat n then
    ∑ a, ∑ c, ((range (n a c)).filter fun k => initialTarget R ch a c k = τ).card
  else 0

variable {R ch} (o : MoveChannel R ch FL → ℕ)

/-- The outcome of a law move is short for `t` units. -/
@[expose] def VertexMove.OutcomeShort (l : VertexMove FL) (t : ℕ) : Prop :=
  r * b * ∑ ν : (FL.law l.kind).Channel, o ⟨.vertex l, ν⟩ ^ 2 ≤ FL.lengthBound * t ^ 2

instance (l : VertexMove FL) (t : ℕ) : Decidable (l.OutcomeShort o t) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The number of alive units of a channel, if `t` units are given in its move: the units of a
channel of a relay if their number is `t`; all units but the last of a channel of a law move if
the outcome is short, and at most `t` of them otherwise. -/
@[expose] def aliveGiven : MoveChannel R ch FL → ℕ → ℕ
  | ⟨.relay x hx, ν⟩, t => if o ⟨.relay x hx, ν⟩ = t then t else 0
  | ⟨.vertex l, ν⟩, t => if l.OutcomeShort o t then o ⟨.vertex l, ν⟩ else min (o ⟨.vertex l, ν⟩) t

/-- The number of alive units with the target `τ`, if the moves use the numbers `N` of units. -/
@[expose] noncomputable def loadGiven (N : Move R ch FL → ℕ) (τ : Target T m A) : ℕ :=
  initialLoad R ch lhat n τ +
    ∑ ν : MoveChannel R ch FL, if ν.1.target ν.2 = τ then aliveGiven o ν (N ν.1) else 0

/-- The numbers of units of the moves with times less than `t`; the other moves have none. -/
noncomputable def countBefore : ℕ → Move R ch FL → ℕ
  | 0, _ => 0
  | t + 1, mv =>
    if mv.time = t then countOfLoad (loadGiven lhat n o (countBefore t)) mv
    else countBefore t mv

/-- The number of units of a move. -/
@[expose] noncomputable def moveCount (mv : Move R ch FL) : ℕ :=
  countBefore lhat n o (endTime J m) mv

/-- The number of alive units of a channel. -/
@[expose] noncomputable def alive (ν : MoveChannel R ch FL) : ℕ :=
  aliveGiven o ν (moveCount lhat n o ν.1)

/-- The load of a target: the number of alive units with the target `τ`. -/
@[expose] noncomputable def load (τ : Target T m A) : ℕ :=
  loadGiven lhat n o (moveCount lhat n o) τ

/-- The outcome of a move is good: exact for a relay; short, and with at least as many units on
every channel as the move uses, for a law move. -/
@[expose] def GoodOutcome : Move R ch FL → Prop
  | .relay x hx => ∀ ν : Bool, o ⟨.relay x hx, ν⟩ = moveCount lhat n o (.relay x hx)
  | .vertex l => l.OutcomeShort o (moveCount lhat n o (.vertex l)) ∧
      ∀ ν : (FL.law l.kind).Channel, moveCount lhat n o (.vertex l) ≤ o ⟨.vertex l, ν⟩

variable {lhat n o}

theorem aliveGiven_le (ν : MoveChannel R ch FL) (t : ℕ) : aliveGiven o ν t ≤ o ν := by
  rcases ν with ⟨⟨x, hx⟩ | l, ν⟩ <;> simp only [aliveGiven] <;> split_ifs <;> omega

/-- If no units are given in a move, none of the units of its channels are alive. -/
theorem aliveGiven_zero (hr : 0 < r) (hb : 0 < b) (ν : MoveChannel R ch FL) :
    aliveGiven o ν 0 = 0 := by
  rcases ν with ⟨⟨x, hx⟩ | l, ν⟩
  · simp [aliveGiven]
  · simp only [aliveGiven]
    split_ifs with hs
    · exact (show ∀ ν' : (FL.law l.kind).Channel, o ⟨.vertex l, ν'⟩ = 0 by
        simpa [VertexMove.OutcomeShort, hr.ne', hb.ne', Finset.sum_eq_zero_iff] using hs) ν
    · exact Nat.min_zero _

@[simp]
theorem countBefore_zero (mv : Move R ch FL) : countBefore lhat n o 0 mv = 0 := by
  rfl

theorem countBefore_succ (t : ℕ) (mv : Move R ch FL) : countBefore lhat n o (t + 1) mv =
    if mv.time = t then
      countOfLoad (loadGiven lhat n o (countBefore lhat n o t)) mv
    else countBefore lhat n o t mv := by
  rfl

private theorem countBefore_of_le {t : ℕ} {mv : Move R ch FL} (ht : t ≤ mv.time) :
    countBefore lhat n o t mv = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [countBefore_succ, ite_eq_right (by omega)]; exact ih (by omega)

private theorem countBefore_of_lt {t : ℕ} {mv : Move R ch FL} (ht : mv.time < t) :
    countBefore lhat n o t mv = countOfLoad
      (loadGiven lhat n o (countBefore lhat n o mv.time)) mv := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [countBefore_succ]
    split_ifs with h1
    · rw [h1]
    · exact ih (by omega)

/-- The numbers of units of the moves before the time `t`. -/
theorem countBefore_eq (t : ℕ) (mv : Move R ch FL) : countBefore lhat n o t mv =
    if mv.time < t then moveCount lhat n o mv else 0 := by
  split_ifs with ht
  · rw [countBefore_of_lt ht, moveCount, countBefore_of_lt mv.time_lt_endTime]
  · exact countBefore_of_le (not_lt.1 ht)

private theorem loadGiven_countBefore {τ : Target T m A} {t : ℕ} (hτ : τ.time ≤ t) :
    loadGiven lhat n o (countBefore lhat n o t) τ = load lhat n o τ := by
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ν _ => ?_)
  split_ifs with hν
  · have := hν ▸ ν.1.time_lt_time_target ν.2
    rw [countBefore_eq, ite_eq_left (by omega)]
  · rfl

/-- **The numbers of units**: the number of units of a move is determined by the loads. -/
theorem moveCount_eq (mv : Move R ch FL) : moveCount lhat n o mv =
    countOfLoad (load lhat n o) mv := by
  rw [moveCount, countBefore_of_lt mv.time_lt_endTime]
  exact countOfLoad_congr fun τ hτ => loadGiven_countBefore (o := o) hτ

section Causal

variable {o' : MoveChannel R ch FL → ℕ}

/-- The alive units of a channel depend on the outcome of its move only. -/
theorem aliveGiven_congr {ν : MoveChannel R ch FL}
    (hν : ∀ ν' : MoveChannel R ch FL, ν'.1 = ν.1 → o ν' = o' ν') (t : ℕ) :
    aliveGiven o ν t = aliveGiven o' ν t := by
  rcases ν with ⟨⟨x, hx⟩ | l, ν⟩
  · simp only [aliveGiven, hν ⟨_, ν⟩ rfl]
  · simp only [aliveGiven, VertexMove.OutcomeShort, hν ⟨_, ν⟩ rfl,
      show ∀ c : (FL.law l.kind).Channel, o ⟨.vertex l, c⟩ = o' ⟨.vertex l, c⟩ from
        fun c => hν ⟨.vertex l, c⟩ rfl]
    exact if_congr Iff.rfl rfl rfl

private theorem loadGiven_congr (hr : 0 < r) (hb : 0 < b) {N : Move R ch FL → ℕ}
    (hN : ∀ ν : MoveChannel R ch FL, N ν.1 ≠ 0 → o ν = o' ν) (τ : Target T m A) :
    loadGiven lhat n o N τ = loadGiven lhat n o' N τ := by
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ν _ => ?_)
  split_ifs
  · by_cases h0 : N ν.1 = 0
    · rw [h0, aliveGiven_zero hr hb, aliveGiven_zero hr hb]
    · exact aliveGiven_congr (fun ν' h => hN ν' (h ▸ h0)) _
  · rfl

private theorem loadGiven_countBefore_congr (hr : 0 < r) (hb : 0 < b) {t : ℕ}
    (ho : ∀ ν : MoveChannel R ch FL, ν.1.time < t → o ν = o' ν) (τ : Target T m A) :
    loadGiven lhat n o (countBefore lhat n o t) τ =
      loadGiven lhat n o' (countBefore lhat n o t) τ :=
  loadGiven_congr hr hb (fun ν hν => ho ν (not_le.1 fun hc => hν (countBefore_of_le hc))) τ

private theorem countBefore_congr (hr : 0 < r) (hb : 0 < b) {t : ℕ}
    (ho : ∀ ν : MoveChannel R ch FL, ν.1.time < t → o ν = o' ν) :
    countBefore lhat n o t = countBefore lhat n o' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ho' : ∀ ν : MoveChannel R ch FL, ν.1.time < t → o ν = o' ν := fun ν hν => ho ν (by omega)
    funext mv
    rw [countBefore_succ, countBefore_succ, ← ih ho']
    split_ifs
    · exact countOfLoad_congr fun τ _ => loadGiven_countBefore_congr hr hb ho' τ
    · rfl

/-- The number of units of a move depends on the outcomes of earlier moves only. -/
theorem moveCount_congr (hr : 0 < r) (hb : 0 < b) {mv : Move R ch FL}
    (ho : ∀ ν : MoveChannel R ch FL, ν.1.time < mv.time → o ν = o' ν) :
    moveCount lhat n o mv = moveCount lhat n o' mv := by
  rw [moveCount, moveCount, countBefore_of_lt mv.time_lt_endTime,
    countBefore_of_lt mv.time_lt_endTime, ← countBefore_congr hr hb ho]
  exact countOfLoad_congr fun τ _ => loadGiven_countBefore_congr hr hb ho τ

/-- The load of a target depends on the outcomes of the moves before its time only. -/
theorem load_congr (hr : 0 < r) (hb : 0 < b) {τ : Target T m A} {t : ℕ} (hτ : τ.time ≤ t)
    (ho : ∀ ν : MoveChannel R ch FL, ν.1.time < t → o ν = o' ν) :
    load lhat n o τ = load lhat n o' τ := by
  rw [← loadGiven_countBefore hτ, ← loadGiven_countBefore hτ, ← countBefore_congr hr hb ho]
  exact loadGiven_countBefore_congr hr hb ho τ

/-- Whether an outcome of a move is good depends on the outcomes up to that move only. -/
theorem goodOutcome_congr (hr : 0 < r) (hb : 0 < b) {mv : Move R ch FL}
    (ho : ∀ ν : MoveChannel R ch FL, ν.1.time < mv.time → o ν = o' ν)
    (ho' : ∀ ν : MoveChannel R ch FL, ν.1 = mv → o ν = o' ν) :
    GoodOutcome lhat n o mv ↔ GoodOutcome lhat n o' mv := by
  have hnum := moveCount_congr (lhat := lhat) (n := n) hr hb ho
  rcases mv with ⟨x, hx⟩ | l
  · simp only [GoodOutcome, hnum,
      show ∀ c : Bool, o ⟨.relay x hx, c⟩ = o' ⟨.relay x hx, c⟩ from
        fun c => ho' ⟨.relay x hx, c⟩ rfl]
  · simp only [GoodOutcome, VertexMove.OutcomeShort, hnum,
      show ∀ c : (FL.law l.kind).Channel, o ⟨.vertex l, c⟩ = o' ⟨.vertex l, c⟩ from
        fun c => ho' ⟨.vertex l, c⟩ rfl]

end Causal

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## The tower plan -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' U0 U1 : ℕ} {T : Tower h b D J r}

/-- The number of a slot of a law among the slots on the same pair of places. -/
@[expose] noncomputable def VertexLaws.slotRank (FL : VertexLaws F T) (d : FL.Kind)
    (e : (FL.law d).Slot) : ℕ :=
  rk (fun e => (Fintype.equivFin (FL.law d).Slot e : ℕ)) (FL.slotPair d) univ e

variable (R : Routes T m Uu) {ch : Fin A ↪ T.X 0} (FL : VertexLaws F T) (Pl : Placement T ch A')
  (lhat : ℕ)

/-- The units of the play of the tower plan. -/
abbrev PlanUnit (U0 U1 : ℕ) : Type := UnitId A U0 (moves R FL Pl).Channel U1

/-- The numbers of initial units, as natural numbers. -/
@[expose] def initialCounts (n : Fin A → Fin A → Fin (U0 + 1)) : Fin A → Fin A → ℕ :=
  fun a c => n a c

/-- The outcomes on the channels of the moves of the plan, as natural numbers. -/
@[expose] noncomputable def outcomeOf (o : (moves R FL Pl).Channel → Fin U1) :
    MoveChannel R ch FL → ℕ :=
  fun ν => o ((moveChannelEquiv R FL Pl).symm ν)

variable {R FL Pl} in
/-- The outcome of a channel of a move of the plan is the outcome of the channel of the play. -/
@[simp]
theorem outcomeOf_moveOrder (o : (moves R FL Pl).Channel → Fin U1)
    (x : Fin (Fintype.card (Move R ch FL))) (ν : (moveOrder R ch FL x).law.Channel) :
    outcomeOf R FL Pl o ⟨moveOrder R ch FL x, ν⟩ = o ⟨x, ν⟩ :=
  congrArg (fun ν => (o ν : ℕ)) ((Equiv.symm_apply_eq _).2 rfl)

/-- The target of a unit. -/
@[expose] noncomputable def unitTarget : PlanUnit R FL Pl U0 U1 → Target T m A
  | .init a c k => initialTarget R ch a c k
  | .new ν _ => (moveChannelEquiv R FL Pl ν).1.target (moveChannelEquiv R FL Pl ν).2

/-- The target of the units given at a slot: the input of a relay, and the end segments on the
pair of the slot at the vertex of a law move. -/
@[expose] def slotInput : MoveSlot R ch FL → Target T m A
  | ⟨.relay x _, _⟩ => x.input
  | ⟨.vertex l, e⟩ => .segment l.stage l.type l.vertex (FL.slotPair l.kind e)

variable (n : Fin A → Fin A → Fin (U0 + 1)) (o : (moves R FL Pl).Channel → Fin U1)

/-- The unit is alive: an initial unit that there is, if no base party has too many units, and
an alive unit of a channel. -/
@[expose] def IsAlive : PlanUnit R FL Pl U0 U1 → Prop
  | .init a c k => InitialBound lhat (initialCounts n) ∧ (k : ℕ) < n a c
  | .new ν k => (k : ℕ) < alive lhat (initialCounts n) (outcomeOf R FL Pl o)
      (moveChannelEquiv R FL Pl ν)

noncomputable instance : DecidablePred (IsAlive R FL Pl lhat n o)
  | .init .. => inferInstanceAs (Decidable (_ ∧ _))
  | .new .. => inferInstanceAs (Decidable (_ < _))

/-- The set of alive units. -/
noncomputable def aliveUnits : Finset (PlanUnit R FL Pl U0 U1) :=
  univ.filter (IsAlive R FL Pl lhat n o)

/-- The enumeration of the units. -/
noncomputable def unitIndex (u : PlanUnit R FL Pl U0 U1) : ℕ :=
  Fintype.equivFin (PlanUnit R FL Pl U0 U1) u

/-- The rank of a unit among the alive units with the same target. -/
@[expose] noncomputable def unitRank (u : PlanUnit R FL Pl U0 U1) : ℕ :=
  rk (unitIndex R FL Pl) (unitTarget R FL Pl) (aliveUnits R FL Pl lhat n o) u

/-- The units given at a slot. At the slot of a relay that is used: the alive units whose target
is its input. At a slot of the law move that is used at a vertex: the alive end segments on its
pair whose rank is in the window of the slot. -/
noncomputable def givenUnits : MoveSlot R ch FL → Finset (PlanUnit R FL Pl U0 U1)
  | ⟨.relay x _, _⟩ =>
    if x.Active (load lhat (initialCounts n) (outcomeOf R FL Pl o)) then
      (aliveUnits R FL Pl lhat n o).filter fun u => unitTarget R FL Pl u = x.input
    else ∅
  | ⟨.vertex l, e⟩ =>
    if l.IsPicked (load lhat (initialCounts n) (outcomeOf R FL Pl o)) then
      (aliveUnits R FL Pl lhat n o).filter fun u =>
        unitTarget R FL Pl u = .segment l.stage l.type l.vertex (FL.slotPair l.kind e) ∧
        FL.slotRank l.kind e *
            moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) (.vertex l) ≤
          unitRank R FL Pl lhat n o u ∧
        unitRank R FL Pl lhat n o u < (FL.slotRank l.kind e + 1) *
          moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) (.vertex l)
    else ∅

/-- **The tower plan.** -/
@[expose] noncomputable def towerPlan (U0 U1 : ℕ) : Plan (moves R FL Pl) U0 U1 where
  given n o z := givenUnits R FL Pl lhat n o (moveSlotEquiv R FL Pl z)
  count n o x :=
    moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) (moveOrder R ch FL x)
  Good n o x :=
    GoodOutcome lhat (initialCounts n) (outcomeOf R FL Pl o) (moveOrder R ch FL x)

variable {R FL Pl lhat n o}

theorem unitIndex_injective :
    Function.Injective (unitIndex R FL Pl : PlanUnit R FL Pl U0 U1 → ℕ) := fun _ _ huv =>
  (Fintype.equivFin _).injective (Fin.ext huv)

@[simp]
theorem mem_aliveUnits {u : PlanUnit R FL Pl U0 U1} :
    u ∈ aliveUnits R FL Pl lhat n o ↔ IsAlive R FL Pl lhat n o u := by
  simp [aliveUnits]

theorem mem_givenUnits_relay {x : Relay T m A} {hx : x.Occurs R ch} {e : Unit}
    {u : PlanUnit R FL Pl U0 U1} : u ∈ givenUnits R FL Pl lhat n o ⟨.relay x hx, e⟩ ↔
      x.Active (load lhat (initialCounts n) (outcomeOf R FL Pl o)) ∧
        IsAlive R FL Pl lhat n o u ∧ unitTarget R FL Pl u = x.input := by
  simp only [givenUnits]
  split_ifs with ha <;> simp [ha]

theorem mem_givenUnits_vertex {l : VertexMove FL} {e : (FL.law l.kind).Slot}
    {u : PlanUnit R FL Pl U0 U1} :
    u ∈ givenUnits R FL Pl lhat n o (⟨.vertex l, e⟩ : MoveSlot R ch FL) ↔
      l.IsPicked (load lhat (initialCounts n) (outcomeOf R FL Pl o)) ∧
        IsAlive R FL Pl lhat n o u ∧
        unitTarget R FL Pl u = .segment l.stage l.type l.vertex (FL.slotPair l.kind e) ∧
        FL.slotRank l.kind e *
            moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) (.vertex l) ≤
          unitRank R FL Pl lhat n o u ∧
        unitRank R FL Pl lhat n o u < (FL.slotRank l.kind e + 1) *
          moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) (.vertex l) := by
  simp only [givenUnits]
  split_ifs with ha <;> simp [ha]

/-- The units given at a slot are alive and have the target of the slot. -/
theorem isAlive_of_mem_givenUnits {z : MoveSlot R ch FL} {u : PlanUnit R FL Pl U0 U1}
    (hu : u ∈ givenUnits R FL Pl lhat n o z) :
    IsAlive R FL Pl lhat n o u ∧ unitTarget R FL Pl u = slotInput R FL z := by
  rcases z with ⟨⟨x, hx⟩ | l, e⟩
  · exact (mem_givenUnits_relay.1 hu).2
  · exact ⟨(mem_givenUnits_vertex.1 hu).2.1, (mem_givenUnits_vertex.1 hu).2.2.1⟩

private theorem sum_fin_ite_lt_and {N c : ℕ} (hc : c ≤ N) (P : ℕ → Prop) [DecidablePred P] :
    (∑ k : Fin N, if (k : ℕ) < c ∧ P k then 1 else 0) = ((range c).filter P).card := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < c ∧ P k then 1 else 0), ← card_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  exact ⟨fun hk => hk.2, fun hk => ⟨by omega, hk⟩⟩

/-- The load of a target is the number of alive units with that target. -/
theorem load_eq_card (τ : Target T m A) :
    load lhat (initialCounts n) (outcomeOf R FL Pl o) τ =
      ((aliveUnits R FL Pl lhat n o).filter fun u => unitTarget R FL Pl u = τ).card := by
  rw [aliveUnits, filter_filter, card_filter, UnitId.sum_eq, load, loadGiven]
  congr 1
  · unfold initialLoad
    split_ifs with hv
    · exact sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
        (sum_fin_ite_lt_and (n a c).is_le _).symm.trans <|
          sum_congr rfl fun k _ => if_congr (by simp [IsAlive, hv, unitTarget]) rfl rfl
    · exact (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        ite_eq_right fun hk => hv hk.1.1).symm
  · rw [← (moveChannelEquiv R FL Pl).sum_comp]
    refine sum_congr rfl fun ν _ => ?_
    have hle : alive lhat (initialCounts n) (outcomeOf R FL Pl o)
        (moveChannelEquiv R FL Pl ν) ≤ U1 := (aliveGiven_le _ _).trans (by simp [outcomeOf])
    rw [show (∑ k : Fin U1, if IsAlive R FL Pl lhat n o (.new ν k) ∧
        unitTarget R FL Pl (.new ν k) = τ then 1 else 0) = _ from
      sum_fin_ite_lt_and hle fun _ =>
        (moveChannelEquiv R FL Pl ν).1.target (moveChannelEquiv R FL Pl ν).2 = τ,
      filter_const]
    split_ifs <;> simp [alive]

/-- A slot is given at most as many units as its move uses. -/
theorem card_givenUnits_le (z : MoveSlot R ch FL) :
    (givenUnits R FL Pl lhat n o z : Finset (PlanUnit R FL Pl U0 U1)).card ≤
      moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) z.1 := by
  rcases z with ⟨⟨x, hx⟩ | l, e⟩
  · rw [moveCount_eq, countOfLoad, givenUnits]
    split_ifs <;> simp [load_eq_card]
  · rw [givenUnits]
    split_ifs
    · exact (card_rk_le unitIndex_injective _ _ _ _).trans_eq (by rw [Nat.add_mul, Nat.one_mul,
        Nat.add_sub_cancel_left])
    · simp

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Sizes and existence of placements -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' U0 U1 V : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T}

variable (FL) in
/-- The sizes of a tower, its routes and its laws are at most `V`: the numbers of types, places,
edges of a type at a chamber, steps of a route, stages, base parties and chambers of the level `0`,
the number of kinds of laws and the numbers of slots of the laws; and `1 ≤ V`. -/
structure SizeBound (m A V : ℕ) : Prop where
  one_le : 1 ≤ V
  types_le : h ≤ V
  places_le : b ≤ V
  degree_le : r ≤ V
  length_le : m ≤ V
  stages_le : J ≤ V
  base_le : A ≤ V
  card_X_zero_le : Fintype.card (T.X 0) ≤ V
  card_kind_le : Fintype.card FL.Kind ≤ V
  card_slot_le : ∀ d, Fintype.card (FL.law d).Slot ≤ V

private theorem sum_move_le (g : Move R ch FL → ℕ) {a : ℕ} (ha : ∀ x hx, g (.relay x hx) ≤ a) :
    ∑ mv, g mv ≤ Fintype.card (Relay T m A) * a + ∑ l, g (.vertex l) := by
  rw [Move.sum_eq]
  refine add_le_add_left ((sum_le_card_nsmul _ _ a fun x _ => ?_).trans_eq (by simp)) _
  split_ifs with hx
  exacts [ha x hx, Nat.zero_le _]

variable (R ch FL) in
/-- The number of units of the play (`card_planUnit`): `U0` for every pair of base parties and
`U1` for every channel. It does not depend on the placement. -/
@[expose] def numUnits (U0 U1 : ℕ) : ℕ := A * A * U0 + Fintype.card (MoveChannel R ch FL) * U1

/-- The number of units of the play is `numUnits`. -/
theorem card_planUnit (Pl : Placement T ch A') :
    Fintype.card (PlanUnit R FL Pl U0 U1) = numUnits R ch FL U0 U1 := by
  rw [Fintype.card_eq_sum_ones, UnitId.sum_eq, numUnits,
    ← Fintype.card_congr (moveChannelEquiv R FL Pl)]
  simp [mul_assoc]

/-- The parties of a placement are the nodes of the tree. -/
theorem Placement.card_node (Pl : Placement T ch A') : Fintype.card T.Node = A + A' := by
  rw [Fintype.card_congr Pl.party, Fintype.card_fin]

variable (T ch) in
/-- **A placement exists**, with the nodes that are not at base parties as the extra parties. -/
theorem exists_placement : Nonempty (Placement T ch (Fintype.card T.Node - A)) := by
  classical
  let base : Fin A ↪ T.Node := ⟨fun a => .ofChamber (Nat.zero_le J) (ch a), fun a c hac =>
    ch.injective (Tower.Node.ofChamber_inj.1 hac)⟩
  have hc : Fintype.card ((Set.range base)ᶜ : Set T.Node) = Fintype.card T.Node - A := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective base.injective, Fintype.card_fin]
  refine ⟨⟨(Equiv.Set.sumCompl (Set.range base)).symm.trans ((Equiv.sumCongr
    (Equiv.ofInjective base base.injective).symm (Fintype.equivFinOfCardEq hc)).trans
      finSumFinEquiv), fun a => ?_⟩⟩
  change finSumFinEquiv (Sum.map _ _ ((Equiv.Set.sumCompl (Set.range base)).symm (base a))) = _
  rw [Equiv.Set.sumCompl_symm_apply_of_mem (Set.mem_range_self a), Sum.map_inl,
    finSumFinEquiv_apply_left, Equiv.ofInjective_symm_apply]

variable (hD : 0 < D) (hV : SizeBound FL m A V)
include hD hV

private theorem card_Ed_le_pow {j : ℕ} (hj : j ≤ J) : Fintype.card (T.Ed j) ≤ V ^ 3 :=
  (Tower.card_Ed_le hD hj).trans <| by
    rw [pow_three, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hV.types_le hV.degree_le) hV.card_X_zero_le

omit hD hV in
private theorem sum_fin_le {n k B : ℕ} {f : Fin n → ℕ} (hn : n ≤ k) (hf : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ k * B :=
  (sum_le_card_nsmul _ _ B fun i _ => hf i).trans <| by
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using Nat.mul_le_mul_right B hn

/-- The relays are at most `8 V ^ 5`. -/
theorem card_relay_le : Fintype.card (Relay T m A) ≤ 8 * V ^ 5 := by
  rw [Fintype.card_congr (Relay.equiv T m A)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  have h0 : A * (A * (Fintype.card (T.X 0) * (2 * m))) ≤ V * (V * (V * (2 * V))) :=
    Nat.mul_le_mul hV.base_le (Nat.mul_le_mul hV.base_le (Nat.mul_le_mul hV.card_X_zero_le
      (Nat.mul_le_mul_left 2 hV.length_le)))
  have h1 := sum_fin_le hV.stages_le fun j : Fin J =>
    Nat.mul_le_mul hV.types_le (card_Ed_le_pow hD hV j.isLt.le)
  have h2 := sum_fin_le hV.stages_le fun j : Fin J =>
    Nat.mul_le_mul_right 4 (card_Ed_le_pow hD hV j.isLt.le)
  have h3 := card_Ed_le_pow (T := T) hD hV le_rfl
  nlinarith [Nat.pow_le_pow_right hV.one_le (show 3 ≤ 5 by decide),
    Nat.pow_le_pow_right hV.one_le (show 4 ≤ 5 by decide)]

/-- The law moves are at most `V ^ 4`. -/
theorem card_vertexMove_le (hb : 0 < b) : Fintype.card (VertexMove FL) ≤ V ^ 4 := by
  rw [Fintype.card_congr (VertexMove.equiv FL)]
  simp only [Fintype.card_sigma, Fintype.card_prod]
  exact (sum_fin_le hV.stages_le fun j : Fin J => sum_fin_le hV.types_le fun i =>
    Nat.mul_le_mul ((Tower.card_V_le hD hb j.isLt i).trans hV.card_X_zero_le)
      hV.card_kind_le).trans_eq (by ring)

private theorem sum_vertexMove_le (hb : 0 < b) (g : VertexMove FL → ℕ)
    (hg : ∀ l, g l ≤ V) : ∑ l, g l ≤ V ^ 5 :=
  (sum_le_card_nsmul _ _ V fun l _ => hg l).trans <| by
    simpa [pow_succ] using Nat.mul_le_mul_right V (card_vertexMove_le hD hV hb)

private theorem card_relay_mul_add_le {a k : ℕ} (hk : 8 * a + 1 ≤ k) {s : ℕ} (hs : s ≤ V ^ 5) :
    Fintype.card (Relay T m A) * a + s ≤ k * V ^ 5 := by
  have := Nat.mul_le_mul_right a (card_relay_le (m := m) hD hV)
  nlinarith [Nat.mul_le_mul_right (V ^ 5) hk]

/-- The moves are at most `9 V ^ 5`. -/
theorem card_move_le (hb : 0 < b) : Fintype.card (Move R ch FL) ≤ 9 * V ^ 5 :=
  (Fintype.card_eq_sum_ones (α := Move R ch FL)).trans_le <|
    (sum_move_le _ fun _ _ => le_rfl).trans <| card_relay_mul_add_le hD hV (by decide)
      (sum_vertexMove_le hD hV hb _ fun _ => hV.one_le)

/-- The channels of the moves are at most `17 V ^ 6`. -/
theorem card_moveChannel_le : Fintype.card (MoveChannel R ch FL) ≤ 17 * V ^ 6 := by
  have h1 : ∑ l : VertexMove FL,
      Fintype.card (Move.vertex l : Move R ch FL).law.Channel ≤ V ^ 6 := by
    rw [VertexMove.sum_eq]
    refine (sum_fin_le hV.stages_le fun j =>
      sum_fin_le (B := V ^ 4) hV.types_le fun i => ?_).trans_eq (by ring)
    have heq : ∑ _ω : T.V (j + 1) i, ∑ d : FL.Kind, Fintype.card (FL.law d).Channel =
        Fintype.card FL.Kind * (Fintype.card (T.V (j + 1) i) * Fintype.card T.Nr) := by
      simp only [Fintype.card_congr (FL.nearPair _), sum_const, card_univ, smul_eq_mul]
      ring
    exact heq.trans_le ((Nat.mul_le_mul hV.card_kind_le
      ((Tower.card_V_mul_card_Nr_le j.isLt i).trans (card_Ed_le_pow hD hV j.isLt))).trans_eq
      (by ring))
  rw [Fintype.card_sigma]
  refine (sum_move_le _ (a := 2) fun _ _ => le_of_eq rfl).trans ?_
  have := Nat.mul_le_mul_right 2 (card_relay_le (m := m) hD hV)
  have := Nat.pow_le_pow_right hV.one_le (show 5 ≤ 6 by decide)
  omega

/-- The slots of the moves are at most `9 V ^ 5`. -/
theorem card_moveSlot_le (hb : 0 < b) : Fintype.card (MoveSlot R ch FL) ≤ 9 * V ^ 5 := by
  rw [Fintype.card_sigma]
  exact (sum_move_le _ (a := 1) fun _ _ => le_of_eq rfl).trans <| card_relay_mul_add_le hD hV
    (by decide) (sum_vertexMove_le hD hV hb _ fun l => hV.card_slot_le l.kind)

/-- The roles of the moves are at most `25 V ^ 5`. -/
theorem card_role_le (hb : 0 < b) (Pl : Placement T ch A') :
    Fintype.card (moves R FL Pl).Role ≤ 25 * V ^ 5 := by
  rw [Fintype.card_sigma]
  refine ((moveOrder R ch FL).sum_comp (fun mv => Fintype.card mv.law.Role)).trans_le ?_
  exact (sum_move_le _ (a := 3) fun _ _ => le_of_eq rfl).trans <| card_relay_mul_add_le hD hV
    (by decide) (sum_vertexMove_le hD hV hb _ fun l =>
      ((Fintype.card_congr (FL.place l.kind)).trans T.card_fl).trans_le hV.places_le)

/-- The units of the play are at most `18 V ^ 7` if `U0` and `U1` are at most `V`. -/
theorem card_planUnit_le (Pl : Placement T ch A') (hU0 : U0 ≤ V) (hU1 : U1 ≤ V) :
    Fintype.card (PlanUnit R FL Pl U0 U1) ≤ 18 * V ^ 7 := by
  rw [card_planUnit, numUnits]
  have h1 : A * A * U0 ≤ V ^ 7 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hV.base_le hV.base_le) hU0).trans
      (by simpa [pow_three, mul_assoc] using Nat.pow_le_pow_right hV.one_le (show 3 ≤ 7 by decide))
  have h2 := (Nat.mul_le_mul (card_moveChannel_le (R := R) (ch := ch) hD hV) hU1).trans_eq
    (by ring : 17 * V ^ 6 * V = 17 * V ^ 7)
  omega

/-- The targets of units are at most `12 V ^ 5`. -/
theorem card_target_le (hb : 0 < b) : Fintype.card (Target T m A) ≤ 12 * V ^ 5 := by
  rw [Fintype.card_congr (Target.equiv T m A)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_unique]
  have hpair : Fintype.card (Sym2 T.Fl) ≤ V * V :=
    (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans
      (by simpa [T.card_fl] using Nat.mul_le_mul hV.places_le hV.places_le)
  have h1 := sum_fin_le (Nat.add_le_add_right hV.stages_le 1) fun j : Fin (J + 1) =>
    card_Ed_le_pow hD hV (Nat.le_of_lt_succ j.isLt)
  have h2 : ∑ j : Fin J, ∑ i : Fin h, Fintype.card (T.V (j + 1) i) * Fintype.card (Sym2 T.Fl) ≤
      V * (V * (V * (V * V))) :=
    sum_fin_le hV.stages_le fun j : Fin J => sum_fin_le hV.types_le fun i =>
      Nat.mul_le_mul ((Tower.card_V_le hD hb j.isLt i).trans hV.card_X_zero_le) hpair
  have h3 := card_relay_le (m := m) hD hV
  nlinarith [Nat.one_le_pow 5 V hV.one_le, Nat.pow_le_pow_right hV.one_le (show 3 ≤ 5 by decide),
    Nat.pow_le_pow_right hV.one_le (show 4 ≤ 5 by decide)]

/-- The nodes of the tree are at most `3 V ^ 2`. -/
theorem card_node_le : Fintype.card T.Node ≤ 3 * V ^ 2 := by
  rw [Fintype.card_congr (Equiv.mk
    (fun | .root => Sum.inl () | .chamber j c => Sum.inr (Sigma.mk j c))
    (fun | .inl () => .root | .inr (Sigma.mk j c) => .chamber j c)
    (fun | .root | .chamber .. => rfl) (fun | .inl () | .inr _ => rfl))]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_unique]
  have := sum_fin_le (Nat.add_le_add_right hV.stages_le 1) fun j : Fin (J + 1) =>
    (Tower.card_X_le hD (Nat.le_of_lt_succ j.isLt)).trans hV.card_X_zero_le
  nlinarith [hV.one_le]

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end
