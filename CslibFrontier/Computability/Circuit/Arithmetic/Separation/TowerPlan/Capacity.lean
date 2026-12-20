/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TowerPlan.Plan
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.PlayMoves
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The tower plan: loads, norms, rules, and move capacities

This file proves the load bounds, stage contraction, plan validity, and tree-unit bounds for the
tower plan of [AnthropicVPVNP2026] (Theorem H.2). Starting from initial loads (`load_start_le`),
each stage contracts the edge-load norm by `ρ` up to an error term (`norm_load_le`), giving the
inductive bound across all stages (`StageRate`, `kap_edgeLoads_le`). The plan obeys all rules of a
`Cut.Plan` (`towerPlan_ok`), and under `ρ ≤ 1` every move uses at most `moveCap` units
(`towerPlan_ok_moveCap`), while for `ρ < 1` the units between chambers and their parents are
bounded by `treeUnitBound` and `edgeUnitBound` (`sum_parentUnits_le`, `parentUnits_le`,
`edgeUnitBound_pow_le`).

## Main definitions

* `relayAlive`, `batchSize`: alive units of a relay channel and size of an initial batch.
* `StageRate`, `startBound`, `normBound`, `edgeBound`: stage-contraction assumptions and load
  bounds.
* `moveCap`, `treeUnitBound`, `edgeUnitBound`: bounds on move capacities and tree units.

## Main results

* `load_eq_sum`, `load_eq_relay`, `batchSize_le`, `moveCount_start_le`, `moveCount_middle_le`,
  `relayAlive_middle_le`, `relayAlive_inner_le`, `relayAlive_final_le`, `load_start_le`: relay
  loads and loads after the start.
* `VertexMove.exists_fits`, `VertexMove.exists_fits_minUnits`, `VertexMove.exists_isPicked`,
  `VertexMove.scale_mul_minUnits_le`, `moveCount_vertex_le`, `load_segment_le`, `norm_load_le`:
  vertex choices and single-stage norm contraction.
* `normBound_nonneg`, `kap_edgeLoads_le`, `incidentSum_le_edgeBound`,
  `sum_incidentSum_edgeLoads_le`: all-stage norm and incident-load bounds.
* `towerPlan_ok`, `towerPlan_ok_moveCap`: the tower plan obeys `Cut.Plan.Ok`, with capacity
  `moveCap`.
* `sum_parentUnits_le`, `parentUnits_le`, `edgeUnitBound_pow_le`, `normBound_le`: total and
  per-chamber tree-unit bounds and tower gain.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Theorem H.2(b), p. 46, and its proof ("Start", "Loads", "One stage", "Bounds", and (d)–(e),
  pp. 46–48); modules `Nc.Tow.Load0`, `Nc.Tow.Load2`, `Nc.Tow.Load3`, `Nc.Tow.Load4`,
  `Nc.Tow.Ok`, `Nc.Tow.Cap`, `Nc.Tow.CapOk`
-/

/-! ## Loads of relays and loads after the start -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {lhat : ℕ}
  {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ}

/-! ### Loads by channels -/

variable (lhat n o) in
/-- The alive units of the channel `d` of the relay `x`, and `0` if `x` is not a move of the
plan. -/
noncomputable def relayAlive (x : Relay T m A) (d : Bool) : ℕ :=
  if hx : x.Occurs R ch then alive lhat n o ⟨.relay x hx, d⟩ else 0

/-- The alive units of a channel of a relay of the plan. -/
theorem relayAlive_of_occurs {x : Relay T m A} (hx : x.Occurs R ch) (d : Bool) :
    relayAlive lhat n o x d = alive lhat n o ⟨.relay x hx, d⟩ :=
  dite_eq_left hx

/-- A relay that is not a move of the plan has no alive units. -/
theorem relayAlive_of_not_occurs {x : Relay T m A} (hx : ¬ x.Occurs R ch) (d : Bool) :
    relayAlive lhat n o x d = 0 :=
  dite_eq_right hx

/-- The load of a target, by the initial units, the relays and the law moves. -/
theorem load_eq_sum (τ : Target T m A) : load lhat n o τ = initialLoad R ch lhat n τ +
    (∑ x, ∑ d, if x.target R ch d = τ then relayAlive lhat n o x d else 0) +
    ∑ l, ∑ c, if (Move.vertex l : Move R ch FL).target c = τ then
      alive lhat n o ⟨.vertex l, c⟩ else 0 := by
  rw [load, loadGiven, add_assoc, Fintype.sum_sigma, ← (Move.equiv R ch FL).symm.sum_comp,
    Fintype.sum_sum_type]
  congr 2
  set g : Relay T m A → ℕ := fun x =>
    ∑ d, if x.target R ch d = τ then relayAlive lhat n o x d else 0
  calc _ = ∑ x : {x : Relay T m A // x.Occurs R ch}, g x.val :=
        sum_congr rfl fun x _ => sum_congr rfl fun d _ => by
          simp only [relayAlive_of_occurs x.property]
          rfl
    _ = ∑ x, if x.Occurs R ch then g x else 0 := by
        rw [← sum_filter]
        exact (sum_subtype _ (fun x => by simp) g).symm
    _ = ∑ x, g x := sum_congr rfl fun x _ => ite_eq_left_iff.2 fun hx => by
        simp [g, relayAlive_of_not_occurs hx]

/-- The load of a target that no law move gives, by the initial units and the relays. -/
theorem load_eq_relay {τ : Target T m A}
    (hτ : ∀ (l : VertexMove FL) c, (Move.vertex l : Move R ch FL).target c ≠ τ) :
    load lhat n o τ = initialLoad R ch lhat n τ +
      ∑ x, ∑ d, if x.target R ch d = τ then relayAlive lhat n o x d else 0 := by
  simp [load_eq_sum, hτ]

/-- A load that the relays give through one channel only. -/
theorem load_le_relayAlive {τ : Target T m A}
    (hτ : ∀ (l : VertexMove FL) c, (Move.vertex l : Move R ch FL).target c ≠ τ)
    (y : Relay T m A) (dy : Bool) (hy : ∀ x d, x.target R ch d = τ →
      relayAlive lhat n o x d ≠ 0 → x = y ∧ d = dy) :
    load lhat n o τ ≤ initialLoad R ch lhat n τ + relayAlive lhat n o y dy := by
  rw [load_eq_relay hτ, ← Fintype.sum_prod_type']
  gcongr
  refine (sum_le_sum_of_ne_zero (t := {(y, dy)}) fun ⟨x, d⟩ _ hxd => ?_).trans ?_
  · rw [sum_singleton]
    split_ifs <;> simp
  · obtain ⟨rfl, rfl⟩ := hy x d (ite_ne_right_iff.1 hxd).1 (ite_ne_right_iff.1 hxd).2
    exact mem_singleton_self _

/-! ### Relays -/

/-- A channel of a relay carries at most the units of the relay. -/
theorem alive_le_moveCount (x : Relay T m A) (hx : x.Occurs R ch) (d : Bool) :
    alive lhat n o ⟨.relay x hx, d⟩ ≤ moveCount lhat n o (.relay x hx) := by
  simp only [alive, aliveGiven]
  split_ifs <;> omega

/-- A relay uses at most the load of its input. -/
theorem moveCount_relay_le (x : Relay T m A) (hx : x.Occurs R ch) :
    moveCount lhat n o (.relay x hx) ≤ load lhat n o x.input := by
  rw [moveCount_eq, countOfLoad]
  split_ifs <;> omega

/-- A bound for the units of a relay, if it is a move of the plan, bounds its channels. -/
private theorem relayAlive_le_of_moveCount_le {x : Relay T m A} {M : ℕ}
    (hM : ∀ hx : x.Occurs R ch, moveCount lhat n o (.relay x hx) ≤ M) (d : Bool) :
    relayAlive lhat n o x d ≤ M := by
  by_cases hx : x.Occurs R ch
  · exact (relayAlive_of_occurs hx d).trans_le ((alive_le_moveCount x hx d).trans (hM hx))
  · exact (relayAlive_of_not_occurs hx d).trans_le (Nat.zero_le _)

/-- A channel of a relay carries at most the load of the input of the relay. -/
private theorem relayAlive_le_load (x : Relay T m A) (d : Bool) :
    relayAlive lhat n o x d ≤ load lhat n o x.input :=
  relayAlive_le_of_moveCount_le (moveCount_relay_le x) d

/-- The units on a step of a route are done or lie on an edge of the level `0`. -/
@[simp]
theorem stepTarget_ne_relay {c c' γ : T.X 0} {s : ℕ} {y : Relay T m A} :
    stepTarget R c c' γ s ≠ .relay y := by
  unfold stepTarget
  cases (R.path c c' γ)[s]? <;> simp [Option.elim]

/-- The units on a step of a route are not end segments. -/
@[simp]
theorem stepTarget_ne_segment {c c' γ : T.X 0} {s : ℕ} {j : Fin J} {i : Fin h}
    {ω : T.V (j + 1) i} {q : Sym2 T.Fl} :
    (stepTarget R c c' γ s : Target T m A) ≠ .segment j i ω q := by
  unfold stepTarget
  cases (R.path c c' γ)[s]? <;> simp [Option.elim]

/-- The units on a step of a route do not lie on an edge of a later level. -/
@[simp]
theorem stepTarget_ne_edge_succ {c c' γ : T.X 0} {s : ℕ} {j : Fin J} {e : T.Ed (j + 1)} :
    (stepTarget R c c' γ s : Target T m A) ≠ .edge j.succ e := by
  unfold stepTarget
  cases (R.path c c' γ)[s]? <;> simp only [Option.elim, reduceCtorEq, ne_eq, not_false_eq_true]
  exact fun h => Fin.succ_ne_zero j (Target.edge.inj h).1.symm

private theorem stepTarget_eq_edge {c c' γ : T.X 0} {s : ℕ} {e : T.Ed 0} :
    (stepTarget R c c' γ s : Target T m A) = .edge 0 e ↔ (R.path c c' γ)[s]? = some e := by
  unfold stepTarget
  cases (R.path c c' γ)[s]? <;> simp only [Option.elim, reduceCtorEq, Option.some.injEq]
  exact ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

/-- Only the channel `true` of the previous step of a route gives units to a step of the
route. -/
private theorem Relay.of_target_eq_relay_start {x : Relay T m A} {d : Bool} {a c : Fin A}
    {γ : T.X 0} {s : Fin (2 * m)} (hx : x.target R ch d = .relay (.start a c γ s)) :
    ∃ s' : Fin (2 * m), x = .start a c γ s' ∧ d = true ∧ s.val = s'.val + 1 := by
  rcases x with ⟨a', c', γ', s'⟩ | ⟨j', i', e'⟩ | ⟨j', e', s'⟩ | e' <;> cases d <;>
    (try fin_cases s') <;> simp only [Relay.target] at hx <;> (try split_ifs at hx) <;>
    first | (cases hx; exact ⟨_, rfl, rfl, rfl⟩) | simp_all

/-- The relays that give units to a step of the way of an edge through the next level: the
first step to the second, or to the third if the host of the first end of the edge is its
image; the second step to the third, and the third to the fourth. -/
theorem Relay.of_target_eq_relay_middle {x : Relay T m A} {d : Bool} {j : Fin J} {e : T.Ed j}
    {s : Fin 4} (hx : x.target R ch d = .relay (.middle j e s)) : d = true ∧
      ((s = 1 ∧ x = .middle j e 0) ∨
      (s = 2 ∧ ((x = .middle j e 0 ∧ T.hostOf (T.ty e) (T.e0 e) = T.π (T.e0 e)) ∨
        x = .middle j e 1)) ∨
      (s = 3 ∧ x = .middle j e 2)) := by
  rcases x with ⟨a', c', γ', s'⟩ | ⟨j', i', e'⟩ | ⟨j', e', s'⟩ | e' <;> cases d <;>
    (try fin_cases s') <;> simp only [Relay.target] at hx <;> (try split_ifs at hx) <;>
    first | (cases hx; simp_all) | simp_all

/-- Only the relays of the routes give units to the edges of the level `0`. -/
private theorem Relay.of_target_eq_edge_zero {x : Relay T m A} {d : Bool} {e : T.Ed 0}
    (hx : x.target R ch d = .edge 0 e) : ∃ a c γ s, x = .start a c γ s := by
  rcases x with ⟨a', c', γ', s'⟩ | ⟨j', i', e'⟩ | ⟨j', e', s'⟩ | e' <;> cases d <;>
    (try fin_cases s') <;> simp only [Relay.target] at hx <;> (try split_ifs at hx) <;>
    first | exact ⟨_, _, _, _, rfl⟩ | exact absurd (Target.edge.inj hx).1 (Fin.succ_ne_zero _) |
      simp_all

/-- The units of a channel of a relay of a route that lie on an edge are on step `s` or, for
the channel `true` of the last relay, on step `s + 1`. -/
private theorem Relay.start_target_eq_edge {a c : Fin A} {γ : T.X 0} {s : Fin (2 * m)}
    {d : Bool} {e : T.Ed 0}
    (h : (Relay.start a c γ s : Relay T m A).target R ch d = .edge 0 e) :
    (R.path (ch a) (ch c) γ)[s.val + d.toNat]? = some e ∧
      (d = true → R.pl (ch a) (ch c) γ ≤ s.val + 2) := by
  have := (R.pl_le (ch a) (ch c) γ).trans (R.length_path (ch a) (ch c) γ)
  cases d
  · exact ⟨stepTarget_eq_edge.1 h, nofun⟩
  · simp only [Relay.target] at h
    split_ifs at h with hs
    exact ⟨stepTarget_eq_edge.1 h, fun _ => by omega⟩

/-! ### Initial units -/

variable (ch lhat n) in
/-- The number of initial units from `a` to `c` that are led through the chamber `γ`; there are
none if a base party has too many units. -/
@[expose] noncomputable def batchSize (a c : Fin A) (γ : T.X 0) : ℕ :=
  if InitialBound lhat n then ((range (n a c)).filter fun k => batchChamber ch a k = γ).card
  else 0

/-- The batches have equal sizes up to one. -/
theorem batchSize_le (a c : Fin A) (γ : T.X 0) :
    batchSize ch lhat n a c γ ≤ n a c / Fintype.card (T.X 0) + 1 := by
  have hX : 0 < Fintype.card (T.X 0) := Fintype.card_pos_iff.2 ⟨γ⟩
  unfold batchSize
  split_ifs
  · rw [filter_congr fun k _ => show _ ↔ k ≡ Fintype.equivFin (T.X 0) γ [MOD _] by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Fintype.equivFin (T.X 0) γ).is_lt, batchChamber,
        Equiv.symm_apply_eq, Fin.ext_iff], ← Nat.count_eq_card_filter_range,
      Nat.count_modEq_card _ hX]
    split_ifs <;> omega
  · exact Nat.zero_le _

/-- The initial units with a target are at most the batches that can have it. -/
private theorem initialLoad_le {τ : Target T m A} (p : Fin A → Fin A → T.X 0 → Prop)
    [∀ a c γ, Decidable (p a c γ)]
    (hp : ∀ a c k, initialTarget R ch a c k = τ → p a c (batchChamber ch a k)) :
    initialLoad R ch lhat n τ ≤
      ∑ a, ∑ c, ∑ γ, if p a c γ then batchSize ch lhat n a c γ else 0 := by
  unfold initialLoad batchSize
  split_ifs with hv
  · refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
    rw [card_eq_sum_card_fiberwise fun k _ => mem_univ (batchChamber ch a k)]
    refine sum_le_sum fun γ _ => ?_
    split_ifs with hγ
    · exact card_le_card fun k hk => by
        simp only [mem_filter] at hk ⊢
        exact ⟨hk.1.1, hk.2⟩
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k hk hkγ => hγ ?_)).le
      exact hkγ ▸ hp a c k (mem_filter.1 hk).2
  · simp

/-- The initial units are done, or their target is made by the end of the start. -/
theorem time_initialTarget_le {a c : Fin A} {k : ℕ} (hd : initialTarget R ch a c k ≠ .done) :
    (initialTarget R ch a c k).time ≤ 2 * m := by
  unfold initialTarget at *
  split_ifs at *
  · exact absurd rfl hd
  · simp [Target.time, Relay.time]
  · revert hd
    unfold stepTarget
    cases (R.path (ch a) (ch c) (batchChamber ch a k))[0]? <;> simp [Option.elim, Target.time]

/-- No initial units have a target that is made after the start. -/
theorem initialLoad_eq_zero {τ : Target T m A} (hd : τ ≠ .done) (hτ : 2 * m < τ.time) :
    initialLoad R ch lhat n τ = 0 :=
  Nat.eq_zero_of_le_zero <| (initialLoad_le (fun _ _ _ => False) fun a c k hk =>
    absurd (hk ▸ time_initialTarget_le (hk ▸ hd)) (by omega)).trans (by simp)

/-! ### The relays of a route -/

/-- The relays of a route are given at most the units of its batch. -/
private theorem load_relay_start_le (a c : Fin A) (γ : T.X 0) (s : Fin (2 * m)) :
    load lhat n o (.relay (.start a c γ s)) ≤ batchSize ch lhat n a c γ := by
  have hinit {s : Fin (2 * m)} : initialLoad R ch lhat n (.relay (.start a c γ s)) ≤
      if s.val = 0 then batchSize ch lhat n a c γ else 0 := by
    refine (initialLoad_le (fun a' c' γ' => a' = a ∧ c' = c ∧ γ' = γ ∧ s.val = 0)
      fun a' c' k hk => ?_).trans ?_
    · unfold initialTarget at hk
      split_ifs at hk
      · cases hk
        exact ⟨rfl, rfl, rfl, rfl⟩
      · exact absurd hk stepTarget_ne_relay
    · split_ifs with hs <;> simp [hs, ite_and, sum_ite_irrel]
  obtain ⟨s, hs⟩ := s
  induction s with
  | zero =>
    rw [load_eq_relay fun _ _ => by simp [Move.target],
      sum_eq_zero fun x _ => sum_eq_zero fun d _ => ite_eq_right_iff.2 fun hx => by
        obtain ⟨s', -, -, h⟩ := Relay.of_target_eq_relay_start hx
        exact absurd h.symm (Nat.succ_ne_zero _)]
    exact hinit.trans_eq (ite_eq_left_iff.2 fun h => absurd rfl h)
  | succ s ih =>
    refine (load_le_relayAlive (fun _ _ => by simp [Move.target]) (.start a c γ ⟨s, by omega⟩)
      true fun x d hxd _ => ?_).trans ?_
    · obtain ⟨s', rfl, rfl, h⟩ := Relay.of_target_eq_relay_start hxd
      have hss : (⟨s, by omega⟩ : Fin (2 * m)) = s' := Fin.ext (Nat.succ.inj h)
      exact ⟨by rw [hss], rfl⟩
    · rw [(hinit.trans_eq (ite_eq_right_iff.2 fun h => absurd h s.succ_ne_zero)).antisymm
        (Nat.zero_le _), zero_add]
      exact (relayAlive_le_load _ _).trans (ih _)

/-- The relays of a route use at most the units of its batch. -/
theorem moveCount_start_le {a c : Fin A} {γ : T.X 0} {s : Fin (2 * m)}
    (hx : (Relay.start a c γ s).Occurs R ch) :
    moveCount lhat n o (.relay (.start a c γ s) hx) ≤ batchSize ch lhat n a c γ :=
  (moveCount_relay_le _ hx).trans (load_relay_start_le a c γ s)

/-! ### The way of an edge through the next level -/

/-- The relays of the way of an edge through the next level use at most the units on the edge,
and none if the type of the edge is not the chosen one. -/
theorem moveCount_middle_le {j : Fin J} {e : T.Ed j} {s : Fin 4}
    (hx : (Relay.middle j e s).Occurs R ch) :
    moveCount lhat n o (.relay (.middle j e s) hx) ≤
      if T.IsChosenType (edgeLoads (load lhat n o) j) (T.ty e) then
        load lhat n o (.edge j.castSucc e)
      else 0 := by
  set M := if T.IsChosenType (edgeLoads (load lhat n o) j) (T.ty e) then
    load lhat n o (.edge j.castSucc e) else 0
  have hA {s : Fin 4} (hs : ∀ hx, moveCount lhat n o (.relay (.middle j e s) hx) ≤ M)
      (d : Bool) : relayAlive lhat n o (.middle j e s) d ≤ M :=
    relayAlive_le_of_moveCount_le hs d
  have hstep {s : Fin 4} (hs : s ≠ 0) (s' : Fin 4) (hs' : ∀ x d, x.target R ch d =
      .relay (.middle j e s) → relayAlive lhat n o x d ≠ 0 → x = .middle j e s' ∧ d = true)
      (hM : relayAlive lhat n o (.middle j e s') true ≤ M) (hx) :
      moveCount lhat n o (.relay (.middle j e s) hx) ≤ M := by
    have hs0 : 0 < s.val := Fin.pos_iff_ne_zero.2 hs
    refine (moveCount_relay_le _ hx).trans ?_
    rw [Relay.input, ite_eq_right hs]
    refine (load_le_relayAlive (fun _ _ => by simp [Move.target]) _ _ hs').trans ?_
    rw [initialLoad_eq_zero (by simp) (by simp only [Target.time, Relay.time]; omega), zero_add]
    exact hM
  have h0 (hx : (Relay.middle j e 0 : Relay T m A).Occurs R ch) :
      moveCount lhat n o (.relay _ hx) ≤ M := by
    rw [moveCount_eq, countOfLoad]
    simp [M, Relay.Active, Relay.input]
  have h1 := hstep (s := 1) (by decide) 0 (fun x d hxd _ => by
    rcases Relay.of_target_eq_relay_middle hxd with ⟨rfl, ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)) (hA h0 true)
  have h2 := hstep (s := 2) (by decide)
    (if T.hostOf (T.ty e) (T.e0 e) = T.π (T.e0 e) then 0 else 1) (fun x d hxd hd => by
      rcases Relay.of_target_eq_relay_middle hxd with ⟨rfl, ⟨h, -⟩ | ⟨-, ⟨rfl, hh⟩ | rfl⟩ | ⟨h, -⟩⟩
      · exact absurd h (by decide)
      · exact ⟨by rw [ite_eq_left hh], rfl⟩
      · by_cases hx : (Relay.middle j e 1).Occurs R ch
        · exact ⟨by rw [ite_eq_right (hx.1 rfl)], rfl⟩
        · exact absurd (relayAlive_of_not_occurs hx true) hd
      · exact absurd h (by decide)) (by split_ifs; exacts [hA h0 true, hA h1 true])
  have h3 := hstep (s := 3) (by decide) 2 (fun x d hxd _ => by
    rcases Relay.of_target_eq_relay_middle hxd with ⟨rfl, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)) (hA h2 true)
  fin_cases s
  exacts [h0 hx, h1 hx, h2 hx, h3 hx]

/-- The channels of the relays of the way of an edge carry at most the units on the edge, and
none if the type of the edge is not the chosen one. -/
theorem relayAlive_middle_le (j : Fin J) (e : T.Ed j) (s : Fin 4) (d : Bool) :
    relayAlive lhat n o (.middle j e s) d ≤
      if T.IsChosenType (edgeLoads (load lhat n o) j) (T.ty e) then edgeLoads (load lhat n o) j e
      else 0 := by
  rw [edgeLoads_of_lt _ (by omega)]
  exact relayAlive_le_of_moveCount_le moveCount_middle_le d

/-- The channels of an inner relay carry at most the units on its edge, and none if its type is
not the chosen one. -/
theorem relayAlive_inner_le (j : Fin J) (i : Fin h) (e : T.Ed j) (d : Bool) :
    relayAlive lhat n o (.inner j i e) d ≤
      if T.IsChosenType (edgeLoads (load lhat n o) j) i then edgeLoads (load lhat n o) j e
      else 0 := by
  rw [edgeLoads_of_lt _ (by omega)]
  exact relayAlive_le_of_moveCount_le (fun _ => (moveCount_eq _).le) d

/-- The channels of a relay after the last stage carry at most the units on its edge. -/
theorem relayAlive_final_le (e : T.Ed J) (d : Bool) :
    relayAlive lhat n o (.final e) d ≤ edgeLoads (load lhat n o) J e := by
  rw [edgeLoads_of_lt _ J.lt_succ_self]
  exact relayAlive_le_of_moveCount_le (moveCount_relay_le _) d

/-! ### The loads after the start -/

/-- The steps of a route over an edge: the initial units of its batch lie on its first step if
the route ends there, and the channels of its relays whose units lie on an edge lie on different
steps. -/
private theorem steps_le (a c : Fin A) (γ : T.X 0) (e : T.Ed 0) :
    (if a ≠ c ∧ R.pl (ch a) (ch c) γ ≤ 1 ∧ (R.path (ch a) (ch c) γ)[0]? = some e then 1 else 0) +
      ∑ s, ∑ d, (if (Relay.start a c γ s).Occurs R ch ∧
        (Relay.start a c γ s : Relay T m A).target R ch d = .edge 0 e then 1 else 0) ≤
      if a = c then 0 else (R.path (ch a) (ch c) γ).count e := by
  by_cases hac : a = c
  · simp [hac, Relay.Occurs]
  have hP := R.pl_pos (ch.injective.ne hac) γ
  have hPL := R.pl_le (ch a) (ch c) γ
  rw [ite_eq_right hac]
  by_cases hP1 : R.pl (ch a) (ch c) γ ≤ 1
  · rw [sum_eq_zero fun s _ => sum_eq_zero fun d _ => ite_eq_right_iff.2 fun h =>
      absurd h.1.2 (by omega), add_zero]
    split_ifs with h
    · exact List.count_pos_iff.2 (List.mem_of_getElem? h.2.2)
    · exact Nat.zero_le _
  rw [ite_eq_right fun h => hP1 h.2.1, zero_add, ← Fintype.sum_prod_type', sum_boole,
    Nat.cast_id]
  set L := R.path (ch a) (ch c) γ
  calc _ ≤ ((univ.filter fun i : Fin L.length => L[i] = e).map Fin.valEmbedding).card := by
        refine card_le_card_of_injOn (fun y => (y.fst : ℕ) + y.snd.toNat) (fun y hy => ?_)
          fun y hy y' hy' h => ?_
        · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1
            (Relay.start_target_eq_edge (mem_filter.1 hy).2.2).1
          exact mem_map.2 ⟨⟨_, hlt⟩, mem_filter.2 ⟨mem_univ _, heq⟩, rfl⟩
        · obtain ⟨⟨-, h1⟩, h2⟩ := (mem_filter.1 hy).2
          obtain ⟨⟨-, h1'⟩, h2'⟩ := (mem_filter.1 hy').2
          have h3 := (Relay.start_target_eq_edge h2).2
          have h3' := (Relay.start_target_eq_edge h2').2
          obtain ⟨s, d⟩ := y
          obtain ⟨s', d'⟩ := y'
          dsimp only at h h1 h1' h3 h3'
          cases d <;> cases d' <;>
            simp only [Bool.toNat_false, Bool.toNat_true, true_implies, Prod.mk.injEq, Fin.ext_iff,
              Bool.false_eq_true, and_true, and_false] at h h3 h3' ⊢ <;> omega
    _ = L.count e := by
        rw [card_map]
        exact (List.Vector.count_toList e ⟨L, rfl⟩).symm

/-- The units on an edge of the level `0`, by the batches and the uses of the edge by their
routes. -/
private theorem load_edge_zero_le (e : T.Ed 0) : load lhat n o (.edge 0 e) ≤
    ∑ a, ∑ c, ∑ γ, if a = c then 0 else
      batchSize ch lhat n a c γ * (R.path (ch a) (ch c) γ).count e := by
  rw [load_eq_relay (τ := .edge 0 e) fun l c h => Fin.succ_ne_zero _ (Target.edge.inj h).1,
    ← Fintype.sum_prod_type']
  calc _ ≤ (∑ a, ∑ c, ∑ γ, if a ≠ c ∧ R.pl (ch a) (ch c) γ ≤ 1 ∧
          (R.path (ch a) (ch c) γ)[0]? = some e then batchSize ch lhat n a c γ else 0) +
        ∑ a, ∑ c, ∑ γ, batchSize ch lhat n a c γ * ∑ s, ∑ d,
          if (Relay.start a c γ s).Occurs R ch ∧
            (Relay.start a c γ s : Relay T m A).target R ch d = .edge 0 e then 1 else 0 := by
        gcongr ?_ + ?_
        · refine initialLoad_le _ fun a c k hk => ?_
          have := (R.pl_le (ch a) (ch c) (batchChamber ch a k)).trans (R.length_path _ _ _)
          unfold initialTarget at hk
          split_ifs at hk with hac hs
          exact ⟨hac, by omega, stepTarget_eq_edge.1 hk⟩
        · refine (sum_le_sum_of_ne_zero (t := univ.image
            fun (⟨⟨a, c, γ, s⟩, d⟩ : (Fin A × Fin A × T.X 0 × Fin (2 * m)) × Bool) =>
              (Relay.start a c γ s, d)) fun ⟨x, d⟩ _ hxd => ?_).trans
            ((sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_)
          · simp only [Fintype.sum_prod_type, mul_sum]
            gcongr with a _ c _ γ _ s _ d _
            split_ifs with h1 h2 <;> simp only [mul_one, mul_zero, zero_le]
            · exact (relayAlive_le_load _ _).trans (load_relay_start_le a c γ s)
            · exact (relayAlive_of_not_occurs (fun hx => h2 ⟨hx, h1⟩) d).le
          · obtain ⟨a, c, γ, s, rfl⟩ := Relay.of_target_eq_edge_zero (ite_ne_right_iff.1 hxd).1
            exact mem_image.2 ⟨((a, c, γ, s), d), mem_univ _, rfl⟩
    _ ≤ _ := by
        simp only [← sum_add_distrib]
        refine sum_le_sum fun a _ => sum_le_sum fun c _ => sum_le_sum fun γ _ => ?_
        have := Nat.mul_le_mul_left (batchSize ch lhat n a c γ)
          (steps_le (R := R) (ch := ch) a c γ e)
        simpa only [mul_add, mul_ite, mul_one, mul_zero] using this

/-- The batches on an edge of the level `0`, by the uses of the edge by the routes. -/
private theorem sum_batchSize_le (e : T.Ed 0) :
    (∑ a, ∑ c, ∑ γ, if a = c then 0 else
      batchSize ch lhat n a c γ * (R.path (ch a) (ch c) γ).count e) ≤
      Uu * (lhat / Fintype.card (T.X 0) + 2 * A) := by
  set w : Fin A → T.X 0 → ℕ := fun a γ => (R.rt (ch a) γ).count e
  have hw : ∑ a, ∑ γ, w a γ ≤ Uu :=
    ((sum_map univ ch fun c => ∑ γ, (R.rt c γ).count e).symm.trans_le
      (sum_le_sum_of_subset (subset_univ _))).trans (R.use e)
  have hB (a : Fin A) (γ : T.X 0) : ∑ c, (if c = a then 0 else
      batchSize ch lhat n a c γ + batchSize ch lhat n c a γ) ≤
        lhat / Fintype.card (T.X 0) + 2 * A := by
    by_cases hv : InitialBound lhat n
    · have hX : 0 < Fintype.card (T.X 0) := Fintype.card_pos_iff.2 ⟨γ⟩
      calc _ ≤ ∑ c, ((if c = a then 0 else n a c + n c a) / Fintype.card (T.X 0) + 2) :=
            sum_le_sum fun c _ => by
              have := batchSize_le (ch := ch) (lhat := lhat) (n := n) a c γ
              have := batchSize_le (ch := ch) (lhat := lhat) (n := n) c a γ
              have := Nat.div_add_div_le_add_div (x := n a c) (y := n c a)
                (z := Fintype.card (T.X 0))
              split_ifs
              exacts [Nat.zero_le _, by omega]
        _ ≤ (∑ c, if c = a then 0 else n a c + n c a) / Fintype.card (T.X 0) + 2 * A := by
              rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
              gcongr
              rw [Nat.le_div_iff_mul_le hX, sum_mul]
              exact sum_le_sum fun c _ => Nat.div_mul_le_self _ _
        _ ≤ lhat / Fintype.card (T.X 0) + 2 * A := by gcongr; exact hv a
    · simp [batchSize, hv]
  calc _ = ∑ a, ∑ γ, w a γ * ∑ c, (if c = a then 0 else
        batchSize ch lhat n a c γ + batchSize ch lhat n c a γ) := by
        have h1 (a c : Fin A) (γ : T.X 0) : (if a = c then 0 else
            batchSize ch lhat n a c γ * (R.path (ch a) (ch c) γ).count e) =
            (if c = a then 0 else batchSize ch lhat n a c γ) * w a γ +
              (if a = c then 0 else batchSize ch lhat n a c γ) * w c γ := by
          by_cases h : a = c
          · subst h
            simp
          · simp [h, Ne.symm h, Routes.path_def, List.count_append, List.count_reverse, mul_add, w]
        have h2 (a c : Fin A) (γ : T.X 0) :
            (if c = a then 0 else batchSize ch lhat n a c γ + batchSize ch lhat n c a γ) =
              (if c = a then 0 else batchSize ch lhat n a c γ) +
                (if c = a then 0 else batchSize ch lhat n c a γ) := by
          split_ifs <;> rfl
        simp only [h1, sum_add_distrib]
        rw [sum_comm (f := fun a c => ∑ γ,
          (if a = c then 0 else batchSize ch lhat n a c γ) * w c γ)]
        sum_ring [h2]
    _ ≤ ∑ a, ∑ γ, w a γ * (lhat / Fintype.card (T.X 0) + 2 * A) := by
        gcongr with a _ γ _
        exact hB a γ
    _ ≤ Uu * (lhat / Fintype.card (T.X 0) + 2 * A) := by
        simp only [← sum_mul]
        gcongr

/-- **The loads after the start** ([AnthropicVPVNP2026], Theorem H.2, proof, "Start",
pp. 46–47): an edge of the level `0` carries at most `Uu * (lhat / |X 0| + 2 * A)` alive units,
where every base party has at most `lhat` initial units (otherwise there are none) and the routes
use every edge at most `Uu` times. -/
theorem load_start_le (e : T.Ed 0) :
    load lhat n o (.edge 0 e) ≤ Uu * (lhat / Fintype.card (T.X 0) + 2 * A) :=
  (load_edge_zero_le e).trans (sum_batchSize_le e)

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Norms of loads, stage by stage -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {lhat : ℕ}
  {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ}

/-! ### The number of units at a vertex -/

namespace VertexMove

variable (L : Target T m A → ℕ)

/-- The end segments at a vertex fit into some number of units, for some kind of law. -/
theorem exists_fits (j : Fin J) (i : Fin h) (ω : T.V (j + 1) i) :
    ∃ t d, Fits L (⟨j, i, ω, d⟩ : VertexMove FL) t := by
  obtain ⟨t, ht⟩ := exists_nat_ge (√(T.NN2 fun q => L (.segment j i ω q)) / (FL.scale : ℝ))
  obtain ⟨d, hd⟩ := FL.exists_le_card_slot _ t <| by
    rwa [div_le_iff₀' (by exact_mod_cast FL.scale_pos)] at ht
  exact ⟨t, d, hd⟩

/-- The least number of units at a vertex is attained by some kind of law. -/
theorem exists_fits_minUnits (l : VertexMove FL) :
    ∃ d, (l.withKind d).Fits L (l.minUnits L) := by
  obtain ⟨t, d, hd⟩ := exists_fits (FL := FL) L l.stage l.type l.vertex
  exact Nat.sInf_mem (s := {t | ∃ d, (l.withKind d).Fits L t}) ⟨t, d, hd⟩

/-- A kind of law is used at every vertex. -/
theorem exists_isPicked (l : VertexMove FL) : ∃ d, (l.withKind d).IsPicked L := by
  obtain ⟨d₀, hd₀⟩ := exists_fits_minUnits L l
  obtain ⟨d, hd, hmin⟩ := exists_min_image
    (univ.filter fun d => (l.withKind d).Fits L (l.minUnits L)) (Fintype.equivFin FL.Kind)
    ⟨d₀, mem_filter.2 ⟨mem_univ _, hd₀⟩⟩
  exact ⟨d, (mem_filter.1 hd).2, fun d' hd' hf =>
    (hmin d' (mem_filter.2 ⟨mem_univ _, hf⟩)).not_gt hd'⟩

/-- The number of units at a vertex is at most the norm of the end segments over the scale, plus
one, for every bound `n'` of the end segments. -/
theorem scale_mul_minUnits_le (l : VertexMove FL) {n' : Sym2 T.Fl → ℕ}
    (hn' : ∀ q, L (.segment l.stage l.type l.vertex q) ≤ n' q) :
    (FL.scale : ℝ) * l.minUnits L ≤ √(T.NN2 n') + FL.scale := by
  have ha : (0 : ℝ) < FL.scale := by exact_mod_cast FL.scale_pos
  set x := √(T.NN2 fun q => L (.segment l.stage l.type l.vertex q))
  have h1 : l.minUnits L ≤ ⌈x / FL.scale⌉₊ := by
    obtain ⟨d, hd⟩ := FL.exists_le_card_slot _ ⌈x / FL.scale⌉₊ <| by
      rw [← div_le_iff₀' ha]
      exact Nat.le_ceil _
    exact Nat.sInf_le ⟨d, hd⟩
  have h2 : x ≤ √(T.NN2 n') := Real.sqrt_le_sqrt (Tower.NN2_mono hn')
  have h3 := Nat.ceil_lt_add_one (div_nonneg (Real.sqrt_nonneg _) ha.le : 0 ≤ x / FL.scale)
  calc (FL.scale : ℝ) * l.minUnits L ≤ FL.scale * (x / FL.scale + 1) := by
        gcongr
        exact (Nat.cast_le.2 h1).trans h3.le
    _ = x + FL.scale := by field_simp
    _ ≤ _ := by linarith

private theorem minUnits_eq_zero {l : VertexMove FL}
    (hL : ∀ q, L (.segment l.stage l.type l.vertex q) = 0) : l.minUnits L = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨l.kind, fun q _ => (hL q).trans_le (Nat.zero_le _)⟩)

end VertexMove

/-- A law move uses at most the number of units at its vertex. -/
theorem moveCount_vertex_le (l : VertexMove FL) :
    moveCount lhat n o (.vertex l) ≤ l.minUnits (load lhat n o) := by
  rw [moveCount_eq, countOfLoad]
  split_ifs <;> omega

/-! ### End segments -/

private theorem relayAlive_middle_le_load (j : Fin J) (e : T.Ed j) (s : Fin 4) (d : Bool) :
    relayAlive lhat n o (.middle j e s) d ≤ load lhat n o (.edge j.castSucc e) :=
  (relayAlive_middle_le j e s d).trans
    (by split_ifs; exacts [(edgeLoads_of_lt _ (by omega) e).le, Nat.zero_le _])

/-- The relays whose channels give units to end segments: the second and the fourth step of the
way of an edge of the type of the vertex, on their channels `false`. -/
theorem Relay.of_target_eq_segment {x : Relay T m A} {d : Bool} {j : Fin J} {i : Fin h}
    {ω : T.V (j + 1) i} {q : Sym2 T.Fl} (hx : x.target R ch d = .segment j i ω q) :
    d = false ∧ ∃ e : T.Ed j, T.ty e = i ∧
      ((x = .middle j e 1 ∧ T.πV (T.vx i (T.e0 e)) = ω ∧
        s(T.co i (T.hostOf i (T.e0 e)), T.co i (T.e0 e)) = q) ∨
      (x = .middle j e 3 ∧ T.πV (T.vx i (T.e1 e)) = ω ∧
        s(T.co i (T.hostOf i (T.e1 e)), T.co i (T.e1 e)) = q)) := by
  rcases x with ⟨a', c', γ', s'⟩ | ⟨j', i', e'⟩ | ⟨j', e', s'⟩ | e' <;> cases d <;>
    (try fin_cases s') <;> simp only [Relay.target] at hx <;> (try split_ifs at hx) <;>
    first
    | (cases hx; exact ⟨rfl, _, rfl, .inl ⟨rfl, rfl, rfl⟩⟩)
    | (cases hx; exact ⟨rfl, _, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
    | simp_all

/-- The end segments of a type that is not chosen carry no units. -/
private theorem load_segment_eq_zero {j : Fin J} {i : Fin h}
    (hi : ¬ T.IsChosenType (edgeLoads (load lhat n o) j) i) (ω : T.V (j + 1) i) (q : Sym2 T.Fl) :
    load lhat n o (.segment j i ω q) = 0 := by
  rw [load_eq_relay fun _ _ => by simp [Move.target],
    initialLoad_eq_zero (by simp) (by simp only [Target.time]; omega), zero_add]
  refine sum_eq_zero fun x _ => sum_eq_zero fun d _ => ite_eq_right_iff.2 fun hx => ?_
  obtain ⟨rfl, e, rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := Relay.of_target_eq_segment hx <;>
    exact Nat.eq_zero_of_le_zero ((relayAlive_middle_le j e _ false).trans_eq (ite_eq_right hi))

/-- A law move at a vertex of a type that is not chosen, or of a kind that is not used, uses no
units. -/
theorem moveCount_vertex_eq_zero {l : VertexMove FL}
    (hl : ¬ T.IsChosenType (edgeLoads (load lhat n o) l.stage) l.type ∨
      ¬ l.IsPicked (load lhat n o)) :
    moveCount lhat n o (.vertex l) = 0 := by
  rcases hl with hl | hl
  · exact Nat.eq_zero_of_le_zero ((moveCount_vertex_le l).trans_eq
      (VertexMove.minUnits_eq_zero _ fun q => load_segment_eq_zero hl _ q))
  · rw [moveCount_eq, countOfLoad, ite_eq_right hl]

/-- The end segments on a pair of places of a vertex carry at most the end segments of the loads
of the edges. -/
theorem load_segment_le (j : Fin J) (i : Fin h) (ω : T.V (j + 1) i) (q : Sym2 T.Fl) :
    load lhat n o (.segment j i ω q) ≤
      T.nEnd i (fun e => load lhat n o (.edge j.castSucc e)) ω q := by
  rw [load_eq_relay fun _ _ => by simp [Move.target],
    initialLoad_eq_zero (by simp) (by simp only [Target.time]; omega), zero_add, Tower.nEnd_eq,
    ← Fintype.sum_prod_type']
  refine (sum_le_sum_of_ne_zero (t := (univ : Finset (Bool × T.Ed j)).image
    fun (⟨b, e⟩ : Bool × T.Ed j) => (.middle j e (bif b then 1 else 3), false))
      fun ⟨x, d⟩ _ hxd => ?_).trans ((sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_)
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun e _ => ?_) <;>
      dsimp only <;> split_ifs with h1 h2 <;>
      first
      | exact Nat.zero_le _
      | (cases h1; exact absurd ⟨rfl, rfl, rfl⟩ h2)
      | exact relayAlive_middle_le_load j e _ false
  · obtain ⟨rfl, e, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := Relay.of_target_eq_segment (ite_ne_right_iff.1 hxd).1
    exacts [mem_image.2 ⟨(true, e), mem_univ _, rfl⟩, mem_image.2 ⟨(false, e), mem_univ _, rfl⟩]

/-! ### The edges of the next level -/

/-- Only the third step of the way of an edge gives units to an edge of the next level, on its
channel `false`. -/
private theorem Relay.of_target_eq_edge_succ {x : Relay T m A} {d : Bool} {j : Fin J}
    {e' : T.Ed (j + 1)} (hx : x.target R ch d = .edge j.succ e') :
    ∃ e, x = .middle j e 2 ∧ d = false ∧ T.πE e = e' := by
  rcases x with ⟨a', c', γ', s'⟩ | ⟨j', i', e'⟩ | ⟨j', e', s'⟩ | e' <;> cases d <;>
    (try fin_cases s') <;> simp only [Relay.target] at hx <;> (try split_ifs at hx) <;>
    first
    | (obtain ⟨h1, h2⟩ := Target.edge.inj hx
       obtain rfl := Fin.succ_injective _ h1
       exact ⟨_, rfl, rfl, eq_of_heq h2⟩)
    | simp_all

/-- The edges of the chosen type in the next level carry at most the loads of the edges over
them: their units are the middle segments. -/
private theorem load_edge_succ_le (hr : 0 < r) (hb : 0 < b) {j : Fin J} {i : Fin h}
    (hi : T.IsChosenType (edgeLoads (load lhat n o) j) i) {e' : T.Ed (j + 1)}
    (he' : T.ty e' = i) :
    load lhat n o (.edge j.succ e') ≤
      ∑ e ∈ univ.filter (T.πE · = e'), load lhat n o (.edge j.castSucc e) := by
  have hv : (∑ l, ∑ c, if (Move.vertex l : Move R ch FL).target c = .edge j.succ e' then
      alive lhat n o ⟨.vertex l, c⟩ else 0) = 0 :=
    sum_eq_zero fun l _ => sum_eq_zero fun c _ => ite_eq_right_iff.2 fun hc => by
      obtain ⟨j', i', ω, d⟩ := l
      obtain ⟨h1, h2⟩ := Target.edge.inj hc
      obtain rfl : j = j' := (Fin.succ_injective _ h1).symm
      have hne := ((T.nr j.isLt i').symm (ω, FL.nearPair d c)).property
      rw [eq_of_heq h2] at hne
      have h0 : moveCount lhat n o (.vertex ⟨j, i', ω, d⟩) = 0 :=
        moveCount_vertex_eq_zero (.inl fun h => hne (he'.trans (hi.unique h)))
      exact (congrArg (aliveGiven o _) h0).trans (aliveGiven_zero hr hb _)
  rw [load_eq_sum, initialLoad_eq_zero (by simp) (by simp only [Target.time, Fin.val_succ]; omega),
    zero_add, hv, add_zero, ← Fintype.sum_prod_type']
  refine (sum_le_sum_of_ne_zero (t := (univ.filter (T.πE · = e')).image
    fun e => (.middle j e 2, false)) fun ⟨x, d⟩ _ hxd => ?_).trans
      ((sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans (sum_le_sum fun e _ => ?_))
  · split_ifs
    exacts [relayAlive_middle_le_load j e 2 false, Nat.zero_le _]
  · obtain ⟨e, rfl, rfl, he⟩ := Relay.of_target_eq_edge_succ (ite_ne_right_iff.1 hxd).1
    exact mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩

/-- The alive units of the channels of a law move are short. -/
private theorem sum_alive_sq_le (l : VertexMove FL) :
    r * b * ∑ c, alive lhat n o ⟨.vertex l, c⟩ ^ 2 ≤
      FL.lengthBound * moveCount lhat n o (.vertex l) ^ 2 := by
  by_cases hs : l.OutcomeShort o (moveCount lhat n o (.vertex l))
  · simp only [alive, aliveGiven, ite_eq_left hs]
    exact hs
  · obtain ⟨i₀⟩ := FL.nonempty_index l.kind
    calc r * b * ∑ c, alive lhat n o ⟨.vertex l, c⟩ ^ 2 ≤
        r * b * ∑ c, ((FL.law l.kind).labelLength + (FL.law l.kind).length i₀ c) ^ 2 *
          moveCount lhat n o (.vertex l) ^ 2 := by
          refine Nat.mul_le_mul_left _ (sum_le_sum fun c _ => ?_)
          have h1 : alive lhat n o ⟨.vertex l, c⟩ ≤ moveCount lhat n o (.vertex l) := by
            simp only [alive, aliveGiven, ite_eq_right hs]
            exact min_le_right _ _
          have h2 := Nat.one_le_pow 2 _ (Nat.lt_of_lt_of_le Nat.one_pos
            ((FL.labelLength_pos l.kind).trans (Nat.le_add_right _
              ((FL.law l.kind).length i₀ c))))
          calc _ ≤ moveCount lhat n o (.vertex l) ^ 2 := by gcongr
            _ ≤ _ := Nat.le_mul_of_pos_left _ h2
      _ = (r * b * ∑ c, ((FL.law l.kind).labelLength + (FL.law l.kind).length i₀ c) ^ 2) *
          moveCount lhat n o (.vertex l) ^ 2 := by
          rw [← sum_mul]
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ (FL.sum_length_sq_le l.kind i₀)

/-- An edge of the next level at a vertex of the chosen type carries at most the alive units of
its channel of the law move that is used at the vertex. -/
private theorem load_edge_vertex_le (hr : 0 < r) (hb : 0 < b) {j : Fin J} {i : Fin h}
    (hi : T.IsChosenType (edgeLoads (load lhat n o) j) i) {ω : T.V (j + 1) i} {d : FL.Kind}
    (hd : (⟨j, i, ω, d⟩ : VertexMove FL).IsPicked (load lhat n o)) (c : (FL.law d).Channel) :
    load lhat n o (.edge j.succ ((T.nr j.isLt i).symm (ω, FL.nearPair d c)).val) ≤
      alive lhat n o ⟨.vertex ⟨j, i, ω, d⟩, c⟩ := by
  have hrel : (∑ x, ∑ d', if x.target R ch d' = .edge j.succ ((T.nr j.isLt i).symm
      (ω, FL.nearPair d c)).val then relayAlive lhat n o x d' else 0) = 0 :=
    sum_eq_zero fun x _ => sum_eq_zero fun d' _ => ite_eq_right_iff.2 fun hx => by
      obtain ⟨e, rfl, rfl, he⟩ := Relay.of_target_eq_edge_succ hx
      have hne := ((T.nr j.isLt i).symm (ω, FL.nearPair d c)).property
      rw [← he, T.π_ty j.isLt] at hne
      exact Nat.eq_zero_of_le_zero ((relayAlive_middle_le j e 2 false).trans_eq
        (ite_eq_right fun h => hne (hi.unique h).symm))
  rw [load_eq_sum, initialLoad_eq_zero (by simp) (by simp only [Target.time, Fin.val_succ]; omega),
    zero_add, hrel, zero_add]
  refine (Fintype.sum_sigma (α := fun l : VertexMove FL => (FL.law l.kind).Channel)
    fun lc => if (Move.vertex lc.fst : Move R ch FL).target lc.snd = .edge j.succ
      ((T.nr j.isLt i).symm (ω, FL.nearPair d c)).val then alive lhat n o ⟨.vertex lc.fst, lc.snd⟩
      else 0).symm.trans_le
    ((sum_le_sum_of_ne_zero (t := {⟨⟨j, i, ω, d⟩, c⟩}) ?_).trans ?_)
  · rintro ⟨⟨j', i', ω', d'⟩, c'⟩ _ hne
    obtain ⟨htg, hal⟩ := ite_ne_right_iff.1 hne
    obtain ⟨h1, h2⟩ := Target.edge.inj htg
    obtain rfl : j = j' := (Fin.succ_injective _ h1).symm
    have hm : moveCount lhat n o (.vertex ⟨j, i', ω', d'⟩) ≠ 0 := fun h0 =>
      hal ((congrArg (aliveGiven o _) h0).trans (aliveGiven_zero hr hb _))
    obtain rfl : i = i' := hi.unique (by_contra fun h => hm (moveCount_vertex_eq_zero (.inl h)))
    have hpk : (⟨j, i, ω', d'⟩ : VertexMove FL).IsPicked (load lhat n o) :=
      by_contra fun h => hm (moveCount_vertex_eq_zero (.inr h))
    obtain ⟨rfl, h4⟩ := Prod.mk.inj ((T.nr j.isLt i).symm.injective (Subtype.ext (eq_of_heq h2)))
    obtain rfl : d' = d := VertexMove.kind_eq_of_isPicked hpk hd
    obtain rfl := (FL.nearPair d').injective h4
    exact mem_singleton_self _
  · rw [sum_singleton]
    split_ifs <;> simp

/-! ### One stage -/

/-- **The norms of the loads, one stage** ([AnthropicVPVNP2026], Theorem H.2, proof, "One stage",
p. 47): for every `ρ ≥ 0` with `1 + 8 C₁ ≤ ρ² h`, the norm of the loads of the edges of the level
`j + 1` is at most `ρ` times that of the level `j`, plus `√C₁ a₁ / b` for every chamber of the
level `j + 1`, where `C₁` and `a₁` are the contraction and the scale of the laws. -/
theorem norm_load_le (hr : 0 < r) (hb : 0 < b) (hh : 0 < h) (hbD : b ≤ 2 * D) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : 1 + 8 * FL.contraction ≤ ρ ^ 2 * h) (j : Fin J) :
    T.kap (edgeLoads (load lhat n o) (j + 1)) ≤ ρ * T.kap (edgeLoads (load lhat n o) j) +
      √FL.contraction * FL.scale / b * Fintype.card (T.X (j + 1)) := by
  set L := load lhat n o
  have hi := Tower.isChosenType_chosenType hh (edgeLoads L) j
  have hn : edgeLoads L j = fun e => L (.edge j.castSucc e) :=
    funext fun e => edgeLoads_of_lt L (by omega) e
  have hn' : edgeLoads L (j + 1) = fun e => L (.edge j.succ e) :=
    funext fun e => edgeLoads_of_lt L (by omega) e
  have hsel := hi.mul_sum_sq_le
  rw [hn] at hsel
  rw [hn, hn']
  choose _ d₀ _ using fun ω =>
    VertexMove.exists_fits (FL := FL) L j (T.chosenType hh (edgeLoads L) j) ω
  refine Tower.kap_le_of_stage j.isLt hr hb hbD FL.contraction_nonneg (Nat.cast_nonneg _) hρ hρ1
    hsel (fun e' he' => load_edge_succ_le hr hb hi he')
    (fun ω => (⟨j, _, ω, d₀ ω⟩ : VertexMove FL).minUnits L) (fun ω => ?_)
    fun ω => VertexMove.scale_mul_minUnits_le L _ fun q => load_segment_le j _ ω q
  obtain ⟨d, hd⟩ := VertexMove.exists_isPicked L (⟨j, _, ω, d₀ ω⟩ : VertexMove FL)
  have h1 : r * b * ∑ c, L (.edge j.succ ((T.nr j.isLt _).symm (ω, FL.nearPair d c)).val) ^ 2 ≤
      FL.lengthBound * (⟨j, _, ω, d₀ ω⟩ : VertexMove FL).minUnits L ^ 2 := calc
    _ ≤ r * b * ∑ c, alive lhat n o ⟨.vertex ⟨j, _, ω, d⟩, c⟩ ^ 2 :=
        Nat.mul_le_mul_left _ (sum_le_sum fun c _ =>
          Nat.pow_le_pow_left (load_edge_vertex_le hr hb hi hd c) 2)
    _ ≤ FL.lengthBound * moveCount lhat n o (.vertex ⟨j, _, ω, d⟩) ^ 2 := sum_alive_sq_le _
    _ ≤ _ := by
        gcongr
        exact moveCount_vertex_le _
  rw [(FL.nearPair d).sum_comp
    (fun ν => L (.edge j.succ ((T.nr j.isLt _).symm (ω, ν)).val) ^ 2)] at h1
  have h2 := mul_le_mul_of_nonneg_right FL.lengthBound_le
    (sq_nonneg ((⟨j, _, ω, d₀ ω⟩ : VertexMove FL).minUnits L : ℝ))
  cast_linarith

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Bounds for all stages -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {lhat : ℕ}
  {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ} {ρ : ℝ}

/-- The conditions on the tower, the laws and the rate `ρ` under which every stage multiplies the
norm of the loads by at most `ρ` (`norm_load_le`), up to a term that the factor `ρ D ≥ 2`
absorbs. -/
structure StageRate (FL : VertexLaws F T) (ρ : ℝ) : Prop where
  /-- There are edges of every type at the chambers. -/
  r_pos : 0 < r
  /-- There are places at the vertices. -/
  b_pos : 0 < b
  /-- There are types. -/
  h_pos : 0 < h
  /-- The places at a vertex are at most twice the ratio of the numbers of chambers. -/
  b_le : b ≤ 2 * D
  /-- The rate is positive. -/
  ρ_pos : 0 < ρ
  /-- The condition of `norm_load_le` on the contraction of the laws and the number of types. -/
  one_add_le : 1 + 8 * FL.contraction ≤ ρ ^ 2 * h
  /-- The rate absorbs the error terms of the stages. -/
  two_le : 2 ≤ ρ * D

variable (T) in
/-- The bound for the loads of the edges after the start (`load_start_le`). -/
@[expose] def startBound (Uu A lhat : ℕ) : ℕ := Uu * (lhat / Fintype.card (T.X 0) + 2 * A)

variable (FL) in
/-- The bound for the norms of the loads: the norm at the level `j` is at most `ρ ^ j` times it.
-/
@[expose] noncomputable def normBound (Uu A lhat : ℕ) : ℝ :=
  √h * (r * Fintype.card (T.X 0) / 2) * startBound T Uu A lhat +
    √FL.contraction * FL.scale / b * Fintype.card (T.X 0)

/-- The bound for the norms is nonnegative. -/
theorem normBound_nonneg : 0 ≤ normBound FL Uu A lhat := by
  have := Real.sqrt_nonneg FL.contraction
  unfold normBound
  positivity

/-- The norm of the loads after the start. -/
private theorem kap_zero_le : T.kap (edgeLoads (load lhat n o) 0) ≤
    √h * (r * Fintype.card (T.X 0) / 2) * startBound T Uu A lhat := by
  have h1 (e : T.Ed 0) : edgeLoads (load lhat n o) 0 e ≤ startBound T Uu A lhat :=
    edgeLoads_of_lt (load lhat n o) (Nat.succ_pos J) e ▸ load_start_le e
  have h2 : (2 * Fintype.card (T.Ed 0) : ℝ) = h * (r * Fintype.card (T.X 0)) := by
    exact_mod_cast T.two_mul_card_Ed (Nat.zero_le J)
  refine (pow_le_pow_iff_left₀ (Tower.kap_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [Tower.kap_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc (r : ℝ) * Fintype.card (T.X 0) / 2 * ∑ e, (edgeLoads (load lhat n o) 0 e : ℝ) ^ 2 ≤
      r * Fintype.card (T.X 0) / 2 * ∑ _e : T.Ed 0, (startBound T Uu A lhat : ℝ) ^ 2 := by
        gcongr with e
        exact h1 e
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        linear_combination (r * Fintype.card (T.X 0) * (startBound T Uu A lhat : ℝ) ^ 2 / 4) * h2

/-- The norms of the loads with the error terms, by induction on the stage. -/
private theorem kap_add_le (hρ : StageRate FL ρ) {j : ℕ} (hj : j ≤ J) :
    T.kap (edgeLoads (load lhat n o) j) +
      √FL.contraction * FL.scale / b * Fintype.card (T.X j) ≤ ρ ^ j * normBound FL Uu A lhat := by
  induction j with
  | zero => simpa only [pow_zero, one_mul, normBound] using add_le_add_left kap_zero_le _
  | succ j ih =>
    have h1 := norm_load_le (lhat := lhat) (n := n) (o := o) hρ.r_pos hρ.b_pos hρ.h_pos hρ.b_le
      hρ.ρ_pos.le hρ.one_add_le ⟨j, by omega⟩
    have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hρ.ρ_pos.le
    have hX : (Fintype.card (T.X j) : ℝ) = D * Fintype.card (T.X (j + 1)) := by
      exact_mod_cast T.card_X j (by omega)
    have h3 := mul_le_mul_of_nonneg_right hρ.two_le
      (by positivity : 0 ≤ √FL.contraction * FL.scale / b * Fintype.card (T.X (j + 1)))
    rw [hX] at h2
    rw [pow_succ]; linarith

/-- The norm of the loads of the level `j` is at most `ρ ^ j` times the bound for the norms. -/
theorem kap_edgeLoads_le (hρ : StageRate FL ρ) {j : ℕ} (hj : j ≤ J) :
    T.kap (edgeLoads (load lhat n o) j) ≤ ρ ^ j * normBound FL Uu A lhat := by
  have := Real.sqrt_nonneg FL.contraction
  have : 0 ≤ √FL.contraction * FL.scale / b * Fintype.card (T.X j) := by positivity
  linarith [kap_add_le (lhat := lhat) (n := n) (o := o) (Uu := Uu) hρ hj]

variable (FL) in
/-- The bound for the units between a chamber and its parent. -/
@[expose] noncomputable def edgeBound (Uu A lhat : ℕ) (ρ : ℝ) : ℝ :=
  √(2 * h / Fintype.card (T.X 0)) * max 1 (√D * ρ) ^ J * normBound FL Uu A lhat

/-- **The units between a chamber and its parent** ([AnthropicVPVNP2026], Theorem H.2, proof,
"Bounds", p. 47): the loads of the edges at a chamber of a level `j ≤ J` add up to at most
`edgeBound`. -/
theorem incidentSum_le_edgeBound (hρ : StageRate FL ρ) {j : ℕ} (hj : j ≤ J) (c : T.X j) :
    (T.incidentSum (edgeLoads (load lhat n o) j) c : ℝ) ≤ edgeBound FL Uu A lhat ρ := by
  have hXj : (0 : ℝ) < Fintype.card (T.X j) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
  have hX : (Fintype.card (T.X 0) : ℝ) = D ^ j * Fintype.card (T.X j) := by
    exact_mod_cast T.card_X_zero hj
  have hD : (0 : ℝ) < D := Nat.cast_pos.2 (by linarith [hρ.b_pos, hρ.b_le])
  have hk := normBound_nonneg (FL := FL) (Uu := Uu) (A := A) (lhat := lhat)
  have e1 : √(2 * h / Fintype.card (T.X j)) = √(2 * h / Fintype.card (T.X 0)) * √D ^ j := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √(2 * h / Fintype.card (T.X 0)) * √D ^ j), mul_pow,
      Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j, pow_mul, Real.sq_sqrt hD.le, hX]
    congr 1
    field_simp
  refine (Tower.incidentSum_le hj _ c).trans ?_
  rw [e1, edgeBound]
  calc √(2 * h / Fintype.card (T.X 0)) * √D ^ j * T.kap (edgeLoads (load lhat n o) j) ≤
      √(2 * h / Fintype.card (T.X 0)) * √D ^ j * (ρ ^ j * normBound FL Uu A lhat) := by
        gcongr
        exact kap_edgeLoads_le hρ hj
    _ = √(2 * h / Fintype.card (T.X 0)) * (√D * ρ) ^ j * normBound FL Uu A lhat := by ring
    _ ≤ _ := by
        gcongr
        calc (√D * ρ) ^ j ≤ max 1 (√D * ρ) ^ j :=
              pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hρ.ρ_pos.le) (le_max_right _ _) j
          _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hj

/-- The units between the chambers of a level `j ≤ J` and their parents. -/
theorem sum_incidentSum_edgeLoads_le (hρ : StageRate FL ρ) {j : ℕ} (hj : j ≤ J) :
    ((∑ c, T.incidentSum (edgeLoads (load lhat n o) j) c : ℕ) : ℝ) ≤
      2 * √h * ρ ^ j * normBound FL Uu A lhat := by
  refine (Tower.sum_incidentSum_le hj _).trans ?_
  have := kap_edgeLoads_le (lhat := lhat) (n := n) (o := o) (Uu := Uu) hρ hj
  calc 2 * (√h * T.kap (edgeLoads (load lhat n o) j)) ≤
      2 * (√h * (ρ ^ j * normBound FL Uu A lhat)) := by gcongr
    _ = _ := by ring

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## The tower plan obeys the rules -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' U0 U1 : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {Pl : Placement T ch A'}
  {lhat : ℕ}

/-- Relays that are used are determined by their inputs. -/
private theorem Relay.eq_of_input_eq {L : Target T m A → ℕ} {x x' : Relay T m A}
    (hx : x.Occurs R ch) (hx' : x'.Occurs R ch) (ha : x.Active L) (ha' : x'.Active L)
    (he : x.input = x'.input) : x = x' := by
  rcases x with ⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e <;>
    rcases x' with ⟨a', c', γ', s'⟩ | ⟨j', i', e'⟩ | ⟨j', e', s'⟩ | e' <;>
    simp only [Relay.input] at he <;> (try split_ifs at he) <;>
    grind [Relay.Active, Relay.Occurs, Tower.IsChosenType, IsLeast.unique, Fin.castSucc_inj,
      Fin.castSucc_ne_last]

private theorem slotRank_inj {d : FL.Kind} {e e' : (FL.law d).Slot}
    (hp : FL.slotPair d e = FL.slotPair d e') (hs : FL.slotRank d e = FL.slotRank d e') :
    e = e' :=
  rk_inj (fun _ _ hab => (Fintype.equivFin (FL.law d).Slot).injective (Fin.ext hab))
    (mem_univ _) (mem_univ _) hp hs

section Plan

variable {n : Fin A → Fin A → Fin (U0 + 1)} {o o' : (moves R FL Pl).Channel → Fin U1}

private theorem time_slotInput_le (z : MoveSlot R ch FL) :
    (slotInput R FL z).time ≤ z.1.time := by
  rcases z with ⟨⟨x, _⟩ | _, _⟩
  exacts [x.time_input_le, le_rfl]

/-- A unit is given at one slot at most. -/
private theorem givenUnits_unique {z z' : MoveSlot R ch FL} {u : PlanUnit R FL Pl U0 U1}
    (hu : u ∈ givenUnits R FL Pl lhat n o z) (hu' : u ∈ givenUnits R FL Pl lhat n o z') :
    z = z' := by
  rcases z with ⟨⟨x, hx⟩ | ⟨j, i, ω, d⟩, e⟩ <;> rcases z' with ⟨⟨x', hx'⟩ | ⟨j', i', ω', d'⟩, e'⟩
  · obtain ⟨h1, -, h2⟩ := mem_givenUnits_relay.1 hu
    obtain ⟨h1', -, h2'⟩ := mem_givenUnits_relay.1 hu'
    cases Relay.eq_of_input_eq hx hx' h1 h1' (h2.symm.trans h2')
    rfl
  · exact absurd ((mem_givenUnits_relay.1 hu).2.2.symm.trans (mem_givenUnits_vertex.1 hu').2.2.1)
      Relay.input_ne_segment
  · exact absurd ((mem_givenUnits_relay.1 hu').2.2.symm.trans (mem_givenUnits_vertex.1 hu).2.2.1)
      Relay.input_ne_segment
  · obtain ⟨h1, -, h2, h3, h4⟩ := mem_givenUnits_vertex.1 hu
    obtain ⟨h1', -, h2', h3', h4'⟩ := mem_givenUnits_vertex.1 hu'
    obtain ⟨rfl, rfl, hω, hq⟩ := Target.segment.inj (h2.symm.trans h2')
    cases hω
    cases VertexMove.kind_eq_of_isPicked (l := ⟨j, i, ω, d⟩) h1 h1'
    cases slotRank_inj hq ((Nat.div_eq_of_lt_le h3 h4).symm.trans (Nat.div_eq_of_lt_le h3' h4'))
    rfl

/-- The holders of a unit are the parties of the nodes of its target. -/
private theorem holder_eq {u : PlanUnit R FL Pl U0 U1} (hd : unitTarget R FL Pl u ≠ .done) :
    s(UnitId.holder (moves R FL Pl).channelParty u false,
      UnitId.holder (moves R FL Pl).channelParty u true) =
      ((unitTarget R FL Pl u).holders R ch).map Pl.party := by
  cases u with
  | init a c k =>
    rw [unitTarget, holders_initialTarget hd, initialHolders, Sym2.map_mk]
    simp only [Pl.party_base]
    rfl
  | new ν k =>
    rw [unitTarget, holders_target _ hd]
    rfl

/-- The parties at the ends of a slot are the parties of the nodes of its input. -/
private theorem slotParty_eq (z : (moves R FL Pl).Slot) :
    s((moves R FL Pl).slotParty z false, (moves R FL Pl).slotParty z true) =
      ((slotInput R FL (moveSlotEquiv R FL Pl z)).holders R ch).map Pl.party := by
  rw [slotParty_moves, slotParty_moves]
  rcases moveSlotEquiv R FL Pl z with ⟨⟨x, _⟩ | _, _⟩
  · have h1 : x.input.holders R ch = s(x.party R ch .source, x.party R ch .sink) := by
      rcases x with _ | _ | ⟨_, _, s⟩ | _
      · rfl
      · rfl
      · simp only [Relay.input]
        split_ifs with hs
        · subst hs
          rfl
        · rfl
      · rfl
    rw [slotInput, h1]
    rfl
  · rfl

section Causal

variable {t : ℕ}

private theorem outcomeOf_congr {p : Move R ch FL → Prop}
    (ho : ∀ ν : (moves R FL Pl).Channel, p (moveOrder R ch FL ν.1) → o ν = o' ν)
    (ν : MoveChannel R ch FL) (hν : p ν.1) : outcomeOf R FL Pl o ν = outcomeOf R FL Pl o' ν :=
  congrArg Fin.val (ho _ (by rwa [← fst_moveChannelEquiv (Pl := Pl), Equiv.apply_symm_apply]))

private theorem isAlive_congr (hr : 0 < r) (hb : 0 < b)
    (hag : ∀ ν : MoveChannel R ch FL, ν.1.time < t →
      outcomeOf R FL Pl o ν = outcomeOf R FL Pl o' ν)
    {u : PlanUnit R FL Pl U0 U1} (hu : (unitTarget R FL Pl u).time ≤ t) :
    IsAlive R FL Pl lhat n o u ↔ IsAlive R FL Pl lhat n o' u := by
  cases u with
  | init a c k => exact Iff.rfl
  | new ν k =>
    have h1 : (moveChannelEquiv R FL Pl ν).1.time < t :=
      ((moveChannelEquiv R FL Pl ν).1.time_lt_time_target _).trans_le hu
    simp only [IsAlive, alive, moveCount_congr hr hb fun ν' hν' => hag ν' (hν'.trans h1),
      aliveGiven_congr fun ν' hν' => hag ν' (hν' ▸ h1)]

private theorem givenUnits_congr (hr : 0 < r) (hb : 0 < b) (z : MoveSlot R ch FL)
    (hag : ∀ ν : MoveChannel R ch FL, ν.1.time < z.1.time →
      outcomeOf R FL Pl o ν = outcomeOf R FL Pl o' ν) :
    (givenUnits R FL Pl lhat n o z : Finset (PlanUnit R FL Pl U0 U1)) =
      givenUnits R FL Pl lhat n o' z := by
  have hal (v : PlanUnit R FL Pl U0 U1) (hv : unitTarget R FL Pl v = slotInput R FL z) :
      IsAlive R FL Pl lhat n o v ↔ IsAlive R FL Pl lhat n o' v :=
    isAlive_congr hr hb hag (hv ▸ time_slotInput_le z)
  ext u
  rcases z with ⟨⟨x, hx⟩ | l, e⟩
  · refine mem_givenUnits_relay.trans (Iff.trans ?_ mem_givenUnits_relay.symm)
    rw [Relay.active_congr fun τ hτ => load_congr hr hb hτ hag]
    exact and_congr_right fun _ => and_congr_left fun hu => hal u hu
  · have hrk (v : PlanUnit R FL Pl U0 U1)
        (hv : unitTarget R FL Pl v = slotInput R FL ⟨.vertex l, e⟩) :
        unitRank R FL Pl lhat n o v = unitRank R FL Pl lhat n o' v :=
      rk_congr fun w hw => by simpa using hal w (hw.trans hv)
    refine mem_givenUnits_vertex.trans (Iff.trans ?_ mem_givenUnits_vertex.symm)
    rw [VertexMove.isPicked_congr fun q => load_congr hr hb le_rfl hag, moveCount_congr hr hb hag]
    exact and_congr_right fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨(hal u h2).1 h1, h2, hrk u h2 ▸ h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨(hal u h2).2 h1, h2, (hrk u h2).symm ▸ h3⟩⟩

end Causal

/-- Units that are given are current. -/
private theorem givenUnits_subset_cur {z : (moves R FL Pl).Slot} {u : PlanUnit R FL Pl U0 U1}
    (hu : u ∈ givenUnits R FL Pl lhat n o (moveSlotEquiv R FL Pl z)) :
    u ∈ (towerPlan R FL Pl lhat U0 U1).cur n o z.1 := by
  obtain ⟨h1, h2⟩ := isAlive_of_mem_givenUnits hu
  refine Plan.mem_cur.2 ⟨?_, fun z' hz' hu' =>
    lt_irrefl _ ((moveSlotEquiv R FL Pl).injective (givenUnits_unique hu hu') ▸ hz')⟩
  cases u with
  | init a c k => exact Plan.init_mem_seenAt.2 h1.2
  | new ν k =>
    refine Plan.new_mem_seenAt.2 ⟨lt_of_time_moveOrder_lt
      (((moveChannelEquiv R FL Pl ν).1.time_lt_time_target _).trans_le
        (h2 ▸ time_slotInput_le _)), Fin.le_def.2 ?_⟩
    have hle : (k : ℕ) < alive lhat (initialCounts n) (outcomeOf R FL Pl o)
        (moveChannelEquiv R FL Pl ν) := h1
    simpa [outcomeOf] using (hle.trans_le (aliveGiven_le _ _)).le

/-- **The tower plan obeys the rules.** The bound `cap` for the numbers of units of the moves is
a hypothesis. -/
theorem towerPlan_ok (hr : 0 < r) (hb : 0 < b) {cap : ℕ}
    (hcap : ∀ (n : Fin A → Fin A → Fin (U0 + 1)) (o : (moves R FL Pl).Channel → Fin U1) mv,
      moveCount lhat (initialCounts n) (outcomeOf R FL Pl o) mv ≤ cap) :
    (towerPlan R FL Pl lhat U0 U1).Ok cap where
  given_congr n o o' z ho := givenUnits_congr hr hb _ (outcomeOf_congr
    (p := (·.time < (moveOrder R ch FL z.1).time)) fun ν hν => ho ν (lt_of_time_moveOrder_lt hν))
  count_congr n o o' x ho := moveCount_congr hr hb (outcomeOf_congr
    (p := (·.time < (moveOrder R ch FL x).time)) fun ν hν => ho ν (lt_of_time_moveOrder_lt hν))
  good_congr n o o' x ho := goodOutcome_congr hr hb
    (outcomeOf_congr (p := (·.time < (moveOrder R ch FL x).time)) fun ν hν =>
      ho ν (lt_of_time_moveOrder_lt hν).le)
    (outcomeOf_congr (p := (· = moveOrder R ch FL x)) fun ν hν =>
      ho ν ((moveOrder R ch FL).injective hν).le)
  given_subset n o z u hu := givenUnits_subset_cur hu
  holder_given n o z u hu := by
    have h2 := (isAlive_of_mem_givenUnits hu).2
    have hne : slotInput R FL (moveSlotEquiv R FL Pl z) ≠ .done := by
      rcases moveSlotEquiv R FL Pl z with ⟨⟨_, _⟩ | _, _⟩ <;> simp [slotInput]
    have h3 := holder_eq (u := u) (h2 ▸ hne)
    rw [h2, ← slotParty_eq] at h3
    rcases Sym2.eq_iff.1 h3 with h | h
    · exact ⟨false, by rintro (_ | _) <;> simp [h]⟩
    · exact ⟨true, by rintro (_ | _) <;> simp [h]⟩
  given_disjoint n o x e e' hee := disjoint_left.2 fun u hu hu' => hee (by
    simpa using (moveSlotEquiv R FL Pl).injective (givenUnits_unique hu hu'))
  card_given_le n o z := card_givenUnits_le _
  count_le n o x := hcap n o _

end Plan

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end

/-! ## Capacity of the moves and units of the tree -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.TowerPlan

open Finset Cslib.CoveringTower Cut

variable {F : Type*} [CommSemiring F] {h b D J r m Uu A A' U0 U1 : ℕ} {T : Tower h b D J r}
  {R : Routes T m Uu} {ch : Fin A ↪ T.X 0} {FL : VertexLaws F T} {Pl : Placement T ch A'}
  {lhat : ℕ} {n : Fin A → Fin A → ℕ} {o : MoveChannel R ch FL → ℕ} {ρ : ℝ}

variable (FL) in
/-- The bound for the number of units of a move. -/
@[expose] noncomputable def moveCap (U0 Uu A lhat : ℕ) : ℕ :=
  U0 + 2 + ⌈3 * (b : ℝ) * normBound FL Uu A lhat⌉₊

private theorem kap_le_normBound (hρ : StageRate FL ρ) (hρ1 : ρ ≤ 1) {j : ℕ} (hj : j ≤ J) :
    T.kap (edgeLoads (load lhat n o) j) ≤ normBound FL Uu A lhat :=
  (kap_edgeLoads_le hρ hj).trans
    (mul_le_of_le_one_left normBound_nonneg (pow_le_one₀ hρ.ρ_pos.le hρ1))

/-- An edge carries at most twice the bound for the norms. -/
private theorem load_edge_le (hρ : StageRate FL ρ) (hρ1 : ρ ≤ 1) (j : Fin (J + 1))
    (e : T.Ed j) : (load lhat n o (.edge j e) : ℝ) ≤ 2 * normBound FL Uu A lhat := by
  have hk := kap_le_normBound (lhat := lhat) (n := n) (o := o) (Uu := Uu) (A := A) hρ hρ1
    (Nat.le_of_lt_succ j.isLt)
  have hrX : (1 : ℝ) ≤ r * Fintype.card (T.X j) := by
    exact_mod_cast Nat.mul_pos hρ.r_pos (Fintype.card_pos_iff.2 ⟨T.e0 e⟩)
  have h1 : (load lhat n o (.edge j e) : ℝ) ^ 2 ≤
      ∑ e', (edgeLoads (load lhat n o) j e' : ℝ) ^ 2 := by
    rw [← edgeLoads_of_lt (load lhat n o) j.isLt e]
    exact single_le_sum (f := fun e' => (edgeLoads (load lhat n o) j e' : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ e)
  have h3 := sum_nonneg fun e' (_ : e' ∈ univ) => sq_nonneg (edgeLoads (load lhat n o) j e' : ℝ)
  have hk0 := normBound_nonneg (FL := FL) (Uu := Uu) (A := A) (lhat := lhat)
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 ?_
  nlinarith [Tower.kap_sq (edgeLoads (load lhat n o) j), pow_le_pow_left₀ (Tower.kap_nonneg _) hk 2,
    mul_le_mul_of_nonneg_right hrX h3]

/-- The number of units at a vertex is at most `3 b` times the bound for the norms, plus one. -/
private theorem minUnits_le (hρ : StageRate FL ρ) (hρ1 : ρ ≤ 1) (l : VertexMove FL) :
    (l.minUnits (load lhat n o) : ℝ) ≤ 3 * b * normBound FL Uu A lhat + 1 := by
  obtain ⟨j, i, ω, d⟩ := l
  set nf : T.Ed j → ℕ := fun e => load lhat n o (.edge j.castSucc e)
  have hk : T.kap nf ≤ normBound FL Uu A lhat :=
    (show nf = edgeLoads (load lhat n o) j from
      funext fun e => (edgeLoads_of_lt (load lhat n o) (Nat.lt_succ_of_lt j.isLt) e).symm) ▸
        kap_le_normBound hρ hρ1 j.isLt.le
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast hρ.b_pos
  have ha : (1 : ℝ) ≤ FL.scale := by exact_mod_cast FL.scale_pos
  have hX : (1 : ℝ) ≤ Fintype.card (T.X (j + 1)) := by
    rw [← T.card_V (Nat.succ_le_of_lt j.isLt) i]
    exact_mod_cast Nat.mul_pos (Fintype.card_pos_iff.2 ⟨ω⟩) hρ.b_pos
  have h1 : (FL.scale : ℝ) * (⟨j, i, ω, d⟩ : VertexMove FL).minUnits (load lhat n o) ≤
      √(T.NN2 (T.nEnd i nf ω)) + FL.scale :=
    VertexMove.scale_mul_minUnits_le _ _ fun q => load_segment_le j i ω q
  have h3 : √(T.NN2 (T.nEnd i nf ω)) ^ 2 ≤ ∑ ω', √(T.NN2 (T.nEnd i nf ω')) ^ 2 :=
    single_le_sum (f := fun ω' => √(T.NN2 (T.nEnd i nf ω')) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ ω)
  have h4 : (r : ℝ) * Fintype.card (T.X j) / 2 * ∑ e ∈ univ.filter (T.ty · = i), (nf e : ℝ) ^ 2 ≤
      T.kap nf ^ 2 :=
    Tower.kap_sq nf ▸ mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (by positivity)
  have h5 : √(T.NN2 (T.nEnd i nf ω)) ^ 2 ≤ 8 * b * T.kap nf ^ 2 := by
    have h6 := (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤
      Fintype.card (T.X (j + 1)) / b)).trans
        ((T.end_norm j.isLt hρ.b_pos hρ.b_le (i := i) (n := nf)).trans
          (mul_le_mul_of_nonneg_left h4 (by norm_num)))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h6
    nlinarith [sq_nonneg (√(T.NN2 (T.nEnd i nf ω)))]
  have hk0 := Tower.kap_nonneg nf
  have h7 : √(T.NN2 (T.nEnd i nf ω)) ≤ 3 * b * T.kap nf :=
    (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 (by nlinarith)
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < FL.scale)
  have hk0' := normBound_nonneg (FL := FL) (Uu := Uu) (A := A) (lhat := lhat)
  nlinarith [mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 3 * b),
    mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 3 * b * normBound FL Uu A lhat)]

/-- Every move uses at most `moveCap` units, if no two base parties share more than `U0` initial
units. -/
private theorem moveCount_le_moveCap (hρ : StageRate FL ρ) (hρ1 : ρ ≤ 1)
    (hn : ∀ a c, n a c ≤ U0) (mv : Move R ch FL) :
    moveCount lhat n o mv ≤ moveCap FL U0 Uu A lhat := by
  have hk := normBound_nonneg (FL := FL) (Uu := Uu) (A := A) (lhat := lhat)
  have hceil := Nat.le_ceil (3 * (b : ℝ) * normBound FL Uu A lhat)
  have hedge (j : Fin (J + 1)) (e : T.Ed j) :
      load lhat n o (.edge j e) ≤ ⌈3 * (b : ℝ) * normBound FL Uu A lhat⌉₊ := by
    have := load_edge_le (lhat := lhat) (n := n) (o := o) (Uu := Uu) (A := A) hρ hρ1 j e
    exact_mod_cast this.trans ((by cast_nlinarith [hρ.b_pos] : 2 * normBound FL Uu A lhat ≤
      3 * b * normBound FL Uu A lhat).trans hceil)
  unfold moveCap
  rcases mv with ⟨⟨a, c, γ, s⟩ | ⟨j, i, e⟩ | ⟨j, e, s⟩ | e, hx⟩ | l
  · have := (Nat.div_le_self (n a c) (Fintype.card (T.X 0))).trans (hn a c)
    linarith [moveCount_start_le (lhat := lhat) (n := n) (o := o) hx,
      batchSize_le (ch := ch) (lhat := lhat) (n := n) a c γ]
  · exact ((moveCount_relay_le _ hx).trans (hedge j.castSucc e)).trans (Nat.le_add_left _ _)
  · have := (moveCount_middle_le (lhat := lhat) (n := n) (o := o) hx).trans
      (by split_ifs; exacts [hedge j.castSucc e, Nat.zero_le _])
    omega
  · exact ((moveCount_relay_le _ hx).trans (hedge (Fin.last J) e)).trans (Nat.le_add_left _ _)
  · refine (moveCount_vertex_le l).trans (Nat.cast_le (α := ℝ) |>.1 ?_)
    cast_linarith [minUnits_le (lhat := lhat) (n := n) (o := o) (Uu := Uu) (A := A) hρ hρ1 l]

/-- **The tower plan obeys the rules** ([AnthropicVPVNP2026], proof of Theorem H.2, pp. 46–48),
with the bound `moveCap` for the numbers of units of its moves; the rate `ρ ≤ 1` bounds the norms
of the loads at all stages by `normBound`. -/
theorem towerPlan_ok_moveCap (hρ : StageRate FL ρ) (hρ1 : ρ ≤ 1) :
    (towerPlan R FL Pl lhat U0 U1).Ok (moveCap FL U0 Uu A lhat) :=
  towerPlan_ok hρ.r_pos hρ.b_pos fun n _ mv =>
    moveCount_le_moveCap hρ hρ1 (fun a c => Nat.le_of_lt_succ (n a c).isLt) mv

/-! ### The units of the tree -/

variable (FL) in
/-- The bound for all units between nodes and their parents. -/
@[expose] noncomputable def treeUnitBound (Uu A lhat : ℕ) (ρ : ℝ) : ℕ :=
  ⌈2 * √h * normBound FL Uu A lhat / (1 - ρ)⌉₊

/-- **All units of the tree** ([AnthropicVPVNP2026], Theorem H.2(b), p. 46, and its proof,
"Bounds", p. 47): the units between the chambers and their parents add up to at most
`treeUnitBound`. -/
theorem sum_parentUnits_le (hρ : StageRate FL ρ) (hρ1 : ρ < 1) :
    ∑ j ∈ range (J + 1), ∑ c, T.parentUnits (edgeLoads (load lhat n o)) j c ≤
      treeUnitBound FL Uu A lhat ρ := by
  have hk := normBound_nonneg (FL := FL) (Uu := Uu) (A := A) (lhat := lhat)
  refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
  rw [Nat.cast_sum]
  calc ∑ j ∈ range (J + 1), ((∑ c, T.parentUnits (edgeLoads (load lhat n o)) j c : ℕ) : ℝ) ≤
      ∑ j ∈ range (J + 1), 2 * √h * normBound FL Uu A lhat * ρ ^ j :=
        sum_le_sum fun j hj => (sum_incidentSum_edgeLoads_le hρ
          (Nat.le_of_lt_succ (mem_range.1 hj))).trans_eq (by ring)
    _ ≤ 2 * √h * normBound FL Uu A lhat * (ρ ^ 0 / (1 - ρ)) := by
        rw [← mul_sum, range_eq_Ico]
        gcongr
        exact geom_sum_Ico_le_of_lt_one hρ.ρ_pos.le hρ1
    _ = _ := by rw [pow_zero, mul_one_div]

variable (FL) in
/-- The bound for the units between a node and its parent, as a natural number. -/
@[expose] noncomputable def edgeUnitBound (Uu A lhat : ℕ) (ρ : ℝ) : ℕ :=
  ⌊edgeBound FL Uu A lhat ρ⌋₊

/-- **The units between a chamber and its parent** ([AnthropicVPVNP2026], Theorem H.2(b), p. 46,
and its proof, "Bounds", p. 47). -/
theorem parentUnits_le (hρ : StageRate FL ρ) {j : ℕ} (hj : j ≤ J) (c : T.X j) :
    T.parentUnits (edgeLoads (load lhat n o)) j c ≤ edgeUnitBound FL Uu A lhat ρ :=
  Nat.le_floor (incidentSum_le_edgeBound hρ hj c)

/-- **The gain of the tower** ([AnthropicVPVNP2026], Theorem H.2, proof, "Bounds", p. 47): if
`ρ ^ q D ^ p ≤ 1` with `2 p ≤ q`, the bound for the units between a node and its parent is at
most `(2 h) * normBound / |X 0| ^ (p / q)`, in the form of `q`-th powers. -/
theorem edgeUnitBound_pow_le (hD : 0 < D) (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hX : 0 < Fintype.card (T.X J)) {p q : ℕ} (hpq : 2 * p ≤ q) (hgain : ρ ^ q * (D : ℝ) ^ p ≤ 1) :
    (edgeUnitBound FL Uu A lhat ρ : ℝ) ^ q * (Fintype.card (T.X 0) : ℝ) ^ p ≤
      (2 * (h : ℝ)) ^ q * normBound FL Uu A lhat ^ q := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h2h : (1 : ℝ) ≤ 2 * h := by exact_mod_cast (by omega : 1 ≤ 2 * h)
  have hk := normBound_nonneg (FL := FL) (Uu := Uu) (A := A) (lhat := lhat)
  have hDJ : (D : ℝ) ^ J ≤ Fintype.card (T.X 0) := by exact_mod_cast Tower.pow_le_card_X_zero hX
  set x : ℝ := (Fintype.card (T.X 0) : ℝ)
  have hx : 0 < x := (one_le_pow₀ hD1).trans_lt' one_pos |>.trans_le hDJ
  set M := max 1 (√D * ρ) with hMdef
  have hM : (M ^ 2) ^ q ≤ (D : ℝ) ^ (q - 2 * p) := by
    rcases le_total (√D * ρ) 1 with hle | hle
    · simpa only [hMdef, max_eq_left hle, one_pow] using one_le_pow₀ hD1
    · rw [hMdef, max_eq_right hle, mul_pow, Real.sq_sqrt (zero_le_one.trans hD1)]
      calc ((D : ℝ) * ρ ^ 2) ^ q = (D : ℝ) ^ (q - 2 * p) * (ρ ^ q * (D : ℝ) ^ p) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]
            nth_rewrite 1 [← Nat.sub_add_cancel hpq]
            ring
        _ ≤ (D : ℝ) ^ (q - 2 * p) * 1 := by
          gcongr
          exact pow_le_one₀ (by positivity) hgain
        _ = _ := mul_one _
  have hb : 0 ≤ edgeBound FL Uu A lhat ρ := by unfold edgeBound; positivity
  have key : (edgeBound FL Uu A lhat ρ ^ q * x ^ p) ^ 2 ≤
      ((2 * (h : ℝ)) ^ q * normBound FL Uu A lhat ^ q) ^ 2 := by
    have haq : (2 * h / x) ^ q = (√(2 * h / x) ^ 2) ^ q := by rw [Real.sq_sqrt (by positivity)]
    have hxq : x ^ (q - 2 * p) * (x ^ p) ^ 2 = x ^ q := by
      rw [← pow_mul, ← pow_add, mul_comm p 2, Nat.sub_add_cancel hpq]
    calc (edgeBound FL Uu A lhat ρ ^ q * x ^ p) ^ 2 =
        (2 * h / x) ^ q * ((M ^ 2) ^ q) ^ J * (normBound FL Uu A lhat ^ q) ^ 2 * (x ^ p) ^ 2 := by
          rw [edgeBound, ← hMdef, haq]
          ring
      _ ≤ (2 * h / x) ^ q * ((D : ℝ) ^ J) ^ (q - 2 * p) * (normBound FL Uu A lhat ^ q) ^ 2 *
          (x ^ p) ^ 2 := by
          gcongr
          exact (pow_le_pow_left₀ (by positivity) hM J).trans_eq (by rw [← pow_mul, ← pow_mul,
            mul_comm])
      _ ≤ (2 * h / x) ^ q * x ^ (q - 2 * p) * (normBound FL Uu A lhat ^ q) ^ 2 * (x ^ p) ^ 2 := by
          gcongr
      _ = (2 * (h : ℝ)) ^ q * (normBound FL Uu A lhat ^ q) ^ 2 := by
          rw [mul_right_comm _ _ ((x ^ p) ^ 2), mul_assoc _ (x ^ (q - 2 * p)), hxq, div_pow,
            div_mul_cancel₀ _ (by positivity)]
      _ ≤ ((2 * (h : ℝ)) ^ q) ^ 2 * (normBound FL Uu A lhat ^ q) ^ 2 := by
          gcongr
          exact le_self_pow₀ (one_le_pow₀ h2h) two_ne_zero
      _ = _ := by ring
  refine le_trans ?_ ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key)
  gcongr
  exact Nat.floor_le hb

/-- The bound for the norms, for routes of length at most `m` that use every edge at most
`2 |X 0| m` times and at most `|X 0|` base parties. -/
theorem normBound_le (hm : 1 ≤ m) (hUu : Uu ≤ 2 * Fintype.card (T.X 0) * m)
    (hA : A ≤ Fintype.card (T.X 0)) (hX : 0 < Fintype.card (T.X 0)) (hb : 0 < b) :
    normBound FL Uu A lhat ≤ (√h * r + √FL.contraction * FL.scale) *
      (m * Fintype.card (T.X 0) * (lhat + 2 * (Fintype.card (T.X 0) : ℝ) ^ 2)) := by
  set X := Fintype.card (T.X 0)
  have hn : startBound T Uu A lhat ≤ 2 * m * (lhat + 2 * X ^ 2) := calc
    Uu * (lhat / X + 2 * A) ≤ 2 * X * m * (lhat / X + 2 * X) := by gcongr
    _ = 2 * m * (X * (lhat / X) + 2 * X ^ 2) := by ring
    _ ≤ _ := by gcongr; exact Nat.mul_div_le lhat X
  have h1 : (1 : ℝ) ≤ m * (lhat + 2 * (X : ℝ) ^ 2) := by cast_nlinarith
  have p1 : √h * (r * X / 2) * startBound T Uu A lhat ≤
      √h * (r * X / 2) * (2 * m * (lhat + 2 * (X : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
  have p2 : √FL.contraction * FL.scale / b * X ≤
      √FL.contraction * FL.scale * X * (m * (lhat + 2 * (X : ℝ) ^ 2)) := calc
    _ ≤ √FL.contraction * FL.scale * X * 1 := by
        rw [mul_one]
        gcongr
        exact div_le_self (by positivity) (by exact_mod_cast hb)
    _ ≤ _ := by gcongr
  unfold normBound
  nlinarith [Real.sqrt_nonneg FL.contraction, p1, p2]

end Cslib.Circuits.Arithmetic.Separation.TowerPlan

end
