/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.CostSharing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The multicast game on a ring

A ring has a target and `n` further nodes `0, …, n - 1`, with one player at each of them. The edges
`0, …, n` are numbered counterclockwise from the target, so that player `i` sits between the edges
`i` and `i + 1`. Every player connects its node to the target, either clockwise along the edges
`0, …, i` or counterclockwise along the edges `i + 1, …, n`. The cost of an edge is split equally
among the players that use it ([MamageishviliMihalakMontemezzani2018], Section 2 and Figure 1).
This is a fair cost-sharing game in the sense of
`Cslib.GameTheory.CongestionGame.fairCostSharing`, and its social cost is the total cost of the
edges in use.

In **myopic sequential play** the players arrive one by one. On arrival, a player chooses a cheapest
path given the players that are already present, as if nobody came after it, and keeps this choice.
The order of arrival is a permutation `π`, where `π k` is the player that arrives at position `k`.
Every way of breaking ties counts, so one order can have several outcomes, and an outcome need not
be a Nash equilibrium of the game with all players. The **myopic sequential price of stability**
compares the outcome of the best order of arrival with a cheapest network. This file shows that it
is at least `4 / 3` on rings. In the two-player ring with edge costs `2 / 3`, `1 / 3 + ε`, `2 / 3`
([AnshelevichDKTWR2008]; [MamageishviliMihalakMontemezzani2018], Figure 12), the middle edge is so
expensive that both players take their direct edge in every order. This costs `4 / 3`, while both
players going clockwise costs `1 + ε`.

## Main definitions

* `Cslib.GameTheory.RingMulticast.Direction`: the two strategies of a player.
* `Cslib.GameTheory.RingMulticast.path`: the edges on the path of a player.
* `Cslib.GameTheory.RingMulticast.game`: the multicast game on a ring with given edge costs.
* `Cslib.GameTheory.RingMulticast.arrivalLoad`: the number of earlier players that use an edge.
* `Cslib.GameTheory.RingMulticast.arrivalCost`: the cost of a direction for an arriving player.
* `Cslib.GameTheory.RingMulticast.IsMyopicOutcome`: the profiles that sequential play can reach.
* `Cslib.GameTheory.RingMulticast.directCosts`: the edge costs of the two-player ring.

## Main results

* `Cslib.GameTheory.RingMulticast.socialCost_game`: the social cost is the total cost of the edges
  in use.
* `Cslib.GameTheory.RingMulticast.exists_isMyopicOutcome`: every order of arrival has an outcome.
* `Cslib.GameTheory.RingMulticast.isMyopicOutcome_directCosts_iff`: in the two-player ring, both
  players taking their direct edge is the only outcome, in every order.
* `Cslib.GameTheory.RingMulticast.exists_forall_isMyopicOutcome_mul_lt`: **the myopic sequential
  price of stability on rings is at least `4 / 3`**.

## References

* [AnshelevichDKTWR2008]
* [MamageishviliMihalakMontemezzani2018]
-/

public section

namespace Cslib.GameTheory.RingMulticast

/-- The two directions in which a player on the ring can connect to the target. -/
inductive Direction
  /-- Along the edges `0, …, i` for player `i`. -/
  | clockwise
  /-- Along the edges `i + 1, …, n` for player `i`. -/
  | counterclockwise
  deriving DecidableEq, Fintype

instance : Nonempty Direction := ⟨.clockwise⟩

variable {n : ℕ}

/-- The edges on the path of player `i` to the target in the given direction. -/
@[expose] def path (i : Fin n) : Direction → Finset (Fin (n + 1))
  | .clockwise => Finset.Iic i.castSucc
  | .counterclockwise => Finset.Ioi i.castSucc

@[simp]
theorem mem_path_clockwise {i : Fin n} {e : Fin (n + 1)} :
    e ∈ path i .clockwise ↔ (e : ℕ) ≤ i := by
  simp [path, Fin.le_def]

@[simp]
theorem mem_path_counterclockwise {i : Fin n} {e : Fin (n + 1)} :
    e ∈ path i .counterclockwise ↔ (i : ℕ) < e := by
  simp [path, Fin.lt_def]

/-- The **multicast game on a ring** with edge costs `c`: each player chooses a direction, and the
cost of an edge is split equally among the players that use it. The costs are meant to be
nonnegative. -/
@[expose] noncomputable def game (c : Fin (n + 1) → ℝ) :
    CongestionGame (Fin n) (fun _ => Direction) (Fin (n + 1)) :=
  CongestionGame.fairCostSharing path c

/-- The social cost of the ring game is the total cost of the edges in use. -/
theorem socialCost_game (c : Fin (n + 1) → ℝ) (s : Fin n → Direction) :
    (game c).toCostGame.socialCost s = ∑ e with ∃ i, e ∈ path i (s i), c e := by
  rw [game, CongestionGame.socialCost_fairCostSharing_biUnion]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp

/-- The load of edge `e` when player `i` arrives in the order `π`: the number of players before `i`
whose path contains `e`. -/
@[expose] def arrivalLoad (π : Equiv.Perm (Fin n)) (s : Fin n → Direction) (i : Fin n)
    (e : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun j => π.symm j < π.symm i ∧ e ∈ path j (s j)).card

/-- The cost of the direction `d` for player `i` on arrival in the order `π`: its equal shares of
the edges on its path when it joins the players before it. -/
@[expose] noncomputable def arrivalCost (c : Fin (n + 1) → ℝ) (π : Equiv.Perm (Fin n))
    (s : Fin n → Direction) (i : Fin n) (d : Direction) : ℝ :=
  ∑ e ∈ path i d, (game c).latency e (arrivalLoad π s i e + 1)

/-- The profile `s` is an **outcome of myopic sequential play** in the order `π`: on arrival, the
direction of each player costs at most as much as the other one
([MamageishviliMihalakMontemezzani2018], Section 2). -/
@[expose] def IsMyopicOutcome (c : Fin (n + 1) → ℝ) (π : Equiv.Perm (Fin n))
    (s : Fin n → Direction) : Prop :=
  ∀ i d, arrivalCost c π s i (s i) ≤ arrivalCost c π s i d

/-- The cost on arrival depends only on the choices of the earlier players. -/
theorem arrivalCost_congr {c : Fin (n + 1) → ℝ} {π : Equiv.Perm (Fin n)} {s s' : Fin n → Direction}
    {i : Fin n} (h : ∀ j, π.symm j < π.symm i → s j = s' j) (d : Direction) :
    arrivalCost c π s i d = arrivalCost c π s' i d := by
  have hload (e : Fin (n + 1)) : arrivalLoad π s i e = arrivalLoad π s' i e :=
    congrArg Finset.card <| Finset.filter_congr fun j _ =>
      and_congr_right fun hj => by rw [h j hj]
  simp only [arrivalCost, hload]

/-- **Every order of arrival has an outcome** of myopic sequential play. -/
theorem exists_isMyopicOutcome (c : Fin (n + 1) → ℝ) (π : Equiv.Perm (Fin n)) :
    ∃ s, IsMyopicOutcome c π s := by
  suffices h : ∀ m : ℕ, ∃ s : Fin n → Direction, ∀ i, (π.symm i : ℕ) < m →
      ∀ d, arrivalCost c π s i (s i) ≤ arrivalCost c π s i d by
    obtain ⟨s, hs⟩ := h n
    exact ⟨s, fun i => hs i (π.symm i).isLt⟩
  intro m
  induction m with
  | zero => exact ⟨fun _ => .clockwise, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    choose b hb using fun i => Finite.exists_min (arrivalCost c π s i)
    refine ⟨fun i => if (π.symm i : ℕ) = m then b i else s i, fun i hi d => ?_⟩
    have hc (d : Direction) :
        arrivalCost c π (fun i => if (π.symm i : ℕ) = m then b i else s i) i d =
          arrivalCost c π s i d :=
      arrivalCost_congr (fun j hj => by simp [show (π.symm j : ℕ) ≠ m by omega]) d
    rw [hc, hc]
    by_cases h : (π.symm i : ℕ) = m
    · simpa [h] using hb i d
    · simpa [h] using hs i (by omega) d

/-- The cost of a direction for an arriving player, as a sum over all edges. -/
private theorem arrivalCost_eq_sum (c : Fin (n + 1) → ℝ) (π : Equiv.Perm (Fin n))
    (s : Fin n → Direction) (i : Fin n) (d : Direction) :
    arrivalCost c π s i d = ∑ e, if e ∈ path i d then
      c e / ((∑ j, if π.symm j < π.symm i ∧ e ∈ path j (s j) then 1 else 0) + 1) else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp [game, arrivalCost, arrivalLoad]

/-- The edge costs `2 / 3`, `1 / 3 + ε`, `2 / 3` of a ring with two players
([MamageishviliMihalakMontemezzani2018], Figure 12). -/
@[expose] noncomputable def directCosts (ε : ℝ) : Fin 3 → ℝ :=
  ![2 / 3, 1 / 3 + ε, 2 / 3]

theorem directCosts_pos {ε : ℝ} (hε : 0 < ε) (e : Fin 3) : 0 < directCosts ε e := by
  have h : (0 : ℝ) < 2 / 3 := by norm_num
  have h' : 0 < 1 / 3 + ε := by linarith
  exact match e with
    | 0 => h
    | 1 => h'
    | 2 => h

/-- Player `0` pays less for its direct edge than for the other two edges. -/
private theorem arrivalCost_zero_lt {ε : ℝ} (hε : 0 < ε) (π : Equiv.Perm (Fin 2))
    (s : Fin 2 → Direction) :
    arrivalCost (directCosts ε) π s 0 .clockwise <
      arrivalCost (directCosts ε) π s 0 .counterclockwise := by
  rw [arrivalCost_eq_sum, arrivalCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two]
  by_cases h : π.symm 1 < π.symm 0 <;> cases h₁ : s 1 <;>
    norm_num [directCosts, h, h₁] <;> linarith

/-- Player `1` pays less for its direct edge than for the other two edges. -/
private theorem arrivalCost_one_lt {ε : ℝ} (hε : 0 < ε) (π : Equiv.Perm (Fin 2))
    (s : Fin 2 → Direction) :
    arrivalCost (directCosts ε) π s 1 .counterclockwise <
      arrivalCost (directCosts ε) π s 1 .clockwise := by
  rw [arrivalCost_eq_sum, arrivalCost_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two]
  by_cases h : π.symm 0 < π.symm 1 <;> cases h₀ : s 0 <;>
    norm_num [directCosts, h, h₀] <;> linarith

/-- In the two-player ring with a middle edge of cost more than `1 / 3`, **both players taking their
direct edge is the only outcome** of myopic sequential play, in every order. -/
theorem isMyopicOutcome_directCosts_iff {ε : ℝ} (hε : 0 < ε) {π : Equiv.Perm (Fin 2)}
    {s : Fin 2 → Direction} :
    IsMyopicOutcome (directCosts ε) π s ↔
      s 0 = .clockwise ∧ s 1 = .counterclockwise := by
  have h₀ := arrivalCost_zero_lt hε π s
  have h₁ := arrivalCost_one_lt hε π s
  constructor
  · intro hs
    constructor
    · cases h : s 0 with
      | clockwise => rfl
      | counterclockwise => exact absurd (h ▸ hs 0 .clockwise) h₀.not_ge
    · cases h : s 1 with
      | clockwise => exact absurd (h ▸ hs 1 .counterclockwise) h₁.not_ge
      | counterclockwise => rfl
  · rintro ⟨hs₀, hs₁⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hs₀]
      rintro (_ | _)
      exacts [le_rfl, h₀.le]
    · rw [hs₁]
      rintro (_ | _)
      exacts [h₁.le, le_rfl]

/-- **The myopic sequential price of stability of the multicast game on rings is at least `4 / 3`**
([MamageishviliMihalakMontemezzani2018], Section 6.3): for every `r < 4 / 3` there is a ring with
positive edge costs and a profile `s'` such that every outcome of myopic sequential play, in every
order of arrival, costs more than `r` times as much as `s'`. Outcomes exist in every order by
`Cslib.GameTheory.RingMulticast.exists_isMyopicOutcome`. -/
theorem exists_forall_isMyopicOutcome_mul_lt {r : ℝ} (hr : r < 4 / 3) :
    ∃ c : Fin 3 → ℝ, (∀ e, 0 < c e) ∧ ∃ s' : Fin 2 → Direction, ∀ π s,
      IsMyopicOutcome c π s →
        r * (game c).toCostGame.socialCost s' < (game c).toCostGame.socialCost s := by
  have hε : 0 < (4 / 3 - r) / 2 := by linarith
  refine ⟨directCosts ((4 / 3 - r) / 2), directCosts_pos hε, fun _ => .clockwise, ?_⟩
  intro π s hs
  obtain ⟨hs₀, hs₁⟩ := (isMyopicOutcome_directCosts_iff hε).1 hs
  have hopt : (game (directCosts ((4 / 3 - r) / 2))).toCostGame.socialCost
      (fun _ => .clockwise) = 1 + (4 / 3 - r) / 2 := by
    rw [socialCost_game, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [Fin.exists_fin_two, directCosts]
    ring
  have hout : (game (directCosts ((4 / 3 - r) / 2))).toCostGame.socialCost s = 4 / 3 := by
    rw [socialCost_game, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [Fin.exists_fin_two, hs₀, hs₁, directCosts]
  rw [hopt, hout]
  nlinarith [mul_pos hε hε]

end Cslib.GameTheory.RingMulticast
