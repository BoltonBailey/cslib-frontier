/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Strategic.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# FIFO packet routing on two-layer networks

Finitely many unit packets travel from a source `s` through a relay node `v` to a sink `d`. Between
`s` and `v`, and between `v` and `d`, there are parallel links with integer transit times of at
least `1`. All packets start at `s` at time `0`. Every link lets at most one packet leave per time
step and serves the packets in the order in which they reach its tail; ties go to the smaller packet
index. A packet that leaves a link's tail at time `t` reaches its head at `t` plus the transit time.

This is the two-layer case of the packet routing game with FIFO on linear multigraphs
[SchmandSchurenbergStrehler2025]. Every packet is a player who chooses one
link of each layer. A state is a *uniformly fastest route* (UFR) equilibrium if no player can reach
the relay or the sink earlier by changing its own route. The social cost is the makespan.

Departure times at one link depend only on the packets served before, which is a recursion along
the queue. `FIFOLink.departureAux` runs that recursion for a given number of rounds and
`FIFOLink.departure` takes as many rounds as there are packets. `FIFOLink.departure_eq` and
`FIFOLink.departure_unique` show that the result is the only solution of the FIFO recursion.

## Main definitions

* `Cslib.GameTheory.FIFOLink.departure`: departure times under the FIFO rule.
* `Cslib.GameTheory.TwoLayerPacketNetwork`: the transit times of the two layers.
* `Cslib.GameTheory.TwoLayerPacketNetwork.relayArrival`,
  `Cslib.GameTheory.TwoLayerPacketNetwork.sinkArrival`: arrival times in a state.
* `Cslib.GameTheory.TwoLayerPacketNetwork.makespan`: the last arrival at the sink.
* `Cslib.GameTheory.TwoLayerPacketNetwork.IsUFR`: uniformly fastest route equilibria.

## Main results

* `Cslib.GameTheory.FIFOLink.departure_eq`, `Cslib.GameTheory.FIFOLink.departure_unique`: the
  departure times are the unique solution of the FIFO recursion.
* `Cslib.GameTheory.TwoLayerPacketNetwork.isUFR_iff_isPureNash`: a state is a UFR equilibrium if and
  only if it is a pure Nash equilibrium both for the arrival times at the relay and for those at
  the sink.
* `Cslib.GameTheory.TwoLayerPacketNetwork.isUFR_of_greedy`: a state in which every packet takes a
  fastest link of each layer, given the packets of smaller index, is a UFR equilibrium.
* `Cslib.GameTheory.TwoLayerPacketNetwork.isUFR_iff_greedy`: there are no other UFR equilibria.
* `Cslib.GameTheory.TwoLayerPacketNetwork.card_le_cut`: a cut bound on the number of packets that
  any state delivers within its makespan.

## References

* [SchmandSchurenbergStrehler2025]
-/

public section

namespace Cslib.GameTheory

open Finset

/-! ### One FIFO link layer -/

namespace FIFOLink

variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq E]

/-- The packets served before packet `i` on the link of `i`, when packet `j` reaches the tail of the
link `link j` at time `arrive j`: those that arrive earlier, or at the same time with a smaller
index. -/
@[expose] def ahead (arrive : ι → ℕ) (link : ι → E) (i : ι) : Finset ι :=
  univ.filter fun j => link j = link i ∧ (arrive j < arrive i ∨ arrive j = arrive i ∧ j < i)

/-- Departure times after `k` rounds of the FIFO recursion: a packet leaves at its arrival time or
one step after the last departure of a packet ahead of it, whichever is later. -/
@[expose] def departureAux (arrive : ι → ℕ) (link : ι → E) : ℕ → ι → ℕ
  | 0, i => arrive i
  | k + 1, i =>
    max (arrive i) ((ahead arrive link i).sup fun j => departureAux arrive link k j + 1)

/-- The **departure time** of packet `i` from the tail of its link under the FIFO rule, with at most
one departure per link and time step. No queue is longer than the number of packets, so that many
rounds of the recursion suffice; see `departure_eq`. -/
@[expose] def departure (arrive : ι → ℕ) (link : ι → E) (i : ι) : ℕ :=
  departureAux arrive link (Fintype.card ι) i

variable {arrive : ι → ℕ} {link : ι → E} {i j : ι}

theorem mem_ahead :
    j ∈ ahead arrive link i ↔
      link j = link i ∧ (arrive j < arrive i ∨ arrive j = arrive i ∧ j < i) := by
  simp [ahead]

private theorem ahead_ssubset (h : j ∈ ahead arrive link i) :
    ahead arrive link j ⊂ ahead arrive link i := by
  refine (Finset.ssubset_iff_of_subset fun k hk => ?_).mpr ⟨j, h, fun hj => ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_ahead.mp h
    obtain ⟨h₃, h₄⟩ := mem_ahead.mp hk
    refine mem_ahead.mpr ⟨h₃.trans h₁, ?_⟩
    rcases h₂ with h₂ | ⟨h₂, h₂'⟩ <;> rcases h₄ with h₄ | ⟨h₄, h₄'⟩
    · exact .inl (h₄.trans h₂)
    · exact .inl (h₄.trans_lt h₂)
    · exact .inl (h₄.trans_eq h₂)
    · exact .inr ⟨h₄.trans h₂, h₄'.trans h₂'⟩
  · rcases (mem_ahead.mp hj).2 with h' | ⟨-, h'⟩ <;> exact lt_irrefl _ h'

private theorem departureAux_succ (k : ℕ) (i : ι) :
    departureAux arrive link (k + 1) i =
      max (arrive i) ((ahead arrive link i).sup fun j => departureAux arrive link k j + 1) := rfl

private theorem departureAux_stable (k : ℕ) (i : ι) (h : #(ahead arrive link i) ≤ k) :
    departureAux arrive link (k + 1) i = departureAux arrive link k i := by
  induction k generalizing i with
  | zero =>
    have h0 : ahead arrive link i = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
    rw [departureAux_succ, h0]
    simp [departureAux]
  | succ k ih =>
    rw [departureAux_succ (k + 1), departureAux_succ k]
    refine congrArg (max (arrive i)) (Finset.sup_congr rfl fun j hj => ?_)
    rw [ih j (Nat.le_of_lt_succ ((Finset.card_lt_card (ahead_ssubset hj)).trans_le h))]

/-- **The FIFO recursion**: a packet leaves at its arrival time, or one step after the last
departure of a packet served before it on the same link if that is later. -/
theorem departure_eq (arrive : ι → ℕ) (link : ι → E) (i : ι) :
    departure arrive link i =
      max (arrive i) ((ahead arrive link i).sup fun j => departure arrive link j + 1) := by
  have h := departureAux_stable (arrive := arrive) (link := link) (Fintype.card ι) i
    (Finset.card_le_univ _)
  rw [departureAux_succ (Fintype.card ι) i] at h
  exact h.symm

/-- The FIFO recursion has only one solution. -/
theorem departure_unique {d : ι → ℕ}
    (h : ∀ i, d i = max (arrive i) ((ahead arrive link i).sup fun j => d j + 1)) :
    d = departure arrive link := by
  funext i
  induction hn : #(ahead arrive link i) using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [h i, departure_eq]
    refine congrArg (max (arrive i)) (Finset.sup_congr rfl fun j hj => ?_)
    rw [ih _ ((Finset.card_lt_card (ahead_ssubset hj)).trans_eq hn) j rfl]

theorem arrive_le_departure (arrive : ι → ℕ) (link : ι → E) (i : ι) :
    arrive i ≤ departure arrive link i := by
  rw [departure_eq]
  exact le_max_left _ _

theorem departure_add_one_le (h : j ∈ ahead arrive link i) :
    departure arrive link j + 1 ≤ departure arrive link i := by
  rw [departure_eq arrive link i]
  exact (Finset.le_sup (f := fun j => departure arrive link j + 1) h).trans (le_max_right _ _)

/-- Two packets never leave the same link at the same time. -/
theorem departure_ne (hij : i ≠ j) (hl : link i = link j) :
    departure arrive link i ≠ departure arrive link j := by
  have h : i ∈ ahead arrive link j ∨ j ∈ ahead arrive link i := by
    rcases lt_trichotomy (arrive i) (arrive j) with h | h | h
    · exact .inl (mem_ahead.mpr ⟨hl, .inl h⟩)
    · rcases lt_or_gt_of_ne hij with h' | h'
      · exact .inl (mem_ahead.mpr ⟨hl, .inr ⟨h, h'⟩⟩)
      · exact .inr (mem_ahead.mpr ⟨hl.symm, .inr ⟨h.symm, h'⟩⟩)
    · exact .inr (mem_ahead.mpr ⟨hl.symm, .inl h⟩)
  rcases h with h | h
  · have := departure_add_one_le h
    omega
  · have := departure_add_one_le h
    omega

/-- If no packet arrives later than a packet of larger index, then the packets served before `i` are
the packets of smaller index on its link. -/
theorem ahead_of_monotone (h : Monotone arrive) (link : ι → E) (i : ι) :
    ahead arrive link i = univ.filter fun j => link j = link i ∧ j < i := by
  ext j
  simp only [mem_ahead, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => ⟨fun hj => hj.elim h.reflect_lt And.right, fun hj => ?_⟩
  exact (h hj.le).lt_or_eq.imp_right fun h' => ⟨h', hj⟩

/-- If no packet arrives later than a packet of larger index, then a departure time depends only on
the links of the packets up to that index. -/
theorem departure_congr_of_monotone (h : Monotone arrive) {link' : ι → E} (i : ι)
    (hl : ∀ j ≤ i, link j = link' j) :
    departure arrive link i = departure arrive link' i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hF : (univ.filter fun j => link j = link i ∧ j < i) =
        univ.filter fun j => link' j = link' i ∧ j < i :=
      Finset.filter_congr fun j _ => and_congr_left fun hj => by rw [hl j hj.le, hl i le_rfl]
    rw [departure_eq arrive link, departure_eq arrive link', ahead_of_monotone h,
      ahead_of_monotone h, hF]
    refine congrArg (max (arrive i)) (Finset.sup_congr rfl fun j hj => ?_)
    have hji : j < i := (Finset.mem_filter.mp hj).2.2
    rw [ih j hji fun k hk => hl k (hk.trans hji.le)]

/-- If all packets arrive at time `0`, a packet waits for exactly the packets of smaller index on
its link. -/
theorem departure_zero (link : ι → E) (i : ι) :
    departure (fun _ => 0) link i = #(univ.filter fun j => link j = link i ∧ j < i) := by
  have hF : ∀ i, (univ.filter fun j => link j = link i ∧ j < i) = ahead (fun _ => 0) link i := by
    intro i
    ext j
    simp [mem_ahead]
  rw [hF]
  refine (congrFun (departure_unique (arrive := fun _ => 0) (link := link)
    (d := fun i => #(ahead (fun _ => 0) link i)) fun i => ?_) i).symm
  refine le_antisymm ?_ (max_le (Nat.zero_le _) (Finset.sup_le fun j hj =>
    Nat.succ_le_of_lt (Finset.card_lt_card (ahead_ssubset hj))))
  rcases (ahead (fun _ => 0) link i).eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ id h
    have hsub : ahead (fun _ => 0) link i ⊆ insert j (ahead (fun _ => 0) link j) := by
      intro k hk
      rcases (hmax k hk).eq_or_lt with h' | h'
      · exact Finset.mem_insert.mpr (.inl h')
      · exact Finset.mem_insert_of_mem (mem_ahead.mpr
          ⟨(mem_ahead.mp hk).1.trans (mem_ahead.mp hj).1.symm, .inr ⟨rfl, h'⟩⟩)
    calc #(ahead (fun _ => 0) link i)
        ≤ #(insert j (ahead (fun _ => 0) link j)) := Finset.card_le_card hsub
      _ ≤ #(ahead (fun _ => 0) link j) + 1 := Finset.card_insert_le _ _
      _ ≤ (ahead (fun _ => 0) link i).sup fun j => #(ahead (fun _ => 0) link j) + 1 :=
          Finset.le_sup (f := fun j => #(ahead (fun _ => 0) link j) + 1) hj
      _ ≤ _ := le_max_right _ _

end FIFOLink

/-! ### The two-layer game -/

/-- A **two-layer packet network** with the parallel links `E₁` from the source to the relay and the
parallel links `E₂` from the relay to the sink. Transit times are positive integers. -/
structure TwoLayerPacketNetwork (E₁ E₂ : Type*) where
  /-- The transit time of a link from the source to the relay. -/
  firstTransit : E₁ → ℕ
  /-- The transit time of a link from the relay to the sink. -/
  secondTransit : E₂ → ℕ
  /-- Transit times from the source to the relay are at least `1`. -/
  one_le_firstTransit : ∀ e, 1 ≤ firstTransit e
  /-- Transit times from the relay to the sink are at least `1`. -/
  one_le_secondTransit : ∀ f, 1 ≤ secondTransit f

namespace TwoLayerPacketNetwork

/-- A route from the source to the sink: one link of each layer. -/
structure Route (E₁ E₂ : Type*) where
  /-- The link from the source to the relay. -/
  first : E₁
  /-- The link from the relay to the sink. -/
  second : E₂

variable {ι E₁ E₂ : Type*} [Fintype ι] [LinearOrder ι]

section Relay

variable [DecidableEq E₁] (N : TwoLayerPacketNetwork E₁ E₂) (S : ι → Route E₁ E₂)

/-- The time at which packet `i` reaches the relay in the state `S`. -/
@[expose] def relayArrival (i : ι) : ℕ :=
  FIFOLink.departure (fun _ => 0) (fun j => (S j).first) i + N.firstTransit (S i).first

/-- A packet reaches the relay after the transit time of its first link plus one step for every
packet of smaller index on that link. -/
theorem relayArrival_eq (i : ι) :
    N.relayArrival S i =
      #(univ.filter fun j => (S j).first = (S i).first ∧ j < i) + N.firstTransit (S i).first := by
  rw [relayArrival, FIFOLink.departure_zero]

/-- The arrival time at the relay of a packet that deviates to the route `r`. -/
theorem relayArrival_update (i : ι) (r : Route E₁ E₂) :
    N.relayArrival (Function.update S i r) i =
      #(univ.filter fun j => (S j).first = r.first ∧ j < i) + N.firstTransit r.first := by
  rw [relayArrival_eq, Function.update_self]
  refine congrArg (fun s => #s + N.firstTransit r.first) (Finset.filter_congr fun j _ => ?_)
  refine and_congr_left fun hj => ?_
  rw [Function.update_of_ne hj.ne]

/-- A deviation does not change the arrival at the relay of packets of smaller index. -/
theorem relayArrival_update_of_lt {i j : ι} (r : Route E₁ E₂) (hj : j < i) :
    N.relayArrival (Function.update S i r) j = N.relayArrival S j := by
  rw [relayArrival_eq, relayArrival_eq, Function.update_of_ne hj.ne]
  refine congrArg (fun s => #s + N.firstTransit (S j).first) (Finset.filter_congr fun k _ => ?_)
  refine and_congr_left fun hk => ?_
  rw [Function.update_of_ne (hk.trans hj).ne]

theorem firstTransit_le_relayArrival (i : ι) :
    N.firstTransit (S i).first ≤ N.relayArrival S i :=
  Nat.le_add_left _ _

variable {S} in
/-- Two packets on the same first link reach the relay at different times. -/
theorem relayArrival_ne {i j : ι} (hij : i ≠ j) (he : (S i).first = (S j).first) :
    N.relayArrival S i ≠ N.relayArrival S j := by
  have := FIFOLink.departure_ne (arrive := fun _ => 0) (link := fun j => (S j).first) hij he
  unfold relayArrival
  rw [he]
  omega

variable {N S} in
/-- If no first link would bring a packet to the relay earlier, then packets reach the relay in the
order of their indices. -/
private theorem monotone_relayArrival_of_le
    (h₁ : ∀ i e, N.relayArrival S i ≤
      #(univ.filter fun j => (S j).first = e ∧ j < i) + N.firstTransit e) :
    Monotone (N.relayArrival S) := by
  intro j k hjk
  refine (h₁ j (S k).first).trans ?_
  rw [N.relayArrival_eq S k]
  refine Nat.add_le_add_right (Finset.card_le_card fun l hl => ?_) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact ⟨hl.1, hl.2.trans_le hjk⟩

end Relay

section Sink

variable [DecidableEq E₁] [DecidableEq E₂]
  (N : TwoLayerPacketNetwork E₁ E₂) (S : ι → Route E₁ E₂)

/-- The time at which packet `i` leaves the relay in the state `S`. -/
@[expose] def relayDeparture (i : ι) : ℕ :=
  FIFOLink.departure (N.relayArrival S) (fun j => (S j).second) i

/-- The time at which packet `i` reaches the sink in the state `S`. -/
@[expose] def sinkArrival (i : ι) : ℕ :=
  N.relayDeparture S i + N.secondTransit (S i).second

/-- The **makespan** of a state: the last arrival at the sink, and `0` if there are no packets. -/
@[expose] def makespan : ℕ := univ.sup (N.sinkArrival S)

/-- A state is a **uniformly fastest route (UFR) equilibrium** if no packet reaches the relay or the
sink earlier after changing its own route. -/
@[expose] def IsUFR : Prop :=
  ∀ i (r : Route E₁ E₂),
    N.relayArrival S i ≤ N.relayArrival (Function.update S i r) i ∧
      N.sinkArrival S i ≤ N.sinkArrival (Function.update S i r) i

/-- UFR equilibria are the states that are pure Nash equilibria of two cost games at once: the one
in which a player pays its arrival time at the relay, and the one in which it pays its arrival time
at the sink. -/
theorem isUFR_iff_isPureNash :
    N.IsUFR S ↔
      CostGame.IsPureNash (S := fun _ : ι => Route E₁ E₂)
          ⟨fun i T => (N.relayArrival T i : ℝ)⟩ S ∧
        CostGame.IsPureNash (S := fun _ : ι => Route E₁ E₂)
          ⟨fun i T => (N.sinkArrival T i : ℝ)⟩ S := by
  simp only [IsUFR, CostGame.IsPureNash, Nat.cast_le, forall_and]

theorem sinkArrival_le_makespan (i : ι) : N.sinkArrival S i ≤ N.makespan S :=
  Finset.le_sup (Finset.mem_univ i)

theorem relayArrival_add_secondTransit_le (i : ι) :
    N.relayArrival S i + N.secondTransit (S i).second ≤ N.sinkArrival S i :=
  Nat.add_le_add_right (FIFOLink.arrive_le_departure _ _ _) _

variable {S} in
/-- Two packets on the same second link reach the sink at different times. -/
theorem sinkArrival_ne {i j : ι} (hij : i ≠ j) (hf : (S i).second = (S j).second) :
    N.sinkArrival S i ≠ N.sinkArrival S j := by
  have := FIFOLink.departure_ne (arrive := N.relayArrival S) (link := fun j => (S j).second) hij hf
  unfold sinkArrival relayDeparture
  rw [hf]
  omega

/-! ### Equilibria are the greedy states -/

variable {N S} in
/-- **Greedy states are UFR equilibria.** Suppose that, counting only packets of smaller index as
competitors, no first link would bring a packet to the relay earlier (`h₁`), and no second link
would bring it to the sink earlier (`h₂`). Then no change of the whole route helps a packet either,
even though its deviation can also change the arrival times of packets of larger index. -/
theorem isUFR_of_greedy
    (h₁ : ∀ i e, N.relayArrival S i ≤
      #(univ.filter fun j => (S j).first = e ∧ j < i) + N.firstTransit e)
    (h₂ : ∀ i f, N.sinkArrival S i ≤
      max (N.relayArrival S i) ((univ.filter fun j => (S j).second = f ∧ j < i).sup
        fun j => N.relayDeparture S j + 1) + N.secondTransit f) :
    N.IsUFR S := by
  have hmono := monotone_relayArrival_of_le h₁
  intro i r
  have hle : N.relayArrival S i ≤ N.relayArrival (Function.update S i r) i := by
    rw [N.relayArrival_update S i r]
    exact h₁ i r.first
  -- After the deviation of `i`, packets of smaller index leave the relay no earlier than before.
  have hdep : ∀ j, j < i →
      N.relayDeparture S j ≤ N.relayDeparture (Function.update S i r) j := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      intro hj
      rw [relayDeparture, FIFOLink.departure_eq]
      refine max_le ?_ (Finset.sup_le fun k hk => ?_)
      · rw [← N.relayArrival_update_of_lt S r hj]
        exact FIFOLink.arrive_le_departure _ _ _
      · have hkj : k < j := by
          rcases (FIFOLink.mem_ahead.mp hk).2 with h | h
          · exact hmono.reflect_lt h
          · exact h.2
        have hki : k < i := hkj.trans hj
        have hk' : k ∈ FIFOLink.ahead (N.relayArrival (Function.update S i r))
            (fun l => (Function.update S i r l).second) j := by
          rw [FIFOLink.mem_ahead, N.relayArrival_update_of_lt S r hki,
            N.relayArrival_update_of_lt S r hj]
          simpa only [Function.update_of_ne hki.ne, Function.update_of_ne hj.ne] using
            FIFOLink.mem_ahead.mp hk
        exact (Nat.add_le_add_right (ih k hkj hki) 1).trans (FIFOLink.departure_add_one_le hk')
  refine ⟨hle, (h₂ i r.second).trans ?_⟩
  have hs : N.sinkArrival (Function.update S i r) i =
      N.relayDeparture (Function.update S i r) i + N.secondTransit r.second := by
    rw [sinkArrival, Function.update_self]
  rw [hs]
  refine Nat.add_le_add_right (max_le (hle.trans (FIFOLink.arrive_le_departure _ _ _))
    (Finset.sup_le fun j hj => ?_)) _
  obtain ⟨-, hl, hji⟩ := Finset.mem_filter.mp hj
  have hj' : j ∈ FIFOLink.ahead (N.relayArrival (Function.update S i r))
      (fun l => (Function.update S i r l).second) i := by
    rw [FIFOLink.mem_ahead, N.relayArrival_update_of_lt S r hji]
    simp only [Function.update_of_ne hji.ne, Function.update_self]
    exact ⟨hl, ((hmono hji.le).trans hle).lt_or_eq.imp_right fun h => ⟨h, hji⟩⟩
  exact (Nat.add_le_add_right (hdep j hji) 1).trans (FIFOLink.departure_add_one_le hj')

variable {N S} in
/-- In a UFR equilibrium no first link would bring a packet to the relay earlier, counting only
packets of smaller index as competitors. -/
theorem IsUFR.relayArrival_le (h : N.IsUFR S) (i : ι) (e : E₁) :
    N.relayArrival S i ≤
      #(univ.filter fun j => (S j).first = e ∧ j < i) + N.firstTransit e :=
  (h i ⟨e, (S i).second⟩).1.trans_eq (N.relayArrival_update S i _)

variable {N S} in
/-- In a UFR equilibrium packets reach the relay in the order of their indices. -/
theorem IsUFR.monotone_relayArrival (h : N.IsUFR S) : Monotone (N.relayArrival S) :=
  monotone_relayArrival_of_le h.relayArrival_le

variable {N S} in
/-- In a UFR equilibrium no second link would bring a packet to the sink earlier, counting only
packets of smaller index as competitors. -/
theorem IsUFR.sinkArrival_le (h : N.IsUFR S) (i : ι) (f : E₂) :
    N.sinkArrival S i ≤
      max (N.relayArrival S i) ((univ.filter fun j => (S j).second = f ∧ j < i).sup
        fun j => N.relayDeparture S j + 1) + N.secondTransit f := by
  have hα := h.monotone_relayArrival
  -- The deviation of `i` to `f` keeps its first link, so all arrivals at the relay stay the same.
  have hr : N.relayArrival (Function.update S i ⟨(S i).first, f⟩) = N.relayArrival S := by
    have hfirst : ∀ j, (Function.update S i ⟨(S i).first, f⟩ j).first = (S j).first := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    funext j
    simp only [relayArrival, hfirst]
  have hd : N.relayDeparture (Function.update S i ⟨(S i).first, f⟩) i =
      max (N.relayArrival S i) ((univ.filter fun j => (S j).second = f ∧ j < i).sup
        fun j => N.relayDeparture S j + 1) := by
    rw [relayDeparture, hr, FIFOLink.departure_eq, FIFOLink.ahead_of_monotone hα]
    refine congrArg (max _) (Finset.sup_congr
      (Finset.filter_congr fun j _ => and_congr_left fun hj => ?_) fun j hj => ?_)
    · simp [hj.ne]
    · have hji : j < i := (Finset.mem_filter.mp hj).2.2
      exact congrArg (· + 1) (FIFOLink.departure_congr_of_monotone hα j fun k hk => by
        simp [(hk.trans_lt hji).ne])
  refine (h i ⟨(S i).first, f⟩).2.trans_eq ?_
  rw [sinkArrival, hd]
  simp

/-- The UFR equilibria are the states in which every packet takes a fastest link of each layer,
given the packets of smaller index. -/
theorem isUFR_iff_greedy :
    N.IsUFR S ↔
      (∀ i e, N.relayArrival S i ≤
        #(univ.filter fun j => (S j).first = e ∧ j < i) + N.firstTransit e) ∧
      ∀ i f, N.sinkArrival S i ≤
        max (N.relayArrival S i) ((univ.filter fun j => (S j).second = f ∧ j < i).sup
          fun j => N.relayDeparture S j + 1) + N.secondTransit f :=
  ⟨fun h => ⟨h.relayArrival_le, h.sinkArrival_le⟩, fun h => isUFR_of_greedy h.1 h.2⟩

/-! ### A cut bound for every state -/

/-- **Cut bound.** For every time `Y`, the number of packets is at most
`∑ e, (Y - firstTransit e) + ∑ f, (makespan + 1 - Y - secondTransit f)`, with truncated
subtraction. A packet either reaches the relay before time `Y`, or it leaves the relay at time `Y`
or later and reaches the sink by the makespan. Each link carries at most one such packet for every
possible arrival time. -/
theorem card_le_cut [Fintype E₁] [Fintype E₂] (Y : ℕ) :
    Fintype.card ι ≤
      ∑ e, (Y - N.firstTransit e) + ∑ f, (N.makespan S + 1 - Y - N.secondTransit f) := by
  let A : Finset (Σ _ : E₁, ℕ) := univ.sigma fun e => Finset.Ico (N.firstTransit e) Y
  let B : Finset (Σ _ : E₂, ℕ) :=
    univ.sigma fun f => Finset.Ico (Y + N.secondTransit f) (N.makespan S + 1)
  let g : ι → (Σ _ : E₁, ℕ) ⊕ (Σ _ : E₂, ℕ) := fun i =>
    if N.relayArrival S i < Y then .inl ⟨(S i).first, N.relayArrival S i⟩
    else .inr ⟨(S i).second, N.sinkArrival S i⟩
  have hinl : ∀ i, N.relayArrival S i < Y → g i = .inl ⟨(S i).first, N.relayArrival S i⟩ :=
    fun i h => ite_eq_left h
  have hinr : ∀ i, ¬ N.relayArrival S i < Y → g i = .inr ⟨(S i).second, N.sinkArrival S i⟩ :=
    fun i h => ite_eq_right h
  have hcard : #(A.disjSum B) =
      ∑ e, (Y - N.firstTransit e) + ∑ f, (N.makespan S + 1 - Y - N.secondTransit f) := by
    simp only [A, B, Finset.card_disjSum, Finset.card_sigma, Nat.card_Ico, Nat.sub_add_eq]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn g (fun i _ => ?_) (fun i _ j _ hij => ?_)
  · by_cases h : N.relayArrival S i < Y
    · rw [hinl i h]
      exact Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨N.firstTransit_le_relayArrival S i, h⟩⟩))
    · have h₁ := N.relayArrival_add_secondTransit_le S i
      have h₂ := N.sinkArrival_le_makespan S i
      have h₃ : Y + N.secondTransit (S i).second ≤ N.sinkArrival S i := by omega
      have h₄ : N.sinkArrival S i < N.makespan S + 1 := by omega
      rw [hinr i h]
      exact Finset.mem_coe.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨h₃, h₄⟩⟩))
  · by_contra hne
    by_cases hi : N.relayArrival S i < Y <;> by_cases hj : N.relayArrival S j < Y
    · rw [hinl i hi, hinl j hj] at hij
      simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq] at hij
      exact N.relayArrival_ne hne hij.1 hij.2
    · rw [hinl i hi, hinr j hj] at hij
      exact Sum.inl_ne_inr hij
    · rw [hinr i hi, hinl j hj] at hij
      exact Sum.inr_ne_inl hij
    · rw [hinr i hi, hinr j hj] at hij
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq] at hij
      exact N.sinkArrival_ne hne hij.1 hij.2

end Sink

/-- The equilibrium condition can fail: with two parallel first links of transit time `1`, two
packets on the same first link are not in equilibrium, since the second one reaches the relay
earlier on the free link. -/
private example :
    ¬ (⟨fun _ => 1, fun _ => 1, fun _ => le_rfl, fun _ => le_rfl⟩ :
      TwoLayerPacketNetwork (Fin 2) (Fin 1)).IsUFR (fun _ : Fin 2 => ⟨0, 0⟩) :=
  fun h => absurd (h 1 ⟨1, 0⟩).1 (by decide)

end TwoLayerPacketNetwork

end Cslib.GameTheory
