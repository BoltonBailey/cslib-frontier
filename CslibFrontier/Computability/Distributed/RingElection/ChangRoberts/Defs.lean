/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.Data.Fin.OfNat
import Mathlib.Data.Fintype.Card

/-!
# Operational Model and Arc Geometry for Unidirectional FIFO Ring Election

Operational definitions (`CRConfig`, `crAllInit`, `crStep`, `crLTS`, `crExec`, `crAllInitMsgs`) and
clockwise ring-arc combinatorics (`arcLen`, `crHops`, `crAllInitTotalMsgs`, `sum_arcLen_eq`) for
simultaneous all-initiator unidirectional asynchronous FIFO ring election on `Fin n` (steps towards
[Chang and Roberts][ChangRoberts1979]).

## Main definitions

* `Cslib.Distributed.RingElection.CRConfig`, `crAllInit`, `crStep`, `crStepMsgs`, `crExec`,
  `crForwardedMsgs`, `crAllInitMsgs`, `crLTS`: asynchronous FIFO configurations, simultaneous
  all-initiator start state, transitions, message counters, and LTS.
* `Cslib.Distributed.RingElection.arcLen`, `crHops`, `crAllInitTotalMsgs`: clockwise arc lengths
  and schedule-independent per-token hop counts.

## Main results

* `Cslib.Distributed.RingElection.arcLen_bounds_and_mem`,
  `Cslib.Distributed.RingElection.arcLen_eq_of_isFirst`,
  `Cslib.Distributed.RingElection.sum_arcLen_eq`: characterization and ring-partition sum identity
  `∑ a ∈ A, arcLen A a = n` for clockwise arc lengths.
* `Cslib.Distributed.RingElection.crHops_spec`,
  `Cslib.Distributed.RingElection.crHops_eq_n_iff_max`: per-token hop characterization.

## References

* [E. Chang, R. Roberts, *An Improved Algorithm for Decentralized Extrema-Finding in Circular
  Configurations of Processes*][ChangRoberts1979]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib

/-! ### Operational asynchronous FIFO ring model -/

/-- Global configuration of unidirectional FIFO ring election on `Fin n`. -/
@[ext]
structure CRConfig (n : ℕ) (U : Type*) where
  /-- Whether node `i` has received its own identifier back and declared leadership. -/
  isLeader : Fin n → Bool
  /-- Clockwise FIFO channel on directed edge `i → i + 1` (head is oldest, tail is newest). -/
  chan : Fin n → List U

/-- Number of messages currently in flight across all `n` ring channels. -/
@[expose] def CRConfig.inFlight {n : ℕ} {U : Type*} (cfg : CRConfig n U) : ℕ :=
  ∑ i : Fin n, (cfg.chan i).length

/-- Simultaneous all-initiator start configuration: every node `i` injects `[uid i]` onto
`i → i + 1`. -/
@[expose] def crAllInit {n : ℕ} {U : Type*} (uid : Fin n → U) : CRConfig n U where
  isLeader _ := false
  chan i := [uid i]

/-- Deliver the oldest message on channel `target - 1 → target` to node `target` (no-op if empty):
forward if `uid target < m`, drop if `m < uid target`, and set `isLeader target := true` if
`m = uid target`. -/
@[expose] def crStep {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U] (uid : Fin n → U)
    (target : Fin n) (cfg : CRConfig n U) : CRConfig n U :=
  match cfg.chan (target - 1) with
  | [] => cfg
  | m :: rest =>
    let chan₁ := Function.update cfg.chan (target - 1) rest
    if uid target < m then
      CRConfig.mk cfg.isLeader (Function.update chan₁ target (chan₁ target ++ [m]))
    else if m < uid target then
      CRConfig.mk cfg.isLeader chan₁
    else
      CRConfig.mk (Function.update cfg.isLeader target true) chan₁

/-- Number of messages forwarded (transmitted onto `target → target + 1`) by a single `crStep`. -/
@[expose] def crStepMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U] (uid : Fin n → U)
    (target : Fin n) (cfg : CRConfig n U) : ℕ :=
  match cfg.chan (target - 1) with
  | [] => 0
  | m :: _ => if uid target < m then 1 else 0

/-- Execute a finite delivery schedule `sched : List (Fin n)` starting from `cfg`. -/
@[expose] def crExec {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U] (uid : Fin n → U)
    (cfg : CRConfig n U) (sched : List (Fin n)) : CRConfig n U :=
  sched.foldl (fun c i => crStep uid i c) cfg

/-- Cumulative messages forwarded during `sched` starting from `cfg`. -/
@[expose] def crForwardedMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U] (uid : Fin n → U)
    (cfg : CRConfig n U) : List (Fin n) → ℕ
  | [] => 0
  | target :: rest =>
    crStepMsgs uid target cfg + crForwardedMsgs uid (crStep uid target cfg) rest

/-- Total messages transmitted across edges in schedule `sched` from `crAllInit uid`: the `n`
initial identifier injections plus all subsequent message forwardings. -/
@[expose] def crAllInitMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U] (uid : Fin n → U)
    (sched : List (Fin n)) : ℕ :=
  n + crForwardedMsgs uid (crAllInit uid) sched

/-- Labelled transition system of enabled FIFO deliveries for `crStep uid` on `Fin n`. -/
@[expose] def crLTS {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U] (uid : Fin n → U) :
    LTS (CRConfig n U) (Fin n) where
  Tr cfg target cfg' := cfg.chan (target - 1) ≠ [] ∧ cfg' = crStep uid target cfg

/-! ### Clockwise arc lengths and per-token hop counts -/

/-- Clockwise hop distance `d ∈ {1, …, n}` from `a : Fin n` to the next element of `A` along the
ring (`a + 1, a + 2, …, a + n = a`). -/
@[expose] def arcLen {n : ℕ} [NeZero n] (A : Finset (Fin n)) (a : Fin n) : ℕ :=
  match (List.range n).find? (fun k => decide (a + Fin.ofNat n (k + 1) ∈ A)) with
  | some k => k + 1
  | none => n

/-- Clockwise hop count made by node `s`'s initial message `uid s` before reaching the first node
`j` with `uid s ≤ uid j` (`1 ≤ crHops uid s ≤ n`). -/
@[expose] def crHops {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) (s : Fin n) : ℕ :=
  arcLen (Finset.univ.filter fun j => uid s ≤ uid j) s

/-- Total number of edge transmissions in a complete election pass from `crAllInit uid`. -/
@[expose] def crAllInitTotalMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) : ℕ :=
  ∑ s : Fin n, crHops uid s

theorem arcLen_bounds_and_mem {n : ℕ} [NeZero n] {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) :
    1 ≤ arcLen A a ∧ arcLen A a ≤ n ∧ a + Fin.ofNat n (arcLen A a) ∈ A ∧
      ∀ k, 1 ≤ k → k < arcLen A a → a + Fin.ofNat n k ∉ A := by
  dsimp only [arcLen]
  cases hfind : (List.range n).find? (fun k => decide (a + Fin.ofNat n (k + 1) ∈ A)) with
  | none =>
    dsimp only
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hnone := List.find?_eq_none.mp hfind
    refine ⟨hn, le_rfl, ?_, fun d hd1 hdn => ?_⟩
    · rwa [Fin.ofNat_self, add_zero]
    · have hfalse := hnone (d - 1) (List.mem_range.mpr (by omega))
      rwa [show d - 1 + 1 = d by omega, decide_eq_true_eq] at hfalse
  | some k =>
    dsimp only
    obtain ⟨hhit, as, bs, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp hfind
    have hk_lt : k < n :=
      List.mem_range.mp (hsplit ▸ List.mem_append_right as List.mem_cons_self)
    refine ⟨by omega, by omega, decide_eq_true_eq.mp hhit, fun d hd1 hdk => ?_⟩
    have hj_range : d - 1 ∈ List.range n := List.mem_range.mpr (by omega)
    rw [hsplit, List.mem_append, List.mem_cons] at hj_range
    have hj_as : d - 1 ∈ as := by
      rcases hj_range with hjas | hjk | hjbs
      · exact hjas
      · omega
      · exfalso
        have hpw : (as ++ k :: bs).Pairwise (· < ·) := hsplit ▸ List.pairwise_lt_range
        have hgt := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 (d - 1) hjbs
        omega
    have hnot := hbefore (d - 1) hj_as
    rwa [Bool.not_eq_true', decide_eq_false_iff_not, show d - 1 + 1 = d by omega] at hnot

theorem arcLen_eq_of_isFirst {n : ℕ} [NeZero n] {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A)
    {d : ℕ} (hd1 : 1 ≤ d) (hmem : a + Fin.ofNat n d ∈ A)
    (hmin : ∀ k, 1 ≤ k → k < d → a + Fin.ofNat n k ∉ A) :
    arcLen A a = d := by
  obtain ⟨ha1, _, hamem, hamin⟩ := arcLen_bounds_and_mem ha
  rcases lt_trichotomy (arcLen A a) d with hlt | heq | hgt
  · exact absurd hamem (hmin (arcLen A a) ha1 hlt)
  · exact heq
  · exact absurd hmem (hamin d hd1 hgt)

/-- Bounds and strict-minimality specification of `crHops uid s`. -/
theorem crHops_spec {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) (s : Fin n) :
    1 ≤ crHops uid s ∧ crHops uid s ≤ n ∧ uid s ≤ uid (s + Fin.ofNat n (crHops uid s)) ∧
      ∀ k, 1 ≤ k → k < crHops uid s → uid (s + Fin.ofNat n k) < uid s := by
  have hs : s ∈ Finset.univ.filter (fun j => uid s ≤ uid j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩
  obtain ⟨h1, hn, hmem, hmin⟩ := arcLen_bounds_and_mem hs
  refine ⟨h1, hn, (Finset.mem_filter.mp hmem).2, fun k hk1 hk2 => ?_⟩
  have hnot := hmin k hk1 hk2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
  exact hnot

/-- Under injective `uid`, node `s`'s token traverses all `n` hops iff `uid s` is globally
maximal. -/
theorem crHops_eq_n_iff_max {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) (s : Fin n) :
    crHops uid s = n ↔ ∀ j : Fin n, uid j ≤ uid s := by
  obtain ⟨h1, hn, hle, hlt⟩ := crHops_spec uid s
  constructor
  · intro heq j
    have hkj : s + Fin.ofNat n (j - s).val = j := by
      rw [Fin.ofNat_val_eq_self (j - s), add_sub_cancel]
    rcases eq_or_ne (j - s).val 0 with hk0 | hkne
    · have hjs : j = s := by rw [← hkj, hk0, Fin.ofNat_zero, add_zero]
      exact hjs ▸ le_rfl
    · exact le_of_lt (hkj ▸ hlt (j - s).val (by omega) (heq.symm ▸ (j - s).isLt))
  · intro hmax
    by_contra hne
    exact hne ((Cslib.ForMathlib.Fin.ofNat_eq_zero_iff_of_pos_le h1 hn).mp
      (add_eq_left.mp (huid (le_antisymm (hmax _) hle))))

/-- For any nonempty subset `A ⊆ Fin n`, the clockwise distances `arcLen A a` between consecutive
elements of `A` around the `n`-ring sum to `n`. -/
theorem sum_arcLen_eq {n : ℕ} [NeZero n] {A : Finset (Fin n)} (hA : A.Nonempty) :
    ∑ a ∈ A, arcLen A a = n := by
  have hex : ∀ x : Fin n, ∃ k : ℕ, x - Fin.ofNat n k ∈ A := fun x => by
    obtain ⟨a₀, ha₀⟩ := hA
    exact ⟨(x - a₀).val, by rwa [Fin.ofNat_val_eq_self (x - a₀), sub_sub_cancel]⟩
  let prevDist (x : Fin n) : ℕ := Nat.find (hex x)
  let prevNode (x : Fin n) : Fin n := x - Fin.ofNat n (prevDist x)
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (f := prevNode) fun x _ => Nat.find_spec (hex x)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  conv_rhs => rw [hpart]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha1, han, hamem, hamin⟩ := arcLen_bounds_and_mem ha
  have hfib : Finset.univ.filter (fun x : Fin n => prevNode x = a) =
      (Finset.range (arcLen A a)).image (fun k : ℕ => a + Fin.ofNat n k) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hprev
      refine ⟨prevDist x, by_contra fun hge => ?_, by rw [← hprev, add_comm, add_sub_cancel]⟩
      let d := prevDist x
      have hd_le : arcLen A a ≤ d := not_lt.mp hge
      have hcast : Fin.ofNat n d = Fin.ofNat n (arcLen A a) + Fin.ofNat n (d - arcLen A a) := by
        rw [Cslib.ForMathlib.Fin.ofNat_add_ofNat, Nat.add_sub_cancel' hd_le]
      have hx_sub : x - Fin.ofNat n (d - arcLen A a) = a + Fin.ofNat n (arcLen A a) := by
        have hx : x = a + Fin.ofNat n d := by rw [← hprev, sub_add_cancel]
        rw [hx, hcast, ← add_assoc, add_sub_cancel_right]
      exact Nat.find_min (hex x) (show d - arcLen A a < d by omega) (hx_sub ▸ hamem)
    · rintro ⟨k, hk_lt, rfl⟩
      let p := prevDist (a + Fin.ofNat n k)
      have hp_mem : a + Fin.ofNat n k - Fin.ofNat n p ∈ A := Nat.find_spec (hex _)
      have hpk : p = k := by
        rcases lt_trichotomy p k with hlt | heq | hgt
        · exfalso
          have hcast : Fin.ofNat n k = Fin.ofNat n (k - p) + Fin.ofNat n p := by
            rw [Cslib.ForMathlib.Fin.ofNat_add_ofNat, Nat.sub_add_cancel hlt.le]
          rw [hcast, ← add_assoc, add_sub_cancel_right] at hp_mem
          exact hamin (k - p) (by omega) (by omega) hp_mem
        · exact heq
        · exact absurd (by rwa [add_sub_cancel_right] : a + Fin.ofNat n k - Fin.ofNat n k ∈ A)
            (Nat.find_min (hex _) hgt)
      simp only [prevNode, show prevDist (a + Fin.ofNat n k) = k from hpk, add_sub_cancel_right]
  rw [hfib, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  exact (Cslib.ForMathlib.Fin.ofNat_eq_ofNat_iff_of_lt (by omega) (by omega)).mp (add_left_cancel h)

end Cslib.Distributed.RingElection
