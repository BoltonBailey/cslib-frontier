/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.Basic
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Direction 1 of Allender–Ogihara: `PL ⊆ (GapL > 0)`

Proves that every language in native unbounded-error probabilistic logarithmic space
(`Cslib.Complexity.PL`) is the strict positivity set of a `GapL` function
[AllenderOgihara1996].

## Main results

* `Cslib.Complexity.polyClock_le_pow_add_two`: polynomial-clock growth bound
  `polyClock d n ≤ (n + 2) ^ (2 * d + 1)`.
* `Cslib.Complexity.exists_GapL_of_mem_PL`: every `PL` language satisfies
  `∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < g a`.

## Implementation notes

* Given a clocked fair-coin logspace machine `M`, `plClockNQM M acceptAll` is a binary-choice
  `NondeterministicQueryMachine` replaying `M` on its compact configuration graph for
  `T = polyClock d |enc a|` steps.
* Compiling `plClockNQM` via `NondeterministicQueryMachine.exists_routines` places both
  `a ↦ M.acceptCoins (enc a) T` (`acceptAll = false`) and `a ↦ 2 ^ T` (`acceptAll = true`) in
  `SharpL enc` (`plClock_mem_SharpL`), so `2 * acceptCoins - 2 ^ T ∈ GapL enc`.

## References

* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
    _root_.Turing.MultiTapeNTM.ConfigurationGraph
  _root_.Turing.MultiTapePTM.ConfigurationGraph _root_.Turing.NondeterministicQueryMachine

/-- Polynomial-clock upper bound `polyClock d n ≤ (n + 2) ^ (2 * d + 1)` used to bound the
encoded register lengths of clocked compact-configuration query machines. -/
theorem polyClock_le_pow_add_two (d n : ℕ) :
    polyClock d n ≤ (n + 2) ^ (2 * d + 1) := by
  calc polyClock d n = 2 * (2 * (n + 1)) ^ d := rfl
    _ ≤ (n + 2) * ((n + 2) ^ 2) ^ d :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) d)
    _ = (n + 2) ^ (2 * d + 1) := by rw [← pow_mul, ← pow_succ']

private theorem length_encNat_polyClock_le (d n : ℕ) :
    (encNat (polyClock d n)).length ≤ (2 * d + 2) * (Nat.log2 n + 2) :=
  length_encNat_le_of_le_pow_add_two (polyClock_le_pow_add_two d n)

/-! ### Clocked compact-configuration replay query machine -/

/-- Registers of the clocked fair-coin compact-configuration replay query machine. -/
private structure PLClockState where
  /-- Compact configuration radix `(n + 2) ^ D`. -/
  radix : ℕ
  /-- Input length `n`. -/
  len : ℕ
  /-- Current compact configuration ID. -/
  id : ℕ
  /-- Remaining coin steps before halting. -/
  rem : ℕ

private enc_structure encPLClockState : PLClockState where
  radix : encNat, len : encNat, id : encNat, rem : encNat

/-- Initial register state of `plClockNQM` for a fair-coin machine `M` on input `w`. -/
private noncomputable def plClockStart {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (c d : ℕ) (w : List Bool) : PLClockState :=
  let B := radix (radixExponent State c) w.length
  ⟨B, w.length, startID M.toNTM B, polyClock d w.length⟩

/-- Binary-choice query machine that replays a fair-coin machine `M` on its compact configuration
graph for `rem` steps and accepts either on accepting halted IDs (`acceptAll = false`) or on all
halted branches (`acceptAll = true`). -/
private noncomputable def plClockNQM {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (acceptAll : Bool) :
    NondeterministicQueryMachine PLClockState where
  init := ⟨0, 0, 0, 0⟩
  query s := queryIndex (k := k) s.radix s.id
  next := fun (s, sym, bit) =>
    ⟨s.radix, s.len, coinSuccID M s.radix s.len s.id sym bit, s.rem - 1⟩
  halted s := decide (s.rem = 0)
  accept s := if acceptAll then true else bad (k := k) (State := State) s.radix s.len s.id

/-- Invariant preserved by replaying `n` coin bits on `plClockNQM` from state `s` to `t`. -/
private structure PLClockReplayInv (k : ℕ) (s t : PLClockState) (n : ℕ) : Prop where
  radix_eq : t.radix = s.radix
  len_eq : t.len = s.len
  id_lt : t.id < vertexBound (k := k) s.radix
  rem_eq : t.rem = s.rem - n

section PLClockProofs

variable {α : Type} {k : ℕ} {State : Type} [Fintype State]

private theorem plClockNQM_replay_inv (M : MultiTapePTM k Bool State) (acceptAll : Bool)
    (w : List Bool) (s : PLClockState) (hB : 0 < s.radix)
    (hid : s.id < vertexBound (k := k) s.radix) (bits : List Bool) :
    PLClockReplayInv k s ((plClockNQM M acceptAll).replay w bits s) bits.length := by
  induction bits generalizing s with
  | nil => exact ⟨rfl, rfl, hid, by simp⟩
  | cons bit bits ih =>
    rw [NondeterministicQueryMachine.replay_cons]
    by_cases h0 : s.rem = 0
    · have hrec := ih s hB hid
      rw [show (plClockNQM M acceptAll).step w s bit = s by
        simp [NondeterministicQueryMachine.step, plClockNQM, h0]]
      exact ⟨hrec.radix_eq, hrec.len_eq, hrec.id_lt, by simp [hrec.rem_eq, h0]⟩
    · have hst : (plClockNQM M acceptAll).step w s bit =
          ⟨s.radix, s.len, coinSuccID M s.radix s.len s.id w[queryIndex (k := k) s.radix s.id]? bit,
            s.rem - 1⟩ := by
        simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, plClockNQM, h0]
      rw [hst]
      have hrec := ih ⟨s.radix, s.len,
          coinSuccID M s.radix s.len s.id w[queryIndex (k := k) s.radix s.id]? bit, s.rem - 1⟩
          hB (coinSuccID_lt M hB _ _ _ _)
      exact ⟨hrec.radix_eq, hrec.len_eq, hrec.id_lt,
        by simpa [List.length_cons, Nat.sub_sub, Nat.add_comm] using hrec.rem_eq⟩

private theorem plClockNQM_replay_view (M : MultiTapePTM k Bool State) (acceptAll : Bool)
    {c : ℕ} {w : List Bool}
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (v : FiniteCfg k Bool State)
    (hv : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v)
    (rem : ℕ) (bits : List Bool) (hlen : bits.length ≤ rem) :
    (plClockNQM M acceptAll).replay w bits
        ⟨radix (radixExponent State c) w.length, w.length,
          vertexID (radix (radixExponent State c) w.length) v, rem⟩ =
      ⟨radix (radixExponent State c) w.length, w.length,
        vertexID (radix (radixExponent State c) w.length) (bits.foldl M.viewCoinStep v),
        rem - bits.length⟩ := by
  set B := radix (radixExponent State c) w.length
  induction bits generalizing v rem with
  | nil => simp [NondeterministicQueryMachine.replay]
  | cons bit bits ih =>
    simp only [List.length_cons] at hlen
    have hv' : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) (M.viewCoinStep v bit) :=
      hv.tail (MultiTapePTM.viewStep_toNTM_iff.mpr ⟨bit, rfl⟩)
    have hsucc : coinSuccID M B w.length (vertexID B v)
        w[queryIndex (k := k) B (vertexID B v)]? bit =
        vertexID B (M.viewCoinStep v bit) := by
      have h := coinSuccID_vertexID M bit (fits_of_runsInSpace c hs hv)
        (fits_of_runsInSpace c hs hv')
      rwa [input_of_reachable hv] at h
    have hne : rem ≠ 0 := by omega
    have hst : (plClockNQM M acceptAll).step w ⟨B, w.length, vertexID B v, rem⟩ bit =
        ⟨B, w.length, vertexID B (M.viewCoinStep v bit), rem - 1⟩ := by
      simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, plClockNQM,
        hne, hsucc]
    rw [NondeterministicQueryMachine.replay_cons, hst, List.foldl_cons]
    simpa only [List.length_cons, Nat.sub_sub, Nat.add_comm 1] using
      ih (M.viewCoinStep v bit) hv' (rem - 1) (by omega)

/-- Logspace routines for `plClockNQM M acceptAll`. -/
private theorem plClockNQM_exists_routines (M : MultiTapePTM k Bool State) (enc : α ↪ List Bool)
    (c d : ℕ) (acceptAll : Bool) :
    Nonempty (Routines (plClockNQM M acceptAll) (fun a => plClockStart M c d (enc a))
      enc (fun a => Nat.log2 (enc a).length + 1)) := by
  let Q := plClockNQM M acceptAll
  let start : α → PLClockState := fun a => plClockStart M c d (enc a)
  -- Certify each query-machine component (`query`, `next`, `halted`, `accept`, `start`).
  have hidS := budget_id (enc := encPLClockState) (.refl _)
  have hquery : ComputableInSpaceWithOutput Q.query encPLClockState encNat
      fun s => (encPLClockState s).length :=
    queryIndex_budget (k := k) (encPLClockState_radix_budget hidS) (encPLClockState_id_budget hidS)
  have hnext :
    ComputableInSpaceWithOutput Q.next (encProd encPLClockState encReadChoice) encPLClockState
      fun p => (encProd encPLClockState encReadChoice p).length := by
    have hs := fst encPLClockState encReadChoice
    have hrc := snd encPLClockState encReadChoice
    have := coinSuccID_budget M (encPLClockState_radix_budget hs)
      (encPLClockState_len_budget hs) (encPLClockState_id_budget hs) (fst' hrc) (snd' hrc)
    exact (by space : ComputableInSpaceWithOutput
      (fun p : PLClockState × Option Bool × Bool =>
        (⟨p.1.radix, p.1.len, coinSuccID M p.1.radix p.1.len p.1.id p.2.1 p.2.2,
          p.1.rem - 1⟩ : PLClockState))
      (encProd encPLClockState encReadChoice) encPLClockState
      fun p => (encProd encPLClockState encReadChoice p).length).of_enc_eq fun ⟨_, _, _⟩ => rfl
  have haccept : ComputableInSpaceWithOutput Q.accept encPLClockState encBool
      fun s => (encPLClockState s).length := by
    cases acceptAll
    · exact bad_budget (k := k) (State := State) (encPLClockState_radix_budget hidS)
        (encPLClockState_len_budget hidS) (encPLClockState_id_budget hidS)
    · exact budget_const true
  have hstart : ComputableInSpaceWithOutput start enc encPLClockState
      fun a => Nat.log2 (enc a).length + 1 := by
    have hlen := inputLength_inSpace enc
    have hB := radix_budget (radixExponent State c) hlen
    have := startID_budget M.toNTM hB
    space [start, plClockStart, polyClock]
  -- Bound the encoded length of every reachable state by `O(log₂ n)`.
  have hsize : ∃ K, ∀ a choices,
      (encPLClockState ((Q.withInit (start a)).run (enc a) choices)).length ≤
        K * (Nat.log2 (enc a).length + 1) := by
    set D := radixExponent State c
    set E := D * Fintype.card (Register k)
    refine ⟨16 * (D + E + 2 * d + 6), fun a choices => ?_⟩
    set n := (enc a).length
    have hinv := plClockNQM_replay_inv M acceptAll (enc a) (start a)
      (radix_pos D n) (startID_lt (card_succ_lt_radix c n)) choices
    have hBlen : (encNat (radix D n)).length ≤ (D + 1) * (Nat.log2 n + 2) :=
      length_encNat_le_of_le_pow_add_two le_rfl
    have hnlen : (encNat n).length ≤ 2 * (Nat.log2 n + 2) :=
      length_encNat_le_of_le_pow_add_two (d := 1) (by simp)
    have hidlen : (encNat (Q.replay (enc a) choices (start a)).id).length ≤
        (E + 1) * (Nat.log2 n + 2) :=
      length_encNat_le_of_le_pow_add_two (vertexBound_eq_pow (k := k) D n ▸ le_of_lt hinv.id_lt)
    have hremlen : (encNat (Q.replay (enc a) choices (start a)).rem).length ≤
        (2 * d + 2) * (Nat.log2 n + 2) :=
      (length_encNat_mono (hinv.rem_eq ▸ Nat.sub_le _ _)).trans (length_encNat_polyClock_le d n)
    have hrad : (Q.replay (enc a) choices (start a)).radix = radix D n := hinv.radix_eq
    have hlen_eq : (Q.replay (enc a) choices (start a)).len = n := hinv.len_eq
    change (encPLClockState (Q.replay (enc a) choices (start a))).length ≤ _
    simp only [encPLClockState_apply, encPLClockStateFields, length_encProd, hrad, hlen_eq]
    have hlog2 : Nat.log2 n + 2 ≤ 2 * (Nat.log2 n + 1) := by omega
    nlinarith
  exact Q.exists_routines hquery hnext (by space [Q, plClockNQM]) haccept start
    (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl) hstart hsize

/-- First-halting strings of `plClockNQM` are precisely the coin strings of length `s.rem`. -/
private theorem plClockNQM_firstHalting_iff (M : MultiTapePTM k Bool State) (acceptAll : Bool)
    (w : List Bool) (s : PLClockState) (hB : 0 < s.radix)
    (hid : s.id < vertexBound (k := k) s.radix) (bits : List Bool) :
    (plClockNQM M acceptAll).FirstHalting w bits s ↔ bits.length = s.rem := by
  have hrem (l : List Bool) :
      ((plClockNQM M acceptAll).replay w l s).rem = s.rem - l.length :=
    (plClockNQM_replay_inv M acceptAll w s hB hid l).rem_eq
  constructor
  · rintro ⟨hh, hprop⟩
    have hge : s.rem ≤ bits.length := by
      have h0 := of_decide_eq_true hh
      rw [hrem] at h0
      omega
    by_contra hne
    have hfalse :
        decide (((plClockNQM M acceptAll).replay w (bits.take s.rem) s).rem = 0) = false :=
      hprop s.rem (by omega)
    rw [hrem, List.length_take_of_le hge, Nat.sub_self] at hfalse
    simp at hfalse
  · intro hlen
    refine ⟨?_, fun j hj => ?_⟩
    · change decide (((plClockNQM M acceptAll).replay w bits s).rem = 0) = true
      rw [decide_eq_true_eq, hrem, hlen, Nat.sub_self]
    · change decide (((plClockNQM M acceptAll).replay w (bits.take j) s).rem = 0) = false
      rw [decide_eq_false_iff_not, hrem, List.length_take_of_le (by omega)]
      omega

end PLClockProofs

/-- Both `a ↦ M.acceptCoins (enc a) (polyClock d |enc a|)` (`acceptAll = false`) and
`a ↦ 2 ^ polyClock d |enc a|` (`acceptAll = true`) lie in `SharpL enc`. -/
private theorem plClock_mem_SharpL {α : Type} {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapePTM k Bool State) {enc : α ↪ List Bool} {c d : ℕ}
    (hlog : M.RunsInLogSpace enc c d) (acceptAll : Bool) :
    (fun a => if acceptAll then 2 ^ polyClock d (enc a).length
      else M.acceptCoins (enc a) (polyClock d (enc a).length)) ∈ SharpL enc := by
  classical
  let := Fintype.ofFinite State
  let Q := plClockNQM M acceptAll
  let start : α → PLClockState := fun a => plClockStart M c d (enc a)
  -- Compile `plClockNQM` to a native counting machine with polynomial all-branches clock.
  obtain ⟨R⟩ := plClockNQM_exists_routines M enc c d acceptAll
  have hhalt : ∀ a, (Q.withInit (start a)).HaltsWithin (enc a) (polyClock d (enc a).length) := by
    intro a choices hlen
    have hrem := (plClockNQM_replay_inv M acceptAll (enc a) (start a) (radix_pos _ _)
      (startID_lt (card_succ_lt_radix c (enc a).length)) choices).rem_eq
    change decide ((Q.replay (enc a) choices (start a)).rem = 0) = true
    rw [decide_eq_true_eq, hrem, hlen]
    simp [start, plClockStart]
  obtain ⟨L, d', hLd'⟩ := R.exists_logSpace_polyClock hhalt
  let : Finite R.SI := R.finiteI
  let : ∀ b, Finite (R.SP b) := R.finiteP
  let : Finite R.SF := R.finiteF
  refine ⟨R.k, Native.State R.SI R.SP R.SF, inferInstance,
    Native.countingMachine R.I R.P R.F R.C, L, fun a => ?_⟩
  have ⟨hspace, hclock⟩ := hLd' a
  have hntm := Native.toNTM_countingMachine R.I R.P R.F R.C
  have hcfg : Cfg.init (Native.countingMachine R.I R.P R.F R.C).initial (enc a) =
      R.machine.initCfg (enc a) := congrArg (·.initCfg (enc a)) hntm
  refine ⟨hntm.symm ▸ hspace, polyClock d' (enc a).length,
    hcfg ▸ Native.countingMachine_haltsWithin R.I R.P R.F R.C hclock, ?_⟩
  -- Identify the accepting first-halting coin strings with accepting `Fin T → Bool` vectors.
  have hcnt := hcfg ▸ R.acceptCount_eq_encard_firstHalting a hclock
  set T := polyClock d (enc a).length
  set B := radix (radixExponent State c) (enc a).length
  have hfirst_iff : ∀ bits, Q.FirstHalting (enc a) bits (start a) ↔ bits.length = T :=
    plClockNQM_firstHalting_iff M acceptAll (enc a) (start a) (radix_pos _ _)
      (startID_lt (card_succ_lt_radix c _))
  have hacc_iff (w : Fin T → Bool) :
      Q.accept (Q.replay (enc a) (List.ofFn w) (start a)) = true ↔
        if acceptAll then True
        else ((M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).Halted ∧
          (M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).output = [true]) := by
    have hrep := plClockNQM_replay_view M acceptAll (hlog.runsInSpace a)
      (M.toNTM.initView (enc a)) .refl T (List.ofFn w) (by simp)
    have hst : start a = ⟨B, (enc a).length, vertexID B (M.toNTM.initView (enc a)), T⟩ := by
      simp [start, plClockStart, B, T, vertexID_init]
    rw [hst, hrep]
    cases acceptAll
    · simp only [Bool.false_eq_true, ↓reduceIte, Q, plClockNQM]
      have hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView (enc a))
          ((List.ofFn w).foldl M.viewCoinStep (M.toNTM.initView (enc a))) :=
        MultiTapePTM.reflTransGen_viewStep_toNTM_iff.mpr ⟨List.ofFn w, rfl⟩
      have hbad := bad_vertexID (k := k) (fits_of_runsInSpace c (hlog.runsInSpace a) hreach)
      rw [input_of_reachable hreach] at hbad
      exact hbad.trans (MultiTapePTM.stepCoins_accepts_iff_foldl_viewCoinStep (enc a) _).symm
    · simp [Q, plClockNQM]
  have hset : {bits : List Bool | Q.FirstHalting (enc a) bits (start a) ∧
      Q.accept (Q.replay (enc a) bits (start a)) = true} =
      Set.image List.ofFn
        ((Finset.univ.filter fun w : Fin T → Bool =>
          if acceptAll then True
          else ((M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).Halted ∧
            (M.stepCoins (List.ofFn w) (M.toNTM.initCfg (enc a))).output = [true])) :
          Set (Fin T → Bool)) := by
    ext bits
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, hfirst_iff]
    constructor
    · rintro ⟨hlen, hacc⟩
      let w : Fin T → Bool := fun i => bits[i.val]'(by omega)
      have hw : List.ofFn w = bits := List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [w]
      exact ⟨w, (hacc_iff w).mp (hw.symm ▸ hacc), hw⟩
    · rintro ⟨w, hw_acc, rfl⟩
      exact ⟨List.length_ofFn, (hacc_iff w).mpr hw_acc⟩
  rw [hset, List.ofFn_injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
    Nat.cast_inj] at hcnt
  rw [hcnt]
  cases acceptAll
  · simp only [Bool.false_eq_true, ↓reduceIte, MultiTapePTM.acceptCoins, T]
  · simp [T]

/-- **Direction 1 of Allender–Ogihara (`PL ⊆ (GapL > 0)`)**: every language in native
probabilistic logspace `PL` is the positivity set of a `GapL` function
[AllenderOgihara1996]. -/
theorem exists_GapL_of_mem_PL {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ PL enc) :
    ∃ g ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < g a := by
  obtain ⟨k, State, hfin, M, c, d, hlog, hiff⟩ := exists_polyClock_of_mem_PL hA
  have hacc : (fun a => M.acceptCoins (enc a) (polyClock d (enc a).length)) ∈ SharpL enc := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using plClock_mem_SharpL M hlog false
  have hpow : (fun a => 2 ^ polyClock d (enc a).length) ∈ SharpL enc := by
    simpa only [↓reduceIte] using plClock_mem_SharpL M hlog true
  refine ⟨fun a => ((M.acceptCoins (enc a) (polyClock d (enc a).length) +
        M.acceptCoins (enc a) (polyClock d (enc a).length) : ℕ) : ℤ) -
      (2 ^ polyClock d (enc a).length : ℕ),
    GapL.natCast_sub_natCast_mem (SharpL.add_mem hacc hacc) hpow, fun a => ?_⟩
  rw [hiff a]
  simp only [Nat.cast_add, sub_pos]
  omega

end Cslib.Complexity
