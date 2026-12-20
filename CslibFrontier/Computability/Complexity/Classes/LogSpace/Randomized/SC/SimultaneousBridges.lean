/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Simultaneous time-space bridges for `QueryMachine` simulation

Simultaneous time-space composition tools supporting Nisan's `BPL ⊆ SC²` simulation:
1. Configuration counting upgrades any `ComputableInSpaceWithOutput` certificate to a simultaneous
   `ComputableInOWithOutput` certificate with time `((|encIn a| + 2) * 2 ^ (K * S a))` and space
   `S a`,
   retaining the exact same realizing machine (`computableInSpace_exists_inO_two_pow`).
2. Multi-pass fold simulation (`ComputableInTimeAndSpace.multiPassFold`) simulates a non-emitting
   `Turing.QueryMachine` on a read-only input tape in simultaneous time
   `O(Ti a + R a + time a * (|enc a| + 1) * (R a + L a ^ 2 + 1))` and space
   `O(Si a + Q a + L a)` (`queryMachine_computableInOFrom`).

## Main definitions

* `Cslib.Complexity.NisanSC.QueryMachineStepBound`: bundled per-step bound on query, halting, and
  pre-halting transition costs of a `QueryMachine`.

## Main results

* `Cslib.Complexity.NisanSC.computableInSpace_exists_inO_two_pow`: simultaneous exponential-time
  upgrade of a space-bounded computation by configuration counting.
* `Cslib.Complexity.NisanSC.queryMachine_computableInOFrom`: simultaneous time-space simulation
  of a non-emitting `QueryMachine` via `multiPassFold`.

## Implementation notes

The multi-pass simulation threads `QueryMachine.Simulation.PassState σ`
through `ComputableInTimeAndSpace.multiPassFold` using a trivial single-bit `InputReader`.
Per-step cost bounds are packaged in `QueryMachineStepBound` rather than nested conjunctions so
callers avoid positional projections and inline `let` bindings in theorem statements.
-/

public section

namespace Cslib.Complexity.NisanSC

open _root_.Turing _root_.Turing.MultiTapeTM

/-- Per-step upper bound `B` on the query, halting, and pre-halting transition costs of a
`QueryMachine` at state `s` on input `w`. -/
structure QueryMachineStepBound {σ : Type} (M : QueryMachine σ)
    (fq fh : σ → ℕ) (fn : σ × Option Bool → ℕ)
    (w : List Bool) (s : σ) (active : Prop) (B : ℕ) : Prop where
  /-- Cost bound on `M.query s`. -/
  query_le : fq s ≤ B
  /-- Cost bound on `M.halted s`. -/
  halted_le : fh s ≤ B
  /-- Cost bound on `M.next (s, M.read w s)` when `active` holds (before halting). -/
  next_le : active → fn (s, M.read w s) ≤ B

/-- Configuration counting upgrades any `ComputableInSpaceWithOutput` certificate to a simultaneous
`ComputableInOWithOutput` certificate with time `((encIn a).length + 2) * 2 ^ (K * S a)` and space
`S a`,
retaining the exact same realizing machine. -/
theorem computableInSpace_exists_inO_two_pow {α β : Type*}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β} {S : α → ℕ}
    (h : ComputableInSpaceWithOutput f encIn encOut S) :
    ∃ K : ℕ, ComputableInOWithOutput f encIn encOut
      (fun a => ((encIn a).length + 2) * 2 ^ (K * S a)) S := by
  obtain ⟨t, cs, ⟨k, State, hfin, tm, htm⟩, hout⟩ := h
  let := Fintype.ofFinite State
  set B := storageBoundBase Bool State k
  set E := storageBoundExp Bool k
  set K := E * cs
  set C := max (B * 2 ^ K) cs
  refine ⟨K, C, ⟨k, State, hfin, tm, fun a => ?_⟩,
    fun a => (hout a).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  obtain ⟨hcomp, htime, hspace⟩ := (htm a).of_card
  refine ⟨hcomp, htime.mono ?_, hspace.mono (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  -- Bound the configuration-counting clock `storageBound` by `(B * 2 ^ K) * 2 ^ (K * S a)`.
  have hsb : storageBound Bool State k (cs * (S a + 1)) ≤ B * 2 ^ (E * (cs * (S a + 1))) :=
    storageBound_le_base_mul_pow _
  have hexp : E * (cs * (S a + 1)) = K + K * S a := by
    dsimp only [K]
    ring
  rw [hexp, pow_add] at hsb
  have hmul : ((encIn a).length + 2) * storageBound Bool State k (cs * (S a + 1)) ≤
      (B * 2 ^ K) * (((encIn a).length + 2) * 2 ^ (K * S a)) := by
    calc ((encIn a).length + 2) * storageBound Bool State k (cs * (S a + 1))
        ≤ ((encIn a).length + 2) * (B * (2 ^ K * 2 ^ (K * S a))) :=
          Nat.mul_le_mul_left _ hsb
      _ = (B * 2 ^ K) * (((encIn a).length + 2) * 2 ^ (K * S a)) := by ring
  exact hmul.trans (Nat.mul_le_mul (le_max_left _ _) (Nat.le_succ _))

section PassSimulation

variable {σ : Type} {encS : σ ↪ List Bool}

private theorem queryMachine_passNext_inO (M : QueryMachine σ) {Tq Sq : σ → ℕ}
    (hquery : ComputableInOWithOutput M.query encS encNat Tq Sq) :
    ComputableInOWithOutput (QueryMachine.Simulation.passNext M)
      (encProd (QueryMachine.Simulation.encPass encS) encBool)
      (QueryMachine.Simulation.encPass encS)
      (fun p => Tq p.1.state + ((QueryMachine.Simulation.encPass encS p.1).length + 1) ^ 2)
      (fun p => Sq p.1.state + (QueryMachine.Simulation.encPass encS p.1).length) := by
  open QueryMachine.Simulation in
  let encP := encPass encS
  let encIn := encProd encP encBool
  -- Decompose the pass state and input bit, then reassemble `passNext M`.
  have hq1 : ComputableInOWithOutput Prod.fst encIn encP (fun p => (encIn p).length)
      (fun p => (encIn p).length) := ComputableInOWithOutput.fst encP encBool
  have hs := (encPass_state_inO encS).comp_linear hq1
  have hpos := (encPass_pos_inO encS).comp_linear hq1
  have hfd := (encPass_fetched_inO encS).comp_linear hq1
  have hb := ComputableInOWithOutput.snd encP encBool
  have hpos1 := ComputableInOWithOutput.natSucc.comp hpos
  have hq := hquery.comp hs
  have heq :=
    (ComputableInOWithOutput.of_linear ComputableInDegree.natEq).comp_linear (hpos.prod hq)
  have hsome := (ComputableInOWithOutput.of_linear
    (ComputableInDegree.optionSome (enc₁ := encBool)
      (enc := encSilentOption encBool))).comp_linear hb
  have hopt := heq.ite hsome hfd
  have hall := encPass_mk_inO encS hs hpos1 hopt
  have hlen_in (p : PassState σ × Bool) :
      (encIn p).length = 2 * (encPass encS p.1).length + 2 := by
    simp only [encIn, encP, length_encProd, encBool_apply, List.length_singleton]
  -- Charge the linear and quadratic overhead against `Tq` / `Sq` and `|encPass|`.
  refine hall.mono 20 (fun p => ?_) (fun p => ?_)
  · have hpos_le := encPass_pos_length_le encS p.1
    have hsq1 : ((encNat p.1.pos).length + 1) ^ 2 ≤ ((encPass encS p.1).length + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hpos_le 1) 2
    have hlin : (encPass encS p.1).length + 1 ≤ ((encPass encS p.1).length + 1) ^ 2 :=
      Nat.le_self_pow two_ne_zero _
    dsimp only [Function.comp_apply]
    change (encIn p).length + ((encIn p).length + ((encNat p.1.pos).length + 1) ^ 2 +
      ((encIn p).length + ((encIn p).length + Tq p.1.state) +
        if decide (p.1.pos = M.query p.1.state) = true then
          (encIn p).length else (encIn p).length)) ≤ _
    rw [hlen_in p]
    split_ifs <;> omega
  · have hpos_le := encPass_pos_length_le encS p.1
    dsimp only [Function.comp_apply]
    change (encIn p).length + ((encIn p).length + ((encNat p.1.pos).length + 1) +
      ((encIn p).length + ((encIn p).length + Sq p.1.state) +
        if decide (p.1.pos = M.query p.1.state) = true then
          (encIn p).length else (encIn p).length)) ≤ _
    rw [hlen_in p]
    split_ifs <;> omega

private theorem queryMachine_passEnd_inO (M : QueryMachine σ)
    {Tn Sn : σ × Option Bool → ℕ} {Th Sh : σ → ℕ}
    (hnext : ComputableInOWithOutput M.next (QueryMachine.encStateRead encS) encS Tn Sn)
    (hhalted : ComputableInOWithOutput M.halted encS encBool Th Sh) :
    ComputableInOWithOutput (QueryMachine.Simulation.passEnd M)
      (QueryMachine.Simulation.encPass encS) (QueryMachine.Simulation.encPass encS)
      (fun q => Th q.state + (if M.halted q.state then 0 else Tn (q.state, q.fetched)) +
        (QueryMachine.Simulation.encPass encS q).length)
      (fun q => Sh q.state + (if M.halted q.state then 0 else Sn (q.state, q.fetched)) +
        (QueryMachine.Simulation.encPass encS q).length) := by
  open QueryMachine.Simulation in
  let encP := encPass encS
  have hs := encPass_state_inO encS
  have hfd := encPass_fetched_inO encS
  have hh := hhalted.comp hs
  have hn := hnext.comp (hs.prod hfd)
  have hst := hh.ite hs hn
  refine (encPass_mk_inO encS hst
    (ComputableInOWithOutput.constZero (encIn := encP) (encMid := encNat) 0)
    (ComputableInOWithOutput.constZero (encIn := encP) (encMid := encSilentOption encBool)
      (none : Option Bool))).mono 6 (fun q => ?_) (fun q => ?_) <;>
    (dsimp only [Function.comp_apply, encP]
     split_ifs <;> omega)

private theorem queryMachine_passCont_inO (M : QueryMachine σ) {Th Sh : σ → ℕ}
    (hhalted : ComputableInOWithOutput M.halted encS encBool Th Sh) :
    ComputableInOWithOutput (QueryMachine.Simulation.passCont M)
      (QueryMachine.Simulation.encPass encS) encBool
      (fun q => Th q.state + (QueryMachine.Simulation.encPass encS q).length)
      (fun q => Sh q.state + (QueryMachine.Simulation.encPass encS q).length) :=
  ((hhalted.comp (QueryMachine.Simulation.encPass_state_inO encS)).not').mono 2
    (fun _ => by omega) (fun _ => by omega)

private theorem queryMachine_passFinish_inO (M : QueryMachine σ) {Tf Sf : σ → ℕ}
    (hfinish : ComputableInOWithOutput M.finish encS encBits Tf Sf) :
    ComputableInOWithOutput (QueryMachine.Simulation.passFinish M)
      (QueryMachine.Simulation.encPass encS) encBits
      (fun q => Tf q.state + (QueryMachine.Simulation.encPass encS q).length)
      (fun q => Sf q.state + (QueryMachine.Simulation.encPass encS q).length) :=
  (hfinish.comp (QueryMachine.Simulation.encPass_state_inO encS)).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- Trivial single-bit `InputReader` for feeding an encoded bit string into `multiPassFold`. -/
private def boolInputReader : InputReader Bool Unit :=
  ⟨(), fun _ b => (none, some b)⟩

/-- Unified pass-end time/space bound for `passEnd M` + `passCont M` on pass `i < time`. -/
private theorem queryMachine_passEnd_bound (M : QueryMachine σ) (w : List Bool) (start : σ)
    (fh : σ → ℕ) (fn : σ × Option Bool → ℕ)
    (q p1 : QueryMachine.Simulation.PassState σ) (c0 cPN cC K B Lval i : ℕ)
    (hK : c0 + 8 * (cPN + cC) ≤ K)
    (hst : q = ⟨M.runFrom w start i, w.length, M.read w (M.runFrom w start i)⟩)
    (hp1 : p1 = ⟨M.runFrom w start (i + 1), 0, none⟩)
    (hlq : (QueryMachine.Simulation.encPass encS q).length ≤ 8 * Lval)
    (hlp : (QueryMachine.Simulation.encPass encS p1).length ≤ 8 * Lval)
    (hfh0 : fh (M.runFrom w start i) ≤ B)
    (hfh1 : fh (M.runFrom w start (i + 1)) ≤ B)
    (hfn : fn (M.runFrom w start i, M.read w (M.runFrom w start i)) ≤ B) :
    c0 + cPN * (fh q.state + (if M.halted q.state then 0 else fn (q.state, q.fetched)) +
          (QueryMachine.Simulation.encPass encS q).length + 1) +
      cC * (fh p1.state + (QueryMachine.Simulation.encPass encS p1).length + 1) ≤
      K * (B + Lval + 1) := by
  subst hst
  subst hp1
  dsimp only
  have hPN_bd : cPN * (fh (M.runFrom w start i) +
      (if M.halted (M.runFrom w start i) then 0 else
        fn (M.runFrom w start i, M.read w (M.runFrom w start i))) +
      (QueryMachine.Simulation.encPass encS
        ⟨M.runFrom w start i, w.length, M.read w (M.runFrom w start i)⟩).length + 1) ≤
      8 * cPN * (B + Lval + 1) :=
    (Nat.mul_le_mul_left cPN (by split_ifs <;> omega : _ ≤ 8 * (B + Lval + 1))).trans_eq (by ring)
  have hC_bd : cC * (fh (M.runFrom w start (i + 1)) +
      (QueryMachine.Simulation.encPass encS ⟨M.runFrom w start (i + 1), 0, none⟩).length + 1) ≤
      8 * cC * (B + Lval + 1) :=
    (Nat.mul_le_mul_left cC (by omega : _ ≤ 8 * (B + Lval + 1))).trans_eq (by ring)
  have h0_bd : c0 ≤ c0 * (B + Lval + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hsum : c0 + 8 * cPN * (B + Lval + 1) + 8 * cC * (B + Lval + 1) ≤
      (c0 + 8 * (cPN + cC)) * (B + Lval + 1) :=
    (by omega : _ ≤ c0 * (B + Lval + 1) + 8 * cPN * (B + Lval + 1) +
      8 * cC * (B + Lval + 1)).trans_eq (by ring)
  exact (Nat.add_le_add (Nat.add_le_add_left hPN_bd c0) hC_bd).trans
    (hsum.trans (Nat.mul_le_mul_right _ hK))

private theorem mul_le_mul_succ_of_le {cm a b c Z : ℕ} (h : a ≤ b * Z) (hbc : b ≤ c) :
    cm * a ≤ (cm * c + 1) * Z :=
  (Nat.mul_le_mul_left cm (h.trans (Nat.mul_le_mul_right Z hbc))).trans
    ((Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul_right Z (Nat.le_succ _)))

/-- Combined leading constant for the `multiPassFold` time and space bounds. -/
private def multiPassConst (cm cI cF K_t K_s : ℕ) : ℕ :=
  cm * (cI + 10 * cF + K_t + K_s + 20) + 1

/-- Arithmetic upper bound for the `multiPassFold` total time cost. -/
private theorem queryMachine_multiPass_time_bound
    (cm cI cF K_t K_s Ti R L m time Tf lenP : ℕ)
    (htime : 1 ≤ time) (hL : 1 ≤ L) (hlp : lenP ≤ 8 * L) (htf : Tf ≤ R) :
    cm * (cI * (Ti + m + 1) + cF * (Tf + lenP + 1) +
        time * (m + (m + 1) * (K_t * (R + L ^ 2 + 1) + 8 * L + 1))) ≤
      multiPassConst cm cI cF K_t K_s * (Ti + R + time * (m + 1) * (R + L ^ 2 + 1) + 1) := by
  have hLsq : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero _
  have hlen_m : m ≤ time * (m + 1) * (R + L ^ 2 + 1) :=
    (Nat.le_succ m).trans ((Nat.le_mul_of_pos_left _ htime).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  -- Absorb the finish cost and per-pass overhead into multiples of `R + L^2 + 1`.
  have hF_bd : cF * (Tf + lenP + 1) ≤ 10 * cF * (R + L ^ 2 + 1) := by
    calc cF * (Tf + lenP + 1) ≤ cF * (10 * (R + L ^ 2 + 1)) := Nat.mul_le_mul_left cF (by omega)
      _ = 10 * cF * (R + L ^ 2 + 1) := by ring
  have hRL_le : R + L ^ 2 + 1 ≤ time * (m + 1) * (R + L ^ 2 + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos htime (Nat.succ_pos _))
  have hinner : m + (m + 1) * (K_t * (R + L ^ 2 + 1) + 8 * L + 1) ≤
      (K_t + 10) * ((m + 1) * (R + L ^ 2 + 1)) := by
    have h1 : K_t * (R + L ^ 2 + 1) + 8 * L + 1 ≤ (K_t + 9) * (R + L ^ 2 + 1) := by
      rw [Nat.add_mul]
      omega
    have h2 : m ≤ (m + 1) * (R + L ^ 2 + 1) :=
      (Nat.le_succ m).trans (Nat.le_mul_of_pos_right _ (by omega))
    calc _ ≤ (m + 1) * (R + L ^ 2 + 1) + (m + 1) * ((K_t + 9) * (R + L ^ 2 + 1)) :=
          Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)
      _ = (K_t + 10) * ((m + 1) * (R + L ^ 2 + 1)) := by ring
  have hpasses : time * (m + (m + 1) * (K_t * (R + L ^ 2 + 1) + 8 * L + 1)) ≤
      (K_t + 10) * (time * (m + 1) * (R + L ^ 2 + 1)) :=
    (Nat.mul_le_mul_left _ hinner).trans_eq (by ring)
  -- Collect all three terms against the combined envelope `Z`.
  set Z := Ti + R + time * (m + 1) * (R + L ^ 2 + 1) + 1
  have hI1 : cI * (Ti + m + 1) ≤ cI * Z := Nat.mul_le_mul_left cI (by omega)
  have hF1 : 10 * cF * (R + L ^ 2 + 1) ≤ 10 * cF * Z := Nat.mul_le_mul_left (10 * cF) (by omega)
  have hP1 : (K_t + 10) * (time * (m + 1) * (R + L ^ 2 + 1)) ≤ (K_t + 10) * Z :=
    Nat.mul_le_mul_left (K_t + 10) (by omega)
  refine mul_le_mul_succ_of_le (b := cI + 10 * cF + K_t + 10) ?_ (by omega)
  calc _ ≤ cI * Z + 10 * cF * Z + (K_t + 10) * Z :=
        Nat.add_le_add (Nat.add_le_add hI1 (hF_bd.trans hF1)) (hpasses.trans hP1)
    _ = (cI + 10 * cF + K_t + 10) * Z := by ring

/-- Arithmetic upper bound for the `multiPassFold` total space cost. -/
private theorem queryMachine_multiPass_space_bound
    (cm cI cF K_t K_s Si Q L Sf lenP : ℕ) (hlp : lenP ≤ 8 * L) (hsf : Sf ≤ Q) :
    cm * (cI * (Si + 1) + cF * (Sf + lenP + 1) + K_s * (Q + L + 1) + 8 * L + 1) ≤
      multiPassConst cm cI cF K_t K_s * (Si + Q + L + 1) := by
  set W := Si + Q + L + 1
  have hF_bd : cF * (Sf + lenP + 1) ≤ 10 * cF * W := by
    calc cF * (Sf + lenP + 1) ≤ cF * (10 * W) := Nat.mul_le_mul_left cF (by omega)
      _ = 10 * cF * W := by ring
  have hI1 : cI * (Si + 1) ≤ cI * W := Nat.mul_le_mul_left cI (by omega)
  have hS1 : K_s * (Q + L + 1) ≤ K_s * W := Nat.mul_le_mul_left K_s (by omega)
  refine mul_le_mul_succ_of_le (b := cI + 10 * cF + K_s + 9) ?_ (by omega)
  have h8 : 8 * L + 1 ≤ 9 * W := by omega
  calc _ ≤ cI * W + 10 * cF * W + K_s * W + 9 * W := by omega
    _ = (cI + 10 * cF + K_s + 9) * W := by ring

/-- Pass-state encoding length bound during a query-machine multi-pass run. -/
private theorem queryMachine_encPass_len_le (M : QueryMachine σ) (w : List Bool) (start : σ)
    {time L : ℕ} (hlog : Nat.log2 w.length + 1 ≤ L)
    (hsize : ∀ t ≤ time, (encS (M.runFrom w start t)).length ≤ L)
    {i j : ℕ} (hi : i ≤ time) (hj : j ≤ w.length) :
    (QueryMachine.Simulation.encPass encS (streamState
      (passState ⟨start, 0, none⟩ (QueryMachine.Simulation.passNext M)
        (QueryMachine.Simulation.passEnd M) w i)
      (QueryMachine.Simulation.passNext M) w j)).length ≤ 8 * L := by
  open QueryMachine.Simulation in
  have hP : passState ⟨start, 0, none⟩ (passNext M) (passEnd M) w i =
      ⟨M.runFrom w start i, 0, none⟩ := passState_eq { M with init := start } w i
  rw [hP, streamState_passNext M _ _ hj]
  refine (length_encPass_le encS _).trans ?_
  have h1 := hsize i hi
  have h2 := (length_encNat_le_log2 hj).trans hlog
  dsimp only at h2 ⊢
  omega

/-- Per-bit `passNext` time and space bounds for `multiPassFold`. -/
private theorem queryMachine_passNext_bounds (q : QueryMachine.Simulation.PassState σ)
    {Tq Sq : σ → ℕ} (cN cE K R Q L : ℕ) (hK : 81 * cN + cE ≤ K) (hL : 1 ≤ L)
    (hlq : (QueryMachine.Simulation.encPass encS q).length ≤ 8 * L)
    (hRq : Tq q.state ≤ R) (hQq : Sq q.state ≤ Q) :
    (cN * (Tq q.state + ((QueryMachine.Simulation.encPass encS q).length + 1) ^ 2 + 1) + cE ≤
        K * (R + L ^ 2 + 1)) ∧
    (cN * (Sq q.state + (QueryMachine.Simulation.encPass encS q).length + 1) + 0 ≤
        K * (Q + L + 1)) := by
  constructor
  · have hsq : ((QueryMachine.Simulation.encPass encS q).length + 1) ^ 2 ≤ 81 * L ^ 2 :=
      (Nat.pow_le_pow_left (by omega : _ ≤ 9 * L) 2).trans_eq (by ring)
    have h1 : cN * (Tq q.state + ((QueryMachine.Simulation.encPass encS q).length + 1) ^ 2 + 1) ≤
        81 * cN * (R + L ^ 2 + 1) :=
      (Nat.mul_le_mul_left cN (by omega : _ ≤ 81 * (R + L ^ 2 + 1))).trans_eq (by ring)
    have h2 : cE ≤ cE * (R + L ^ 2 + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (Nat.add_le_add h1 h2).trans
      ((Nat.add_mul ..).symm.le.trans (Nat.mul_le_mul_right _ hK))
  · have h1 : cN * (Sq q.state + (QueryMachine.Simulation.encPass encS q).length + 1) ≤
        81 * cN * (Q + L + 1) :=
      (Nat.mul_le_mul_left cN (by omega : _ ≤ 81 * (Q + L + 1))).trans_eq (by ring)
    exact (Nat.add_zero _).le.trans
      (h1.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ cE).trans hK)))

/-- Pass-continuation and flattened-output identities for a non-emitting query machine. -/
private theorem queryMachine_pass_output (M : QueryMachine σ)
    (hemit : ∀ p, M.emit p = []) (w : List Bool) (start : σ) (time : ℕ) (htime_pos : 1 ≤ time)
    (hhalt : M.halted (M.runFrom w start time) = true)
    (hpre : ∀ t < time, M.halted (M.runFrom w start t) = false) :
    (∀ i ≤ time - 1, QueryMachine.Simulation.passCont M
      (passState ⟨start, 0, none⟩ (QueryMachine.Simulation.passNext M)
        (QueryMachine.Simulation.passEnd M) w (i + 1)) = decide (i < time - 1)) ∧
    M.outputFrom w start time =
      ((List.range (time - 1 + 1)).map fun i =>
        streamEmit (QueryMachine.Simulation.passNext M) (fun _ => encBits ([] : List Bool))
          (passState ⟨start, 0, none⟩ (QueryMachine.Simulation.passNext M)
            (QueryMachine.Simulation.passEnd M) w i) w ++
        encBits ([] : List Bool)).flatten ++
      encBits (QueryMachine.Simulation.passFinish M
        (passState ⟨start, 0, none⟩ (QueryMachine.Simulation.passNext M)
          (QueryMachine.Simulation.passEnd M) w (time - 1 + 1))) := by
  open QueryMachine.Simulation in
  have hP (i : ℕ) : passState ⟨start, 0, none⟩ (passNext M) (passEnd M) w i =
      ⟨M.runFrom w start i, 0, none⟩ := passState_eq { M with init := start } w i
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hP, passCont]
    by_cases hlt : i < time - 1
    · simp only [hpre (i + 1) (by omega), Bool.not_false, hlt, decide_true]
    · have hi1 : i + 1 = time := by omega
      rw [hi1, hhalt]
      simp only [Bool.not_true, hlt, decide_false]
  · rw [QueryMachine.outputFrom_eq_finish_of_emit_nil _ _ hemit, Nat.sub_add_cancel htime_pos,
      hP, passFinish]
    simp only [encBits_apply, streamEmit_const_nil, List.nil_append, List.map_const',
      List.flatten_replicate_nil]

/-- Package the `multiPassFold` output certificate into `ComputableInOWithOutput`. -/
private theorem queryMachine_multiPass_finish {α β : Type}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    (M : QueryMachine σ) {start : α → σ} {f : α → β} {Ti Si : α → ℕ}
    {Tf Sf : σ → ℕ} (time R Q L : α → ℕ) (cm cI cF K : ℕ)
    (hkey : ComputableInTimeAndSpace f enc encOut
      (fun x => cm * (cI * (Ti x + (enc x).length + 1) +
        cF * (Tf (passState ⟨start x, 0, none⟩ (QueryMachine.Simulation.passNext M)
            (QueryMachine.Simulation.passEnd M) (enc x) (time x - 1 + 1)).state +
          (QueryMachine.Simulation.encPass encS (passState ⟨start x, 0, none⟩
            (QueryMachine.Simulation.passNext M) (QueryMachine.Simulation.passEnd M) (enc x)
            (time x - 1 + 1))).length + 1) +
        (time x - 1 + 1) * ((enc x).length + ((enc x).length + 1) *
          (K * (R x + L x ^ 2 + 1) + 8 * L x + 1))))
      (fun x => cm * (cI * (Si x + 1) +
        cF * (Sf (passState ⟨start x, 0, none⟩ (QueryMachine.Simulation.passNext M)
            (QueryMachine.Simulation.passEnd M) (enc x) (time x - 1 + 1)).state +
          (QueryMachine.Simulation.encPass encS (passState ⟨start x, 0, none⟩
            (QueryMachine.Simulation.passNext M) (QueryMachine.Simulation.passEnd M) (enc x)
            (time x - 1 + 1))).length + 1) +
        K * (Q x + L x + 1) + 8 * L x + 1)))
    (htime_pos : ∀ a, 1 ≤ time a) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a)
    (hsize : ∀ a, ∀ t ≤ time a, (encS (M.runFrom (enc a) (start a) t)).length ≤ L a)
    (hTf : ∀ a, Tf (M.runFrom (enc a) (start a) (time a)) ≤ R a)
    (hSf : ∀ a, Sf (M.runFrom (enc a) (start a) (time a)) ≤ Q a)
    (hLout : ∀ a, (encOut (f a)).length ≤ L a) :
    ComputableInOWithOutput f enc encOut
      (fun a => Ti a + R a + time a * ((enc a).length + 1) * (R a + L a ^ 2 + 1))
      (fun a => Si a + Q a + L a) := by
  open QueryMachine.Simulation in
  have hP (a : α) : passState ⟨start a, 0, none⟩ (passNext M) (passEnd M) (enc a) (time a) =
      ⟨M.runFrom (enc a) (start a) (time a), 0, none⟩ :=
    passState_eq { M with init := start a } (enc a) (time a)
  have hlenP (a : α) :
      (encPass encS ⟨M.runFrom (enc a) (start a) (time a), 0, none⟩).length ≤ 8 * L a := by
    rw [← hP a]
    simpa only [streamState_zero] using
      queryMachine_encPass_len_le M (enc a) (start a) (hlog a) (hsize a) le_rfl (Nat.zero_le _)
  refine ComputableInOWithOutput.of_bounds hkey (multiPassConst cm cI cF K K)
    (fun a => by
      rw [Nat.sub_add_cancel (htime_pos a), hP a]
      exact queryMachine_multiPass_time_bound cm cI cF K K (Ti a) (R a) (L a) (enc a).length
        (time a) _ _ (htime_pos a) ((Nat.le_add_left _ _).trans (hlog a)) (hlenP a) (hTf a))
    (fun a => by
      rw [Nat.sub_add_cancel (htime_pos a), hP a]
      exact queryMachine_multiPass_space_bound cm cI cF K K (Si a) (Q a) (L a) _ _
        (hlenP a) (hSf a))
    (fun a => (hLout a).trans ((by omega : L a ≤ Si a + Q a + L a + 1).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))

/-- Apply `multiPassFold` to already-normalized query-machine callbacks. -/
private theorem queryMachine_multiPass_unpacked {α β : Type}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    (M : QueryMachine σ) (hemit : ∀ p, M.emit p = [])
    {start : α → σ} {f : α → β} {Ti Si : α → ℕ}
    {Tq Sq Th Sh Tf Sf : σ → ℕ} {Tn Sn : σ × Option Bool → ℕ}
    {cI cE cPE cN cPN cC cF : ℕ}
    (hI : ComputableInTimeAndSpace
      (fun a => (⟨start a, 0, none⟩ : QueryMachine.Simulation.PassState σ)) enc
      (QueryMachine.Simulation.encPass encS) (fun a => cI * (Ti a + (enc a).length + 1))
      (fun a => cI * (Si a + 1)))
    (hE : ComputableInTimeAndSpace (fun _ : QueryMachine.Simulation.PassState σ × Bool => [])
      (encProd (QueryMachine.Simulation.encPass encS) encBool) encBits (fun _ => cE) (fun _ => 0))
    (hPE : ComputableInTimeAndSpace (fun _ : QueryMachine.Simulation.PassState σ => [])
      (QueryMachine.Simulation.encPass encS) encBits (fun _ => cPE) (fun _ => 0))
    (hN : ComputableInTimeAndSpace (QueryMachine.Simulation.passNext M)
      (encProd (QueryMachine.Simulation.encPass encS) encBool)
      (QueryMachine.Simulation.encPass encS)
      (fun p => cN * (Tq p.1.state +
        ((QueryMachine.Simulation.encPass encS p.1).length + 1) ^ 2 + 1))
      (fun p => cN * (Sq p.1.state + (QueryMachine.Simulation.encPass encS p.1).length + 1)))
    (hPN : ComputableInTimeAndSpace (QueryMachine.Simulation.passEnd M)
      (QueryMachine.Simulation.encPass encS) (QueryMachine.Simulation.encPass encS)
      (fun p => cPN * (Th p.state + (if M.halted p.state then 0 else Tn (p.state, p.fetched)) +
        (QueryMachine.Simulation.encPass encS p).length + 1))
      (fun p => cPN * (Sh p.state + (if M.halted p.state then 0 else Sn (p.state, p.fetched)) +
        (QueryMachine.Simulation.encPass encS p).length + 1)))
    (hC : ComputableInTimeAndSpace (QueryMachine.Simulation.passCont M)
      (QueryMachine.Simulation.encPass encS) encBool
      (fun p => cC * (Th p.state + (QueryMachine.Simulation.encPass encS p).length + 1))
      (fun p => cC * (Sh p.state + (QueryMachine.Simulation.encPass encS p).length + 1)))
    (hF : ComputableInTimeAndSpace (QueryMachine.Simulation.passFinish M)
      (QueryMachine.Simulation.encPass encS) encBits
      (fun p => cF * (Tf p.state + (QueryMachine.Simulation.encPass encS p).length + 1))
      (fun p => cF * (Sf p.state + (QueryMachine.Simulation.encPass encS p).length + 1)))
    (time R Q L : α → ℕ)
    (htime_pos : ∀ a, 1 ≤ time a)
    (hhalt : ∀ a, M.halted (M.runFrom (enc a) (start a) (time a)) = true)
    (hpre : ∀ a, ∀ t < time a, M.halted (M.runFrom (enc a) (start a) t) = false)
    (hf : ∀ a, encOut (f a) = M.outputFrom (enc a) (start a) (time a))
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a)
    (hsize : ∀ a, ∀ t ≤ time a, (encS (M.runFrom (enc a) (start a) t)).length ≤ L a)
    (hR : ∀ a, ∀ t ≤ time a,
      QueryMachineStepBound M Tq Th Tn (enc a) (M.runFrom (enc a) (start a) t) (t < time a) (R a))
    (hQ : ∀ a, ∀ t ≤ time a,
      QueryMachineStepBound M Sq Sh Sn (enc a) (M.runFrom (enc a) (start a) t) (t < time a) (Q a))
    (hTf : ∀ a, Tf (M.runFrom (enc a) (start a) (time a)) ≤ R a)
    (hSf : ∀ a, Sf (M.runFrom (enc a) (start a) (time a)) ≤ Q a)
    (hLout : ∀ a, (encOut (f a)).length ≤ L a) :
    ComputableInOWithOutput f enc encOut
      (fun a => Ti a + R a + time a * ((enc a).length + 1) * (R a + L a ^ 2 + 1))
      (fun a => Si a + Q a + L a) := by
  open QueryMachine.Simulation in
  -- Establish pass-state identities and encoding-length invariants across every pass and bit.
  let initial (a : α) : PassState σ := ⟨start a, 0, none⟩
  have hL1 (a : α) : 1 ≤ L a := (Nat.le_add_left _ _).trans (hlog a)
  have hle (a : α) {i : ℕ} (hi : i ≤ time a - 1) : i ≤ time a := hi.trans (Nat.sub_le _ 1)
  have hlt (a : α) {i : ℕ} (hi : i ≤ time a - 1) : i < time a :=
    Nat.lt_of_le_of_lt hi (Nat.sub_lt (htime_pos a) Nat.one_pos)
  have hP (a : α) (i : ℕ) : passState (initial a) (passNext M) (passEnd M) (enc a) i =
      ⟨M.runFrom (enc a) (start a) i, 0, none⟩ := passState_eq { M with init := start a } (enc a) i
  have hQ1 (a : α) {i j : ℕ} (hj : j ≤ (enc a).length) :
      (streamState (passState (initial a) (passNext M) (passEnd M) (enc a) i) (passNext M)
        (enc a) j).state = M.runFrom (enc a) (start a) i := by
    rw [hP, streamState_passNext M _ _ hj]
  have hQend (a : α) (i : ℕ) :
      streamState (passState (initial a) (passNext M) (passEnd M) (enc a) i) (passNext M) (enc a)
        (enc a).length = ⟨M.runFrom (enc a) (start a) i, (enc a).length,
          M.read (enc a) (M.runFrom (enc a) (start a) i)⟩ := by
    rw [hP, streamState_passNext M _ _ le_rfl, List.take_length]
    rfl
  have hlenQ (a : α) {i j : ℕ} (hi : i ≤ time a) (hj : j ≤ (enc a).length) :=
    queryMachine_encPass_len_le M (enc a) (start a) (hlog a) (hsize a) hi hj
  have hlenP (a : α) {i : ℕ} (hi : i ≤ time a) :=
    by simpa only [streamState_zero] using hlenQ a hi (Nat.zero_le _)
  -- Choose a single uniform constant `K` dominating all per-bit and pass-end callbacks.
  let K := 100 * (cN + cPN + cC + cE + cPE + 1)
  have hK_next : 81 * cN + cE ≤ K := by
    dsimp only [K]
    omega
  have hK_end_time : cPE + 8 * (cPN + cC) ≤ K := by
    dsimp only [K]
    omega
  have hK_end_space : 0 + 8 * (cPN + cC) ≤ K := by
    dsimp only [K]
    omega
  have hnext_b (a : α) {i j : ℕ} (hi : i ≤ time a - 1) (hj : j < (enc a).length) :=
    queryMachine_passNext_bounds (encS := encS)
      (streamState (passState (initial a) (passNext M) (passEnd M) (enc a) i) (passNext M)
        (enc a) j) cN cE K (R a) (Q a) (L a) hK_next (hL1 a)
      (hlenQ a (hle a hi) hj.le)
      (hQ1 a hj.le ▸ (hR a i (hle a hi)).query_le) (hQ1 a hj.le ▸ (hQ a i (hle a hi)).query_le)
  -- Invoke `multiPassFold` and repackage its certificate into `ComputableInOWithOutput`.
  obtain ⟨cm, hkey⟩ := ComputableInTimeAndSpace.multiPassFold (encA := encBool)
    (encS := encPass encS) (encE := encBits) (encE' := encBits) (encF := encBits)
    (encIn := enc) (encOut := encOut) boolInputReader (fun b => [b]) (fun _ => List.cons_ne_nil _ _)
    (fun _ _ => by simp [boolInputReader, InputReader.read]) enc (fun _ => by simp)
    (init := initial) (next := passNext M) (emit := fun _ => []) (passEmit := fun _ => [])
    (passEnd := passEnd M) (cont := passCont M) (finish := passFinish M)
    (g := f) (passes := fun a => time a - 1) hI hN hE hPE hPN hC hF
    (fun a => (queryMachine_pass_output M hemit (enc a) (start a) (time a)
      (htime_pos a) (hhalt a) (hpre a)).1)
    (fun a => (hf a).trans (queryMachine_pass_output M hemit (enc a) (start a) (time a)
      (htime_pos a) (hhalt a) (hpre a)).2)
    (tMax := fun a => K * (R a + L a ^ 2 + 1)) (sMax := fun a => K * (Q a + L a + 1))
    (lMax := fun a => 8 * L a)
    (fun a _ hi _ hj => (hnext_b a hi hj).1) (fun a _ hi _ hj => (hnext_b a hi hj).2)
    (fun a i hi => queryMachine_passEnd_bound M (enc a) (start a) Th Tn _ _ cPE cPN cC K
      (R a) (L a ^ 2) i hK_end_time (hQend a i) (hP a (i + 1))
      ((hlenQ a (hle a hi) le_rfl).trans (Nat.mul_le_mul_left 8 (Nat.le_self_pow two_ne_zero _)))
      ((hlenP a (hlt a hi)).trans (Nat.mul_le_mul_left 8 (Nat.le_self_pow two_ne_zero _)))
      (hR a i (hle a hi)).halted_le (hR a (i + 1) (hlt a hi)).halted_le
      ((hR a i (hle a hi)).next_le (hlt a hi)))
    (fun a i hi => queryMachine_passEnd_bound M (enc a) (start a) Sh Sn _ _ 0 cPN cC K
      (Q a) (L a) i hK_end_space (hQend a i) (hP a (i + 1))
      (hlenQ a (hle a hi) le_rfl) (hlenP a (hlt a hi))
      (hQ a i (hle a hi)).halted_le (hQ a (i + 1) (hlt a hi)).halted_le
      ((hQ a i (hle a hi)).next_le (hlt a hi)))
    (fun a _ hi _ hj => hlenQ a (hle a hi) hj)
    (fun a => hlenP a (Nat.sub_add_cancel (htime_pos a)).le)
    (fun a _ _ => by
      have := hL1 a
      enc_len)
  exact queryMachine_multiPass_finish M time R Q L cm cI cF K hkey htime_pos hlog hsize hTf hSf
    hLout

/-- **Simultaneous time-space simulation of a query machine** via `multiPassFold`: when a query
machine with empty step emissions runs `time a ≥ 1` steps on read-only input `enc a`, with state
encodings bounded by `L a ≥ log₂ |enc a| + 1`, per-step time bounded by `R a`, and per-step
workspace bounded by `Q a`, it computes `f` simultaneously in time
`O(Ti a + R a + time a * (|enc a| + 1) * (R a + L a ^ 2 + 1))` and space
`O(Si a + Q a + L a)`. -/
theorem queryMachine_computableInOFrom {α β : Type}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    (M : QueryMachine σ) (hemit : ∀ p, M.emit p = [])
    {start : α → σ} {f : α → β} {Ti Si : α → ℕ}
    {Tq Sq Th Sh Tf Sf : σ → ℕ} {Tn Sn : σ × Option Bool → ℕ}
    (hinit : ComputableInOWithOutput start enc encS Ti Si)
    (hquery : ComputableInOWithOutput M.query encS encNat Tq Sq)
    (hnext : ComputableInOWithOutput M.next (QueryMachine.encStateRead encS) encS Tn Sn)
    (hhalted : ComputableInOWithOutput M.halted encS encBool Th Sh)
    (hfinish : ComputableInOWithOutput M.finish encS encBits Tf Sf)
    (time R Q L : α → ℕ)
    (htime_pos : ∀ a, 1 ≤ time a)
    (hhalt : ∀ a, M.halted (M.runFrom (enc a) (start a) (time a)) = true)
    (hpre : ∀ a, ∀ t < time a, M.halted (M.runFrom (enc a) (start a) t) = false)
    (hf : ∀ a, encOut (f a) = M.outputFrom (enc a) (start a) (time a))
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ L a)
    (hsize : ∀ a, ∀ t ≤ time a, (encS (M.runFrom (enc a) (start a) t)).length ≤ L a)
    (hR : ∀ a, ∀ t ≤ time a,
      QueryMachineStepBound M Tq Th Tn (enc a) (M.runFrom (enc a) (start a) t) (t < time a) (R a))
    (hQ : ∀ a, ∀ t ≤ time a,
      QueryMachineStepBound M Sq Sh Sn (enc a) (M.runFrom (enc a) (start a) t) (t < time a) (Q a))
    (hTf : ∀ a, Tf (M.runFrom (enc a) (start a) (time a)) ≤ R a)
    (hSf : ∀ a, Sf (M.runFrom (enc a) (start a) (time a)) ≤ Q a)
    (hLout : ∀ a, (encOut (f a)).length ≤ L a) :
    ComputableInOWithOutput f enc encOut
      (fun a => Ti a + R a + time a * ((enc a).length + 1) * (R a + L a ^ 2 + 1))
      (fun a => Si a + Q a + L a) := by
  open QueryMachine.Simulation in
  obtain ⟨_, hI, -⟩ :=
    ((encPass_mk_inO encS hinit (ComputableInOWithOutput.constZero 0)
        (ComputableInOWithOutput.constZero (none : Option Bool))).mono 2
      (fun _ => by omega) (fun _ => by omega) :
      ComputableInOWithOutput (fun a => (⟨start a, 0, none⟩ : PassState σ)) enc (encPass encS)
        (fun a => Ti a + (enc a).length) Si)
  obtain ⟨_, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encProd (encPass encS) encBool) (encOut := encBits) ([] : List Bool)
  obtain ⟨_, hPE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPass encS) (encOut := encBits) ([] : List Bool)
  obtain ⟨_, hN, -⟩ := queryMachine_passNext_inO M hquery
  obtain ⟨_, hPN, -⟩ := queryMachine_passEnd_inO M hnext hhalted
  obtain ⟨_, hC, -⟩ := queryMachine_passCont_inO M hhalted
  obtain ⟨_, hF, -⟩ := queryMachine_passFinish_inO M hfinish
  exact queryMachine_multiPass_unpacked M hemit hI hE hPE hN hPN hC hF
    time R Q L htime_pos hhalt hpre hf hlog hsize hR hQ hTf hSf hLout

end PassSimulation

end Cslib.Complexity.NisanSC
