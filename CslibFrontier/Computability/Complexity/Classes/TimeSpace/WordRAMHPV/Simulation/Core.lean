/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Evaluator
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Tactic.EncLen

/-!
# Core invariants, space caps, and CPS call-tree combinators for `WordRAMHPV.Simulation`

Provides the shared infrastructure used across the `WordRAMHPV.Simulation.*` submodules:

* `Cslib.WordRAM.HPV.HPVCalls` and `hpvCalls_runs`: uniform call-tree accounting lifted to
  `Turing.MultiTapeTM.Runs`.
* `Cslib.WordRAM.HPV.unitU`, `frameBaseConst`, `stepSlope`, `wRetCap`, `nRootCap`, `wFrameCap`:
  linear space-cap constants and frame/return length bounds.
* `Prop`-valued invariant structures `CPUBounded`, `OptCPUBounded`, `RetBounded`, `RetValid`,
  `AuxPayload`, `FrameBounded`, and `EvalCtx`.
* CPS simulation combinators `SimRuns`, `SimStep`, `EvalSpec`, `OracleSpec`, `SimStep.bind_eval`,
  and `SimStep.bind_oracle`.
* `firstOkFrom` bounded-search lemmas shared by `TryC2` and `TryC1`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpaceWithOutput Turing.MultiTapeTM.CallStack

/-! ### Explicit call-tree accounting (`HPVCalls`) and `Runs` lifting -/

/-- Explicit call-tree execution witness for `hpvBody p` with uniform caps `(W, W_ret, N)`. -/
inductive HPVCalls {B : Basis} {r : ℕ} (p : Program B r) (a : List Bool × ℕ) (W W_ret N : ℕ) :
    List HPVFrame → (HPVFrame × Option HPVRet) × (ℕ × ℕ) → ℕ → HPVRet × (ℕ × ℕ) → Prop
  | ret {l : List HPVFrame} {c : HPVFrame × Option HPVRet} {s s' : ℕ × ℕ} {v : HPVRet} {n : ℕ} :
    hpvBody p (((c, l), s), a) = (.inr v, s') →
    (encHPVFrame c.1).length + frameExtra c.1 s ≤ W →
    (encSilentOption encHPVRet c.2).length ≤ W_ret →
    (encProd encNat encNat s).length ≤ W_ret →
    cost encHPVFrame l + n ≤ N →
    HPVCalls p a W W_ret N l (c, s) n (v, s')
  | call {l : List HPVFrame} {c : HPVFrame × Option HPVRet} {s s' : ℕ × ℕ}
      {saved child : HPVFrame} {n n₁ n₂ : ℕ} {r₁ r₂ : HPVRet × (ℕ × ℕ)} :
    hpvBody p (((c, l), s), a) = (.inl (saved, child), s') →
    (encHPVFrame c.1).length + frameExtra c.1 s ≤ W →
    (encSilentOption encHPVRet c.2).length ≤ W_ret →
    (encProd encNat encNat s).length ≤ W_ret →
    cost encHPVFrame l + n ≤ N →
    HPVCalls p a W W_ret N (saved :: l) ((child, none), s') n₁ r₁ →
    HPVCalls p a W W_ret N l ((saved, some r₁.1), r₁.2) n₂ r₂ →
    (encHPVFrame saved).length + 1 + n₁ ≤ n →
    n₂ ≤ n →
    HPVCalls p a W W_ret N l (c, s) n r₂

private lemma hpvBodyBudget_le {a : List Bool × ℕ} {W W_ret N : ℕ}
    {l : List HPVFrame} {c : HPVFrame × Option HPVRet} {s : ℕ × ℕ} {n : ℕ}
    (hf : (encHPVFrame c.1).length + frameExtra c.1 s ≤ W)
    (ho : (encSilentOption encHPVRet c.2).length ≤ W_ret)
    (hs : (encProd encNat encNat s).length ≤ W_ret)
    (hN : cost encHPVFrame l + n ≤ N) :
    hpvBodyBudget (((c, l), s), a) ≤
      n + (16 * W + 8 * W_ret + 8 * N + Nat.log2 (encProd encBits encNat a).length + 32) +
        cost encHPVFrame l := by
  have hl := CallStack.length_encList_le encHPVFrame l
  have hs' := hs
  rw [hpvBodyBudget_eq]
  enc_len at hs' ⊢

/-- Lift an `HPVCalls` derivation to `Turing.MultiTapeTM.Runs` for `recWithRuns`. -/
theorem hpvCalls_runs {B : Basis} {r : ℕ} {p : Program B r} {a : List Bool × ℕ}
    {W W_ret N : ℕ} {l : List HPVFrame} {c : (HPVFrame × Option HPVRet) × (ℕ × ℕ)} {n : ℕ}
    {res : HPVRet × (ℕ × ℕ)} (h : HPVCalls p a W W_ret N l c n res) :
    Turing.MultiTapeTM.Runs (hpvBody p) hpvBodyBudget encHPVFrame a l c
      (n + (16 * W + 8 * W_ret + 8 * N + Nat.log2 (encProd encBits encNat a).length + 32)) res := by
  induction h with
  | ret hb hf ho hs hN => exact .ret hb (hpvBodyBudget_le hf ho hs hN)
  | call hb hf ho hs hN _ _ hn₁ hn₂ ih₁ ih₂ =>
    exact .call hb (hpvBodyBudget_le hf ho hs hN) ih₁ ih₂ (by omega) (by omega)

/-- The length of a waiting frame list is bounded by its encoded stack `cost`. -/
theorem length_le_cost_list {φ : Type} (encF : φ ↪ List Bool) (l : List φ) :
    l.length ≤ cost encF l := by
  induction l with
  | nil => simp
  | cons f rest ih =>
    simp only [List.length_cons, cost_cons]
    omega

/-! ### Linear space caps and length bounds -/

/-- Elementary word-plus-horizon unit `w + log₂(T_root + 2) + 1`. -/
@[expose] def unitU (w T_root : ℕ) : ℕ := w + Nat.log2 (T_root + 2) + 1

/-- Program-dependent logarithmic overhead constant used to bound stack-index bit-widths. -/
@[expose] def pLogConst {B : Basis} {r : ℕ} (p : Program B r) : ℕ :=
  Nat.log2 (4096 * (r + (encNat (programPCBound p)).length + 10) + 256 + 1) + 64

/-- Base per-frame bit-width multiplier in units of `unitU`. -/
@[expose] def frameBaseConst {B : Basis} {r : ℕ} (p : Program B r) : ℕ :=
  4096 * (r + (encNat (programPCBound p)).length + pLogConst p + 10)

/-- Per-budget-unit stack-cost slope `(frameBaseConst p + 256) * unitU w T_root`. -/
@[expose] def stepSlope {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  (frameBaseConst p + 256) * unitU w T_root

/-- Return-record and `(w, 2^w)` state bit-length cap. -/
@[expose] def wRetCap {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  64 * (r + (encNat (programPCBound p)).length + 10) * unitU w T_root

/-- Root stack-cost cap `stepSlope p w T_root * hpvBudgetMax T_root`. -/
@[expose] def nRootCap {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  stepSlope p w T_root * hpvBudgetMax T_root

/-- Uniform active-frame plus `frameExtra` bit-length cap. -/
@[expose] def wFrameCap {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  frameBaseConst p * unitU w T_root + 135 * (hpvBudgetMax T_root + 1) * unitU w T_root

/-- `unitU w T_root` is at least `1`. -/
theorem one_le_unitU (w T_root : ℕ) : 1 ≤ unitU w T_root := by
  unfold unitU
  omega

/-- Word width `w` is at most `unitU w T_root`. -/
theorem le_unitU_left (w T_root : ℕ) : w ≤ unitU w T_root := by
  unfold unitU
  omega

/-- `Nat.log2 (T_root + 2) + 1` is at most `unitU w T_root`. -/
theorem log2_succ_le_unitU (w T_root : ℕ) : Nat.log2 (T_root + 2) + 1 ≤ unitU w T_root := by
  unfold unitU
  omega

private lemma le_pLogConst {B : Basis} {r : ℕ} (p : Program B r) : 64 ≤ pLogConst p :=
  Nat.le_add_left 64 _

/-- `hpvBudgetMax T` is at least `1`. -/
theorem one_le_hpvBudgetMax (T : ℕ) : 1 ≤ hpvBudgetMax T := by
  unfold hpvBudgetMax
  omega

private lemma frameBaseConst_mul_le_stepSlope {B : Basis} {r : ℕ} (p : Program B r)
    (w T_root : ℕ) :
    frameBaseConst p * unitU w T_root ≤ stepSlope p w T_root := by
  unfold stepSlope
  exact Nat.mul_le_mul_right _ (by omega)

private lemma one_le_stepSlope {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) :
    1 ≤ stepSlope p w T_root :=
  (Nat.le_add_left 1 _).trans
    ((Nat.le_mul_of_pos_right _ (one_le_unitU w T_root)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

private lemma hpvBudgetMax_lt_pow (T : ℕ) : hpvBudgetMax T < 2 ^ (Nat.log2 (T + 2) + 13) := by
  have h1 : T / (Nat.log2 T + 1) ≤ T := Nat.div_le_self T _
  have h2 : T + 2 < 2 ^ (Nat.log2 (T + 2) + 1) := Nat.lt_log2_self
  have h3 : hpvBudgetMax T ≤ 192 * T + 3074 := by
    unfold hpvBudgetMax
    omega
  calc hpvBudgetMax T ≤ 192 * T + 3074 := h3
    _ < 2 ^ 12 * (T + 2) := by omega
    _ < 2 ^ 12 * 2 ^ (Nat.log2 (T + 2) + 1) := (Nat.mul_lt_mul_left (by decide)).mpr h2
    _ = 2 ^ (Nat.log2 (T + 2) + 13) := by
      rw [← pow_add]
      congr 1
      omega

private lemma root_stack_lt_pow {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) :
    stepSlope p w T_root * hpvBudgetMax T_root < 2 ^ (pLogConst p + 2 * unitU w T_root) := by
  set A := 4096 * (r + (encNat (programPCBound p)).length + 10) + 256
  have hsum : frameBaseConst p + 256 = A + 4096 * pLogConst p := by
    unfold frameBaseConst A
    ring
  have hpowA : A < 2 ^ (Nat.log2 (A + 1) + 1) := (Nat.lt_succ_self A).trans Nat.lt_log2_self
  have hlog_small : 4096 * (Nat.log2 (A + 1) + 64) < 2 ^ (Nat.log2 (A + 1) + 22) := by
    have h1 : Nat.log2 (A + 1) + 64 < 2 ^ (Nat.log2 (A + 1) + 7) := by
      have h2 := Nat.lt_two_pow_self (n := Nat.log2 (A + 1))
      have h3 : 1 ≤ 2 ^ Nat.log2 (A + 1) := Nat.one_le_two_pow
      have h4 : 2 ^ (Nat.log2 (A + 1) + 7) = 2 ^ Nat.log2 (A + 1) * 128 := by
        rw [pow_add]
        rfl
      omega
    calc 4096 * (Nat.log2 (A + 1) + 64) = 2 ^ 12 * (Nat.log2 (A + 1) + 64) := rfl
      _ < 2 ^ 12 * 2 ^ (Nat.log2 (A + 1) + 7) := (Nat.mul_lt_mul_left (by decide)).mpr h1
      _ = 2 ^ (Nat.log2 (A + 1) + 19) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (Nat.log2 (A + 1) + 22) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcoef : frameBaseConst p + 256 < 2 ^ (pLogConst p - 14) := by
    have h1 : pLogConst p - 14 = Nat.log2 (A + 1) + 50 :=
      Nat.add_sub_assoc (by decide : 14 ≤ 64) _
    rw [hsum, h1]
    have hle1 := hpowA.trans
      (Nat.pow_lt_pow_right (by decide) (by omega : _ < Nat.log2 (A + 1) + 49))
    have hle2 := hlog_small.trans
      (Nat.pow_lt_pow_right (by decide) (by omega : _ < Nat.log2 (A + 1) + 49))
    have hpow_add : 2 ^ (Nat.log2 (A + 1) + 50) =
        2 ^ (Nat.log2 (A + 1) + 49) + 2 ^ (Nat.log2 (A + 1) + 49) := by
      rw [show Nat.log2 (A + 1) + 50 = (Nat.log2 (A + 1) + 49) + 1 by omega, pow_succ]
      omega
    omega
  have hlogT := log2_succ_le_unitU w T_root
  have hB : hpvBudgetMax T_root < 2 ^ (unitU w T_root + 13) :=
    (hpvBudgetMax_lt_pow T_root).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hprod1 : stepSlope p w T_root < 2 ^ (pLogConst p - 14 + unitU w T_root) := by
    rw [stepSlope, pow_add]
    exact Nat.mul_lt_mul'' hcoef Nat.lt_two_pow_self
  have hpL := le_pLogConst p
  calc stepSlope p w T_root * hpvBudgetMax T_root
      < 2 ^ (pLogConst p - 14 + unitU w T_root) * 2 ^ (unitU w T_root + 13) :=
        Nat.mul_lt_mul'' hprod1 hB
    _ = 2 ^ (pLogConst p - 14 + 2 * unitU w T_root + 13) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ (pLogConst p + 2 * unitU w T_root) :=
        Nat.pow_le_pow_right (by decide) (by omega)

private lemma length_encNat_code_le {R w i code T_root : ℕ} (hR : R ≤ T_root)
    (hcode : code ≤ (R * 2 ^ w) ^ i) :
    (encNat code).length ≤ (i + 1) * (unitU w T_root + 1) := by
  have hRpow : R < 2 ^ (Nat.log2 (T_root + 2) + 1) :=
    (lt_of_le_of_lt hR (by omega : T_root < T_root + 2)).trans Nat.lt_log2_self
  have hbase : R * 2 ^ w < 2 ^ (unitU w T_root + 1) :=
    (Nat.mul_lt_mul'' hRpow (Nat.pow_lt_pow_right (by decide) (by omega : w < w + 1))).trans_eq
      (by
        rw [← pow_add, unitU]
        congr 1
        omega)
  have hpow : code < 2 ^ ((i + 1) * (unitU w T_root + 1)) :=
    calc code ≤ (R * 2 ^ w) ^ i := hcode
      _ ≤ (2 ^ (unitU w T_root + 1)) ^ i := Nat.pow_le_pow_left hbase.le i
      _ = 2 ^ (i * (unitU w T_root + 1)) := by rw [← pow_mul, Nat.mul_comm _ i]
      _ < 2 ^ ((i + 1) * (unitU w T_root + 1)) := Nat.pow_lt_pow_right (by decide) (by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _))
  exact length_encNat_le_of_lt_two_pow hpow

/-! ### Bundled `Prop`-valued invariant structures -/

/-- Well-formedness and word-width bounds for a `TMCPU` with valid register length. -/
structure CPUBounded {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (σ : TMCPU) : Prop where
  /-- Running register length equals `r`. -/
  validRegs : σ.ValidRegs r
  /-- All words are `< 2 ^ w` and running PC is `≤ programPCBound p`. -/
  wordsLt : σ.WordsLt w (programPCBound p)
  /-- Register list length is at most `r`. -/
  regsLen : σ.regs.length ≤ r

/-- Well-formedness and word-width bounds for an auxiliary `TMCPU` (possibly `defaultCPU`). -/
structure OptCPUBounded {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (σ : TMCPU) : Prop where
  /-- Either `TMCPU.defaultCPU` or valid running register length `r`. -/
  validRegs : σ = TMCPU.defaultCPU ∨ σ.ValidRegs r
  /-- All words are `< 2 ^ w` and running PC is `≤ programPCBound p`. -/
  wordsLt : σ.WordsLt w (programPCBound p)
  /-- Register list length is at most `r`. -/
  regsLen : σ.regs.length ≤ r

/-- Promote `CPUBounded` to `OptCPUBounded`. -/
theorem CPUBounded.toOpt {B : Basis} {r w : ℕ} {p : Program B r} {σ : TMCPU}
    (h : CPUBounded p w σ) : OptCPUBounded p w σ :=
  ⟨Or.inr h.validRegs, h.wordsLt, h.regsLen⟩

private lemma OptCPUBounded.default {B : Basis} {r w : ℕ} {p : Program B r} :
    OptCPUBounded p w TMCPU.defaultCPU :=
  ⟨Or.inl rfl, TMCPU.defaultCPU_wordsLt, Nat.zero_le _⟩

private lemma CPUBounded.fail {B : Basis} {r w : ℕ} {p : Program B r} :
    CPUBounded p w HPVRet.fail.endCPU :=
  ⟨HPVRet.fail_endCPU_validRegs, HPVRet.fail_endCPU_wordsLt, Nat.zero_le _⟩

/-- `(initCPU r).toTM` satisfies `CPUBounded`. -/
@[simp]
theorem CPUBounded.init {B : Basis} {r w : ℕ} {p : Program B r} :
    CPUBounded p w (initCPU r).toTM :=
  ⟨CPUState.toTM_validRegs _, CPUState.initCPU_wordsLt, by simp [initCPU, CPUState.toTM]⟩

/-- Single-step `stepAdvanceTMMin` preserves `CPUBounded` and emits a word-bounded `WriteInfo`. -/
theorem CPUBounded.stepAdvance {B : Basis} {r w lv : ℕ} {p : Program B r} {σ : TMCPU}
    (h : CPUBounded p w σ) (hlv : lv < 2 ^ w) :
    let res := stepAdvanceTMMin p ((w, 2 ^ w), σ, lv)
    CPUBounded p w res.1 ∧ res.2.WordsLt w ∧
      res.1.toCPU r = (stepAdvance p w (σ.toCPU r) lv).1 ∧
      res.2 = (stepAdvance p w (σ.toCPU r) lv).2 := by
  have hEq := stepAdvanceTMMin_eq p (w := w) (lv := lv) h.validRegs
  have hWl := stepAdvanceTMMin_wordsLt (p := p) (lv := lv) h.wordsLt hlv
  exact ⟨⟨hEq.2.2, hWl.1, hWl.2.2.trans h.regsLen⟩, hWl.2.1, hEq.1, hEq.2.1⟩

/-- Word-width and auxiliary CPU bounds for a return record `HPVRet`. -/
structure RetBounded {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (ret : HPVRet) : Prop where
  /-- Returned value fits in `w` bits. -/
  valLt : ret.val < 2 ^ w
  /-- Returned CPU state satisfies `OptCPUBounded`. -/
  cpu : OptCPUBounded p w ret.endCPU

/-- Stronger return invariant requiring `CPUBounded` (valid register length) on `ret.endCPU`. -/
structure RetValid {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (ret : HPVRet) : Prop where
  /-- Returned value fits in `w` bits. -/
  valLt : ret.val < 2 ^ w
  /-- Returned CPU state satisfies `CPUBounded`. -/
  cpu : CPUBounded p w ret.endCPU

/-- Demote `RetValid` to `RetBounded`. -/
theorem RetValid.toRetBounded {B : Basis} {r w : ℕ} {p : Program B r} {ret : HPVRet}
    (h : RetValid p w ret) : RetBounded p w ret :=
  ⟨h.valLt, h.cpu.toOpt⟩

/-- `HPVRet.fail` satisfies `RetValid`. -/
@[simp]
theorem RetValid.fail {B : Basis} {r w : ℕ} {p : Program B r} : RetValid p w HPVRet.fail :=
  ⟨Nat.two_pow_pos w, CPUBounded.fail⟩

/-- Construct `RetBounded` for an oracle return carrying `TMCPU.defaultCPU`. -/
theorem RetBounded.mkDefault {B : Basis} {r w v : ℕ} {p : Program B r} (hv : v < 2 ^ w) :
    RetBounded p w ⟨true, true, v, TMCPU.defaultCPU⟩ :=
  ⟨hv, OptCPUBounded.default⟩

/-- Option-lifted `RetBounded` for a frame's resume slot. -/
@[expose] def OptRetBounded {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) : Option HPVRet → Prop
  | none => True
  | some r0 => RetBounded p w r0

/-- Auxiliary loop payload `(av, aux, mw)` carried across `tryC2` / `tryC1` iterations. -/
structure AuxPayload {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (av : ℕ) (aux : TMCPU) (mw : WriteInfo) : Prop where
  /-- Auxiliary word value fits in `w` bits. -/
  avLt : av < 2 ^ w
  /-- Auxiliary CPU state is bounded. -/
  auxOk : OptCPUBounded p w aux
  /-- Midpoint write record is word-bounded. -/
  mwLt : mw.WordsLt w

/-- Default auxiliary payload `(0, TMCPU.defaultCPU, WriteInfo.none)`. -/
@[simp]
theorem AuxPayload.default {B : Basis} {r w : ℕ} {p : Program B r} :
    AuxPayload p w 0 TMCPU.defaultCPU WriteInfo.none :=
  ⟨Nat.two_pow_pos w, OptCPUBounded.default, WriteInfo.none_wordsLt w⟩

/-- Full bit-width and structural invariant on a call-stack frame `HPVFrame`. -/
structure FrameBounded {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) (f : HPVFrame) :
    Prop where
  /-- Frame kind is in `0..3`. -/
  kindLe : f.kind ≤ 3
  /-- Interval start `L ≤ T_root`. -/
  leL : f.L ≤ T_root
  /-- Interval end `R ≤ T_root`. -/
  leR : f.R ≤ T_root
  /-- Target address fits in `w` bits. -/
  targetALt : f.targetA < 2 ^ w
  /-- Frame budget fits in `hpvBudgetMax T_root`. -/
  budgetLe : f.budget ≤ hpvBudgetMax T_root
  /-- Non-oracle frames have valid `σL` register length. -/
  σLValid : f.kind ≠ 3 → f.σL.ValidRegs r
  /-- `σL` words are `< 2 ^ w` and PC `≤ programPCBound p`. -/
  σLWords : f.σL.WordsLt w (programPCBound p)
  /-- `σL` register length is at most `r`. -/
  σLLen : f.σL.regs.length ≤ r
  /-- Sub-phase is in `0..7`. -/
  subPhaseLe : f.subPhase ≤ 7
  /-- Outer loop index (or oracle skip count) bound. -/
  iLe : f.i ≤ if f.kind = 3 then nRootCap p w T_root else max T_root (hpvBudgetMax T_root)
  /-- Split offset `j ≤ T_root`. -/
  jLe : f.j ≤ T_root
  /-- Candidate cross-load code bound (nonzero only in `tryC1` verification/combination). -/
  codeLe : f.code ≤ if f.kind = 2 ∧ 3 ≤ f.subPhase then (f.R * 2 ^ w) ^ f.i else 0
  /-- Verification offset / query address `q ≤ T_root + 2 ^ w`. -/
  qLe : f.q ≤ T_root + 2 ^ w
  /-- Auxiliary CPU state is bounded. -/
  auxCPU : OptCPUBounded p w f.auxCPU
  /-- Midpoint write record is word-bounded. -/
  mwWords : f.mw.WordsLt w
  /-- Auxiliary value fits in `w` bits. -/
  auxValLt : f.auxVal < 2 ^ w
  /-- `tryC2` frame invariant on split offset and budget. -/
  c2Inv : f.kind = 1 → f.L + f.j ≤ f.R ∧ f.i + 4 ≤ f.budget
  /-- `tryC1` frame invariant on split offset and budget. -/
  c1Inv : f.kind = 2 → f.L + f.j ≤ f.R ∧ f.i + 4 ≤ f.budget

/-- Extract `CPUBounded` for `f.σL` on any non-oracle bounded frame. -/
theorem FrameBounded.σLBounded {B : Basis} {r w T_root : ℕ} {p : Program B r} {f : HPVFrame}
    (hf : FrameBounded p w T_root f) (hk : f.kind ≠ 3) : CPUBounded p w f.σL :=
  ⟨hf.σLValid hk, hf.σLWords, hf.σLLen⟩

/-- Extract `AuxPayload` from a bounded frame. -/
theorem FrameBounded.payload {B : Basis} {r w T_root : ℕ} {p : Program B r} {f : HPVFrame}
    (hf : FrameBounded p w T_root f) : AuxPayload p w f.auxVal f.auxCPU f.mw :=
  ⟨hf.auxValLt, hf.auxCPU, hf.mwWords⟩

/-- `evalFrame` is `FrameBounded` when its parameters are bounded. -/
theorem frameBounded_evalFrame {B : Basis} {r w T_root L R targetA budget : ℕ}
    {p : Program B r} {σL : TMCPU} (hL : L ≤ T_root) (hR : R ≤ T_root) (htA : targetA < 2 ^ w)
    (hB : budget ≤ hpvBudgetMax T_root) (hσ : CPUBounded p w σL) :
    FrameBounded p w T_root (evalFrame L R targetA budget σL) := by
  rw [evalFrame_eq]
  refine ⟨by simp, hL, hR, htA, hB, fun _ => hσ.validRegs, hσ.wordsLt, hσ.regsLen, by simp,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, OptCPUBounded.default,
    WriteInfo.none_wordsLt w, Nat.two_pow_pos w, (fun h => nomatch h), (fun h => nomatch h)⟩

/-- `oracleFrame` is `FrameBounded` when `tau ≤ T_root`, `addr < 2 ^ w`, and `skip ≤ nRootCap`. -/
theorem frameBounded_oracleFrame {B : Basis} {r w T_root tau addr skip : ℕ} {p : Program B r}
    (ht : tau ≤ T_root) (ha : addr < 2 ^ w) (hs : skip ≤ nRootCap p w T_root) :
    FrameBounded p w T_root (oracleFrame tau addr skip) := by
  dsimp only [oracleFrame]
  refine ⟨by simp, ht, Nat.zero_le _, ha, Nat.zero_le _, fun h => absurd rfl h,
    TMCPU.defaultCPU_wordsLt, Nat.zero_le _, by simp, by simpa using hs,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, OptCPUBounded.default,
    WriteInfo.none_wordsLt w, Nat.two_pow_pos w, (fun h => nomatch h), (fun h => nomatch h)⟩

/-- Every waiting frame in `l` is `FrameBounded`. -/
@[expose] def StackBounded {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ)
    (l : List HPVFrame) : Prop :=
  ∀ g ∈ l, FrameBounded p w T_root g

private lemma StackBounded.cons {B : Basis} {r w T_root : ℕ} {p : Program B r} {f : HPVFrame}
    {l : List HPVFrame} (hf : FrameBounded p w T_root f) (hl : StackBounded p w T_root l) :
    StackBounded p w T_root (f :: l) :=
  fun _ hg => (List.mem_cons.mp hg).elim (· ▸ hf) (hl _)

/-- Boundedness of the active `(frame, resumeRet)` configuration `c`. -/
structure CfgBounded {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ)
    (c : HPVFrame × Option HPVRet) : Prop where
  /-- Active frame is bounded. -/
  frame : FrameBounded p w T_root c.1
  /-- Optional returned value is bounded. -/
  ret : OptRetBounded p w c.2

/-- Construct `CfgBounded` for `(f, none)`. -/
theorem CfgBounded.none {B : Basis} {r w T_root : ℕ} {p : Program B r} {f : HPVFrame}
    (hf : FrameBounded p w T_root f) : CfgBounded p w T_root (f, none) :=
  ⟨hf, trivial⟩

/-- Construct `CfgBounded` for `(f, some r0)`. -/
theorem CfgBounded.some {B : Basis} {r w T_root : ℕ} {p : Program B r} {f : HPVFrame}
    {r0 : HPVRet} (hf : FrameBounded p w T_root f) (hr : RetBounded p w r0) :
    CfgBounded p w T_root (f, some r0) :=
  ⟨hf, hr⟩

/-! ### Frame and return encoding length caps -/

private lemma frame_scalar_lengths_le {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f : HPVFrame} (hf : FrameBounded p w T_root f) :
    (encNat f.kind).length ≤ 2 ∧ (encNat f.L).length ≤ unitU w T_root ∧
    (encNat f.R).length ≤ unitU w T_root ∧ (encNat f.targetA).length ≤ unitU w T_root ∧
    (encNat f.budget).length ≤ unitU w T_root + 12 ∧ (encNat f.subPhase).length ≤ 3 ∧
    (encNat f.i).length ≤ pLogConst p + 2 * unitU w T_root ∧
    (encNat f.j).length ≤ unitU w T_root ∧ (encNat f.q).length ≤ unitU w T_root + 1 ∧
    (encNat f.auxVal).length ≤ unitU w T_root := by
  have hwU := le_unitU_left w T_root
  have hlogT := log2_succ_le_unitU w T_root
  have hkind := hf.kindLe
  have hsp := hf.subPhaseLe
  have hle_T {n : ℕ} (hn : n ≤ T_root) : (encNat n).length ≤ unitU w T_root :=
    (length_encNat_le_of_lt_two_pow ((lt_of_le_of_lt hn (by omega)).trans Nat.lt_log2_self)).trans
      hlogT
  refine ⟨length_encNat_le_of_lt_two_pow (by omega : f.kind < 2 ^ 2),
    hle_T hf.leL, hle_T hf.leR, (length_encNat_le_of_lt_two_pow hf.targetALt).trans hwU,
    (length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hf.budgetLe (hpvBudgetMax_lt_pow T_root))).trans
      (by omega),
    length_encNat_le_of_lt_two_pow (by omega : f.subPhase < 2 ^ 3), ?_,
    hle_T hf.jLe, ?_, (length_encNat_le_of_lt_two_pow hf.auxValLt).trans hwU⟩
  · have hi := hf.iLe
    by_cases hk3 : f.kind = 3
    · rw [ite_eq_left hk3] at hi
      exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi (root_stack_lt_pow p w T_root))
    · rw [ite_eq_right hk3] at hi
      have h1 : T_root < 2 ^ (unitU w T_root + 13) :=
        ((by omega : T_root < T_root + 2).trans Nat.lt_log2_self).trans
          (Nat.pow_lt_pow_right (by decide) (by omega))
      have h2 : hpvBudgetMax T_root < 2 ^ (unitU w T_root + 13) :=
        (hpvBudgetMax_lt_pow T_root).trans
          (Nat.pow_lt_pow_right (by decide) (by omega))
      have hpL := le_pLogConst p
      exact (length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi (max_lt h1 h2))).trans (by omega)
  · have h1 : T_root < 2 ^ unitU w T_root :=
      ((by omega : T_root < T_root + 2).trans Nat.lt_log2_self).trans_le
        (Nat.pow_le_pow_right (by decide) hlogT)
    have h2 : 2 ^ w ≤ 2 ^ unitU w T_root := Nat.pow_le_pow_right (by decide) hwU
    have hq_lt : f.q < 2 ^ (unitU w T_root + 1) := by
      rw [pow_succ]
      have hq := hf.qLe
      omega
    exact length_encNat_le_of_lt_two_pow hq_lt

private lemma length_encHPVFrame_sum (f : HPVFrame) :
    (encHPVFrame f).length + 1 ≤
      64 * ((encTMCPU f.σL).length + (encTMCPU f.auxCPU).length + (encWriteInfo f.mw).length +
        (encNat f.kind).length + (encNat f.L).length + (encNat f.R).length +
        (encNat f.targetA).length + (encNat f.budget).length + (encNat f.subPhase).length +
        (encNat f.i).length + (encNat f.j).length + (encNat f.code).length +
        (encNat f.q).length + (encNat f.auxVal).length + 1) := by
  enc_len [encHPVFrame_apply, encHPVFrameFields]

private lemma length_encTMCPU_unitU {B : Basis} {r w T_root : ℕ} {p : Program B r} {σ : TMCPU}
    (hwl : σ.WordsLt w (programPCBound p)) (hlen : σ.regs.length ≤ r) :
    (encTMCPU σ).length ≤
      16 * (r * unitU w T_root) + 8 * ((encNat (programPCBound p)).length * unitU w T_root) +
        48 * unitU w T_root := by
  set U := unitU w T_root
  set P := (encNat (programPCBound p)).length
  have hU := one_le_unitU w T_root
  have hwU := le_unitU_left w T_root
  have hpc : P ≤ P * U := Nat.le_mul_of_pos_right _ hU
  have hr : (r + 1) * (U + 1) ≤ 2 * (r * U) + 2 * U :=
    calc (r + 1) * (U + 1) ≤ (r + 1) * (U + U) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (r * U) + 2 * U := by ring
  have h1 : (encTMCPU σ).length ≤ 8 * ((r + 1) * (U + 1) + P + 4) :=
    (length_encTMCPU_le hwl hlen).trans (by gcongr)
  omega

private lemma length_encHPVFrame_le {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f : HPVFrame} (hf : FrameBounded p w T_root f) :
    (encHPVFrame f).length + 1 ≤
      frameBaseConst p * unitU w T_root +
        if f.kind = 2 ∧ 3 ≤ f.subPhase then 128 * (f.i + 1) * unitU w T_root else 0 := by
  obtain ⟨e_kind, e_L, e_R, e_tA, e_B, e_sp, e_i, e_j, e_q, e_av⟩ := frame_scalar_lengths_le hf
  set U := unitU w T_root
  set P := (encNat (programPCBound p)).length
  have hU := one_le_unitU w T_root
  have hwU := le_unitU_left w T_root
  have hpc_mul : P ≤ P * U := Nat.le_mul_of_pos_right _ hU
  have hpl_mul : pLogConst p ≤ pLogConst p * U := Nat.le_mul_of_pos_right _ hU
  have e_σL := length_encTMCPU_unitU (T_root := T_root) hf.σLWords hf.σLLen
  have e_aux := length_encTMCPU_unitU (T_root := T_root) hf.auxCPU.wordsLt hf.auxCPU.regsLen
  have e_mw : (encWriteInfo f.mw).length ≤ 8 * U + 16 :=
    (length_encWriteInfo_le hf.mwWords).trans (by omega)
  have hfb : frameBaseConst p * U =
      4096 * (r * U) + 4096 * (P * U) + 4096 * (pLogConst p * U) + 40960 * U := by
    unfold frameBaseConst
    ring
  have hsum := length_encHPVFrame_sum f
  have hcode := hf.codeLe
  split_ifs with hc
  · rw [ite_eq_left hc] at hcode
    have hmul : (f.i + 1) * (U + 1) ≤ 2 * ((f.i + 1) * U) :=
      calc (f.i + 1) * (U + 1) ≤ (f.i + 1) * (U + U) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((f.i + 1) * U) := by ring
    have e_code : (encNat f.code).length ≤ 2 * ((f.i + 1) * U) :=
      (length_encNat_code_le hf.leR hcode).trans hmul
    have hmul' : 128 * (f.i + 1) * U = 64 * (2 * ((f.i + 1) * U)) := by ring
    dsimp only [U, P] at *
    omega
  · rw [ite_eq_right hc] at hcode
    have e_code : (encNat f.code).length = 0 := by simp [Nat.eq_zero_of_le_zero hcode]
    dsimp only [U, P] at *
    omega

private lemma frameExtra_le {w T_root : ℕ} {f : HPVFrame} (hR : f.R ≤ T_root) :
    frameExtra f (w, 2 ^ w) ≤ if f.kind = 2 then 5 * (f.i + 1) * unitU w T_root else 0 := by
  unfold frameExtra
  split_ifs with h2
  · have hlogT := log2_succ_le_unitU w T_root
    have hwU := le_unitU_left w T_root
    have hU := one_le_unitU w T_root
    have e_R : (encNat f.R).length ≤ unitU w T_root :=
      (length_encNat_le_of_lt_two_pow ((lt_of_le_of_lt hR (by omega)).trans Nat.lt_log2_self)).trans
        hlogT
    have e_V : (encNat (2 ^ w)).length ≤ unitU w T_root + 1 := by
      rw [length_encNat_two_pow]
      omega
    dsimp only
    exact (Nat.mul_le_mul_left (f.i + 1) (by omega : _ ≤ 5 * unitU w T_root)).trans_eq (by ring)
  · exact le_rfl

private lemma frameCost_cap {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f : HPVFrame} (hf : FrameBounded p w T_root f) :
    (encHPVFrame f).length + frameExtra f (w, 2 ^ w) ≤ wFrameCap p w T_root := by
  have hlen := length_encHPVFrame_le hf
  have hex := frameExtra_le (w := w) hf.leR
  unfold wFrameCap
  by_cases h2 : f.kind = 2
  · have hci := (hf.c1Inv h2).2
    have hbl := hf.budgetLe
    have hi1 : f.i + 1 ≤ hpvBudgetMax T_root := by omega
    have h133 := Nat.mul_le_mul_left 133 (Nat.mul_le_mul_right (unitU w T_root) hi1)
    have h135 : 135 * (hpvBudgetMax T_root + 1) * unitU w T_root =
        135 * (hpvBudgetMax T_root * unitU w T_root) + 135 * unitU w T_root := by ring
    have hcomb : 128 * (f.i + 1) * unitU w T_root + 5 * (f.i + 1) * unitU w T_root =
        133 * ((f.i + 1) * unitU w T_root) := by ring
    have hcomb5 : 5 * (f.i + 1) * unitU w T_root = 5 * ((f.i + 1) * unitU w T_root) := by ring
    simp only [h2, ↓reduceIte] at hex
    by_cases hsp : 3 ≤ f.subPhase
    · simp only [h2, hsp, and_self, ↓reduceIte] at hlen
      omega
    · simp only [h2, hsp, and_false, ↓reduceIte] at hlen
      omega
  · simp only [h2, false_and, ↓reduceIte] at hlen hex
    omega

private lemma ret_bounds_le {B : Basis} {r w T_root : ℕ} {p : Program B r} :
    (∀ ret : HPVRet, RetBounded p w ret →
      (encSilentOption encHPVRet (some ret)).length ≤ wRetCap p w T_root) ∧
    (encSilentOption encHPVRet none).length ≤ wRetCap p w T_root ∧
    (encProd encNat encNat (w, 2 ^ w)).length ≤ wRetCap p w T_root := by
  have hU := one_le_unitU w T_root
  have hwU := le_unitU_left w T_root
  have hW_eq : wRetCap p w T_root = 64 * (r * unitU w T_root) +
      64 * ((encNat (programPCBound p)).length * unitU w T_root) + 640 * unitU w T_root := by
    unfold wRetCap
    ring
  refine ⟨fun ret hret => ?_, Nat.zero_le _, ?_⟩
  · have e_v := (length_encNat_le_of_lt_two_pow hret.valLt).trans hwU
    have e_cpu := length_encTMCPU_unitU (T_root := T_root) hret.cpu.wordsLt hret.cpu.regsLen
    enc_len [encHPVRet_apply, encHPVRetFields]
  · have e_w := (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := w))).trans hwU
    have e_V : (encNat (2 ^ w)).length ≤ unitU w T_root + 1 := by
      rw [length_encNat_two_pow]
      omega
    enc_len

private lemma ret_enc_le_of_opt {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {o : Option HPVRet} (ho : OptRetBounded p w o) :
    (encSilentOption encHPVRet o).length ≤ wRetCap p w T_root := by
  cases o with
  | none => exact ret_bounds_le.2.1
  | some r0 => exact ret_bounds_le.1 r0 ho

private lemma prod_state_le {B : Basis} {r w T_root : ℕ} {p : Program B r} :
    (encProd encNat encNat (w, 2 ^ w)).length ≤ wRetCap p w T_root :=
  ret_bounds_le.2.2

/-- Non-code-carrying frames have encoded length `+ 1 ≤ frameBaseConst p * unitU w T_root`. -/
theorem nonC1_frame_len_le {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f : HPVFrame} (hf : FrameBounded p w T_root f) (hnc1 : ¬ (f.kind = 2 ∧ 3 ≤ f.subPhase)) :
    (encHPVFrame f).length + 1 ≤ frameBaseConst p * unitU w T_root := by
  have h := length_encHPVFrame_le hf
  rw [ite_eq_right hnc1] at h
  exact h.trans_eq (Nat.add_zero _)

private lemma C1_frame_len_le {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f : HPVFrame} (hf : FrameBounded p w T_root f) :
    (encHPVFrame f).length + 1 ≤
      frameBaseConst p * unitU w T_root + 128 * (f.i + 1) * unitU w T_root := by
  have h := length_encHPVFrame_le hf
  split_ifs at h
  · exact h
  · have : 0 ≤ 128 * (f.i + 1) * unitU w T_root := Nat.zero_le _
    omega

/-- Pushing a non-code-carrying frame onto the stack costs at most `d` units of `stepSlope`. -/
theorem stepSlope_nonC1_cost {B : Basis} {r w T_root budget Bchild d : ℕ} {p : Program B r}
    {f : HPVFrame} (hf : FrameBounded p w T_root f) (hnc1 : f.kind ≠ 2 ∨ f.subPhase < 3)
    (hB : Bchild + d ≤ budget) (hd : 1 ≤ d) :
    (encHPVFrame f).length + d + stepSlope p w T_root * Bchild ≤
      stepSlope p w T_root * budget := by
  have hl := nonC1_frame_len_le hf fun ⟨hk, h3⟩ => hnc1.elim (· hk) (not_le_of_gt · h3)
  have h1 := frameBaseConst_mul_le_stepSlope p w T_root
  have h2 := Nat.mul_le_mul_left (stepSlope p w T_root) hB
  rw [Nat.mul_add] at h2
  have hd_sub : stepSlope p w T_root * d =
      stepSlope p w T_root + stepSlope p w T_root * (d - 1) := by
    conv_lhs => rw [show d = 1 + (d - 1) by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hd_ge : d - 1 ≤ stepSlope p w T_root * (d - 1) :=
    Nat.le_mul_of_pos_left _ (one_le_stepSlope p w T_root)
  omega

/-- Pushing a `tryC1` frame with `f.i = M_c1` costs at most `M_c1 + 2` units of `stepSlope`. -/
theorem stepSlope_c1_cost {B : Basis} {r w T_root budget M_c1 : ℕ} {p : Program B r}
    {f : HPVFrame} (hf : FrameBounded p w T_root f) (hMi : f.i = M_c1) (hM : M_c1 + 4 ≤ budget) :
    (encHPVFrame f).length + 1 + stepSlope p w T_root * (budget - 2 - M_c1) ≤
      stepSlope p w T_root * budget := by
  have hlen := C1_frame_len_le hf
  rw [hMi] at hlen
  have hu : 128 * (M_c1 + 1) * unitU w T_root ≤ 256 * (M_c1 + 2) * unitU w T_root :=
    Nat.mul_le_mul_right _ (by omega)
  have hfb : frameBaseConst p * unitU w T_root ≤
      frameBaseConst p * ((M_c1 + 2) * unitU w T_root) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have heq1 : (frameBaseConst p + 256) * ((M_c1 + 2) * unitU w T_root) =
      frameBaseConst p * ((M_c1 + 2) * unitU w T_root) + 256 * (M_c1 + 2) * unitU w T_root := by
    ring
  have hslope : frameBaseConst p * unitU w T_root + 128 * (M_c1 + 1) * unitU w T_root ≤
      stepSlope p w T_root * (M_c1 + 2) :=
    calc frameBaseConst p * unitU w T_root + 128 * (M_c1 + 1) * unitU w T_root
        ≤ (frameBaseConst p + 256) * ((M_c1 + 2) * unitU w T_root) := by omega
      _ = stepSlope p w T_root * (M_c1 + 2) := by
        unfold stepSlope
        ring
  have hmul : stepSlope p w T_root * (budget - 2 - M_c1) + stepSlope p w T_root * (M_c1 + 2) =
      stepSlope p w T_root * budget := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

/-- Two base frames fit in `stepSlope p w T_root * budget` whenever `2 ≤ budget`. -/
theorem two_base_le_stepSlope_mul {B : Basis} {r w T_root budget : ℕ} (p : Program B r)
    (hB : 2 ≤ budget) :
    2 * (frameBaseConst p * unitU w T_root) ≤ stepSlope p w T_root * budget :=
  (Nat.mul_le_mul_left 2 (frameBaseConst_mul_le_stepSlope p w T_root)).trans
    ((Nat.mul_comm 2 _).trans_le (Nat.mul_le_mul_left (stepSlope p w T_root) hB))

/-! ### CPS call-tree simulation combinators (`SimRuns`, `SimStep`, `EvalSpec`, `OracleSpec`) -/

/-- `hpvBody p` runs from configuration `(c0, l)` within the root stack cap to a result satisfying
postcondition `P`. -/
@[expose] def SimRuns {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool) (T_root : ℕ)
    (l : List HPVFrame) (c0 : HPVFrame × Option HPVRet) (P : HPVRet → Prop) : Prop :=
  ∃ res : HPVRet,
    HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
      l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
    P res

/-- Any bounded configuration `c0` whose single-step output equals `step` runs to a result
satisfying `P`. -/
@[expose] def SimStep {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool) (T_root : ℕ)
    (l : List HPVFrame) (step : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ))
    (P : HPVRet → Prop) : Prop :=
  ∀ c0 : HPVFrame × Option HPVRet, CfgBounded p w T_root c0 →
    hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = step →
    SimRuns p w x T_root l c0 P

/-- Postcondition for interval evaluation: valid return matching `target`. -/
@[expose] def EvalPost {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (target : EvalRet r)
    (res : HPVRet) : Prop :=
  RetValid p w res ∧ res.toEval r = target

/-- Postcondition for oracle lookup: bounded return matching oracle value `v`. -/
@[expose] def OraclePost {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (v : ℕ)
    (res : HPVRet) : Prop :=
  RetBounded p w res ∧ res.toEval r = ⟨true, true, v, TMCPU.defaultCPU.toCPU r⟩

/-- Mutual induction hypothesis for `evalHPV` at measure `≤ M`. -/
@[expose] def EvalSpec {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root M : ℕ) : Prop :=
  ∀ l L R targetA budget σL,
    2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M →
    L ≤ T_root → R ≤ T_root → targetA < 2 ^ w → budget ≤ hpvBudgetMax T_root →
    CPUBounded p w σL → StackBounded p w T_root l →
    cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root →
    SimRuns p w x T_root l (evalFrame L R targetA budget σL, none)
      (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)))

/-- Mutual induction hypothesis for `oracleDispatch` at measure `≤ M`. -/
@[expose] def OracleSpec {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root M : ℕ) : Prop :=
  ∀ l k tau addr,
    2 * ancFree (oracleEnv r (2 ^ w) (l.drop k)) + 1 ≤ M →
    k ≤ l.length → tau ≤ T_root → addr < 2 ^ w → StackBounded p w T_root l →
    cost encHPVFrame l +
      stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) (l.drop k)) +
      frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root →
    SimStep p w x T_root l (oracleDispatch tau addr (w, 2 ^ w) x l k)
      (OraclePost p w (oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr))

/-- Bundled interval-evaluation context shared by `TryC2`, `TryC1`, and `MidSplit`. -/
structure EvalCtx {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root M : ℕ) (l : List HPVFrame) (L R targetA budget : ℕ) (σL : TMCPU) : Prop where
  /-- Waiting stack is bounded. -/
  hlmem : StackBounded p w T_root l
  /-- Interval start `L ≤ T_root`. -/
  leL : L ≤ T_root
  /-- Interval end `R ≤ T_root`. -/
  leR : R ≤ T_root
  /-- Target address fits in `w` bits. -/
  targetALt : targetA < 2 ^ w
  /-- Budget fits in `hpvBudgetMax T_root`. -/
  budgetLe : budget ≤ hpvBudgetMax T_root
  /-- Initial CPU state is bounded. -/
  σLOk : CPUBounded p w σL
  /-- Mutual-induction measure bound. -/
  memM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M
  /-- Stack plus potential budget fits inside `nRootCap`. -/
  pot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
    nRootCap p w T_root

/-- Stack cost alone is bounded by `nRootCap` inside an `EvalCtx`. -/
theorem EvalCtx.cost_le {B : Basis} {r w T_root M L R targetA budget : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (h : EvalCtx p w x T_root M l L R targetA budget σL) :
    cost encHPVFrame l ≤ nRootCap p w T_root :=
  Nat.le_of_add_right_le h.pot

/-- Strengthen or transform the postcondition of `SimRuns`. -/
theorem SimRuns.mono {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {c0 : HPVFrame × Option HPVRet} {P Q : HPVRet → Prop}
    (h : SimRuns p w x T_root l c0 P) (hPQ : ∀ res, P res → Q res) :
    SimRuns p w x T_root l c0 Q :=
  let ⟨res, hc, hp⟩ := h
  ⟨res, hc, hPQ res hp⟩

/-- Complete a `SimRuns` goal by returning `v` in one step. -/
theorem SimRuns.ret {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {c0 : HPVFrame × Option HPVRet} {v : HPVRet} {P : HPVRet → Prop}
    (hc0 : CfgBounded p w T_root c0) (hcost : cost encHPVFrame l ≤ nRootCap p w T_root)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = (.inr v, (w, 2 ^ w))) (hv : P v) :
    SimRuns p w x T_root l c0 P :=
  ⟨v, .ret hbody (frameCost_cap hc0.frame) (ret_enc_le_of_opt hc0.ret) prod_state_le (by omega), hv⟩

private lemma SimRuns.call {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {c0 : HPVFrame × Option HPVRet} {saved child : HPVFrame}
    {Q P : HPVRet → Prop} (hc0 : CfgBounded p w T_root c0)
    (hcap : (encHPVFrame saved).length + 1 + cost encHPVFrame l ≤ nRootCap p w T_root)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = (.inl (saved, child), (w, 2 ^ w)))
    (h1 : SimRuns p w x T_root (saved :: l) (child, none) Q)
    (h2 : ∀ r1, Q r1 → SimRuns p w x T_root l (saved, some r1) P) :
    SimRuns p w x T_root l c0 P := by
  obtain ⟨r1, h1c, hq⟩ := h1
  obtain ⟨res, h2c, hp⟩ := h2 r1 hq
  have hn1 : (encHPVFrame saved).length + 1 +
      (nRootCap p w T_root - cost encHPVFrame (saved :: l)) ≤
      nRootCap p w T_root - cost encHPVFrame l := by
    rw [cost_cons]
    omega
  exact ⟨res, .call hbody (frameCost_cap hc0.frame) (ret_enc_le_of_opt hc0.ret) prod_state_le
    (by omega) h1c h2c hn1 le_rfl, hp⟩

/-- Apply a `SimStep` hypothesis to a concrete bounded configuration `c0`. -/
theorem SimStep.apply {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {step : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {c0 : HPVFrame × Option HPVRet} {P : HPVRet → Prop}
    (hs : SimStep p w x T_root l step P) (hc0 : CfgBounded p w T_root c0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = step) :
    SimRuns p w x T_root l c0 P :=
  hs c0 hc0 hbody

/-- Rewrite the single-step expression of a `SimStep` goal. -/
theorem SimStep.of_eq {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {s₁ s₂ : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {P : HPVRet → Prop} (heq : s₁ = s₂) (h : SimStep p w x T_root l s₂ P) :
    SimStep p w x T_root l s₁ P :=
  heq ▸ h

/-- Transform the postcondition of `SimStep`. -/
theorem SimStep.mono {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {step : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {P Q : HPVRet → Prop} (h : SimStep p w x T_root l step P) (hPQ : ∀ res, P res → Q res) :
    SimStep p w x T_root l step Q :=
  fun c0 hc0 hb => (h c0 hc0 hb).mono hPQ

/-- Complete a `SimStep` goal for an immediate return `(.inr v, (w, 2 ^ w))`. -/
theorem SimStep.ret {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {v : HPVRet} {P : HPVRet → Prop}
    (hcost : cost encHPVFrame l ≤ nRootCap p w T_root) (hv : P v) :
    SimStep p w x T_root l (.inr v, (w, 2 ^ w)) P :=
  fun _ hc0 hb => SimRuns.ret hc0 hcost hb hv

/-- Complete a `SimStep` goal for a canonical failure return `HPVRet.fail`. -/
theorem SimStep.ret_fail {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {target : EvalRet r}
    (hcost : cost encHPVFrame l ≤ nRootCap p w T_root) (ht : target = EvalRet.fail) :
    SimStep p w x T_root l (.inr HPVRet.fail, (w, 2 ^ w)) (EvalPost p w target) :=
  SimStep.ret hcost ⟨RetValid.fail, by simp [ht]⟩

/-- Case-split a `SimStep` goal on an `if` condition. -/
theorem SimStep.of_ite {B : Basis} {r w T_root : ℕ} {p : Program B r} {x : List Bool}
    {l : List HPVFrame} {cond : Prop} [Decidable cond]
    {s₁ s₂ : ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)} {P : HPVRet → Prop}
    (ht : cond → SimStep p w x T_root l s₁ P) (hf : ¬ cond → SimStep p w x T_root l s₂ P) :
    SimStep p w x T_root l (if cond then s₁ else s₂) P := by
  by_cases hc : cond
  · rw [ite_eq_left hc]
    exact ht hc
  · rw [ite_eq_right hc]
    exact hf hc

/-- CPS bind for a recursive `evalFrame` child call via `hEval`. -/
theorem SimStep.bind_eval {B : Basis} {r w T_root M L' R' a' B' : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {sav : HPVFrame} {σ' : TMCPU} {P : HPVRet → Prop}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hlmem : StackBounded p w T_root l)
    (hsav : FrameBounded p w T_root sav)
    (hM' : 2 * (B' + ancFree (oracleEnv r (2 ^ w) (sav :: l))) < M)
    (hL' : L' ≤ T_root) (hR' : R' ≤ T_root) (ha' : a' < 2 ^ w) (hB' : B' ≤ hpvBudgetMax T_root)
    (hσ' : CPUBounded p w σ')
    (hPot' : cost encHPVFrame (sav :: l) +
      stepSlope p w T_root * (B' + ancFree (oracleEnv r (2 ^ w) (sav :: l))) ≤ nRootCap p w T_root)
    (hCont : ∀ r1 : HPVRet, RetValid p w r1 →
      r1.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) (sav :: l)) L' R' a' B' (σ'.toCPU r) →
      SimRuns p w x T_root l (sav, some r1) P) :
    SimStep p w x T_root l (.inl (sav, evalFrame L' R' a' B' σ'), (w, 2 ^ w)) P := by
  intro c0 hc0 hbody
  have hcap : (encHPVFrame sav).length + 1 + cost encHPVFrame l ≤ nRootCap p w T_root := by
    rw [cost_cons] at hPot'
    omega
  exact SimRuns.call hc0 hcap hbody
    (hEval _ hM' (sav :: l) L' R' a' B' σ' le_rfl hL' hR' ha' hB' hσ' (hlmem.cons hsav) hPot')
    fun r1 ⟨hr1_v, hr1_eq⟩ => hCont r1 hr1_v hr1_eq

/-- CPS bind for an `oracleFrame tau addr 0` child call via `hOra` on a non-layer saved frame. -/
theorem SimStep.bind_oracle {B : Basis} {r w T_root M tau addr : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {sav : HPVFrame} {P : HPVRet → Prop}
    (hOra : OracleSpec p w x T_root M) (hlmem : StackBounded p w T_root l)
    (hsav : FrameBounded p w T_root sav)
    (hsav_env : oracleEnv r (2 ^ w) (sav :: l) = oracleEnv r (2 ^ w) l)
    (hAncM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (htau : tau ≤ T_root) (haddr : addr < 2 ^ w)
    (hPot' : cost encHPVFrame (sav :: l) +
      stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) l) +
      frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root)
    (hCont : ∀ rora : HPVRet, RetBounded p w rora →
      rora.val = oracleHPV p w x (oracleEnv r (2 ^ w) l) tau addr →
      SimRuns p w x T_root l (sav, some rora) P) :
    SimStep p w x T_root l (.inl (sav, oracleFrame tau addr 0), (w, 2 ^ w)) P := by
  intro c0 hc0 hbody
  have hcap : (encHPVFrame sav).length + 1 + cost encHPVFrame l ≤ nRootCap p w T_root := by
    rw [cost_cons] at hPot'
    omega
  have hora_run := hOra (sav :: l) 0 tau addr
    (by simpa only [List.drop_zero, hsav_env] using hAncM) (Nat.zero_le _) htau haddr
    (hlmem.cons hsav) (by simpa only [List.drop_zero, hsav_env] using hPot')
    (oracleFrame tau addr 0, none)
    (CfgBounded.none (frameBounded_oracleFrame htau haddr (Nat.zero_le _)))
    (hpvBody_oracle p _ _ _ _ _ rfl)
  exact SimRuns.call hc0 hcap hbody hora_run fun rora ⟨hbd, heq⟩ =>
    hCont rora hbd (by simpa [List.drop_zero, hsav_env] using congrArg EvalRet.val heq)

/-! ### Bounded-search (`firstOk` / `firstOkFrom`) combinators -/

/-- Forward-scanning counterpart of `firstOk n f` starting from index `i`. -/
@[expose] def firstOkFrom {r : ℕ} (n : ℕ) (f : ℕ → EvalRet r) (i : ℕ) : EvalRet r :=
  if i < n then if (f i).ok then f i else firstOkFrom n f (i + 1) else EvalRet.fail
termination_by n - i

/-- `firstOkFrom n f i` returns `EvalRet.fail` once `n ≤ i`. -/
theorem firstOkFrom_of_ge {r n i : ℕ} {f : ℕ → EvalRet r} (h : n ≤ i) :
    firstOkFrom n f i = EvalRet.fail := by
  rw [firstOkFrom, ite_eq_right (by omega)]

/-- `firstOk n f` returns `f k` when `k < n` is the first succeeding index. -/
theorem firstOk_eq_of_prefix {r n k : ℕ} {f : ℕ → EvalRet r} (hk : k < n)
    (hf : ∀ j < k, (f j).ok = false) (hok : (f k).ok = true) :
    firstOk n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [firstOk]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · have hfn : (firstOk k f).ok = false := by
        by_contra hc
        obtain ⟨j, hj, _, hfj⟩ := firstOk_spec (Bool.eq_true_of_not_eq_false hc)
        exact Bool.false_ne_true ((hf j hj).symm.trans hfj)
      rw [ite_eq_right (by simp [hfn])]
    · rw [ite_eq_left (firstOk_ok_of_mem hlt hok)]
      exact ih hlt

/-- `firstOk n f` equals `EvalRet.fail` when every `j < n` fails canonically. -/
theorem firstOk_eq_fail_of_forall {r n : ℕ} {f : ℕ → EvalRet r}
    (hf_fail : ∀ j < n, (f j).ok = false → f j = EvalRet.fail)
    (hf : ∀ j < n, (f j).ok = false) : firstOk n f = EvalRet.fail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 := ih (fun j hj => hf_fail j (by omega)) (fun j hj => hf j (by omega))
    simp [firstOk, h0, hf_fail n (Nat.lt_succ_self n) (hf n (Nat.lt_succ_self n))]

/-- A failing `firstOk n f` equals `EvalRet.fail` when each failing item is canonical. -/
theorem firstOk_fail_eq {r n : ℕ} {f : ℕ → EvalRet r}
    (hf_fail : ∀ j < n, (f j).ok = false → f j = EvalRet.fail)
    (h : (firstOk n f).ok = false) : firstOk n f = EvalRet.fail :=
  firstOk_eq_fail_of_forall hf_fail fun j hj => by
    by_contra hne
    have hok := firstOk_ok_of_mem hj (Bool.eq_true_of_not_eq_false hne)
    rw [h] at hok
    cases hok

/-- Equivalence between `firstOk n f` and `firstOkFrom n f k` after a failing prefix `< k`. -/
theorem firstOk_eq_firstOkFrom {r n : ℕ} {f : ℕ → EvalRet r}
    (hf_fail : ∀ j < n, (f j).ok = false → f j = EvalRet.fail) :
    ∀ k ≤ n, (∀ j < k, (f j).ok = false) → firstOk n f = firstOkFrom n f k := by
  suffices h : ∀ m k, n - k ≤ m → k ≤ n → (∀ j < k, (f j).ok = false) →
      firstOk n f = firstOkFrom n f k from fun k hk hp => h (n - k) k le_rfl hk hp
  intro m
  induction m with
  | zero =>
    intro k hmk hk hpref
    obtain rfl : k = n := by omega
    rw [firstOkFrom_of_ge le_rfl]
    exact firstOk_eq_fail_of_forall hf_fail hpref
  | succ m ih =>
    intro k hmk hk hpref
    by_cases hkn : k < n
    · rw [firstOkFrom, ite_eq_left hkn]
      by_cases hok : (f k).ok = true
      · rw [ite_eq_left hok]
        exact firstOk_eq_of_prefix hkn hpref hok
      · have hfk := Bool.eq_false_iff.mpr hok
        rw [ite_eq_right hok]
        exact ih (k + 1) (by omega) hkn fun j hj =>
          (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).elim (· ▸ hfk) (hpref j)
    · obtain rfl : k = n := by omega
      rw [firstOkFrom_of_ge le_rfl]
      exact firstOk_eq_fail_of_forall hf_fail hpref

/-- `firstOkFrom n f k = EvalRet.fail` when all remaining items `k ≤ i < n` fail. -/
theorem firstOkFrom_fail_of_forall {r n : ℕ} {f : ℕ → EvalRet r} {k : ℕ}
    (hf : ∀ i, k ≤ i → i < n → (f i).ok = false) :
    ∀ rem, n - k ≤ rem → firstOkFrom n f k = EvalRet.fail
  | 0, hrem => firstOkFrom_of_ge (by omega)
  | rem + 1, hrem => by
    by_cases hk : k < n
    · rw [firstOkFrom, ite_eq_left hk, ite_eq_right (by simp [hf k le_rfl hk])]
      exact firstOkFrom_fail_of_forall (fun i hi1 hi2 => hf i (by omega) hi2) rem (by omega)
    · exact firstOkFrom_of_ge (by omega)

/-- `combineSplit` succeeds whenever its right-half evaluation `r2` succeeds. -/
theorem combineSplit_ok_of_ok {r : ℕ} {evalSub : EvalFn r} {env : List (OracleLayer r)}
    {L tMid targetA Bleft : ℕ} {σL : CPUState r} {mw : WriteInfo} {r2 : EvalRet r}
    (h : r2.ok = true) : (combineSplit evalSub env L tMid targetA Bleft σL mw r2).ok = true := by
  unfold combineSplit
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact h
  · rfl
  · rfl

end Cslib.WordRAM.HPV
