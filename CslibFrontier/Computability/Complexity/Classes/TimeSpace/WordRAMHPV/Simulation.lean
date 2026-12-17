/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.BasisSpace
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Evaluator
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Hopcroft–Paul–Valiant simulation (`RAMTIME ⊆ DSPACE`)

Lowers `Cslib.WordRAM.HPV.evalHPV` to the explicit-stack multi-tape Turing machine body `hpvBody`
via `Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns`, and drives the resulting
space-bounded
evaluator through a binary-exponential horizon-doubling loop via
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.loopWith_of_invariant` to establish
`RAMTIME B enc t ⊆ DSPACE enc t` for every `LinearSpaceBasis B` and `t` with `∀ n, n ≤ t n`.

## Main results

* `Cslib.WordRAM.HPV.evalHPV_inSpace`: for `LinearSpaceBasis B`, `evalHPV` at word width
  `w = logWidth k x.length` and budget `hpvBudgetMax T` is computable in space
  `O(hpvBudgetMax T * (w + Nat.log2 (T + 2) + 1) + 1)`.
* `Cslib.WordRAM.HPV.RAMTIME_subset_DSPACE`: for every `LinearSpaceBasis B`, every encoding `enc`,
  and every `t : ℕ → ℕ` satisfying `∀ n, n ≤ t n`, `RAMTIME B enc t ⊆ DSPACE enc t`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpaceWithOutput Turing.MultiTapeTM.CallStack

/-! ### Explicit call-tree accounting (`HPVCalls`) and `Runs` lifting -/

private inductive HPVCalls {B : Basis} {r : ℕ} (p : Program B r) (a : List Bool × ℕ)
    (W W_ret N : ℕ) :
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

private lemma hpvCalls_runs {B : Basis} {r : ℕ} {p : Program B r} {a : List Bool × ℕ}
    {W W_ret N : ℕ} {l : List HPVFrame} {c : (HPVFrame × Option HPVRet) × (ℕ × ℕ)} {n : ℕ}
    {res : HPVRet × (ℕ × ℕ)} (h : HPVCalls p a W W_ret N l c n res) :
    Turing.MultiTapeTM.Runs (hpvBody p) hpvBodyBudget encHPVFrame a l c
      (n + (16 * W + 8 * W_ret + 8 * N + Nat.log2 (encProd encBits encNat a).length + 32)) res := by
  induction h with
  | ret hb hf ho hs hN => exact .ret hb (hpvBodyBudget_le hf ho hs hN)
  | call hb hf ho hs hN _ _ hn₁ hn₂ ih₁ ih₂ =>
    exact .call hb (hpvBodyBudget_le hf ho hs hN) ih₁ ih₂ (by omega) (by omega)

/-! ### Frame invariants, oracle-stack correspondence, and length bounds -/

private lemma oracleEnv_cons_kind3 (r twoPowW : ℕ) {f : HPVFrame} (h3 : f.kind = 3)
    (l : List HPVFrame) :
    oracleEnv r twoPowW (f :: l) = oracleEnv r twoPowW (l.drop (f.i + 1)) := by
  rw [oracleEnv_eq]
  simp only [oracleEnvFuel, h3, ↓reduceIte, List.length_cons]
  exact oracleEnvFuel_eq_of_le r twoPowW (by simp)

private lemma oracleEnv_drop_cons_oracle {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind = 3) :
    oracleEnv r twoPowW (l.drop k) =
      oracleEnv r twoPowW (l.drop (k + min (g.i + 1) rest.length + 1)) := by
  rw [hl, oracleStack_drop_jump hl, oracleEnv_cons_kind3 r twoPowW h3]

private lemma oracleEnv_drop_cons_skip {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest) (h3 : g.kind ≠ 3)
    (hskip : !g.layerActive = true ∨ g.kind ≠ 2 ∧ g.kind ≠ 1) :
    oracleEnv r twoPowW (l.drop k) = oracleEnv r twoPowW (l.drop (k + 1)) := by
  have hnl : g.toLayer? r twoPowW = none := by
    unfold HPVFrame.toLayer?
    rcases hskip with ha | ⟨h2, h1⟩
    · have ha' : g.layerActive = false := by
        revert ha
        cases g.layerActive <;> simp
      simp [ha']
    · simp [h1, h2]
  rw [hl, oracleStack_drop_succ hl, oracleEnv_cons_nonLayer r twoPowW h3 hnl]

private lemma oracleEnv_drop_cons_c1 {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h2 : g.kind = 2) :
    oracleEnv r twoPowW (l.drop k) =
      .c1 g.R twoPowW g.i g.code g.mw :: oracleEnv r twoPowW (l.drop (k + 1)) := by
  have hly : g.toLayer? r twoPowW = some (.c1 g.R twoPowW g.i g.code g.mw) := by
    simp [HPVFrame.toLayer?, ha, h2]
  rw [hl, oracleStack_drop_succ hl, oracleEnv_cons_layer r twoPowW (by omega) hly]

private lemma oracleEnv_drop_cons_c2 {r twoPowW k : ℕ} {l : List HPVFrame}
    {g : HPVFrame} {rest : List HPVFrame} (hl : l.drop k = g :: rest)
    (ha : g.layerActive = true) (h1 : g.kind = 1) :
    oracleEnv r twoPowW (l.drop k) =
      .c2 g.L (g.L + g.j) (g.i + 2) (g.σL.toCPU r) g.mw ::
        oracleEnv r twoPowW (l.drop (k + 1)) := by
  have hly : g.toLayer? r twoPowW = some (.c2 g.L (g.L + g.j) (g.i + 2) (g.σL.toCPU r) g.mw) := by
    simp [HPVFrame.toLayer?, ha, h1]
  rw [hl, oracleStack_drop_succ hl, oracleEnv_cons_layer r twoPowW (by omega) hly]

private lemma TMCPU.isFaulted_toCPU {r : ℕ} (s : TMCPU) :
    (s.toCPU r).isFaulted = s.faulted := by
  unfold TMCPU.toCPU
  cases s.faulted
  · cases s.halted <;> rfl
  · rfl

private def unitU (w T_root : ℕ) : ℕ := w + Nat.log2 (T_root + 2) + 1

private def pLogConst {B : Basis} {r : ℕ} (p : Program B r) : ℕ :=
  Nat.log2 (4096 * (r + (encNat (programPCBound p)).length + 10) + 256 + 1) + 64

private def frameBaseConst {B : Basis} {r : ℕ} (p : Program B r) : ℕ :=
  4096 * (r + (encNat (programPCBound p)).length + pLogConst p + 10)

private def stepSlope {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  (frameBaseConst p + 256) * unitU w T_root

private def wRetCap {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  64 * (r + (encNat (programPCBound p)).length + 10) * unitU w T_root

private def nRootCap {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  stepSlope p w T_root * hpvBudgetMax T_root

private def wFrameCap {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ) : ℕ :=
  frameBaseConst p * unitU w T_root + 135 * (hpvBudgetMax T_root + 1) * unitU w T_root

private def FrameBounded {B : Basis} {r : ℕ} (p : Program B r) (w T_root B₀ N_root : ℕ)
    (f : HPVFrame) : Prop :=
  f.kind ≤ 3 ∧
  f.L ≤ T_root ∧ f.R ≤ T_root ∧ f.targetA < 2 ^ w ∧ f.budget ≤ B₀ ∧
  (f.kind ≠ 3 → f.σL.ValidRegs r) ∧ f.σL.WordsLt w (programPCBound p) ∧ f.σL.regs.length ≤ r ∧
  f.subPhase ≤ 7 ∧
  f.i ≤ (if f.kind = 3 then N_root else max T_root B₀) ∧
  f.j ≤ T_root ∧
  f.code ≤ (if f.kind = 2 ∧ 3 ≤ f.subPhase then (f.R * 2 ^ w) ^ f.i else 0) ∧
  f.q ≤ T_root + 2 ^ w ∧
  (f.auxCPU = TMCPU.defaultCPU ∨ f.auxCPU.ValidRegs r) ∧ f.auxCPU.WordsLt w (programPCBound p) ∧
  f.auxCPU.regs.length ≤ r ∧
  f.mw.WordsLt w ∧ f.auxVal < 2 ^ w ∧
  (f.kind = 1 → f.L + f.j ≤ f.R ∧ f.i + 4 ≤ f.budget) ∧
  (f.kind = 2 → f.L + f.j ≤ f.R ∧ f.i + 4 ≤ f.budget)

private def RetBounded {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (ret : HPVRet) : Prop :=
  ret.val < 2 ^ w ∧
  (ret.endCPU = TMCPU.defaultCPU ∨ ret.endCPU.ValidRegs r) ∧
  ret.endCPU.WordsLt w (programPCBound p) ∧ ret.endCPU.regs.length ≤ r

private lemma frameBounded_evalFrame {B : Basis} {r : ℕ} {p : Program B r}
    {w T_root B₀ N_root L R targetA budget : ℕ} {σL : TMCPU}
    (hL : L ≤ T_root) (hR : R ≤ T_root) (htA : targetA < 2 ^ w) (hB : budget ≤ B₀)
    (hvr : σL.ValidRegs r) (hwl : σL.WordsLt w (programPCBound p)) (hln : σL.regs.length ≤ r) :
    FrameBounded p w T_root B₀ N_root (evalFrame L R targetA budget σL) := by
  simp only [FrameBounded, evalFrame_eq]
  exact ⟨by decide, hL, hR, htA, hB, fun _ => hvr, hwl, hln, by decide, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Or.inl trivial,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, Nat.zero_le _,
    WriteInfo.none_wordsLt w, Nat.two_pow_pos w, (fun h => nomatch h), (fun h => nomatch h)⟩

private lemma frameBounded_oracleFrame {B : Basis} {r : ℕ} {p : Program B r}
    {w T_root B₀ N_root tau addr skip : ℕ} (ht : tau ≤ T_root) (ha : addr < 2 ^ w)
    (hs : skip ≤ N_root) :
    FrameBounded p w T_root B₀ N_root (oracleFrame tau addr skip) := by
  dsimp only [FrameBounded, oracleFrame]
  exact ⟨by decide, ht, Nat.zero_le _, ha, Nat.zero_le _, fun h => absurd rfl h,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, Nat.zero_le _, by decide, by simpa using hs,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Or.inl rfl,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, Nat.zero_le _,
    WriteInfo.none_wordsLt w, Nat.two_pow_pos w, (fun h => nomatch h), (fun h => nomatch h)⟩

private lemma hpvBudgetMax_lt_pow (T : ℕ) :
    hpvBudgetMax T < 2 ^ (Nat.log2 (T + 2) + 13) := by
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
    have hpow2 : 2 ^ 12 * (Nat.log2 (A + 1) + 64) < 2 ^ 12 * 2 ^ (Nat.log2 (A + 1) + 7) := by
      clear hpowA
      have h1 : Nat.log2 (A + 1) + 64 < 2 ^ (Nat.log2 (A + 1) + 7) := by
        have h2 := Nat.lt_two_pow_self (n := Nat.log2 (A + 1))
        have h3 : 1 ≤ 2 ^ Nat.log2 (A + 1) := Nat.one_le_two_pow
        have h4 : 2 ^ (Nat.log2 (A + 1) + 7) = 2 ^ (Nat.log2 (A + 1)) * 128 := by
          rw [pow_add]
          rfl
        omega
      exact (Nat.mul_lt_mul_left (by decide)).mpr h1
    calc 4096 * (Nat.log2 (A + 1) + 64) = 2 ^ 12 * (Nat.log2 (A + 1) + 64) := rfl
      _ < 2 ^ 12 * 2 ^ (Nat.log2 (A + 1) + 7) := hpow2
      _ = 2 ^ (Nat.log2 (A + 1) + 19) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ 2 ^ (Nat.log2 (A + 1) + 22) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcoef : frameBaseConst p + 256 < 2 ^ (pLogConst p - 14) := by
    rw [hsum]
    have h1 : pLogConst p - 14 = Nat.log2 (A + 1) + 50 := by
      unfold pLogConst
      exact Nat.add_sub_assoc (by decide : 14 ≤ 64) _
    rw [h1]
    have hle1 : A < 2 ^ (Nat.log2 (A + 1) + 49) :=
      hpowA.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have hle2 : 4096 * pLogConst p < 2 ^ (Nat.log2 (A + 1) + 49) :=
      hlog_small.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have hpow_add : 2 ^ (Nat.log2 (A + 1) + 50) =
        2 ^ (Nat.log2 (A + 1) + 49) + 2 ^ (Nat.log2 (A + 1) + 49) := by
      rw [show Nat.log2 (A + 1) + 50 = (Nat.log2 (A + 1) + 49) + 1 by omega, pow_succ]
      omega
    omega
  have hU : unitU w T_root < 2 ^ unitU w T_root := Nat.lt_two_pow_self
  have hB : hpvBudgetMax T_root < 2 ^ (unitU w T_root + 13) :=
    (hpvBudgetMax_lt_pow T_root).trans (Nat.pow_lt_pow_right (by decide) (by
      unfold unitU
      omega))
  have hprod1 : stepSlope p w T_root < 2 ^ (pLogConst p - 14 + unitU w T_root) := by
    rw [stepSlope, pow_add]
    exact Nat.mul_lt_mul'' hcoef hU
  calc stepSlope p w T_root * hpvBudgetMax T_root
      < 2 ^ (pLogConst p - 14 + unitU w T_root) * 2 ^ (unitU w T_root + 13) :=
        Nat.mul_lt_mul'' hprod1 hB
    _ = 2 ^ (pLogConst p - 14 + 2 * unitU w T_root + 13) := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ 2 ^ (pLogConst p + 2 * unitU w T_root) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have : 14 ≤ pLogConst p := by
          unfold pLogConst
          omega
        omega

private lemma length_encNat_code_le {R w i code T_root : ℕ} (hR : R ≤ T_root)
    (hcode : code ≤ (R * 2 ^ w) ^ i) :
    (encNat code).length ≤ (i + 1) * (unitU w T_root + 1) := by
  have hRpow : R < 2 ^ (Nat.log2 (T_root + 2) + 1) :=
    (lt_of_le_of_lt hR (by omega : T_root < T_root + 2)).trans Nat.lt_log2_self
  have h2w : 2 ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hbase : R * 2 ^ w < 2 ^ (unitU w T_root + 1) := by
    calc R * 2 ^ w < 2 ^ (Nat.log2 (T_root + 2) + 1) * 2 ^ (w + 1) := Nat.mul_lt_mul'' hRpow h2w
      _ = 2 ^ (unitU w T_root + 1) := by
        rw [← pow_add, unitU]
        congr 1
        omega
  have hpow : code < 2 ^ ((i + 1) * (unitU w T_root + 1)) := by
    calc code ≤ (R * 2 ^ w) ^ i := hcode
      _ ≤ (2 ^ (unitU w T_root + 1)) ^ i := Nat.pow_le_pow_left hbase.le i
      _ = 2 ^ (i * (unitU w T_root + 1)) := by rw [← pow_mul, Nat.mul_comm _ i]
      _ < 2 ^ ((i + 1) * (unitU w T_root + 1)) := by
        refine Nat.pow_lt_pow_right (by decide) ?_
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  exact length_encNat_le_of_lt_two_pow hpow

private lemma frame_scalar_lengths_le {B : Basis} {r w T_root : ℕ} {p : Program B r}
    (hw : 0 < w) {f : HPVFrame}
    (hf : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f) :
    (encNat f.kind).length ≤ 2 ∧ (encNat f.L).length ≤ unitU w T_root ∧
    (encNat f.R).length ≤ unitU w T_root ∧ (encNat f.targetA).length ≤ unitU w T_root ∧
    (encNat f.budget).length ≤ unitU w T_root + 12 ∧ (encNat f.subPhase).length ≤ 3 ∧
    (encNat f.i).length ≤ pLogConst p + 2 * unitU w T_root ∧
    (encNat f.j).length ≤ unitU w T_root ∧ (encNat f.q).length ≤ unitU w T_root + 1 ∧
    (encNat f.auxVal).length ≤ unitU w T_root := by
  rcases hf with ⟨hk, hL, hR, htA, hB, _, _, _, hsp, hi, hj, _, hq, _, _, _, _, hav, _⟩
  have hwU : w ≤ unitU w T_root := by
    unfold unitU
    omega
  have hlogT : Nat.log2 (T_root + 2) + 1 ≤ unitU w T_root := by
    unfold unitU
    omega
  refine ⟨length_encNat_le_of_lt_two_pow (by omega : f.kind < 2 ^ 2),
    (length_encNat_le_of_lt_two_pow
      ((lt_of_le_of_lt hL (by omega)).trans Nat.lt_log2_self)).trans hlogT,
    (length_encNat_le_of_lt_two_pow
      ((lt_of_le_of_lt hR (by omega)).trans Nat.lt_log2_self)).trans hlogT,
    (length_encNat_le_of_lt_two_pow htA).trans hwU,
    (length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hB (hpvBudgetMax_lt_pow T_root))).trans (by
      unfold unitU
      omega),
    length_encNat_le_of_lt_two_pow (by omega : f.subPhase < 2 ^ 3), ?_,
    (length_encNat_le_of_lt_two_pow
      ((lt_of_le_of_lt hj (by omega)).trans Nat.lt_log2_self)).trans hlogT,
    ?_, (length_encNat_le_of_lt_two_pow hav).trans hwU⟩
  · by_cases hk3 : f.kind = 3
    · rw [ite_eq_left hk3] at hi
      exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi (root_stack_lt_pow p w T_root))
    · rw [ite_eq_right hk3] at hi
      have h1 : T_root < 2 ^ (unitU w T_root + 13) :=
        ((by omega : T_root < T_root + 2).trans (Nat.lt_log2_self (n := T_root + 2))).trans
          (Nat.pow_lt_pow_right (by decide) (by
            unfold unitU
            omega))
      have h2 : hpvBudgetMax T_root < 2 ^ (unitU w T_root + 13) :=
        (hpvBudgetMax_lt_pow T_root).trans (Nat.pow_lt_pow_right (by decide) (by
          unfold unitU
          omega))
      exact (length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi (max_lt h1 h2))).trans (by
        have hp64 : 64 ≤ pLogConst p := Nat.le_add_left 64 _
        omega)
  · have h1 : T_root < 2 ^ unitU w T_root :=
      ((by omega : T_root < T_root + 2).trans
        (Nat.lt_log2_self (n := T_root + 2))).trans_le (Nat.pow_le_pow_right (by decide) hlogT)
    have h2 : 2 ^ w ≤ 2 ^ unitU w T_root := Nat.pow_le_pow_right (by decide) hwU
    have hsum : T_root + 2 ^ w < 2 ^ (unitU w T_root + 1) := by
      rw [pow_succ]
      omega
    exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hq hsum)

private lemma length_encHPVFrame_sum (f : HPVFrame) :
    (encHPVFrame f).length + 1 ≤
      64 * ((encTMCPU f.σL).length + (encTMCPU f.auxCPU).length + (encWriteInfo f.mw).length +
        (encNat f.kind).length + (encNat f.L).length + (encNat f.R).length +
        (encNat f.targetA).length + (encNat f.budget).length + (encNat f.subPhase).length +
        (encNat f.i).length + (encNat f.j).length + (encNat f.code).length +
        (encNat f.q).length + (encNat f.auxVal).length + 1) := by
  enc_len [encHPVFrame_apply, encHPVFrameFields]

private lemma length_encHPVFrame_le {B : Basis} {r w T_root : ℕ} {p : Program B r}
    (hw : 0 < w) {f : HPVFrame}
    (hf : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f) :
    (encHPVFrame f).length + 1 ≤
      frameBaseConst p * unitU w T_root +
        if f.kind = 2 ∧ 3 ≤ f.subPhase then 128 * (f.i + 1) * unitU w T_root else 0 := by
  obtain ⟨e_kind, e_L, e_R, e_tA, e_B, e_sp, e_i, e_j, e_q, e_av⟩ := frame_scalar_lengths_le hw hf
  rcases hf with ⟨_, _, hR, _, _, _, hσLw, hσLl, _, _, _, hcode, _, _, hauw, haul, hmw, _⟩
  set U := unitU w T_root
  set P := (encNat (programPCBound p)).length
  have hU : 1 ≤ U := by
    unfold U unitU
    omega
  have hwU : w ≤ U := by
    unfold U unitU
    omega
  have hr_mul : (r + 1) * (U + 1) ≤ 2 * (r * U) + 2 * U := by
    calc (r + 1) * (U + 1) ≤ (r + 1) * (U + U) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (r * U) + 2 * U := by ring
  have hpc_mul : P ≤ P * U := Nat.le_mul_of_pos_right _ hU
  have hpl_mul : pLogConst p ≤ pLogConst p * U := Nat.le_mul_of_pos_right _ hU
  have e_σL : (encTMCPU f.σL).length ≤ 16 * (r * U) + 8 * (P * U) + 48 * U := by
    have hle : 8 * ((r + 1) * (w + 1) + P + 4) ≤ 8 * ((r + 1) * (U + 1) + P + 4) := by gcongr
    have h := (length_encTMCPU_le hσLw hσLl).trans hle
    omega
  have e_aux : (encTMCPU f.auxCPU).length ≤ 16 * (r * U) + 8 * (P * U) + 48 * U := by
    have hle : 8 * ((r + 1) * (w + 1) + P + 4) ≤ 8 * ((r + 1) * (U + 1) + P + 4) := by gcongr
    have h := (length_encTMCPU_le hauw haul).trans hle
    omega
  have e_mw : (encWriteInfo f.mw).length ≤ 8 * U + 16 :=
    (length_encWriteInfo_le hmw).trans (by omega)
  have e_base : 64 * ((encTMCPU f.σL).length + (encTMCPU f.auxCPU).length +
      (encWriteInfo f.mw).length + (encNat f.kind).length + (encNat f.L).length +
      (encNat f.R).length + (encNat f.targetA).length + (encNat f.budget).length +
      (encNat f.subPhase).length + (encNat f.i).length + (encNat f.j).length +
      (encNat f.q).length + (encNat f.auxVal).length + 1) ≤ frameBaseConst p * U := by
    have hfb : frameBaseConst p * U =
        4096 * (r * U) + 4096 * (P * U) + 4096 * (pLogConst p * U) + 40960 * U := by
      unfold frameBaseConst
      ring
    omega
  have hsum := length_encHPVFrame_sum f
  split_ifs with hc
  · rw [ite_eq_left hc] at hcode
    have e_code : (encNat f.code).length ≤ 2 * ((f.i + 1) * U) := by
      have hc' := length_encNat_code_le hR hcode
      have hmul : (f.i + 1) * (U + 1) ≤ 2 * ((f.i + 1) * U) := by
        calc (f.i + 1) * (U + 1) ≤ (f.i + 1) * (U + U) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * ((f.i + 1) * U) := by ring
      exact hc'.trans hmul
    have hmul' : 128 * (f.i + 1) * U = 64 * (2 * ((f.i + 1) * U)) := by ring
    omega
  · rw [ite_eq_right hc] at hcode
    have e_code : (encNat f.code).length = 0 := by simp [Nat.eq_zero_of_le_zero hcode]
    omega

private lemma frameExtra_le {w T_root : ℕ} (hw : 0 < w) {f : HPVFrame} (hR : f.R ≤ T_root) :
    frameExtra f (w, 2 ^ w) ≤ if f.kind = 2 then 5 * (f.i + 1) * unitU w T_root else 0 := by
  unfold frameExtra
  split_ifs with h2
  · have hlogT : Nat.log2 (T_root + 2) + 1 ≤ unitU w T_root := by
      unfold unitU
      omega
    have hU : 1 ≤ unitU w T_root := by omega
    have e_R : (encNat f.R).length ≤ unitU w T_root :=
      (length_encNat_le_of_lt_two_pow
        ((lt_of_le_of_lt hR (by omega)).trans (Nat.lt_log2_self (n := T_root + 2)))).trans hlogT
    have e_V : (encNat (2 ^ w)).length ≤ unitU w T_root + 1 := by
      rw [length_encNat_two_pow]
      unfold unitU
      omega
    have hm1 : (f.i + 1) * ((encNat f.R).length + (encNat (2 ^ w)).length + 2) ≤
        (f.i + 1) * (5 * unitU w T_root) := Nat.mul_le_mul_left _ (by omega)
    exact hm1.trans_eq (by ring)
  · exact le_rfl

private lemma frameCost_cap {B : Basis} {r w T_root : ℕ} {p : Program B r}
    (hw : 0 < w) {f : HPVFrame}
    (hf : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f) :
    (encHPVFrame f).length + frameExtra f (w, 2 ^ w) ≤ wFrameCap p w T_root := by
  have hlen := length_encHPVFrame_le hw hf
  rcases hf with ⟨_, _, hR, _, hB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk2⟩
  have hex := frameExtra_le hw hR
  unfold wFrameCap
  by_cases h2 : f.kind = 2
  · have hi1 : f.i + 1 ≤ hpvBudgetMax T_root := by have := (hk2 h2).2; omega
    have hmul : (f.i + 1) * unitU w T_root ≤ hpvBudgetMax T_root * unitU w T_root :=
      Nat.mul_le_mul_right _ hi1
    have h135 : 133 * (hpvBudgetMax T_root * unitU w T_root) ≤
        135 * (hpvBudgetMax T_root + 1) * unitU w T_root := by
      have : 135 * (hpvBudgetMax T_root + 1) * unitU w T_root =
          135 * (hpvBudgetMax T_root * unitU w T_root) + 135 * unitU w T_root := by ring
      omega
    have h133 : 133 * ((f.i + 1) * unitU w T_root) ≤
        133 * (hpvBudgetMax T_root * unitU w T_root) := Nat.mul_le_mul_left _ hmul
    have hcomb : 128 * (f.i + 1) * unitU w T_root + 5 * (f.i + 1) * unitU w T_root =
        133 * ((f.i + 1) * unitU w T_root) := by ring
    have hcomb5 : 5 * (f.i + 1) * unitU w T_root ≤ 133 * ((f.i + 1) * unitU w T_root) := by
      have : 5 * (f.i + 1) * unitU w T_root = 5 * ((f.i + 1) * unitU w T_root) := by ring
      omega
    simp only [h2, ↓reduceIte] at hex
    by_cases hsp : 3 ≤ f.subPhase
    · simp only [h2, hsp, and_self, ↓reduceIte] at hlen
      omega
    · simp only [h2, hsp, and_false, ↓reduceIte] at hlen
      omega
  · simp only [h2, false_and, ↓reduceIte] at hlen hex
    omega

private lemma ret_bounds_le {B : Basis} {r w T_root : ℕ} {p : Program B r} (hw : 0 < w) :
    let W_ret := 64 * (r + (encNat (programPCBound p)).length + 10) * unitU w T_root
    (∀ ret : HPVRet, RetBounded p w ret → (encSilentOption encHPVRet (some ret)).length ≤ W_ret) ∧
    (encSilentOption encHPVRet none).length ≤ W_ret ∧
    (encProd encNat encNat (w, 2 ^ w)).length ≤ W_ret := by
  intro W_ret
  have hU : 1 ≤ unitU w T_root := by
    unfold unitU
    omega
  have hwU : w ≤ unitU w T_root := by
    unfold unitU
    omega
  have hpc_mul : (encNat (programPCBound p)).length ≤
      (encNat (programPCBound p)).length * unitU w T_root := Nat.le_mul_of_pos_right _ hU
  have hW_eq : W_ret = 64 * (r * unitU w T_root) +
      64 * ((encNat (programPCBound p)).length * unitU w T_root) + 640 * unitU w T_root := by
    dsimp only [W_ret]; ring
  refine ⟨fun ret hret => ?_, Nat.zero_le _, ?_⟩
  · rcases hret with ⟨hv, _, hwcpu, hl⟩
    have e_v : (encNat ret.val).length ≤ unitU w T_root :=
      (length_encNat_le_of_lt_two_pow hv).trans hwU
    have e_cpu : (encTMCPU ret.endCPU).length ≤
        8 * ((r + 1) * (unitU w T_root + 1) + (encNat (programPCBound p)).length + 4) :=
      (length_encTMCPU_le hwcpu hl).trans (by gcongr)
    have hr_mul : (r + 1) * (unitU w T_root + 1) ≤ 2 * (r * unitU w T_root) + 2 * unitU w T_root :=
      calc (r + 1) * (unitU w T_root + 1)
          ≤ (r + 1) * (unitU w T_root + unitU w T_root) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (r * unitU w T_root) + 2 * unitU w T_root := by ring
    enc_len [encHPVRet_apply, encHPVRetFields]
  · have e_w : (encNat w).length ≤ unitU w T_root :=
      (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := w))).trans hwU
    have e_V : (encNat (2 ^ w)).length ≤ unitU w T_root + 1 := by
      rw [length_encNat_two_pow]
      unfold unitU
      omega
    enc_len

/-! ### Mutual induction specifications (`EvalSpec`, `OracleSpec`) -/

private def EvalSpec {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root M : ℕ) : Prop :=
  ∀ l L R targetA budget σL,
    2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M →
    L ≤ T_root → R ≤ T_root → targetA < 2 ^ w → budget ≤ hpvBudgetMax T_root →
    σL.ValidRegs r → σL.WordsLt w (programPCBound p) → σL.regs.length ≤ r →
    (∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g) →
    cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root →
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((evalFrame L R targetA budget σL, none), (w, 2 ^ w))
        (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r

private def OracleSpec {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root M : ℕ) : Prop :=
  ∀ l k tau addr f0 o,
    2 * ancFree (oracleEnv r (2 ^ w) (l.drop k)) + 1 ≤ M →
    k ≤ l.length → tau ≤ T_root → addr < 2 ^ w →
    (∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g) →
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0 →
    (match o with | none => True | some r0 => RetBounded p w r0) →
    cost encHPVFrame l +
      stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) (l.drop k)) +
      frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root →
    hpvBody p ((((f0, o), l), (w, 2 ^ w)), (x, T_root)) =
      oracleDispatch tau addr (w, 2 ^ w) x l k →
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((f0, o), (w, 2 ^ w))
        (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      res.toEval r =
        ⟨true, true, oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr,
          TMCPU.defaultCPU.toCPU r⟩ ∧
      RetBounded p w res

private lemma ret_enc_le_of_opt {B : Basis} {r w T_root : ℕ} {p : Program B r} (hw : 0 < w)
    {o : Option HPVRet} (ho : match o with | none => True | some r0 => RetBounded p w r0) :
    (encSilentOption encHPVRet o).length ≤ wRetCap p w T_root := by
  have hrb := ret_bounds_le (p := p) (w := w) (T_root := T_root) hw
  cases o with
  | none => exact hrb.2.1
  | some r0 => exact hrb.1 r0 ho

private lemma prod_state_le {B : Basis} {r w T_root : ℕ} {p : Program B r} (hw : 0 < w) :
    (encProd encNat encNat (w, 2 ^ w)).length ≤ wRetCap p w T_root :=
  (ret_bounds_le (p := p) (w := w) (T_root := T_root) hw).2.2

private lemma hpvCalls_ret {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root n : ℕ} (hw : 0 < w)
    {l : List HPVFrame} {c0 : HPVFrame × Option HPVRet} {v : HPVRet}
    (hcost : cost encHPVFrame l + n ≤ nRootCap p w T_root)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = (.inr v, (w, 2 ^ w)))
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0) :
    HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
      l (c0, (w, 2 ^ w)) n (v, (w, 2 ^ w)) :=
  .ret hbody (frameCost_cap hw hc01) (ret_enc_le_of_opt hw hc02) (prod_state_le hw) hcost

private lemma hpvCalls_call {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root : ℕ} (hw : 0 < w)
    {l : List HPVFrame} {c0 : HPVFrame × Option HPVRet} {saved child : HPVFrame}
    {r1 res : HPVRet} {n2 : ℕ}
    (hsav : (encHPVFrame saved).length + 1 + cost encHPVFrame l ≤ nRootCap p w T_root)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = (.inl (saved, child), (w, 2 ^ w)))
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (h1 : HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
      (saved :: l) ((child, none), (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame (saved :: l))
      (r1, (w, 2 ^ w)))
    (h2 : HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
      l ((saved, some r1), (w, 2 ^ w)) n2 (res, (w, 2 ^ w)))
    (hn2 : n2 ≤ nRootCap p w T_root - cost encHPVFrame l) :
    HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
      l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) :=
  .call hbody (frameCost_cap hw hc01) (ret_enc_le_of_opt hw hc02) (prod_state_le hw)
    (by omega) h1 h2 (by rw [cost_cons]; omega) hn2

private lemma nonC1_frame_len_le {B : Basis} {r w T_root : ℕ} {p : Program B r} (hw : 0 < w)
    {f : HPVFrame} (hf : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hnc1 : ¬ (f.kind = 2 ∧ 3 ≤ f.subPhase)) :
    (encHPVFrame f).length + 1 ≤ frameBaseConst p * unitU w T_root := by
  have h := length_encHPVFrame_le hw hf
  rw [ite_eq_right hnc1] at h
  exact h.trans_eq (Nat.add_zero _)

private lemma C1_frame_len_le {B : Basis} {r w T_root : ℕ} {p : Program B r} (hw : 0 < w)
    {f : HPVFrame} (hf : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f) :
    (encHPVFrame f).length + 1 ≤
      frameBaseConst p * unitU w T_root + 128 * (f.i + 1) * unitU w T_root := by
  have h := length_encHPVFrame_le hw hf
  split_ifs at h
  · exact h
  · have : 0 ≤ 128 * (f.i + 1) * unitU w T_root := Nat.zero_le _
    omega

/-! ### Oracle simulation (`oracleDispatch`) -/

private lemma oracleDispatch_nil_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root : ℕ} (hw : 0 < w) (hx : x.length < 2 ^ w)
    {l : List HPVFrame} {k tau addr : ℕ} {f0 : HPVFrame} {o : Option HPVRet}
    (hl : l.drop k = [])
    (hf0 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (ho : match o with | none => True | some r0 => RetBounded p w r0)
    (hN : cost encHPVFrame l ≤ nRootCap p w T_root)
    (hbody : hpvBody p ((((f0, o), l), (w, 2 ^ w)), (x, T_root)) =
      oracleDispatch tau addr (w, 2 ^ w) x l k) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((f0, o), (w, 2 ^ w))
        (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      res.toEval r =
        ⟨true, true, oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr,
          TMCPU.defaultCPU.toCPU r⟩ ∧
      RetBounded p w res := by
  have him : initMem x addr < 2 ^ w := by
    unfold initMem
    split_ifs
    · exact hx
    · have hb := Bool.toNat_le (x.getD (addr - 1) false)
      have hp : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
      omega
  refine ⟨⟨true, true, initMem x addr, TMCPU.defaultCPU⟩, ?_, ?_, ?_⟩
  · exact .ret (hbody.trans (oracleDispatch_nil tau addr (w, 2 ^ w) x l k hl))
      (frameCost_cap hw hf0) (ret_enc_le_of_opt hw ho) (prod_state_le hw) (by omega)
  · simp [HPVRet.toEval, hl, oracleEnv_nil, oracleHPV_nil]
  · exact ⟨him, Or.inl rfl, ⟨Nat.zero_le _, fun _ h => by cases h⟩, Nat.zero_le _⟩

private lemma length_le_cost_list {φ : Type} (encF : φ ↪ List Bool) (l : List φ) :
    l.length ≤ cost encF l := by
  induction l with
  | nil => simp
  | cons f rest ih =>
    simp only [List.length_cons, cost_cons]
    omega

private lemma oracleDispatch_c2_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame} {k tau addr : ℕ} {f0 : HPVFrame} {o : Option HPVRet}
    {g : HPVFrame} {rest : List HPVFrame}
    (hkM : 2 * ancFree (oracleEnv r (2 ^ w) (l.drop k)) + 1 ≤ M)
    (htau : tau ≤ T_root) (haddr : addr < 2 ^ w)
    (hlmem : ∀ g' ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g')
    (hf0 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (ho : match o with | none => True | some r0 => RetBounded p w r0)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) (l.drop k)) +
      frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root)
    (hl : l.drop k = g :: rest) (ha : g.layerActive = true) (h1 : g.kind = 1)
    (hbody : hpvBody p ((((f0, o), l), (w, 2 ^ w)), (x, T_root)) =
      oracleDispatch tau addr (w, 2 ^ w) x l k)
    (hNext : ∀ r1 : HPVRet, r1.wrote = false → RetBounded p w r1 →
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) (oracleFrame tau addr k) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l ((oracleFrame tau addr k, some r1), (w, 2 ^ w))
          (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        res.toEval r =
          ⟨true, true, oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1))) tau addr,
            TMCPU.defaultCPU.toCPU r⟩ ∧
        RetBounded p w res) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((f0, o), (w, 2 ^ w))
        (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      res.toEval r =
        ⟨true, true, oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr,
          TMCPU.defaultCPU.toCPU r⟩ ∧
      RetBounded p w res := by
  have hgb := hlmem g (List.mem_of_mem_drop (hl ▸ List.mem_cons_self))
  rcases hgb with ⟨_, hgbL, hgbR, _, hgbB, hgbSigV, hgbSigW, hgbSigL, _, _, _, _, _, _, _, _,
    hgbMW, _, hgbC1, _⟩
  have hlt_len : k < l.length := by
    have hlen := congrArg List.length hl
    simp only [List.length_drop, List.length_cons] at hlen
    omega
  have hora_env := oracleEnv_drop_cons_c2 (r := r) (twoPowW := 2 ^ w) hl ha h1
  by_cases hmw : (g.mw.hasWrite && decide (addr = g.mw.addr)) = true
  · refine ⟨⟨true, true, g.mw.val, TMCPU.defaultCPU⟩, hpvCalls_ret hw (by omega) ?_ hf0 ho,
      ?_, ⟨hgbMW.2, Or.inl rfl, ⟨Nat.zero_le _, fun _ h => nomatch h⟩, Nat.zero_le _⟩⟩
    · rw [hbody, oracleDispatch_cons_c2 tau addr (w, 2 ^ w) x l k hl ha h1, ite_eq_left hmw]
    · simp only [HPVRet.toEval, hora_env, oracleHPV_c2, hmw, ↓reduceIte]
  · have hlen_le := length_le_cost_list encHPVFrame l
    have hsav : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
        (oracleFrame tau addr k) :=
      frameBounded_oracleFrame htau haddr (hlt_len.le.trans (by omega))
    have hsav_len : (encHPVFrame (oracleFrame tau addr k)).length + 1 ≤
        frameBaseConst p * unitU w T_root := nonC1_frame_len_le hw hsav (by simp [oracleFrame])
    have hsav_env : oracleEnv r (2 ^ w) (oracleFrame tau addr k :: l) =
        oracleEnv r (2 ^ w) (l.drop (k + 1)) := by rw [oracleEnv_cons_oracle]
    have hanc_eq : ancFree (oracleEnv r (2 ^ w) (l.drop k)) =
        (g.i + 2) + ancFree (oracleEnv r (2 ^ w) (oracleFrame tau addr k :: l)) := by
      simp only [hsav_env, hora_env, ancFree]
    obtain ⟨r1, hr1_calls, hr1_eq, hr1_bd, _⟩ :=
      hEval (2 * ancFree (oracleEnv r (2 ^ w) (l.drop k))) (by omega)
        (oracleFrame tau addr k :: l) g.L (g.L + g.j) addr (g.i + 2) g.σL (by rw [← hanc_eq])
        hgbL ((hgbC1 h1).1.trans hgbR) haddr (by omega) (hgbSigV (by omega)) hgbSigW hgbSigL
        (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav) (hlmem g'))
        (by
          rw [← hanc_eq, cost_cons]
          omega)
    have hr1_wrote : r1.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1)))
        g.L (g.L + g.j) addr (g.i + 2) (g.σL.toCPU r)).wrote :=
      hsav_env ▸ congrArg EvalRet.wrote hr1_eq
    have hr1_val : r1.val = (evalHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1)))
        g.L (g.L + g.j) addr (g.i + 2) (g.σL.toCPU r)).val :=
      hsav_env ▸ congrArg EvalRet.val hr1_eq
    have hstep_inl : hpvBody p ((((f0, o), l), (w, 2 ^ w)), (x, T_root)) = (.inl
        (oracleFrame tau addr k, evalFrame g.L (g.L + g.j) addr (g.i + 2) g.σL), (w, 2 ^ w)) := by
      rw [hbody, oracleDispatch_cons_c2 tau addr (w, 2 ^ w) x l k hl ha h1, ite_eq_right hmw]
    by_cases hrw : r1.wrote = true
    · refine ⟨⟨true, true, r1.val, TMCPU.defaultCPU⟩,
        hpvCalls_call hw (by omega) hstep_inl hf0 ho hr1_calls
          (hpvCalls_ret (n := nRootCap p w T_root - cost encHPVFrame l) hw (by omega)
            (by
              rw [hpvBody_oracle p _ _ _ _ _ rfl]
              simp [hrw])
            hsav hr1_bd) (by omega),
        ?_, ⟨hr1_bd.1, Or.inl rfl, ⟨Nat.zero_le _, fun _ h => by cases h⟩, Nat.zero_le _⟩⟩
      simp only [HPVRet.toEval, hora_env, oracleHPV_c2, hmw, Bool.false_eq_true, ↓reduceIte,
        ← hr1_wrote, ← hr1_val, hrw]
    · obtain ⟨res, hres_calls, hres_eq, hres_bd⟩ :=
        hNext r1 (Bool.eq_false_iff.mpr hrw) hr1_bd hsav
      exact ⟨res, hpvCalls_call hw (by omega) hstep_inl hf0 ho hr1_calls hres_calls le_rfl,
        by simpa only [hora_env, oracleHPV_c2, hmw, Bool.false_eq_true, ↓reduceIte,
          ← hr1_wrote, Bool.eq_false_iff.mpr hrw] using hres_eq,
        hres_bd⟩

private lemma codeLookup_lt {hi V : ℕ} (hV : 0 < V) :
    ∀ {M code tau v : ℕ}, codeLookup hi V M code tau = some v → v < V
  | 0, _, _, _, h => by cases h
  | M + 1, code, tau, v, h => by
    simp only [codeLookup] at h
    split_ifs at h
    · cases h
      exact Nat.mod_lt _ hV
    · exact codeLookup_lt hV h

private lemma oracleDispatch_c1_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root : ℕ} (hw : 0 < w)
    {l : List HPVFrame} {k tau addr : ℕ} {f0 : HPVFrame} {o : Option HPVRet}
    {g : HPVFrame} {rest : List HPVFrame}
    (hlmem : ∀ g' ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g')
    (hf0 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (ho : match o with | none => True | some r0 => RetBounded p w r0)
    (hN : cost encHPVFrame l ≤ nRootCap p w T_root)
    (hl : l.drop k = g :: rest) (ha : g.layerActive = true) (h2 : g.kind = 2)
    (hbody : hpvBody p ((((f0, o), l), (w, 2 ^ w)), (x, T_root)) =
      oracleDispatch tau addr (w, 2 ^ w) x l k)
    (hNext : hpvBody p ((((f0, o), l), (w, 2 ^ w)), (x, T_root)) =
        oracleDispatch tau addr (w, 2 ^ w) x l (k + 1) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l ((f0, o), (w, 2 ^ w))
          (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        res.toEval r =
          ⟨true, true, oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop (k + 1))) tau addr,
            TMCPU.defaultCPU.toCPU r⟩ ∧
        RetBounded p w res) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((f0, o), (w, 2 ^ w))
        (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      res.toEval r =
        ⟨true, true, oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr,
          TMCPU.defaultCPU.toCPU r⟩ ∧
      RetBounded p w res := by
  have hg_mem : g ∈ l := List.mem_of_mem_drop (hl ▸ List.mem_cons_self)
  rcases hlmem g hg_mem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgbMW, _⟩
  have hora_env := oracleEnv_drop_cons_c1 (r := r) (twoPowW := 2 ^ w) hl ha h2
  by_cases hlk : (codeLookup g.R (2 ^ w) g.i g.code tau).isSome = true
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlk
    have hv_lt : v < 2 ^ w := codeLookup_lt (Nat.two_pow_pos w) hv
    refine ⟨⟨true, true, v, TMCPU.defaultCPU⟩, ?_, ?_, ?_⟩
    · refine .ret ?_ (frameCost_cap hw hf0) (ret_enc_le_of_opt hw ho) (prod_state_le hw) (by omega)
      rw [hbody, oracleDispatch_cons_c1 tau addr (w, 2 ^ w) x l k hl ha h2, ite_eq_left hlk, hv]
      rfl
    · simp only [HPVRet.toEval, hora_env, oracleHPV_c1, hv]
    · exact ⟨hv_lt, Or.inl rfl, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
        Nat.zero_le _⟩
  · have hlk_none : codeLookup g.R (2 ^ w) g.i g.code tau = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun v hv => hlk (by simp [hv])
    by_cases hmw : (g.mw.hasWrite && decide (addr = g.mw.addr)) = true
    · refine ⟨⟨true, true, g.mw.val, TMCPU.defaultCPU⟩, ?_, ?_, ?_⟩
      · refine .ret ?_ (frameCost_cap hw hf0)
          (ret_enc_le_of_opt hw ho) (prod_state_le hw) (by omega)
        rw [hbody, oracleDispatch_cons_c1 tau addr (w, 2 ^ w) x l k hl ha h2, ite_eq_right hlk,
          ite_eq_left hmw]
      · simp only [HPVRet.toEval, hora_env, oracleHPV_c1, hlk_none, hmw, ↓reduceIte]
      · exact ⟨hgbMW.2, Or.inl rfl, ⟨Nat.zero_le _, fun _ h => nomatch h⟩, Nat.zero_le _⟩
    · obtain ⟨res, hrc, hreq, hrbd⟩ := hNext (by
        rw [hbody, oracleDispatch_cons_c1 tau addr (w, 2 ^ w) x l k hl ha h2, ite_eq_right hlk,
          ite_eq_right hmw])
      refine ⟨res, hrc, ?_, hrbd⟩
      rw [hreq]
      simp only [hora_env, oracleHPV_c1, hlk_none, hmw, Bool.false_eq_true, ↓reduceIte]

private lemma oracleDispatch_calls_aux {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hx : x.length < 2 ^ w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g) :
    ∀ n k, l.length - k ≤ n →
      ∀ tau addr f0 o,
        2 * ancFree (oracleEnv r (2 ^ w) (l.drop k)) + 1 ≤ M →
        k ≤ l.length → tau ≤ T_root → addr < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0 →
        (match o with | none => True | some r0 => RetBounded p w r0) →
        cost encHPVFrame l +
          stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) (l.drop k)) +
          frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root →
        hpvBody p ((((f0, o), l), (w, 2 ^ w)), (x, T_root)) =
          oracleDispatch tau addr (w, 2 ^ w) x l k →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l ((f0, o), (w, 2 ^ w))
            (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          res.toEval r =
            ⟨true, true, oracleHPV p w x (oracleEnv r (2 ^ w) (l.drop k)) tau addr,
              TMCPU.defaultCPU.toCPU r⟩ ∧
          RetBounded p w res
  | 0, k, hnk, tau, addr, f0, o, hkM, hk_len, htau, haddr, hf0, ho, hPot, hbody => by
    have hdrop : l.drop k = [] := List.drop_eq_nil_of_le (by omega)
    exact oracleDispatch_nil_calls hw hx hdrop hf0 ho (by omega) hbody
  | n + 1, k, hnk, tau, addr, f0, o, hkM, hk_len, htau, haddr, hf0, ho, hPot, hbody => by
    cases hd : l.drop k with
    | nil =>
      obtain ⟨res, hrc, hreq, hrbd⟩ := oracleDispatch_nil_calls hw hx hd hf0 ho (by omega) hbody
      exact ⟨res, hrc, hd ▸ hreq, hrbd⟩
    | cons g rest =>
      have hlt_len : k < l.length := by
        have := congrArg List.length hd
        simp only [List.length_drop, List.length_cons] at this
        omega
      by_cases h3 : g.kind = 3
      · let k' := k + min (g.i + 1) rest.length + 1
        have hk'_le : k' ≤ l.length := by
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_cons] at this
          dsimp only [k']
          omega
        have henv := oracleEnv_drop_cons_oracle (r := r) (twoPowW := 2 ^ w) hd h3
        have henv' : oracleEnv r (2 ^ w) (g :: rest) = oracleEnv r (2 ^ w) (l.drop k') := by
          rw [← hd, henv]
        obtain ⟨res, hrc, hreq, hrbd⟩ := oracleDispatch_calls_aux hw hx hEval hlmem n k' (by omega)
          tau addr f0 o (henv ▸ hkM) hk'_le htau haddr hf0 ho (henv ▸ hPot)
          (hbody.trans (oracleDispatch_cons_oracle tau addr (w, 2 ^ w) x l k hd h3))
        exact ⟨res, hrc, henv'.symm ▸ hreq, hrbd⟩
      · by_cases hact : g.layerActive = true ∧ (g.kind = 2 ∨ g.kind = 1)
        · rcases hact with ⟨ha_t, h2 | h1⟩
          · have henv := oracleEnv_drop_cons_c1 (r := r) (twoPowW := 2 ^ w) hd ha_t h2
            have hanc_eq : ancFree (oracleEnv r (2 ^ w) (l.drop (k + 1))) =
                ancFree (oracleEnv r (2 ^ w) (l.drop k)) := by rw [henv]; rfl
            obtain ⟨res, hrc, hreq, hrbd⟩ := oracleDispatch_c1_calls hw hlmem hf0 ho (by omega) hd
              ha_t h2 hbody fun hbody' => oracleDispatch_calls_aux hw hx hEval hlmem n (k + 1)
                (by omega) tau addr f0 o (hanc_eq.symm ▸ hkM) hlt_len htau haddr hf0 ho
                (hanc_eq.symm ▸ hPot) hbody'
            exact ⟨res, hrc, hd ▸ hreq, hrbd⟩
          · obtain ⟨res, hrc, hreq, hrbd⟩ := oracleDispatch_c2_calls hw hEval hkM htau haddr hlmem
              hf0 ho hPot hd ha_t h1 hbody fun r1 hrw hr1_bd hsav => by
                have hanc_le : ancFree (oracleEnv r (2 ^ w) (l.drop (k + 1))) ≤
                    ancFree (oracleEnv r (2 ^ w) (l.drop k)) := by
                  rw [oracleEnv_drop_cons_c2 (r := r) (twoPowW := 2 ^ w) hd ha_t h1]; simp [ancFree]
                have hm_anc := Nat.mul_le_mul_left (stepSlope p w T_root) hanc_le
                exact oracleDispatch_calls_aux hw hx hEval hlmem n (k + 1) (by omega) tau addr
                  (oracleFrame tau addr k) (some r1) (by omega) hlt_len htau haddr hsav hr1_bd
                  (by omega) (by rw [hpvBody_oracle p _ _ _ _ _ rfl]; simp [hrw, oracleFrame])
            exact ⟨res, hrc, hd ▸ hreq, hrbd⟩
        · have hskip : (!g.layerActive = true) ∨ g.kind ≠ 2 ∧ g.kind ≠ 1 :=
            if ha : g.layerActive = true then Or.inr (not_or.mp (by simpa [ha] using hact))
            else Or.inl (by simp [Bool.eq_false_iff.mpr ha])
          have henv := oracleEnv_drop_cons_skip (r := r) (twoPowW := 2 ^ w) hd h3 hskip
          have henv' : oracleEnv r (2 ^ w) (g :: rest) = oracleEnv r (2 ^ w) (l.drop (k + 1)) := by
            rw [← hd, henv]
          obtain ⟨res, hrc, hreq, hrbd⟩ := oracleDispatch_calls_aux hw hx hEval hlmem n (k + 1)
            (by omega) tau addr f0 o (henv ▸ hkM) hlt_len htau haddr hf0 ho (henv ▸ hPot)
            (hbody.trans (oracleDispatch_cons_skip tau addr (w, 2 ^ w) x l k hd h3 hskip))
          exact ⟨res, hrc, henv'.symm ▸ hreq, hrbd⟩

private lemma oracle_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hx : x.length < 2 ^ w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') :
    OracleSpec p w x T_root M :=
  fun l k tau addr f0 o hkM hk_len htau haddr hlmem hf0 ho hPot hbody =>
    oracleDispatch_calls_aux hw hx hEval hlmem (l.length - k) k le_rfl tau addr f0 o
      hkM hk_len htau haddr hf0 ho hPot hbody

/-! ### Base Mode simulation (`baseRun` vs `evalBase`) -/

private structure BaseLocalBounded {B : Basis} {r : ℕ} (p : Program B r) (w T_root : ℕ)
    (f0 f : HPVFrame) : Prop where
  f0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL
  kind0 : f.kind = 0
  eqL : f.L = f0.L
  eqR : f.R = f0.R
  eqTA : f.targetA = f0.targetA
  eqB : f.budget = f0.budget
  eqSig : f.σL = f0.σL
  ltLR : f0.L < f0.R
  leRT : f0.R ≤ T_root
  tA_lt : f0.targetA < 2 ^ w
  ge2B : 2 ≤ f0.budget
  leBT : f0.budget ≤ hpvBudgetMax T_root
  sigV : f0.σL.ValidRegs r
  sigW : f0.σL.WordsLt w (programPCBound p)
  sigL : f0.σL.regs.length ≤ r
  laF : f.layerActive = false
  c0 : f.code = 0
  mwN : f.mw = WriteInfo.none
  spLe : f.subPhase ≤ 2
  iLe : f.i ≤ f0.R - f0.L
  iLt : f.subPhase ≠ 2 → f.i < f0.R - f0.L
  jLe : f.j ≤ (if f.subPhase = 2 then f0.R - f0.L else f.i)
  qLt : f.q < 2 ^ w
  auxV : f.auxCPU.ValidRegs r
  auxW : f.auxCPU.WordsLt w (programPCBound p)
  auxL : f.auxCPU.regs.length ≤ r
  avLt : f.auxVal < 2 ^ w

private lemma baseLocal_frameBounded {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f0 f : HPVFrame} (h : BaseLocalBounded p w T_root f0 f) :
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
      { f0 with
        subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
        auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } := by
  have hk0 : f0.kind = 0 := by rw [h.f0_eq, evalFrame_eq]
  have hc0 : f0.code = 0 := by rw [h.f0_eq, evalFrame_eq]
  have hmw0 : f0.mw = WriteInfo.none := by rw [h.f0_eq, evalFrame_eq]
  dsimp only [FrameBounded]
  refine ⟨by rw [hk0]; decide, h.ltLR.le.trans h.leRT, h.leRT, h.tA_lt, h.leBT,
    fun _ => h.sigV, h.sigW, h.sigL,
    Nat.le_trans h.spLe (by decide), ?_, ?_, ?_, ?_, Or.inr h.auxV, h.auxW, h.auxL,
    hmw0 ▸ WriteInfo.none_wordsLt w, h.avLt,
    (fun hn => by rw [hk0] at hn; cases hn),
    (fun hn => by rw [hk0] at hn; cases hn)⟩
  · rw [ite_eq_right (by rw [hk0]; decide)]
    exact h.iLe.trans (le_trans (Nat.sub_le _ _) (h.leRT.trans (le_max_left _ _)))
  · have := h.jLe
    have := h.iLe
    have := h.leRT
    split_ifs at * <;> omega
  · rw [ite_eq_right (by simp [hk0])]
    exact hc0.le
  · exact (lt_of_lt_of_le h.qLt (Nat.le_add_left _ _)).le

private lemma baseRun_step_advance_match {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f0 f : HPVFrame} (hbd : BaseLocalBounded p w T_root f0 f)
    (hj : f.j < if f.subPhase = 2 then f0.R - f0.L else f.i)
    {addrT lv : ℕ} (hlv : lv < 2 ^ w)
    (haddr_eq : addrT = if f.subPhase = 2 then f0.targetA else f.q)
    {prev : EvalRet r} (hc : f.auxCPU.toCPU r = prev.endCPU) :
    let adv := stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, lv)
    let st := stepAdvance p w prev.endCPU lv
    let addrT' := if f.subPhase = 2 then f.targetA else f.q
    let hit := adv.2.hasWrite && decide (adv.2.addr = addrT')
    let f' := { f with
      j := f.j + 1, auxCPU := adv.1,
      auxBool := if hit then true else f.auxBool,
      auxVal := if hit then adv.2.val else f.auxVal }
    adv.1.faulted = st.1.isFaulted ∧
    (adv.1.faulted = false →
      BaseLocalBounded p w T_root f0 f' ∧
      f'.auxCPU.toCPU r = st.1 ∧
      (f'.auxBool = (if st.2.hasWrite && decide (st.2.addr = addrT) then true else prev.wrote) ∨
        f.auxBool ≠ prev.wrote)) ∧
    (adv.1.faulted = false → f.auxBool = prev.wrote → f.auxVal = prev.val →
      f'.auxBool = (if st.2.hasWrite && decide (st.2.addr = addrT) then true else prev.wrote) ∧
      f'.auxVal =
        (if st.2.hasWrite && decide (st.2.addr = addrT) then st.2.val else prev.val)) := by
  have hEq := stepAdvanceTMMin_eq p (w := w) (lv := lv) hbd.auxV
  have hWl := stepAdvanceTMMin_wordsLt (p := p) (lv := lv) hbd.auxW hlv
  dsimp only at hEq hWl
  rw [hc] at hEq
  refine ⟨by rw [← TMCPU.isFaulted_toCPU, hEq.1], ?_, ?_⟩
  · intro _
    refine ⟨⟨hbd.f0_eq, hbd.kind0, hbd.eqL, hbd.eqR, hbd.eqTA, hbd.eqB, hbd.eqSig,
      hbd.ltLR, hbd.leRT, hbd.tA_lt, hbd.ge2B, hbd.leBT, hbd.sigV, hbd.sigW, hbd.sigL,
      hbd.laF, hbd.c0, hbd.mwN, hbd.spLe, hbd.iLe, hbd.iLt, hj, hbd.qLt,
      hEq.2.2, hWl.1, hWl.2.2.trans hbd.auxL, ?_⟩, hEq.1, ?_⟩
    · dsimp only
      split_ifs <;> first | exact hWl.2.1.2 | exact hbd.avLt
    · by_cases hb : f.auxBool = prev.wrote
      · left
        simp only [hb, hbd.eqTA, ← haddr_eq, hEq.2.1]
      · exact Or.inr hb
  · intro _ hb hv
    simp only [hb, hv, hbd.eqTA, ← haddr_eq, hEq.2.1, and_self]

private lemma runWithOracle_ok_mono {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L addrT : ℕ) (σL : CPUState r) :
    ∀ {m n : ℕ}, m ≤ n → (runWithOracle p w ora L addrT σL n).ok = true →
      (runWithOracle p w ora L addrT σL m).ok = true
  | m, 0, hmn, hn => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    exact hn
  | m, n + 1, hmn, hn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hn
    · by_cases hp : (runWithOracle p w ora L addrT σL n).ok = true
      · exact runWithOracle_ok_mono p w ora L addrT σL (n := n) (by omega) hp
      · simp [runWithOracle, hp, EvalRet.fail] at hn

private lemma runWithOracle_not_faulted {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L addrT : ℕ) (σL : CPUState r) :
    ∀ n, (runWithOracle p w ora L addrT σL n).ok = true →
      (runWithOracle p w ora L addrT σL n).endCPU.isFaulted = false
  | 0, h => by
    cases hf : σL.isFaulted
    · simp only [runWithOracle, hf, Bool.false_eq_true, ↓reduceIte]
    · simp [runWithOracle, hf, EvalRet.fail] at h
  | n + 1, h => by
    simp only [runWithOracle] at h ⊢
    by_cases hp : (runWithOracle p w ora L addrT σL n).ok = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hq : stepQuery p (runWithOracle p w ora L addrT σL n).endCPU with
      | none =>
        simp only [hq] at h ⊢
        by_cases hf : (stepAdvance p w
            (runWithOracle p w ora L addrT σL n).endCPU 0).1.isFaulted = true
        · simp only [hf, ↓reduceIte] at h
          exact absurd h (by simp [EvalRet.fail])
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> exact Bool.eq_false_iff.mpr hf
      | some a =>
        simp only [hq] at h ⊢
        by_cases hf : (stepAdvance p w
            (runWithOracle p w ora L addrT σL n).endCPU (ora (L + n) a)).1.isFaulted = true
        · simp only [hf, ↓reduceIte] at h
          exact absurd h (by simp [EvalRet.fail])
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> exact Bool.eq_false_iff.mpr hf
    · simp [hp, EvalRet.fail] at h

private lemma evalHPV_eq_of_base_fail {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r)
    (hLR : L < R) (hB : 2 ≤ budget)
    (hf : (evalBase p w (oracleHPV p w x env) L R targetA σL).ok = false) :
    evalHPV p w x env L R targetA budget σL =
      if L + 2 ≤ R then
        let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL
        if r2.ok then r2 else
          tryC1 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL
      else EvalRet.fail := by
  rw [evalHPV_eq]
  simp [show ¬ R ≤ L by omega, show ¬ budget < 2 by omega, hf]

private lemma baseRun_tryC2_fail {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root : ℕ}
    {l : List HPVFrame} {f0 : HPVFrame} {c0 : HPVFrame × Option HPVRet}
    (hLR : f0.L < f0.R) (hB : 2 ≤ f0.budget)
    (hTryC2 : ∀ c' : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
      (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if f0.L + 2 ≤ f0.R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
        else EvalRet.fail)
    (hc1 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc2 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w))
    (hbf : (evalBase p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L f0.R f0.targetA (f0.σL.toCPU r)).ok = false) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r) := by
  obtain ⟨res, hrc, hrbd, hvr, hreq⟩ := hTryC2 c0 hc1 hc2 hbody
  refine ⟨res, hrc, hrbd, hvr, hreq.trans ?_⟩
  exact (evalHPV_eq_of_base_fail p w x (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget
    (f0.σL.toCPU r) hLR hB hbf).symm

private lemma runWithOracle_succ_of_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L addrT : ℕ) (σL : CPUState r) (j lv : ℕ)
    (hpok : (runWithOracle p w ora L addrT σL j).ok = true)
    (hlv : lv = match stepQuery p (runWithOracle p w ora L addrT σL j).endCPU with
      | some a => ora (L + j) a | none => 0) :
    runWithOracle p w ora L addrT σL (j + 1) =
      let (σ', wr) := stepAdvance p w (runWithOracle p w ora L addrT σL j).endCPU lv
      if σ'.isFaulted then EvalRet.fail
      else if wr.hasWrite && decide (wr.addr = addrT) then ⟨true, true, wr.val, σ'⟩
      else ⟨true, (runWithOracle p w ora L addrT σL j).wrote,
        (runWithOracle p w ora L addrT σL j).val, σ'⟩ := by
  simp only [runWithOracle, hpok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hsq : stepQuery p (runWithOracle p w ora L addrT σL j).endCPU <;>
    simp only [hsq] at hlv ⊢ <;> subst hlv <;> rfl

private lemma runWithOracle_step_eq {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f0 f : HPVFrame} (hbd : BaseLocalBounded p w T_root f0 f)
    (hj : f.j < if f.subPhase = 2 then f0.R - f0.L else f.i)
    {ora : ℕ → ℕ → ℕ} {addrT lv : ℕ} (hlv : lv < 2 ^ w)
    (haddr_eq : addrT = if f.subPhase = 2 then f0.targetA else f.q)
    (hpok : (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).ok = true)
    (hcpu : f.auxCPU.toCPU r = (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).endCPU)
    (hbool : f.auxBool = (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).wrote)
    (hval : f.auxVal = (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).val)
    (hlv_eq : lv = match stepQuery p
        (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).endCPU with
      | some a => ora (f0.L + f.j) a | none => 0) :
    let adv := stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, lv)
    let addrT' := if f.subPhase = 2 then f.targetA else f.q
    let hit := adv.2.hasWrite && decide (adv.2.addr = addrT')
    let f' := { f with
      j := f.j + 1, auxCPU := adv.1,
      auxBool := if hit then true else f.auxBool,
      auxVal := if hit then adv.2.val else f.auxVal }
    let next := runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) (f.j + 1)
    (adv.1.faulted = true → next.ok = false) ∧
    (adv.1.faulted = false →
      BaseLocalBounded p w T_root f0 f' ∧ next.ok = true ∧
      f'.auxCPU.toCPU r = next.endCPU ∧ f'.auxBool = next.wrote ∧ f'.auxVal = next.val) := by
  have hadv := baseRun_step_advance_match hbd hj hlv haddr_eq hcpu
  dsimp only at hadv
  rw [runWithOracle_succ_of_eq p w ora f0.L addrT (f0.σL.toCPU r) f.j lv hpok hlv_eq]
  cases hst : stepAdvance p w (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).endCPU lv with
  | mk σ' wr =>
    have hfa : (stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, lv)).1.faulted = σ'.isFaulted := by
      simpa only [hst] using hadv.1
    refine ⟨fun hf => ?_, fun hnf => ?_⟩
    · have hf' : σ'.isFaulted = true := hfa ▸ hf
      simp only [hf', ↓reduceIte, EvalRet.fail]
    · have hnf' : σ'.isFaulted = false := hfa ▸ hnf
      have h1 := hadv.2.1 hnf
      have h2 := hadv.2.2 hnf hbool hval
      simp only [hst] at h1 h2
      refine ⟨h1.1, ?_, ?_, ?_, ?_⟩
      · simp only [hnf', Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      · simp only [hnf', Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> exact h1.2.1
      · simp only [hnf', Bool.false_eq_true, ↓reduceIte, h2.1]
        split_ifs <;> rfl
      · simp only [hnf', Bool.false_eq_true, ↓reduceIte, h2.2]
        split_ifs <;> rfl

private lemma baseLocal_saved_eq {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f0 f : HPVFrame} (hbd : BaseLocalBounded p w T_root f0 f) :
    { f0 with
      subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
      auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } = f ∧
    f0.kind = 0 ∧ f0.layerActive = false := by
  have hk0 : f0.kind = 0 := by rw [hbd.f0_eq, evalFrame_eq]
  have hla0 : f0.layerActive = false := by rw [hbd.f0_eq, evalFrame_eq]
  have hc0_eq : f0.code = 0 := by rw [hbd.f0_eq, evalFrame_eq]
  have hmw0 : f0.mw = WriteInfo.none := by rw [hbd.f0_eq, evalFrame_eq]
  refine ⟨?_, hk0, hla0⟩
  cases f
  simp only [HPVFrame.mk.injEq]
  exact ⟨hk0.trans hbd.kind0.symm, hbd.eqL.symm, hbd.eqR.symm, hbd.eqTA.symm, hbd.eqB.symm,
    hbd.eqSig.symm, hla0.trans hbd.laF.symm, trivial, trivial, trivial, hc0_eq.trans hbd.c0.symm,
    trivial, trivial, hmw0.trans hbd.mwN.symm, trivial, trivial⟩

private lemma baseBody_saved_some_eq {B : Basis} {r : ℕ} (p : Program B r) (f0 f saved : HPVFrame)
    (r1 : HPVRet) (l : List HPVFrame) (s : ℕ × ℕ) (a : List Bool × ℕ)
    (hsk : saved.kind = 0)
    (hsav : saved = { f0 with
      subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
      auxBool := f.auxBool, auxVal := f.auxVal, q := f.q })
    (hsf : saved = f) :
    hpvBody p ((((saved, some r1), l), s), a) =
      let adv := stepAdvanceTMMin p (s, f.auxCPU, r1.val)
      if adv.1.faulted then tryC2Start f0 s
      else
        let wr := adv.2.hasWrite &&
          decide (adv.2.addr = if f.subPhase = 2 then f.targetA else f.q)
        baseRun p f0 { f with
          j := f.j + 1, auxCPU := adv.1,
          auxBool := if wr then true else f.auxBool,
          auxVal := if wr then adv.2.val else f.auxVal } s := by
  rw [hpvBody_eq, ite_eq_left hsk]
  dsimp only [baseBody, Option.isSome_some, Option.getD_some]
  subst hsf
  by_cases hft : (stepAdvanceTMMin p (s, saved.auxCPU, r1.val)).1.faulted = true
  · simp only [hft, ↓reduceIte]
    exact hsav.symm ▸ baseLocal_tryC2_eq f0 saved s
  · simp only [hft, ↓reduceIte]
    exact hsav.symm ▸ baseRun_with_eq p f0 saved _ s

private lemma baseRun_sq_some_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f0 f : HPVFrame} {c0 : HPVFrame × Option HPVRet}
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f0.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hAncM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : ∀ c' : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
      (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if f0.L + 2 ≤ f0.R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
        else EvalRet.fail)
    (hbd : BaseLocalBounded p w T_root f0 f)
    (hj_lt : f.j < if f.subPhase = 2 then f0.R - f0.L else f.i)
    {addrT : ℕ} (haddr : addrT = if f.subPhase = 2 then f0.targetA else f.q)
    (hpok : (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L addrT (f0.σL.toCPU r) f.j).ok = true)
    (hcpu : f.auxCPU.toCPU r = (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L addrT (f0.σL.toCPU r) f.j).endCPU)
    (hbool : f.auxBool = (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L addrT (f0.σL.toCPU r) f.j).wrote)
    (hval : f.auxVal = (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L addrT (f0.σL.toCPU r) f.j).val)
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hsq : (stepQueryTM p f.auxCPU).isSome = true)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      (.inl ({ f0 with
        subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
        auxBool := f.auxBool, auxVal := f.auxVal, q := f.q },
        oracleFrame (f.L + f.j) ((stepQueryTM p f.auxCPU).getD 0) 0), (w, 2 ^ w)))
    (hbf : (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L addrT (f0.σL.toCPU r)
      (if f.subPhase = 2 then f0.R - f0.L else f.i)).ok = false →
      (evalBase p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L f0.R f0.targetA (f0.σL.toCPU r)).ok = false)
    (hStep : ∀ saved : HPVFrame, ∀ r1 : HPVRet,
      saved = { f0 with
        subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
        auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } →
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) saved →
      RetBounded p w r1 →
      let adv := stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, r1.val)
      adv.1.faulted = false →
      ∀ f', f' = { f with
        j := f.j + 1, auxCPU := adv.1,
        auxBool := if adv.2.hasWrite &&
            decide (adv.2.addr = if f.subPhase = 2 then f.targetA else f.q)
          then true else f.auxBool,
        auxVal := if adv.2.hasWrite &&
            decide (adv.2.addr = if f.subPhase = 2 then f.targetA else f.q)
          then adv.2.val else f.auxVal } →
      BaseLocalBounded p w T_root f0 f' →
      (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L addrT (f0.σL.toCPU r) (f.j + 1)).ok = true →
      f'.auxCPU.toCPU r = (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L addrT (f0.σL.toCPU r) (f.j + 1)).endCPU →
      f'.auxBool = (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L addrT (f0.σL.toCPU r) (f.j + 1)).wrote →
      f'.auxVal = (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L addrT (f0.σL.toCPU r) (f.j + 1)).val →
      hpvBody p ((((saved, some r1), l), (w, 2 ^ w)), (x, T_root)) = baseRun p f0 f' (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l ((saved, some r1), (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
          (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
          f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r) := by
  set aQ := (stepQueryTM p f.auxCPU).getD 0
  have hsq_eq : stepQueryTM p f.auxCPU = some aQ := by
    cases h : stepQueryTM p f.auxCPU with | none => simp [h] at hsq | some v => simp [aQ, h]
  have haQ_eq : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L addrT (f0.σL.toCPU r) f.j).endCPU = some aQ := by rw [← hcpu, ← stepQueryTM_eq, hsq_eq]
  have haQ_lt : aQ < 2 ^ w := stepQueryTM_wordsLt p hbd.auxW hsq_eq
  set saved := ({ f0 with
    subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
    auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } : HPVFrame)
  obtain ⟨hsf, hk0, hla0⟩ := baseLocal_saved_eq hbd
  have hsk : saved.kind = 0 := by simp [saved, hk0]
  have hsav_bd := baseLocal_frameBounded hbd
  have hsav_len : (encHPVFrame saved).length + 1 ≤ frameBaseConst p * unitU w T_root :=
    nonC1_frame_len_le hw hsav_bd (by simp [saved, hk0])
  have hsav_env : oracleEnv r (2 ^ w) (saved :: l) = oracleEnv r (2 ^ w) l :=
    oracleEnv_cons_nonLayer r (2 ^ w) (by simp [saved, hk0])
      (by simp [HPVFrame.toLayer?, saved, hla0]) l
  have hsl1 : frameBaseConst p * unitU w T_root ≤ stepSlope p w T_root := by
    unfold stepSlope
    exact Nat.mul_le_mul_right _ (by omega)
  have hsl : 2 * (frameBaseConst p * unitU w T_root) ≤ stepSlope p w T_root * f0.budget :=
    (Nat.mul_le_mul_left 2 hsl1).trans
      ((Nat.mul_comm 2 _).trans_le (Nat.mul_le_mul_left (stepSlope p w T_root) hbd.ge2B))
  have htau : f.L + f.j ≤ T_root := by
    have hAll : f.L = f0.L ∧ f.R = f0.R ∧ f0.R ≤ T_root ∧ f.i ≤ f0.R - f0.L ∧ f0.L < f0.R :=
      ⟨hbd.eqL, hbd.eqR, hbd.leRT, hbd.iLe, hbd.ltLR⟩
    split_ifs at hj_lt <;> omega
  have hPot' := hPot
  rw [Nat.mul_add] at hPot'
  obtain ⟨r1, hr1_calls, hr1_eq, hr1_bd⟩ := hOra (saved :: l) 0 (f.L + f.j) aQ
    (oracleFrame (f.L + f.j) aQ 0) none
    (by simpa only [List.drop_zero, hsav_env] using hAncM) (Nat.zero_le _) htau haQ_lt
    (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav_bd) (hlmem g'))
    (frameBounded_oracleFrame htau haQ_lt (Nat.zero_le _)) trivial
    (by rw [List.drop_zero, hsav_env, cost_cons]; omega)
    (hpvBody_oracle p _ _ _ _ _ rfl)
  have hlv_eq : r1.val = match stepQuery p (runWithOracle p w (oracleHPV p w x
      (oracleEnv r (2 ^ w) l)) f0.L addrT (f0.σL.toCPU r) f.j).endCPU with
      | some a => oracleHPV p w x (oracleEnv r (2 ^ w) l) (f0.L + f.j) a | none => 0 := by
    rw [haQ_eq]
    simpa [HPVRet.toEval, hsav_env, hbd.eqL] using congrArg EvalRet.val hr1_eq
  have hrw := runWithOracle_step_eq hbd hj_lt hr1_bd.1 haddr hpok hcpu hbool hval hlv_eq
  have hres1_body := baseBody_saved_some_eq p f0 f saved r1 l (w, 2 ^ w) (x, T_root) hsk rfl hsf
  dsimp only at hrw hres1_body
  by_cases hflt : (stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, r1.val)).1.faulted = true
  · obtain ⟨res, hrc, hrbd, hvr, hreq⟩ := baseRun_tryC2_fail hbd.ltLR hbd.ge2B hTryC2 hsav_bd
      hr1_bd (by simpa only [hflt, ↓reduceIte] using hres1_body)
      (hbf (Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
        ((hrw.1 hflt).symm.trans (runWithOracle_ok_mono p w _ f0.L addrT _ hj_lt h))))
    exact ⟨res, hpvCalls_call hw (by omega) hbody hc01 hc02 hr1_calls hrc le_rfl,
      hrbd, hvr, hreq⟩
  · have hnf := Bool.eq_false_iff.mpr hflt
    obtain ⟨hbd', hok', hcpu', hbool', hval'⟩ := hrw.2 hnf
    obtain ⟨res, hrc, hrbd, hvr, hreq⟩ := hStep saved r1 rfl hsav_bd hr1_bd hnf _ rfl hbd'
      hok' hcpu' hbool' hval' (by simpa only [hnf, Bool.false_eq_true, ↓reduceIte] using hres1_body)
    exact ⟨res, hpvCalls_call hw (by omega) hbody hc01 hc02 hr1_calls hrc le_rfl,
      hrbd, hvr, hreq⟩

private lemma runWithOracle_ok_endCPU_indep {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L a1 a2 : ℕ) (σL : CPUState r) :
    ∀ n, (runWithOracle p w ora L a1 σL n).ok = (runWithOracle p w ora L a2 σL n).ok ∧
      (runWithOracle p w ora L a1 σL n).endCPU = (runWithOracle p w ora L a2 σL n).endCPU
  | 0 => by cases hf : σL.isFaulted <;> simp [runWithOracle, hf]
  | n + 1 => by
    have ih := runWithOracle_ok_endCPU_indep p w ora L a1 a2 σL n
    simp only [runWithOracle]
    by_cases hp : (runWithOracle p w ora L a1 σL n).ok = true
    · have hp2 : (runWithOracle p w ora L a2 σL n).ok = true := ih.1 ▸ hp
      simp only [hp, hp2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih.2]
      cases hq : stepQuery p (runWithOracle p w ora L a2 σL n).endCPU with
      | none =>
        dsimp only
        by_cases hf : (stepAdvance p w
            (runWithOracle p w ora L a2 σL n).endCPU 0).1.isFaulted = true
        · simp only [hf, ↓reduceIte, and_self]
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp
      | some a =>
        dsimp only
        by_cases hf : (stepAdvance p w
            (runWithOracle p w ora L a2 σL n).endCPU (ora (L + n) a)).1.isFaulted = true
        · simp only [hf, ↓reduceIte, and_self]
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp
    · have hp2 : (runWithOracle p w ora L a2 σL n).ok ≠ true := ih.1 ▸ hp
      have hpf := Bool.eq_false_iff.mpr hp
      have hp2f := Bool.eq_false_iff.mpr hp2
      simp only [hpf, hp2f, Bool.not_false, ↓reduceIte, and_self]

private lemma baseRun_runWithOracle_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f0 : HPVFrame}
    (hf0_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f0.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hAncM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : ∀ c0 : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
      (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if f0.L + 2 ≤ f0.R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
        else EvalRet.fail) :
    ∀ rem f c0, BaseLocalBounded p w T_root f0 f →
      (if f.subPhase = 2 then f0.R - f0.L else f.i) - f.j ≤ rem →
      ∀ addrT, addrT = (if f.subPhase = 2 then f0.targetA else f.q) →
      let ora := oracleHPV p w x (oracleEnv r (2 ^ w) l)
      let lim := if f.subPhase = 2 then f0.R - f0.L else f.i
      let prev := runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j
      prev.ok = true → f.auxCPU.toCPU r = prev.endCPU →
      f.auxBool = prev.wrote → f.auxVal = prev.val →
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
      (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = baseRun p f0 f (w, 2 ^ w) →
      ((runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) lim).ok = false →
        (evalBase p w ora f0.L f0.R f0.targetA (f0.σL.toCPU r)).ok = false) →
      (∀ (cLim : HPVFrame × Option HPVRet),
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) cLim.1 →
        (match cLim.2 with | none => True | some r0 => RetBounded p w r0) →
        ∀ fLim : HPVFrame, BaseLocalBounded p w T_root f0 fLim →
        fLim.subPhase = f.subPhase → fLim.i = f.i → fLim.j = lim → fLim.q = f.q →
        let rLim := runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) lim
        rLim.ok = true → fLim.auxCPU.toCPU r = rLim.endCPU →
        fLim.auxBool = rLim.wrote → fLim.auxVal = rLim.val →
        hpvBody p (((cLim, l), (w, 2 ^ w)), (x, T_root)) = baseRun p f0 fLim (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (cLim, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
            f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
          f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
  | 0, f, c0, hbd, _, _, _, hpok, hcpu, hbool, hval, hc01, hc02, hbody, _, hDone => by
    have hj_eq : f.j = if f.subPhase = 2 then f0.R - f0.L else f.i := by
      have := hbd.jLe
      omega
    exact hDone c0 hc01 hc02 f hbd rfl rfl hj_eq rfl (hj_eq ▸ hpok) (hj_eq ▸ hcpu)
      (hj_eq ▸ hbool) (hj_eq ▸ hval) hbody
  | rem + 1, f, c0, hbd, hrem, addrT, haddr, hpok, hcpu, hbool, hval, hc01, hc02,
      hbody, hbf, hDone => by
    by_cases hj_lt : f.j < if f.subPhase = 2 then f0.R - f0.L else f.i
    · have hunf := baseRun_step_lt p f0 f (w, 2 ^ w) hbd.spLe (hbd.eqL ▸ hbd.eqR ▸ hbd.ltLR)
        (hbd.eqL ▸ hbd.eqR ▸ hbd.iLe) (fun h => hbd.eqL ▸ hbd.eqR ▸ hbd.iLt h)
        (hbd.eqL ▸ hbd.eqR ▸ hj_lt)
      by_cases hsq : (stepQueryTM p f.auxCPU).isSome = true
      · rw [ite_eq_left hsq] at hunf
        exact baseRun_sq_some_calls hw hOra hlmem hPot hAncM hTryC2 hbd hj_lt haddr hpok hcpu
          hbool hval hc01 hc02 hsq (hbody.trans hunf) hbf fun saved r1 _ hsbd hr1bd _ f' hf'_eq
            hfbd hok' hcpu' hbool' hval' hbody' =>
          have ⟨hj', hsp', hi', hq'⟩ : f'.j = f.j + 1 ∧ f'.subPhase = f.subPhase ∧
              f'.i = f.i ∧ f'.q = f.q := by simp [hf'_eq]
          baseRun_runWithOracle_calls hw hOra hlmem hf0_bd hPot hAncM hTryC2 rem f' (saved, some r1)
            hfbd (by rw [hj', hsp', hi']; omega) addrT (hsp' ▸ hq' ▸ haddr) (hj'.symm ▸ hok')
            (hj'.symm ▸ hcpu') (hj'.symm ▸ hbool') (hj'.symm ▸ hval') hsbd hr1bd hbody'
            (fun h => hbf (hsp' ▸ hi' ▸ h))
            fun cLim hcL1 hcL2 fLim hb' hs'' hi'' hj'' hq'' hrL hcL hboL hvaL hbyL =>
              have hlim_eq : (if f'.subPhase = 2 then f0.R - f0.L else f'.i) =
                  (if f.subPhase = 2 then f0.R - f0.L else f.i) := hsp' ▸ hi' ▸ rfl
              hDone cLim hcL1 hcL2 fLim hb' (hs''.trans hsp') (hi''.trans hi')
                (hj''.trans hlim_eq) (hq''.trans hq') (hlim_eq ▸ hrL) (hlim_eq ▸ hcL)
                (hlim_eq ▸ hboL) (hlim_eq ▸ hvaL) hbyL
      · rw [ite_eq_right hsq] at hunf
        have hqn : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            f0.L addrT (f0.σL.toCPU r) f.j).endCPU = none := by
          rw [← hcpu, ← stepQueryTM_eq]
          exact Option.eq_none_iff_forall_ne_some.mpr fun v hv => hsq (by simp [hv])
        have hrw := runWithOracle_step_eq hbd hj_lt (Nat.two_pow_pos w) haddr hpok hcpu hbool hval
          (by rw [hqn])
        dsimp only at hrw
        by_cases hflt : (stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, 0)).1.faulted = true
        · rw [ite_eq_left hflt] at hunf
          exact baseRun_tryC2_fail hbd.ltLR hbd.ge2B hTryC2 hc01 hc02 (hbody.trans hunf)
            (hbf (Bool.eq_false_iff.mpr fun h => Bool.false_ne_true ((hrw.1 hflt).symm.trans
              (runWithOracle_ok_mono p w _ f0.L addrT _ hj_lt h))))
        · have hnf : (stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, 0)).1.faulted = false :=
            Bool.eq_false_iff.mpr hflt
          rw [ite_eq_right hflt] at hunf
          obtain ⟨hbd', hok', hcpu', hbool', hval'⟩ := hrw.2 hnf
          exact baseRun_runWithOracle_calls hw hOra hlmem hf0_bd hPot hAncM hTryC2 rem _ c0
            hbd' (by dsimp only; omega) addrT haddr hok' hcpu' hbool' hval' hc01 hc02
            (hbody.trans hunf) hbf hDone
    · have hj_eq : f.j = if f.subPhase = 2 then f0.R - f0.L else f.i := by
        have := hbd.jLe
        omega
      exact hDone c0 hc01 hc02 f hbd rfl rfl hj_eq rfl (hj_eq ▸ hpok) (hj_eq ▸ hcpu)
        (hj_eq ▸ hbool) (hj_eq ▸ hval) hbody

private lemma baseRun_phase2_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f0 : HPVFrame}
    (hf0_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL)
    (hLR : f0.L < f0.R) (hRT : f0.R ≤ T_root) (htAw : f0.targetA < 2 ^ w)
    (hB2 : 2 ≤ f0.budget) (hBT : f0.budget ≤ hpvBudgetMax T_root)
    (hσnf : f0.σL.faulted = false) (hσv : f0.σL.ValidRegs r)
    (hσw : f0.σL.WordsLt w (programPCBound p)) (hσl : f0.σL.regs.length ≤ r)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f0.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hAncM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : ∀ c0 : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
      (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if f0.L + 2 ≤ f0.R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
        else EvalRet.fail)
    {d : ℕ} (hdLe : d ≤ f0.R - f0.L)
    (hall : allOk (f0.R - f0.L) (baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L (f0.σL.toCPU r)) = true)
    {c0 : HPVFrame × Option HPVRet}
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      baseRun p f0 { f0 with
        subPhase := 2, i := d, j := 0, auxCPU := f0.σL, auxBool := false,
        auxVal := 0, q := f0.targetA } (w, 2 ^ w)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r) := by
  have hk0 : f0.kind = 0 := by rw [hf0_eq, evalFrame_eq]
  have hla : f0.layerActive = false := by rw [hf0_eq, evalFrame_eq]
  have hc0_eq : f0.code = 0 := by rw [hf0_eq, evalFrame_eq]
  have hmw : f0.mw = WriteInfo.none := by rw [hf0_eq, evalFrame_eq]
  have hbd2 : BaseLocalBounded p w T_root f0 { f0 with
      subPhase := 2, i := d, j := 0,
      auxCPU := f0.σL, auxBool := false, auxVal := 0, q := f0.targetA } :=
    ⟨hf0_eq, hk0, rfl, rfl, rfl, rfl, rfl, hLR, hRT, htAw, hB2, hBT, hσv, hσw, hσl,
      hla, hc0_eq, hmw, by dsimp only; omega, hdLe, fun h => absurd rfl h, Nat.zero_le _, htAw,
      hσv, hσw, hσl, Nat.two_pow_pos w⟩
  have hnf_cpu : (f0.σL.toCPU r).isFaulted = false := (TMCPU.isFaulted_toCPU f0.σL).trans hσnf
  refine baseRun_runWithOracle_calls hw hOra hlmem hf0_bd hPot hAncM hTryC2 (f0.R - f0.L)
    _ c0 hbd2 (by simp) f0.targetA rfl (by simp [runWithOracle, hnf_cpu])
    (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
    (by simp [runWithOracle, hnf_cpu]) hc01 hc02 hbody
    (fun hf => by dsimp only at hf; rw [ite_eq_left rfl] at hf; simp [evalBase, hall, hf])
    fun cLim hcL1 hcL2 fLim hbdL hspL hiL hjL _ hrLim hcpuL hboolL hvalL hbodyL => ?_
  simp only [↓reduceIte] at hjL hrLim hcpuL hboolL hvalL
  have hunf2 := baseRun_step_phase2 p f0 fLim (w, 2 ^ w) hspL (hbdL.eqL ▸ hbdL.eqR ▸ hLR)
    (hbdL.eqL ▸ hbdL.eqR ▸ hbdL.iLe) (hbdL.eqL ▸ hbdL.eqR ▸ hjL)
  have hnfL : fLim.auxCPU.faulted = false := by
    rw [← TMCPU.isFaulted_toCPU, hcpuL]
    exact runWithOracle_not_faulted p w _ f0.L f0.targetA _ (f0.R - f0.L) hrLim
  rw [ite_eq_right (by simp [hnfL])] at hunf2
  refine ⟨⟨true, fLim.auxBool, fLim.auxVal, fLim.auxCPU⟩,
    .ret (hbodyL.trans hunf2) (frameCost_cap hw hcL1) (ret_enc_le_of_opt hw hcL2)
      (prod_state_le hw) (by omega), ⟨hbdL.avLt, Or.inr hbdL.auxV, hbdL.auxW, hbdL.auxL⟩,
      hbdL.auxV, ?_⟩
  have hbase_eq : evalBase p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L f0.R f0.targetA (f0.σL.toCPU r) =
      runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L f0.targetA (f0.σL.toCPU r)
        (f0.R - f0.L) := by
    simp [evalBase, hall]
  have hev_eq : evalHPV p w x (oracleEnv r (2 ^ w) l)
      f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r) =
      runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L f0.targetA (f0.σL.toCPU r)
        (f0.R - f0.L) := by
    rw [evalHPV_eq]
    simp [show ¬ f0.R ≤ f0.L by omega, show ¬ f0.budget < 2 by omega, hbase_eq, hrLim]
  rw [hev_eq]
  rcases hr : runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L f0.targetA (f0.σL.toCPU r) (f0.R - f0.L) with ⟨ok, wr, val, cpu⟩
  rw [hr] at hrLim hcpuL hboolL hvalL
  dsimp only at hrLim hcpuL hboolL hvalL
  simp only [HPVRet.toEval, hboolL, hvalL, hcpuL, hrLim]

private lemma baseStepOk_false_imp_evalBase_false {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L R targetA d : ℕ) (σL : CPUState r)
    (hd : d < R - L) (hb : baseStepOk p w ora L σL d = false) :
    (evalBase p w ora L R targetA σL).ok = false := by
  simp only [evalBase]
  by_cases ha : allOk (R - L) (baseStepOk p w ora L σL) = true
  · exact absurd ((allOk_eq_true_iff.mp ha) d hd) (by simp [hb])
  · simp [ha, EvalRet.fail]

private lemma baseLocal_frame_with_eq {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {f0 fLim : HPVFrame} (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL)
    (hbdL : BaseLocalBounded p w T_root f0 fLim) :
    ∀ sp i' j' ac' ab' av' q',
      ({ fLim with
        subPhase := sp, i := i', j := j', auxCPU := ac', auxBool := ab',
        auxVal := av', q := q' } : HPVFrame) =
      { f0 with
        subPhase := sp, i := i', j := j', auxCPU := ac', auxBool := ab',
        auxVal := av', q := q' } := by
  have hk0' : f0.kind = 0 := by rw [hf0_eq, evalFrame_eq]
  have hla' : f0.layerActive = false := by rw [hf0_eq, evalFrame_eq]
  have hc0' : f0.code = 0 := by rw [hf0_eq, evalFrame_eq]
  have hmw' : f0.mw = WriteInfo.none := by rw [hf0_eq, evalFrame_eq]
  intro sp i' j' ac' ab' av' q'
  cases fLim
  simp only [HPVFrame.mk.injEq]
  exact ⟨hbdL.kind0.trans hk0'.symm, hbdL.eqL, hbdL.eqR, hbdL.eqTA, hbdL.eqB, hbdL.eqSig,
    hbdL.laF.trans hla'.symm, trivial, trivial, trivial, hbdL.c0.trans hc0'.symm, trivial, trivial,
    hbdL.mwN.trans hmw'.symm, trivial, trivial⟩

private lemma baseRun_phase1_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f0 : HPVFrame}
    (hf0_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL)
    (hLR : f0.L < f0.R) (hRT : f0.R ≤ T_root) (htAw : f0.targetA < 2 ^ w)
    (hB2 : 2 ≤ f0.budget) (hBT : f0.budget ≤ hpvBudgetMax T_root)
    (hσnf : f0.σL.faulted = false) (hσv : f0.σL.ValidRegs r)
    (hσw : f0.σL.WordsLt w (programPCBound p)) (hσl : f0.σL.regs.length ≤ r)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f0.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hAncM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : ∀ c0 : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
      (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if f0.L + 2 ≤ f0.R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
        else EvalRet.fail)
    {d aQ : ℕ} (hdLt : d < f0.R - f0.L) (haQ_lt : aQ < 2 ^ w)
    (hrcur_ok : (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L 0 (f0.σL.toCPU r) d).ok = true)
    (hrcur_sq : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L 0 (f0.σL.toCPU r) d).endCPU = some aQ)
    {c0 : HPVFrame × Option HPVRet}
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      baseRun p f0 { f0 with
        subPhase := 1, i := d, j := 0, auxCPU := f0.σL, auxBool := false,
        auxVal := 0, q := aQ } (w, 2 ^ w))
    (hNext : ∀ c1 : HPVFrame × Option HPVRet,
      baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L (f0.σL.toCPU r) d = true →
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c1.1 →
      (match c1.2 with | none => True | some r0 => RetBounded p w r0) →
      (if d + 1 < f0.R - f0.L then
        hpvBody p (((c1, l), (w, 2 ^ w)), (x, T_root)) =
          baseRun p f0 { f0 with
            subPhase := 0, i := d + 1, j := 0, auxCPU := f0.σL,
            auxBool := false, auxVal := 0, q := aQ } (w, 2 ^ w)
       else
        hpvBody p (((c1, l), (w, 2 ^ w)), (x, T_root)) =
          baseRun p f0 { f0 with
            subPhase := 2, i := d, j := 0, auxCPU := f0.σL, auxBool := false,
            auxVal := 0, q := f0.targetA } (w, 2 ^ w)) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c1, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
          f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r) := by
  have hk0 : f0.kind = 0 := by rw [hf0_eq, evalFrame_eq]
  have hla : f0.layerActive = false := by rw [hf0_eq, evalFrame_eq]
  have hc0_eq : f0.code = 0 := by rw [hf0_eq, evalFrame_eq]
  have hmw : f0.mw = WriteInfo.none := by rw [hf0_eq, evalFrame_eq]
  have hbd1 : BaseLocalBounded p w T_root f0 { f0 with
      subPhase := 1, i := d, j := 0,
      auxCPU := f0.σL, auxBool := false, auxVal := 0, q := aQ } :=
    ⟨hf0_eq, hk0, rfl, rfl, rfl, rfl, rfl, hLR, hRT, htAw, hB2, hBT, hσv, hσw, hσl,
      hla, hc0_eq, hmw, by dsimp only; omega, hdLt.le, fun _ => hdLt, Nat.zero_le _, haQ_lt,
      hσv, hσw, hσl, Nat.two_pow_pos w⟩
  have hnf_cpu : (f0.σL.toCPU r).isFaulted = false := (TMCPU.isFaulted_toCPU f0.σL).trans hσnf
  refine baseRun_runWithOracle_calls hw hOra hlmem hf0_bd hPot hAncM hTryC2 d _ c0 hbd1 (by simp)
    aQ rfl (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
    (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu]) hc01 hc02 hbody
    (fun hchkf => baseStepOk_false_imp_evalBase_false p w _ f0.L f0.R f0.targetA d
      (f0.σL.toCPU r) hdLt (by
        dsimp only at hchkf; rw [ite_eq_right (by decide)] at hchkf
        simp [baseStepOk, hrcur_ok, hrcur_sq, hchkf]))
    fun cLim hcL1 hcL2 fLim hbdL hspL hiL hjL hqL hrLim hcpuL hboolL _ hbodyL => ?_
  dsimp only at hspL hiL hjL hqL hrLim hcpuL hboolL
  have hne12 : (1 : ℕ) ≠ 2 := by decide
  rw [ite_eq_right hne12] at hjL hrLim hcpuL hboolL
  have hunf1 := baseRun_step_phase1 p f0 fLim (w, 2 ^ w) hspL (hbdL.eqL ▸ hbdL.eqR ▸ hLR)
    (hbdL.eqL ▸ hbdL.eqR ▸ (hiL ▸ hdLt)) (hjL.trans hiL.symm)
  have hnfL : fLim.auxCPU.faulted = false := by
    rw [← TMCPU.isFaulted_toCPU, hcpuL]
    exact runWithOracle_not_faulted p w _ f0.L aQ _ d hrLim
  by_cases hwr : fLim.auxBool = true
  · rw [ite_eq_left (by simp [hnfL, hwr])] at hunf1
    have hbf_step : baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L (f0.σL.toCPU r) d = false := by
      simp [baseStepOk, hrcur_ok, hrcur_sq, hrLim, ← hboolL, hwr]
    exact baseRun_tryC2_fail hLR hB2 hTryC2 hcL1 hcL2 (hbodyL.trans hunf1)
      (baseStepOk_false_imp_evalBase_false p w _ f0.L f0.R f0.targetA d (f0.σL.toCPU r) hdLt
        hbf_step)
  · have hwrf : fLim.auxBool = false := Bool.eq_false_iff.mpr hwr
    rw [ite_eq_right (by simp [hnfL, hwrf])] at hunf1
    have hok_step : baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L (f0.σL.toCPU r) d = true := by
      simp [baseStepOk, hrcur_ok, hrcur_sq, hrLim, ← hboolL, hwrf]
    refine hNext cLim hok_step hcL1 hcL2 ?_
    have heq_f := baseLocal_frame_with_eq hf0_eq hbdL
    have hlt' : (fLim.i + 1 < fLim.R - fLim.L) ↔ (d + 1 < f0.R - f0.L) := by
      rw [hiL, hbdL.eqL, hbdL.eqR]
    split_ifs with hlt
    · rw [ite_eq_left (hlt'.mpr hlt), heq_f, hiL, hqL, hbdL.eqSig] at hunf1
      exact hbodyL.trans hunf1
    · rw [ite_eq_right (hlt'.not.mpr hlt), heq_f, hiL, hbdL.eqTA, hbdL.eqSig] at hunf1
      exact hbodyL.trans hunf1

private lemma baseRun_loop_step {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f0 : HPVFrame}
    (hf0_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL)
    (hLR : f0.L < f0.R) (hRT : f0.R ≤ T_root) (htAw : f0.targetA < 2 ^ w)
    (hB2 : 2 ≤ f0.budget) (hBT : f0.budget ≤ hpvBudgetMax T_root)
    (hσnf : f0.σL.faulted = false) (hσv : f0.σL.ValidRegs r)
    (hσw : f0.σL.WordsLt w (programPCBound p)) (hσl : f0.σL.regs.length ≤ r)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f0.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hAncM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : ∀ c0 : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
      (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if f0.L + 2 ≤ f0.R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
        else EvalRet.fail)
    {d q0 : ℕ} (hdLt : d < f0.R - f0.L) (hq0 : q0 < 2 ^ w)
    (hPrev : ∀ j < d, baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L (f0.σL.toCPU r) j = true)
    (hNextLoop : d + 1 < f0.R - f0.L → ∀ q1 < 2 ^ w,
      (∀ j < d + 1, baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L (f0.σL.toCPU r) j = true) →
      ∀ c1 : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c1.1 →
        (match c1.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c1, l), (w, 2 ^ w)), (x, T_root)) =
          baseRun p f0 { f0 with
            subPhase := 0, i := d + 1, j := 0, auxCPU := f0.σL, auxBool := false,
            auxVal := 0, q := q1 } (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c1, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
            f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r))
    {cLim : HPVFrame × Option HPVRet}
    (hcL1 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) cLim.1)
    (hcL2 : match cLim.2 with | none => True | some r0 => RetBounded p w r0)
    {fLim : HPVFrame} (hbdL : BaseLocalBounded p w T_root f0 fLim)
    (hspL : fLim.subPhase = 0) (hiL : fLim.i = d) (hjL : fLim.j = d) (hqL : fLim.q = q0)
    (hrLim : (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L q0 (f0.σL.toCPU r) d).ok = true)
    (hcpuL : fLim.auxCPU.toCPU r = (runWithOracle p w
      (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L q0 (f0.σL.toCPU r) d).endCPU)
    (hbodyL : hpvBody p (((cLim, l), (w, 2 ^ w)), (x, T_root)) =
      baseRun p f0 fLim (w, 2 ^ w)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (cLim, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r) := by
  have hunf0 := baseRun_step_phase0 p f0 fLim (w, 2 ^ w) hspL (hbdL.eqL ▸ hbdL.eqR ▸ hLR)
    (hbdL.eqL ▸ hbdL.eqR ▸ (hiL ▸ hdLt)) (hjL.trans hiL.symm)
  have hnfL : fLim.auxCPU.faulted = false := (TMCPU.isFaulted_toCPU _).symm.trans
    (hcpuL.symm ▸ runWithOracle_not_faulted p w _ f0.L q0 _ d hrLim)
  rw [ite_eq_right (by simp [hnfL])] at hunf0
  have heq_f := baseLocal_frame_with_eq hf0_eq hbdL
  have cont (q1 : ℕ) (hq1 : q1 < 2 ^ w) (hok_step : baseStepOk p w (oracleHPV p w x
      (oracleEnv r (2 ^ w) l)) f0.L (f0.σL.toCPU r) d = true) (c1 : HPVFrame × Option HPVRet)
      (hc11 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c1.1)
      (hc12 : match c1.2 with | none => True | some r0 => RetBounded p w r0)
      (hnext : if d + 1 < f0.R - f0.L then hpvBody p (((c1, l), (w, 2 ^ w)), (x, T_root)) =
        baseRun p f0 { f0 with
          subPhase := 0, i := d + 1, j := 0, auxCPU := f0.σL,
          auxBool := false, auxVal := 0, q := q1 } (w, 2 ^ w)
      else hpvBody p (((c1, l), (w, 2 ^ w)), (x, T_root)) = baseRun p f0 { f0 with
        subPhase := 2, i := d, j := 0, auxCPU := f0.σL, auxBool := false, auxVal := 0,
        q := f0.targetA } (w, 2 ^ w)) := by
    have hall' : ∀ j < d + 1, baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L (f0.σL.toCPU r) j = true := fun j hj =>
      (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).elim (· ▸ hok_step) (hPrev j)
    split_ifs at hnext with hd1
    · exact hNextLoop hd1 q1 hq1 hall' c1 hc11 hc12 hnext
    · exact baseRun_phase2_calls hw hOra hlmem hf0_bd hf0_eq hLR hRT htAw hB2 hBT hσnf hσv hσw
        hσl hPot hAncM hTryC2 hdLt.le (allOk_eq_true_iff.mpr fun j hj => hall' j (by omega))
        hc11 hc12 hnext
  have hInd := runWithOracle_ok_endCPU_indep p w
    (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L q0 0 (f0.σL.toCPU r) d
  have hrLim0 : (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L 0 (f0.σL.toCPU r) d).ok = true := hInd.1 ▸ hrLim
  have hcpuL0 : fLim.auxCPU.toCPU r = (runWithOracle p w
      (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L 0 (f0.σL.toCPU r) d).endCPU :=
    hcpuL.trans hInd.2
  by_cases hsq : (stepQueryTM p fLim.auxCPU).isSome = true
  · rw [ite_eq_left hsq] at hunf0
    set aQ := (stepQueryTM p fLim.auxCPU).getD 0
    have hsq_eq : stepQueryTM p fLim.auxCPU = some aQ := by
      cases h : stepQueryTM p fLim.auxCPU with | none => simp [h] at hsq | some v => simp [aQ, h]
    have haQ_lt : aQ < 2 ^ w := stepQueryTM_wordsLt p hbdL.auxW hsq_eq
    exact baseRun_phase1_calls hw hOra hlmem hf0_bd hf0_eq hLR hRT htAw hB2 hBT hσnf hσv hσw
      hσl hPot hAncM hTryC2 hdLt haQ_lt hrLim0 (by rw [← hcpuL0, ← stepQueryTM_eq, hsq_eq])
      hcL1 hcL2 (hbodyL.trans (by rw [heq_f, hiL, hbdL.eqSig] at hunf0; exact hunf0))
      (fun c1 hok => cont aQ haQ_lt hok c1)
  · rw [ite_eq_right hsq] at hunf0
    have hsq_n : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L 0 (f0.σL.toCPU r) d).endCPU = none := by
      rw [← hcpuL0, ← stepQueryTM_eq]
      exact Option.eq_none_iff_forall_ne_some.mpr fun _ hv => hsq (by simp [hv])
    refine cont q0 hq0 (by simp [baseStepOk, hrLim0, hsq_n]) cLim hcL1 hcL2 ?_
    split_ifs with hd1
    · rw [ite_eq_left (by rw [hiL, hbdL.eqL, hbdL.eqR]; exact hd1),
        heq_f, hspL, hiL, hqL, hbdL.eqSig] at hunf0
      exact hbodyL.trans hunf0
    · rw [ite_eq_right (by rw [hiL, hbdL.eqL, hbdL.eqR]; exact hd1),
        heq_f, hiL, hbdL.eqTA, hbdL.eqSig] at hunf0
      exact hbodyL.trans hunf0

private lemma baseRun_loop_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f0 : HPVFrame}
    (hf0_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0)
    (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL)
    (hLR : f0.L < f0.R) (hRT : f0.R ≤ T_root) (htAw : f0.targetA < 2 ^ w)
    (hB2 : 2 ≤ f0.budget) (hBT : f0.budget ≤ hpvBudgetMax T_root)
    (hσnf : f0.σL.faulted = false) (hσv : f0.σL.ValidRegs r)
    (hσw : f0.σL.WordsLt w (programPCBound p)) (hσl : f0.σL.regs.length ≤ r)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f0.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hAncM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : ∀ c0 : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
      (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = tryC2Start f0 (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if f0.L + 2 ≤ f0.R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
        else EvalRet.fail) :
    ∀ rem d q0, f0.R - f0.L - d ≤ rem → d < f0.R - f0.L → q0 < 2 ^ w →
      (∀ j < d, baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L (f0.σL.toCPU r) j = true) →
      ∀ c0 : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
        (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          baseRun p f0 { f0 with
            subPhase := 0, i := d, j := 0, auxCPU := f0.σL, auxBool := false,
            auxVal := 0, q := q0 } (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
            f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
  | 0, d, _, hrem, hdLt, _, _, _, _, _, _ => by omega
  | rem + 1, d, q0, hrem, hdLt, hq0, hPrev, c0, hc01, hc02, hbody => by
    have hbd0 : BaseLocalBounded p w T_root f0 ({ f0 with
        subPhase := 0, i := d, j := 0, auxCPU := f0.σL, auxBool := false,
        auxVal := 0, q := q0 } : HPVFrame) :=
      ⟨hf0_eq, by rw [hf0_eq, evalFrame_eq], rfl, rfl, rfl, rfl, rfl, hLR, hRT, htAw, hB2, hBT,
        hσv, hσw, hσl, by rw [hf0_eq, evalFrame_eq], by rw [hf0_eq, evalFrame_eq],
        by rw [hf0_eq, evalFrame_eq], Nat.zero_le _, hdLt.le, fun _ => hdLt,
        Nat.zero_le _, hq0, hσv, hσw, hσl, Nat.two_pow_pos w⟩
    have hnf_cpu : (f0.σL.toCPU r).isFaulted = false := (TMCPU.isFaulted_toCPU f0.σL).trans hσnf
    refine baseRun_runWithOracle_calls hw hOra hlmem hf0_bd hPot hAncM hTryC2 d _ c0 hbd0
      (by simp) q0 rfl (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
      (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu]) hc01 hc02 hbody
      (fun hcf => baseStepOk_false_imp_evalBase_false p w _ f0.L f0.R f0.targetA d (f0.σL.toCPU r)
        hdLt (by
          have hInd := (runWithOracle_ok_endCPU_indep p w
            (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L q0 0 (f0.σL.toCPU r) d).1
          dsimp only at hcf
          rw [ite_eq_right (by decide), hInd] at hcf
          simp [baseStepOk, hcf]))
      fun cLim hcL1 hcL2 fLim hbdL hspL hiL hjL hqL hrLim hcpuL _ _ hbodyL =>
      baseRun_loop_step hw hOra hlmem hf0_bd hf0_eq hLR hRT htAw hB2 hBT hσnf hσv hσw hσl
        hPot hAncM hTryC2 hdLt hq0 hPrev
        (fun hd1 q1 hq1 hall' c1 hc11 hc12 hnext =>
          baseRun_loop_calls hw hOra hlmem hf0_bd hf0_eq hLR hRT htAw hB2 hBT hσnf hσv hσw
            hσl hPot hAncM hTryC2 rem (d + 1) q1 (by omega) hd1 hq1 hall' c1 hc11 hc12 hnext)
        hcL1 hcL2 hbdL hspL hiL hjL hqL hrLim hcpuL hbodyL

private lemma baseBody_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget : ℕ} {σL : TMCPU}
    (hL : L ≤ T_root) (hR : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hAncM : 2 ≤ budget → 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : L < R → 2 ≤ budget → ∀ c0 : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
      (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
        tryC2Start (evalFrame L R targetA budget σL) (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r = if L + 2 ≤ R then
          let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)
          if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)
        else EvalRet.fail) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((evalFrame L R targetA budget σL, none), (w, 2 ^ w))
        (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      res.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r := by
  set f0 := evalFrame L R targetA budget σL
  have hf0_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f0 :=
    frameBounded_evalFrame hL hR htAw hBT hσv hσw hσl
  have hPot' : cost encHPVFrame l ≤ nRootCap p w T_root := by omega
  have hfail_bd : RetBounded p w HPVRet.fail := ⟨Nat.two_pow_pos w, Or.inr (fun h => nomatch h),
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, Nat.zero_le _⟩
  by_cases hRL : R ≤ L
  · by_cases hflt : σL.faulted = true
    · refine ⟨HPVRet.fail, .ret (by simp [hpvBody_eq, baseBody, f0, evalFrame_eq, hRL, hflt])
        (frameCost_cap hw hf0_bd) (ret_enc_le_of_opt hw trivial) (prod_state_le hw) (by omega),
        ?_, hfail_bd, fun h => nomatch h⟩
      simp [evalHPV_eq, HPVRet.fail, HPVRet.toEval, hRL, hflt, TMCPU.toCPU,
        EvalRet.fail, CPUState.isFaulted]
    · refine ⟨⟨true, false, 0, σL⟩,
        .ret (by simp [hpvBody_eq, baseBody, f0, evalFrame_eq, hRL, Bool.eq_false_iff.mpr hflt])
          (frameCost_cap hw hf0_bd) (ret_enc_le_of_opt hw trivial) (prod_state_le hw) (by omega),
        ?_, ⟨Nat.two_pow_pos w, Or.inr hσv, hσw, hσl⟩, hσv⟩
      simp [evalHPV_eq, HPVRet.toEval, hRL,
        (TMCPU.isFaulted_toCPU σL).trans (Bool.eq_false_iff.mpr hflt)]
  · have hLR : L < R := Nat.lt_of_not_le hRL
    by_cases hB2 : budget < 2
    · refine ⟨HPVRet.fail, .ret (by simp [hpvBody_eq, baseBody, f0, evalFrame_eq, hRL, hB2])
        (frameCost_cap hw hf0_bd) (ret_enc_le_of_opt hw trivial) (prod_state_le hw) (by omega),
        ?_, hfail_bd, fun h => nomatch h⟩
      simp [evalHPV_eq, HPVRet.fail, HPVRet.toEval, hRL, hB2, TMCPU.toCPU, EvalRet.fail]
    · have hB2' : 2 ≤ budget := Nat.le_of_not_lt hB2
      have ⟨hf0L, hf0R, hf0TA, hf0B, hf0S⟩ : f0.L = L ∧ f0.R = R ∧ f0.targetA = targetA ∧
          f0.budget = budget ∧ f0.σL = σL := by simp [f0, evalFrame_eq]
      by_cases hflt : σL.faulted = true
      · have hfail0 : (evalBase p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            L R targetA (σL.toCPU r)).ok = false :=
          baseStepOk_false_imp_evalBase_false p w _ L R targetA 0 (σL.toCPU r) (by omega) (by
            simp [baseStepOk, runWithOracle, (TMCPU.isFaulted_toCPU σL).trans hflt, EvalRet.fail])
        have hunf0 := baseRun_step_phase0 p f0
          { f0 with
            subPhase := 0, i := 0, j := 0, auxCPU := σL, auxBool := false, auxVal := 0, q := 0 }
          (w, 2 ^ w) rfl (hf0L ▸ hf0R ▸ hLR) (by dsimp only; omega) rfl
        rw [ite_eq_left hflt] at hunf0
        obtain ⟨res, hrc, hrbd, hvr, hreq⟩ := baseRun_tryC2_fail (c0 := (f0, none))
          (hf0L ▸ hf0R ▸ hLR) (hf0B ▸ hB2') (fun c' hc1 hc2 hb => by
            simpa only [hf0L, hf0R, hf0TA, hf0B, hf0S] using hTryC2 hLR hB2' c' hc1 hc2 hb)
          hf0_bd trivial (by simpa [hpvBody_eq, baseBody, f0, evalFrame_eq, hRL, hB2] using hunf0)
          (hf0L ▸ hf0R ▸ hf0TA ▸ hf0S ▸ hfail0)
        exact ⟨res, hrc, by simpa only [hf0L, hf0R, hf0TA, hf0B, hf0S] using hreq, hrbd, hvr⟩
      · obtain ⟨res, hrc, hrbd, hvr, hreq⟩ := baseRun_loop_calls hw hOra hlmem hf0_bd
          (by simp only [f0, hf0L, hf0R, hf0TA, hf0B, hf0S])
          (hf0L ▸ hf0R ▸ hLR) (hf0R ▸ hR) (hf0TA ▸ htAw) (hf0B ▸ hB2') (hf0B ▸ hBT)
          (hf0S ▸ Bool.eq_false_iff.mpr hflt) (hf0S ▸ hσv) (hf0S ▸ hσw) (hf0S ▸ hσl)
          (hf0B ▸ hPot) (hAncM hB2') (fun c' hc1 hc2 hb => by
            simpa only [hf0L, hf0R, hf0TA, hf0B, hf0S] using hTryC2 hLR hB2' c' hc1 hc2 hb)
          (R - L) 0 0 (by rw [hf0L, hf0R]; omega) (by rw [hf0L, hf0R]; omega)
          (Nat.two_pow_pos w) (by rw [hf0L, hf0S]; exact fun _ h => by omega) (f0, none)
          hf0_bd trivial (by simp [hpvBody_eq, baseBody, f0, evalFrame_eq, hRL, hB2])
        exact ⟨res, hrc, by simpa only [hf0L, hf0R, hf0TA, hf0B, hf0S] using hreq, hrbd, hvr⟩

/-! ### Recursive search simulation (`firstOkFrom`, `combineRet`, `stepMidSplit`, `tryC2`, `tryC1`)
-/

private def firstOkFrom {r : ℕ} (n : ℕ) (f : ℕ → EvalRet r) (i : ℕ) : EvalRet r :=
  if i < n then if (f i).ok then f i else firstOkFrom n f (i + 1) else EvalRet.fail
termination_by n - i

private lemma firstOk_eq_of_prefix {r n k : ℕ} {f : ℕ → EvalRet r} (hk : k < n)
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

private lemma firstOk_eq_fail_of_forall {r n : ℕ} {f : ℕ → EvalRet r}
    (hf_fail : ∀ j < n, (f j).ok = false → f j = EvalRet.fail)
    (hf : ∀ j < n, (f j).ok = false) : firstOk n f = EvalRet.fail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 := ih (fun j hj => hf_fail j (by omega)) (fun j hj => hf j (by omega))
    simp [firstOk, h0, hf_fail n (Nat.lt_succ_self n) (hf n (Nat.lt_succ_self n)), EvalRet.fail]

private lemma firstOk_fail_eq {r n : ℕ} {f : ℕ → EvalRet r}
    (hf_fail : ∀ j < n, (f j).ok = false → f j = EvalRet.fail)
    (h : (firstOk n f).ok = false) : firstOk n f = EvalRet.fail :=
  firstOk_eq_fail_of_forall hf_fail fun j hj => by
    by_contra hne
    have hok := firstOk_ok_of_mem hj (Bool.eq_true_of_not_eq_false hne)
    rw [h] at hok
    cases hok

private lemma firstOk_eq_firstOkFrom {r n : ℕ} {f : ℕ → EvalRet r}
    (hf_fail : ∀ j < n, (f j).ok = false → f j = EvalRet.fail) :
    ∀ k ≤ n, (∀ j < k, (f j).ok = false) → firstOk n f = firstOkFrom n f k := by
  suffices h : ∀ m k, n - k ≤ m → k ≤ n → (∀ j < k, (f j).ok = false) →
      firstOk n f = firstOkFrom n f k from fun k hk hp => h (n - k) k le_rfl hk hp
  intro m
  induction m with
  | zero =>
    intro k hmk hk hpref
    obtain rfl : k = n := by omega
    rw [firstOkFrom, ite_eq_right (lt_irrefl _)]
    exact firstOk_eq_fail_of_forall hf_fail hpref
  | succ m ih =>
    intro k hmk hk hpref
    by_cases hkn : k < n
    · rw [firstOkFrom, ite_eq_left hkn]
      by_cases hok : (f k).ok = true
      · rw [ite_eq_left hok]
        exact firstOk_eq_of_prefix hkn hpref hok
      · have hfk : (f k).ok = false := Bool.eq_false_iff.mpr hok
        rw [ite_eq_right hok]
        exact ih (k + 1) (by omega) hkn fun j hj =>
          (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).elim (· ▸ hfk) (hpref j)
    · obtain rfl : k = n := by omega
      rw [firstOkFrom, ite_eq_right (lt_irrefl _)]
      exact firstOk_eq_fail_of_forall hf_fail hpref

private lemma firstOkFrom_eq_of_prefix {r n : ℕ} {f : ℕ → EvalRet r} {i k : ℕ}
    (hkn : k ≤ n) (hik : i ≤ k) (hpref : ∀ t < k, (f t).ok = false) :
    firstOkFrom n f i = firstOkFrom n f k := by
  suffices h : ∀ d i, k - i ≤ d → i ≤ k → firstOkFrom n f i = firstOkFrom n f k from
    h (k - i) i le_rfl hik
  intro d
  induction d with
  | zero =>
    intro i h1 h2
    obtain rfl : i = k := by omega
    rfl
  | succ d ih =>
    intro i h1 h2
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · rfl
    · have hf : (f i).ok = false := hpref i hlt
      rw [firstOkFrom, ite_eq_left (by omega), ite_eq_right (by simp [hf])]
      exact ih (i + 1) (by omega) hlt

private lemma firstOk_eq_of_first_win {r n : ℕ} {f : ℕ → EvalRet r}
    (hf_fail : ∀ j < n, (f j).ok = false → f j = EvalRet.fail) {k : ℕ} (hk : k < n)
    (hpref : ∀ j < k, (f j).ok = false) (hok : (f k).ok = true) :
    firstOk n f = f k := by
  rw [firstOk_eq_firstOkFrom hf_fail 0 (Nat.zero_le _) (fun _ hj => by omega),
    firstOkFrom_eq_of_prefix hk.le (Nat.zero_le k) hpref, firstOkFrom,
    ite_eq_left hk, ite_eq_left hok]

private lemma combineRet_ok_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f : HPVFrame} {c0 : HPVFrame × Option HPVRet} {r2 : HPVRet} {ev2 : EvalRet r}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {rtPhase Bchild : ℕ}
    (hBM : 2 * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hr2_ok : r2.ok = true) (hr2_bd : RetBounded p w r2) (hr2_vr : r2.endCPU.ValidRegs r)
    (hr2_eq : r2.toEval r = ev2) (hf_k3 : f.kind ≠ 3)
    (hf_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hf_tMid : f.L + f.j ≤ T_root) (hBLt : Bchild < f.budget) (hBMax : Bchild ≤ hpvBudgetMax T_root)
    (hsav_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
      { f with layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU })
    (hsav_cost : (encHPVFrame { f with
        layerActive := false, subPhase := rtPhase,
        auxCPU := r2.endCPU }).length + 1 + stepSlope p w T_root * Bchild ≤
      stepSlope p w T_root * f.budget)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      combineRet f (w, 2 ^ w) onFail rtPhase Bchild r2)
    (hResume : ∀ rt : HPVRet, RetBounded p w rt →
      hpvBody p (((({ f with layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU },
        some rt), l), (w, 2 ^ w)), (x, T_root)) =
      (.inr ⟨true, rt.wrote, rt.val, r2.endCPU⟩, (w, 2 ^ w))) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = combineSplit (evalHPV p w x) (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
        f.targetA Bchild (f.σL.toCPU r) f.mw ev2 := by
  rcases hf_bd with ⟨hfk, hfL, _, hfTA, _, hfSigV, hfSigW, hfSigL, _, _, _, _, _, _, _, _, hfMW, _⟩
  have hev2_ok : ev2.ok = true := by
    rw [← hr2_eq]
    exact hr2_ok
  have hev2_wr : ev2.wrote = r2.wrote := (congrArg EvalRet.wrote hr2_eq).symm
  have hev2_cpu : ev2.endCPU = r2.endCPU.toCPU r := (congrArg EvalRet.endCPU hr2_eq).symm
  by_cases hr2w : r2.wrote = true
  · refine ⟨r2, hpvCalls_ret hw (by omega) (by rw [hbody]; simp [combineRet, hr2_ok, hr2w])
      hc01 hc02, hr2_bd, hr2_vr, ?_⟩
    rw [hr2_eq]
    simp [combineSplit, hev2_ok, hev2_wr, hr2w]
  · have hr2wf : r2.wrote = false := Bool.eq_false_iff.mpr hr2w
    by_cases hmw : (f.mw.hasWrite && decide (f.targetA = f.mw.addr)) = true
    · refine ⟨⟨true, true, f.mw.val, r2.endCPU⟩,
        hpvCalls_ret hw (by omega) (by rw [hbody]; simp [combineRet, hr2_ok, hr2wf, hmw]) hc01 hc02,
        ⟨hfMW.2, hr2_bd.2.1, hr2_bd.2.2.1, hr2_bd.2.2.2⟩, hr2_vr, ?_⟩
      simp [HPVRet.toEval, combineSplit, hev2_ok, hev2_wr, hr2wf, hmw, hev2_cpu]
    · set saved' := { f with layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU }
      have henv' : oracleEnv r (2 ^ w) (saved' :: l) = oracleEnv r (2 ^ w) l := by
        refine oracleEnv_cons_nonLayer r (2 ^ w) ?_ (by simp [HPVFrame.toLayer?, saved']) l
        simp only [saved']
        omega
      change (encHPVFrame saved').length + 1 + stepSlope p w T_root * Bchild ≤
        stepSlope p w T_root * f.budget at hsav_cost
      rw [Nat.mul_add] at hPot
      obtain ⟨rt, hrt_calls, hrt_eq, hrt_bd, _⟩ :=
        hEval (2 * (Bchild + ancFree (oracleEnv r (2 ^ w) l)))
        (by omega) (saved' :: l) f.L (f.L + f.j) f.targetA Bchild f.σL (by rw [henv'])
        hfL hf_tMid hfTA hBMax (hfSigV hf_k3) hfSigW hfSigL
        (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav_bd) (hlmem g'))
        (by
          rw [henv', cost_cons, Nat.mul_add]
          omega)
      refine ⟨⟨true, rt.wrote, rt.val, r2.endCPU⟩,
        hpvCalls_call hw (by omega)
          (by rw [hbody]; simp [combineRet, hr2_ok, hr2wf, hmw]; rfl)
          hc01 hc02 hrt_calls (hpvCalls_ret hw (by omega) (hResume rt hrt_bd) hsav_bd hrt_bd)
          le_rfl,
        ⟨hrt_bd.1, hr2_bd.2.1, hr2_bd.2.2.1, hr2_bd.2.2.2⟩, hr2_vr, ?_⟩
      have hrt_w : rt.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
          f.targetA Bchild (f.σL.toCPU r)).wrote := by
        rw [← henv']
        exact congrArg EvalRet.wrote hrt_eq
      have hrt_v : rt.val = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
          f.targetA Bchild (f.σL.toCPU r)).val := by
        rw [← henv']
        exact congrArg EvalRet.val hrt_eq
      simp [HPVRet.toEval, combineSplit, hev2_ok, hev2_wr, hr2wf, hmw, hrt_w, hrt_v, hev2_cpu]

private lemma stepSlope_nonC1_cost {B : Basis} {r w T_root budget Bchild d : ℕ}
    {p : Program B r} (hw : 0 < w) {f : HPVFrame}
    (hf : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hnc1 : f.kind ≠ 2 ∨ f.subPhase < 3) (hB : Bchild + d ≤ budget) (hd : 1 ≤ d) :
    (encHPVFrame f).length + d + stepSlope p w T_root * Bchild ≤
      stepSlope p w T_root * budget := by
  have hl := nonC1_frame_len_le hw hf fun ⟨hk, h3⟩ => hnc1.elim (· hk) (not_le_of_gt · h3)
  have h1 : frameBaseConst p * unitU w T_root ≤ stepSlope p w T_root := by
    unfold stepSlope
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.mul_le_mul_left (stepSlope p w T_root) hB
  rw [Nat.mul_add] at h2
  have hs1 : 1 ≤ stepSlope p w T_root := by
    have hu : 1 ≤ unitU w T_root := Nat.le_add_left 1 _
    exact (Nat.le_add_left 1 _).trans
      ((Nat.le_mul_of_pos_right _ hu).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  have hd_sub : stepSlope p w T_root * d =
      stepSlope p w T_root + stepSlope p w T_root * (d - 1) := by
    conv_lhs => rw [show d = 1 + (d - 1) by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hd_ge : d - 1 ≤ stepSlope p w T_root * (d - 1) := Nat.le_mul_of_pos_left _ hs1
  omega

private lemma stepMidSplit_adv_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root : ℕ}
    {l : List HPVFrame}
    {f : HPVFrame} {c0 : HPVFrame × Option HPVRet} {cpuM : TMCPU} {lv : ℕ}
    {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hcv : cpuM.ValidRegs r) (hcw : cpuM.WordsLt w (programPCBound p)) (hcl : cpuM.regs.length ≤ r)
    (hlv : lv < 2 ^ w)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      let adv := stepAdvanceTMMin p ((w, 2 ^ w), cpuM, lv)
      if adv.1.faulted then onFail f (w, 2 ^ w) else onOk f adv.1 adv.2)
    (hFail : (stepAdvance p w (cpuM.toCPU r) lv).1.isFaulted = true →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = onFail f (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hOk : ∀ σM1 : TMCPU, ∀ mw : WriteInfo,
      σM1.ValidRegs r → σM1.WordsLt w (programPCBound p) → σM1.regs.length ≤ r → mw.WordsLt w →
      (σM1.toCPU r, mw) = stepAdvance p w (cpuM.toCPU r) lv →
      σM1.faulted = false →
      hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) = onOk f σM1 mw →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
          (res, (w, 2 ^ w)) ∧ P res := by
  have hEq := stepAdvanceTMMin_eq p (w := w) (lv := lv) hcv
  have hWl := stepAdvanceTMMin_wordsLt (p := p) (lv := lv) hcw hlv
  dsimp only at hEq hWl hbody
  by_cases hflt : (stepAdvanceTMMin p ((w, 2 ^ w), cpuM, lv)).1.faulted = true
  · rw [ite_eq_left hflt] at hbody
    have hfs : (stepAdvance p w (cpuM.toCPU r) lv).1.isFaulted = true := by
      rw [← hEq.1, TMCPU.isFaulted_toCPU, hflt]
    exact hFail hfs hbody
  · have hnf : (stepAdvanceTMMin p ((w, 2 ^ w), cpuM, lv)).1.faulted = false :=
      Bool.eq_false_iff.mpr hflt
    rw [ite_eq_right hflt] at hbody
    exact hOk _ _ hEq.2.2 hWl.1 (hWl.2.2.trans hcl) hWl.2.1 (Prod.ext hEq.1 hEq.2.1) hnf hbody

private lemma stepMidSplit_sav_bounded {B : Basis} {r : ℕ} {p : Program B r}
    {w T_root aM sp : ℕ} {f : HPVFrame} {auxCPU : TMCPU}
    (hf_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hf_c0 : f.code = 0) (hsp : sp ≤ 7)
    (hauxv : auxCPU.ValidRegs r) (hauxw : auxCPU.WordsLt w (programPCBound p))
    (hauxl : auxCPU.regs.length ≤ r) (haM : aM < 2 ^ w) :
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
      { f with layerActive := false, subPhase := sp, auxCPU := auxCPU, auxVal := aM } := by
  rcases hf_bd with ⟨hk, hL, hR, htA, hB, hsv, hsw, hsl, _, hi, hj, _, hq, _, _, _,
    hmw, _, hc1, hc2⟩
  exact ⟨hk, hL, hR, htA, hB, hsv, hsw, hsl, hsp, hi, hj, by simp [hf_c0], hq, Or.inr hauxv,
    hauxw, hauxl, hmw, haM, hc1, hc2⟩

private lemma stepMidSplit_ret_adv_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root Bleft aM : ℕ} {l : List HPVFrame} {f sav : HPVFrame}
    {r1 rret : HPVRet} {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hr1_vr : r1.endCPU.ValidRegs r) (hr1_bd : RetBounded p w r1)
    (hrret_bd : RetBounded p w rret)
    (haM_lt : aM < 2 ^ w) (haM_eq : stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l)
      f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU = some aM)
    (hrm_val :
      (let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) aM Bleft (f.σL.toCPU r)
       if rm'.wrote then rm'.val else
         oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM) = rret.val)
    (hk : sav.kind = f.kind) (hL : sav.L = f.L) (hR : sav.R = f.R)
    (hT : sav.targetA = f.targetA) (hB : sav.budget = f.budget) (hS : sav.σL = f.σL)
    (hI : sav.i = f.i) (hJ : sav.j = f.j) (hAB : sav.auxBool = f.auxBool)
    (hCode : sav.code = f.code) (hQ : sav.q = f.q) (hav : sav.auxVal = aM)
    (hauv : sav.auxCPU = r1.endCPU) (hmww : sav.mw.WordsLt w)
    (hsav_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav)
    (hSub : hpvBody p ((((sav, some rret), l), (w, 2 ^ w)), (x, T_root)) =
      let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rret.val)
      if adv.1.faulted then onFail sav (w, 2 ^ w) else onOk sav adv.1 adv.2)
    (hsm_base : ∀ lv, lv = (match stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L
        (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU with
        | some aM' =>
          let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
            f.L (f.L + f.j) aM' Bleft (f.σL.toCPU r)
          if rm'.wrote then rm'.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM'
        | none => 0) →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) =
      let (σM, mw) := stepAdvance p w (r1.endCPU.toCPU r) lv
      if σM.isFaulted then none else some (σM, mw))
    (hFail : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = none →
      ∀ f' : HPVFrame, ∀ c' : HPVFrame × Option HPVRet,
        f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
        f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
        f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
        (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
        f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onFail f' (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hOk : ∀ f' : HPVFrame, ∀ σM1 : TMCPU, ∀ mw : WriteInfo,
      f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
      f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
      f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
      (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
      f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
      σM1.ValidRegs r → σM1.WordsLt w (programPCBound p) → σM1.regs.length ≤ r → mw.WordsLt w →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = some (σM1.toCPU r, mw) →
      ∀ c' : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onOk f' σM1 mw →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((sav, some rret), (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
          (res, (w, 2 ^ w)) ∧ P res := by
  have hlv : rret.val = match stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L
      (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU with
      | some aM' =>
        let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
          f.L (f.L + f.j) aM' Bleft (f.σL.toCPU r)
        if rm'.wrote then rm'.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM'
      | none => 0 := by
    rw [haM_eq]
    exact hrm_val.symm
  exact stepMidSplit_adv_calls hr1_vr hr1_bd.2.2.1 hr1_bd.2.2.2 hrret_bd.1 hSub
    (fun hf hfb => hFail ((hsm_base rret.val hlv).trans (by simp [hf])) sav _
      hk hL hR hT hB hS hI hJ hAB hCode hQ (hav ▸ haM_lt) (Or.inr (hauv ▸ hr1_vr))
      (hauv ▸ hr1_bd.2.2.1) (hauv ▸ hr1_bd.2.2.2) hmww hsav_bd hrret_bd hfb)
    (fun σM1 mw h1 h2 h3 h4 h5 hnf hob => hOk sav σM1 mw
      hk hL hR hT hB hS hI hJ hAB hCode hQ (hav ▸ haM_lt) (Or.inr (hauv ▸ hr1_vr))
      (hauv ▸ hr1_bd.2.2.1) (hauv ▸ hr1_bd.2.2.2) hmww h1 h2 h3 h4
      ((hsm_base rret.val hlv).trans (by rw [← h5]; simp [TMCPU.isFaulted_toCPU, hnf]))
      _ hsav_bd hrret_bd hob)

private lemma stepMidSplit_sq_false_rm {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M Bleft aM : ℕ} (hw : 0 < w)
    (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f : HPVFrame} {r1 rm : HPVRet} {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hBM : 2 * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hB4 : 4 ≤ f.budget) (haM_lt : aM < 2 ^ w)
    (hr1_bd : RetBounded p w r1) (hr1_vr : r1.endCPU.ValidRegs r)
    (hrm_bd : RetBounded p w rm) (hrmwf : rm.wrote = false)
    (hrm_w : rm.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) l)
      f.L (f.L + f.j) aM Bleft (f.σL.toCPU r)).wrote)
    (haM_eq : stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l)
      f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU = some aM)
    (hf_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hf_tMid : f.L + f.j ≤ T_root) (hf_k3 : f.kind ≠ 3)
    (hf_nc1 : ¬ (f.kind = 2 ∧ 3 ≤ 2)) (hf_c0 : f.code = 0)
    (hsm_base : ∀ lv, lv = (match stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
        0 Bleft (f.σL.toCPU r)).endCPU with
        | some aM' =>
          let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
            f.L (f.L + f.j) aM' Bleft (f.σL.toCPU r)
          if rm'.wrote then rm'.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM'
        | none => 0) →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) =
      let (σM, mw) := stepAdvance p w (r1.endCPU.toCPU r) lv
      if σM.isFaulted then none else some (σM, mw))
    (hSub2 : ∀ rora : HPVRet, RetBounded p w rora →
      let sav2 := { f with layerActive := false, subPhase := 2, auxCPU := r1.endCPU, auxVal := aM }
      hpvBody p ((((sav2, some rora), l), (w, 2 ^ w)), (x, T_root)) =
        let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rora.val)
        if adv.1.faulted then onFail sav2 (w, 2 ^ w) else onOk sav2 adv.1 adv.2)
    (hFail : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = none →
      ∀ f' : HPVFrame, ∀ c' : HPVFrame × Option HPVRet,
        f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
        f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
        f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
        (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
        f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onFail f' (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hOk : ∀ f' : HPVFrame, ∀ σM1 : TMCPU, ∀ mw : WriteInfo,
      f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
      f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
      f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
      (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
      f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
      σM1.ValidRegs r → σM1.WordsLt w (programPCBound p) → σM1.regs.length ≤ r → mw.WordsLt w →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = some (σM1.toCPU r, mw) →
      ∀ c' : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onOk f' σM1 mw →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    let sav1 := { f with layerActive := false, subPhase := 1, auxCPU := r1.endCPU, auxVal := aM }
    let sav2 := { sav1 with layerActive := false, subPhase := 2 }
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav1 →
    hpvBody p ((((sav1, some rm), l), (w, 2 ^ w)), (x, T_root)) =
      (.inl (sav2, oracleFrame (f.L + f.j) aM 0), (w, 2 ^ w)) →
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((sav1, some rm), (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
          (res, (w, 2 ^ w)) ∧ P res := by
  intro sav1 sav2 hsav1_bd hsub1
  have hsav2_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav2 :=
    stepMidSplit_sav_bounded hsav1_bd hf_c0 (by decide) hr1_vr hr1_bd.2.2.1 hr1_bd.2.2.2 haM_lt
  have hsav2_len : (encHPVFrame sav2).length + 1 ≤ frameBaseConst p * unitU w T_root :=
    nonC1_frame_len_le hw hsav2_bd hf_nc1
  have hsav2_env : oracleEnv r (2 ^ w) (sav2 :: l) = oracleEnv r (2 ^ w) l :=
    oracleEnv_cons_nonLayer r (2 ^ w) (by dsimp only [sav2, sav1]; exact hf_k3)
      (by simp [HPVFrame.toLayer?, sav2]) l
  have hslope4 : 2 * (frameBaseConst p * unitU w T_root) ≤ stepSlope p w T_root * f.budget := by
    have h1 : frameBaseConst p * unitU w T_root ≤ stepSlope p w T_root := by
      unfold stepSlope
      exact Nat.mul_le_mul_right _ (by omega)
    calc 2 * (frameBaseConst p * unitU w T_root) ≤ 2 * stepSlope p w T_root :=
        Nat.mul_le_mul_left _ h1
      _ = stepSlope p w T_root * 2 := Nat.mul_comm _ _
      _ ≤ stepSlope p w T_root * f.budget := Nat.mul_le_mul_left _ (by omega)
  have hPot' := hPot; rw [Nat.mul_add] at hPot'
  obtain ⟨rora, hora_calls, hora_eq, hora_bd⟩ := hOra (sav2 :: l) 0 (f.L + f.j) aM
    (oracleFrame (f.L + f.j) aM 0) none (by rw [List.drop_zero, hsav2_env]; omega) (Nat.zero_le _)
    hf_tMid haM_lt (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav2_bd) (hlmem g'))
    (frameBounded_oracleFrame hf_tMid haM_lt (Nat.zero_le _)) trivial
    (by rw [List.drop_zero, hsav2_env, cost_cons]; omega)
    (by rw [hpvBody_oracle p _ _ _ _ _ rfl]; rfl)
  have hora_val : rora.val = oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM := by
    simpa [HPVRet.toEval, hsav2_env] using congrArg EvalRet.val hora_eq
  rcases hf_bd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfMW, _⟩
  obtain ⟨res, hrc, hp⟩ := stepMidSplit_ret_adv_calls (f := f) (sav := sav2)
    hr1_vr hr1_bd hora_bd haM_lt haM_eq
    (by dsimp only; rw [← hrm_w, hrmwf, ite_eq_right (by decide), hora_val])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hfMW hsav2_bd
    (hSub2 rora hora_bd) hsm_base hFail hOk
  exact ⟨res, .call hsub1 (frameCost_cap hw hsav1_bd) (ret_enc_le_of_opt hw hrm_bd)
    (prod_state_le hw) (by omega) hora_calls hrc (by rw [cost_cons]; omega) le_rfl, hp⟩

private lemma stepMidSplit_sq_some_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M Bleft : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f : HPVFrame} {c0 : HPVFrame × Option HPVRet} {r1 : HPVRet} {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hBM : 2 * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hB4 : 4 ≤ f.budget) (hBLt : Bleft < f.budget) (hBMax : Bleft ≤ hpvBudgetMax T_root)
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hr1_bd : RetBounded p w r1) (hr1_vr : r1.endCPU.ValidRegs r)
    (hf_k3 : f.kind ≠ 3)
    (hf_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hf_tMid : f.L + f.j ≤ T_root) (hf_nc1 : ¬ (f.kind = 2 ∧ 3 ≤ 1) ∧ ¬ (f.kind = 2 ∧ 3 ≤ 2))
    (hf_c0 : f.code = 0)
    (hsq_eq : stepQueryTM p r1.endCPU = stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l)
        f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU)
    (hsq : (stepQueryTM p r1.endCPU).isSome = true)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      (.inl ({ f with
          layerActive := false, subPhase := 1, auxCPU := r1.endCPU,
          auxVal := (stepQueryTM p r1.endCPU).getD 0 },
        evalFrame f.L (f.L + f.j) ((stepQueryTM p r1.endCPU).getD 0) Bleft f.σL), (w, 2 ^ w)))
    (hsm_base : ∀ lv, lv = (match stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
        0 Bleft (f.σL.toCPU r)).endCPU with
        | some aM' =>
          let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
            f.L (f.L + f.j) aM' Bleft (f.σL.toCPU r)
          if rm'.wrote then rm'.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM'
        | none => 0) →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) =
      let (σM, mw) := stepAdvance p w (r1.endCPU.toCPU r) lv
      if σM.isFaulted then none else some (σM, mw))
    (hSub1 : ∀ aM : ℕ, ∀ rm : HPVRet, aM < 2 ^ w → RetBounded p w rm →
      let sav1 := { f with layerActive := false, subPhase := 1, auxCPU := r1.endCPU, auxVal := aM }
      hpvBody p ((((sav1, some rm), l), (w, 2 ^ w)), (x, T_root)) =
        if rm.wrote then
          let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rm.val)
          if adv.1.faulted then onFail sav1 (w, 2 ^ w) else onOk sav1 adv.1 adv.2
        else (.inl ({ sav1 with layerActive := false, subPhase := 2 },
          oracleFrame (f.L + f.j) aM 0), (w, 2 ^ w)))
    (hSub2 : ∀ aM : ℕ, ∀ rora : HPVRet, aM < 2 ^ w → RetBounded p w rora →
      let sav2 := { f with layerActive := false, subPhase := 2, auxCPU := r1.endCPU, auxVal := aM }
      hpvBody p ((((sav2, some rora), l), (w, 2 ^ w)), (x, T_root)) =
        let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rora.val)
        if adv.1.faulted then onFail sav2 (w, 2 ^ w) else onOk sav2 adv.1 adv.2)
    (hFail : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = none →
      ∀ f' : HPVFrame, ∀ c' : HPVFrame × Option HPVRet,
        f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
        f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
        f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
        (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
        f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onFail f' (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hOk : ∀ f' : HPVFrame, ∀ σM1 : TMCPU, ∀ mw : WriteInfo,
      f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
      f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
      f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
      (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
      f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
      σM1.ValidRegs r → σM1.WordsLt w (programPCBound p) → σM1.regs.length ≤ r → mw.WordsLt w →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = some (σM1.toCPU r, mw) →
      ∀ c' : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onOk f' σM1 mw →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
          (res, (w, 2 ^ w)) ∧ P res := by
  obtain ⟨_, hfLR, _, _, _, hfσv, hfσw, hfσl, _, _, _, _, _, _, _, _, hfmww, _⟩ := id hf_bd
  set aM := (stepQueryTM p r1.endCPU).getD 0
  have hsq_eq' : stepQueryTM p r1.endCPU = some aM := by
    cases h : stepQueryTM p r1.endCPU with | none => simp [h] at hsq | some v => simp [aM, h]
  have haM_eq : stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) 0 Bleft
      (f.σL.toCPU r)).endCPU = some aM := hsq_eq ▸ hsq_eq'
  have haM_lt : aM < 2 ^ w := stepQueryTM_wordsLt p hr1_bd.2.2.1 hsq_eq'
  set sav1 := { f with layerActive := false, subPhase := 1, auxCPU := r1.endCPU, auxVal := aM }
  have hsav1_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav1 :=
    stepMidSplit_sav_bounded hf_bd hf_c0 (by decide)
      hr1_vr hr1_bd.2.2.1 hr1_bd.2.2.2 haM_lt
  have hsav1_env : oracleEnv r (2 ^ w) (sav1 :: l) = oracleEnv r (2 ^ w) l :=
    oracleEnv_cons_nonLayer r (2 ^ w) (show sav1.kind ≠ 3 from hf_k3)
      (by simp [HPVFrame.toLayer?, sav1]) l
  have hslope2 : (encHPVFrame sav1).length + 1 + stepSlope p w T_root * Bleft ≤
      stepSlope p w T_root * f.budget :=
    stepSlope_nonC1_cost hw hsav1_bd (Or.inr (show (1 : ℕ) < 3 by decide)) hBLt le_rfl
  rw [Nat.mul_add] at hPot
  obtain ⟨rm, hrm_calls, hrm_eq, hrm_bd, _⟩ := hEval (2 * (Bleft + ancFree (oracleEnv r (2 ^ w) l)))
    (by omega) (sav1 :: l) f.L (f.L + f.j) aM Bleft f.σL (by rw [hsav1_env])
    hfLR hf_tMid haM_lt hBMax (hfσv hf_k3) hfσw hfσl
    (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav1_bd) (hlmem g'))
    (by
      rw [hsav1_env, cost_cons, Nat.mul_add]
      omega)
  have hrm_w : rm.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) aM Bleft
      (f.σL.toCPU r)).wrote := hsav1_env ▸ congrArg EvalRet.wrote hrm_eq
  have hrm_v : rm.val = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) aM Bleft
      (f.σL.toCPU r)).val := hsav1_env ▸ congrArg EvalRet.val hrm_eq
  by_cases hrmw : rm.wrote = true
  · have hsub := hSub1 aM rm haM_lt hrm_bd
    dsimp only at hsub
    rw [ite_eq_left hrmw] at hsub
    obtain ⟨res, hrc, hp⟩ := stepMidSplit_ret_adv_calls (f := f) (sav := sav1)
      hr1_vr hr1_bd hrm_bd haM_lt haM_eq
      (by dsimp only; rw [← hrm_w, ite_eq_left hrmw, hrm_v])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hfmww hsav1_bd hsub hsm_base hFail hOk
    exact ⟨res, hpvCalls_call hw (by omega) hbody hc01 hc02 hrm_calls hrc le_rfl, hp⟩
  · have hrmwf := Bool.eq_false_iff.mpr hrmw
    have hsub := hSub1 aM rm haM_lt hrm_bd
    dsimp only at hsub
    rw [ite_eq_right hrmw] at hsub
    obtain ⟨res, hrc, hp⟩ := stepMidSplit_sq_false_rm hw hOra hlmem hBM
      (by
        rw [Nat.mul_add]
        exact hPot) hB4 haM_lt hr1_bd hr1_vr hrm_bd hrmwf hrm_w haM_eq
      hf_bd hf_tMid hf_k3 hf_nc1.2 hf_c0 hsm_base (fun rora hr => hSub2 aM rora haM_lt hr)
      hFail hOk hsav1_bd hsub
    exact ⟨res, hpvCalls_call hw (by omega) hbody hc01 hc02 hrm_calls hrc le_rfl, hp⟩

private lemma stepMidSplit_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {f : HPVFrame} {c0 : HPVFrame × Option HPVRet} {r1 : HPVRet} {Bleft : ℕ}
    {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hBM : 2 * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hB4 : 4 ≤ f.budget) (hBLt : Bleft < f.budget) (hBMax : Bleft ≤ hpvBudgetMax T_root)
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hr1_bd : RetBounded p w r1) (hr1_vr : r1.endCPU.ValidRegs r)
    (hr1_eq : r1.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
      f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r))
    (hf_k3 : f.kind ≠ 3)
    (hf_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hf_tMid : f.L + f.j ≤ T_root) (hf_nc1 : ¬ (f.kind = 2 ∧ 3 ≤ 1) ∧ ¬ (f.kind = 2 ∧ 3 ≤ 2))
    (hf_c0 : f.code = 0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      if !r1.ok || r1.endCPU.faulted then onFail f (w, 2 ^ w)
      else
        let sq := stepQueryTM p r1.endCPU
        if sq.isSome then
          (.inl ({ f with
              layerActive := false, subPhase := 1, auxCPU := r1.endCPU,
              auxVal := sq.getD 0 },
            evalFrame f.L (f.L + f.j) (sq.getD 0) Bleft f.σL), (w, 2 ^ w))
        else
          let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, 0)
          if adv.1.faulted then onFail f (w, 2 ^ w) else onOk f adv.1 adv.2)
    (hSub1 : ∀ aM : ℕ, ∀ rm : HPVRet, aM < 2 ^ w → RetBounded p w rm →
      let sav1 := { f with layerActive := false, subPhase := 1, auxCPU := r1.endCPU, auxVal := aM }
      hpvBody p ((((sav1, some rm), l), (w, 2 ^ w)), (x, T_root)) =
        if rm.wrote then
          let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rm.val)
          if adv.1.faulted then onFail sav1 (w, 2 ^ w) else onOk sav1 adv.1 adv.2
        else (.inl ({ sav1 with layerActive := false, subPhase := 2 },
          oracleFrame (f.L + f.j) aM 0), (w, 2 ^ w)))
    (hSub2 : ∀ aM : ℕ, ∀ rora : HPVRet, aM < 2 ^ w → RetBounded p w rora →
      let sav2 := { f with layerActive := false, subPhase := 2, auxCPU := r1.endCPU, auxVal := aM }
      hpvBody p ((((sav2, some rora), l), (w, 2 ^ w)), (x, T_root)) =
        let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rora.val)
        if adv.1.faulted then onFail sav2 (w, 2 ^ w) else onOk sav2 adv.1 adv.2)
    (hFail : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = none →
      ∀ f' : HPVFrame, ∀ c' : HPVFrame × Option HPVRet,
        f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
        f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
        f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
        (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
        f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onFail f' (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hOk : ∀ f' : HPVFrame, ∀ σM1 : TMCPU, ∀ mw : WriteInfo,
      f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
      f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
      f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
      (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
      f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
      σM1.ValidRegs r → σM1.WordsLt w (programPCBound p) → σM1.regs.length ≤ r → mw.WordsLt w →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = some (σM1.toCPU r, mw) →
      ∀ c' : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = onOk f' σM1 mw →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
          (res, (w, 2 ^ w)) ∧ P res := by
  have h1 := congrArg EvalRet.ok hr1_eq
  have h2 := congrArg EvalRet.endCPU hr1_eq
  simp only [HPVRet.toEval] at h1 h2
  have hev1 : (!r1.ok || r1.endCPU.faulted) =
      (!(evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).ok ||
        (evalHPV p w x (oracleEnv r (2 ^ w) l)
          f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU.isFaulted) := by
    rw [← h1, ← h2, TMCPU.isFaulted_toCPU]
  have hf_bd0 := hf_bd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfAuV, hfAuW, hfAuL, hfMW, hfAv, _⟩ := hf_bd0
  by_cases hbad : (!r1.ok || r1.endCPU.faulted) = true
  · exact hFail (by simp [stepMidSplit, ← hev1, hbad]) f c0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl hfAv hfAuV hfAuW hfAuL hfMW hc01 hc02 (by rw [hbody, ite_eq_left hbad])
  · rw [ite_eq_right hbad] at hbody
    have hsq_eq : stepQueryTM p r1.endCPU = stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l)
        f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU := by rw [stepQueryTM_eq, h2]
    have hsm_base (lv : ℕ) (hlv_eq : lv = match stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l)
        f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU with
        | some aM =>
          let rm := evalHPV p w x (oracleEnv r (2 ^ w) l)
            f.L (f.L + f.j) aM Bleft (f.σL.toCPU r)
          if rm.wrote then rm.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM
        | none => 0) :
        stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
          (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) =
        let (σM, mw) := stepAdvance p w (r1.endCPU.toCPU r) lv
        if σM.isFaulted then none else some (σM, mw) := by
      unfold stepMidSplit
      dsimp only
      rw [← hev1, ite_eq_right hbad]
      rcases hq : stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) 0 Bleft
          (f.σL.toCPU r)).endCPU with _ | aM
      · have hlv0 : lv = 0 := by simpa [hq] using hlv_eq
        simp [hlv0, h2]
      · have hlvM : lv =
            let rm := evalHPV p w x (oracleEnv r (2 ^ w) l)
              f.L (f.L + f.j) aM Bleft (f.σL.toCPU r)
            if rm.wrote then rm.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM :=
          by simpa [hq] using hlv_eq
        simp [hlvM, h2]
    by_cases hsq : (stepQueryTM p r1.endCPU).isSome = true
    · rw [ite_eq_left hsq] at hbody
      exact stepMidSplit_sq_some_calls hw hEval hOra hlmem hBM hPot hB4 hBLt hBMax hc01 hc02
        hr1_bd hr1_vr hf_k3 hf_bd hf_tMid hf_nc1 hf_c0 hsq_eq hsq hbody hsm_base hSub1 hSub2
        hFail hOk
    · rw [ite_eq_right hsq] at hbody
      have hqn : stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) 0 Bleft
          (f.σL.toCPU r)).endCPU = none :=
        hsq_eq ▸ Option.eq_none_iff_forall_ne_some.mpr fun v hv => hsq (by simp [hv])
      exact stepMidSplit_adv_calls hr1_vr hr1_bd.2.2.1 hr1_bd.2.2.2 (Nat.two_pow_pos w) hbody
        (fun hf hfb => hFail ((hsm_base 0 (by rw [hqn])).trans (by simp [hf])) f c0
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hfAv hfAuV hfAuW hfAuL hfMW hc01 hc02 hfb)
        (fun σM1 mw h1 h2 h3 h4 h5 hnf hob => hOk f σM1 mw
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hfAv hfAuV hfAuW hfAuL hfMW h1 h2 h3 h4
          ((hsm_base 0 (by rw [hqn])).trans (by rw [← h5]; simp [TMCPU.isFaulted_toCPU, hnf]))
          c0 hc01 hc02 hob)

private def tryC2Item {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget B1 : ℕ) (σL : CPUState r)
    (j : ℕ) : EvalRet r :=
  let B2 := budget - 2 - B1
  (stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) B1 σL).elim
    EvalRet.fail fun sm =>
      combineSplit (evalHPV p w x) env L (L + j) targetA B1 σL sm.2
        (evalHPV p w x (.c2 L (L + j) B1 σL sm.2 :: env) (L + j + 1) R targetA B2 sm.1)

private lemma tryC2Item_fail_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget B1 : ℕ) (σL : CPUState r) (j : ℕ)
    (h : (tryC2Item p w x env L R targetA budget B1 σL j).ok = false) :
    tryC2Item p w x env L R targetA budget B1 σL j = EvalRet.fail := by
  unfold tryC2Item at h ⊢
  cases hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) B1 σL with
  | none => rfl
  | some sm =>
    simp only [hsm, Option.elim_some, combineSplit] at h ⊢
    by_cases hr2ok : (evalHPV p w x (.c2 L (L + j) B1 σL sm.2 :: env)
        (L + j + 1) R targetA (budget - 2 - B1) sm.1).ok = true
    · exfalso
      rw [ite_eq_right (by rw [hr2ok]; decide)] at h
      by_cases hr2w : (evalHPV p w x (.c2 L (L + j) B1 σL sm.2 :: env)
          (L + j + 1) R targetA (budget - 2 - B1) sm.1).wrote = true
      · rw [ite_eq_left hr2w] at h
        exact Bool.false_ne_true (h.symm.trans hr2ok)
      · rw [ite_eq_right hr2w] at h
        split_ifs at h
    · rw [ite_eq_left (by rw [Bool.eq_false_iff.mpr hr2ok]; rfl)]

private lemma combineSplit_ok_of_ok {r : ℕ} {evalSub : EvalFn r} {env : List (OracleLayer r)}
    {L tMid targetA Bleft : ℕ} {σL : CPUState r} {mw : WriteInfo} {r2 : EvalRet r}
    (h : r2.ok = true) : (combineSplit evalSub env L tMid targetA Bleft σL mw r2).ok = true := by
  unfold combineSplit
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact h
  · rfl
  · rfl

private def tryC2Frame (L R targetA budget : ℕ) (σL : TMCPU) (i j av : ℕ)
    (aux : TMCPU) (mw : WriteInfo) (subPhase : ℕ := 0) (layerActive : Bool := false) :
    HPVFrame :=
  ⟨1, L, R, targetA, budget, σL, layerActive, subPhase, i, j, 0, 0, aux, mw, av, false⟩

private lemma tryC2Frame_bounded {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {L R targetA budget i j av : ℕ} {σL aux : TMCPU} {mw : WriteInfo}
    {sp : ℕ} {la : Bool}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htA : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hauv : aux = TMCPU.defaultCPU ∨ aux.ValidRegs r) (hauw : aux.WordsLt w (programPCBound p))
    (haul : aux.regs.length ≤ r) (hmww : mw.WordsLt w) (hj : L + j ≤ R) (hi : i + 6 ≤ budget)
    (hav : av < 2 ^ w) (hsp : sp ≤ 7 := by decide) :
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
      (tryC2Frame L R targetA budget σL i j av aux mw sp la) := by
  simp only [FrameBounded, tryC2Frame]
  refine ⟨by decide, hLT, hRT, htA, hBT, fun _ => hσv, hσw, hσl, hsp, ?_, ?_, Nat.zero_le _,
    Nat.zero_le _, hauv, hauw, haul, hmww, hav,
    fun _ => ⟨hj, by omega⟩, (fun h => nomatch h)⟩
  · split_ifs with h
    · omega
    · exact le_trans (by omega) (le_max_right _ _)
  · exact le_trans (by omega) hRT

private lemma tryC2_inner_midOk_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w) (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget i j av : ℕ} {σL σM1 : TMCPU} {mw' : WriteInfo}
    (hjLt : j < R - L) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww' : mw'.WordsLt w) (hi6 : i + 6 ≤ budget) (hav : av < 2 ^ w)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hsm_eq : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      (oracleEnv r (2 ^ w) l) L (L + j) (i + 2) (σL.toCPU r) = some (σM1.toCPU r, mw'))
    {c' : HPVFrame × Option HPVRet}
    (hc'1 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1)
    (hc'2 : match c'.2 with | none => True | some r0 => RetBounded p w r0)
    (hbf' : hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
      (.inl (tryC2Frame L R targetA budget σL i j av σM1 mw' 3 true,
        evalFrame (L + j + 1) R targetA (budget - 2 - (i + 2)) σM1), (w, 2 ^ w)))
    (hOnFail : ∀ c1 : HPVFrame × Option HPVRet,
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c1.1 →
      (match c1.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c1, l), (w, 2 ^ w)), (x, T_root)) =
        tryC2Next (tryC2Frame L R targetA budget σL i j av σM1 mw') (w, 2 ^ w) →
      (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j).ok = false →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c1, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r =
          let rJ := firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            budget (i + 2) (σL.toCPU r)) j
          let rI := firstOkFrom (budget - 3) (fun i' =>
            let B1 := i' + 2
            let B2 := budget - 2 - B1
            if B2 < 2 then EvalRet.fail else
              firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
                L R targetA budget B1 (σL.toCPU r)))
            (i + 1)
          if rJ.ok then rJ else
            if rI.ok then rI else tryC1 p w (evalHPV p w x)
              (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
              L R targetA budget (σL.toCPU r)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r =
        let rJ := firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
          budget (i + 2) (σL.toCPU r)) j
        let rI := firstOkFrom (budget - 3) (fun i' =>
          let B1 := i' + 2
          let B2 := budget - 2 - B1
          if B2 < 2 then EvalRet.fail else
            firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
              L R targetA budget B1 (σL.toCPU r)))
          (i + 1)
        if rJ.ok then rJ else
          if rI.ok then rI else tryC1 p w (evalHPV p w x)
            (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
            L R targetA budget (σL.toCPU r) := by
  set B2 := budget - 2 - (i + 2)
  set sav3 := tryC2Frame L R targetA budget σL i j av σM1 mw' 3 true
  have hsav3_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav3 :=
    tryC2Frame_bounded (p := p) (L := L) (i := i) (j := j) (sp := 3) (la := true)
      (by omega) hRT htAw hBT hσv hσw hσl (Or.inr hmv) hmw hml hmww' (by omega) hi6 hav
  have hsav3_env : oracleEnv r (2 ^ w) (sav3 :: l) = .c2 L (L + j) (i + 2) (σL.toCPU r) mw' ::
      oracleEnv r (2 ^ w) l := oracleEnv_cons_layer r (2 ^ w) (by simp [sav3, tryC2Frame])
    (by simp [HPVFrame.toLayer?, sav3, tryC2Frame]) l
  have hanc3 : ancFree (oracleEnv r (2 ^ w) (sav3 :: l)) =
      (i + 2) + ancFree (oracleEnv r (2 ^ w) l) := by simp only [hsav3_env, ancFree]
  have hstep_s2 := stepSlope_nonC1_cost hw hsav3_bd (by simp [sav3, tryC2Frame])
    (show (B2 + (i + 2)) + 2 ≤ budget by omega) (by decide)
  rw [Nat.mul_add] at hstep_s2 hPot
  obtain ⟨r2, hr2_calls, hr2_eq, hr2_bd, hr2_vr⟩ := hEval
    (2 * (B2 + ancFree (oracleEnv r (2 ^ w) (sav3 :: l)))) (by rw [hanc3]; omega) (sav3 :: l)
    (L + j + 1) R targetA B2 σM1 (by rw [hsav3_env]) (by omega) hRT htAw (by omega) hmv hmw hml
    (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav3_bd) (hlmem g')) (by
      rw [cost_cons, hanc3, Nat.mul_add, Nat.mul_add]
      omega)
  have hbody3 : hpvBody p ((((sav3, some r2), l), (w, 2 ^ w)), (x, T_root)) =
      combineRet sav3 (w, 2 ^ w) tryC2Next 4 (i + 2) r2 := by
    simp [hpvBody_eq, tryC2Body, sav3, tryC2Frame, combineRet]
  have hr2_ok_iff : r2.ok = (evalHPV p w x (.c2 L (L + j) (i + 2) (σL.toCPU r) mw' ::
      oracleEnv r (2 ^ w) l) (L + j + 1) R targetA B2 (σM1.toCPU r)).ok := by
    simpa [HPVRet.toEval, hsav3_env] using congrArg EvalRet.ok hr2_eq
  by_cases hr2ok : r2.ok = true
  · have hsav4_bd := tryC2Frame_bounded (L := L) (i := i) (j := j) (la := false) (sp := 4)
      (by omega) hRT htAw hBT hσv hσw hσl (Or.inr hr2_vr) hr2_bd.2.2.1 hr2_bd.2.2.2
      hmww' (by omega) hi6 hav
    obtain ⟨res, hcomb_calls, hcomb_bd, hcomb_vr, hcomb_eq⟩ := combineRet_ok_calls
      (c0 := (sav3, some r2)) (onFail := tryC2Next) (rtPhase := 4) (Bchild := i + 2) hw hEval hlmem
      (by simpa only [sav3, tryC2Frame] using hBM)
      (by rw [Nat.mul_add]; simpa only [sav3, tryC2Frame] using hPot)
      hsav3_bd hr2_bd hr2ok hr2_bd hr2_vr (by simpa [hsav3_env] using hr2_eq)
      (by simp [sav3, tryC2Frame]) hsav3_bd (by simp [sav3, tryC2Frame]; omega)
      (by simp only [sav3, tryC2Frame]; omega) (by omega) hsav4_bd
      (stepSlope_nonC1_cost hw hsav4_bd (by simp [sav3, tryC2Frame])
        (by simpa only [sav3, tryC2Frame] using (show i + 2 + 1 ≤ budget by omega)) le_rfl)
      hbody3 (fun rt _ => by simp [hpvBody_eq, tryC2Body, sav3, tryC2Frame])
    have hitem_eq : tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j = res.toEval r := by
      simpa [tryC2Item, hsm_eq, sav3, tryC2Frame, B2] using hcomb_eq.symm
    have hres_ok : (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j).ok = true := by
      simpa [hitem_eq, hcomb_eq] using combineSplit_ok_of_ok (hr2_ok_iff.symm.trans hr2ok)
    exact ⟨res, hpvCalls_call hw (by omega) hbf' hc'1 hc'2 hr2_calls hcomb_calls le_rfl,
      hcomb_bd, hcomb_vr, by
        dsimp only
        rw [firstOkFrom, ite_eq_left hjLt, ite_eq_left hres_ok, hitem_eq,
          ite_eq_left (hitem_eq ▸ hres_ok)]⟩
  · obtain ⟨res, hrc, hrb, hrv, heq⟩ := hOnFail (sav3, some r2) hsav3_bd hr2_bd (by
        rw [hbody3]
        simp only [combineRet, Bool.eq_false_iff.mpr hr2ok, Bool.not_false, ↓reduceIte,
          tryC2Next, tryC1Start, tryC1Init, sav3, tryC2Frame]
        rfl)
        (by simp [tryC2Item, hsm_eq, combineSplit, ← hr2_ok_iff,
          Bool.eq_false_iff.mpr hr2ok, EvalRet.fail, B2])
    exact ⟨res, hpvCalls_call hw (by omega) hbf' hc'1 hc'2 hr2_calls hrc le_rfl, hrb, hrv, heq⟩

private lemma tryC2_inner_onFail {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root : ℕ} {l : List HPVFrame}
    {L R targetA budget i j : ℕ} {σL : TMCPU} (hjLt : j < R - L)
    (hPref : ∀ j' < j, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
      (σL.toCPU r) j').ok = false)
    (hStep : ∀ (c' : HPVFrame × Option HPVRet) (av' : ℕ) (aux' : TMCPU) (mw' : WriteInfo),
      j + 1 < R - L → av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
      aux'.WordsLt w (programPCBound p) → aux'.regs.length ≤ r → mw'.WordsLt w →
      (∀ j' < j + 1, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j').ok = false) →
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
      (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
        (.inl (tryC2Frame L R targetA budget σL i (j + 1) av' aux' mw',
          evalFrame L (L + (j + 1)) 0 (i + 2) σL), (w, 2 ^ w)) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        res.toEval r =
          let rJ := firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            budget (i + 2) (σL.toCPU r)) (j + 1)
          let rI := firstOkFrom (budget - 3) (fun i' =>
            let B1 := i' + 2
            let B2 := budget - 2 - B1
            if B2 < 2 then EvalRet.fail else
              firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
                L R targetA budget B1 (σL.toCPU r)))
            (i + 1)
          if rJ.ok then rJ else
            if rI.ok then rI else tryC1 p w (evalHPV p w x)
              (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
              L R targetA budget (σL.toCPU r))
    (hOuterNext : ∀ c' : HPVFrame × Option HPVRet, ∀ j0 av' : ℕ, ∀ aux' : TMCPU, ∀ mw' : WriteInfo,
      j0 + 1 = R - L → av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
      aux'.WordsLt w (programPCBound p) → aux'.regs.length ≤ r → mw'.WordsLt w →
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
      (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
        tryC2Next (tryC2Frame L R targetA budget σL i j0 av' aux' mw') (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        ((∀ j' < R - L, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
            (σL.toCPU r) j').ok = false) →
          let rI := firstOkFrom (budget - 3) (fun i' =>
            let B1 := i' + 2
            let B2 := budget - 2 - B1
            if B2 < 2 then EvalRet.fail else
              firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
                L R targetA budget B1 (σL.toCPU r)))
            (i + 1)
          res.toEval r = if rI.ok then rI else tryC1 p w (evalHPV p w x)
            (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
            L R targetA budget (σL.toCPU r)))
    (c' : HPVFrame × Option HPVRet) (av' : ℕ) (aux' : TMCPU) (mw' : WriteInfo)
    (hav' : av' < 2 ^ w) (hauv' : aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r)
    (hauw' : aux'.WordsLt w (programPCBound p)) (haul' : aux'.regs.length ≤ r)
    (hmww' : mw'.WordsLt w)
    (hc'1 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1)
    (hc'2 : match c'.2 with | none => True | some r0 => RetBounded p w r0)
    (hbf' : hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
      tryC2Next (tryC2Frame L R targetA budget σL i j av' aux' mw') (w, 2 ^ w))
    (hj_fail : (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
      (σL.toCPU r) j).ok = false) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r =
        let rJ := firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
          budget (i + 2) (σL.toCPU r)) j
        let rI := firstOkFrom (budget - 3) (fun i' =>
          let B1 := i' + 2
          let B2 := budget - 2 - B1
          if B2 < 2 then EvalRet.fail else
            firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
              L R targetA budget B1 (σL.toCPU r)))
          (i + 1)
        if rJ.ok then rJ else
          if rI.ok then rI else tryC1 p w (evalHPV p w x)
            (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
            L R targetA budget (σL.toCPU r) := by
  have hpref' : ∀ j' < j + 1, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget
      (i + 2) (σL.toCPU r) j').ok = false := fun j' hj' =>
    (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj')).elim (· ▸ hj_fail) (hPref j')
  have hrJ_eq : firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
        budget (i + 2) (σL.toCPU r)) j = firstOkFrom (R - L) (tryC2Item p w x
        (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2) (σL.toCPU r)) (j + 1) := by
    rw [firstOkFrom, ite_eq_left hjLt, ite_eq_right (by simp [hj_fail])]
  by_cases hj1 : j + 1 < R - L
  · obtain ⟨res, hrc, hrbd, hvr, hreq⟩ := hStep c' av' aux' mw' hj1 hav' hauv' hauw' haul' hmww'
      hpref' hc'1 hc'2 (hbf'.trans
        (by simp [tryC2Next, tryC2Frame, evalFrame_eq, hj1, Nat.add_assoc]))
    exact ⟨res, hrc, hrbd, hvr, by simpa only [hrJ_eq] using hreq⟩
  · have hrJ_fail : (firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R
        targetA budget (i + 2) (σL.toCPU r)) j).ok = false := by
      rw [hrJ_eq, firstOkFrom, ite_eq_right (by omega)]; rfl
    obtain ⟨res, hrc, hrbd, hvr, hreq⟩ := hOuterNext c' j av' aux' mw' (by omega) hav' hauv'
      hauw' haul' hmww' hc'1 hc'2 hbf'
    exact ⟨res, hrc, hrbd, hvr, by
      rw [ite_eq_right (by simp [hrJ_fail])]; exact hreq fun j' hj' => hpref' j' (by omega)⟩

private lemma tryC2Next_congr {f g : HPVFrame} (hk : f.kind = g.kind) (hL : f.L = g.L)
    (hR : f.R = g.R) (hT : f.targetA = g.targetA) (hB : f.budget = g.budget)
    (hS : f.σL = g.σL) (hI : f.i = g.i) (hJ : f.j = g.j) (hAB : f.auxBool = g.auxBool)
    (hCode : f.code = g.code) (hQ : f.q = g.q)
    (hav : f.auxVal = g.auxVal) (hac : f.auxCPU = g.auxCPU) (hmw : f.mw = g.mw)
    {s : ℕ × ℕ} : tryC2Next f s = tryC2Next g s := by
  cases f
  cases g
  dsimp only at hk hL hR hT hB hS hI hJ hAB hCode hQ hav hac hmw
  subst hk hL hR hT hB hS hI hJ hAB hCode hQ hav hac hmw
  rfl

private lemma tryC2_inner_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget : ℕ} {σL : TMCPU}
    (hL2 : L + 2 ≤ R) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hB6 : 6 ≤ budget) (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    {i : ℕ} (hi6 : i + 6 ≤ budget)
    (hOuterNext : ∀ c' : HPVFrame × Option HPVRet, ∀ j0 av' : ℕ, ∀ aux' : TMCPU, ∀ mw' : WriteInfo,
      j0 + 1 = R - L → av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
      aux'.WordsLt w (programPCBound p) →
      aux'.regs.length ≤ r → mw'.WordsLt w →
      let f' := tryC2Frame L R targetA budget σL i j0 av' aux' mw'
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
      (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = tryC2Next f' (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        ((∀ j' < R - L, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
            (σL.toCPU r) j').ok = false) →
          let rI := firstOkFrom (budget - 3) (fun i' =>
            let B1 := i' + 2
            let B2 := budget - 2 - B1
            if B2 < 2 then EvalRet.fail else
              firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
                L R targetA budget B1 (σL.toCPU r)))
            (i + 1)
          res.toEval r = if rI.ok then rI else tryC1 p w (evalHPV p w x)
            (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
            L R targetA budget (σL.toCPU r))) :
    ∀ rem j av (aux : TMCPU) (mw : WriteInfo),
      (R - L) - j ≤ rem → j < R - L → av < 2 ^ w →
      (aux = TMCPU.defaultCPU ∨ aux.ValidRegs r) → aux.WordsLt w (programPCBound p) →
      aux.regs.length ≤ r → mw.WordsLt w →
      (∀ j' < j, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j').ok = false) →
      ∀ c0 : HPVFrame × Option HPVRet,
        let f := tryC2Frame L R targetA budget σL i j av aux mw
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
        (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          (.inl (f, evalFrame L (L + j) 0 (i + 2) σL), (w, 2 ^ w)) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          res.toEval r =
            let rJ := firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
              budget (i + 2) (σL.toCPU r)) j
            let rI := firstOkFrom (budget - 3) (fun i' =>
              let B1 := i' + 2
              let B2 := budget - 2 - B1
              if B2 < 2 then EvalRet.fail else
                firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
                  L R targetA budget B1 (σL.toCPU r)))
              (i + 1)
            if rJ.ok then rJ else
              if rI.ok then rI else tryC1 p w (evalHPV p w x)
                (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
                L R targetA budget (σL.toCPU r)
  | 0, j, _, _, _, hrem, hjLt, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, j, av, aux, mw, hrem, hjLt, hav, hauv, hauw, haul, hmww, hPref, c0,
      hc01, hc02, hbody => by
    set f := tryC2Frame L R targetA budget σL i j av aux mw
    have hf_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f :=
      tryC2Frame_bounded (p := p) (by omega) hRT htAw hBT hσv hσw hσl hauv hauw haul hmww
        (by omega) hi6 hav
    have hf_env : oracleEnv r (2 ^ w) (f :: l) = oracleEnv r (2 ^ w) l :=
      oracleEnv_cons_nonLayer r (2 ^ w) (by simp [f, tryC2Frame])
        (by simp [HPVFrame.toLayer?, f, tryC2Frame]) l
    have hstep_b1 := stepSlope_nonC1_cost hw hf_bd (by simp [f, tryC2Frame])
      (show i + 2 + 1 ≤ budget by omega) le_rfl
    rw [Nat.mul_add] at hPot
    obtain ⟨r1, hr1_calls, hr1_eq, hr1_bd, hr1_vr⟩ :=
      hEval (2 * ((i + 2) + ancFree (oracleEnv r (2 ^ w) l))) (by omega) (f :: l) L (L + j) 0
        (i + 2) σL (by rw [hf_env]) (by omega) (by omega) (Nat.two_pow_pos w) (by omega) hσv hσw hσl
        (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hf_bd) (hlmem g'))
        (by
          rw [hf_env, cost_cons, Nat.mul_add]
          omega)
    let hOnFail := tryC2_inner_onFail hjLt hPref
      (fun c' av' aux' mw' hj1 hav' hauv' hauw' haul' hmww' hpref' hc'1 hc'2 hbf' =>
        tryC2_inner_calls hw hEval hOra hlmem hL2 hRT htAw hB6 hBT hσv hσw hσl hBM
          (by simpa only [Nat.mul_add] using hPot) hi6 hOuterNext rem (j + 1) av' aux' mw'
          (by omega) hj1 hav' hauv' hauw' haul' hmww' hpref' c' hc'1 hc'2 hbf') hOuterNext
    obtain ⟨res, hrc, hreq⟩ := stepMidSplit_calls (f := f) (c0 := (f, some r1)) (Bleft := i + 2)
      (onFail := tryC2Next)
      (onOk := fun g σM1 mw' =>
        (.inl ({ g with layerActive := true, subPhase := 3, auxCPU := σM1, mw := mw' },
          evalFrame (L + j + 1) R targetA (budget - 2 - (i + 2)) σM1), (w, 2 ^ w)))
      hw hEval hOra hlmem hBM (by simpa only [f, tryC2Frame, Nat.mul_add] using hPot)
      (by dsimp only [f, tryC2Frame]; omega) (by dsimp only [f, tryC2Frame]; omega)
      (by omega) hf_bd hr1_bd hr1_bd hr1_vr
      (by simpa only [f, tryC2Frame] using (hf_env ▸ hr1_eq))
      (by simp [f, tryC2Frame]) hf_bd (by dsimp only [f, tryC2Frame]; omega)
      ⟨by simp [f, tryC2Frame], by simp [f, tryC2Frame]⟩ (by simp [f, tryC2Frame])
      (by simp [hpvBody_eq, tryC2Body, f, tryC2Frame, evalFrame_eq])
      (fun aM rm _ _ => by simp [hpvBody_eq, tryC2Body, f, tryC2Frame, evalFrame_eq])
      (fun aM rora _ _ => by simp [hpvBody_eq, tryC2Body, f, tryC2Frame, evalFrame_eq])
      (fun hsm f' c' hk hL hR hT hB hS hI hJ hAB hCode hQ hav' hauv' hauw' haul' hmww'
          hc'1 hc'2 hbf' =>
        hOnFail c' f'.auxVal f'.auxCPU f'.mw hav' hauv' hauw' haul' hmww' hc'1 hc'2
          (hbf'.trans (tryC2Next_congr
            (g := tryC2Frame L R targetA budget σL i j f'.auxVal f'.auxCPU f'.mw)
            hk hL hR hT hB hS hI hJ hAB hCode hQ rfl rfl rfl))
          (by
            simp only [f, tryC2Frame] at hsm
            simp [tryC2Item, hsm, Option.elim_none, EvalRet.fail]))
      (fun f' σM1 mw' hk hL hR hT hB hS hI hJ hAB hCode hQ hav' _ _ _ _
          hmv hmw hml hmww' hsm_eq c' hc'1 hc'2 hbf' =>
        tryC2_inner_midOk_calls hw hEval hlmem hjLt hRT htAw hBT hσv hσw hσl hmv hmw hml hmww'
          hi6 hav' hBM (by simpa only [Nat.mul_add] using hPot)
          (by simpa only [f, tryC2Frame] using hsm_eq) hc'1 hc'2 (by
            rw [hk, hL, hR, hT, hB, hS, hI, hJ, hAB, hCode, hQ] at hbf'
            exact hbf')
          (fun c1 hc11 hc12 hnext1 hfail1 =>
            hOnFail c1 f'.auxVal σM1 mw' hav' (Or.inr hmv) hmw hml hmww' hc11 hc12 hnext1 hfail1))
    exact ⟨res, hpvCalls_call hw (by omega) hbody hc01 hc02 hr1_calls hrc le_rfl, hreq⟩

private def tryC1VerifyStep {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L tMid R Bchild M code : ℕ) (σL σM1 : CPUState r)
    (mw : WriteInfo) (t : ℕ) : Bool :=
  let V := 2 ^ w
  let env1 := .c1 R V M code mw :: env
  let τ₂ := tMid + 1 + t
  let rs := evalHPV p w x env1 (tMid + 1) τ₂ 0 Bchild σM1
  if !rs.ok || rs.endCPU.isFaulted then false else match stepQuery p rs.endCPU with
    | none => (codeLookup R V M code τ₂).isNone
    | some a₂ =>
      let rl := evalHPV p w x env1 (tMid + 1) τ₂ a₂ Bchild σM1
      if !rl.ok then false
      else if rl.wrote || (mw.hasWrite && decide (a₂ = mw.addr)) then
        (codeLookup R V M code τ₂).isNone
      else let r1a := evalHPV p w x env L tMid a₂ Bchild σL
        if !r1a.ok then false
        else decide (codeLookup R V M code τ₂ = if r1a.wrote then some r1a.val else none)

private def tryC1CodeItem {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L tMid R targetA Bchild M : ℕ) (σL σM1 : CPUState r)
    (mw : WriteInfo) (code : ℕ) : EvalRet r :=
  if !verifyCrossCode p w (evalHPV p w x) env L tMid R Bchild M code σL σM1 mw then EvalRet.fail
  else combineSplit (evalHPV p w x) env L tMid targetA Bchild σL mw
    (evalHPV p w x (.c1 R (2 ^ w) M code mw :: env) (tMid + 1) R targetA Bchild σM1)

private def tryC1Item {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA Bchild M : ℕ) (σL : CPUState r)
    (j : ℕ) : EvalRet r :=
  (stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) Bchild σL).elim
    EvalRet.fail fun sm =>
      firstOk ((R * 2 ^ w) ^ M)
        (tryC1CodeItem p w x env L (L + j) R targetA Bchild M σL sm.1 sm.2)

private lemma tryC1CodeItem_fail_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L tMid R targetA Bchild M : ℕ) (σL σM1 : CPUState r)
    (mw : WriteInfo) (code : ℕ)
    (h : (tryC1CodeItem p w x env L tMid R targetA Bchild M σL σM1 mw code).ok = false) :
    tryC1CodeItem p w x env L tMid R targetA Bchild M σL σM1 mw code = EvalRet.fail := by
  unfold tryC1CodeItem at h ⊢
  split_ifs at h ⊢ with hvc
  · rfl
  · simp only [combineSplit] at h ⊢
    split_ifs at h ⊢ <;> simp_all [EvalRet.fail]

private lemma tryC1Item_fail_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA Bchild M : ℕ) (σL : CPUState r) (j : ℕ)
    (h : (tryC1Item p w x env L R targetA Bchild M σL j).ok = false) :
    tryC1Item p w x env L R targetA Bchild M σL j = EvalRet.fail := by
  unfold tryC1Item at h ⊢
  cases hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) Bchild σL with
  | none => rfl
  | some sm =>
    simp only [hsm, Option.elim_some] at h ⊢
    exact firstOk_eq_fail_of_forall
      (fun c _ hc => tryC1CodeItem_fail_eq p w x env L (L + j) R targetA Bchild M σL sm.1 sm.2 c hc)
      fun c hc => by
        by_contra hok
        exact Bool.false_ne_true (h.symm.trans (firstOk_ok_of_mem hc
          (Bool.eq_true_of_not_eq_false hok)))

private def tryC1Frame (L R targetA budget : ℕ) (σL : TMCPU) (M_c1 j code q av : ℕ)
    (auxCPU : TMCPU) (mw : WriteInfo) (subPhase : ℕ) (layerActive : Bool) : HPVFrame :=
  ⟨2, L, R, targetA, budget, σL, layerActive, subPhase, M_c1, j, code, q,
    auxCPU, mw, av, false⟩

private lemma tryC1Frame_bounded {B : Basis} {r w T_root : ℕ} {p : Program B r}
    {L R targetA budget M_c1 j code q av sp : ℕ} {σL auxCPU : TMCPU} {mw : WriteInfo} {la : Bool}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htA : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hauv : auxCPU = TMCPU.defaultCPU ∨ auxCPU.ValidRegs r)
    (hauw : auxCPU.WordsLt w (programPCBound p)) (haul : auxCPU.regs.length ≤ r)
    (hmw : mw.WordsLt w) (hj : L + j ≤ R) (hM : M_c1 + 4 ≤ budget)
    (hsp : sp ≤ 7) (hq : q ≤ T_root + 2 ^ w) (hav : av < 2 ^ w)
    (hcode : code ≤ if 3 ≤ sp then (R * 2 ^ w) ^ M_c1 else 0) :
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
      (tryC1Frame L R targetA budget σL M_c1 j code q av auxCPU mw sp la) := by
  have hcode' : code ≤ if True ∧ 3 ≤ sp then (R * 2 ^ w) ^ M_c1 else 0 := by
    simp only [true_and]
    exact hcode
  simp only [FrameBounded, tryC1Frame]
  refine ⟨by decide, hLT, hRT, htA, hBT, fun _ => hσv, hσw, hσl, hsp, ?_, ?_, hcode', hq,
    hauv, hauw, haul, hmw, hav, (fun h => nomatch h), fun _ => ⟨hj, hM⟩⟩
  · split_ifs with h
    · omega
    · exact le_trans (by omega) (le_max_right _ _)
  · exact le_trans (by omega) hRT

private lemma tryC1StartCode_tryC1Frame {L R tA B : ℕ} {σL : TMCPU}
    {M_c1 j c1 c2 q1 q2 av sp1 sp2 : ℕ} {aux σM : TMCPU} {mw1 mw : WriteInfo}
    {la1 la2 : Bool} {s : ℕ × ℕ} {sc : ℕ} :
    tryC1StartCode (tryC1Frame L R tA B σL M_c1 j c1 q1 av aux mw1 sp1 la1) s σM mw sc =
      tryC1StartCode (tryC1Frame L R tA B σL M_c1 j c2 q2 av aux mw1 sp2 la2) s σM mw sc :=
  tryC1StartCode_congr
    (f := tryC1Frame L R tA B σL M_c1 j c1 q1 av aux mw1 sp1 la1)
    (g := tryC1Frame L R tA B σL M_c1 j c2 q2 av aux mw1 sp2 la2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma stepSlope_c1_cost {B : Basis} {r w T_root budget M_c1 : ℕ} {p : Program B r}
    (hw : 0 < w) {f : HPVFrame}
    (hf : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f)
    (hMi : f.i = M_c1) (hM : M_c1 + 4 ≤ budget) :
    (encHPVFrame f).length + 1 + stepSlope p w T_root * (budget - 2 - M_c1) ≤
      stepSlope p w T_root * budget := by
  have hlen := C1_frame_len_le hw hf
  rw [hMi] at hlen
  have hslope : frameBaseConst p * unitU w T_root + 128 * (M_c1 + 1) * unitU w T_root ≤
      stepSlope p w T_root * (M_c1 + 2) := by
    have h128 : 128 * (M_c1 + 1) ≤ 256 * (M_c1 + 2) := by omega
    have hu : 128 * (M_c1 + 1) * unitU w T_root ≤ 256 * (M_c1 + 2) * unitU w T_root :=
      Nat.mul_le_mul_right _ h128
    have hfb : frameBaseConst p * unitU w T_root ≤
        frameBaseConst p * ((M_c1 + 2) * unitU w T_root) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have heq1 : (frameBaseConst p + 256) * ((M_c1 + 2) * unitU w T_root) =
        frameBaseConst p * ((M_c1 + 2) * unitU w T_root) +
          256 * (M_c1 + 2) * unitU w T_root := by ring
    calc frameBaseConst p * unitU w T_root + 128 * (M_c1 + 1) * unitU w T_root
        ≤ (frameBaseConst p + 256) * ((M_c1 + 2) * unitU w T_root) := by omega
      _ = stepSlope p w T_root * (M_c1 + 2) := by unfold stepSlope; ring
  have hmul : stepSlope p w T_root * (budget - 2 - M_c1) + stepSlope p w T_root * (M_c1 + 2) =
      stepSlope p w T_root * budget := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

private lemma tryC1Frame_nl_setup {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {T_root M : ℕ} (hw : 0 < w) {l : List HPVFrame}
    {L R targetA budget M_c1 : ℕ} (j code q : ℕ) {av : ℕ} (sp : ℕ)
    {σL aux : TMCPU} {mw : WriteInfo} (sav : HPVFrame)
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hauv : aux = TMCPU.defaultCPU ∨ aux.ValidRegs r) (hauw : aux.WordsLt w (programPCBound p))
    (haul : aux.regs.length ≤ r) (hmww : mw.WordsLt w) (hj : L + j ≤ R) (hM4 : M_c1 + 4 ≤ budget)
    (hsp : sp ≤ 7) (hq : q ≤ T_root + 2 ^ w) (hav : av < 2 ^ w)
    (hcode : code ≤ if 3 ≤ sp then (R * 2 ^ w) ^ M_c1 else 0)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hsav : sav = tryC1Frame L R targetA budget σL M_c1 j code q av aux mw sp false) :
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav ∧
    oracleEnv r (2 ^ w) (sav :: l) = oracleEnv r (2 ^ w) l ∧
    2 * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) < M ∧
    cost encHPVFrame (sav :: l) +
      stepSlope p w T_root * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) ≤
      nRootCap p w T_root ∧
    (encHPVFrame sav).length + 1 + cost encHPVFrame l ≤ nRootCap p w T_root := by
  subst hsav
  have hsav_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
      (tryC1Frame L R targetA budget σL M_c1 j code q av aux mw sp false) :=
    tryC1Frame_bounded (p := p) (sp := sp) (la := false) hLT hRT htAw hBT hσv hσw hσl hauv hauw
      haul hmww hj hM4 hsp hq hav hcode
  have hsav_env : oracleEnv r (2 ^ w)
      (tryC1Frame L R targetA budget σL M_c1 j code q av aux mw sp false :: l) =
      oracleEnv r (2 ^ w) l :=
    oracleEnv_cons_nonLayer r (2 ^ w) (by simp [tryC1Frame])
      (by simp [HPVFrame.toLayer?, tryC1Frame]) l
  have hcost := stepSlope_c1_cost hw hsav_bd (M_c1 := M_c1) (budget := budget)
    (by simp [tryC1Frame]) hM4
  rw [Nat.mul_add] at hPot
  refine ⟨hsav_bd, hsav_env, by rw [hsav_env]; omega, ?_⟩
  rw [hsav_env, cost_cons, Nat.mul_add]
  exact ⟨by omega, by omega⟩

private lemma tryC1Frame_c1_setup {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {T_root M : ℕ} (hw : 0 < w) {l : List HPVFrame}
    {L R targetA budget M_c1 : ℕ} (j code q : ℕ) {av : ℕ} (sp : ℕ)
    {σL σM1 : TMCPU} {mw : WriteInfo} (sav : HPVFrame)
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww : mw.WordsLt w) (hj : L + j ≤ R) (hM4 : M_c1 + 4 ≤ budget)
    (hsp3 : 3 ≤ sp) (hsp : sp ≤ 7) (hq : q ≤ T_root + 2 ^ w) (hav : av < 2 ^ w)
    (hcode : code < (R * 2 ^ w) ^ M_c1)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hsav : sav = tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp true) :
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav ∧
    oracleEnv r (2 ^ w) (sav :: l) = .c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l ∧
    2 * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) < M ∧
    cost encHPVFrame (sav :: l) +
      stepSlope p w T_root * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) ≤
      nRootCap p w T_root ∧
    (encHPVFrame sav).length + 1 + cost encHPVFrame l ≤ nRootCap p w T_root := by
  subst hsav
  have hcode' : code ≤ if 3 ≤ sp then (R * 2 ^ w) ^ M_c1 else 0 := by
    rw [ite_eq_left hsp3]
    exact hcode.le
  have hsav_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
      (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp true) :=
    tryC1Frame_bounded (p := p) (sp := sp) (la := true) hLT hRT htAw hBT hσv hσw hσl
      (Or.inr hmv) hmw hml hmww hj hM4 hsp hq hav hcode'
  have hsav_env : oracleEnv r (2 ^ w)
      (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp true :: l) =
      .c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l :=
    oracleEnv_cons_layer r (2 ^ w) (by simp [tryC1Frame])
      (by simp [HPVFrame.toLayer?, tryC1Frame]) l
  have hcost := stepSlope_c1_cost hw hsav_bd (M_c1 := M_c1) (budget := budget)
    (by simp [tryC1Frame]) hM4
  rw [Nat.mul_add] at hPot
  refine ⟨hsav_bd, hsav_env, by rw [hsav_env]; dsimp only [ancFree]; omega, ?_⟩
  rw [hsav_env, cost_cons]
  dsimp only [ancFree]
  rw [Nat.mul_add]
  exact ⟨by omega, by omega⟩

private lemma tryC1_verifyStep_sub5 {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 j code q av a2 : ℕ} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} {rl0 rla : HPVRet}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww : mw.WordsLt w) (hM4 : M_c1 + 4 ≤ budget)
    (hqt : L + j + 1 + q < R) (hcode : code < (R * 2 ^ w) ^ M_c1) (ha2_lt : a2 < 2 ^ w)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hr_ok_iff : (!rl0.ok || rl0.endCPU.faulted) =
      (!(evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).ok ||
        (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).endCPU.isFaulted))
    (hbad : (!rl0.ok || rl0.endCPU.faulted) = false)
    (ha2_eq : stepQuery p (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).endCPU = some a2)
    (hrla_bd : RetBounded p w rla) (hrla_ok : rla.ok = true)
    (hrla_ok_iff : rla.ok = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) a2 (budget - 2 - M_c1) (σM1.toCPU r)).ok)
    (hrla_w_iff : rla.wrote = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) a2 (budget - 2 - M_c1) (σM1.toCPU r)).wrote)
    (hmww' : (rla.wrote || (mw.hasWrite && decide (a2 = mw.addr))) = false)
    (hFail : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, av' < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true)
            (w, 2 ^ w) σM1 mw (code + 1) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hNext : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = true →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, av' < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true) (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    let f := tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true
    let sav4 := { f with layerActive := true, subPhase := 4, auxVal := a2 }
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) sav4 →
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((sav4, some rla), (w, 2 ^ w))
          (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res := by
  intro f sav4 hsav4_bd
  set Bchild := budget - 2 - M_c1
  set sav5 := tryC1Frame L R targetA budget σL M_c1 j code q a2 σM1 mw 5 false
  obtain ⟨hsav5_bd, hsav5_env, hanc5, hcost5, hcap5⟩ := tryC1Frame_nl_setup hw j code q 5 sav5
    hLT hRT htAw hBT hσv hσw hσl (Or.inr hmv) hmw hml hmww (by omega) hM4 (by decide) (by omega)
    ha2_lt (by simpa using hcode.le) hBM hPot rfl
  obtain ⟨r1a, hr1a_calls, hr1a_eq, hr1a_bd, _⟩ := hEval
    (2 * (Bchild + ancFree (oracleEnv r (2 ^ w) (sav5 :: l)))) hanc5
    (sav5 :: l) L (L + j) a2 Bchild σL le_rfl hLT (by omega) ha2_lt (by omega)
    hσv hσw hσl (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav5_bd) (hlmem g')) hcost5
  have hr1a_ok_iff : r1a.ok = (evalHPV p w x (oracleEnv r (2 ^ w) l)
      L (L + j) a2 Bchild (σL.toCPU r)).ok := hsav5_env ▸ congrArg EvalRet.ok hr1a_eq
  have hr1a_w_iff : r1a.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) l)
      L (L + j) a2 Bchild (σL.toCPU r)).wrote := hsav5_env ▸ congrArg EvalRet.wrote hr1a_eq
  have hr1a_v_iff : r1a.val = (evalHPV p w x (oracleEnv r (2 ^ w) l)
      L (L + j) a2 Bchild (σL.toCPU r)).val := hsav5_env ▸ congrArg EvalRet.val hr1a_eq
  have hbody4 : hpvBody p ((((sav4, some rla), l), (w, 2 ^ w)), (x, T_root)) =
      (.inl (sav5, evalFrame L (L + j) a2 Bchild σL), (w, 2 ^ w)) := by
    simp [hpvBody_eq, tryC1Body, tryC1Verify, sav4, f, tryC1Frame, evalFrame_eq,
      hrla_ok, hmww', sav5, Bchild]
  suffices hsub : ∃ res, HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root)
      (nRootCap p w T_root) l ((sav5, some r1a), (w, 2 ^ w))
      (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res from
    let ⟨res, hrc, hp⟩ := hsub
    ⟨res, hpvCalls_call hw hcap5 hbody4 hsav4_bd hrla_bd hr1a_calls hrc le_rfl, hp⟩
  by_cases hr1ok : r1a.ok = true
  · by_cases hdec : (codeLookup R (2 ^ w) M_c1 code (L + j + 1 + q) =
        if r1a.wrote then some r1a.val else none)
    · exact hNext (by simp [tryC1VerifyStep, ← hr_ok_iff, hbad, ha2_eq,
          ← hrla_ok_iff, hrla_ok, ← hrla_w_iff, hmww', ← hr1a_ok_iff, hr1ok, ← hr1a_w_iff,
          ← hr1a_v_iff, hdec]) (sav5, some r1a) a2 ha2_lt hsav5_bd hr1a_bd (by
        simp [hpvBody_eq, tryC1Body, tryC1Verify, sav5, tryC1Frame, hr1ok,
          hdec, tryC1NextQ, evalFrame_eq])
    · refine hFail (by simp [tryC1VerifyStep, ← hr_ok_iff, hbad, ha2_eq,
          ← hrla_ok_iff, hrla_ok, ← hrla_w_iff, hmww', ← hr1a_ok_iff, hr1ok, ← hr1a_w_iff,
          ← hr1a_v_iff, hdec]) (sav5, some r1a) a2 ha2_lt hsav5_bd hr1a_bd ?_
      trans tryC1StartCode sav5 (w, 2 ^ w) σM1 mw (code + 1)
      · simp [hpvBody_eq, tryC1Body, tryC1Verify, sav5, tryC1Frame, hr1ok, hdec]
      · exact tryC1StartCode_tryC1Frame
  · have hr1f : r1a.ok = false := Bool.eq_false_iff.mpr hr1ok
    refine hFail (by simp [tryC1VerifyStep, ← hr_ok_iff, hbad, ha2_eq,
        ← hrla_ok_iff, hrla_ok, ← hrla_w_iff, hmww', ← hr1a_ok_iff, hr1f]) (sav5, some r1a) a2
      ha2_lt hsav5_bd hr1a_bd ?_
    trans tryC1StartCode sav5 (w, 2 ^ w) σM1 mw (code + 1)
    · simp [hpvBody_eq, tryC1Body, tryC1Verify, sav5, tryC1Frame, hr1f]
    · exact tryC1StartCode_tryC1Frame

private lemma tryC1VerifyStep_sq_some_eval {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {env : List (OracleLayer r)} {L tMid R Bchild M_c1 code q a2 : ℕ}
    {σL σM1 : CPUState r} {mw : WriteInfo} {rl0 rla : HPVRet}
    (hr_ok : (!rl0.ok || rl0.endCPU.faulted) =
      (!(evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: env) (tMid + 1) (tMid + 1 + q) 0 Bchild
        σM1).ok || (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: env) (tMid + 1)
          (tMid + 1 + q) 0 Bchild σM1).endCPU.isFaulted))
    (hbad : (!rl0.ok || rl0.endCPU.faulted) = false)
    (ha2 : stepQuery p (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: env) (tMid + 1)
      (tMid + 1 + q) 0 Bchild σM1).endCPU = some a2)
    (hrla_ok : rla.ok = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: env) (tMid + 1)
      (tMid + 1 + q) a2 Bchild σM1).ok)
    (hrla_w : rla.wrote = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: env) (tMid + 1)
      (tMid + 1 + q) a2 Bchild σM1).wrote) :
    tryC1VerifyStep p w x env L tMid R Bchild M_c1 code σL σM1 mw q =
      if !rla.ok then false
      else if rla.wrote || (mw.hasWrite && decide (a2 = mw.addr)) then
        (codeLookup R (2 ^ w) M_c1 code (tMid + 1 + q)).isNone
      else
        let r1a := evalHPV p w x env L tMid a2 Bchild σL
        if !r1a.ok then false
        else decide (codeLookup R (2 ^ w) M_c1 code (tMid + 1 + q) =
          if r1a.wrote then some r1a.val else none) := by
  unfold tryC1VerifyStep
  dsimp only
  rw [← hr_ok, ite_eq_right (by rw [hbad]; decide), ha2]
  dsimp only
  rw [← hrla_ok, ← hrla_w]

private lemma tryC1_verifyStep_sq_some {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 j code q av : ℕ} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} {rl0 : HPVRet}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww : mw.WordsLt w) (hM4 : M_c1 + 4 ≤ budget)
    (hqt : L + j + 1 + q < R) (hcode : code < (R * 2 ^ w) ^ M_c1) (hav : av < 2 ^ w)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hrl0_bd : RetBounded p w rl0)
    (hr_ok_iff : (!rl0.ok || rl0.endCPU.faulted) =
      (!(evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).ok ||
        (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).endCPU.isFaulted))
    (hbad : (!rl0.ok || rl0.endCPU.faulted) = false)
    (hsq_eq : stepQueryTM p rl0.endCPU = stepQuery p (evalHPV p w x
        (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l) (L + j + 1) (L + j + 1 + q) 0
        (budget - 2 - M_c1) (σM1.toCPU r)).endCPU)
    (hsq : (stepQueryTM p rl0.endCPU).isSome = true)
    (hFail : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, av' < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true)
            (w, 2 ^ w) σM1 mw (code + 1) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hNext : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = true →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, av' < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true) (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    let f := tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f →
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((f, some rl0), (w, 2 ^ w))
          (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res := by
  intro f hf_bd
  set Bchild := budget - 2 - M_c1
  set tau2 := L + j + 1 + q
  set a2 := (stepQueryTM p rl0.endCPU).getD 0
  have hsq_eq' : stepQueryTM p rl0.endCPU = some a2 := by
    cases h : stepQueryTM p rl0.endCPU with | none => simp [h] at hsq | some v => simp [a2, h]
  have ha2_eq : stepQuery p (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU = some a2 := hsq_eq ▸ hsq_eq'
  have ha2_lt : a2 < 2 ^ w := stepQueryTM_wordsLt p hrl0_bd.2.2.1 hsq_eq'
  set sav4 := tryC1Frame L R targetA budget σL M_c1 j code q a2 σM1 mw 4 true
  obtain ⟨hsav4_bd, hsav4_env, hanc4, hcost4, hcap4⟩ := tryC1Frame_c1_setup hw j code q 4 sav4
    hLT hRT htAw hBT hσv hσw hσl hmv hmw hml hmww (by omega) hM4 (by decide) (by decide)
    (by omega) ha2_lt hcode hBM hPot rfl
  obtain ⟨rla, hrla_calls, hrla_eq, hrla_bd, _⟩ := hEval
    (2 * (Bchild + ancFree (oracleEnv r (2 ^ w) (sav4 :: l)))) hanc4 (sav4 :: l)
    (L + j + 1) tau2 a2 Bchild σM1 le_rfl (by omega) (by omega) ha2_lt (by omega) hmv hmw hml
    (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav4_bd) (hlmem g')) hcost4
  have hrla_ok_iff : rla.ok = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) tau2 a2 Bchild (σM1.toCPU r)).ok := hsav4_env ▸ congrArg EvalRet.ok hrla_eq
  have hrla_w_iff : rla.wrote = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r
      (2 ^ w) l) (L + j + 1) tau2 a2 Bchild (σM1.toCPU r)).wrote :=
    hsav4_env ▸ congrArg EvalRet.wrote hrla_eq
  have hbody3 : hpvBody p ((((f, some rl0), l), (w, 2 ^ w)), (x, T_root)) =
      (.inl (sav4, evalFrame (L + j + 1) tau2 a2 Bchild σM1), (w, 2 ^ w)) := by
    simp [hpvBody_eq, tryC1Body, tryC1Verify, f, tryC1Frame, evalFrame_eq, hbad, hsq,
      sav4, a2, Bchild, tau2]
  have hstep := tryC1VerifyStep_sq_some_eval (L := L) (σL := σL.toCPU r)
    hr_ok_iff hbad ha2_eq hrla_ok_iff hrla_w_iff
  suffices hsub : ∃ res, HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root)
      (nRootCap p w T_root) l ((sav4, some rla), (w, 2 ^ w))
      (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res from
    let ⟨res, hrc, hp⟩ := hsub
    ⟨res, hpvCalls_call hw hcap4 hbody3 hf_bd hrl0_bd hrla_calls hrc le_rfl, hp⟩
  by_cases hrla_ok : rla.ok = true
  · by_cases hmww' : (rla.wrote || (mw.hasWrite && decide (a2 = mw.addr))) = true
    · by_cases hlk : (codeLookup R (2 ^ w) M_c1 code (L + j + 1 + q)).isNone = true
      · refine hNext (by
            rw [hstep, ite_eq_right (by simp [hrla_ok]), ite_eq_left hmww']
            exact hlk) (sav4, some rla) a2 ha2_lt hsav4_bd hrla_bd ?_
        have hlk0 : codeLookup R (2 ^ w) M_c1 code (L + j + 1 + q) = none := by simpa using hlk
        simp [hpvBody_eq, tryC1Body, tryC1Verify, sav4, tryC1Frame, hrla_ok, hmww',
          hlk0, tryC1NextQ, evalFrame_eq]
      · refine hFail (by
            rw [hstep, ite_eq_right (by simp [hrla_ok]), ite_eq_left hmww']
            exact Bool.eq_false_iff.mpr hlk) (sav4, some rla) a2 ha2_lt hsav4_bd hrla_bd ?_
        have hlk' : codeLookup R (2 ^ w) M_c1 code (L + j + 1 + q) ≠ none := by simpa using hlk
        trans tryC1StartCode sav4 (w, 2 ^ w) σM1 mw (code + 1)
        · simp [hpvBody_eq, tryC1Body, tryC1Verify, sav4, tryC1Frame, hrla_ok, hmww', hlk']
        · exact tryC1StartCode_tryC1Frame
    · exact tryC1_verifyStep_sub5 (av := av) hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv
        hmw hml hmww hM4 hqt hcode ha2_lt hBM hPot hr_ok_iff hbad ha2_eq
        hrla_bd hrla_ok hrla_ok_iff hrla_w_iff (Bool.eq_false_iff.mpr hmww') hFail hNext hsav4_bd
  · have hrla_f := Bool.eq_false_iff.mpr hrla_ok
    refine hFail (by rw [hstep, ite_eq_left (by simp [hrla_f])]) (sav4, some rla) a2 ha2_lt
      hsav4_bd hrla_bd ?_
    trans tryC1StartCode sav4 (w, 2 ^ w) σM1 mw (code + 1)
    · simp [hpvBody_eq, tryC1Body, tryC1Verify, sav4, tryC1Frame, hrla_f]
    · exact tryC1StartCode_tryC1Frame

private lemma tryC1_verifyStep_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 j code q av : ℕ} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww : mw.WordsLt w) (hM4 : M_c1 + 4 ≤ budget)
    (hqt : L + j + 1 + q < R) (hcode : code < (R * 2 ^ w) ^ M_c1) (hav : av < 2 ^ w)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    {rl0 : HPVRet} (hrl0_bd : RetBounded p w rl0)
    (hrl0_eq : rl0.toEval r = evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r))
    (hFail : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, av' < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true)
            (w, 2 ^ w) σM1 mw (code + 1) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res)
    (hNext : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = true →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, av' < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true) (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    let f := tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l ((f, some rl0), (w, 2 ^ w))
          (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res := by
  set tMid := L + j
  set Bchild := budget - 2 - M_c1
  set tau2 := tMid + 1 + q
  set f := tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true
  have hf_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) f :=
    tryC1Frame_bounded (p := p) hLT hRT htAw hBT hσv hσw hσl (Or.inr hmv) hmw hml hmww
      (by omega) hM4 (by decide) (by omega) hav (by simp [hcode.le])
  have hr_ok_iff : (!rl0.ok || rl0.endCPU.faulted) =
      (!(evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (tMid + 1) tau2 0 Bchild (σM1.toCPU r)).ok ||
        (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (tMid + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU.isFaulted) := by
    have h1 := congrArg EvalRet.ok hrl0_eq
    have h2 := congrArg EvalRet.endCPU hrl0_eq
    simp only [HPVRet.toEval] at h1 h2
    rw [← h1, ← h2, TMCPU.isFaulted_toCPU]
  by_cases hbad : (!rl0.ok || rl0.endCPU.faulted) = true
  · have hstep_bad : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L tMid R Bchild M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false := by
      have h1 := hr_ok_iff
      dsimp only [tMid, tau2] at h1
      unfold tryC1VerifyStep
      dsimp only
      rw [← h1, ite_eq_left hbad]
    refine hFail hstep_bad (f, some rl0) av hav hf_bd hrl0_bd ?_
    simp [hpvBody_eq, tryC1Body, tryC1Verify, f, tryC1Frame, hbad]
  · have hbadf : (!rl0.ok || rl0.endCPU.faulted) = false := Bool.eq_false_iff.mpr hbad
    have hsq_eq : stepQueryTM p rl0.endCPU = stepQuery p (evalHPV p w x
        (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (tMid + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU := by
      have h2 := congrArg EvalRet.endCPU hrl0_eq
      simp only [HPVRet.toEval] at h2
      rw [stepQueryTM_eq, h2]
    by_cases hsq : (stepQueryTM p rl0.endCPU).isSome = true
    · exact tryC1_verifyStep_sq_some hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv hmw hml
        hmww hM4 hqt hcode hav hBM hPot hrl0_bd hr_ok_iff hbadf hsq_eq hsq hFail hNext hf_bd
    · have hqn : stepQuery p (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (tMid + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU = none :=
        hsq_eq ▸ Option.eq_none_iff_forall_ne_some.mpr fun v hv => hsq (by simp [hv])
      have hstep_qn : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L tMid R Bchild M_c1 code
          (σL.toCPU r) (σM1.toCPU r) mw q = (codeLookup R (2 ^ w) M_c1 code tau2).isNone := by
        have h1 := hr_ok_iff
        have h2 := hqn
        dsimp only [tMid, tau2] at h1 h2 ⊢
        unfold tryC1VerifyStep
        dsimp only
        rw [← h1, ite_eq_right (by rw [hbadf]; decide), h2]
      by_cases hlk : (codeLookup R (2 ^ w) M_c1 code tau2).isNone = true
      · refine hNext (hstep_qn.trans hlk) (f, some rl0) av hav hf_bd hrl0_bd ?_
        have hlk' : codeLookup R (2 ^ w) M_c1 code (L + j + 1 + q) = none := by
          simpa [tMid, tau2] using hlk
        simp [hpvBody_eq, tryC1Body, tryC1Verify, f, tryC1Frame, evalFrame_eq,
          hbad, hsq, hlk', tryC1NextQ]
      · refine hFail (hstep_qn.trans (Bool.eq_false_iff.mpr hlk)) (f, some rl0) av hav hf_bd
          hrl0_bd ?_
        have hlk' : codeLookup R (2 ^ w) M_c1 code (L + j + 1 + q) ≠ none := by
          simpa [tMid, tau2] using hlk
        simp [hpvBody_eq, tryC1Body, tryC1Verify, f, tryC1Frame, hbad, hsq, hlk']

private lemma tryC1VerifyStep_eq_false_imp {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (env : List (OracleLayer r)) (L j R targetA Bchild M_c1 : ℕ)
    (σL σM1 : CPUState r) (mw : WriteInfo) {code q : ℕ}
    (hq : q < R - (L + j + 1))
    (hvs : tryC1VerifyStep p w x env L (L + j) R Bchild M_c1 code σL σM1 mw q = false) :
    (tryC1CodeItem p w x env L (L + j) R targetA Bchild M_c1 σL σM1 mw code).ok = false := by
  have hall : allOk (R - (L + j + 1))
      (fun q => tryC1VerifyStep p w x env L (L + j) R Bchild M_c1 code σL σM1 mw q) = false := by
    by_contra hne
    have ht := allOk_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne) q hq
    rw [ht] at hvs
    cases hvs
  have hvc : verifyCrossCode p w (evalHPV p w x) env L (L + j) R Bchild M_c1 code σL σM1 mw =
      false := by
    change (codeStrictInc R (2 ^ w) M_c1 code (L + j + 1) &&
      allOk (R - (L + j + 1))
        (fun q => tryC1VerifyStep p w x env L (L + j) R Bchild M_c1 code σL σM1 mw q)) = false
    rw [hall, Bool.and_false]
  simp only [tryC1CodeItem, hvc, Bool.not_false, ↓reduceIte, EvalRet.fail]

private lemma tryC1_subPhase6_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 j code av : ℕ} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww : mw.WordsLt w) (hj : L + j < R) (hM4 : M_c1 + 4 ≤ budget)
    (hcode : code < (R * 2 ^ w) ^ M_c1) (hav : av < 2 ^ w)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hvc : verifyCrossCode p w (evalHPV p w x) (oracleEnv r (2 ^ w) l) L (L + j) R
      (budget - 2 - M_c1) M_c1 code (σL.toCPU r) (σM1.toCPU r) mw = true)
    (c0 : HPVFrame × Option HPVRet)
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      (.inl (tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw 6 true,
        evalFrame (L + j + 1) R targetA (budget - 2 - M_c1) σM1), (w, 2 ^ w)))
    (hWin : ∀ res : HPVRet, RetBounded p w res → res.endCPU.ValidRegs r →
      res.toEval r = tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code →
      (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = true →
      P res)
    (hFail : (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = false →
      ∀ c' : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw 6 true)
            (w, 2 ^ w) σM1 mw (code + 1) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
          (res, (w, 2 ^ w)) ∧ P res := by
  set Bchild := budget - 2 - M_c1
  set sav6 := tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw 6 true
  obtain ⟨hsav6_bd, hsav6_env, hanc6, hcost6, hcap6⟩ := tryC1Frame_c1_setup hw j code 0 6 sav6
    hLT hRT htAw hBT hσv hσw hσl hmv hmw hml hmww (by omega) hM4 (by decide) (by decide)
    (Nat.zero_le _) hav hcode hBM hPot rfl
  obtain ⟨r2, hr2_calls, hr2_eq, hr2_bd, hr2_vr⟩ := hEval
    (2 * (Bchild + ancFree (oracleEnv r (2 ^ w) (sav6 :: l)))) hanc6
    (sav6 :: l) (L + j + 1) R targetA Bchild σM1 le_rfl (by omega) hRT htAw (by omega)
    hmv hmw hml (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hsav6_bd) (hlmem g')) hcost6
  have hbody6 : hpvBody p ((((sav6, some r2), l), (w, 2 ^ w)), (x, T_root)) = combineRet sav6
      (w, 2 ^ w) (fun f' s' => tryC1StartCode f' s' f'.auxCPU f'.mw (f'.code + 1)) 7 Bchild r2 := by
    simp [hpvBody_eq, tryC1Body, tryC1Verify, sav6, tryC1Frame, Bchild]
  have hr2_ok_iff : r2.ok = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) R targetA Bchild (σM1.toCPU r)).ok := hsav6_env ▸ congrArg EvalRet.ok hr2_eq
  by_cases hr2ok : r2.ok = true
  · have hsav7_bd : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root)
        { sav6 with layerActive := false, subPhase := 7, auxCPU := r2.endCPU } :=
      tryC1Frame_bounded (L := L) (R := R) (M_c1 := M_c1) (j := j) (code := code) (q := 0)
        (sp := 7) (la := false) hLT hRT htAw hBT hσv hσw hσl (Or.inr hr2_vr)
        hr2_bd.2.2.1 hr2_bd.2.2.2 hmww (by omega) hM4 (by decide) (Nat.zero_le _) hav
        (by simpa using hcode.le)
    have hsav7_cost := stepSlope_c1_cost hw hsav7_bd (M_c1 := M_c1) (budget := budget)
      (by simp [sav6, tryC1Frame]) hM4
    obtain ⟨res, hcomb_calls, hcomb_bd, hcomb_vr, hcomb_eq⟩ := combineRet_ok_calls (f := sav6)
      (c0 := (sav6, some r2)) (onFail := fun f' s' => tryC1StartCode f' s' f'.auxCPU f'.mw
        (f'.code + 1)) (rtPhase := 7) (Bchild := Bchild) hw hEval hlmem
      (by simpa only [sav6, tryC1Frame] using hBM)
      (by simpa only [sav6, tryC1Frame, Nat.mul_add] using hPot)
      hsav6_bd hr2_bd hr2ok hr2_bd hr2_vr
      (by simpa [hsav6_env, Bchild] using hr2_eq) (by simp [sav6, tryC1Frame]) hsav6_bd
      (by simp [sav6, tryC1Frame]; omega) (by simp only [sav6, tryC1Frame]; omega)
      (by omega) hsav7_bd hsav7_cost hbody6
      (fun rt _ => by simp [hpvBody_eq, tryC1Body, tryC1Verify, sav6, tryC1Frame])
    have hitem_eq : tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA Bchild M_c1
        (σL.toCPU r) (σM1.toCPU r) mw code = res.toEval r := by
      simpa [tryC1CodeItem, hvc, sav6, tryC1Frame, Bchild] using hcomb_eq.symm
    have hok_item : (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA Bchild M_c1
        (σL.toCPU r) (σM1.toCPU r) mw code).ok = true := by
      simpa [tryC1CodeItem, hvc] using combineSplit_ok_of_ok (hr2_ok_iff.symm.trans hr2ok)
    exact ⟨res, hpvCalls_call hw hcap6 hbody hc01 hc02 hr2_calls hcomb_calls le_rfl,
      hWin res hcomb_bd hcomb_vr hitem_eq.symm hok_item⟩
  · have hr2f : r2.ok = false := Bool.eq_false_iff.mpr hr2ok
    obtain ⟨res, hnxt_calls, hp⟩ := hFail
      (by simp [tryC1CodeItem, hvc, combineSplit, ← hr2_ok_iff, hr2f, EvalRet.fail])
      (sav6, some r2) hsav6_bd hr2_bd (by
        rw [hbody6]
        simp [combineRet, hr2f, sav6, tryC1Frame])
    exact ⟨res, hpvCalls_call hw hcap6 hbody hc01 hc02 hr2_calls hnxt_calls le_rfl, hp⟩

private lemma tryC1_verifyQ_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 j code : ℕ} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww : mw.WordsLt w) (hM4 : M_c1 + 4 ≤ budget)
    (hqr : L + j + 1 < R) (hcode : code < (R * 2 ^ w) ^ M_c1)
    (hcs : codeStrictInc R (2 ^ w) M_c1 code (L + j + 1) = true)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hWin : ∀ res : HPVRet, RetBounded p w res → res.endCPU.ValidRegs r →
      res.toEval r = tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code →
      (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = true →
      P res)
    (hFail : (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = false →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, av' < 2 ^ w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code 0 av' σM1 mw 3 true)
            (w, 2 ^ w) σM1 mw (code + 1) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    ∀ rem q av, R - (L + j + 1) - q ≤ rem → q < R - (L + j + 1) → av < 2 ^ w →
      (∀ t < q, tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1)
        M_c1 code (σL.toCPU r) (σM1.toCPU r) mw t = true) →
      ∀ c0 : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
        (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          (.inl (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true,
            evalFrame (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) σM1), (w, 2 ^ w)) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res
  | 0, q, _, hrem, hq, _, _, _, _, _, _ => by omega
  | rem + 1, q, av, hrem, hq, hav, hPrev, c0, hc01, hc02, hbody => by
    set Bchild := budget - 2 - M_c1
    set fq := tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true
    obtain ⟨hfq_bd, hfq_env, hancq, hcostq, hcapq⟩ := tryC1Frame_c1_setup hw j code q 3 fq
      hLT hRT htAw hBT hσv hσw hσl hmv hmw hml hmww (by omega) hM4 (by decide) (by decide)
      (by omega) hav hcode hBM hPot rfl
    obtain ⟨rl0, hrl0_calls, hrl0_eq, hrl0_bd, _⟩ := hEval
      (2 * (Bchild + ancFree (oracleEnv r (2 ^ w) (fq :: l)))) hancq (fq :: l)
      (L + j + 1) (L + j + 1 + q) 0 Bchild σM1 le_rfl (by omega) (by omega) (Nat.two_pow_pos w)
      (by omega) hmv hmw hml
      (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hfq_bd) (hlmem g')) hcostq
    obtain ⟨res, hrc, hp⟩ := tryC1_verifyStep_calls hw hEval hlmem hLT hRT htAw hBT
      hσv hσw hσl hmv hmw hml hmww hM4 (by omega) hcode hav hBM hPot hrl0_bd
      (by simpa [hfq_env] using hrl0_eq)
      (fun hvs c' av' hav' hc'1 hc'2 hb' => hFail
        (tryC1VerifyStep_eq_false_imp p w x (oracleEnv r (2 ^ w) l) L j R targetA Bchild M_c1
          (σL.toCPU r) (σM1.toCPU r) mw hq hvs) c' av' hav' hc'1 hc'2
        (hb'.trans tryC1StartCode_tryC1Frame))
      (fun hvs c' av' hav' hc'1 hc'2 hb' => by
        have hprev' : ∀ t < q + 1, tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R Bchild
            M_c1 code (σL.toCPU r) (σM1.toCPU r) mw t = true := fun t ht =>
          (eq_or_lt_of_le (Nat.lt_succ_iff.mp ht)).elim (· ▸ hvs) (hPrev t)
        by_cases hqn : q + 1 < R - (L + j + 1)
        · refine tryC1_verifyQ_calls hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv hmw hml
            hmww hM4 hqr hcode hcs hBM hPot hWin hFail rem (q + 1) av' (by omega) hqn hav'
            hprev' c' hc'1 hc'2 ?_
          rw [hb']
          simp [tryC1NextQ, tryC1Frame, evalFrame_eq, hqn]
        · have hall : allOk (R - (L + j + 1)) (tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l)
              L (L + j) R Bchild M_c1 code (σL.toCPU r) (σM1.toCPU r) mw) = true :=
            allOk_eq_true_iff.mpr fun t ht => hprev' t (by omega)
          have hvc : verifyCrossCode p w (evalHPV p w x) (oracleEnv r (2 ^ w) l) L (L + j) R Bchild
              M_c1 code (σL.toCPU r) (σM1.toCPU r) mw = true := by
            change (codeStrictInc R (2 ^ w) M_c1 code (L + j + 1) &&
              allOk (R - (L + j + 1)) (tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l)
                L (L + j) R Bchild M_c1 code (σL.toCPU r) (σM1.toCPU r) mw)) = true
            rw [hcs, hall, Bool.and_self]
          refine tryC1_subPhase6_calls hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv hmw hml
            hmww (by omega) hM4 hcode hav' hBM hPot hvc c' hc'1 hc'2 ?_ hWin
            (fun hfk c'' hc''1 hc''2 hb'' =>
              hFail hfk c'' av' hav' hc''1 hc''2 (hb''.trans tryC1StartCode_tryC1Frame))
          rw [hb']
          simp [tryC1NextQ, tryC1Frame, evalFrame_eq, hqn])
    exact ⟨res, .call hbody (frameCost_cap hw hc01) (ret_enc_le_of_opt hw hc02) (prod_state_le hw)
      (by omega) hrl0_calls hrc (by rw [cost_cons]; omega) le_rfl, hp⟩

private lemma tryC1CodeItem_fail_of_strictInc_false {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (env : List (OracleLayer r)) (L j R targetA Bchild M_c1 : ℕ)
    (σL σM1 : CPUState r) (mw : WriteInfo) {c : ℕ}
    (h : codeStrictInc R (2 ^ w) M_c1 c (L + j + 1) = false) :
    (tryC1CodeItem p w x env L (L + j) R targetA Bchild M_c1 σL σM1 mw c).ok = false := by
  simp [tryC1CodeItem, verifyCrossCode, h, EvalRet.fail]

private lemma tryC1_codeLoop_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 j : ℕ} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hmv : σM1.ValidRegs r) (hmw : σM1.WordsLt w (programPCBound p)) (hml : σM1.regs.length ≤ r)
    (hmww : mw.WordsLt w) (hj : L + j < R) (hM4 : M_c1 + 4 ≤ budget)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hWin : ∀ res : HPVRet, RetBounded p w res → res.endCPU.ValidRegs r →
      (∃ c < (R * 2 ^ w) ^ M_c1,
        res.toEval r = tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c ∧
        (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c).ok = true ∧
        firstOk ((R * 2 ^ w) ^ M_c1)
          (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw) = res.toEval r) →
      P res)
    (hFail : (∀ c < (R * 2 ^ w) ^ M_c1,
        (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c).ok = false) →
      ∀ c' : HPVFrame × Option HPVRet, ∀ av' : ℕ, ∀ aux' : TMCPU, ∀ mw' : WriteInfo,
        av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
        aux'.WordsLt w (programPCBound p) → aux'.regs.length ≤ r → mw'.WordsLt w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1Next (tryC1Frame L R targetA budget σL M_c1 j 0 0 av' aux' mw' 0 false) (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l)
              (res, (w, 2 ^ w)) ∧ P res) :
    ∀ rem startCode av (aux0 : TMCPU) (mw0 : WriteInfo),
      (R * 2 ^ w) ^ M_c1 - startCode ≤ rem → av < 2 ^ w →
      (aux0 = TMCPU.defaultCPU ∨ aux0.ValidRegs r) → aux0.WordsLt w (programPCBound p) →
      aux0.regs.length ≤ r → mw0.WordsLt w →
      (∀ c' < startCode, (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c').ok = false) →
      ∀ c0 : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
        (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux0 mw0 0 false)
            (w, 2 ^ w) σM1 mw startCode →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res
  | 0, startCode, av, aux0, mw0, hrem, hav, hauv0, hauw0, haul0, hmww0, hPref, c0, hc01, hc02,
      hbody => by
    have hge : (R * 2 ^ w) ^ M_c1 ≤ startCode := by omega
    rcases tryC1StartCode_spec (tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux0 mw0 0 false)
        (by simp [tryC1Frame]) (w, 2 ^ w) σM1 mw startCode with ⟨_, h⟩ | ⟨c, hc1, hc2, _⟩
    · exact hFail (fun c' hc' => hPref c' (lt_of_lt_of_le hc' hge)) c0 av aux0 mw0 hav hauv0
        hauw0 haul0 hmww0 hc01 hc02 (hbody.trans h)
    · exact absurd hc2 (not_lt_of_ge (le_trans hge hc1))
  | rem + 1, startCode, av, aux0, mw0, hrem, hav, hauv0, hauw0, haul0, hmww0, hPref, c0, hc01,
      hc02, hbody => by
    rcases tryC1StartCode_spec (tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux0 mw0 0 false)
        (by simp [tryC1Frame]) (w, 2 ^ w) σM1 mw startCode with ⟨hno, hnxt⟩ |
      ⟨code, hge, hlt, hcs, hprev_cs, hgo⟩
    · refine hFail (fun c' hc' => (lt_or_ge c' startCode).elim (hPref c') fun hge' =>
          tryC1CodeItem_fail_of_strictInc_false p w x _ L j R targetA _ _ _ _ mw
            (by simpa [tryC1Frame] using hno c' hge' hc'))
        c0 av aux0 mw0 hav hauv0 hauw0 haul0 hmww0 hc01 hc02 (hbody.trans hnxt)
    · have hpref2 : ∀ c' < code, (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c').ok = false := fun c' hc' =>
        (lt_or_ge c' startCode).elim (hPref c') fun hge' =>
          tryC1CodeItem_fail_of_strictInc_false p w x _ L j R targetA _ _ _ _ mw
            (by simpa [tryC1Frame] using hprev_cs c' hge' hc')
      simp only [tryC1Frame] at hlt hcs hgo
      have hWin' : ∀ res : HPVRet, RetBounded p w res → res.endCPU.ValidRegs r → res.toEval r =
          tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA (budget - 2 - M_c1) M_c1
          (σL.toCPU r) (σM1.toCPU r) mw code → (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L
          (L + j) R targetA (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok =
          true → P res := fun res hrb hvr hreq hok => hWin res hrb hvr ⟨code, hlt, hreq, hok,
        hreq ▸ firstOk_eq_of_first_win (fun c' _ => tryC1CodeItem_fail_eq p w x _ L (L + j) R
          targetA (budget - 2 - M_c1) M_c1 _ _ mw c') hlt hpref2 hok⟩
      let hFail' := fun (hfc : (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = false)
          c' av' hav' hc'1 hc'2 hb' =>
        tryC1_codeLoop_calls hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv hmw hml hmww hj hM4
          hBM hPot hWin hFail rem (code + 1) av' σM1 mw (by omega) hav' (Or.inr hmv) hmw hml hmww
          (fun c'' hc'' => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hc'')).elim (· ▸ hfc) (hpref2 c''))
          c' hc'1 hc'2 hb'
      have hbody' : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          if R ≤ L + j + 1 then (.inl (tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw
            6 true, evalFrame (L + j + 1) R targetA (budget - 2 - M_c1) σM1), (w, 2 ^ w))
          else (.inl (tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw 3 true,
            evalFrame (L + j + 1) (L + j + 1) 0 (budget - 2 - M_c1) σM1), (w, 2 ^ w)) := by
        rw [hbody]
        exact hgo
      by_cases hRle : R ≤ L + j + 1
      · have hvc : verifyCrossCode p w (evalHPV p w x) (oracleEnv r (2 ^ w) l) L (L + j) R
            (budget - 2 - M_c1) M_c1 code (σL.toCPU r) (σM1.toCPU r) mw = true := by
          simp only [verifyCrossCode, show R - (L + j + 1) = 0 by omega, allOk, Bool.and_true]
          exact hcs
        exact tryC1_subPhase6_calls hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv hmw hml hmww
          hj hM4 hlt hav hBM hPot hvc c0 hc01 hc02 (by simpa only [hRle, ↓reduceIte] using hbody')
          hWin' (fun hfc c' hc'1 hc'2 hb' =>
            hFail' hfc c' av hav hc'1 hc'2 (hb'.trans tryC1StartCode_tryC1Frame))
      · exact tryC1_verifyQ_calls hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv hmw hml hmww
          hM4 (Nat.lt_of_not_le hRle) hlt hcs hBM hPot hWin'
          (fun hfc c' av' hav' hc'1 hc'2 hb' =>
            hFail' hfc c' av' hav' hc'1 hc'2 (hb'.trans tryC1StartCode_tryC1Frame))
          (R - (L + j + 1)) 0 av le_rfl (by omega) hav (fun _ ht => by omega) c0 hc01 hc02
          (by simpa only [hRle, ↓reduceIte] using hbody')

private def TryC1InnerPost {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (l : List HPVFrame) (L R targetA budget M_c1 j : ℕ) (σL : TMCPU) (res : HPVRet) : Prop :=
  RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
  res.toEval r =
    let rJ := firstOkFrom (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
      (budget - 2 - M_c1) M_c1 (σL.toCPU r)) j
    if rJ.ok then rJ else
      firstOkFrom (budget - 3) (fun M' =>
        let Bc' := budget - 2 - M'
        if Bc' < 2 then EvalRet.fail else
          firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            Bc' M' (σL.toCPU r)))
        (M_c1 + 1)

private def TryC1FailCont {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root : ℕ) (l : List HPVFrame) (L R targetA budget M_c1 j : ℕ) (σL : TMCPU)
    (P : HPVRet → Prop) : Prop :=
  ∀ (c' : HPVFrame × Option HPVRet) (av' : ℕ) (aux' : TMCPU) (mw' : WriteInfo),
    av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
    aux'.WordsLt w (programPCBound p) → aux'.regs.length ≤ r → mw'.WordsLt w →
    FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
    (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
    hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
      tryC1Next (tryC1Frame L R targetA budget σL M_c1 j 0 0 av' aux' mw' 0 false) (w, 2 ^ w) →
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧ P res

private lemma tryC1_stepJ_done {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root : ℕ}
    {l : List HPVFrame}
    {L R targetA budget M_c1 j : ℕ} {σL : TMCPU}
    (hjLt : j < R - L) (hjN : ¬ (j + 1 < R - L))
    (hPref : ∀ j' < j + 1, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
      (budget - 2 - M_c1) M_c1 (σL.toCPU r) j').ok = false)
    (hOnFail : ∀ c' : HPVFrame × Option HPVRet, ∀ j0 av' : ℕ, ∀ aux' : TMCPU, ∀ mw' : WriteInfo,
      j0 + 1 = R - L → av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
      aux'.WordsLt w (programPCBound p) → aux'.regs.length ≤ r → mw'.WordsLt w →
      let f' := tryC1Frame L R targetA budget σL M_c1 j0 0 0 av' aux' mw' 0 false
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
      (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = tryC1Next f' (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        ((∀ j' < R - L, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            (budget - 2 - M_c1) M_c1 (σL.toCPU r) j').ok = false) →
          res.toEval r = firstOkFrom (budget - 3) (fun M' =>
            let Bc' := budget - 2 - M'
            if Bc' < 2 then EvalRet.fail else
              firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
                Bc' M' (σL.toCPU r)))
            (M_c1 + 1)))
    {c' : HPVFrame × Option HPVRet} {av' : ℕ} {aux' : TMCPU} {mw' : WriteInfo}
    (hav' : av' < 2 ^ w) (hauv' : aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r)
    (hauw' : aux'.WordsLt w (programPCBound p)) (haul' : aux'.regs.length ≤ r)
    (hmww' : mw'.WordsLt w)
    (hc'1 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1)
    (hc'2 : match c'.2 with | none => True | some r0 => RetBounded p w r0)
    (hb' : hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
      tryC1Next (tryC1Frame L R targetA budget σL M_c1 j 0 0 av' aux' mw' 0 false) (w, 2 ^ w)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      TryC1InnerPost p w x l L R targetA budget M_c1 j σL res := by
  have hAll : ∀ j' < R - L, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
      (budget - 2 - M_c1) M_c1 (σL.toCPU r) j').ok = false :=
    fun j' hj' => hPref j' (by omega)
  have hrJ_fail : (firstOkFrom (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
      (budget - 2 - M_c1) M_c1 (σL.toCPU r)) j).ok = false := by
    rw [firstOkFrom, ite_eq_left hjLt, ite_eq_right (by rw [hAll j hjLt]; decide)]
    rw [firstOkFrom, ite_eq_right hjN]
    rfl
  obtain ⟨res, hrc, hrb, hvr, hreq⟩ := hOnFail c' j av' aux' mw'
    (by omega) hav' hauv' hauw' haul' hmww' hc'1 hc'2 hb'
  exact ⟨res, hrc, hrb, hvr, by rw [ite_eq_right (by simp [hrJ_fail])]; exact hreq hAll⟩

private lemma tryC1_inner_onOk_post {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {l : List HPVFrame} {L R targetA budget M_c1 j : ℕ}
    {σL : TMCPU} {σM1 : CPUState r} {mw : WriteInfo} {res : HPVRet} (hjLt : j < R - L)
    (hsm_eq : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      (oracleEnv r (2 ^ w) l) L (L + j) (budget - 2 - M_c1) (σL.toCPU r) = some (σM1, mw))
    (hrb : RetBounded p w res) (hvr : res.endCPU.ValidRegs r)
    (hres : ∃ c < (R * 2 ^ w) ^ M_c1,
      let item := tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) σM1 mw c
      res.toEval r = item ∧ item.ok = true ∧
        firstOk ((R * 2 ^ w) ^ M_c1) (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R
          targetA (budget - 2 - M_c1) M_c1 (σL.toCPU r) σM1 mw) = res.toEval r) :
    TryC1InnerPost p w x l L R targetA budget M_c1 j σL res := by
  obtain ⟨c, _, hfeq, hcok, hceq⟩ := hres
  refine ⟨hrb, hvr, ?_⟩
  have hitem : tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA (budget - 2 - M_c1) M_c1
      (σL.toCPU r) j = res.toEval r := by
    simp only [tryC1Item, hsm_eq, Option.elim_some]
    exact hceq
  have hrJ : firstOkFrom (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
      (budget - 2 - M_c1) M_c1 (σL.toCPU r)) j = res.toEval r := by
    rw [firstOkFrom, ite_eq_left hjLt, hitem, ite_eq_left (by rw [hfeq]; exact hcok)]
  rw [hrJ]
  dsimp only
  rw [ite_eq_left (by rw [hfeq]; exact hcok)]

private lemma tryC1_item_ok_false_of_allFail {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {env : List (OracleLayer r)} {L R targetA Bchild M_c1 j : ℕ}
    {σL σM1 : CPUState r} {mw : WriteInfo}
    (hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) Bchild σL =
      some (σM1, mw))
    (hAll : ∀ c < (R * 2 ^ w) ^ M_c1, (tryC1CodeItem p w x env L (L + j) R targetA
      Bchild M_c1 σL σM1 mw c).ok = false) :
    (tryC1Item p w x env L R targetA Bchild M_c1 σL j).ok = false := by
  by_contra hok
  obtain ⟨c, hc, _, hokc⟩ := firstOk_spec
    (by simpa [tryC1Item, hsm] using Bool.eq_true_of_not_eq_false hok)
  exact Bool.false_ne_true ((hAll c hc).symm.trans hokc)

private lemma tryC1_inner_codeOk {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 j av : ℕ} {σL : TMCPU} {aux : TMCPU} {mw : WriteInfo}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hM4 : M_c1 + 4 ≤ budget)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hjLt : j < R - L)
    (hFailJ : (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA (budget - 2 - M_c1) M_c1
        (σL.toCPU r) j).ok = false →
      TryC1FailCont p w x T_root l L R targetA budget M_c1 j σL
        (TryC1InnerPost p w x l L R targetA budget M_c1 j σL)) :
    let f := tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux mw 0 false
    ∀ f' : HPVFrame, ∀ σM1 : TMCPU, ∀ mw' : WriteInfo,
      f'.kind = f.kind → f'.L = f.L → f'.R = f.R → f'.targetA = f.targetA →
      f'.budget = f.budget → f'.σL = f.σL → f'.i = f.i → f'.j = f.j →
      f'.auxBool = f.auxBool → f'.code = f.code → f'.q = f.q → f'.auxVal < 2 ^ w →
      (f'.auxCPU = TMCPU.defaultCPU ∨ f'.auxCPU.ValidRegs r) →
      f'.auxCPU.WordsLt w (programPCBound p) → f'.auxCPU.regs.length ≤ r → f'.mw.WordsLt w →
      σM1.ValidRegs r → σM1.WordsLt w (programPCBound p) → σM1.regs.length ≤ r → mw'.WordsLt w →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) (budget - 2 - M_c1) (f.σL.toCPU r) =
        some (σM1.toCPU r, mw') →
      ∀ c' : HPVFrame × Option HPVRet,
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) =
          tryC1StartCode f' (w, 2 ^ w) σM1 mw' 0 →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          TryC1InnerPost p w x l L R targetA budget M_c1 j σL res := by
  intro f f' σM1 mw' hk hL hR hT hB hS hI hJ hAB _ _ hav' hauv' hauw' haul' hmwwf
    hmv hmw hml hmww' hsm_eq c' hc'1 hc'2 hb'
  have hsm_eq' : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      (oracleEnv r (2 ^ w) l) L (L + j) (budget - 2 - M_c1) (σL.toCPU r) =
      some (σM1.toCPU r, mw') := by
    simpa only [f, tryC1Frame] using hsm_eq
  exact tryC1_codeLoop_calls hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hmv hmw hml hmww'
    (by omega) hM4 hBM hPot
    (fun res hrb hvr hres => tryC1_inner_onOk_post hjLt hsm_eq' hrb hvr hres)
    (fun hAll => hFailJ (tryC1_item_ok_false_of_allFail hsm_eq' hAll))
    ((R * 2 ^ w) ^ M_c1) 0 f'.auxVal f'.auxCPU f'.mw le_rfl hav' hauv' hauw' haul' hmwwf
    (fun _ h => by omega) c' hc'1 hc'2 (by
      rw [hb']
      exact tryC1StartCode_congr (f := f')
        (g := tryC1Frame L R targetA budget σL M_c1 j 0 0
          f'.auxVal f'.auxCPU f'.mw 0 false)
        hk hL hR hT hB hS hI hJ hAB rfl rfl rfl)

private lemma tryC1Next_congr {f g : HPVFrame} (hk : f.kind = g.kind) (hL : f.L = g.L)
    (hR : f.R = g.R) (hT : f.targetA = g.targetA) (hB : f.budget = g.budget)
    (hS : f.σL = g.σL) (hI : f.i = g.i) (hJ : f.j = g.j) (hAB : f.auxBool = g.auxBool)
    (hav : f.auxVal = g.auxVal) (hac : f.auxCPU = g.auxCPU) (hmw : f.mw = g.mw)
    {s : ℕ × ℕ} : tryC1Next f s = tryC1Next g s := by
  cases f; cases g
  dsimp only at hk hL hR hT hB hS hI hJ hAB hav hac hmw
  subst hk hL hR hT hB hS hI hJ hAB hav hac hmw
  rfl

private lemma tryC1_inner_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget M_c1 : ℕ} {σL : TMCPU}
    (hLT : L ≤ T_root) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hLR : L < R) (hM4 : M_c1 + 4 ≤ budget)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    (hOnFail : ∀ c' : HPVFrame × Option HPVRet, ∀ j0 av' : ℕ, ∀ aux' : TMCPU, ∀ mw' : WriteInfo,
      j0 + 1 = R - L → av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
      aux'.WordsLt w (programPCBound p) → aux'.regs.length ≤ r → mw'.WordsLt w →
      let f' := tryC1Frame L R targetA budget σL M_c1 j0 0 0 av' aux' mw' 0 false
      FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
      (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
      hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = tryC1Next f' (w, 2 ^ w) →
      ∃ res : HPVRet,
        HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
          l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
        RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
        ((∀ j' < R - L, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            (budget - 2 - M_c1) M_c1 (σL.toCPU r) j').ok = false) →
          res.toEval r = firstOkFrom (budget - 3) (fun M' =>
            let Bchild := budget - 2 - M'
            if Bchild < 2 then EvalRet.fail else
              firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
                Bchild M' (σL.toCPU r)))
            (M_c1 + 1))) :
    ∀ rem j av (aux : TMCPU) (mw : WriteInfo),
      (R - L) - j ≤ rem → j < R - L → av < 2 ^ w →
      (aux = TMCPU.defaultCPU ∨ aux.ValidRegs r) → aux.WordsLt w (programPCBound p) →
      aux.regs.length ≤ r → mw.WordsLt w →
      (∀ j' < j, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA (budget - 2 - M_c1) M_c1
        (σL.toCPU r) j').ok = false) →
      ∀ c0 : HPVFrame × Option HPVRet,
        let f := tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux mw 0 false
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
        (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          (.inl (f, evalFrame L (L + j) 0 (budget - 2 - M_c1) σL), (w, 2 ^ w)) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          TryC1InnerPost p w x l L R targetA budget M_c1 j σL res
  | 0, j, _, _, _, hrem, hjLt, _, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, j, av, aux, mw, hrem, hjLt, hav, hauv, hauw, haul, hmww, hPref, c0,
      hc01, hc02, hbody => by
    set Bchild := budget - 2 - M_c1
    set f := tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux mw 0 false
    obtain ⟨hf_bd, hf_env, hancf, hcostf, hcapf⟩ := tryC1Frame_nl_setup hw j 0 0 0 f hLT hRT htAw
      hBT hσv hσw hσl hauv hauw haul hmww (by omega) hM4 (by decide) (Nat.zero_le _) hav
      (Nat.zero_le _) hBM hPot rfl
    obtain ⟨r1, hr1_calls, hr1_eq, hr1_bd, hr1_vr⟩ := hEval
      (2 * (Bchild + ancFree (oracleEnv r (2 ^ w) l))) (by rw [← hf_env]; exact hancf) (f :: l) L
      (L + j) 0 Bchild σL (by rw [hf_env]) hLT (by omega) (Nat.two_pow_pos w) (by omega) hσv hσw
      hσl (fun g' hg' => (List.mem_cons.mp hg').elim (· ▸ hf_bd) (hlmem g')) hcostf
    have hfailJ : (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA Bchild M_c1
        (σL.toCPU r) j).ok = false → TryC1FailCont p w x T_root l L R targetA budget M_c1 j σL
        (TryC1InnerPost p w x l L R targetA budget M_c1 j σL) := by
      intro hjf c' av' aux' mw' hav' hauv' hauw' haul' hmww' hc'1 hc'2 hb'
      have hPref' : ∀ j' < j + 1, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA Bchild M_c1
          (σL.toCPU r) j').ok = false := fun j' hj' =>
        (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj')).elim (· ▸ hjf) (hPref j')
      by_cases hjN : j + 1 < R - L
      · obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC1_inner_calls hw hEval hOra hlmem hLT hRT htAw hBT
          hσv hσw hσl hLR hM4 hBM (by simpa only [Nat.mul_add] using hPot) hOnFail rem (j + 1)
          av' aux' mw' (by omega) hjN hav' hauv' hauw' haul' hmww' hPref' c' hc'1 hc'2
          (hb'.trans (by simp [tryC1Next, tryC1Frame, evalFrame_eq, hjN, Nat.add_assoc]))
        have hrJ_eq : firstOkFrom (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            Bchild M_c1 (σL.toCPU r)) j = firstOkFrom (R - L) (tryC1Item p w x
            (oracleEnv r (2 ^ w) l) L R targetA Bchild M_c1 (σL.toCPU r)) (j + 1) := by
          rw [firstOkFrom, ite_eq_left hjLt]
          exact ite_eq_right (by simp [hjf])
        exact ⟨res, hrc, hrb, hvr, hrJ_eq ▸ hreq⟩
      · exact tryC1_stepJ_done hjLt hjN hPref' hOnFail hav' hauv' hauw' haul' hmww' hc'1 hc'2 hb'
    obtain ⟨res, hrc, hreq⟩ := stepMidSplit_calls (f := f) (c0 := (f, some r1)) (Bleft := Bchild)
      (onFail := tryC1Next) (onOk := fun g σM1 mw' => tryC1StartCode g (w, 2 ^ w) σM1 mw' 0)
      hw hEval hOra hlmem hBM (by simpa only [f, tryC1Frame, Nat.mul_add] using hPot)
      (by simp only [f, tryC1Frame]; omega) (by simp only [f, tryC1Frame, Bchild]; omega)
      (by dsimp only [Bchild]; omega) hf_bd hr1_bd hr1_bd hr1_vr
      (by simpa only [f, tryC1Frame, Bchild] using (hf_env ▸ hr1_eq))
      (by simp [f, tryC1Frame]) hf_bd (by simp only [f, tryC1Frame]; omega)
      ⟨by simp [f, tryC1Frame], by simp [f, tryC1Frame]⟩ rfl
      (by simp [hpvBody_eq, tryC1Body, tryC1Mid, f, tryC1Frame, evalFrame_eq, Bchild])
      (fun aM rm _ _ => by simp [hpvBody_eq, tryC1Body, tryC1Mid, f, tryC1Frame])
      (fun aM rora _ _ => by simp [hpvBody_eq, tryC1Body, tryC1Mid, f, tryC1Frame])
      (fun hsm f' c' hk hL hR hT hB hS hI hJ hAB _ _ hav' hauv' hauw' haul' hmww' hc'1 hc'2 hb' =>
        hfailJ (by
          have hsm' := hsm
          simp only [f, tryC1Frame] at hsm'
          simp only [tryC1Item, hsm', Option.elim_none]
          rfl) c' f'.auxVal f'.auxCPU f'.mw hav' hauv' hauw' haul' hmww' hc'1 hc'2
          (hb'.trans (tryC1Next_congr (f := f')
            (g := tryC1Frame L R targetA budget σL M_c1 j 0 0
              f'.auxVal f'.auxCPU f'.mw 0 false)
            hk hL hR hT hB hS hI hJ hAB rfl rfl rfl)))
      (tryC1_inner_codeOk hw hEval hlmem hLT hRT htAw hBT hσv hσw hσl hM4 hBM
        (by simpa only [Nat.mul_add] using hPot) hjLt hfailJ)
    exact ⟨res, hpvCalls_call hw hcapf hbody hc01 hc02 hr1_calls hrc le_rfl, hreq⟩

private lemma firstOkFrom_fail_of_forall {r n : ℕ} {f : ℕ → EvalRet r} {k : ℕ}
    (hf : ∀ i, k ≤ i → i < n → (f i).ok = false)
    (hfail : ∀ i, k ≤ i → i < n → f i = EvalRet.fail) :
    ∀ rem, n - k ≤ rem → firstOkFrom n f k = EvalRet.fail
  | 0, hrem => by
    rw [firstOkFrom, ite_eq_right (by omega)]
  | rem + 1, hrem => by
    by_cases hk : k < n
    · rw [firstOkFrom, ite_eq_left hk, ite_eq_right (by rw [hf k le_rfl hk]; decide)]
      exact firstOkFrom_fail_of_forall (fun i hi1 hi2 => hf i (by omega) hi2)
        (fun i hi1 hi2 => hfail i (by omega) hi2) rem (by omega)
    · rw [firstOkFrom, ite_eq_right hk]

private lemma tryC1_calls_aux {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget : ℕ} {σL : TMCPU}
    (hL2 : L + 2 ≤ R) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hB4 : 4 ≤ budget) (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root) :
    ∀ rem M_c1 av (aux : TMCPU) (mw : WriteInfo),
      (budget - 3) - M_c1 ≤ rem → M_c1 + 4 ≤ budget → av < 2 ^ w →
      (aux = TMCPU.defaultCPU ∨ aux.ValidRegs r) → aux.WordsLt w (programPCBound p) →
      aux.regs.length ≤ r → mw.WordsLt w →
      ∀ c0 : HPVFrame × Option HPVRet,
        let f := tryC1Frame L R targetA budget σL M_c1 0 0 0 av aux mw 0 false
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
        (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          (.inl (f, evalFrame L L 0 (budget - 2 - M_c1) σL), (w, 2 ^ w)) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          res.toEval r = firstOkFrom (budget - 3) (fun M' =>
            let Bchild := budget - 2 - M'
            if Bchild < 2 then EvalRet.fail else
              firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
                Bchild M' (σL.toCPU r)))
            M_c1
  | 0, M_c1, _, _, _, hrem, hM4, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, M_c1, av, aux, mw, hrem, hM4, hav, hauv, hauw, haul, hmww, c0, hc01, hc02, hbody => by
    have hOnFail : ∀ c' : HPVFrame × Option HPVRet, ∀ j0 av' : ℕ, ∀ aux' : TMCPU, ∀ mw' : WriteInfo,
        j0 + 1 = R - L → av' < 2 ^ w → (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) →
        aux'.WordsLt w (programPCBound p) → aux'.regs.length ≤ r → mw'.WordsLt w →
        let f' := tryC1Frame L R targetA budget σL M_c1 j0 0 0 av' aux' mw' 0 false
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = tryC1Next f' (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          ((∀ j' < R - L, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
              (budget - 2 - M_c1) M_c1 (σL.toCPU r) j').ok = false) →
            res.toEval r = firstOkFrom (budget - 3) (fun M' =>
              let Bchild := budget - 2 - M'
              if Bchild < 2 then EvalRet.fail else
                firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
                  Bchild M' (σL.toCPU r)))
              (M_c1 + 1)) := fun c' j0 av' aux' mw' hj0
                  hav' hauv' hauw' haul' hmww' hc'1 hc'2 hb' => by
      by_cases hMN : M_c1 + 1 < budget - 3
      · have hB2 : 2 ≤ budget - 2 - (M_c1 + 1) := by omega
        obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC1_calls_aux hw hEval hOra hlmem hL2 hRT
          htAw hB4 hBT
          hσv hσw hσl hBM hPot rem (M_c1 + 1) av' aux' mw' (by omega) (by omega) hav' hauv' hauw'
          haul' hmww' c' hc'1 hc'2 (by
            rw [hb']
            simp [tryC1Next, tryC1Frame, evalFrame_eq, show ¬ (j0 + 1 < R - L) by omega,
              hMN, hB2])
        exact ⟨res, hrc, hrb, hvr, fun _ => hreq⟩
      · have hnxt : tryC1Next (tryC1Frame L R targetA budget σL M_c1 j0 0 0 av' aux' mw' 0 false)
            (w, 2 ^ w) = (.inr HPVRet.fail, (w, 2 ^ w)) := by
          simp [tryC1Next, tryC1Frame, show ¬ (j0 + 1 < R - L) by omega, hMN]
        refine ⟨HPVRet.fail, .ret (hb'.trans hnxt) (frameCost_cap hw hc'1)
          (ret_enc_le_of_opt hw hc'2) (prod_state_le hw) (by omega),
          ⟨Nat.two_pow_pos w, Or.inr (fun h => nomatch h),
            ⟨Nat.zero_le _, fun _ h => nomatch h⟩, Nat.zero_le _⟩,
          (fun h => nomatch h), fun _ => ?_⟩
        rw [firstOkFrom, ite_eq_right hMN]
        simp [HPVRet.fail, HPVRet.toEval, TMCPU.toCPU, EvalRet.fail]
    obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC1_inner_calls hw hEval hOra hlmem (by omega) hRT
      htAw hBT
      hσv hσw hσl (by omega) hM4 hBM hPot hOnFail (R - L) 0 av aux mw le_rfl (by omega) hav
      hauv hauw haul hmww (fun _ h => by omega) c0 hc01 hc02 (by simpa using hbody)
    refine ⟨res, hrc, hrb, hvr, ?_⟩
    have hrJ_eq : firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r)) =
        firstOkFrom (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r)) 0 :=
      firstOk_eq_firstOkFrom (fun j _ => tryC1Item_fail_eq p w x (oracleEnv r (2 ^ w) l) L R
        targetA (budget - 2 - M_c1) M_c1 (σL.toCPU r) j) 0 (Nat.zero_le _) (fun _ hj => by omega)
    have hlt_m : M_c1 < budget - 3 := by omega
    have hge2 : ¬ (budget - 2 - M_c1 < 2) := by omega
    rw [hreq]
    conv_rhs =>
      rw [firstOkFrom, ite_eq_left hlt_m]
      dsimp only
      simp only [hge2, ↓reduceIte, hrJ_eq]

private lemma tryC1_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget : ℕ} {σL : TMCPU}
    (hL2 : L + 2 ≤ R) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    {c0 : HPVFrame × Option HPVRet}
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      tryC1Start (evalFrame L R targetA budget σL) (w, 2 ^ w)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) := by
  by_cases hB4 : 4 ≤ budget
  · obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC1_calls_aux hw hEval hOra hlmem hL2 hRT htAw hB4 hBT
      hσv hσw hσl hBM hPot (budget - 3) 0 0 TMCPU.defaultCPU WriteInfo.none le_rfl (by omega)
      (Nat.two_pow_pos w) (Or.inl rfl) ⟨Nat.zero_le _, fun _ h => by cases h⟩
      (Nat.zero_le _) (WriteInfo.none_wordsLt w) c0 hc01 hc02 (by
        rw [hbody]
        simp [tryC1Start, tryC1Frame, tryC1Init, evalFrame_eq, hL2, hB4])
    refine ⟨res, hrc, hrb, hvr, ?_⟩
    have hf_fail : ∀ M' < budget - 3,
        (let Bchild := budget - 2 - M'
        if Bchild < 2 then EvalRet.fail else
          firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            Bchild M' (σL.toCPU r))).ok = false →
        (let Bchild := budget - 2 - M'
        if Bchild < 2 then EvalRet.fail else
          firstOk (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            Bchild M' (σL.toCPU r))) = EvalRet.fail := fun M' _ h => by
      dsimp only at h ⊢
      split_ifs at h ⊢
      · rfl
      · exact firstOk_fail_eq (fun j _ => tryC1Item_fail_eq p w x (oracleEnv r (2 ^ w) l) L R
          targetA (budget - 2 - M') M' (σL.toCPU r) j) h
    rw [hreq]
    unfold tryC1
    exact (firstOk_eq_firstOkFrom hf_fail 0 (Nat.zero_le _) (fun _ hj => by omega)).symm
  · have hb3 : budget - 3 = 0 := by omega
    refine ⟨HPVRet.fail, .ret (by rw [hbody]; simp [tryC1Start, evalFrame_eq, hB4])
      (frameCost_cap hw hc01) (ret_enc_le_of_opt hw hc02) (prod_state_le hw) (by omega),
      ⟨Nat.two_pow_pos w, Or.inr (fun h => nomatch h), ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
        Nat.zero_le _⟩, (fun h => nomatch h), ?_⟩
    simp [tryC1, hb3, firstOk, HPVRet.fail, HPVRet.toEval, TMCPU.toCPU, EvalRet.fail]

private lemma tryC2_outer_step_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r)
    {i : ℕ} (hi6 : i + 6 ≤ budget) :
    firstOkFrom (budget - 3) (fun i' =>
      let B1 := i' + 2
      let B2 := budget - 2 - B1
      if B2 < 2 then EvalRet.fail else
        firstOk (R - L) (tryC2Item p w x env L R targetA budget B1 σL)) i =
    let rJ := firstOkFrom (R - L) (tryC2Item p w x env L R targetA budget (i + 2) σL) 0
    if rJ.ok then rJ else
      firstOkFrom (budget - 3) (fun i' =>
        let B1 := i' + 2
        let B2 := budget - 2 - B1
        if B2 < 2 then EvalRet.fail else
          firstOk (R - L) (tryC2Item p w x env L R targetA budget B1 σL)) (i + 1) := by
  have hrJ_eq : firstOk (R - L) (tryC2Item p w x env L R targetA budget (i + 2) σL) =
      firstOkFrom (R - L) (tryC2Item p w x env L R targetA budget (i + 2) σL) 0 :=
    firstOk_eq_firstOkFrom (fun j _ => tryC2Item_fail_eq p w x env L R targetA budget (i + 2) σL j)
      0 (Nat.zero_le _) (fun _ hj => by omega)
  rw [firstOkFrom, ite_eq_left (by omega)]
  dsimp only
  simp only [show ¬ (budget - 2 - (i + 2) < 2) by omega, ↓reduceIte, hrJ_eq]

private lemma tryC2_outer_tail_fail {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (env : List (OracleLayer r)) (L R targetA budget i : ℕ) (σL : CPUState r)
    (hge : ¬ (i + 1 < budget - 3 ∧ 2 ≤ budget - 2 - (i + 3))) :
    firstOkFrom (budget - 3) (fun i' =>
      let B1 := i' + 2
      let B2 := budget - 2 - B1
      if B2 < 2 then EvalRet.fail else
        firstOk (R - L) (tryC2Item p w x env L R targetA budget B1 σL)) (i + 1) = EvalRet.fail :=
  firstOkFrom_fail_of_forall
    (f := fun i' => if budget - 2 - (i' + 2) < 2 then EvalRet.fail else
      firstOk (R - L) (tryC2Item p w x env L R targetA budget (i' + 2) σL))
    (fun i' hi' _ => by simp [show budget - 2 - (i' + 2) < 2 by omega, EvalRet.fail])
    (fun i' hi' _ => by simp [show budget - 2 - (i' + 2) < 2 by omega])
    ((budget - 3) - (i + 1)) le_rfl

private lemma tryC2_calls_aux {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget : ℕ} {σL : TMCPU}
    (hL2 : L + 2 ≤ R) (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w)
    (hB6 : 6 ≤ budget) (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root) :
    ∀ rem i av (aux : TMCPU) (mw : WriteInfo),
      (budget - 3) - i ≤ rem → i + 6 ≤ budget → av < 2 ^ w →
      (aux = TMCPU.defaultCPU ∨ aux.ValidRegs r) → aux.WordsLt w (programPCBound p) →
      aux.regs.length ≤ r → mw.WordsLt w →
      ∀ c0 : HPVFrame × Option HPVRet,
        let f := tryC2Frame L R targetA budget σL i 0 av aux mw
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1 →
        (match c0.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
          (.inl (f, evalFrame L L 0 (i + 2) σL), (w, 2 ^ w)) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          res.toEval r =
            let rI := firstOkFrom (budget - 3) (fun i' =>
              let B1 := i' + 2
              let B2 := budget - 2 - B1
              if B2 < 2 then EvalRet.fail else
                firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
                  L R targetA budget B1 (σL.toCPU r)))
              i
            if rI.ok then rI else tryC1 p w (evalHPV p w x)
              (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
              L R targetA budget (σL.toCPU r)
  | 0, i, _, _, _, hrem, hi6, _, _, _, _, _, _, _, _, _ => by omega
  | rem + 1, i, av, aux, mw, hrem, hi6, hav, hauv, hauw, haul, hmww, c0, hc01, hc02, hbody => by
    have hOuterNext : ∀ (c' : HPVFrame × Option HPVRet) (j0 av' : ℕ) (aux' : TMCPU)
        (mw' : WriteInfo), j0 + 1 = R - L → av' < 2 ^ w →
        (aux' = TMCPU.defaultCPU ∨ aux'.ValidRegs r) → aux'.WordsLt w (programPCBound p) →
        aux'.regs.length ≤ r → mw'.WordsLt w →
        FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c'.1 →
        (match c'.2 with | none => True | some r0 => RetBounded p w r0) →
        hpvBody p (((c', l), (w, 2 ^ w)), (x, T_root)) = tryC2Next
          (tryC2Frame L R targetA budget σL i j0 av' aux' mw') (w, 2 ^ w) →
        ∃ res : HPVRet,
          HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
            l (c', (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
          RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
          ((∀ j' < R - L, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
              (σL.toCPU r) j').ok = false) →
            let rI := firstOkFrom (budget - 3) (fun i' =>
              let B1 := i' + 2
              let B2 := budget - 2 - B1
              if B2 < 2 then EvalRet.fail else
                firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
                  L R targetA budget B1 (σL.toCPU r)))
              (i + 1)
            res.toEval r = if rI.ok then rI else tryC1 p w (evalHPV p w x)
              (oracleHPV p w x (oracleEnv r (2 ^ w) l)) (oracleEnv r (2 ^ w) l)
              L R targetA budget (σL.toCPU r)) := by
      intro c' j0 av' aux' mw' hj0 hav' hauv' hauw' haul' hmww' hc'1 hc'2 hb'
      by_cases hIN : i + 1 < budget - 3 ∧ 2 ≤ budget - 2 - (i + 3)
      · obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC2_calls_aux hw hEval hOra hlmem hL2 hRT
          htAw hB6 hBT hσv hσw hσl hBM hPot rem (i + 1) av' aux' mw' (by omega) (by omega) hav'
          hauv' hauw' haul' hmww' c' hc'1 hc'2 (hb'.trans (by
            simp [tryC2Next, tryC2Frame, evalFrame_eq,
              show ¬ (j0 + 1 < R - L) by omega, hIN.1, hIN.2]))
        exact ⟨res, hrc, hrb, hvr, fun _ => hreq⟩
      · have hfailTail := tryC2_outer_tail_fail p w x (oracleEnv r (2 ^ w) l) L R targetA budget i
          (σL.toCPU r) hIN
        obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC1_calls hw hEval hOra hlmem hL2 hRT
          htAw hBT hσv hσw hσl hBM hPot hc'1 hc'2 (hb'.trans (by
            simp [tryC2Next, tryC2Frame, evalFrame_eq,
              show ¬ (j0 + 1 < R - L) by omega, hIN, tryC1Start, tryC1Init]))
        refine ⟨res, hrc, hrb, hvr, fun _ => ?_⟩
        rw [hfailTail]
        simp [EvalRet.fail, hreq]
    obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC2_inner_calls hw hEval hOra hlmem hL2 hRT htAw hB6 hBT
      hσv hσw hσl hBM hPot hi6 hOuterNext (R - L) 0 av aux mw le_rfl (by omega) hav hauv hauw
      haul hmww (fun _ h => by omega) c0 hc01 hc02 (by simpa using hbody)
    refine ⟨res, hrc, hrb, hvr, ?_⟩
    rw [hreq, tryC2_outer_step_eq p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) hi6]
    dsimp only
    by_cases hrJ : (firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget
        (i + 2) (σL.toCPU r)) 0).ok = true
    · simp [hrJ]
    · simp [hrJ]

private lemma tryC2_calls {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ}
    {x : List Bool} {T_root M : ℕ} (hw : 0 < w)
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    {l : List HPVFrame}
    (hlmem : ∀ g ∈ l, FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) g)
    {L R targetA budget : ℕ} {σL : TMCPU}
    (hRT : R ≤ T_root) (htAw : targetA < 2 ^ w) (hBT : budget ≤ hpvBudgetMax T_root)
    (hσv : σL.ValidRegs r) (hσw : σL.WordsLt w (programPCBound p)) (hσl : σL.regs.length ≤ r)
    (hBM : 2 * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l + stepSlope p w T_root * (budget + ancFree (oracleEnv r (2 ^ w) l)) ≤
      nRootCap p w T_root)
    {c0 : HPVFrame × Option HPVRet}
    (hc01 : FrameBounded p w T_root (hpvBudgetMax T_root) (nRootCap p w T_root) c0.1)
    (hc02 : match c0.2 with | none => True | some r0 => RetBounded p w r0)
    (hbody : hpvBody p (((c0, l), (w, 2 ^ w)), (x, T_root)) =
      tryC2Start (evalFrame L R targetA budget σL) (w, 2 ^ w)) :
    ∃ res : HPVRet,
      HPVCalls p (x, T_root) (wFrameCap p w T_root) (wRetCap p w T_root) (nRootCap p w T_root)
        l (c0, (w, 2 ^ w)) (nRootCap p w T_root - cost encHPVFrame l) (res, (w, 2 ^ w)) ∧
      RetBounded p w res ∧ res.endCPU.ValidRegs r ∧
      res.toEval r = if L + 2 ≤ R then
        let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
          (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)
        if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
          (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)
      else EvalRet.fail := by
  by_cases hL2 : L + 2 ≤ R
  · rw [ite_eq_left hL2]
    by_cases hB6 : 6 ≤ budget
    · obtain ⟨res, hrc, hrb, hvr, hreq⟩ := tryC2_calls_aux hw hEval hOra hlmem hL2 hRT htAw hB6 hBT
        hσv hσw hσl hBM hPot (budget - 3) 0 0 TMCPU.defaultCPU WriteInfo.none le_rfl (by omega)
        (Nat.two_pow_pos w) (Or.inl rfl) ⟨Nat.zero_le _, fun _ h => by cases h⟩
        (Nat.zero_le _) (WriteInfo.none_wordsLt w) c0 hc01 hc02 (by
          rw [hbody]
          simp [tryC2Start, tryC2Frame, tryC2Init, evalFrame_eq, hL2, hB6])
      refine ⟨res, hrc, hrb, hvr, ?_⟩
      have hf_fail : ∀ i' < budget - 3,
          (let B1 := i' + 2
          let B2 := budget - 2 - B1
          if B2 < 2 then EvalRet.fail else
            firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
              L R targetA budget B1 (σL.toCPU r))).ok = false →
          (let B1 := i' + 2
          let B2 := budget - 2 - B1
          if B2 < 2 then EvalRet.fail else
            firstOk (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l)
              L R targetA budget B1 (σL.toCPU r))) = EvalRet.fail := fun i' _ h => by
        dsimp only at h ⊢
        split_ifs at h ⊢
        · rfl
        · exact firstOk_fail_eq (fun j _ => tryC2Item_fail_eq p w x (oracleEnv r (2 ^ w) l) L R
            targetA budget (i' + 2) (σL.toCPU r) j) h
      rw [hreq]
      unfold tryC2
      have hr_eq :=
        (firstOk_eq_firstOkFrom hf_fail 0 (Nat.zero_le _) (fun _ hj => by omega)).symm
      rw [hr_eq]
      rfl
    · have hr2_fail : tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
          (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) = EvalRet.fail :=
        firstOk_eq_fail_of_forall
          (fun i' _ _ => by simp [show budget - 2 - (i' + 2) < 2 by omega])
          (fun i' _ => by simp [show budget - 2 - (i' + 2) < 2 by omega, EvalRet.fail])
      rw [hr2_fail]
      exact tryC1_calls hw hEval hOra hlmem hL2 hRT htAw hBT hσv hσw hσl hBM hPot hc01 hc02 (by
        rw [hbody]
        simp [tryC2Start, evalFrame_eq, hB6])
  · rw [ite_eq_right hL2]
    refine ⟨HPVRet.fail, .ret (by rw [hbody]; simp [tryC2Start, tryC1Start, evalFrame_eq, hL2])
      (frameCost_cap hw hc01) (ret_enc_le_of_opt hw hc02) (prod_state_le hw) (by omega),
      ⟨Nat.two_pow_pos w, Or.inr (fun h => nomatch h), ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
        Nat.zero_le _⟩, (fun h => nomatch h),
      by simp [HPVRet.fail, HPVRet.toEval, TMCPU.toCPU, EvalRet.fail]⟩

/-! ### Top-level recursive lowering (`evalHPV_inSpace`) -/

private lemma evalHPV_calls_strong {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (T_root : ℕ) (hw : 0 < w) (hx : x.length < 2 ^ w) (M : ℕ) :
    EvalSpec p w x T_root M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    have hOra : OracleSpec p w x T_root M := oracle_calls hw hx ih
    intro l L R targetA budget σL hBM hL hR htAw hBT hσv hσw hσl hlmem hPot
    refine baseBody_calls hw hOra hlmem hL hR htAw hBT hσv hσw hσl hPot (fun _ => by omega) ?_
    intro _ _ c0 hc01 hc02 hbody
    exact tryC2_calls hw ih hOra hlmem hR htAw hBT hσv hσw hσl hBM hPot hc01 hc02 hbody

private lemma evalHPV_root_runs {B : Basis} {r : ℕ} (p : Program B r) {k : ℕ} (hk : 0 < k)
    (x : List Bool) (T : ℕ) :
    let w := logWidth k x.length
    ∃ res : HPVRet,
      Turing.MultiTapeTM.Runs (hpvBody p) hpvBodyBudget encHPVFrame (x, T) []
        ((evalFrame 0 T 0 (hpvBudgetMax T) (initCPU r).toTM, none), (w, 2 ^ w))
        (nRootCap p w T + (16 * wFrameCap p w T + 8 * wRetCap p w T + 8 * nRootCap p w T +
          Nat.log2 (encProd encBits encNat (x, T)).length + 32))
        (res, (w, 2 ^ w)) ∧
      res.toEval r = evalHPV p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) ∧
      res.endCPU.ValidRegs r := by
  set w := logWidth k x.length
  have hw : 0 < w := Nat.mul_pos hk (Nat.succ_pos _)
  have hx : x.length < 2 ^ w := by
    have hle : Nat.log2 x.length + 1 ≤ w := by
      dsimp only [w, logWidth]
      rw [← Nat.log2_eq_log_two]
      exact Nat.le_mul_of_pos_left _ hk
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hle)
  have hlen : (initCPU r).toTM.regs.length ≤ r := by simp [initCPU, CPUState.toTM]
  obtain ⟨res, hcalls, heq, _, hvr⟩ :=
    evalHPV_calls_strong p w x T hw hx (2 * hpvBudgetMax T) [] 0 T 0 (hpvBudgetMax T)
      (initCPU r).toTM (by simp [oracleEnv_nil, ancFree]) (Nat.zero_le T) le_rfl
      (Nat.two_pow_pos w) le_rfl (CPUState.toTM_validRegs (initCPU r))
      CPUState.initCPU_wordsLt hlen (fun _ h => by cases h)
      (by simp [oracleEnv_nil, ancFree, nRootCap])
  have hruns := hpvCalls_runs hcalls
  rw [cost_nil, Nat.sub_zero] at hruns
  rw [TMCPU.toCPU_toTM, oracleEnv_nil] at heq
  exact ⟨res, hruns, heq, hvr⟩

private lemma init_hpv_inSpace (r k : ℕ) :
    ComputableInSpaceWithOutput
      (fun q : List Bool × ℕ =>
        (evalFrame 0 q.2 0 (hpvBudgetMax q.2) (initCPU r).toTM,
          (logWidth k q.1.length, 2 ^ logWidth k q.1.length)))
      (encProd encBits encNat) (encProd encHPVFrame (encProd encNat encNat))
      (fun q => logWidth k q.1.length + Nat.log2 q.1.length + (encNat q.2).length +
        Nat.log2 (encProd encBits encNat q).length + 1) := by
  set S : List Bool × ℕ → ℕ := fun q =>
    logWidth k q.1.length + Nat.log2 q.1.length + (encNat q.2).length +
      Nat.log2 (encProd encBits encNat q).length + 1
  have hT :
    ComputableInSpaceWithOutput (fun q : List Bool × ℕ => q.2) (encProd encBits encNat) encNat S :=
    ((budget_id (enc := encNat) (.refl _)).comp_logSpace
      (ComputableInLogSpace.snd encBits encNat)).mono_le fun q => by
        dsimp only [S]
        omega
  have hB : ComputableInSpaceWithOutput (fun q : List Bool × ℕ => hpvBudgetMax q.2)
      (encProd encBits encNat) encNat S :=
    (hpvBudgetMax_inSpace.comp_logSpace
      (ComputableInLogSpace.snd encBits encNat)).mono_le fun q => by
      dsimp only [S]
      omega
  have hlogW : ComputableInSpaceWithOutput (fun q : List Bool × ℕ => logWidth k q.1.length)
      (encProd encBits encNat) encNat S :=
    ((logWidth_inSpace k).comp_logSpace
      (ComputableInLogSpace.fst encBits encNat)).mono_le fun q => by
      simp only [encBits_apply, S]
      omega
  have hpowW : ComputableInSpaceWithOutput (fun q : List Bool × ℕ => 2 ^ logWidth k q.1.length)
      (encProd encBits encNat) encNat S :=
    ((twoPowLogWidth_inSpace k).comp_logSpace
      (ComputableInLogSpace.fst encBits encNat)).mono_le fun q => by
      simp only [encBits_apply, S]
      omega
  have _ := hT
  have _ := hB
  have _ := hlogW
  have _ := hpowW
  have hmain : ComputableInSpaceWithOutput
      (fun q : List Bool × ℕ =>
        ((⟨0, 0, q.2, 0, hpvBudgetMax q.2, (initCPU r).toTM, false, 0, 0, 0, 0, 0,
          TMCPU.defaultCPU, WriteInfo.none, 0, false⟩ : HPVFrame),
          (logWidth k q.1.length, 2 ^ logWidth k q.1.length)))
      (encProd encBits encNat) (encProd encHPVFrame (encProd encNat encNat)) S := by
    space [TMCPU.defaultCPU, WriteInfo.none]
  exact hmain.of_enc_eq fun q => by simp only [evalFrame_eq]

private lemma log2_encProd_bits_nat_le (x : List Bool) (T : ℕ) :
    Nat.log2 (encProd encBits encNat (x, T)).length ≤
      Nat.log2 x.length + (encNat T).length + 4 := by
  have hlen : (encProd encBits encNat (x, T)).length = 2 * x.length + ((encNat T).length + 1) := by
    enc_len
  rw [hlen]
  calc Nat.log2 (2 * x.length + ((encNat T).length + 1))
      ≤ Nat.log2 (2 * x.length) + Nat.log2 ((encNat T).length + 1) + 1 :=
        Nat.log2_add_le_sum _ _
    _ ≤ (Nat.log2 x.length + 1) + ((encNat T).length + 1) + 1 := by
        have h1 := Nat.log2_two_mul_le x.length
        have h2 := Nat.log2_le_self ((encNat T).length + 1)
        omega
    _ = Nat.log2 x.length + (encNat T).length + 3 := by omega
    _ ≤ Nat.log2 x.length + (encNat T).length + 4 := by omega

private lemma evalHPV_cap_sum_le {B : Basis} {r k : ℕ} (p : Program B r) (hk : 0 < k)
    (x : List Bool) (T : ℕ) :
    let w := logWidth k x.length
    let u := unitU w T
    let B₀ := hpvBudgetMax T
    (w + Nat.log2 x.length + (encNat T).length +
      Nat.log2 (encProd encBits encNat (x, T)).length + 1) +
      (nRootCap p w T + (16 * wFrameCap p w T + 8 * wRetCap p w T + 8 * nRootCap p w T +
        Nat.log2 (encProd encBits encNat (x, T)).length + 32)) +
      Nat.log2 (encProd encBits encNat (x, T)).length ≤
      (32 * frameBaseConst p + 8000 + 512 * (r + (encNat (programPCBound p)).length + 10)) *
        (B₀ * u + 1) := by
  dsimp only
  set w := logWidth k x.length
  set u := unitU w T
  set B₀ := hpvBudgetMax T
  have hB₀ : 1 ≤ B₀ := by unfold B₀ hpvBudgetMax; omega
  have hu : 1 ≤ u := by unfold u unitU; omega
  have hlogx : Nat.log2 x.length ≤ w :=
    (by rw [Nat.log2_eq_log_two]; omega : Nat.log2 x.length ≤ Nat.log 2 x.length + 1).trans
      (Nat.le_mul_of_pos_left _ hk)
  have hlenT : (encNat T).length ≤ Nat.log2 (T + 2) + 1 :=
    (length_encNat_le_log2 le_rfl).trans (Nat.add_le_add_right (Nat.log2_mono_le (by omega)) 1)
  have hlogp : Nat.log2 (encProd encBits encNat (x, T)).length ≤ u + 5 := by
    have h := log2_encProd_bits_nat_le x T
    unfold u unitU
    omega
  have hu_le : u ≤ B₀ * u := Nat.le_mul_of_pos_left u hB₀
  have hN : nRootCap p w T = (frameBaseConst p + 256) * (B₀ * u) := by
    unfold nRootCap stepSlope
    dsimp only [u, B₀]
    ring
  have hW : wFrameCap p w T ≤ (frameBaseConst p + 270) * (B₀ * u) := by
    unfold wFrameCap
    dsimp only [u, B₀]
    calc frameBaseConst p * u + 135 * (B₀ + 1) * u
        ≤ frameBaseConst p * (B₀ * u) + 135 * (2 * B₀) * u :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hu_le)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ = (frameBaseConst p + 270) * (B₀ * u) := by ring
  have hR : wRetCap p w T ≤ 64 * (r + (encNat (programPCBound p)).length + 10) * (B₀ * u) := by
    unfold wRetCap
    exact Nat.mul_le_mul_left _ hu_le
  have hsmall : w + Nat.log2 x.length + (encNat T).length +
      3 * Nat.log2 (encProd encBits encNat (x, T)).length + 33 ≤ 64 * (B₀ * u) := by
    have hwu : w ≤ u := by unfold u unitU; omega
    have htu : (encNat T).length ≤ u := by unfold u unitU; omega
    calc w + Nat.log2 x.length + (encNat T).length +
          3 * Nat.log2 (encProd encBits encNat (x, T)).length + 33
        ≤ 6 * u + 48 := by omega
      _ ≤ 6 * (B₀ * u) + 48 * (B₀ * u) := Nat.add_le_add (Nat.mul_le_mul_left _ hu_le)
          (Nat.le_mul_of_pos_right 48 (Nat.mul_pos hB₀ hu))
      _ ≤ 64 * (B₀ * u) := by omega
  calc _ ≤ nRootCap p w T + 8 * nRootCap p w T +
          16 * ((frameBaseConst p + 270) * (B₀ * u)) +
          8 * (64 * (r + (encNat (programPCBound p)).length + 10) * (B₀ * u)) +
          64 * (B₀ * u) := by omega
    _ = (25 * frameBaseConst p + 6688 +
          512 * (r + (encNat (programPCBound p)).length + 10)) * (B₀ * u) := by
        rw [hN]
        ring
    _ ≤ (32 * frameBaseConst p + 8000 +
          512 * (r + (encNat (programPCBound p)).length + 10)) * (B₀ * u) :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

private lemma evalHPV_runs_budget_le {B : Basis} {r k : ℕ} (p : Program B r) (hk : 0 < k) :
    (fun q : List Bool × ℕ =>
      (logWidth k q.1.length + Nat.log2 q.1.length + (encNat q.2).length +
        Nat.log2 (encProd encBits encNat q).length + 1) +
      (nRootCap p (logWidth k q.1.length) q.2 +
        (16 * wFrameCap p (logWidth k q.1.length) q.2 +
          8 * wRetCap p (logWidth k q.1.length) q.2 +
          8 * nRootCap p (logWidth k q.1.length) q.2 +
          Nat.log2 (encProd encBits encNat q).length + 32)) +
      Nat.log2 (encProd encBits encNat q).length) ≼
      fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1 :=
  ⟨32 * frameBaseConst p + 8000 + 512 * (r + (encNat (programPCBound p)).length + 10),
    fun q => (evalHPV_cap_sum_le p hk q.1 q.2).trans (Nat.le_add_right _ _)⟩

/-- **Lowered `evalHPV` in multi-tape TM space.** For any `LinearSpaceBasis B`, width multiplier
`k > 0`, and fixed Word-RAM program `p`, there is a function `evalTM` computable on a multi-tape TM
within space `O(hpvBudgetMax T * (logWidth k x.length + Nat.log2 (T + 2) + 1) + 1)` that agrees
with `evalHPV` at word size `logWidth k x.length` and root budget `hpvBudgetMax T`. -/
theorem evalHPV_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r k : ℕ} (hk : 0 < k)
    (p : Program B r) :
    ∃ evalTM : List Bool × ℕ → HPVRet,
      ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
        (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1) ∧
      ∀ q : List Bool × ℕ,
        (evalTM q).toEval r =
          evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r) ∧
        (evalTM q).endCPU.ValidRegs r := by
  classical
  let fPair (q : List Bool × ℕ) : HPVRet × (ℕ × ℕ) :=
    (Classical.choose (evalHPV_root_runs p hk q.1 q.2),
      (logWidth k q.1.length, 2 ^ logWidth k q.1.length))
  have hfPair_runs : ∀ q : List Bool × ℕ,
      Turing.MultiTapeTM.Runs (hpvBody p) hpvBodyBudget encHPVFrame q []
        ((evalFrame 0 q.2 0 (hpvBudgetMax q.2) (initCPU r).toTM, none),
          (logWidth k q.1.length, 2 ^ logWidth k q.1.length))
        (nRootCap p (logWidth k q.1.length) q.2 +
          (16 * wFrameCap p (logWidth k q.1.length) q.2 +
            8 * wRetCap p (logWidth k q.1.length) q.2 +
            8 * nRootCap p (logWidth k q.1.length) q.2 +
            Nat.log2 (encProd encBits encNat q).length + 32))
        (fPair q) := fun q => by
    simpa only [fPair] using (Classical.choose_spec (evalHPV_root_runs p hk q.1 q.2)).1
  have hrec := recWithRuns (init_hpv_inSpace r k) (hpvBody_inSpace hB p) hfPair_runs
  refine ⟨fun q => (fPair q).1, (fst' hrec).weaken (evalHPV_runs_budget_le p hk), fun q => ?_⟩
  have hspec := (Classical.choose_spec (evalHPV_root_runs p hk q.1 q.2)).2
  exact hspec

/-! ### Horizon-doubling driver and `RAMTIME B enc t ⊆ DSPACE enc t` -/

private lemma natDouble_inLogSpace :
    ComputableInLogSpace (fun n : ℕ => 2 * n) encNat encNat :=
  ComputableInLogSpace.of_isEmpty_ite 0
    (fun n hn => by
      rw [encNat_apply, Nat.bits_eq_nil] at hn
      simp [hn])
    (ComputableInLogSpace.append (ComputableInLogSpace.const (encMid := encBool) false)
      (ComputableInLogSpace.of_eq fun n : {n : ℕ // (encNat n).isEmpty = false} => rfl)
      fun ⟨n, hn⟩ => by
        have hne : n ≠ 0 := by
          intro h0
          subst h0
          simp at hn
        simp only [Function.comp_apply, encNat_apply, encBool_apply, List.singleton_append,
          Nat.bit0_bits n hne]
        rfl)

private def hpvStep (evalTM : List Bool × ℕ → HPVRet) (q : (ℕ × HPVRet) × List Bool) :
    Option (ℕ × HPVRet) :=
  if q.1.2.ok && !q.1.2.endCPU.faulted && q.1.2.endCPU.halted then none
  else some (2 * q.1.1, evalTM (q.2, 2 * q.1.1))

private lemma hpvStep_inSpace {evalTM : List Bool × ℕ → HPVRet} {k : ℕ}
    (hevalTM : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1)) :
    ComputableInSpaceWithOutput (hpvStep evalTM) (encProd (encProd encNat encHPVRet) encBits)
      (encSilentOption (encProd encNat encHPVRet))
      (fun q => hpvBudgetMax (2 * q.1.1) *
        (logWidth k q.2.length + Nat.log2 (2 * q.1.1 + 2) + 1) +
        (encProd encNat encHPVRet q.1).length + Nat.log2 (encBits q.2).length + 1) := by
  set Bs : (ℕ × HPVRet) × List Bool → ℕ := fun q =>
    hpvBudgetMax (2 * q.1.1) * (logWidth k q.2.length + Nat.log2 (2 * q.1.1 + 2) + 1) +
      (encProd encNat encHPVRet q.1).length + Nat.log2 (encBits q.2).length + 1
  have hcov : CoversContext (encProd encNat encHPVRet) encBits Bs :=
    ⟨1, fun q => by
      dsimp only [Bs]
      omega⟩
  have hregs := budget_registers hcov
  have harg : ComputableInLogSpace (fun q : (ℕ × HPVRet) × List Bool => (q.2, 2 * q.1.1))
      (encProd (encProd encNat encHPVRet) encBits) (encProd encBits encNat) :=
    ComputableInLogSpace.pair (ComputableInLogSpace.snd (encProd encNat encHPVRet) encBits)
      (natDouble_inLogSpace.comp'
        ((ComputableInLogSpace.fst encNat encHPVRet).comp'
          (ComputableInLogSpace.fst (encProd encNat encHPVRet) encBits)))
  have heval2 :
    ComputableInSpaceWithOutput (fun q : (ℕ × HPVRet) × List Bool => evalTM (q.2, 2 * q.1.1))
      (encProd (encProd encNat encHPVRet) encBits) encHPVRet Bs := by
    refine (hevalTM.comp_logSpace harg).weaken ⟨5, fun q => ?_⟩
    have hlog1 := Turing.MultiTapeTM.log2_length_encProd_le (encProd encNat encHPVRet) encBits q
    dsimp only [Bs]
    omega
  have _ := hregs
  have _ := heval2
  space [hpvStep, TMCPU.faulted, TMCPU.halted]

private lemma hpvInit_inSpace {evalTM : List Bool × ℕ → HPVRet} {k : ℕ} (hk : 0 < k)
    (hevalTM : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1)) :
    ComputableInSpaceWithOutput (fun x : List Bool => (1, evalTM (x, 1)))
      encBits (encProd encNat encHPVRet) (fun x => logWidth k x.length + 1) := by
  have harg : ComputableInLogSpace (fun x : List Bool => (x, 1))
      encBits (encProd encBits encNat) :=
    ComputableInLogSpace.pair ComputableInLogSpace.id (ComputableInLogSpace.const 1)
  have hev : ComputableInSpaceWithOutput (fun x : List Bool => evalTM (x, 1))
      encBits encHPVRet (fun x => logWidth k x.length + 1) := by
    refine (hevalTM.comp_logSpace harg).weaken ⟨hpvBudgetMax 1 * 4 + 4, fun x => ?_⟩
    have hlogx : Nat.log2 (encBits x).length ≤ logWidth k x.length := by
      have hlog2 : Nat.log2 x.length ≤ Nat.log 2 x.length + 1 := by
        rw [Nat.log2_eq_log_two]
        omega
      simpa only [encBits_apply, logWidth] using hlog2.trans (Nat.le_mul_of_pos_left _ hk)
    have h1 : 1 ≤ logWidth k x.length + 1 := Nat.le_add_left _ _
    have hB : hpvBudgetMax 1 * (logWidth k x.length + (1 + 2).log2 + 1) ≤
        hpvBudgetMax 1 * (logWidth k x.length + 1) * 3 := by
      have h3 : (1 + 2).log2 = 1 := rfl
      calc hpvBudgetMax 1 * (logWidth k x.length + (1 + 2).log2 + 1)
          ≤ hpvBudgetMax 1 * ((logWidth k x.length + 1) * 3) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = hpvBudgetMax 1 * (logWidth k x.length + 1) * 3 := (Nat.mul_assoc _ _ _).symm
    dsimp only
    have hmul : (hpvBudgetMax 1 * 4 + 4) * (logWidth k x.length + 1 + 1) =
        hpvBudgetMax 1 * (logWidth k x.length + 1) * 4 + 4 * (logWidth k x.length + 1) +
          (hpvBudgetMax 1 * 4 + 4) := by
      rw [Nat.mul_succ, Nat.add_mul, Nat.mul_right_comm]
    omega
  exact budget_prod (budget_const 1) hev

private lemma evalTM_of_executes {B : Basis} {r k v m : ℕ} {p : Program B r}
    {evalTM : List Bool × ℕ → HPVRet} {x : List Bool}
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (hex : Executes (logWidth k x.length) p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits (logWidth k x.length) (x.map Bool.toNat)) (T : ℕ) :
    (evalTM (x, T)).ok = true ∧
      (m ≤ T → (evalTM (x, T)).endCPU.faulted = false ∧ (evalTM (x, T)).endCPU.halted = true) ∧
      ((evalTM (x, T)).endCPU.faulted = false →
        (evalTM (x, T)).endCPU.halted = true → (evalTM (x, T)).endCPU.pc = v) := by
  set w := logWidth k x.length
  obtain ⟨hnf, hmemB, hhalt, huniq⟩ := execTrace_of_executes hex hfit
  have hora : OracleExact p w x [] 0 T (initCPU r) (initMem x) :=
    fun _ _ _ _ _ => oracleHPV_nil p w x _ _
  have hE_le : (internalLoads p w (execTrace p w (initCPU r) (initMem x)) 0 T).card ≤ T :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hok : (evalHPV p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r)).ok = true :=
    evalHPV_complete p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) (initMem x) hora
      (fun j _ => hnf j) (fun j _ a => hmemB j a)
      (hpvPhi_le_hpvBudgetMax (by simpa only [Nat.sub_zero] using hE_le))
  have hs := evalHPV_sound p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) (initMem x) hora hok
  have htoEval := hevalTM_eq (x, T)
  have hokTM : (evalTM (x, T)).ok = true := by
    have := congrArg EvalRet.ok htoEval
    simpa [HPVRet.toEval] using this.trans hok
  have hcpuTM : (evalTM (x, T)).endCPU.toCPU r = (execTrace p w (initCPU r) (initMem x) T).1 := by
    have := congrArg EvalRet.endCPU htoEval
    simpa only [HPVRet.toEval, Nat.sub_zero] using this.trans hs.2.1
  refine ⟨hokTM, fun hmT => ?_, fun hnfT hhT => ?_⟩
  · have hh := hcpuTM.trans (hhalt T hmT)
    simp only [TMCPU.toCPU] at hh
    cases hfl : (evalTM (x, T)).endCPU.faulted
    · cases hhl : (evalTM (x, T)).endCPU.halted
      · simp [hfl, hhl] at hh
      · exact ⟨rfl, rfl⟩
    · simp [hfl] at hh
  · have hh : (execTrace p w (initCPU r) (initMem x) T).1 =
        .halted (evalTM (x, T)).endCPU.pc := by
      rw [← hcpuTM]
      simp [TMCPU.toCPU, hnfT, hhT]
    exact huniq T _ hh

private lemma hpvLoop_terminates_aux {B : Basis} {r k c : ℕ} {p : Program B r}
    {evalTM : List Bool × ℕ → HPVRet} {t : ℕ → ℕ}
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (x : List Bool) {v m : ℕ} (hm : m ≤ c * t x.length + c)
    (hex : Executes (logWidth k x.length) p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits (logWidth k x.length) (x.map Bool.toNat)) :
    ∀ rem : ℕ, ∀ st : ℕ × HPVRet,
      1 ≤ st.1 → st.1 ≤ 2 * (c * t x.length + c) + 2 → st.2 = evalTM (x, st.1) →
      2 * (c * t x.length + c) + 2 - st.1 ≤ rem →
      let G := fun st : ℕ × HPVRet => (hpvStep evalTM (st, x)).getD st
      ∃ N : ℕ, hpvStep evalTM (G^[N] st, x) = none ∧
        (∀ j < N, (hpvStep evalTM (G^[j] st, x)).isSome = true) ∧
        ∀ j ≤ N, 1 ≤ (G^[j] st).1 ∧ (G^[j] st).1 ≤ 2 * (c * t x.length + c) + 2 ∧
          (G^[j] st).2 = evalTM (x, (G^[j] st).1) := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro st h1 hle hev hrem
    have hspec := evalTM_of_executes hevalTM_eq hex hfit st.1
    have ⟨hnf, hh⟩ := hspec.2.1 (by omega)
    refine ⟨0, ?_, fun j hj => by omega, fun j hj => ?_⟩
    · simp [hpvStep, hev, hspec.1, hnf, hh]
    · obtain rfl := Nat.le_zero.mp hj
      exact ⟨h1, hle, hev⟩
  | succ rem ih =>
    intro st h1 hle hev hrem
    cases hs : hpvStep evalTM (st, x) with
    | none =>
      refine ⟨0, hs, fun j hj => by omega, fun j hj => ?_⟩
      obtain rfl := Nat.le_zero.mp hj
      exact ⟨h1, hle, hev⟩
    | some st' =>
      have hlt_m : st.1 < m := by
        by_contra hm_le
        have hspec := evalTM_of_executes hevalTM_eq hex hfit st.1
        have ⟨hnf, hh⟩ := hspec.2.1 (Nat.le_of_not_lt hm_le)
        simp [hpvStep, hev, hspec.1, hnf, hh] at hs
      have hst'_eq : st' = (2 * st.1, evalTM (x, 2 * st.1)) := by
        unfold hpvStep at hs
        by_cases hcond : (st.2.ok && !st.2.endCPU.faulted && st.2.endCPU.halted) = true
        · rw [ite_eq_left hcond] at hs
          cases hs
        · rw [ite_eq_right hcond] at hs
          exact Option.some.inj hs.symm
      obtain ⟨N, hN, hltN, hbdN⟩ := ih st' (by rw [hst'_eq]; omega) (by rw [hst'_eq]; omega)
        (by rw [hst'_eq]) (by rw [hst'_eq]; omega)
      have hG : (hpvStep evalTM (st, x)).getD st = st' := by simp [hs]
      refine ⟨N + 1, by rwa [Function.iterate_succ_apply, hG], ?_, ?_⟩
      · rintro (_ | j) hj
        · simp [hs]
        · rw [Function.iterate_succ_apply, hG]
          exact hltN j (by omega)
      · rintro (_ | j) hj
        · exact ⟨h1, hle, hev⟩
        · rw [Function.iterate_succ_apply, hG]
          exact hbdN j (by omega)

private lemma hpvLoop_terminates {B : Basis} {r k c : ℕ} {p : Program B r}
    {evalTM : List Bool × ℕ → HPVRet} {t : ℕ → ℕ}
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (x : List Bool) {v m : ℕ} (hm : m ≤ c * t x.length + c)
    (hex : Executes (logWidth k x.length) p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits (logWidth k x.length) (x.map Bool.toNat)) :
    let G := fun st : ℕ × HPVRet => (hpvStep evalTM (st, x)).getD st
    ∃ N : ℕ, hpvStep evalTM (G^[N] (1, evalTM (x, 1)), x) = none ∧
      (∀ j < N, (hpvStep evalTM (G^[j] (1, evalTM (x, 1)), x)).isSome = true) ∧
      ∀ j ≤ N,
        1 ≤ (G^[j] (1, evalTM (x, 1))).1 ∧
        (G^[j] (1, evalTM (x, 1))).1 ≤ 2 * (c * t x.length + c) + 2 ∧
        (G^[j] (1, evalTM (x, 1))).2 = evalTM (x, (G^[j] (1, evalTM (x, 1))).1) :=
  hpvLoop_terminates_aux hevalTM_eq x hm hex hfit (2 * (c * t x.length + c) + 2)
    (1, evalTM (x, 1)) (by omega) (by omega) rfl (by omega)

private lemma hpvStep_budget_le {k c c_ev K_mul : ℕ} {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n)
    (hK_mul : ∀ n T, T ≤ 2 * ((2 * c + 1) * t n + (2 * c + 1)) + 2 →
      hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + 1) ≤ K_mul * t n + K_mul)
    {evalTM : List Bool × ℕ → HPVRet}
    (hev_len : ∀ q : List Bool × ℕ,
      (encHPVRet (evalTM q)).length ≤
        c_ev * (hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 2))
    {x : List Bool} {st : ℕ × HPVRet} (h1 : 1 ≤ st.1)
    (hle : st.1 ≤ 2 * (c * t x.length + c) + 2) (hev : st.2 = evalTM (x, st.1)) :
    hpvBudgetMax (2 * st.1) * (logWidth k x.length + Nat.log2 (2 * st.1 + 2) + 1) +
      (encProd encNat encHPVRet st).length + Nat.log2 (encBits x).length + 1 ≤
      (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) * t x.length +
        (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) := by
  have hT1 : st.1 ≤ 2 * ((2 * c + 1) * t x.length + (2 * c + 1)) + 2 := by
    have : c * t x.length + c ≤ (2 * c + 1) * t x.length + (2 * c + 1) := by
      have : c * t x.length ≤ (2 * c + 1) * t x.length := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hT2 : 2 * st.1 ≤ 2 * ((2 * c + 1) * t x.length + (2 * c + 1)) + 2 := by
    have hmul : 2 * (c * t x.length) ≤ (2 * c + 1) * t x.length := by
      have : (2 * c + 1) * t x.length = 2 * (c * t x.length) + t x.length := by ring
      omega
    omega
  have hM1 := hK_mul x.length st.1 hT1
  have hM2 := hK_mul x.length (2 * st.1) hT2
  have hlen_ev : (encHPVRet st.2).length ≤ c_ev * (K_mul * t x.length + K_mul + 2) := by
    rw [hev]
    have hlen0 := hev_len (x, st.1)
    dsimp only at hlen0
    exact hlen0.trans (Nat.mul_le_mul_left _ (by omega))
  have hlen_st1 : (encNat st.1).length ≤ Nat.log2 (2 * st.1 + 2) + 1 :=
    (length_encNat_le_log2 le_rfl).trans (Nat.add_le_add_right (Nat.log2_mono_le (by omega)) 1)
  have hB2_ge : 1 ≤ hpvBudgetMax (2 * st.1) := by unfold hpvBudgetMax; omega
  have hu2_ge : Nat.log2 (2 * st.1 + 2) + 1 ≤
      hpvBudgetMax (2 * st.1) * (logWidth k x.length + Nat.log2 (2 * st.1 + 2) + 1) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hB2_ge)
  have hlog_enc : Nat.log2 x.length ≤ t x.length := (Nat.log2_le_self _).trans (ht x.length)
  have hmul_ev : c_ev * (K_mul * t x.length + K_mul + 2) =
      (c_ev * K_mul) * t x.length + c_ev * K_mul + 2 * c_ev := by ring
  have hmul_rhs : (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) * t x.length +
      (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) =
      3 * (K_mul * t x.length + K_mul) + ((c_ev * K_mul) * t x.length + c_ev * K_mul + 2 * c_ev) +
        8 * t x.length + 2 * c_ev * t x.length + 8 := by ring
  enc_len

private lemma hpvLoop_finalSt_inSpace {α : Type} {enc : α ↪ List Bool}
    {k c c_ev K_mul : ℕ} (hk : 0 < k) {evalTM : List Bool × ℕ → HPVRet}
    {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n)
    (hevalTM_space : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1))
    (hev_len : ∀ q : List Bool × ℕ,
      (encHPVRet (evalTM q)).length ≤
        c_ev * (hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 2))
    (hK_mul : ∀ n T, T ≤ 2 * ((2 * c + 1) * t n + (2 * c + 1)) + 2 →
      hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + 1) ≤ K_mul * t n + K_mul)
    (N_of : α → ℕ)
    (hterm : ∀ a : α,
      let G := fun st : ℕ × HPVRet => (hpvStep evalTM (st, enc a)).getD st
      hpvStep evalTM (G^[N_of a] (1, evalTM (enc a, 1)), enc a) = none ∧
      (∀ j < N_of a, (hpvStep evalTM (G^[j] (1, evalTM (enc a, 1)), enc a)).isSome = true) ∧
      ∀ j ≤ N_of a, 1 ≤ (G^[j] (1, evalTM (enc a, 1))).1 ∧
        (G^[j] (1, evalTM (enc a, 1))).1 ≤ 2 * (c * t (enc a).length + c) + 2 ∧
        (G^[j] (1, evalTM (enc a, 1))).2 = evalTM (enc a, (G^[j] (1, evalTM (enc a, 1))).1)) :
    ComputableInSpaceWithOutput
      (fun a : α => ((fun st : ℕ × HPVRet => (hpvStep evalTM (st, enc a)).getD st)^[N_of a]
        (1, evalTM (enc a, 1))))
      enc (encProd encNat encHPVRet)
      (fun a => (logWidth k (enc a).length + 1) +
        ((3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) * t (enc a).length +
          (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8)) + Nat.log2 (enc a).length) := by
  have hStepA := (hpvStep_inSpace hevalTM_space).of_encIn_eq
    (encIn' := encProd (encProd encNat encHPVRet) enc)
    (fun q : (ℕ × HPVRet) × α => (q.1, enc q.2)) (fun _ => rfl)
  have hInitA := (hpvInit_inSpace hk hevalTM_space).of_encIn_eq enc (fun _ => rfl)
  let G_of (a : α) (st : ℕ × HPVRet) : ℕ × HPVRet := (hpvStep evalTM (st, enc a)).getD st
  let Inv (a : α) (n : ℕ) (st : ℕ × HPVRet) : Prop :=
    ∃ j ≤ N_of a, st = (G_of a)^[j] (1, evalTM (enc a, 1)) ∧
      n = 2 * (c * t (enc a).length + c) + 2 - st.1
  refine loopWith_of_invariant Inv hInitA hStepA
    (fun a => ⟨2 * (c * t (enc a).length + c) + 2 - 1, 0, Nat.zero_le _, rfl, rfl⟩)
    (fun a n st st' ⟨j, hj, hst, hn⟩ hstep => by
      have hj_lt : j < N_of a := lt_of_le_of_ne hj fun hEq => by
        rw [hst, hEq, (hterm a).1] at hstep
        cases hstep
      have hG : G_of a st = st' := by simp [G_of, hstep]
      have hst'_eq : st' = (2 * st.1, evalTM (enc a, 2 * st.1)) := by
        unfold hpvStep at hstep
        by_cases hcond : (st.2.ok && !st.2.endCPU.faulted && st.2.endCPU.halted) = true
        · rw [ite_eq_left hcond] at hstep
          cases hstep
        · rw [ite_eq_right hcond] at hstep
          exact Option.some.inj hstep.symm
      have hbd := (hterm a).2.2 j hj
      have hbd' := (hterm a).2.2 (j + 1) hj_lt
      have hG' : (hpvStep evalTM (st, enc a)).getD st = st' := by simp [hstep]
      rw [← hst] at hbd
      rw [Function.iterate_succ_apply', ← hst] at hbd'
      rw [hG'] at hbd'
      refine ⟨2 * (c * t (enc a).length + c) + 2 - st'.1, ?_, j + 1, hj_lt,
        by rw [Function.iterate_succ_apply', ← hst, hG], rfl⟩
      rw [hn, hst'_eq]
      rw [hst'_eq] at hbd'
      dsimp only at hbd' ⊢
      omega)
    (fun a n st ⟨j, hj, hst, _⟩ hnone => by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hst
      · have his := (hterm a).2.1 j hlt
        rw [← hst, hnone] at his
        simp at his)
    (fun a n st ⟨j, hj, hst, _⟩ => by
      have hbd := (hterm a).2.2 j hj
      rw [← hst] at hbd
      exact hpvStep_budget_le ht hK_mul hev_len hbd.1 hbd.2.1 hbd.2.2)

private lemma hpvFinalDecide_inSpace :
    ComputableInSpaceWithOutput (fun st : ℕ × HPVRet => decide (st.2.endCPU.pc = 1))
      (encProd encNat encHPVRet) encBool
      fun st => (encProd encNat encHPVRet st).length := by
  have _ := budget_id (enc := encProd encNat encHPVRet) (.refl _)
  space

private lemma hpvLoop_inSpace {B : Basis} {α : Type} {enc : α ↪ List Bool}
    {r k c : ℕ} (hk : 0 < k) (p : Program B r) {evalTM : List Bool × ℕ → HPVRet}
    {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) {A : Set α}
    (hevalTM_space : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1))
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (hp : ∀ a : α, ∃ v m : ℕ, m ≤ c * t (enc a).length + c ∧ v ≤ 1 ∧ (v = 1 ↔ a ∈ A) ∧
      Executes (logWidth k (enc a).length) p (State.init ((enc a).map Bool.toNat)) v m ∧
      InputFits (logWidth k (enc a).length) ((enc a).map Bool.toNat)) :
    ∃ (f : α → Bool) (S_tot : ℕ),
      ComputableInSpaceWithOutput f enc encBool (fun a => S_tot * t (enc a).length + S_tot) ∧
      ∀ a, a ∈ A ↔ f a = true := by
  classical
  have hterm : ∀ a : α, ∃ N : ℕ,
      let G := fun st : ℕ × HPVRet => (hpvStep evalTM (st, enc a)).getD st
      hpvStep evalTM (G^[N] (1, evalTM (enc a, 1)), enc a) = none ∧
      (∀ j < N, (hpvStep evalTM (G^[j] (1, evalTM (enc a, 1)), enc a)).isSome = true) ∧
      ∀ j ≤ N, 1 ≤ (G^[j] (1, evalTM (enc a, 1))).1 ∧
        (G^[j] (1, evalTM (enc a, 1))).1 ≤ 2 * (c * t (enc a).length + c) + 2 ∧
        (G^[j] (1, evalTM (enc a, 1))).2 = evalTM (enc a, (G^[j] (1, evalTM (enc a, 1))).1) := by
    intro a
    obtain ⟨v, m, hm, _, _, hex, hfit⟩ := hp a
    exact hpvLoop_terminates hevalTM_eq (enc a) hm hex hfit
  let N_of (a : α) : ℕ := Classical.choose (hterm a)
  let finalSt (a : α) : ℕ × HPVRet :=
    ((fun st : ℕ × HPVRet => (hpvStep evalTM (st, enc a)).getD st)^[N_of a] (1, evalTM (enc a, 1)))
  have ⟨_, c_ev, _, hev_len⟩ := hevalTM_space
  obtain ⟨K_mul, hK_mul⟩ := hpvBudgetMax_mul_unit_le k (2 * c + 1) 1
  have hloop := hpvLoop_finalSt_inSpace hk ht hevalTM_space hev_len
    (fun n' T' hT' => hK_mul t n' T' (ht n') hT') N_of (fun a => Classical.choose_spec (hterm a))
  let decideA (a : α) : Bool := decide ((finalSt a).2.endCPU.pc = 1)
  have hdec : ComputableInSpaceWithOutput decideA enc encBool _ :=
    budget_comp_linear hpvFinalDecide_inSpace hloop
  refine ⟨decideA, k + (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) + 2,
    hdec.weaken ⟨1, fun a => ?_⟩, fun a => ?_⟩
  · have hlog_n : Nat.log2 (enc a).length ≤ t (enc a).length :=
      (Nat.log2_le_self _).trans (ht (enc a).length)
    have hlogw : logWidth k (enc a).length ≤ k * t (enc a).length + k := by
      have hlog : Nat.log 2 (enc a).length ≤ t (enc a).length := Nat.log2_eq_log_two ▸ hlog_n
      exact (Nat.mul_le_mul_left k (Nat.add_le_add_right hlog 1)).trans_eq (Nat.mul_succ k _)
    have hmul_s : (k + (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) + 2) * t (enc a).length =
        k * t (enc a).length + (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) * t (enc a).length +
          2 * t (enc a).length := by ring
    dsimp only
    omega
  · obtain ⟨v, m, _, _, hiff, hex, hfit⟩ := hp a
    have hspec := Classical.choose_spec (hterm a)
    have hbdN := hspec.2.2 (N_of a) le_rfl
    have hnone := hspec.1
    change hpvStep evalTM (finalSt a, enc a) = none at hnone
    unfold hpvStep at hnone
    by_cases hcond :
        ((finalSt a).2.ok && !(finalSt a).2.endCPU.faulted && (finalSt a).2.endCPU.halted) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have hev_spec := evalTM_of_executes hevalTM_eq hex hfit (finalSt a).1
      have hpc : (finalSt a).2.endCPU.pc = v := by
        rw [hbdN.2.2]
        exact hev_spec.2.2
          (by rw [← hbdN.2.2]; exact hcond.1.2)
          (by rw [← hbdN.2.2]; exact hcond.2)
      simpa only [decideA, decide_eq_true_eq, hpc] using hiff.symm
    · rw [ite_eq_right hcond] at hnone
      cases hnone

/-- **Hopcroft–Paul–Valiant simulation (`RAMTIME ⊆ DSPACE`).**
For every Word-RAM instruction basis `B` satisfying `LinearSpaceBasis B`, every binary encoding
`enc : α ↪ List Bool`, and every time bound `t : ℕ → ℕ` with `∀ n, n ≤ t n`,
`RAMTIME B enc t ⊆ DSPACE enc t`. -/
theorem RAMTIME_subset_DSPACE {B : Basis} (hB : LinearSpaceBasis B) {α : Type}
    {enc : α ↪ List Bool} {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    RAMTIME B enc t ⊆ DSPACE enc t := by
  rintro A ⟨c, k, hk, r, p, hp, _⟩
  obtain ⟨evalTM, hevalTM_space, hevalTM_eq⟩ := evalHPV_inSpace hB hk p
  have hp_inst : ∀ a : α, ∃ v m : ℕ, m ≤ c * t (enc a).length + c ∧ v ≤ 1 ∧ (v = 1 ↔ a ∈ A) ∧
      Executes (logWidth k (enc a).length) p (State.init ((enc a).map Bool.toNat)) v m ∧
      InputFits (logWidth k (enc a).length) ((enc a).map Bool.toNat) := by
    intro a
    set w := logWidth k (enc a).length
    have hw_pos : 0 < w := Nat.mul_pos hk (Nat.succ_pos _)
    have hfit : InputFits w ((enc a).map Bool.toNat) :=
      ⟨by rw [List.length_map]
          exact (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hk)),
       fun v hv => let ⟨b, _, hb⟩ := List.mem_map.mp hv
          hb ▸ (Bool.toNat_le b).trans_lt (Nat.one_lt_two_pow_iff.mpr hw_pos.ne')⟩
    obtain ⟨v, m, hex, hm, hv1, hiff⟩ := hp a w le_rfl hfit
    exact ⟨v, m, hm, hv1, hiff, hex, hfit⟩
  obtain ⟨f, S_tot, hf_space, hf_iff⟩ :=
    hpvLoop_inSpace hk p ht hevalTM_space (fun q => (hevalTM_eq q).1) hp_inst
  obtain ⟨time, C, hf_ts, _⟩ := hf_space
  refine mem_DSPACE_iff.mpr ⟨C * S_tot, C * S_tot + C, time,
    decidableInTimeAndSpace_iff.mpr ⟨f, hf_ts.mono (fun _ => le_rfl) fun a => ?_, hf_iff⟩⟩
  dsimp only
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]

end Cslib.WordRAM.HPV
