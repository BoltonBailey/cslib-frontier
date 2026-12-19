/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree.FiniteCfg
public import CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree.Approx
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.WordRAM.Randomized.Turing.Degree.Iterate
import CslibFrontier.Computability.WordRAM.NativeDegree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option

/-!
# Step degree certificates and clocked fair-coin realization of `runRandSim`

Umbrella module re-exporting `Degree.FiniteCfg` and `Degree.Approx` and assembling the explicit
degree certificates for one randomized Word-RAM simulation step (`finiteRandCfg_outputD_degree`,
`extract_loop_degree`, `loopStepBitLen_degree`, `nextLoopWord_degree`) into the uniformly clocked
`ComputesInTimeOn` simulation theorem `runRandSim_computesInTimeOn`.

## Main results

* `Cslib.WordRAM.finiteRandCfg_outputD_degree`: degree-`(1, 1)` scalar output extraction.
* `Cslib.WordRAM.extract_loop_degree`: degree-`(1, 1)` projection of `FiniteRandCfg` observations
  from `LoopState`.
* `Cslib.WordRAM.runRandSim_computesInTimeOn`: uniformly clocked fair-coin `ComputesInTimeOn`
  simulation certificate on bounded `LoopState` configurations.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Cslib.GenericRAM Cslib.Probability

/-! ## Named-field degree certificates for `FiniteState`, `FiniteRandCfg`, and `LoopState` -/

section LoopStep

variable {B : Basis} {r : ℕ}

private theorem computableInDegree_of_hasDegree {α β : Type} {ei : α ↪ List Bool}
    {em : β ↪ List Bool} {f : α → β} {c : NativeCertificate f ei em} (hc : c.HasDegree 1) :
    ComputableInDegree f ei em 1 1 :=
  ⟨(c.computes.computableInDegree hc.time hc.space le_rfl).1, hc.length⟩

private theorem fsPack_degree :
    ComputableInDegree
      (fun (pc, regs, default, memory) =>
        ({ pc, regs, default, memory } : FiniteState B.genericModel r))
      (GenericRAM.FiniteState.Native.tupleEncoding B.encoding)
      (FiniteState.encoding B.encoding) 1 1 :=
  computableInDegree_of_hasDegree (c := GenericRAM.FiniteState.Native.pack B.encoding)
    (GenericRAM.NativeCertificate.linear_hasDegree _ le_rfl)

private theorem loopState_pack_degree {α : Type} {eα : α ↪ List Bool} {d e : ℕ}
    (_ : 1 ≤ e) (_ : e ≤ d) {rem w pr : α → ℕ} {c : α → FiniteRandCfg B r}
    (hrem : ComputableInDegree rem eα encNat d e)
    (hw : ComputableInDegree w eα encUnary d e)
    (hpr : ComputableInDegree pr eα encUnary d e)
    (hc : ComputableInDegree c eα (FiniteRandCfg.encoding B r) d e) :
    ComputableInDegree (fun a => (⟨rem a, w a, pr a, c a⟩ : LoopState B r))
      eα (loopStateEnc B r) d e :=
  ((loopStateEnc_mk_deg B r).comp (hrem.prod (hw.prod (hpr.prod hc)))).mono
    (d' := d) (e' := e) (by grind) (by grind)

private theorem prod_fs_fields_degree {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r =>
        (q.2.pc, q.2.regs, q.2.default, q.2.memory))
      (encProd eα (FiniteState.encoding B.encoding))
      (GenericRAM.FiniteState.Native.tupleEncoding B.encoding) 1 1 :=
  let c :=
    NativeCertificate.linear (ComputableInOWithOutput.snd eα (FiniteState.encoding B.encoding))
  computableInDegree_of_hasDegree (GenericRAM.FiniteState.Native.fields_hasDegree B.encoding c
    (GenericRAM.NativeCertificate.linear_hasDegree _ le_rfl))

private theorem prod_fs_pc_degree {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => q.2.pc)
      (encProd eα (FiniteState.encoding B.encoding)) encNat 1 1 :=
  ((ComputableInDegree.fst _ _).comp (prod_fs_fields_degree eα)).mono

private theorem prod_fs_regs_degree {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => q.2.regs)
      (encProd eα (FiniteState.encoding B.encoding)) (encPi encNat) 1 1 :=
  ((ComputableInDegree.fst _ _).comp ((ComputableInDegree.snd _ _).comp
    (prod_fs_fields_degree eα))).mono

private theorem prod_fs_dm_degree {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => (q.2.default, q.2.memory))
      (encProd eα (FiniteState.encoding B.encoding))
      (encProd encNat (SparseMemory.encoding encNat encNat)) 1 1 :=
  ((ComputableInDegree.snd _ _).comp ((ComputableInDegree.snd _ _).comp
    (prod_fs_fields_degree eα))).mono

private theorem prod_fs_reg_degree {α : Type} (eα : α ↪ List Bool) (src : Fin r) :
    ComputableInDegree (fun q : α × FiniteState B.genericModel r => q.2.regs src)
      (encProd eα (FiniteState.encoding B.encoding)) encNat 1 1 :=
  let c :=
    NativeCertificate.linear (ComputableInOWithOutput.snd eα (FiniteState.encoding B.encoding))
  computableInDegree_of_hasDegree (GenericRAM.FiniteState.Native.register_hasDegree B.encoding c src
    (GenericRAM.NativeCertificate.linear_hasDegree _ le_rfl))

private theorem prod_fs_fits_degree {α : Type} {eα : α ↪ List Bool}
    {w : α × FiniteState B.genericModel r → ℕ}
    (hw : ComputableInDegree w (encProd eα (FiniteState.encoding B.encoding)) encUnary 1 1)
    (src : Fin r) :
    ComputableInDegree
      (fun q : α × FiniteState B.genericModel r => decide (Fits (w q) (q.2.regs src)))
      (encProd eα (FiniteState.encoding B.encoding)) encBool 2 1 :=
  (fits_degree.comp (hw.prod (prod_fs_reg_degree eα src))).mono

/-- Non-faulted payload `(haltVal, fs)` of a `FiniteRandCfg B r` (`none` for running, `some v` for
halted with output `v`). -/
private structure OptCfgPayload (B : Basis) (r : ℕ) where
  /-- Halted output value (`none` while running). -/
  haltVal : Option ℕ
  /-- Underlying finite Word-RAM state. -/
  fs : FiniteState B.genericModel r

/-- Loop state paired with the fresh fair-coin bitstring sampled for one simulation step. -/
private structure LoopCoins (B : Basis) (r : ℕ) where
  /-- Current simulation loop state. -/
  state : LoopState B r
  /-- Fresh fair-coin bitstring for the step. -/
  coins : List Bool

noncomputable section

/-- Bit-for-bit encoding of `OptCfgPayload B r` matching `encProd (encSilentOption encNat)
(FiniteState.encoding B.encoding)`: framed optional `haltVal` followed by `fs`. -/
private enc_structure encOptCfgPayload (B : Basis) (r : ℕ) : OptCfgPayload B r where
  haltVal : (encSilentOption encNat),
  fs : (FiniteState.encoding (r := r) B.encoding)

/-- Bit-for-bit encoding of `LoopCoins B r` matching `encProd (loopStateEnc B r) encBits`: framed
`loopStateEnc B r` `state` followed by `encBits` `coins`. -/
private enc_structure encLoopCoins (B : Basis) (r : ℕ) : LoopCoins B r where
  state : (loopStateEnc B r),
  coins : encBits

end

private def toOptCfg : FiniteRandCfg B r → Option (OptCfgPayload B r)
  | .faulted => none
  | .running fs => some ⟨none, fs⟩
  | .halted v fs => some ⟨some v, fs⟩

private theorem enc_toOptCfg_eq (cfg : FiniteRandCfg B r) :
    encSilentOption (encOptCfgPayload B r) (toOptCfg cfg) = FiniteRandCfg.encoding B r cfg := by
  cases cfg <;> simp only [toOptCfg, FiniteRandCfg.encoding_faulted, FiniteRandCfg.encoding_running,
    FiniteRandCfg.encoding_halted, encSilentOption_none, encSilentOption_some,
    encOptCfgPayload_apply, encOptCfgPayloadFields]

private theorem loopCoins_width_degree :
    ComputableInDegree
      (fun q : LoopCoins B r × FiniteState B.genericModel r => q.1.state.width)
      (encProd (encLoopCoins B r) (FiniteState.encoding B.encoding)) encUnary 1 1 :=
  ((loopStateEnc_width_deg B r).comp
    ((encLoopCoins_state_deg B r).comp (.fst (encLoopCoins B r) _))).mono

private theorem optCfg_haltVal_deg {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × OptCfgPayload B r => q.2.haltVal)
      (encProd eα (encOptCfgPayload B r)) (encSilentOption encNat) 1 1 :=
  ((encOptCfgPayload_haltVal_deg B r).comp (ComputableInDegree.snd eα _)).mono

private theorem optCfg_fs_deg {α : Type} (eα : α ↪ List Bool) :
    ComputableInDegree (fun q : α × OptCfgPayload B r => q.2.fs)
      (encProd eα (encOptCfgPayload B r)) (FiniteState.encoding B.encoding) 1 1 :=
  ((encOptCfgPayload_fs_deg B r).comp (ComputableInDegree.snd eα _)).mono

/-- Totalized scalar output `FiniteRandCfg.outputD` has degree `(1, 1)`. -/
theorem finiteRandCfg_outputD_degree :
    ComputableInDegree (FiniteRandCfg.outputD (B := B) (r := r))
      (FiniteRandCfg.encoding B r) encNat 1 1 := by
  let encP := encOptCfgPayload B r
  have hInner : ComputableInDegree
      (fun q : FiniteRandCfg B r × OptCfgPayload B r => q.2.haltVal.getD 0)
      (encProd (FiniteRandCfg.encoding B r) encP) encNat 1 1 :=
    (ComputableInDegree.optionElim_le (encC := encNat) (d := 1) (e := 1)
      (body := fun (_ : FiniteRandCfg B r × OptCfgPayload B r) (v : ℕ) => v)
      (optCfg_haltVal_deg _) (ComputableInDegree.const 0)
      (ComputableInDegree.snd _ encNat) (by decide) (by decide)).of_enc_eq
      fun q => by rcases q with ⟨_, ⟨_ | v, _⟩⟩ <;> rfl
  have hOuter : ComputableInDegree
      (fun cfg : FiniteRandCfg B r => (toOptCfg cfg).elim 0 (fun p => p.haltVal.getD 0))
      (FiniteRandCfg.encoding B r) encNat 1 1 :=
    ComputableInDegree.optionElim_le (encC := encNat) (d := 1) (e := 1)
      (body := fun (_ : FiniteRandCfg B r) (p : OptCfgPayload B r) => p.haltVal.getD 0)
      (((ComputableInDegree.id' (enc := encSilentOption encP)).of_encIn_eq toOptCfg
        (fun cfg => (enc_toOptCfg_eq cfg).symm)).of_enc_eq fun _ => rfl)
      (ComputableInDegree.const 0) hInner (by decide) (by decide)
  exact hOuter.of_enc_eq fun cfg => by cases cfg <;> rfl

/-- Extract any `(1, 1)` `FiniteRandCfg` observation from `LoopState`. -/
theorem extract_loop_degree {γ : Type} {encOut : γ ↪ List Bool}
    {ext : FiniteRandCfg B r → γ}
    (hext : ComputableInDegree ext (FiniteRandCfg.encoding B r) encOut 1 1) :
    ComputableInDegree (fun s : LoopState B r => ext s.cfg) (loopStateEnc B r) encOut 1 1 :=
  (hext.comp (loopStateEnc_cfg_deg B r)).mono

/-- Single shared degree theorem for `randDispatchAt`: given a fallback computation and uniform
per-instruction `.rand` branch handler, `randDispatchAt` has degree `(D, e)`. -/
private theorem randDispatchAt_degree {α γ : Type} {eα : α ↪ List Bool} {eγ : γ ↪ List Bool}
    {D e : ℕ} (hD : 1 ≤ D)
    {fallback : α × FiniteState B.genericModel r → γ}
    (hfb : ComputableInDegree fallback (encProd eα (FiniteState.encoding B.encoding)) eγ D e)
    {onRand : Fin r → Fin r → α × FiniteState B.genericModel r → γ}
    (honRand : ∀ dst src,
      ComputableInDegree (onRand dst src) (encProd eα (FiniteState.encoding B.encoding)) eγ D e)
    (sub : Program B r) (pos : ℕ) :
    ComputableInDegree
      (fun q : α × FiniteState B.genericModel r =>
        randDispatchAt q.2 (fallback q) (fun dst src => onRand dst src q) sub pos)
      (encProd eα (FiniteState.encoding B.encoding)) eγ D e := by
  have hpc := prod_fs_pc_degree (B := B) (r := r) eα
  induction sub generalizing pos with
  | nil => exact hfb
  | cons instr rest ih =>
    cases instr with
    | rand dst src =>
      have hcondEq : ComputableInDegree
          (fun q : α × FiniteState B.genericModel r => decide (q.2.pc = pos))
          (encProd eα (FiniteState.encoding B.encoding)) encBool 1 1 :=
        (ComputableInDegree.natEq.comp (hpc.prod (ComputableInDegree.const pos))).mono
      exact (ComputableInDegree.ite_le hcondEq (honRand dst src) (ih (pos + 1))
        (by omega) (by omega)).of_enc_eq fun q => by simp [randDispatchAt]
    | op _ | jump _ | branch _ _ | halt _ => exact ih (pos + 1)

private theorem randBitLenAux_degree (p : Program B r) :
    ComputableInDegree
      (fun q : LoopState B r × FiniteState B.genericModel r =>
        randDispatchAt q.2 0
          (fun _ src => if Fits q.1.width (q.2.regs src) then (q.2.regs src).size + q.1.prec else 0)
          p 0)
      (encProd (loopStateEnc B r) (FiniteState.encoding B.encoding)) encUnary 2 1 := by
  let encL := loopStateEnc B r
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encIn := encProd encL encFS
  have hw : ComputableInDegree (fun q : LoopState B r × FiniteState B.genericModel r => q.1.width)
      encIn encUnary 1 1 :=
    ((loopStateEnc_width_deg B r).comp (ComputableInDegree.fst encL encFS)).mono
  have hp : ComputableInDegree (fun q : LoopState B r × FiniteState B.genericModel r => q.1.prec)
      encIn encUnary 1 1 :=
    ((loopStateEnc_prec_deg B r).comp (ComputableInDegree.fst encL encFS)).mono
  refine randDispatchAt_degree (by omega)
    ((ComputableInDegree.const (encIn := encIn) (encMid := encUnary) 0).mono (d' := 2) (e' := 1))
    (fun _ src => ?_) p 0
  have hsize : ComputableInDegree
      (fun q : LoopState B r × FiniteState B.genericModel r => (q.2.regs src).size)
      encIn encUnary 1 1 :=
    ComputableInDegree.natSizeUnary_le (prod_fs_reg_degree encL src) le_rfl le_rfl
  exact (ComputableInDegree.ite_le (prod_fs_fits_degree hw src)
    (ComputableInDegree.unaryAdd hsize hp (d := 1) (e := 1) (by omega) (by omega))
    (ComputableInDegree.const 0) (by omega) (by omega)).of_enc_eq fun q => by simp

private theorem loopStepBitLen_degree (p : Program B r) :
    ComputableInDegree
      (fun s : LoopState B r =>
        if decide (s.remaining = 0) then 0 else stepBitLen s.width s.prec p s.cfg)
      (loopStateEnc B r) encUnary 2 1 := by
  let encL := loopStateEnc B r
  let encP := encOptCfgPayload B r
  have hrem0 : ComputableInDegree (fun s : LoopState B r => decide (s.remaining = 0))
      encL encBool 1 1 :=
    (ComputableInDegree.natIsZero.comp (loopStateEnc_remaining_deg B r)).mono
  have hopt : ComputableInDegree (fun s : LoopState B r => toOptCfg s.cfg)
      encL (encSilentOption encP) 1 1 :=
    (loopStateEnc_cfg_deg B r).of_enc_eq fun s => enc_toOptCfg_eq s.cfg
  have hbody : ComputableInDegree
      (fun q : LoopState B r × OptCfgPayload B r =>
        q.2.haltVal.elim
          (randDispatchAt q.2.fs 0 (fun _ src =>
            if Fits q.1.width (q.2.fs.regs src) then (q.2.fs.regs src).size + q.1.prec else 0) p 0)
          (fun _ => 0))
      (encProd encL encP) encUnary 2 1 :=
    ComputableInDegree.optionElim_le (d := 2) (e := 1) (optCfg_haltVal_deg encL)
      (((randBitLenAux_degree p).comp
        ((ComputableInDegree.fst encL encP).prod (optCfg_fs_deg encL))).mono (d' := 2) (e' := 1))
      (ComputableInDegree.const 0) (by grind) (by grind)
  have hstep' : ComputableInDegree
      (fun s : LoopState B r =>
        (toOptCfg s.cfg).elim 0
          (fun x => x.haltVal.elim
            (randDispatchAt x.fs 0 (fun _ src =>
              if Fits s.width (x.fs.regs src) then (x.fs.regs src).size + s.prec else 0) p 0)
            (fun _ => 0)))
      encL encUnary 2 1 :=
    ComputableInDegree.optionElim_le (d := 2) (e := 1) hopt (ComputableInDegree.const 0) hbody
      (by grind) (by grind)
  have hstep : ComputableInDegree (fun s : LoopState B r => stepBitLen s.width s.prec p s.cfg)
      encL encUnary 2 1 :=
    hstep'.of_enc_eq fun s => by cases s.cfg <;> simp [stepBitLen, toOptCfg]
  exact ComputableInDegree.ite_le hrem0 (ComputableInDegree.const 0) hstep (by omega) (by omega)

private theorem randStepBranch_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (dst src : Fin r) :
    ComputableInDegree
      (fun q : LoopCoins B r × FiniteState B.genericModel r =>
        if Fits q.1.state.width (q.2.regs src) then
          .running { q.2.set dst (BitString.binaryValue q.1.coins % (q.2.regs src + 1)) with
            pc := q.2.pc + 1 }
        else .faulted)
      (encProd (encLoopCoins B r) (FiniteState.encoding B.encoding))
      (FiniteRandCfg.encoding B r) D e := by
  let encLC := encLoopCoins B r
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hbits := ((encLoopCoins_coins_deg B r).comp (.fst encLC encFS)).mono (d' := 1) (e' := 1)
  have hval := (ComputableInDegree.binary_mod.comp
    ((ComputableInDegree.binaryValue.comp hbits).prod
      ((ComputableInDegree.natSucc.comp (prod_fs_reg_degree encLC src)).mono
        (d' := 1) (e' := 1)))).mono (d' := 2) (e' := 1)
  have hupd := ((((ComputableInOWithOutput.pi_update encNat dst).computableInDegree
      ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl :
        ComputableInDegree _ _ _ 1 1)).comp ((prod_fs_regs_degree encLC).prod hval)).mono
    (d' := 2) (e' := 1)
  have hfs' := (fsPack_degree.comp
    (((ComputableInDegree.natSucc.comp (prod_fs_pc_degree encLC)).mono (d' := 1) (e' := 1)).prod
      (hupd.prod (prod_fs_dm_degree encLC)))).mono (d' := 2) (e' := 1)
  have hrun := (FiniteRandCfg.running_degree.comp hfs').mono (d' := 2) (e' := 1)
  exact (ComputableInDegree.ite_le (prod_fs_fits_degree loopCoins_width_degree src) hrun
    (ComputableInDegree.const .faulted) (by omega) (by omega)).of_enc_eq
    fun _ => by simp [FiniteState.set, Function.comp_apply]

private theorem loopStepHalted_degree :
    ComputableInDegree
      (fun ((_, payload), v) => (FiniteRandCfg.halted v payload.fs : FiniteRandCfg B r))
      (encProd (encProd (encLoopCoins B r) (encOptCfgPayload B r)) encNat)
      (FiniteRandCfg.encoding B r) 1 1 :=
  let encFS := FiniteState.encoding (r := r) B.encoding
  ((ComputableInDegree.optionSome
    (enc₁ := encProd (encSilentOption encNat) encFS)
    (enc := encSilentOption (encProd (encSilentOption encNat) encFS)).comp
    ((ComputableInDegree.optionSome (enc₁ := encNat) (enc := encSilentOption encNat).comp
      (ComputableInDegree.snd _ encNat)).prod
      ((optCfg_fs_deg (encLoopCoins B r)).comp (ComputableInDegree.fst _ encNat)))).mono
    (d' := 1) (e' := 1) (by grind) (by grind)).of_enc_eq fun ((_, _), _) => by
      dsimp only [Function.comp_apply]
      rw [FiniteRandCfg.encoding_halted]

private theorem loopStepBody_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree
      (fun q : LoopCoins B r × OptCfgPayload B r =>
        q.2.haltVal.elim
          (randDispatchAt q.2.fs (detStepFinite q.1.state.width p q.2.fs) (fun dst src =>
            if Fits q.1.state.width (q.2.fs.regs src) then
              .running { q.2.fs.set dst (BitString.binaryValue q.1.coins % (q.2.fs.regs src + 1))
                with pc := q.2.fs.pc + 1 }
            else .faulted) p 0)
          (fun v => (.halted v q.2.fs : FiniteRandCfg B r)))
      (encProd (encLoopCoins B r) (encOptCfgPayload B r))
      (FiniteRandCfg.encoding B r) D e := by
  let encLC := encLoopCoins B r
  let encP := encOptCfgPayload B r
  let encFS := FiniteState.encoding (r := r) B.encoding
  have hdet' : ComputableInDegree
      (fun q : LoopCoins B r × FiniteState B.genericModel r =>
        detStepFinite q.1.state.width p q.2)
      (encProd encLC encFS) (FiniteRandCfg.encoding B r) D e :=
    (hdet.comp (loopCoins_width_degree.prod (.snd encLC encFS))).mono (by grind) (by grind)
  have hdisp : ComputableInDegree
      (fun q : LoopCoins B r × FiniteState B.genericModel r =>
        randDispatchAt q.2 (detStepFinite q.1.state.width p q.2) (fun dst src =>
          if Fits q.1.state.width (q.2.regs src) then
            .running { q.2.set dst (BitString.binaryValue q.1.coins % (q.2.regs src + 1)) with
              pc := q.2.pc + 1 }
          else .faulted) p 0)
      (encProd encLC encFS) (FiniteRandCfg.encoding B r) D e :=
    randDispatchAt_degree (by omega) hdet' (randStepBranch_degree hD he) p 0
  exact ComputableInDegree.optionElim_le (d := D) (e := e) (optCfg_haltVal_deg encLC)
    ((hdisp.comp ((ComputableInDegree.fst encLC encP).prod (optCfg_fs_deg encLC))).mono
      (d' := D) (e' := e) (by grind) (by grind))
    loopStepHalted_degree (by grind) (by grind)

private theorem loopStepNextCfg_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree
      (fun q : LoopState B r × List Bool => stepNextCfg q.1.width p q.1.cfg q.2)
      (encProd (loopStateEnc B r) encBits) (FiniteRandCfg.encoding B r) D e := by
  let encLC := encLoopCoins B r
  let encP := encOptCfgPayload B r
  have hopt : ComputableInDegree (fun q : LoopCoins B r => toOptCfg q.state.cfg)
      encLC (encSilentOption encP) 1 1 :=
    (((loopStateEnc_cfg_deg B r).comp (encLoopCoins_state_deg B r)).mono
      (d' := 1) (e' := 1)).of_enc_eq fun q => enc_toOptCfg_eq q.state.cfg
  have hstep : ComputableInDegree
      (fun q : LoopCoins B r =>
        (toOptCfg q.state.cfg).elim (FiniteRandCfg.faulted : FiniteRandCfg B r)
          (fun x => x.haltVal.elim
            (randDispatchAt x.fs (detStepFinite q.state.width p x.fs) (fun dst src =>
              if Fits q.state.width (x.fs.regs src) then
                .running { x.fs.set dst (BitString.binaryValue q.coins % (x.fs.regs src + 1)) with
                  pc := x.fs.pc + 1 }
              else .faulted) p 0)
            (fun v => (.halted v x.fs : FiniteRandCfg B r))))
      encLC (FiniteRandCfg.encoding B r) D e :=
    ComputableInDegree.optionElim_le (d := D) (e := e) hopt
      (ComputableInDegree.const (FiniteRandCfg.faulted : FiniteRandCfg B r))
      (loopStepBody_degree hD he p hdet) (by grind) (by grind)
  exact (hstep.of_encIn_eq (fun q : LoopState B r × List Bool => LoopCoins.mk q.1 q.2)
    fun _ => rfl).of_enc_eq fun q => by
      dsimp only [Function.comp_apply]
      cases q.1.cfg <;> simp [stepNextCfg, toOptCfg]

private theorem nextLoopWord_degree {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ComputableInDegree (fun q : LoopState B r × List Bool => nextLoopWord p q)
      (encProd (loopStateEnc B r) encBits) encBits D e := by
  let encL := loopStateEnc B r
  let hs := ComputableInDegree.fst encL encBits
  have hrem := ((loopStateEnc_remaining_deg B r).comp hs).mono (d' := 1) (e' := 1)
  have hc0 := (ComputableInDegree.natIsZero.comp hrem).mono (d' := 1) (e' := 1)
  have hc1 := (ComputableInDegree.natSub.comp (hrem.prod (ComputableInDegree.const 1))).mono
    (d' := 1) (e' := 1)
  have hw := ((loopStateEnc_width_deg B r).comp hs).mono (d' := 1) (e' := 1)
  have hp := ((loopStateEnc_prec_deg B r).comp hs).mono (d' := 1) (e' := 1)
  have hpack := loopState_pack_degree (B := B) (r := r) he heD hc1.mono hw.mono hp.mono
    (loopStepNextCfg_degree hD he p hdet)
  have hword : ComputableInDegree
      (fun q : LoopState B r × List Bool =>
        loopStateEnc B r ⟨q.1.remaining - 1, q.1.width, q.1.prec,
          stepNextCfg q.1.width p q.1.cfg q.2⟩)
      (encProd encL encBits) encBits D e := hpack.of_enc_eq fun _ => rfl
  exact (ComputableInDegree.ite_le hc0 (ComputableInDegree.const []) hword
    (by omega) (by omega)).of_enc_eq fun q => by simp [nextLoopWord, Function.comp_apply]

/-- Uniformly clocked `T`-step fair-coin `ComputesInTimeOn` realization of `runRandSim` on
bounded `LoopState` values. -/
theorem runRandSim_computesInTimeOn {D e : ℕ} (hD : 3 ≤ D) (he : 1 ≤ e) (heD : e ≤ D)
    (p : Program B r) (hdet : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D e) :
    ∃ C : ℕ, ComputesInTimeOn
      ((Function.Embedding.subtype fun s : LoopState B r =>
          s.cfg.BoundedIn s.width (labelBound p.toGeneric) s.cfg.entryCount).trans
        (loopStateEnc B r))
      (loopStateEnc B r)
      (fun s => C * (s.val.remaining + 1) *
        (loopBound r (labelBound p.toGeneric) s.val.width s.val.prec
          s.val.cfg.entryCount s.val.remaining + s.val.width + s.val.prec + 1) ^ D)
      (fun s => (fun cfg => ⟨0, s.val.width, s.val.prec, cfg⟩) <$>
        runRandSim s.val.width s.val.prec p s.val.remaining s.val.cfg) :=
  runRandSim_loop_computesInTimeOn hD p (loopStepBitLen_degree p)
    (nextLoopWord_degree hD he heD p hdet)

end LoopStep

end Cslib.WordRAM
