/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Turing
public import CslibFrontier.Computability.WordRAM.Randomized.Defs
public import CslibFrontier.Computability.GenericRAM.Simulation.Degree
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.WordRAM.Turing.Overhead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Finite randomized configurations, simulation step, and loop-state bounds

Defines the finite simulation configuration `FiniteRandCfg`, the fair-coin modular-sampling
simulator `runRandSim`, the clocked simulation loop state `LoopState` with its `enc_structure`
encoding `loopStateEnc`, deterministic step degree certificates (`detStepFinite_degree_*`), and
uniform bit-length bounds (`randCfgBound`, `loopBound`).

## Main definitions

* `Cslib.WordRAM.FiniteRandCfg`: finite simulation configuration (`faulted`, `running`, `halted`),
  preserving the `encSilentOption (encProd (encSilentOption encNat) (FiniteState.encoding
  B.encoding))` binary layout.
* `Cslib.WordRAM.detStepFinite`: deterministic non-`rand` step on a finite state.
* `Cslib.WordRAM.runRandSim`: fair-coin modular-sampling simulator replacing `ProbComp.unifFin n`
  with `ProbComp.sampleModNat (n.size + prec) (n + 1)`.
* `Cslib.WordRAM.LoopState`, `Cslib.WordRAM.loopStateEnc`: clocked simulation loop state and its
  binary encoding.
* `Cslib.WordRAM.randCfgBound`, `Cslib.WordRAM.loopBound`: uniform bit-length bounds across a
  clocked simulation run.

## Main results

* `Cslib.WordRAM.FiniteRandCfg.length_encoding_le`, `.running_degree`: encoding size and degree
  bounds for `FiniteRandCfg`.
* `Cslib.WordRAM.runRandSim_boundedIn`: preservation of word, label, and sparse-memory bounds
  along `runRandSim`.
* `Cslib.WordRAM.detStepFinite_degree_of_hasDegree`, `.detStepFinite_degree_of_polyTime`: degree
  certificates for the deterministic step function.
* `Cslib.WordRAM.length_loopStateEnc_le_add`, `Cslib.WordRAM.loopBound_le_mul`: encoded length
  bounds for `LoopState`.
-/

public section

namespace Cslib.WordRAM

open Turing.MultiTapeTM Cslib.GenericRAM Cslib.Probability

/-! ## Finite randomized configurations -/

section FiniteCfg

variable {B : Basis} {r : ℕ}

/-- View a finite Word-RAM state's registers and sparse memory as `WordRAM.Data`. -/
@[expose] def finiteToWordData (fs : FiniteState B.genericModel r) : Data r :=
  ⟨fs.regs, fun a => SparseMemory.read fs.default a fs.memory⟩

/-- View a finite Word-RAM state as a total `WordRAM.State`. -/
@[expose] def finiteToWordState (fs : FiniteState B.genericModel r) : State r :=
  ⟨fs.pc, finiteToWordData fs⟩

private theorem finiteToWordState_toGeneric (fs : FiniteState B.genericModel r) :
    (finiteToWordState fs).toGeneric B = fs.denote :=
  rfl

@[simp]
private theorem finiteToWordState_initState (words : List ℕ) :
    finiteToWordState (initState B r words) = State.init words := by
  ext <;> simp [finiteToWordState, finiteToWordData, initState, FiniteState.initConst,
    FiniteState.init, State.init, Data.init, read_initMemory]

/-- Finite simulation configuration for a randomized word RAM. -/
inductive FiniteRandCfg (B : Basis) (r : ℕ) where
  /-- Faulted execution state. -/
  | faulted
  /-- Active execution state with finite registers and sparse memory. -/
  | running (state : FiniteState B.genericModel r)
  /-- Halted configuration carrying scalar output `val` and final finite state. -/
  | halted (val : ℕ) (state : FiniteState B.genericModel r)

private def FiniteRandCfg.toOption :
    FiniteRandCfg B r ≃ Option (Option ℕ × FiniteState B.genericModel r) where
  toFun
    | .faulted => none
    | .running fs => some (none, fs)
    | .halted v fs => some (some v, fs)
  invFun
    | none => .faulted
    | some (none, fs) => .running fs
    | some (some v, fs) => .halted v fs
  left_inv cfg := by cases cfg <;> rfl
  right_inv opt := by rcases opt with _ | ⟨_ | v, fs⟩ <;> rfl

/-- Raw silent-option encoding underlying `FiniteRandCfg.encoding`. -/
noncomputable abbrev FiniteRandCfg.optEncoding (B : Basis) (r : ℕ) :
    Option (Option ℕ × FiniteState B.genericModel r) ↪ List Bool :=
  encSilentOption (encProd (encSilentOption encNat) (FiniteState.encoding B.encoding))

/-- Binary encoding of a finite randomized configuration, preserving the silent-option layout. -/
noncomputable def FiniteRandCfg.encoding (B : Basis) (r : ℕ) : FiniteRandCfg B r ↪ List Bool :=
  FiniteRandCfg.toOption.toEmbedding.trans (FiniteRandCfg.optEncoding B r)

@[simp]
theorem FiniteRandCfg.encoding_faulted :
    FiniteRandCfg.encoding B r .faulted = FiniteRandCfg.optEncoding B r none := by
  rfl

@[simp]
theorem FiniteRandCfg.encoding_running (fs : FiniteState B.genericModel r) :
    FiniteRandCfg.encoding B r (.running fs) =
      FiniteRandCfg.optEncoding B r (some (none, fs)) := by
  rfl

@[simp]
theorem FiniteRandCfg.encoding_halted (v : ℕ) (fs : FiniteState B.genericModel r) :
    FiniteRandCfg.encoding B r (.halted v fs) =
      FiniteRandCfg.optEncoding B r (some (some v, fs)) := by
  rfl

/-- Denotation of a finite randomized configuration as a total `WordRAM.RandCfg`. -/
@[expose] def FiniteRandCfg.denote : FiniteRandCfg B r → RandCfg r
  | .faulted => .faulted
  | .running fs => .running (finiteToWordState fs)
  | .halted v fs => .halted v (finiteToWordData fs)

@[simp]
theorem FiniteRandCfg.denote_running_initState (words : List ℕ) :
    (FiniteRandCfg.running (initState B r words)).denote = .running (State.init words) := by
  simp [FiniteRandCfg.denote]

/-- Totalized scalar output of a finite randomized configuration (`0` when not halted). -/
@[expose] def FiniteRandCfg.outputD : FiniteRandCfg B r → ℕ
  | .halted v _ => v
  | _ => 0

/-- Totalized scalar output of a `RandCfg` (`0` when not halted). -/
@[expose] def RandCfg.outputD : RandCfg r → ℕ
  | .halted v _ => v
  | _ => 0

@[simp]
theorem FiniteRandCfg.outputD_denote (cfg : FiniteRandCfg B r) :
    cfg.denote.outputD = cfg.outputD := by
  cases cfg <;> rfl

/-- Word, label, and sparse-memory bounds on a finite randomized configuration. -/
@[expose] def FiniteRandCfg.BoundedIn (w L E : ℕ) : FiniteRandCfg B r → Prop
  | .faulted => True
  | .running fs => WordBounded w fs ∧ fs.pc ≤ L ∧ (SparseMemory.entries fs.memory).length ≤ E
  | .halted v fs =>
    v < 2 ^ w ∧ WordBounded w fs ∧ fs.pc ≤ L ∧ (SparseMemory.entries fs.memory).length ≤ E

/-- Number of sparse-memory entries carried by a finite randomized configuration (`0` on fault). -/
@[expose] def FiniteRandCfg.entryCount : FiniteRandCfg B r → ℕ
  | .faulted => 0
  | .running fs => (SparseMemory.entries fs.memory).length
  | .halted _ fs => (SparseMemory.entries fs.memory).length

namespace Randomized

attribute [scoped simp] FiniteRandCfg.denote

end Randomized

/-- Every `BoundedIn w L E` configuration satisfies `BoundedIn w L cfg.entryCount` with
`cfg.entryCount ≤ E`. -/
theorem FiniteRandCfg.boundedIn_entryCount {w L E : ℕ} {cfg : FiniteRandCfg B r}
    (h : cfg.BoundedIn w L E) :
    cfg.BoundedIn w L cfg.entryCount ∧ cfg.entryCount ≤ E := by
  cases cfg <;> grind [FiniteRandCfg.BoundedIn, FiniteRandCfg.entryCount]

/-- Upper bound on the encoded bit length of any `FiniteRandCfg.BoundedIn w L E` state. -/
def randCfgBound (r L w E : ℕ) : ℕ :=
  2 * w + stateBound r L w E + 5

/-- Every bounded `FiniteRandCfg` encodes within `randCfgBound r L w E` bits. -/
theorem FiniteRandCfg.length_encoding_le {w L E : ℕ} {cfg : FiniteRandCfg B r}
    (h : cfg.BoundedIn w L E) :
    (FiniteRandCfg.encoding B r cfg).length ≤ randCfgBound r L w E := by
  cases cfg with
  | faulted => simp [FiniteRandCfg.encoding, FiniteRandCfg.toOption, randCfgBound]
  | running fs =>
    obtain ⟨hw, hpc, hE⟩ := h
    have hfs := hw.length_encoding_le hpc hE
    enc_len [FiniteRandCfg.encoding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      FiniteRandCfg.toOption, Equiv.coe_fn_mk, randCfgBound]
  | halted v fs =>
    obtain ⟨hv, hw, hpc, hE⟩ := h
    have hvn := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow hv
    have hfs := hw.length_encoding_le hpc hE
    enc_len [FiniteRandCfg.encoding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      FiniteRandCfg.toOption, Equiv.coe_fn_mk, randCfgBound]

/-- The encoded finite state fits inside its `FiniteRandCfg.running` encoding. -/
theorem FiniteRandCfg.length_state_le_running_encoding (fs : FiniteState B.genericModel r) :
    (FiniteState.encoding B.encoding fs).length ≤
      (FiniteRandCfg.encoding B r (.running fs)).length := by
  enc_len [FiniteRandCfg.encoding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    FiniteRandCfg.toOption, Equiv.coe_fn_mk]

/-- Wrapping a finite state in `FiniteRandCfg.running` has degree `(1, 1)`. -/
theorem FiniteRandCfg.running_degree :
    ComputableInDegree (FiniteRandCfg.running : FiniteState B.genericModel r → FiniteRandCfg B r)
      (FiniteState.encoding B.encoding) (FiniteRandCfg.encoding B r) 1 1 :=
  let encFS := FiniteState.encoding (r := r) B.encoding
  ((ComputableInDegree.optionSome (enc₁ := encProd (encSilentOption encNat) encFS)
    (enc := encSilentOption (encProd (encSilentOption encNat) encFS)).comp
    ((ComputableInDegree.const (none : Option ℕ)).prod
      (ComputableInDegree.id' (enc := encFS)))).mono (d' := 1) (e' := 1)).of_enc_eq fun _ => rfl

end FiniteCfg

/-! ## Finite-state transition, shared dispatch, and fair-coin simulation -/

section RandSim

open scoped Randomized

variable {B : Basis} {r : ℕ}

/-- Inspect whether `p` has a `.rand dst src` instruction at control label `pc`. -/
@[expose] def randAt (p : Program B r) (pc : ℕ) : Option (Fin r × Fin r) :=
  match p[pc]? with
  | some (.rand dst src) => some (dst, src)
  | _ => none

theorem randAt_eq_some_iff {p : Program B r} {pc : ℕ} {dst src : Fin r} :
    randAt p pc = some (dst, src) ↔ p[pc]? = some (.rand dst src) := by
  unfold randAt
  cases hp : p[pc]? with
  | none => simp
  | some instr => cases instr <;> simp

private def cfgOfResult (fs : FiniteState B.genericModel r) :
    FiniteState.Result B.genericModel r → FiniteRandCfg B r
  | none => .faulted
  | some (.inl fs') => .running fs'
  | some (.inr v) => .halted v fs

/-- Deterministic non-`rand` step on a finite state via `FiniteState.step w p.toGeneric fs`. -/
def detStepFinite (w : ℕ) (p : Program B r) (fs : FiniteState B.genericModel r) :
    FiniteRandCfg B r :=
  cfgOfResult fs (FiniteState.step w p.toGeneric fs)

theorem denote_detStepFinite {w : ℕ} {p : Program B r}
    {fs : FiniteState B.genericModel r} :
    (detStepFinite w p fs).denote =
      RandCfg.ofOutcome (finiteToWordData fs) (step w p (finiteToWordState fs)) := by
  have hstep : FiniteState.denoteResult (FiniteState.step w p.toGeneric fs) =
      Outcome.toGeneric B (step w p (finiteToWordState fs)) := by
    rw [FiniteState.denote_step, ← finiteToWordState_toGeneric, step_toGeneric]
  rcases hres : FiniteState.step w p.toGeneric fs with _ | fs' | v <;>
    cases hs : step w p (finiteToWordState fs) <;>
    simp_all [detStepFinite, cfgOfResult, RandCfg.ofOutcome,
      Outcome.toGeneric, FiniteState.denoteResult, ← (State.toGeneric_injective B).eq_iff,
      finiteToWordState_toGeneric]

/-- Fair-coin single step on `FiniteRandCfg`: replaces `ProbComp.unifFin n` with
`ProbComp.sampleModNat (n.size + prec) (n + 1)`. -/
@[expose] noncomputable def stepRandSim (w prec : ℕ) (p : Program B r) :
    FiniteRandCfg B r → ProbComp (FiniteRandCfg B r)
  | .running fs =>
    match randAt p fs.pc with
    | some (dst, src) =>
      if Fits w (fs.regs src) then do
        let k ← ProbComp.sampleModNat ((fs.regs src).size + prec) (fs.regs src + 1)
        pure (.running { fs.set dst k with pc := fs.pc + 1 })
      else pure .faulted
    | none => pure (detStepFinite w p fs)
  | cfg => pure cfg

/-- Shared fixed-program dispatch over instruction positions, calling `onRand dst src` at the first
`.rand` instruction with index matching `fs.pc`, and returning `fallback` otherwise. -/
@[expose] def randDispatchAt {γ : Type} (fs : FiniteState B.genericModel r) (fallback : γ)
    (onRand : Fin r → Fin r → γ) : Program B r → ℕ → γ
  | [], _ => fallback
  | .rand dst src :: rest, pos =>
    if fs.pc = pos then onRand dst src else randDispatchAt fs fallback onRand rest (pos + 1)
  | _ :: rest, pos => randDispatchAt fs fallback onRand rest (pos + 1)

private theorem randDispatchAt_eq_of_lt {γ : Type} (fs : FiniteState B.genericModel r)
    (fallback : γ) (onRand : Fin r → Fin r → γ) :
    ∀ (sub : Program B r) (pos : ℕ), fs.pc < pos →
      randDispatchAt fs fallback onRand sub pos = fallback
  | [], _, _ => rfl
  | instr :: rest, pos, hlt => by
    have hne : fs.pc ≠ pos := by omega
    cases instr <;> simp [randDispatchAt, hne,
      randDispatchAt_eq_of_lt fs fallback onRand rest (pos + 1) (by omega)]

private theorem randDispatchAt_eq {γ : Type} (fs : FiniteState B.genericModel r) (fallback : γ)
    (onRand : Fin r → Fin r → γ) (sub : Program B r) (pos : ℕ) (hle : pos ≤ fs.pc) :
    randDispatchAt fs fallback onRand sub pos =
      match sub[fs.pc - pos]? with
      | some (.rand dst src) => onRand dst src
      | _ => fallback := by
  induction sub generalizing pos with
  | nil => simp [randDispatchAt]
  | cons instr rest ih =>
    by_cases hpc : fs.pc = pos
    · subst hpc
      cases instr with
      | rand _ _ => simp [randDispatchAt]
      | op _ | jump _ | branch _ _ | halt _ =>
        simpa [randDispatchAt] using randDispatchAt_eq_of_lt fs fallback onRand rest (fs.pc + 1)
          (by omega)
    · have hsub : fs.pc - pos = fs.pc - (pos + 1) + 1 := by omega
      have hih := ih (pos + 1) (by omega)
      cases instr with
      | rand _ _ => simp only [randDispatchAt, hpc, ↓reduceIte, hsub, List.getElem?_cons_succ, hih]
      | op _ | jump _ | branch _ _ | halt _ =>
        simp only [randDispatchAt, hsub, List.getElem?_cons_succ, hih]

theorem randDispatchAt_zero_eq {γ : Type} (p : Program B r)
    (fs : FiniteState B.genericModel r) (fallback : γ) (onRand : Fin r → Fin r → γ) :
    randDispatchAt fs fallback onRand p 0 =
      match randAt p fs.pc with
      | some (dst, src) => onRand dst src
      | none => fallback := by
  rw [randDispatchAt_eq fs fallback onRand p 0 (Nat.zero_le _), Nat.sub_zero, randAt]
  cases p[fs.pc]? with
  | none => rfl
  | some instr => cases instr <;> rfl

/-- Number of fair coin bits required by one step of `stepRandSim`. -/
@[expose] def stepBitLen (w prec : ℕ) (p : Program B r) : FiniteRandCfg B r → ℕ
  | .running fs =>
    randDispatchAt fs 0
      (fun _ src => if Fits w (fs.regs src) then (fs.regs src).size + prec else 0) p 0
  | _ => 0

/-- Next finite randomized configuration produced by one step given its sampled coin word. -/
@[expose] def stepNextCfg (w : ℕ) (p : Program B r) (cfg : FiniteRandCfg B r) (bits : List Bool) :
    FiniteRandCfg B r :=
  match cfg with
  | .faulted => .faulted
  | .halted v fs => .halted v fs
  | .running fs =>
    randDispatchAt fs (detStepFinite w p fs) (fun dst src =>
      if Fits w (fs.regs src) then
        .running
          { fs.set dst (BitString.binaryValue bits % (fs.regs src + 1)) with pc := fs.pc + 1 }
      else .faulted) p 0

theorem stepRandSim_eq_map_sampleList (w prec : ℕ) (p : Program B r)
    (cfg : FiniteRandCfg B r) :
    stepRandSim w prec p cfg =
      stepNextCfg w p cfg <$> BitString.sampleList (stepBitLen w prec p cfg) := by
  cases cfg with
  | faulted | halted _ _ => simp [stepRandSim, stepNextCfg, stepBitLen, BitString.sampleList]
  | running fs =>
    change _ = (fun bits => stepNextCfg w p (.running fs) bits) <$> _
    simp only [stepRandSim, stepNextCfg, stepBitLen, randDispatchAt_zero_eq]
    rcases hr : randAt p fs.pc with _ | ⟨dst, src⟩
    · simp [BitString.sampleList]
    · by_cases hfit : Fits w (fs.regs src) <;>
        simp [hfit, BitString.sampleList, ProbComp.sampleModNat, ProbComp.sampleBinaryNat,
          Functor.map_map]

/-- Clocked `T`-step fair-coin simulation of `p` on `FiniteRandCfg`. -/
@[expose] noncomputable def runRandSim (w prec : ℕ) (p : Program B r) (T : ℕ)
    (cfg : FiniteRandCfg B r) : ProbComp (FiniteRandCfg B r) :=
  OracleComp.iterate T (stepRandSim w prec p) cfg

theorem stepRandSim_boundedIn {w prec E : ℕ} {p : Program B r}
    {cfg cfg' : FiniteRandCfg B r}
    (hcfg : cfg.BoundedIn w (labelBound p.toGeneric) E)
    (hmem : cfg' ∈ (stepRandSim w prec p cfg).support) :
    cfg'.BoundedIn w (labelBound p.toGeneric) (E + 1) := by
  cases cfg with
  | faulted =>
    supp_cases hmem [stepRandSim]
    trivial
  | halted v fs =>
    supp_cases hmem [stepRandSim]
    grind [FiniteRandCfg.BoundedIn]
  | running fs =>
    obtain ⟨hw, hpc, hE⟩ := hcfg
    rcases hr : randAt p fs.pc with _ | ⟨dst, src⟩
    · supp_cases hmem [stepRandSim, hr]
      rcases hst : FiniteState.step w p.toGeneric fs with _ | fs' | v <;>
        simp only [detStepFinite, cfgOfResult, hst, FiniteRandCfg.BoundedIn]
      · obtain ⟨hw', hpc'⟩ := hw.step hst
        exact ⟨hw', hpc', (FiniteState.length_entries_step_le hst).trans (by omega)⟩
      · exact ⟨hw.step_halt hst, hw, hpc, by omega⟩
    · by_cases hfit : Fits w (fs.regs src)
      · supp_cases hmem [stepRandSim, hr, hfit] with ⟨k, hk, rfl⟩
        have hk' : k ∈ (ProbComp.sampleModNat
            ((fs.regs src).size + prec) (fs.regs src + 1)).eval.support :=
          (ProbComp.support_eval _).symm ▸ hk
        have hklt : k < 2 ^ w :=
          (ProbComp.lt_of_mem_support_sampleModNat (Nat.succ_pos _) hk').trans_le
            (Nat.succ_le_of_lt (fits_iff.mp hfit))
        have hpc_lt : fs.pc < p.length :=
          (List.getElem?_eq_some_iff.mp (randAt_eq_some_iff.mp hr)).1
        have hpc' : fs.pc + 1 ≤ labelBound p.toGeneric := by
          simp only [labelBound, Program.length_toGeneric]
          omega
        exact ⟨(hw.set dst hklt).withPC _, hpc', hE.trans (Nat.le_succ _)⟩
      · supp_cases hmem [stepRandSim, hr, hfit]
        trivial

/-- Every outcome supported by `runRandSim` from a bounded state stays bounded with at most
`n` additional sparse-memory entries after `n` steps. -/
theorem runRandSim_boundedIn {w prec : ℕ} {p : Program B r} :
    ∀ {n E : ℕ} {cfg cfg' : FiniteRandCfg B r},
      cfg.BoundedIn w (labelBound p.toGeneric) E →
      cfg' ∈ (runRandSim w prec p n cfg).support →
      cfg'.BoundedIn w (labelBound p.toGeneric) (E + n)
  | 0, E, cfg, cfg', hcfg, hmem => by
    supp_cases hmem [runRandSim, OracleComp.iterate_zero]
    simpa using hcfg
  | n + 1, E, cfg, cfg', hcfg, hmem => by
    supp_cases hmem [runRandSim, OracleComp.iterate_succ_bind] with ⟨mid, hmid, hrest⟩
    have hres := runRandSim_boundedIn (stepRandSim_boundedIn hcfg hmid) hrest
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hres

end RandSim

/-! ## Clocked loop state, deterministic step degrees, and uniform length bounds -/

section LoopState

/-- Clocked simulation loop state carrying remaining instructions, word size, modular precision,
and current finite randomized configuration. -/
@[ext] structure LoopState (B : Basis) (r : ℕ) where
  /-- Remaining instructions to execute. -/
  remaining : ℕ
  /-- Word width parameter for overflow checks. -/
  width : ℕ
  /-- Modular sampling precision `prec`. -/
  prec : ℕ
  /-- Current finite randomized configuration. -/
  cfg : FiniteRandCfg B r

noncomputable section

/-- Binary encoding of `LoopState`: `remaining` in binary, `(width, prec)` in unary, and `cfg`
via `FiniteRandCfg.encoding`. -/
enc_structure loopStateEnc (B : Basis) (r : ℕ) : LoopState B r where
  remaining : encNat,
  width : encUnary,
  prec : encUnary,
  cfg : (FiniteRandCfg.encoding B r)

end

variable {B : Basis} {r : ℕ}

private theorem cfgOfResult_degree :
    ComputableInDegree
      (fun q : FiniteState B.genericModel r × FiniteState.Result B.genericModel r =>
        cfgOfResult q.1 q.2)
      (encProd (FiniteState.encoding B.encoding) (FiniteState.resultEncoding B.encoding))
      (FiniteRandCfg.encoding B r) 1 1 := by
  let encFS := FiniteState.encoding (r := r) B.encoding
  let encOpt := encSilentOption (encProd (encSilentOption encNat) encFS)
  have hLeft := (ComputableInDegree.optionSome
    (enc₁ := encProd (encSilentOption encNat) encFS) (enc := encOpt).comp
      ((ComputableInDegree.const (none : Option ℕ)).prod
        (ComputableInDegree.snd encFS encFS))).inO_one
  have hRight := (ComputableInDegree.optionSome
    (enc₁ := encProd (encSilentOption encNat) encFS) (enc := encOpt).comp
      ((ComputableInDegree.optionSome (enc₁ := encNat) (enc := encSilentOption encNat).comp
        (ComputableInDegree.snd encFS encNat)).prod (ComputableInDegree.fst encFS encNat))).inO_one
  have hOpt := Turing.MultiTapeTM.ComputableInOWithOutput.optionElimSnd
    (Turing.MultiTapeTM.ComputableInOWithOutput.const (encIn := encFS)
      (none : Option (Option ℕ × FiniteState B.genericModel r)))
    (Turing.MultiTapeTM.ComputableInOWithOutput.sumElimSnd hLeft hRight)
  have hMono : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun q : FiniteState B.genericModel r × Option (FiniteState B.genericModel r ⊕ ℕ) =>
        q.2.elim none (Sum.elim (fun fs' => some (none, fs')) (fun v => some (some v, q.1))))
      (encProd encFS (FiniteState.resultEncoding B.encoding)) encOpt
      (fun q => (encProd encFS (FiniteState.resultEncoding B.encoding) q).length + 1)
      (fun q => (encProd encFS (FiniteState.resultEncoding B.encoding) q).length + 1) := by
    refine hOpt.mono 4 (fun q => ?_) (fun q => ?_) <;>
    · rcases q with ⟨fs, _ | (fs' | v)⟩ <;>
        enc_len [encFS, Basis.encoding, encSilentOption, encOption, encSum,
          Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
          Function.Embedding.coeFn_mk]
  exact (hMono.computableInDegree ⟨1, fun _ => by simp⟩ ⟨1, fun _ => by simp⟩ le_rfl).of_enc_eq
    fun q => by rcases q with ⟨fs, _ | (_ | _)⟩ <;> rfl

/-- `detStepFinite` has time degree `max 3 d` and output degree `1` whenever the basis primitives
have degree `d`. -/
theorem detStepFinite_degree_of_hasDegree (N : B.genericModel.NativePrimitives B.encoding)
    (p : Program B r) {d : ℕ} (hN : N.HasDegree d) :
    ComputableInDegree (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r)
      (max 3 d) 1 := by
  have hc := FiniteState.stepCertificate_hasDegree B.encoding N p.toGeneric
    (hN.mono (le_max_right _ _)) (le_max_left 3 d)
  have hstep : ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => FiniteState.step q.1 p.toGeneric q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteState.resultEncoding B.encoding)
      (max 3 d) 1 :=
    ⟨((FiniteState.stepCertificate B.encoding N p.toGeneric).computes.computableInDegree
      hc.time hc.space le_rfl).1, hc.length⟩
  exact (cfgOfResult_degree.comp
    ((ComputableInDegree.snd encUnary (FiniteState.encoding B.encoding)).prod hstep)).mono.of_enc_eq
    fun _ => rfl

/-- `detStepFinite` has some concrete degree `(D, D)` with `D ≥ 3` whenever every checked basis
operation is computable in polynomial time. -/
theorem detStepFinite_degree_of_polyTime
    (hop : ∀ op : B.Op, Turing.MultiTapeTM.ComputableInPolyTime (B.genericModel.checkedOp op)
      encWidthOperands (encSilentOption encNat))
    (p : Program B r) :
    ∃ D ≥ 3, ComputableInDegree
      (fun q : ℕ × FiniteState B.genericModel r => detStepFinite q.1 p q.2)
      (encProd encUnary (FiniteState.encoding B.encoding)) (FiniteRandCfg.encoding B r) D D := by
  obtain ⟨D₀, e₀, hstep0⟩ := (FiniteState.step_polyTime B.encoding
    (B.nativePrimitivesOfPolyTime hop) p.toGeneric
    (B.nativePrimitivesOfPolyTime_isPolynomial hop)).exists_degree
  let D := max 3 (max D₀ e₀)
  have hstep := hstep0.mono (d' := D) (e' := D) (le_max_left D₀ e₀ |>.trans (le_max_right 3 _))
    (le_max_right D₀ e₀ |>.trans (le_max_right 3 _))
  exact ⟨D, le_max_left 3 _, (cfgOfResult_degree.comp
    ((ComputableInDegree.snd encUnary (FiniteState.encoding B.encoding)).prod hstep)).mono.of_enc_eq
    fun _ => rfl⟩

/-- Explicit uniform upper bound on the encoded bit length of `LoopState` throughout a `T`-step
run starting from at most `E` memory entries. -/
def loopBound (r L w prec E T : ℕ) : ℕ :=
  2 * (encNat T).length + 2 * w + 4 * prec + randCfgBound r L w (E + T) + 12

theorem loopBound_le (r L w prec E T : ℕ) :
    loopBound r L w prec E T ≤
      (2 * (encNat L).length + 4 * r + 14) * ((E + T + 1) * (w + 1)) +
        4 * w + 4 * prec + 2 * (encNat T).length + 17 := by
  have := stateBound_le r L w (E + T)
  grind [loopBound, randCfgBound]

/-- Monotonicity of `randCfgBound` in the sparse-memory entry bound `E`. -/
theorem randCfgBound_mono {r L w E E' : ℕ} (h : E ≤ E') :
    randCfgBound r L w E ≤ randCfgBound r L w E' := by
  simp only [randCfgBound, stateBound]
  gcongr

/-- `randCfgBound` at `E + T` fits within `loopBound`. -/
theorem randCfgBound_le_loopBound (r L w prec E T : ℕ) :
    randCfgBound r L w (E + T) ≤ loopBound r L w prec E T := by
  grind [loopBound]

/-- Monotonicity of `loopBound` in the initial sparse-memory entry bound `E`. -/
theorem loopBound_mono {r L w prec E E' T : ℕ} (h : E ≤ E') :
    loopBound r L w prec E T ≤ loopBound r L w prec E' T := by
  have := randCfgBound_mono (r := r) (L := L) (w := w) (Nat.add_le_add_right h T)
  grind [loopBound]

/-- Uniform step-bounded length estimate for `LoopState` throughout a `T`-step run. -/
theorem length_loopStateEnc_le_add {c n T w prec L E : ℕ} {cfg : FiniteRandCfg B r}
    (hc : c ≤ T) (hn : n ≤ T) (hcfg : cfg.BoundedIn w L (E + n)) :
    (loopStateEnc B r ⟨c, w, prec, cfg⟩).length ≤ loopBound r L w prec E T := by
  have hcl := length_encNat_mono hc
  have hcfgl := (FiniteRandCfg.length_encoding_le hcfg).trans
    (randCfgBound_mono (Nat.add_le_add_left hn E))
  enc_len [loopStateEnc_apply, loopStateEncFields, loopBound]

/-- Polynomial-time bound on `loopBound` in terms of `E + steps + 1`, `w + 1`, and `prec + 1`. -/
theorem loopBound_le_mul (p : Program B r) {words : List ℕ} (w steps prec : ℕ) :
    loopBound r (labelBound p.toGeneric) w prec (words.length + 1) steps ≤
      (4 * (encNat (labelBound p.toGeneric)).length + 8 * r + 45) *
        ((words.length + steps + 1) * (w + 1) + prec + 1) := by
  set X := (words.length + steps + 1) * (w + 1) + prec + 1
  set K₀ := 2 * (encNat (labelBound p.toGeneric)).length + 4 * r + 14
  have hlb := loopBound_le r (labelBound p.toGeneric) w prec (words.length + 1) steps
  have htlen := Turing.MultiTapeTM.length_encNat_le_self steps
  have hmul : (words.length + 1 + steps + 1) * (w + 1) ≤ 2 * X := by
    have : (words.length + 1 + steps + 1) * (w + 1) ≤
        (2 * (words.length + steps + 1)) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [X]
    nlinarith
  have hlin : 4 * w + 4 * prec + 2 * steps + 17 ≤ 17 * X := by
    dsimp only [X]
    nlinarith
  have := Nat.mul_le_mul_left K₀ hmul
  dsimp only [K₀] at this
  nlinarith

end LoopState

end Cslib.WordRAM
