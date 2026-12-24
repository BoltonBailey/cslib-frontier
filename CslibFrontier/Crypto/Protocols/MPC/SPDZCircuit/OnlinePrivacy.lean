/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Triples
import CslibFrontier.Foundations.Data.Fin.NeZero
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.PMFSwap

/-!
# Passive Online-Phase SPDZ Circuit Simulation and Opened-Mask Uniformity

This module proves exact passive online-phase transcript privacy for arbitrary arithmetic circuits
over `ZMod q` ([DamgardPastroSmartZakarias2012], online phase Fig. 1):

* `map_authCircuitOnlineTraceOf_eq_simWith`: for any proper coalition `I ≠ Finset.univ` and any
  static additive multiplication shifts `mulShifts`, the pre-opening online trace
  (`corruptTriples`, all parties' honest mask-opening shares `mulMsgs`, and `corruptOutputs`) is
  exactly simulated by `spdzOnlineTraceSimWith` from `corruptInputs` and `mulShifts` alone.
* `eval_spdzOnlineReal_eq_sim`: for passive honest openings (`mulShifts = 0`, `outShifts = 0`),
  the joint view `AuthCircuitOnlineView C I` (including `publicOutputs`) equals `spdzOnlineSim`
  running only on corrupt input shares and `C.eval`.
* `eval_openedMasks_eq_uniform`: specializing `eval_spdzOnlineReal_eq_sim` to `I = ∅` shows that
  the full vector of opened Beaver mask pairs `(ε_g, ρ_g)` is exactly uniform on
  `(ProgramMulGate C.program → ZMod q × ZMod q)` and independent of all secret inputs, `alpha`,
  and intermediate wires.

## Implementation notes

* **Deterministic replay factoring (`realProgramState_eq_evalSimProgram`):** on triples with
  `HasZeroDelta`, the real corrupt view and all multiplication mask messages are a deterministic
  function (`evalSimProgram`) of `corruptInputs`, the corrupt triple slices `triplesI`, and the
  honest parties' mask shares `realMsgsCompl`. Compiled execution replaces `CorruptAuthShare`
  operations and `evalSimProgram` via `@[csimp]` with materialized `Vector`-backed
  implementations (`evalSimProgramImpl`) avoiding exponential closure trees.
* **Gate-by-gate product-measure induction (`eval_extractSimInputs_eq`):** inducing on
  `p : Program (arithSignature (ZMod q)) inCount size` decomposes `ProgramMulGate (p.gate line)`
  via private equivalences `progMulGateNoMulEquiv` (for `.const`/`.add`) or `progMulGateMulEquiv`
  (for `.mul`). At each `.mul` gate, `map_sampleAuthTriple_restrict_mask_eq_uniform` replaces the
  new triple's corrupt slice and honest mask shares by fresh independent uniform draws, and
  `pmf_swap` reorders the independent draws to match the simulator's `PMF.pi` product.
* **Uniformity of opened masks (`eval_openedMasks_eq_uniform`):** follows by summing `mulMsgs`
  across all `m` parties under `I = ∅` in a 3-step `calc` chain via `eval_spdzOnlineReal_eq_sim`
  and `PMF.uniformOfFintype_map_sum`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitOnlineView`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitOnlineView.ofResult`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineReal`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineSim`: passive corrupt-view type, real online
  transcript experiment, and proper-coalition simulator.
* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitOnlineTrace`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.authCircuitOnlineTraceOf`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzOnlineTraceSimWith`: pre-opening online-phase trace and
  static-shift simulator reused by active simulation with abort.

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzOnlineReal`: `PMF.map` characterization of
  `spdzOnlineReal`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.map_authCircuitOnlineTraceOf_eq_simWith`: exact simulation of
  pre-opening online traces under static multiplication shifts.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzOnlineReal_eq_sim`: exact proper-coalition passive
  online simulation.
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_openedMasks_eq_uniform`: exact uniformity and
  input-independence of all opened Beaver mask pairs.

## References

* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC

/-! ### Corrupt-coalition local algebra (internal replay primitives) -/

section LocalAlgebra

variable {q m : ℕ}

/-- Precomputed membership partition of `Fin m` into `I` and `Iᶜ` for `O(m)` share
materialization across all gates. -/
private def mkPartyDec {m : ℕ} (I : Finset (Fin m)) :
    Vector ({j : Fin m // j ∈ I} ⊕ {j : Fin m // j ∈ Iᶜ}) m :=
  Vector.ofFn fun j =>
    if hj : j ∈ I then .inl ⟨j, hj⟩ else .inr ⟨j, Finset.mem_compl.mpr hj⟩

namespace CorruptAuthShare

private def ofPartyDec {I : Finset (Fin m)}
    (partyDec : Vector ({j : Fin m // j ∈ I} ⊕ {j : Fin m // j ∈ Iᶜ}) m)
    (delta : ZMod q) (vals macs : I → ZMod q) : CorruptAuthShare I q :=
  let v : Vector (ZMod q) m := Vector.ofFn fun j =>
    match partyDec[j] with
    | .inl idx => vals idx
    | .inr _ => 0
  let g : Vector (ZMod q) m := Vector.ofFn fun j =>
    match partyDec[j] with
    | .inl idx => macs idx
    | .inr _ => 0
  ⟨delta, fun i => v[i.val], fun i => g[i.val]⟩

private theorem ofPartyDec_eq {I : Finset (Fin m)}
    (delta : ZMod q) (vals macs : I → ZMod q) :
    ofPartyDec (mkPartyDec I) delta vals macs = ⟨delta, vals, macs⟩ := by
  refine CorruptAuthShare.ext rfl (funext fun ⟨j, hj⟩ => ?_) (funext fun ⟨j, hj⟩ => ?_) <;>
    simp [ofPartyDec, mkPartyDec]

/-- Corrupt coalition slice of the public constant share `c`. -/
@[expose] def constShare (I : Finset (Fin m)) (c : ZMod q) : CorruptAuthShare I q where
  delta := -c
  valShares i := if i.val.val = 0 then c else 0
  macShares _ := 0

/-- Add two corrupt-coalition authenticated shares componentwise. -/
@[expose] def add {I : Finset (Fin m)} (s₁ s₂ : CorruptAuthShare I q) : CorruptAuthShare I q where
  delta := s₁.delta + s₂.delta
  valShares i := s₁.valShares i + s₂.valShares i
  macShares i := s₁.macShares i + s₂.macShares i

/-- Materialized `Vector`-backed compiler implementation of `CorruptAuthShare.add`. -/
def addVecImpl {I : Finset (Fin m)} (s₁ s₂ : CorruptAuthShare I q) : CorruptAuthShare I q :=
  ofPartyDec (mkPartyDec I) (s₁.delta + s₂.delta)
    (fun i => s₁.valShares i + s₂.valShares i)
    (fun i => s₁.macShares i + s₂.macShares i)

/-- Compiled code replaces `CorruptAuthShare.add` with `CorruptAuthShare.addVecImpl`, preventing
binary closure trees over `I → ZMod q`. -/
@[csimp] theorem add_eq_addVecImpl : @CorruptAuthShare.add = @CorruptAuthShare.addVecImpl :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    (ofPartyDec_eq ..).symm

/-- Scale a corrupt-coalition authenticated share by a public constant `c`. -/
@[expose] def smul {I : Finset (Fin m)} (c : ZMod q) (s : CorruptAuthShare I q) :
    CorruptAuthShare I q where
  delta := c * s.delta
  valShares i := c * s.valShares i
  macShares i := c * s.macShares i

/-- Materialized `Vector`-backed compiler implementation of `CorruptAuthShare.smul`. -/
def smulVecImpl {I : Finset (Fin m)} (c : ZMod q) (s : CorruptAuthShare I q) :
    CorruptAuthShare I q :=
  ofPartyDec (mkPartyDec I) (c * s.delta) (fun i => c * s.valShares i) (fun i => c * s.macShares i)

/-- Compiled code replaces `CorruptAuthShare.smul` with `CorruptAuthShare.smulVecImpl`. -/
@[csimp] theorem smul_eq_smulVecImpl : @CorruptAuthShare.smul = @CorruptAuthShare.smulVecImpl :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    (ofPartyDec_eq ..).symm

/-- Add a public constant `e` to a corrupt-coalition authenticated share. -/
@[expose] def addConst {I : Finset (Fin m)} (e : ZMod q) (s : CorruptAuthShare I q) :
    CorruptAuthShare I q where
  delta := s.delta - e
  valShares i := if i.val.val = 0 then s.valShares i + e else s.valShares i
  macShares := s.macShares

/-- Materialized `Vector`-backed compiler implementation of `CorruptAuthShare.addConst`. -/
def addConstVecImpl {I : Finset (Fin m)} (e : ZMod q) (s : CorruptAuthShare I q) :
    CorruptAuthShare I q :=
  ofPartyDec (mkPartyDec I) (s.delta - e)
    (fun i => if i.val.val = 0 then s.valShares i + e else s.valShares i)
    s.macShares

/-- Compiled code replaces `CorruptAuthShare.addConst` with `CorruptAuthShare.addConstVecImpl`. -/
@[csimp] theorem addConst_eq_addConstVecImpl :
    @CorruptAuthShare.addConst = @CorruptAuthShare.addConstVecImpl :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    (ofPartyDec_eq ..).symm

/-- Local online Beaver multiplication gate formula on corrupt-coalition shares given opened masks
`d` and `e`. -/
@[expose] def mulOnline {I : Finset (Fin m)}
    (sa sb sc : CorruptAuthShare I q) (d e : ZMod q) : CorruptAuthShare I q :=
  addConst (d * e) (add (add (smul e sa) (smul d sb)) sc)

/-- Single-pass materialized `Vector`-backed compiler implementation of
`CorruptAuthShare.mulOnline`. -/
def mulOnlineVecImpl {I : Finset (Fin m)}
    (sa sb sc : CorruptAuthShare I q) (d e : ZMod q) : CorruptAuthShare I q :=
  ofPartyDec (mkPartyDec I) (((e * sa.delta + d * sb.delta) + sc.delta) - d * e)
    (fun i =>
      let base := (e * sa.valShares i + d * sb.valShares i) + sc.valShares i
      if i.val.val = 0 then base + d * e else base)
    (fun i => (e * sa.macShares i + d * sb.macShares i) + sc.macShares i)

/-- Compiled code replaces `CorruptAuthShare.mulOnline` with
`CorruptAuthShare.mulOnlineVecImpl`. -/
@[csimp] theorem mulOnline_eq_mulOnlineVecImpl :
    @CorruptAuthShare.mulOnline = @CorruptAuthShare.mulOnlineVecImpl := by
  funext q m I sa sb sc d e
  rw [mulOnlineVecImpl, ofPartyDec_eq]
  rfl

private theorem ofAuthShare_constShare (I : Finset (Fin m)) (c : ZMod q) :
    ofAuthShare I (SPDZ.constShare q m c) = constShare I c := by
  have hdef : (default : AuthShare q m) = ⟨0, 0, 0⟩ := rfl
  ext i <;> simp [ofAuthShare, SPDZ.constShare, AuthShare.addConst, constShare, hdef]

end CorruptAuthShare

namespace CorruptAuthTriple

/-- Project the `a` component of a corrupt Beaver triple slice as a zero-`δ` `CorruptAuthShare`. -/
@[expose] def aShare {I : Finset (Fin m)} (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.aVal, tr.aMac⟩

/-- Project the `b` component of a corrupt Beaver triple slice as a zero-`δ` `CorruptAuthShare`. -/
@[expose] def bShare {I : Finset (Fin m)} (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.bVal, tr.bMac⟩

/-- Project the `c` component of a corrupt Beaver triple slice as a zero-`δ` `CorruptAuthShare`. -/
@[expose] def cShare {I : Finset (Fin m)} (tr : CorruptAuthTriple I q) : CorruptAuthShare I q :=
  ⟨0, tr.cVal, tr.cMac⟩

end CorruptAuthTriple

end LocalAlgebra

/-! ### Online view types, real experiment, and simulators -/

section OnlineViews

variable {q m inCount outCount : ℕ}

/-- Passive online-phase view for coalition `I` and public outputs of `C`: records corrupt
Beaver triple shares (`corruptTriples`), all parties' broadcast multiplication-mask opening shares
(`mulMsgs`), corrupt final output shares (`corruptOutputs`), and reconstructed public outputs
(`publicOutputs`), omitting honest output-opening shares, the `MACCheck` transcript, and corrupt
MAC key shares. -/
@[ext] structure AuthCircuitOnlineView
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupted parties' Beaver triple shares at every multiplication gate. -/
  corruptTriples : ProgramMulGate C.program → CorruptAuthTriple I q
  /-- All parties' broadcast masked-opening pairs `(d_{g,j}, e_{g,j})` at every multiplication
  gate. -/
  mulMsgs : ProgramMulGate C.program → Fin m → ZMod q × ZMod q
  /-- Corrupted parties' final output shares. -/
  corruptOutputs : Fin outCount → CorruptAuthShare I q
  /-- Reconstructed public circuit outputs. -/
  publicOutputs : Fin outCount → ZMod q

/-- Extract coalition `I`'s passive online-phase view from Beaver triples `triples` and circuit
evaluation result `res`. -/
@[expose] def AuthCircuitOnlineView.ofResult
    {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    (I : Finset (Fin m))
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (res : AuthCircuitResult C m) : AuthCircuitOnlineView C I where
  corruptTriples g := (triples g).restrict I
  mulMsgs g j := ((res.dShares g).valShares j, (res.eShares g).valShares j)
  corruptOutputs j := CorruptAuthShare.ofAuthShare I (res.outputShares j)
  publicOutputs := res.openedOutputs

/-- Real SPDZ online transcript distribution for circuit `C`, proper coalition `I`, global MAC
key `alpha`, and input shares `inputs`. -/
@[expose] noncomputable def spdzOnlineReal [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ProbComp (AuthCircuitOnlineView C I) := do
  let triples ← sampleCircuitTriples q m C alpha
  return AuthCircuitOnlineView.ofResult I triples (evalAuthCircuit C inputs triples)

/-- Characterization of `ProbComp.eval (spdzOnlineReal C I alpha inputs)` as a `PMF.map` over
`sampleCircuitTriples q m C alpha`. -/
theorem eval_spdzOnlineReal [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ProbComp.eval (spdzOnlineReal C I alpha inputs) =
      (ProbComp.eval (sampleCircuitTriples q m C alpha)).map fun triples =>
        AuthCircuitOnlineView.ofResult I triples (evalAuthCircuit C inputs triples) := by
  simp only [spdzOnlineReal, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- Simulate one arithmetic gate on coalition `I`'s local shares using corrupt triple slice
`triple`, honest-party mask shares `msgsCompl`, and multiplication opening shift `shift`. -/
@[expose] def simGate {I : Finset (Fin m)}
    (op : ArithOp (ZMod q))
    (args : Fin op.arity → CorruptAuthShare I q)
    (triple : op = .mul → CorruptAuthTriple I q)
    (msgsCompl : op = .mul → ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
    (shift : op = .mul → ZMod q × ZMod q) :
    CorruptAuthShare I q × (op = .mul → Fin m → ZMod q × ZMod q) :=
  match op with
  | .const c => (CorruptAuthShare.constShare I c, fun h => nomatch h)
  | .add => (CorruptAuthShare.add (args 0) (args 1), fun h => nomatch h)
  | .mul =>
    let trI := triple rfl
    let compl := msgsCompl rfl
    let sh := shift rfl
    let msgs : Fin m → ZMod q × ZMod q := fun j =>
      if hj : j ∈ I then
        ((args 0).valShares ⟨j, hj⟩ - trI.aVal ⟨j, hj⟩,
         (args 1).valShares ⟨j, hj⟩ - trI.bVal ⟨j, hj⟩)
      else
        compl ⟨j, Finset.mem_compl.mpr hj⟩
    let openSum := ∑ j : Fin m, msgs j
    (CorruptAuthShare.mulOnline trI.aShare trI.bShare trI.cShare
        (openSum.fst + sh.fst) (openSum.snd + sh.snd),
      fun _ => msgs)

/-- Deterministic gate-by-gate online replay of coalition `I`'s wire shares and broadcast
multiplication-mask messages from `corruptIn`, corrupt triple slices `triplesI`, honest mask
shares `msgsCompl`, and static multiplication shifts `shifts`. -/
@[expose] def evalSimProgram {I : Finset (Fin m)} :
    {size : ℕ} → (p : Program (arithSignature (ZMod q)) inCount size) →
    (Fin inCount → CorruptAuthShare I q) →
    (ProgramMulGate p → CorruptAuthTriple I q) →
    (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) →
    (ProgramMulGate p → ZMod q × ZMod q) →
    (Fin size → CorruptAuthShare I q) × (ProgramMulGate p → Fin m → ZMod q × ZMod q)
  | 0, .empty, _, _, _, _ => (Fin.elim0, fun g => g.val.elim0)
  | _ + 1, .gate p line, corruptIn, triplesI, msgsCompl, shifts =>
    let prior := evalSimProgram p corruptIn
      (triplesI ∘ ProgramMulGate.castSucc line)
      (msgsCompl ∘ ProgramMulGate.castSucc line)
      (shifts ∘ ProgramMulGate.castSucc line)
    let args : Fin line.op.arity → CorruptAuthShare I q :=
      fun s => Wire.elim corruptIn prior.fst (line.wires s)
    let step := simGate line.op args
      (fun hk => triplesI (ProgramMulGate.last p hk))
      (fun hk => msgsCompl (ProgramMulGate.last p hk))
      (fun hk => shifts (ProgramMulGate.last p hk))
    (Fin.lastCases step.fst prior.fst, fun g =>
      Fin.lastCases
        (motive := fun k => ((p.gate line).lines k).op = .mul → Fin m → ZMod q × ZMod q)
        (fun h => step.snd ((congrArg Line.op (Program.lines_gate_last p line)).symm.trans h))
        (fun j h => prior.snd
          ⟨j, (congrArg Line.op (Program.lines_gate_castSucc p line j)).symm.trans h⟩)
        g.val g.property)

/-- Single-pass topological simulator replay producing materialized corrupt shares and broadcast
multiplication-mask vectors in `O(m * |I| + size * m)` time. -/
private def evalSimProgramVec {I : Finset (Fin m)} {origSize : ℕ}
    (pOrig : Program (arithSignature (ZMod q)) inCount origSize)
    (partyDec : Vector ({j : Fin m // j ∈ I} ⊕ {j : Fin m // j ∈ Iᶜ}) m)
    (corruptIn : Fin inCount → CorruptAuthShare I q)
    (triplesI : ProgramMulGate pOrig → CorruptAuthTriple I q)
    (msgsCompl : ProgramMulGate pOrig → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)
    (shifts : ProgramMulGate pOrig → ZMod q × ZMod q) :
    {s : ℕ} → (p : Program (arithSignature (ZMod q)) inCount s) →
    (hs : s ≤ origSize) →
    (∀ j : Fin s, (p.lines j).op = (pOrig.lines ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩).op) →
    Vector (CorruptAuthShare I q) s × Vector (Fin m → ZMod q × ZMod q) s
  | 0, .empty, _, _ => (#v[], #v[])
  | k + 1, .gate p line, hs, hinv =>
    let (shares, msgs) := evalSimProgramVec pOrig partyDec corruptIn triplesI msgsCompl shifts p
      (Nat.le_of_succ_le hs) fun j => by
        have h := hinv j.castSucc
        simpa only [Program.lines_gate_castSucc, Line.mapWires_op, Fin.val_castSucc] using h
    let readWire (w : Wire inCount k) : CorruptAuthShare I q := Wire.elim corruptIn shares.get w
    match line with
    | ⟨.const c, _⟩ =>
      (shares.push (CorruptAuthShare.constShare I c), msgs.push (fun _ => (0, 0)))
    | ⟨.add, wires⟩ =>
      let a := readWire (wires 0)
      let b := readWire (wires 1)
      let sh := CorruptAuthShare.ofPartyDec partyDec (a.delta + b.delta)
        (fun i => a.valShares i + b.valShares i)
        (fun i => a.macShares i + b.macShares i)
      (shares.push sh, msgs.push (fun _ => (0, 0)))
    | ⟨.mul, wires⟩ =>
      have hg : (pOrig.lines ⟨k, hs⟩).op = .mul := by
        have h := hinv (Fin.last k)
        simp only [Program.lines_gate_last, Line.mapWires_op, Fin.val_last] at h
        exact h.symm
      let g : ProgramMulGate pOrig := ⟨⟨k, hs⟩, hg⟩
      let trI := triplesI g
      let compl := msgsCompl g
      let sh := shifts g
      let a := readWire (wires 0)
      let b := readWire (wires 1)
      let msgsVec : Vector (ZMod q × ZMod q) m := Vector.ofFn fun j =>
        match partyDec[j] with
        | .inl idx => (a.valShares idx - trI.aVal idx, b.valShares idx - trI.bVal idx)
        | .inr idx => compl idx
      let openSum := ∑ j : Fin m, msgsVec[j.val]
      let d := openSum.fst + sh.fst
      let e := openSum.snd + sh.snd
      let outShare := CorruptAuthShare.ofPartyDec partyDec (-(d * e))
        (fun i =>
          let base := (e * trI.aVal i + d * trI.bVal i) + trI.cVal i
          if i.val.val = 0 then base + d * e else base)
        (fun i => (e * trI.aMac i + d * trI.bMac i) + trI.cMac i)
      (shares.push outShare, msgs.push fun j => msgsVec[j.val])

private theorem sum_simMsgsVec_eq {I : Finset (Fin m)}
    (a b : CorruptAuthShare I q) (trI : CorruptAuthTriple I q)
    (compl : (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) :
    (∑ idx : Fin m, (Vector.ofFn fun j : Fin m =>
      match (mkPartyDec I)[j] with
      | .inl i => (a.valShares i - trI.aVal i, b.valShares i - trI.bVal i)
      | .inr i => compl i)[idx.val]) =
      ∑ idx : Fin m,
        if hidx : idx ∈ I then
          (a.valShares ⟨idx, hidx⟩ - trI.aVal ⟨idx, hidx⟩,
           b.valShares ⟨idx, hidx⟩ - trI.bVal ⟨idx, hidx⟩)
        else compl ⟨idx, Finset.mem_compl.mpr hidx⟩ := by
  refine Finset.sum_congr rfl fun idx _ => ?_
  by_cases hidx : idx ∈ I <;> simp [mkPartyDec, hidx]

private theorem evalSimProgramVec_spec {I : Finset (Fin m)} {origSize : ℕ}
    (pOrig : Program (arithSignature (ZMod q)) inCount origSize)
    (corruptIn : Fin inCount → CorruptAuthShare I q)
    (triplesI : ProgramMulGate pOrig → CorruptAuthTriple I q)
    (msgsCompl : ProgramMulGate pOrig → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)
    (shifts : ProgramMulGate pOrig → ZMod q × ZMod q) :
    ∀ {s : ℕ} (p : Program (arithSignature (ZMod q)) inCount s)
      (hs : s ≤ origSize)
      (hinv : ∀ j : Fin s,
        (p.lines j).op = (pOrig.lines ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩).op),
      let vec := evalSimProgramVec pOrig (mkPartyDec I) corruptIn triplesI
        msgsCompl shifts p hs hinv
      let spec := evalSimProgram p corruptIn
        (fun g => triplesI ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
          (hinv g.val).symm.trans g.property⟩)
        (fun g => msgsCompl ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
          (hinv g.val).symm.trans g.property⟩)
        (fun g => shifts ⟨⟨g.val.val, Nat.lt_of_lt_of_le g.val.isLt hs⟩,
          (hinv g.val).symm.trans g.property⟩)
      (∀ k : Fin s, vec.fst[k.val] = spec.fst k) ∧
        (∀ g : ProgramMulGate p, vec.snd[g.val.val] = spec.snd g)
  | 0, .empty, _, _ => ⟨fun k => k.elim0, fun g => g.val.elim0⟩
  | k + 1, .gate p line, hs, hinv => by
    have hinv' : ∀ j : Fin k,
        (p.lines j).op =
          (pOrig.lines ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hs)⟩).op :=
      fun j => by
        have h := hinv j.castSucc
        simpa only [Program.lines_gate_castSucc, Line.mapWires_op, Fin.val_castSucc] using h
    obtain ⟨ihFst, ihSnd⟩ := evalSimProgramVec_spec pOrig corruptIn triplesI msgsCompl shifts p
      (Nat.le_of_succ_le hs) hinv'
    have hfstEq : (evalSimProgramVec pOrig (mkPartyDec I) corruptIn triplesI msgsCompl shifts p
        (Nat.le_of_succ_le hs) hinv').fst.get = _ := funext ihFst
    rcases line with ⟨op, wires⟩
    refine ⟨fun j => ?_, fun ⟨j, hj⟩ => ?_⟩
    · cases j using Fin.lastCases with
      | cast j' =>
        cases op <;> simpa [evalSimProgramVec, evalSimProgram, Function.comp_def,
          ProgramMulGate.castSucc, Vector.getElem_push_lt j'.isLt] using ihFst j'
      | last =>
        cases op with
        | const c => simp [evalSimProgramVec, evalSimProgram, simGate, Vector.getElem_push_eq]
        | add =>
          simp only [evalSimProgramVec, evalSimProgram, simGate, Vector.getElem_push_eq,
            Fin.val_last, Fin.lastCases_last, CorruptAuthShare.ofPartyDec_eq, hfstEq,
            Function.comp_def, ProgramMulGate.castSucc]
          rfl
        | mul =>
          simp only [evalSimProgramVec, evalSimProgram, simGate, Vector.getElem_push_eq,
            Fin.val_last, Fin.lastCases_last, CorruptAuthShare.ofPartyDec_eq, hfstEq,
            Function.comp_def, ProgramMulGate.castSucc, ProgramMulGate.last, sum_simMsgsVec_eq]
          refine CorruptAuthShare.ext ?_ (funext fun ⟨idx, hidx⟩ => ?_)
            (funext fun ⟨idx, hidx⟩ => ?_) <;>
            simp [CorruptAuthShare.mulOnline, CorruptAuthShare.addConst,
              CorruptAuthShare.add, CorruptAuthShare.smul, CorruptAuthTriple.aShare,
              CorruptAuthTriple.bShare, CorruptAuthTriple.cShare]
    · cases j using Fin.lastCases with
      | cast j' =>
        have hpj : (p.lines j').op = .mul := by simpa [Program.lines_gate_castSucc] using hj
        cases op <;> simpa [evalSimProgramVec, evalSimProgram, Function.comp_def,
          ProgramMulGate.castSucc, Vector.getElem_push_lt j'.isLt] using ihSnd ⟨j', hpj⟩
      | last =>
        cases op with
        | const _ => simp [Program.lines_gate_last] at hj
        | add => simp [Program.lines_gate_last] at hj
        | mul =>
          simp only [evalSimProgramVec, evalSimProgram, simGate, Vector.getElem_push_eq,
            Fin.val_last, Fin.lastCases_last, hfstEq, Function.comp_def,
            ProgramMulGate.castSucc, ProgramMulGate.last]
          funext idx
          by_cases hidx : idx ∈ I <;> simp [mkPartyDec, hidx]

/-- Materialized `Vector`-backed compiler implementation of `evalSimProgram`, avoiding nested
`Fin.lastCases` and unmemoized `CorruptAuthShare` closure trees. -/
def evalSimProgramImpl {I : Finset (Fin m)}
    {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
    (corruptIn : Fin inCount → CorruptAuthShare I q)
    (triplesI : ProgramMulGate p → CorruptAuthTriple I q)
    (msgsCompl : ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)
    (shifts : ProgramMulGate p → ZMod q × ZMod q) :
    (Fin size → CorruptAuthShare I q) × (ProgramMulGate p → Fin m → ZMod q × ZMod q) :=
  let res := evalSimProgramVec p (mkPartyDec I) corruptIn triplesI msgsCompl shifts p le_rfl
    fun _ => rfl
  (res.fst.get, fun g => res.snd[g.val.val])

/-- Compiled code replaces `evalSimProgram` with `evalSimProgramImpl`. -/
@[csimp] theorem evalSimProgram_eq_evalSimProgramImpl :
    @evalSimProgram = @evalSimProgramImpl := by
  funext q m inCount I size p corruptIn triplesI msgsCompl shifts
  obtain ⟨hfst, hsnd⟩ := evalSimProgramVec_spec p corruptIn triplesI msgsCompl shifts p le_rfl
    fun _ => rfl
  exact Prod.ext (funext fun k => (hfst k).symm) (funext fun g => (hsnd g).symm)

/-- Online-phase simulator for proper coalition `I`: given ONLY `corruptInputs` (`I`'s shares and
public modifiers) and `publicOutputs`, samples uniform corrupt triple shares and uniform honest
party masked-opening shares `msgsCompl`, and replays `I`'s local share computation without any
access to honest parties' input shares or MAC key `alpha`. -/
@[expose] noncomputable def spdzOnlineSim [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (corruptInputs : Fin inCount → CorruptAuthShare I q)
    (publicOutputs : Fin outCount → ZMod q) :
    ProbComp (AuthCircuitOnlineView C I) := do
  let triplesI ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate C.program) => ProbComp.uniform (CorruptAuthTriple I q))
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate C.program) =>
      ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram C.program corruptInputs triplesI msgsCompl (fun _ => (0, 0))
  return
    { corruptTriples := triplesI
      mulMsgs := simRes.snd
      corruptOutputs := fun j => Wire.elim corruptInputs simRes.fst (C.outputs j)
      publicOutputs := publicOutputs }

/-- Pre-opening online-phase trace for coalition `I` (omitting `publicOutputs`), reused by both
passive simulation and active simulation with abort. -/
@[ext] structure AuthCircuitOnlineTrace
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupted parties' Beaver triple shares at every multiplication gate. -/
  corruptTriples : ProgramMulGate C.program → CorruptAuthTriple I q
  /-- All parties' honest masked-opening share pairs `(d_{g,j}, e_{g,j})` at every multiplication
  gate (before adding `mulShifts`). -/
  mulMsgs : ProgramMulGate C.program → Fin m → ZMod q × ZMod q
  /-- Corrupted parties' final output shares. -/
  corruptOutputs : Fin outCount → CorruptAuthShare I q

/-- Extract the corrupt online trace from an evaluation `evalAuthCircuitWith` with `mulShifts`. -/
@[expose] def authCircuitOnlineTraceOf
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    AuthCircuitOnlineTrace C I :=
  let res := evalAuthCircuitWith C inputs triples mulShifts (fun _ => 0)
  { corruptTriples := fun g => (triples g).restrict I
    mulMsgs := fun g j => ((res.dShares g).valShares j, (res.eShares g).valShares j)
    corruptOutputs := fun j => CorruptAuthShare.ofAuthShare I (res.outputShares j) }

/-- Simulated pre-opening online-phase trace for coalition `I` under additive multiplication shifts
`mulShifts`, depending only on `corruptInputs` and `mulShifts`. -/
@[expose] noncomputable def spdzOnlineTraceSimWith [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (corruptInputs : Fin inCount → CorruptAuthShare I q)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    ProbComp (AuthCircuitOnlineTrace C I) := do
  let triplesI ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate C.program) => ProbComp.uniform (CorruptAuthTriple I q))
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate C.program) =>
      ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram C.program corruptInputs triplesI msgsCompl mulShifts
  return
    { corruptTriples := triplesI
      mulMsgs := simRes.snd
      corruptOutputs := fun j => Wire.elim corruptInputs simRes.fst (C.outputs j) }

end OnlineViews

/-! ### Product-measure and multiplication-gate index equivalences -/

section IndexEquivalences

private theorem pi_sumEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : Type*} [Finite α] (p : PMF α) (e : κ ⊕ Unit ≃ ι) :
    (PMF.pi fun _ : ι => p) =
      (PMF.pi fun _ : κ => p).bind fun fk =>
        p.map fun fx => fun i => Sum.elim fk (fun _ => fx) (e.symm i) := by
  have hunit : (PMF.pi fun _ : Unit => p) = p.map fun fx (_ : Unit) => fx := by
    ext f
    rw [PMF.pi_apply, Fintype.prod_unique,
      Cslib.Probability.PMF.map_apply_eq_of_unique p (a₀ := f ()) rfl fun _ _ h => congrFun h ()]
  have h := congrArg (PMF.map fun (ab : (κ → α) × (Unit → α)) i =>
      Sum.elim ab.fst ab.snd (e.symm i)) (PMF.pi_map_sumPiEquivProdPi fun _ : κ ⊕ Unit => p)
  rw [PMF.map_comp, PMF.map_bind] at h
  have hfn : ((fun (ab : (κ → α) × (Unit → α)) i => Sum.elim ab.fst ab.snd (e.symm i)) ∘
      Equiv.sumPiEquivProdPi fun _ : κ ⊕ Unit => α) = fun b i => b (e.symm i) := by
    funext b i
    cases hs : e.symm i <;> simp [hs, Equiv.sumPiEquivProdPi]
  rw [hfn, PMF.pi_map_comp_equiv] at h
  simpa only [hunit, PMF.map_comp, Function.comp_def] using h

private theorem pi_isEmpty {ι α : Type*} [Fintype ι] [IsEmpty ι] [Finite α] (d : PMF α) :
    (PMF.pi fun _ : ι => d) = PMF.pure isEmptyElim := by
  ext f
  have hf : f = isEmptyElim := Subsingleton.elim _ _
  subst hf
  simp [PMF.pi_apply]

section MulGateHelpers

variable {q inCount size : ℕ}

private theorem mulLine_wire_eq
    (l₁ l₂ : Line (arithSignature (ZMod q)) inCount size) (hl : l₁ = l₂)
    (h₁ : l₁.op = .mul) (h₂ : l₂.op = .mul) (i : Fin 2) :
    l₁.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity h₁.symm) i) =
      l₂.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity h₂.symm) i) := by
  subst hl
  rfl

private theorem mulLeftWire_castSucc
    {p : Program (arithSignature (ZMod q)) inCount size}
    (line : Line (arithSignature (ZMod q)) inCount size) (g : ProgramMulGate p) :
    mulLeftWire (ProgramMulGate.castSucc line g) = (mulLeftWire g).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_castSucc p line g.val)
    (ProgramMulGate.castSucc line g).property (by simpa [Line.mapWires_op] using g.property) 0

private theorem mulRightWire_castSucc
    {p : Program (arithSignature (ZMod q)) inCount size}
    (line : Line (arithSignature (ZMod q)) inCount size) (g : ProgramMulGate p) :
    mulRightWire (ProgramMulGate.castSucc line g) = (mulRightWire g).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_castSucc p line g.val)
    (ProgramMulGate.castSucc line g).property (by simpa [Line.mapWires_op] using g.property) 1

private theorem mulLeftWire_last
    (p : Program (arithSignature (ZMod q)) inCount size)
    {line : Line (arithSignature (ZMod q)) inCount size} (hmul : line.op = .mul) :
    mulLeftWire (ProgramMulGate.last p hmul) =
      (line.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity hmul.symm) 0)).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_last p line)
    (ProgramMulGate.last p hmul).property (by simpa [Line.mapWires_op] using hmul) 0

private theorem mulRightWire_last
    (p : Program (arithSignature (ZMod q)) inCount size)
    {line : Line (arithSignature (ZMod q)) inCount size} (hmul : line.op = .mul) :
    mulRightWire (ProgramMulGate.last p hmul) =
      (line.wires (Fin.cast (congrArg (arithSignature (ZMod q)).Arity hmul.symm) 1)).castSucc :=
  mulLine_wire_eq _ _ (Program.lines_gate_last p line)
    (ProgramMulGate.last p hmul).property (by simpa [Line.mapWires_op] using hmul) 1

private theorem evalAuthProgramWith_gate_castSucc {m : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate (p.gate line) → AuthTriple q m)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (w : Wire inCount size) :
    Wire.elim inputs (evalAuthProgramWith (p.gate line) inputs triples shifts) w.castSucc =
      Wire.elim inputs
        (evalAuthProgramWith p inputs
          (triples ∘ ProgramMulGate.castSucc line)
          (shifts ∘ ProgramMulGate.castSucc line)) w := by
  cases w <;> simp [evalAuthProgramWith]

private theorem op_of_lt_size
    {p : Program (arithSignature (ZMod q)) inCount size}
    {line : Line (arithSignature (ZMod q)) inCount size}
    {g : ProgramMulGate (p.gate line)} (hlt : g.val.val < size) :
    (p.lines ⟨g.val.val, hlt⟩).op = .mul := by
  have hcast : g.val = (⟨g.val.val, hlt⟩ : Fin size).castSucc := rfl
  have hg := g.property
  rw [hcast, Program.lines_gate_castSucc, Line.mapWires_op] at hg
  exact hg

private def progMulGateNoMulEquiv
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (hne : line.op ≠ .mul) :
    ProgramMulGate p ≃ ProgramMulGate (p.gate line) where
  toFun := ProgramMulGate.castSucc line
  invFun g :=
    if hlt : g.val.val < size then
      ⟨⟨g.val.val, hlt⟩, op_of_lt_size hlt⟩
    else
      absurd (by simpa [Program.lines_gate_last, Fin.eq_last_of_not_lt hlt] using g.property) hne
  left_inv g := by simp [ProgramMulGate.castSucc, g.val.isLt]
  right_inv g := by
    rcases g with ⟨k, hk⟩
    by_cases hlt : k.val < size
    · simp [ProgramMulGate.castSucc, hlt]
    · exact absurd (by simpa [Program.lines_gate_last, Fin.eq_last_of_not_lt hlt] using hk) hne

private def progMulGateMulEquiv
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (hmul : line.op = .mul) :
    ProgramMulGate p ⊕ Unit ≃ ProgramMulGate (p.gate line) where
  toFun
    | .inl g => ProgramMulGate.castSucc line g
    | .inr () => ProgramMulGate.last p hmul
  invFun g :=
    if hlt : g.val.val < size then
      .inl ⟨⟨g.val.val, hlt⟩, op_of_lt_size hlt⟩
    else
      .inr ()
  left_inv
    | .inl g => by simp [ProgramMulGate.castSucc, g.val.isLt]
    | .inr () => by simp [ProgramMulGate.last]
  right_inv g := by
    rcases g with ⟨k, hk⟩
    by_cases hlt : k.val < size
    · simp [ProgramMulGate.castSucc, hlt]
    · simp [ProgramMulGate.last, Fin.eq_last_of_not_lt hlt]

end MulGateHelpers

end IndexEquivalences

/-! ### Deterministic replay and program-level simulation induction -/

section ProgramSimulation

variable {q m inCount : ℕ}

private def realProgramState {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m))
    (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate p → ZMod q × ZMod q)
    (triples : ProgramMulGate p → AuthTriple q m) :
    (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
      (Fin size → CorruptAuthShare I q) :=
  let gates := evalAuthProgramWith p inputs triples shifts
  let wires := Wire.elim inputs gates
  let msgs : ProgramMulGate p → Fin m → ZMod q × ZMod q := fun g j =>
    ((wires (mulLeftWire g) - (triples g).a).valShares j,
     (wires (mulRightWire g) - (triples g).b).valShares j)
  (fun g => (triples g).restrict I, msgs, fun k => CorruptAuthShare.ofAuthShare I (gates k))

private noncomputable def simProgramState [NeZero q] {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m))
    (corruptInputs : Fin inCount → CorruptAuthShare I q)
    (shifts : ProgramMulGate p → ZMod q × ZMod q) :
    ProbComp ((ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → Fin m → ZMod q × ZMod q) ×
      (Fin size → CorruptAuthShare I q)) := do
  let triplesI ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate p) => ProbComp.uniform (CorruptAuthTriple I q))
  let msgsCompl ← ProbComp.sampleEach
    (fun (_ : ProgramMulGate p) => ProbComp.uniform ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
  let simRes := evalSimProgram p corruptInputs triplesI msgsCompl shifts
  return (triplesI, simRes.snd, simRes.fst)

private theorem ofAuthShare_wire_elim {size : ℕ} (I : Finset (Fin m))
    (inputs : Fin inCount → AuthShare q m) (gates : Fin size → AuthShare q m)
    (w : Wire inCount size) :
    CorruptAuthShare.ofAuthShare I (Wire.elim inputs gates w) =
      Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
        (fun k => CorruptAuthShare.ofAuthShare I (gates k)) w := by
  cases w <;> rfl

private def realMsgsCompl {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate p → ZMod q × ZMod q)
    (triples : ProgramMulGate p → AuthTriple q m) :
    ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q :=
  let wires := Wire.elim inputs (evalAuthProgramWith p inputs triples shifts)
  fun g j => ((wires (mulLeftWire g) - (triples g).a).valShares j.val,
              (wires (mulRightWire g) - (triples g).b).valShares j.val)

private noncomputable def extractSimInputs {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate p → ZMod q × ZMod q)
    (triples : ProgramMulGate p → AuthTriple q m) :
    (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) :=
  (fun g => (triples g).restrict I, realMsgsCompl p I inputs shifts triples)

private theorem realMsgsCompl_castSucc {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (triples : ProgramMulGate (p.gate line) → AuthTriple q m)
    (g : ProgramMulGate p) :
    realMsgsCompl (p.gate line) I inputs shifts triples (ProgramMulGate.castSucc line g) =
      realMsgsCompl p I inputs
        (shifts ∘ ProgramMulGate.castSucc line) (triples ∘ ProgramMulGate.castSucc line) g := by
  simp only [realMsgsCompl, mulLeftWire_castSucc, mulRightWire_castSucc,
    evalAuthProgramWith_gate_castSucc, Function.comp_apply]

private theorem realMsgsCompl_last_mul {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (wires : Fin 2 → Wire inCount size)
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate (p.gate ⟨.mul, wires⟩) → ZMod q × ZMod q)
    (triples : ProgramMulGate (p.gate ⟨.mul, wires⟩) → AuthTriple q m) :
    realMsgsCompl (p.gate ⟨.mul, wires⟩) I inputs shifts triples
        (ProgramMulGate.last p (line := ⟨.mul, wires⟩) rfl) =
      fun j =>
        ((Wire.elim inputs
            (evalAuthProgramWith p inputs
              (triples ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩)
              (shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩))
            (wires 0) - (triples (ProgramMulGate.last p rfl)).a).valShares j.val,
         (Wire.elim inputs
            (evalAuthProgramWith p inputs
              (triples ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩)
              (shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩))
            (wires 1) - (triples (ProgramMulGate.last p rfl)).b).valShares j.val) := by
  simp only [realMsgsCompl, mulLeftWire_last, mulRightWire_last, evalAuthProgramWith_gate_castSucc]
  rfl

private theorem simGate_mul_eq_ofAuthShare {size : ℕ}
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (gates_p : Fin size → AuthShare q m)
    (priorFst : Fin size → CorruptAuthShare I q)
    (hprior : ∀ k, CorruptAuthShare.ofAuthShare I (gates_p k) = priorFst k)
    (wires : Fin 2 → Wire inCount size)
    (trLast : AuthTriple q m) (shLast : ZMod q × ZMod q)
    (hdelta : trLast.HasZeroDelta) :
    simGate .mul
        (fun s => Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) priorFst (wires s))
        (fun _ => trLast.restrict I)
        (fun _ j =>
          ((Wire.elim inputs gates_p (wires 0) - trLast.a).valShares j.val,
           (Wire.elim inputs gates_p (wires 1) - trLast.b).valShares j.val))
        (fun _ => shLast) =
      (CorruptAuthShare.ofAuthShare I
        (evalAuthGate .mul (fun s => Wire.elim inputs gates_p (wires s))
          (fun _ => trLast) (fun _ => shLast)),
       fun _ j =>
        ((Wire.elim inputs gates_p (wires 0) - trLast.a).valShares j,
         (Wire.elim inputs gates_p (wires 1) - trLast.b).valShares j)) := by
  -- Match simulated input wires with restricted real wires.
  have hwire (s : Fin 2) :
      Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) priorFst (wires s) =
        CorruptAuthShare.ofAuthShare I (Wire.elim inputs gates_p (wires s)) := by
    rw [ofAuthShare_wire_elim]
    exact congrArg (Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) · (wires s))
      (funext hprior).symm
  -- Reconstruct the full broadcast mask vector from corrupt and honest pieces.
  have hmsgs : (fun j : Fin m =>
      if hj : j ∈ I then
        ((Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) priorFst
              (wires 0)).valShares ⟨j, hj⟩ - (trLast.restrict I).aVal ⟨j, hj⟩,
         (Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) priorFst
              (wires 1)).valShares ⟨j, hj⟩ - (trLast.restrict I).bVal ⟨j, hj⟩)
      else
        ((Wire.elim inputs gates_p (wires 0) - trLast.a).valShares j,
         (Wire.elim inputs gates_p (wires 1) - trLast.b).valShares j)) =
      fun j => ((Wire.elim inputs gates_p (wires 0) - trLast.a).valShares j,
        (Wire.elim inputs gates_p (wires 1) - trLast.b).valShares j) := by
    funext j
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceDIte, hwire 0, hwire 1]
      rfl
    · simp [hj]
  -- Identify the mask sum and the three zero-modifier triple slices.
  have hsum : (∑ j : Fin m, ((Wire.elim inputs gates_p (wires 0) - trLast.a).valShares j,
      (Wire.elim inputs gates_p (wires 1) - trLast.b).valShares j)) =
      ((Wire.elim inputs gates_p (wires 0) - trLast.a).secret,
       (Wire.elim inputs gates_p (wires 1) - trLast.b).secret) := by
    ext <;> simp [AuthShare.secret, Prod.fst_sum, Prod.snd_sum]
  have haS : (trLast.restrict I).aShare = CorruptAuthShare.ofAuthShare I trLast.a := by
    ext i <;>
      simp [CorruptAuthTriple.aShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare,
        hdelta.aDelta]
  have hbS : (trLast.restrict I).bShare = CorruptAuthShare.ofAuthShare I trLast.b := by
    ext i <;>
      simp [CorruptAuthTriple.bShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare,
        hdelta.bDelta]
  have hcS : (trLast.restrict I).cShare = CorruptAuthShare.ofAuthShare I trLast.c := by
    ext i <;>
      simp [CorruptAuthTriple.cShare, AuthTriple.restrict, CorruptAuthShare.ofAuthShare,
        hdelta.cDelta]
  refine Prod.ext ?_ (funext fun _ => hmsgs)
  simp only [simGate, evalAuthGate, hmsgs, hsum, haS, hbS, hcS]
  rfl

private theorem realProgramState_gate_last_wire {size : ℕ}
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m)
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (triples : ProgramMulGate (p.gate line) → AuthTriple q m)
    (hdelta : ∀ g, (triples g).HasZeroDelta)
    (hprior_k : ∀ k : Fin size,
      CorruptAuthShare.ofAuthShare I
          (evalAuthProgramWith p inputs
            (triples ∘ ProgramMulGate.castSucc line)
            (shifts ∘ ProgramMulGate.castSucc line) k) =
        (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
          (fun g => (triples (ProgramMulGate.castSucc line g)).restrict I)
          (realMsgsCompl p I inputs
            (shifts ∘ ProgramMulGate.castSucc line)
            (triples ∘ ProgramMulGate.castSucc line))
          (shifts ∘ ProgramMulGate.castSucc line)).fst k) :
    CorruptAuthShare.ofAuthShare I
        (evalAuthGate line.op
          (fun s => Wire.elim inputs
            (evalAuthProgramWith p inputs
              (triples ∘ ProgramMulGate.castSucc line)
              (shifts ∘ ProgramMulGate.castSucc line))
            (line.wires s))
          (fun h => triples (ProgramMulGate.last p h))
          (fun h => shifts (ProgramMulGate.last p h))) =
      (simGate line.op
        (fun s => Wire.elim (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
          (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
            (fun g => (triples (ProgramMulGate.castSucc line g)).restrict I)
            (realMsgsCompl p I inputs
              (shifts ∘ ProgramMulGate.castSucc line)
              (triples ∘ ProgramMulGate.castSucc line))
            (shifts ∘ ProgramMulGate.castSucc line)).fst
          (line.wires s))
        (fun h => (triples (ProgramMulGate.last p h)).restrict I)
        (fun h => realMsgsCompl (p.gate line) I inputs shifts triples (ProgramMulGate.last p h))
        (fun h => shifts (ProgramMulGate.last p h))).fst := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const c => simp [evalAuthGate, simGate, CorruptAuthShare.ofAuthShare_constShare]
  | add =>
    have hadd (a b : AuthShare q m) :
        CorruptAuthShare.ofAuthShare I (a + b) =
          (CorruptAuthShare.ofAuthShare I a).add (CorruptAuthShare.ofAuthShare I b) := rfl
    simp only [evalAuthGate, simGate]
    rw [hadd, ofAuthShare_wire_elim, ofAuthShare_wire_elim, funext hprior_k]
  | mul =>
    have hstep := simGate_mul_eq_ofAuthShare I inputs
      (evalAuthProgramWith p inputs
        (triples ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩)
        (shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩))
      _ hprior_k wires
      (triples (ProgramMulGate.last p rfl)) (shifts (ProgramMulGate.last p rfl))
      (hdelta (ProgramMulGate.last p rfl))
    simp only [realMsgsCompl_last_mul]
    exact (congrArg Prod.fst hstep).symm

private theorem realProgramState_eq_evalSimProgram
    (I : Finset (Fin m)) (inputs : Fin inCount → AuthShare q m) :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (shifts : ProgramMulGate p → ZMod q × ZMod q)
      (triples : ProgramMulGate p → AuthTriple q m),
      (∀ g, (triples g).HasZeroDelta) →
      realProgramState p I inputs shifts triples =
        (fun g => (triples g).restrict I,
         (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
           (fun g => (triples g).restrict I) (realMsgsCompl p I inputs shifts triples) shifts).snd,
         (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
           (fun g => (triples g).restrict I) (realMsgsCompl p I inputs shifts triples) shifts).fst)
  | 0, .empty, _, _, _ =>
    Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  | _ + 1, .gate p line, shifts, triples, hdelta => by
    -- Induction hypothesis on the prefix program `p`.
    let triples_p := triples ∘ ProgramMulGate.castSucc line
    let shifts_p := shifts ∘ ProgramMulGate.castSucc line
    have ih := realProgramState_eq_evalSimProgram I inputs p shifts_p triples_p
      (fun g => hdelta (ProgramMulGate.castSucc line g))
    have hprior_k : ∀ k,
        CorruptAuthShare.ofAuthShare I (evalAuthProgramWith p inputs triples_p shifts_p k) =
          (evalSimProgram p (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
            (fun g => (triples_p g).restrict I)
            (realMsgsCompl p I inputs shifts_p triples_p) shifts_p).fst k :=
      fun k => congrFun (congrArg (fun x => x.snd.snd) ih) k
    have hprior_msgs := congrArg (fun x => x.snd.fst) ih
    have hcastCompl :
        realMsgsCompl (p.gate line) I inputs shifts triples ∘ ProgramMulGate.castSucc line =
          realMsgsCompl p I inputs shifts_p triples_p :=
      funext fun g => realMsgsCompl_castSucc p line I inputs shifts triples g
    simp only [realProgramState, evalSimProgram]
    rw [hcastCompl]
    refine Prod.ext rfl (Prod.ext (funext fun g => ?_) (funext fun k => ?_))
    -- Multiplication mask messages at gate `g`.
    · rcases g with ⟨kg, hkg⟩
      cases kg using Fin.lastCases with
      | last =>
        rcases line with ⟨op, wires⟩
        have hop : op = .mul := by simpa [Program.lines_gate_last] using hkg
        subst hop
        have hstep := simGate_mul_eq_ofAuthShare I inputs
          (evalAuthProgramWith p inputs triples_p shifts_p) _ hprior_k wires
          (triples (ProgramMulGate.last p rfl)) (shifts (ProgramMulGate.last p rfl))
          (hdelta (ProgramMulGate.last p rfl))
        have hml : mulLeftWire (⟨Fin.last _, hkg⟩ : ProgramMulGate (p.gate ⟨.mul, wires⟩)) =
            (wires 0).castSucc := mulLeftWire_last p (line := ⟨.mul, wires⟩) rfl
        have hmr : mulRightWire (⟨Fin.last _, hkg⟩ : ProgramMulGate (p.gate ⟨.mul, wires⟩)) =
            (wires 1).castSucc := mulRightWire_last p (line := ⟨.mul, wires⟩) rfl
        simp only [Fin.lastCases_last, hml, hmr, evalAuthProgramWith_gate_castSucc,
          realMsgsCompl_last_mul]
        exact (congrFun (congrArg Prod.snd hstep) _).symm
      | cast j =>
        have hpj : (p.lines j).op = .mul := by simpa [Program.lines_gate_castSucc] using hkg
        have hml : mulLeftWire (⟨j.castSucc, hkg⟩ : ProgramMulGate (p.gate line)) =
            (mulLeftWire ⟨j, hpj⟩).castSucc := mulLeftWire_castSucc line ⟨j, hpj⟩
        have hmr : mulRightWire (⟨j.castSucc, hkg⟩ : ProgramMulGate (p.gate line)) =
            (mulRightWire ⟨j, hpj⟩).castSucc := mulRightWire_castSucc line ⟨j, hpj⟩
        simp only [Fin.lastCases_castSucc, hml, hmr, evalAuthProgramWith_gate_castSucc]
        exact congrFun hprior_msgs ⟨j, hpj⟩
    -- Corrupt wire shares at gate index `k`.
    · cases k using Fin.lastCases with
      | last =>
        simp only [evalAuthProgramWith, Fin.lastCases_last]
        exact realProgramState_gate_last_wire I inputs p line shifts triples hdelta hprior_k
      | cast j =>
        simp only [evalAuthProgramWith, Fin.lastCases_castSucc]
        exact hprior_k j

private theorem eval_extractSimInputs_noMul_step [NeZero q] {size : ℕ}
    (I : Finset (Fin m)) (alpha : ZMod q) (inputs : Fin inCount → AuthShare q m)
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size) (hmul : line.op ≠ .mul)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (ih : (ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (extractSimInputs p I inputs (shifts ∘ ProgramMulGate.castSucc line)) =
      (PMF.pi fun _ : ProgramMulGate p => PMF.uniformOfFintype (CorruptAuthTriple I q)).bind
        fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate p =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl)) :
    (ProbComp.eval (sampleProgramTriples q m (p.gate line) alpha)).map
        (extractSimInputs (p.gate line) I inputs shifts) =
      (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
        PMF.uniformOfFintype (CorruptAuthTriple I q)).bind fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl) := by
  let e := progMulGateNoMulEquiv p line hmul
  rw [eval_sampleProgramTriples, ← PMF.pi_map_comp_equiv _ e.symm, PMF.map_comp]
  have hlift : (extractSimInputs (p.gate line) I inputs shifts ∘ fun b g => b (e.symm g)) =
      (fun (a, b) => (a ∘ e.symm, b ∘ e.symm)) ∘
        extractSimInputs p I inputs (shifts ∘ ProgramMulGate.castSucc line) := by
    funext triples_p
    refine Prod.ext rfl (funext fun g => ?_)
    obtain ⟨gp, rfl⟩ := e.surjective g
    simp only [Function.comp_apply, extractSimInputs, e.symm_apply_apply]
    change realMsgsCompl (p.gate line) I inputs shifts _ (ProgramMulGate.castSucc line gp) = _
    rw [realMsgsCompl_castSucc]
    congr 1
    funext gp'
    exact congrArg triples_p (e.symm_apply_apply gp')
  rw [hlift, ← PMF.map_comp, ← eval_sampleProgramTriples p alpha, ih, PMF.map_bind]
  rw [← PMF.pi_map_comp_equiv (PMF.uniformOfFintype (CorruptAuthTriple I q)) e.symm, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun triplesI => ?_)
  rw [← PMF.pi_map_comp_equiv
    (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) e.symm]
  simp only [PMF.map_comp, Function.comp_def]

private theorem extractSimInputs_mul_elim {size : ℕ}
    (I : Finset (Fin m)) (p : Program (arithSignature (ZMod q)) inCount size)
    (wires : Fin 2 → Wire inCount size)
    (inputs : Fin inCount → AuthShare q m)
    (shifts : ProgramMulGate (p.gate ⟨.mul, wires⟩) → ZMod q × ZMod q)
    (triples_p : ProgramMulGate p → AuthTriple q m)
    (tr_last : AuthTriple q m) :
    extractSimInputs (p.gate ⟨.mul, wires⟩) I inputs shifts
        (fun g => Sum.elim triples_p (fun _ => tr_last)
          ((progMulGateMulEquiv p ⟨.mul, wires⟩ rfl).symm g)) =
      (fun g => Sum.elim
          (extractSimInputs p I inputs (shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩)
            triples_p).fst
          (fun _ => tr_last.restrict I)
          ((progMulGateMulEquiv p ⟨.mul, wires⟩ rfl).symm g),
       fun g => Sum.elim
          (extractSimInputs p I inputs (shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩)
            triples_p).snd
          (fun _ j =>
            ((Wire.elim inputs
                (evalAuthProgramWith p inputs triples_p
                  (shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩))
                (wires 0)).valShares j.val - tr_last.a.valShares j.val,
             (Wire.elim inputs
                (evalAuthProgramWith p inputs triples_p
                  (shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩))
                (wires 1)).valShares j.val - tr_last.b.valShares j.val))
          ((progMulGateMulEquiv p ⟨.mul, wires⟩ rfl).symm g)) := by
  let e := progMulGateMulEquiv p ⟨.mul, wires⟩ rfl
  let triples' := fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g)
  have hsub : triples' ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩ = triples_p :=
    funext fun gp => congrArg (Sum.elim triples_p fun _ => tr_last) (e.symm_apply_apply (.inl gp))
  refine Prod.ext (funext fun g => ?_) (funext fun g => ?_)
  · dsimp only [e, triples', extractSimInputs]
    cases (progMulGateMulEquiv p ⟨.mul, wires⟩ rfl).symm g <;> rfl
  · cases hg : e.symm g with
    | inl gp =>
      obtain rfl := e.symm_apply_eq.mp hg
      simp only [e, Equiv.symm_apply_apply, Sum.elim_inl]
      change realMsgsCompl (p.gate ⟨.mul, wires⟩) I inputs shifts triples'
        (ProgramMulGate.castSucc ⟨.mul, wires⟩ gp) = _
      rw [realMsgsCompl_castSucc, hsub]
      rfl
    | inr u =>
      cases u
      obtain rfl := e.symm_apply_eq.mp hg
      have htr : triples' (ProgramMulGate.last p rfl) = tr_last :=
        congrArg (Sum.elim triples_p fun _ => tr_last) (e.symm_apply_apply (.inr ()))
      simp only [e, Equiv.symm_apply_apply, Sum.elim_inr]
      change realMsgsCompl (p.gate ⟨.mul, wires⟩) I inputs shifts triples'
        (ProgramMulGate.last p rfl) = _
      rw [realMsgsCompl_last_mul, hsub, htr]
      rfl

private theorem eval_extractSimInputs_mul_step [NeZero q] [NeZero m] {size : ℕ}
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m)
    (p : Program (arithSignature (ZMod q)) inCount size)
    (line : Line (arithSignature (ZMod q)) inCount size) (hmul : line.op = .mul)
    (shifts : ProgramMulGate (p.gate line) → ZMod q × ZMod q)
    (ih : (ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (extractSimInputs p I inputs (shifts ∘ ProgramMulGate.castSucc line)) =
      (PMF.pi fun _ : ProgramMulGate p => PMF.uniformOfFintype (CorruptAuthTriple I q)).bind
        fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate p =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl)) :
    (ProbComp.eval (sampleProgramTriples q m (p.gate line) alpha)).map
        (extractSimInputs (p.gate line) I inputs shifts) =
      (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
        PMF.uniformOfFintype (CorruptAuthTriple I q)).bind fun triplesI =>
        (PMF.pi fun _ : ProgramMulGate (p.gate line) =>
          PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
          fun msgsCompl => (triplesI, msgsCompl) := by
  rcases line with ⟨op, wires⟩
  subst hmul
  -- Split the product measure across prefix gates and the newly appended multiplication gate.
  let e := progMulGateMulEquiv p ⟨.mul, wires⟩ rfl
  let shifts_p := shifts ∘ ProgramMulGate.castSucc ⟨.mul, wires⟩
  let combinePair (st : (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q))
      (last : CorruptAuthTriple I q × ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) :
      (ProgramMulGate (p.gate ⟨.mul, wires⟩) → CorruptAuthTriple I q) ×
        (ProgramMulGate (p.gate ⟨.mul, wires⟩) → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q) :=
    (fun g => Sum.elim st.fst (fun _ => last.fst) (e.symm g),
     fun g => Sum.elim st.snd (fun _ => last.snd) (e.symm g))
  let stepDist (st : (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) :=
    (PMF.uniformOfFintype (CorruptAuthTriple I q)).bind fun trI_last =>
      (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map fun msgsC_last =>
        combinePair st (trI_last, msgsC_last)
  rw [eval_sampleProgramTriples, pi_sumEquiv _ e, PMF.map_bind,
    ← eval_sampleProgramTriples p alpha]
  simp_rw [PMF.map_comp, Function.comp_def]
  -- Apply single-triple masked-opening privacy to the new multiplication gate.
  have hinner : (fun triples_p => (ProbComp.eval (sampleAuthTriple q m alpha)).map fun tr_last =>
      extractSimInputs (p.gate ⟨.mul, wires⟩) I inputs shifts
        (fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g))) =
      stepDist ∘ extractSimInputs p I inputs shifts_p := by
    funext triples_p
    let wires_p := Wire.elim inputs (evalAuthProgramWith p inputs triples_p shifts_p)
    let w₀ : Fin m → ZMod q := (wires_p (wires 0)).valShares
    let w₁ : Fin m → ZMod q := (wires_p (wires 1)).valShares
    have hfn : (fun tr_last => extractSimInputs (p.gate ⟨.mul, wires⟩) I inputs shifts
        (fun g => Sum.elim triples_p (fun _ => tr_last) (e.symm g))) =
        combinePair (extractSimInputs p I inputs shifts_p triples_p) ∘ fun tr =>
          (tr.restrict I, fun j => (w₀ j.val - tr.a.valShares j.val,
            w₁ j.val - tr.b.valShares j.val)) :=
      funext fun tr => extractSimInputs_mul_elim I p wires inputs shifts triples_p tr
    rw [hfn]
    simpa only [stepDist, PMF.map_comp, PMF.map_bind, Function.comp_def] using
      congrArg (PMF.map (combinePair (extractSimInputs p I inputs shifts_p triples_p)))
        (map_sampleAuthTriple_restrict_mask_eq_uniform I hI alpha w₀ w₁)
  -- Recombine with the prefix induction hypothesis and swap independent uniform draws.
  rw [hinner, ← PMF.bind_map, ih, pi_sumEquiv (PMF.uniformOfFintype (CorruptAuthTriple I q)) e]
  simp_rw [pi_sumEquiv (PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) e]
  simp only [stepDist, pmf_norm, combinePair]
  pmf_swap

private theorem eval_extractSimInputs_eq [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (shifts : ProgramMulGate p → ZMod q × ZMod q),
      (ProbComp.eval (sampleProgramTriples q m p alpha)).map
          (extractSimInputs p I inputs shifts) =
        (PMF.pi fun _ : ProgramMulGate p => PMF.uniformOfFintype (CorruptAuthTriple I q)).bind
          fun triplesI =>
          (PMF.pi fun _ : ProgramMulGate p =>
            PMF.uniformOfFintype ((Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
            fun msgsCompl => (triplesI, msgsCompl)
  | 0, .empty, _ => by
    have hempty : IsEmpty (ProgramMulGate (Program.empty :
        Program (arithSignature (ZMod q)) inCount 0)) :=
      ⟨fun g => g.val.elim0⟩
    simp only [eval_sampleProgramTriples, pi_isEmpty, PMF.pure_map, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  | _ + 1, .gate p line, shifts => by
    have ih := eval_extractSimInputs_eq I hI alpha inputs p
      (shifts ∘ ProgramMulGate.castSucc line)
    by_cases hmul : line.op = .mul
    · exact eval_extractSimInputs_mul_step I hI alpha inputs p line hmul shifts ih
    · exact eval_extractSimInputs_noMul_step I alpha inputs p line hmul shifts ih

private theorem eval_realProgramState_eq_sim [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) {size : ℕ}
    (p : Program (arithSignature (ZMod q)) inCount size)
    (shifts : ProgramMulGate p → ZMod q × ZMod q) :
    (ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (realProgramState p I inputs shifts) =
      ProbComp.eval (simProgramState p I
        (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) shifts) := by
  let corruptIn := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
  let evalSimPair := fun (pair : (ProgramMulGate p → CorruptAuthTriple I q) ×
      (ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)) =>
    let simRes := evalSimProgram p corruptIn pair.fst pair.snd shifts
    (pair.fst, simRes.snd, simRes.fst)
  have hcongr :
      (ProbComp.eval (sampleProgramTriples q m p alpha)).map
          (realProgramState p I inputs shifts) =
      ((ProbComp.eval (sampleProgramTriples q m p alpha)).map
        (extractSimInputs p I inputs shifts)).map evalSimPair := by
    rw [PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun triples htriples => ?_
    simp only [eval_sampleProgramTriples, PMF.mem_support_pi_iff] at htriples
    exact realProgramState_eq_evalSimProgram I inputs p shifts triples
      fun g => mem_support_sampleAuthTriple_hasZeroDelta alpha (htriples g)
  rw [hcongr, eval_extractSimInputs_eq I hI alpha inputs p shifts]
  simp only [simProgramState, ProbComp.eval_sampleEach, ProbComp.eval_uniform, pmf_norm,
    Function.comp_def]
  rfl

end ProgramSimulation

/-! ### Circuit-level online simulation and opened-mask uniformity -/

section CircuitPrivacy

variable {q m inCount outCount : ℕ} [NeZero q]

/-- Exact simulation of the pre-opening online trace `authCircuitOnlineTraceOf` for arbitrary
static additive multiplication shifts `mulShifts` and any proper coalition `I ≠ Finset.univ`. -/
theorem map_authCircuitOnlineTraceOf_eq_simWith
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    (ProbComp.eval (sampleCircuitTriples q m C alpha)).map
        (fun triples => authCircuitOnlineTraceOf C I inputs triples mulShifts) =
      ProbComp.eval (spdzOnlineTraceSimWith C I
        (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) mulShifts) := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  let corruptIn := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
  let project (st : (ProgramMulGate C.program → CorruptAuthTriple I q) ×
        (ProgramMulGate C.program → Fin m → ZMod q × ZMod q) ×
        (Fin C.size → CorruptAuthShare I q)) : AuthCircuitOnlineTrace C I :=
    { corruptTriples := st.fst
      mulMsgs := st.snd.fst
      corruptOutputs := fun j => Wire.elim corruptIn st.snd.snd (C.outputs j) }
  have hreal : (fun triples => authCircuitOnlineTraceOf C I inputs triples mulShifts) =
      project ∘ realProgramState C.program I inputs mulShifts := by
    funext triples
    refine AuthCircuitOnlineTrace.ext rfl rfl (funext fun j => ?_)
    dsimp only [project, authCircuitOnlineTraceOf, realProgramState, evalAuthCircuitWith,
      Function.comp_apply]
    cases C.outputs j <;> rfl
  have hsim : ProbComp.eval (spdzOnlineTraceSimWith C I corruptIn mulShifts) =
      (ProbComp.eval (simProgramState C.program I corruptIn mulShifts)).map project := by
    simp only [spdzOnlineTraceSimWith, simProgramState, pmf_norm]
    rfl
  rw [hreal, ← PMF.map_comp, hsim, sampleCircuitTriples,
    eval_realProgramState_eq_sim I hI alpha inputs C.program mulShifts]

/-- **Exact proper-coalition passive online-phase simulation (`eval_spdzOnlineReal_eq_sim`):**
for any arithmetic circuit `C`, any proper coalition `I ≠ Finset.univ` (`[NeZero m]`), any MAC
key `alpha`, and any input shares `inputs`, the real honest-opening online joint distribution
over `AuthCircuitOnlineView C I` (`corruptTriples`, all `m` parties' multiplication-mask shares
`mulMsgs`, `corruptOutputs`, and `publicOutputs`) equals the simulator `spdzOnlineSim` running
ONLY on corrupt input shares and `C.eval (arithInterpretation (ZMod q)) trueInputs`. -/
theorem eval_spdzOnlineReal_eq_sim [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (inputs : Fin inCount → AuthShare q m) :
    ProbComp.eval (spdzOnlineReal C I alpha inputs) =
      ProbComp.eval (spdzOnlineSim C I (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
        (C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret))) := by
  let publicOut := C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)
  let addOut (t : AuthCircuitOnlineTrace C I) : AuthCircuitOnlineView C I :=
    { corruptTriples := t.corruptTriples
      mulMsgs := t.mulMsgs
      corruptOutputs := t.corruptOutputs
      publicOutputs := publicOut }
  -- Attach exact honest outputs `C.eval` to the simulated zero-shift pre-opening trace.
  have hreal :
      ProbComp.eval (spdzOnlineReal C I alpha inputs) =
        ((ProbComp.eval (sampleCircuitTriples q m C alpha)).map
          (fun triples => authCircuitOnlineTraceOf C I inputs triples (fun _ => (0, 0)))).map
            addOut := by
    rw [eval_spdzOnlineReal, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun triples htriples => ?_
    have hsec := evalAuthCircuit_secret C inputs triples
      (fun g => (mem_support_sampleCircuitTriples_valid C alpha htriples g).secret_mul)
    exact AuthCircuitOnlineView.ext rfl rfl rfl (funext hsec.openedOutputs_eq)
  have hsim :
      ProbComp.eval (spdzOnlineSim C I (fun i => CorruptAuthShare.ofAuthShare I (inputs i))
          publicOut) =
        (ProbComp.eval (spdzOnlineTraceSimWith C I
          (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) (fun _ => (0, 0)))).map addOut := by
    simp only [spdzOnlineSim, spdzOnlineTraceSimWith, pmf_norm]
    rfl
  rw [hreal, hsim, map_authCircuitOnlineTraceOf_eq_simWith C I hI alpha inputs (fun _ => (0, 0))]

private theorem eval_sumCompl_uniform [NeZero m] :
    (PMF.uniformOfFintype (((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q)).map
        (fun (f : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q) =>
          ∑ j : Fin m, f ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩) =
      PMF.uniformOfFintype (ZMod q × ZMod q) := by
  let idxEquiv : Fin m ≃ ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) :=
    { toFun := fun j => ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩
      invFun := fun i => i.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hfn : (fun f : ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q =>
      ∑ j : Fin m, f ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩) =
      fun f => ∑ i ∈ Finset.univ, f i :=
    funext fun f => Fintype.sum_equiv idxEquiv _ f fun _ => rfl
  rw [hfn]
  exact PMF.uniformOfFintype_map_sum Finset.univ ⟨idxEquiv 0, Finset.mem_univ _⟩

omit [NeZero q] in
private theorem evalSimProgram_snd_of_notMem (I : Finset (Fin m)) :
    ∀ {size : ℕ} (p : Program (arithSignature (ZMod q)) inCount size)
      (corruptIn : Fin inCount → CorruptAuthShare I q)
      (triplesI : ProgramMulGate p → CorruptAuthTriple I q)
      (msgsCompl : ProgramMulGate p → (Iᶜ : Finset (Fin m)) → ZMod q × ZMod q)
      (shifts : ProgramMulGate p → ZMod q × ZMod q)
      (g : ProgramMulGate p) {j : Fin m} (hj : j ∉ I),
      (evalSimProgram p corruptIn triplesI msgsCompl shifts).snd g j =
        msgsCompl g ⟨j, Finset.mem_compl.mpr hj⟩
  | 0, .empty, _, _, _, _, g, _, _ => g.val.elim0
  | _ + 1, .gate p line, corruptIn, triplesI, msgsCompl, shifts, ⟨k, hk⟩, j, hj => by
    cases k using Fin.lastCases with
    | last =>
      rcases line with ⟨op, wires⟩
      cases op with
      | const _ => simp [Program.lines_gate_last] at hk
      | add => simp [Program.lines_gate_last] at hk
      | mul => simp [evalSimProgram, Fin.lastCases_last, simGate, hj, ProgramMulGate.last]
    | cast j' =>
      have hpj : (p.lines j').op = .mul := by simpa [Program.lines_gate_castSucc] using hk
      simpa only [evalSimProgram, Fin.lastCases_castSucc, Function.comp_apply,
        ProgramMulGate.castSucc] using
        evalSimProgram_snd_of_notMem I p corruptIn
          (triplesI ∘ ProgramMulGate.castSucc line)
          (msgsCompl ∘ ProgramMulGate.castSucc line)
          (shifts ∘ ProgramMulGate.castSucc line)
          ⟨j', hpj⟩ hj

/-- **Uniformity & input-independence of all `k` opened Beaver mask pairs `(ε_g, ρ_g)`:**
when `triples ← sampleCircuitTriples q m C alpha`, the full vector of all opened mask pairs
`openedMasks : ProgramMulGate C.program → ZMod q × ZMod q` is distributed **exactly uniformly**
on `(ProgramMulGate C.program → ZMod q × ZMod q)`, completely independent of `inputs`, `alpha`,
and all intermediate circuit wires. -/
theorem eval_openedMasks_eq_uniform [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (alpha : ZMod q) (inputs : Fin inCount → AuthShare q m) :
    (ProbComp.eval (do
      let triples ← sampleCircuitTriples q m C alpha
      return (evalAuthCircuit C inputs triples).openedMasks)) =
      PMF.uniformOfFintype (ProgramMulGate C.program → ZMod q × ZMod q) := by
  have hI : (∅ : Finset (Fin m)) ≠ Finset.univ := fun h =>
    Finset.notMem_empty 0 (h.symm ▸ Finset.mem_univ (0 : Fin m))
  calc
    ProbComp.eval (do
        let triples ← sampleCircuitTriples q m C alpha
        return (evalAuthCircuit C inputs triples).openedMasks)
      = (ProbComp.eval (spdzOnlineReal C ∅ alpha inputs)).map
          (fun v g => ∑ j : Fin m, v.mulMsgs g j) := by
        symm
        rw [eval_spdzOnlineReal, PMF.map_comp]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure]
        refine congrArg (PMF.map · (ProbComp.eval (sampleCircuitTriples q m C alpha)))
          (funext fun triples => funext fun g => ?_)
        ext <;> simp [AuthCircuitOnlineView.ofResult, evalAuthCircuit, evalAuthCircuitWith,
          AuthShare.secret, Prod.fst_sum, Prod.snd_sum]
    _ = (ProbComp.eval (spdzOnlineSim C ∅ (fun i => CorruptAuthShare.ofAuthShare ∅ (inputs i))
          (C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret)))).map
          (fun v g => ∑ j : Fin m, v.mulMsgs g j) :=
        congrArg (PMF.map fun (v : AuthCircuitOnlineView C ∅) g => ∑ j : Fin m, v.mulMsgs g j)
          (eval_spdzOnlineReal_eq_sim C ∅ hI alpha inputs)
    _ = PMF.uniformOfFintype (ProgramMulGate C.program → ZMod q × ZMod q) := by
        simp only [spdzOnlineSim, ProbComp.eval_sampleEach, ProbComp.eval_uniform, pmf_norm]
        -- Under `I = ∅`, every simulated mask message equals the uniform complement draw directly.
        have hconst (triplesI : ProgramMulGate C.program → CorruptAuthTriple (∅ : Finset (Fin m)) q)
            (msgsCompl : ProgramMulGate C.program →
              ((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q) :
            (fun g => ∑ j : Fin m,
                (evalSimProgram C.program (fun i => CorruptAuthShare.ofAuthShare ∅ (inputs i))
                  triplesI msgsCompl (fun _ => (0, 0))).snd g j) =
              fun g => ∑ j : Fin m,
                msgsCompl g ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩ :=
          funext fun g => Finset.sum_congr rfl fun j _ =>
            evalSimProgram_snd_of_notMem ∅ C.program _ triplesI msgsCompl (fun _ => (0, 0)) g
              (Finset.notMem_empty j)
        simp_rw [hconst, PMF.bind_const]
        change PMF.map (fun outcome g =>
            ∑ j : Fin m, outcome g ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩)
          (PMF.pi fun (_ : ProgramMulGate C.program) =>
            PMF.uniformOfFintype (((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q)) = _
        rw [← PMF.pi_map
          (fun (_ : ProgramMulGate C.program) =>
            PMF.uniformOfFintype (((∅ : Finset (Fin m))ᶜ : Finset (Fin m)) → ZMod q × ZMod q))
          (fun _ f => ∑ j : Fin m, f ⟨j, Finset.mem_compl.mpr (Finset.notMem_empty j)⟩)]
        simp_rw [eval_sumCompl_uniform]
        exact PMF.pi_uniformOfFintype

end CircuitPrivacy

end Cslib.Crypto.Protocols.MPC.SPDZ
