/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Primitive
public import CslibFrontier.Computability.WordRAM.Realization.Witness
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.ValidProg

/-!
# `Memory.Prog` Bit-Packed Array Primitives and Uniform `RealizesBounded` / `Realizes` Certificates

This module wraps the overflow-free bit-packed array operations (`readPacked`, `writePacked`) from
`CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray` as `Memory.Prog` operations
(`readPackedProg`, `writePackedProg`) together with their `Memory.spec` functional, admissibility,
and cost lemmas and uniform parameter-free `RealizesBounded .exact` / `Realizes .exact`
certificates (`realizesBounded_readPackedGen`, `realizesBounded_writePackedGen`,
`realizes_writePackedGen`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readPackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.writePackedProg`: `Memory.Prog` wrappers
  for bit-packed array reads and writes at `base + offset`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readPackedGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.writePackedGenProg`: parameter-free
  `Memory.Prog` wrappers for `RealizesBounded .exact` and `Realizes .exact`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.clientResult_readPackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.clientState_readPackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.memoryCost_readPackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.validHistory_readPackedProg`: `Memory.spec`
  characterization and admissibility of `readPackedProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.clientResult_writePackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.clientState_writePackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.memoryCost_writePackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.validHistory_writePackedProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.wellFormed_writePacked`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.wellFormed_clientState_writePackedProg`:
  `Memory.spec` characterization, admissibility, and well-formedness preservation of
  `writePackedProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readPackedCode_not_readsWidth`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.writePackedCode_not_readsWidth`:
  width-opcode freedom (`¬ReadsWidth`) of `readPackedCode` and `writePackedCode`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.realizesBounded_readPackedGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.realizes_readPackedGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.realizesBounded_writePackedGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.realizes_writePackedGen`: uniform
  parameter-free `RealizesBounded .exact` / `Realizes .exact` certificates for `readPackedGenProg`
  and `writePackedGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.memoryCost_readPackedGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.memoryCost_writePackedGen`:
  exact `memoryCost` equations for `readPackedGenProg` and `writePackedGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.framedTriple_readPackedGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.framedTriple_writePackedGen`: framed
  correctness-and-cost triples for `readPackedGenProg` and `writePackedGenProg` at arbitrary
  `base + offset`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory

/-- `Memory.Prog` operation reading the `k`-bit entry at index `idx` from a bit-packed array at
`base + offset` on a `w`-bit machine. -/
@[expose] def readPackedProg (base offset k w idx : ℕ) : Memory.Prog ℕ := do
  let wOff := wordOffset k w idx
  let bOff := bitOffset k w idx
  let k₀ := lowWidth k w idx
  let k₁ := highWidth k w idx
  let word₀ ← Memory.read (base + offset + wOff)
  let word₁ ← Memory.read (base + offset + wOff + 1)
  let low := (word₀ >>> bOff) &&& (2 ^ k₀ - 1)
  let high := (word₁ >>> 0) &&& (2 ^ k₁ - 1)
  pure (low ^^^ (high <<< k₀))

/-- `Memory.Prog` operation writing `val` (`< 2 ^ k`) into the `k`-bit entry at index `idx` of a
bit-packed array at `base + offset` on a `w`-bit machine. -/
@[expose] def writePackedProg (base offset k w idx val : ℕ) : Memory.Prog Unit := do
  let wOff := wordOffset k w idx
  let bOff := bitOffset k w idx
  let k₀ := lowWidth k w idx
  let k₁ := highWidth k w idx
  let word₀ ← Memory.read (base + offset + wOff)
  let old₀ := (word₀ >>> bOff) &&& (2 ^ k₀ - 1)
  let val₀ := val &&& (2 ^ k₀ - 1)
  Memory.write (base + offset + wOff) (word₀ ^^^ ((old₀ ^^^ val₀) <<< bOff))
  let word₁ ← Memory.read (base + offset + wOff + 1)
  let old₁ := (word₁ >>> 0) &&& (2 ^ k₁ - 1)
  let val₁ := (val >>> k₀) &&& (2 ^ k₁ - 1)
  Memory.write (base + offset + wOff + 1) (word₁ ^^^ ((old₁ ^^^ val₁) <<< 0))

@[simp]
theorem clientResult_readPackedProg (base offset k w idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readPackedProg base offset k w idx) =
      readPacked (base + offset) k w s.mem idx :=
  rfl

theorem clientState_readPackedProg (base offset k w idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readPackedProg base offset k w idx) = s :=
  rfl

@[simp]
theorem memoryCost_readPackedProg (base offset k w idx : ℕ) (s : Memory.State) :
    memoryCost (readPackedProg base offset k w idx) s = 2 :=
  rfl

@[simp]
theorem clientResult_writePackedProg (base offset k w idx val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writePackedProg base offset k w idx val) = () :=
  rfl

theorem clientState_writePackedProg (base offset k w idx val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writePackedProg base offset k w idx val) =
      { mem := writePacked (base + offset) k w s.mem idx val, frontier := s.frontier } :=
  rfl

@[simp]
theorem memoryCost_writePackedProg (base offset k w idx val : ℕ) (s : Memory.State) :
    memoryCost (writePackedProg base offset k w idx val) s = 4 :=
  rfl

theorem validHistory_readPackedProg {w base offset N k idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N)
    (ha : base + offset + packedWords N k w ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readPackedProg base offset k w idx)) := by
  have hlt := wordOffset_add_one_lt_packedWords (k := k) hw hidx
  unfold readPackedProg
  valid_prog
  all_goals omega

theorem validHistory_writePackedProg {w base offset N k idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N)
    (hwf : Memory.WellFormed w s)
    (ha : base + offset + packedWords N k w ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writePackedProg base offset k w idx val)) := by
  have hlt := wordOffset_add_one_lt_packedWords (k := k) hw hidx
  have hbo := bitOffset_add_lowWidth_le (k := k) (idx := idx) hw
  have hk1 : highWidth k w idx ≤ w := by have := lowWidth_add_highWidth k w idx; omega
  unfold writePackedProg
  valid_prog
  all_goals first | ((try dsimp only); omega) | fits

/-- `writePacked` preserves `Memory.WellFormed w` whenever `k ≤ w`. -/
theorem wellFormed_writePacked {w base k idx val : ℕ} {s : Memory.State}
    (hkw : k ≤ w) (hwf : Memory.WellFormed w s) :
    Memory.WellFormed w ⟨writePacked base k w s.mem idx val, s.frontier⟩ :=
  ⟨hwf.frontier_fits, writePacked_lt_two_pow hkw hwf.mem_fits idx val⟩

/-- `writePackedProg` preserves `Memory.WellFormed w` at every interpreter width `w'` whenever
`k ≤ w`. -/
theorem wellFormed_clientState_writePackedProg {w w' base offset k idx val : ℕ}
    {s : Memory.State} (hkw : k ≤ w) (hwf : Memory.WellFormed w s) :
    Memory.WellFormed w
      ((Memory.spec w').clientState s (writePackedProg base offset k w idx val)) := by
  rw [clientState_width, clientState_writePackedProg]
  exact wellFormed_writePacked hkw hwf

/-- `readPackedCode` does not invoke `Op.width`. -/
theorem readPackedCode_not_readsWidth :
    ¬readPackedCode.ReadsWidth := by
  simp [readPackedCode, addrSetupCode, offsetSetupCode, maskSetupCode, readPackedFinishCode,
    Code.ReadsWidth, Op.ReadsWidth, Op.exactBin]

/-- `writePackedCode` does not invoke `Op.width`. -/
theorem writePackedCode_not_readsWidth :
    ¬writePackedCode.ReadsWidth := by
  simp [writePackedCode, addrSetupCode, offsetSetupCode, maskSetupCode, writePackedFinishCode,
    Code.ReadsWidth, Op.ReadsWidth, Op.exactBin]

/-- Parameter-free `Memory.Prog` wrapper for `readPackedProg` taking
`(((base, offset), (k, w)), idx)`. -/
@[expose] def readPackedGenProg : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((base, offset), (k, w)), idx) => readPackedProg base offset k w idx

/-- Parameter-free `Memory.Prog` wrapper for `writePackedProg` taking
`((((base, offset), (k, w)), idx), val)`. -/
@[expose] def writePackedGenProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog Unit
  | ((((base, offset), (k, w)), idx), val) => writePackedProg base offset k w idx val

/-- Exact `2`-query cost of `readPackedGenProg`. -/
theorem memoryCost_readPackedGen (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (readPackedGenProg d) s = 2 := by
  rcases d with ⟨⟨⟨base, offset⟩, ⟨k, w⟩⟩, idx⟩
  rfl

/-- Exact `4`-query cost of `writePackedGenProg`. -/
theorem memoryCost_writePackedGen (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writePackedGenProg d) s = 4 := by
  rcases d with ⟨⟨⟨⟨base, offset⟩, ⟨k, w⟩⟩, idx⟩, val⟩
  rfl

/-- Framed correctness-and-cost triple for `readPackedGenProg` at arbitrary `base + offset`: reads
`readPacked (base + offset) k w s.mem idx` in at most `2` memory operations with an empty
modification frame. -/
theorem framedTriple_readPackedGen {w base offset N k idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N)
    (ha : base + offset + packedWords N k w ≤ s.frontier) :
    Memory.FramedTriple w s (readPackedGenProg (((base, offset), (k, w)), idx)) 2 ∅
      fun r t => r = readPacked (base + offset) k w s.mem idx ∧ t = s :=
  framedTriple_iff_realization.mpr ⟨validHistory_readPackedProg hw hidx ha,
    (memoryCost_readPackedProg base offset k w idx s).le, Memory.Modifies.refl ∅ s,
    clientResult_readPackedProg base offset k w idx s,
    clientState_readPackedProg base offset k w idx s⟩

/-- Framed correctness-and-cost triple for `writePackedGenProg` at arbitrary `base + offset`:
writes `val` at `idx` in at most `4` memory operations, confining all memory updates to any frame
`S` containing `[base + offset, base + offset + packedWords N k w)`. -/
theorem framedTriple_writePackedGen {w base offset N k idx val : ℕ} {S : Set ℕ}
    {s : Memory.State} (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hwf : Memory.WellFormed w s)
    (ha : base + offset + packedWords N k w ≤ s.frontier)
    (hsub : Set.Ico (base + offset) (base + offset + packedWords N k w) ⊆ S) :
    Memory.FramedTriple w s
      (writePackedGenProg ((((base, offset), (k, w)), idx), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked (base + offset) k w s.mem idx val, s.frontier⟩ :=
  (framedTriple_iff_realization.mpr ⟨validHistory_writePackedProg hw hkw hidx hwf ha,
    (memoryCost_writePackedProg base offset k w idx val s).le,
    ⟨le_rfl, fun a _ haS =>
      writePacked_outside hw s.mem hidx val (by simpa [Set.mem_Ico] using haS)⟩,
    rfl, clientState_writePackedProg base offset k w idx val s⟩).frame_mono hsub

/-- Zero-offset specialization of `framedTriple_readPackedGen` at `base`. -/
theorem framedTriple_readPacked0 {w base N k idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < N) (ha : base + packedWords N k w ≤ s.frontier) :
    Memory.FramedTriple w s (readPackedGenProg (((base, 0), k, w), idx)) 2 ∅
      fun r t => r = readPacked base k w s.mem idx ∧ t = s :=
  (framedTriple_readPackedGen hw hidx (by simpa only [Nat.add_zero] using ha)).mono le_rfl
    fun _ _ h => by simpa only [Nat.add_zero] using h

/-- Zero-offset specialization of `framedTriple_writePackedGen` at `base`. -/
theorem framedTriple_writePacked0 {w base N k idx val : ℕ} {S : Set ℕ} {s : Memory.State}
    (hw : 0 < w) (hkw : k ≤ w) (hidx : idx < N) (hwf : Memory.WellFormed w s)
    (ha : base + packedWords N k w ≤ s.frontier)
    (hsub : Set.Ico base (base + packedWords N k w) ⊆ S) :
    Memory.FramedTriple w s (writePackedGenProg ((((base, 0), k, w), idx), val)) 4 S
      fun r t => r = () ∧ t = ⟨writePacked base k w s.mem idx val, s.frontier⟩ :=
  (framedTriple_writePackedGen hw hkw hidx hwf (by simpa only [Nat.add_zero] using ha)
    (by simpa only [Nat.add_zero] using hsub)).mono le_rfl
    fun _ _ h => by simpa only [Nat.add_zero] using h

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`readPackedGenProg`. -/
theorem realizesBounded_readPackedGen :
    RealizesBounded .exact readPackedGenProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (((base, offset), (k, w')), idx) _ => ∃ N, w = w' ∧ 0 < w ∧ k ≤ w ∧ idx < N ∧
        Fits w (base + offset + packedWords N k w))
      (fun _ _ => 0) := by
  let perm : Fin 10 ≃ Fin 10 := Equiv.swap 0 2
  let prep : {r : ℕ} → (Fin 5 → Fin r) → (Fin 10 → Fin r) → Code .exact r := fun src tmp =>
    .seq (.op (.exactBin .add (tmp 2) (src 0) (src 1)))
      (.seq (.op (.copy (tmp 1) (src 4)))
        (.seq (.op (.copy (tmp 8) (src 3))) (.op (.copy (tmp 9) (src 2)))))
  refine ⟨8, 38, fun _ src tmp => .seq (prep src tmp) (readPackedCode.rename (tmp ∘ perm)), ?_⟩
  intro r frontier src tmp hi hd hf hs
  have hperm_inj : Function.Injective (tmp ∘ perm) := hi.comp perm.injective
  refine ⟨?_, ?_⟩
  · simp [prep, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin, Code.readsWidth_rename,
      readPackedCode_not_readsWidth]
  · intro w ⟨⟨⟨base, offset⟩, ⟨k, w'⟩⟩, idx⟩ x hx hin ⟨N, heq, hw, hkw, hidx, hfit⟩ hv
    have hsrc0 : x.regs (src 0) = base := congrFun hin 0
    have hsrc1 : x.regs (src 1) = offset := congrFun hin 1
    have hsrc2 : x.regs (src 2) = k := congrFun hin 2
    have hsrc3 : x.regs (src 3) = w' := congrFun hin 3
    have hsrc4 : x.regs (src 4) = idx := congrFun hin 4
    have ⟨_, hbound₁, _⟩ :
        base + offset + wordOffset k w idx < x.regs frontier ∧
        base + offset + wordOffset k w idx + 1 < x.regs frontier ∧ True := by
      simpa [readPackedGenProg, readPackedProg, ← heq, StateTransitionSpec.ValidHistory,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
        StateTransitionSpec.runClient_map, Memory.spec, Memory.valid, Memory.read,
        memoryState] using hv
    have hprep_w : ∃ x₄, ExecWithin w (prep src tmp) x x₄ 4 ∧ x₄.mem = x.mem ∧
        x₄.regs (tmp 2) = base + offset ∧ x₄.regs (tmp 1) = idx ∧ x₄.regs (tmp 8) = w' ∧
        x₄.regs (tmp 9) = k ∧ ∀ i, (∀ j, tmp j ≠ i) → x₄.regs i = x.regs i := by
      dsimp only [prep]
      wram_exec [hsrc0, hsrc1]
      refine ⟨rfl, by wram_simp, by wram_simp [hsrc4], by wram_simp [hsrc3], by wram_simp [hsrc2],
        fun i hne => by wram_simp⟩
    obtain ⟨x₄, hprep, hmem₄, hr2₄, hr1₄, hr8₄, hr9₄, hfr₄⟩ := hprep_w
    have hreg_prep : IsRegOnlyCode (prep src tmp) := by
      simp [prep, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]
    obtain ⟨y_core, hex_core, hymem, _, _, hy2⟩ := readPackedCode_execBounded hw hkw hidx
      ((hprep.bounded hx).comap (tmp ∘ perm)) hr2₄ hr1₄ (heq ▸ hr8₄) hr9₄ hfit hbound₁
    have hpres (i : Fin r) (htmp : ∀ j, tmp j ≠ i) :
        (y_core.extend (tmp ∘ perm) x₄).regs i = x.regs i := by
      change Function.extend (tmp ∘ perm) y_core.regs x₄.regs i = x.regs i
      rw [Function.extend_apply' (f := tmp ∘ perm) _ _ _ fun ⟨j, hj⟩ => htmp (perm j) hj]
      exact hfr₄ i htmp
    have hfr_eq := hpres frontier hf
    refine ⟨y_core.extend (tmp ∘ perm) x₄, ?_, Memory.State.ext (hymem.trans hmem₄) hfr_eq,
      fun i => ?_, fun i _ htmp => hpres i htmp⟩
    · dsimp only [Realizes.execBounded]
      rw [hfr_eq]
      exact ((ExecBounded.of_execWithin_regOnly hreg_prep hprep).seq
        (hex_core.rename hperm_inj)).mono (by
          change 4 + 34 ≤ 38 * (2 + 0 + 1)
          omega)
    · obtain rfl : i = 0 := Fin.eq_zero i
      rw [clientResult_width]
      change ((y_core.extend (tmp ∘ perm) x₄).comap (tmp ∘ perm)).regs 2 =
        readPacked (base + offset) k w' x.mem idx
      rw [Data.comap_extend hperm_inj, hy2]
      dsimp only [Data.comap]
      rw [hmem₄, ← heq]

/-- Uniform exact packed reader for callers that use the ordinary realization calculus. -/
theorem realizes_readPackedGen :
    Realizes .exact readPackedGenProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (((base, offset), (k, w')), idx) _ => ∃ N, w = w' ∧ 0 < w ∧ k ≤ w ∧ idx < N ∧
        Fits w (base + offset + packedWords N k w))
      (fun _ _ => 0) :=
  realizesBounded_readPackedGen.toRealizes

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`writePackedGenProg`. -/
theorem realizesBounded_writePackedGen :
    RealizesBounded .exact writePackedGenProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w ((((base, offset), (k, w')), idx), _val) _ => ∃ N, w = w' ∧ 0 < w ∧ k ≤ w ∧ idx < N ∧
        Fits w (base + offset + packedWords N k w))
      (fun _ _ => 0) := by
  let prep : {r : ℕ} → (Fin 6 → Fin r) → (Fin 10 → Fin r) → Code .exact r := fun src tmp =>
    .seq (.op (.exactBin .add (tmp 0) (src 0) (src 1)))
      (.seq (.op (.copy (tmp 1) (src 4)))
        (.seq (.op (.copy (tmp 2) (src 5)))
          (.seq (.op (.copy (tmp 8) (src 3))) (.op (.copy (tmp 9) (src 2))))))
  refine ⟨9, 50, fun _ src tmp => .seq (prep src tmp) (writePackedCode.rename tmp), ?_⟩
  intro r frontier src tmp hi hd hf hs
  refine ⟨?_, ?_⟩
  · simp [prep, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin, Code.readsWidth_rename,
      writePackedCode_not_readsWidth]
  · intro w ⟨⟨⟨⟨base, offset⟩, ⟨k, w'⟩⟩, idx⟩, val⟩ x hx hin ⟨N, heq, hw, hkw, hidx, hfit⟩ hv
    subst heq
    have hsrc0 : x.regs (src 0) = base := congrFun hin 0
    have hsrc1 : x.regs (src 1) = offset := congrFun hin 1
    have hsrc2 : x.regs (src 2) = k := congrFun hin 2
    have hsrc3 : x.regs (src 3) = w := congrFun hin 3
    have hsrc4 : x.regs (src 4) = idx := congrFun hin 4
    have hsrc5 : x.regs (src 5) = val := congrFun hin 5
    have hbound₁ : base + offset + wordOffset k w idx + 1 < x.regs frontier := hv.2.2.1
    have hprep_w : ∃ x₅, ExecWithin w (prep src tmp) x x₅ 5 ∧ x₅.mem = x.mem ∧
        x₅.regs (tmp 0) = base + offset ∧ x₅.regs (tmp 1) = idx ∧ x₅.regs (tmp 2) = val ∧
        x₅.regs (tmp 8) = w ∧ x₅.regs (tmp 9) = k ∧
        ∀ i, (∀ j, tmp j ≠ i) → x₅.regs i = x.regs i := by
      dsimp only [prep]
      wram_exec [hsrc0, hsrc1]
      refine ⟨rfl, by wram_simp, by wram_simp [hsrc4], by wram_simp [hsrc5],
        by wram_simp [hsrc3], by wram_simp [hsrc2], fun i hne => by wram_simp⟩
    obtain ⟨x₅, hprep, hmem₅, hr0₅, hr1₅, hr2₅, hr8₅, hr9₅, hfr₅⟩ := hprep_w
    have hreg_prep : IsRegOnlyCode (prep src tmp) := by
      simp [prep, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]
    obtain ⟨y_core, hex_core, hymem, _, _, _⟩ := writePackedCode_execBounded (val := val) hw hkw
      hidx ((hprep.bounded hx).comap tmp) hr0₅ hr1₅ hr2₅ hr8₅ hr9₅ hfit hbound₁
    have hpres (i : Fin r) (htmp : ∀ j, tmp j ≠ i) :
        (y_core.extend tmp x₅).regs i = x.regs i := by
      change Function.extend tmp y_core.regs x₅.regs i = x.regs i
      rw [Function.extend_apply' (f := tmp) _ _ _ fun ⟨j, hj⟩ => htmp j hj]
      exact hfr₅ i htmp
    have hfr_eq := hpres frontier hf
    refine ⟨y_core.extend tmp x₅, ?_, ?_, fun i => i.elim0, fun i _ htmp => hpres i htmp⟩
    · dsimp only [Realizes.execBounded]
      rw [hfr_eq]
      exact ((ExecBounded.of_execWithin_regOnly hreg_prep hprep).seq
        (hex_core.rename hi)).mono (by
          change 5 + 45 ≤ 50 * (4 + 0 + 1)
          omega)
    · apply Memory.State.ext
      · change y_core.mem = writePacked (base + offset) k w x.mem idx val
        rw [hymem]
        dsimp only [Data.comap]
        rw [hmem₅]
      · exact hfr_eq

/-- Uniform parameter-free `Realizes .exact` certificate for `writePackedGenProg`. -/
theorem realizes_writePackedGen :
    Realizes .exact writePackedGenProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w ((((base, offset), (k, w')), idx), _val) _ => ∃ N, w = w' ∧ 0 < w ∧ k ≤ w ∧ idx < N ∧
        Fits w (base + offset + packedWords N k w))
      (fun _ _ => 0) :=
  realizesBounded_writePackedGen.toRealizes

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

end
