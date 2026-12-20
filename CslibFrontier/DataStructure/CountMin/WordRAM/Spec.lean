/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CountMin.WordRAM.Program
import CslibFrontier.DataStructure.WordRAM.SubroutineHelpers

/-!
# Word-RAM `StateTransitionImpl` and `DynamicCertificate` for Count-Min sketches

This module packages `Cslib.DataStructure.CountMin.WordRAM.subroutineCode` as a certified
`Cslib.DataStructure.WordRAM.StateTransitionImpl` over `Basis.exact`, lifts it instruction-for-
instruction to `Basis.standard` (`implStandard`), and projects it to a standalone
`Cslib.WordRAM.DynamicCertificate` with worst-case `O(d)` instruction bounds (`17 * d + 21` per
`update`, `20 * d + 21` per `query`, including canonical result recoding and `halt`).

Because `Rep` allows arbitrary fixed row seeds `s.seeds`, the standalone adaptive-client bound
`client_bound` applies both to zero-initialized sketches and to sketches initialized with random
seeds by `initRandCode` in `CountMin.WordRAM.Randomized`.

## Main definitions

* `Cslib.DataStructure.CountMin.WordRAM.impl`,
  `Cslib.DataStructure.CountMin.WordRAM.implStandard`: `WordRAM.StateTransitionImpl` certificates
  over `Basis.exact` and `Basis.standard`.
* `Cslib.DataStructure.CountMin.WordRAM.recoding`,
  `Cslib.DataStructure.CountMin.WordRAM.certificate`: paid 1-instruction canonical result recoding
  and standalone `DynamicCertificate` over `Basis.standard`.

## Main results

* `Cslib.DataStructure.CountMin.WordRAM.instruction_bound`: worst-case `O(d)` instruction bound
  per standalone `DynamicProgram` operation.
* `Cslib.DataStructure.CountMin.WordRAM.client_bound`: every admissible adaptive client executes
  from any valid `Rep` state in at most `history.length * (20 * d + 21)` standard Word-RAM
  instructions.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17][CLRS2009]
* [G. Cormode, S. Muthukrishnan, *An Improved Data Stream Summary: The Count-Min Sketch and its
  Applications*, Sections 3 and 4.1][CormodeMuthukrishnan2005]
-/

@[expose] public section

namespace Cslib.DataStructure.CountMin.WordRAM

open Cslib.WordRAM

private theorem fits_of_lt_two_pow_w0 {w₀ w x : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hx : x < 2 ^ w₀) : Fits w x := by
  change x < 2 ^ w
  exact hx.trans (Nat.pow_lt_pow_right (by omega) (by omega))

private theorem impl_arguments_fit {w d w₀ M : ℕ} [NeZero d] (hw₀ : 0 < w₀) (hM : M ≤ w₀)
    (hw : 2 * w₀ ≤ w)
    {s : SketchState d w₀ M} (o : CountMinOp) (hv : (spec w d w₀ M hM).valid s o)
    (i : Fin rCM) : Fits w (encodeOp o i) := by
  have : Fits w 1 := fits_one (by omega)
  cases o with
  | update x c =>
    have := fits_of_lt_two_pow_w0 hw₀ hw hv.1
    have := hv.2
    simp only [encodeOp]
    split_ifs <;> fits
  | query x =>
    have := fits_of_lt_two_pow_w0 hw₀ hw hv
    simp only [encodeOp]
    split_ifs <;> fits

private theorem impl_span_exec {w base d w₀ M : ℕ} [NeZero d]
    (hfit : Fits w (base + sketchSpace d M)) {x : Data rCM}
    (hfr : x.regs subroutineCode.frontierReg = base)
    (hpar : ∀ j : Fin 3, x.regs (subroutineCode.initParams j) = (![d, w₀, M] : Fin 3 → ℕ) j) :
    ∃ x₁, ExecWithin w subroutineCode.allocSpan x x₁ 8 ∧
      x₁.mem = x.mem ∧
      x₁.regs subroutineCode.baseReg = base ∧
      x₁.regs subroutineCode.frontierReg = base + sketchSpace d M ∧
      ∀ j : Fin 3, x₁.regs (subroutineCode.initParams j) = (![d, w₀, M] : Fin 3 → ℕ) j := by
  obtain ⟨x₁, he, hmem, hb, hfr₁, hk, hv, ha⟩ :=
    allocSpanCode_exec (NeZero.pos d) hfit hfr (hpar 0) (hpar 1) (hpar 2)
  exact ⟨x₁, he.within, hmem, hb, hfr₁, fun j => by fin_cases j <;> assumption⟩

private theorem impl_setup_exec {w base d w₀ M : ℕ} (hM : M ≤ w₀) {x₁ : Data rCM}
    (hbdd₁ : x₁.Bounded w) (hb₁ : x₁.regs subroutineCode.baseReg = base)
    (hfr₁ : x₁.regs subroutineCode.frontierReg = base + sketchSpace d M)
    (hpar₁ : ∀ j : Fin 3, x₁.regs (subroutineCode.initParams j) = (![d, w₀, M] : Fin 3 → ℕ) j)
    (hzero : ∀ a ∈ (Block.mk base (sketchSpace d M)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w subroutineCode.initSetup x₁ y 6 ∧
      y.regs subroutineCode.frontierReg = base + sketchSpace d M ∧
      Rep base d w₀ M w hM (SketchState.empty d w₀ M) y ∧
      0 ≤ 0 ∧ Modifies (Block.mk base (sketchSpace d M)).footprint x₁.mem y.mem := by
  obtain ⟨y, he, hybdd, hb, hfr, -, -, -, hd_m, hw0_m, hM_m, hrest, hmod⟩ :=
    initSetupCode_exec hbdd₁ hb₁ hfr₁ (hpar₁ 0) (hpar₁ 1) (hpar₁ 2)
  refine ⟨y, he.within, hfr, ?_, le_rfl, hmod⟩
  refine ⟨hybdd, hb, hd_m, hw0_m, hM_m, fun r => ?_, fun r j => ?_,
    by simp [SketchState.empty, fits_zero]⟩
  · rw [hrest _ (by unfold seedAddr; omega), hzero _ (seedAddr_mem_footprint r.isLt)]
    rfl
  · rw [hrest _ (by unfold counterAddr; omega),
      hzero _ (counterAddr_mem_footprint r.isLt j.isLt)]
    simp [SketchState.empty, CountMin.run, CountMin.get_zero]

/-- Certified `WordRAM.StateTransitionImpl` over `Basis.exact` realizing `spec w d w₀ M hM` in
`sketchSpace d M = 3 + d * (1 + 2 ^ M)` words with `O(d)` worst-case instructions per operation. -/
def impl {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec w d w₀ M hM) w base
      ![d, w₀, M] (SketchState.empty d w₀ M) :=
  Cslib.DataStructure.WordRAM.StateTransitionImpl.ofFn
    (space := sketchSpace d M) (spanTime := 8) (setupTime := 6) (initPotential := 0)
    (charge := fun _ o => opCharge d o)
    (rep := Rep base d w₀ M w hM)
    (potential := fun _ => 0)
    (encode := encodeOp)
    (argMatch := argMatch)
    (decode := decodeOp)
    (bounded := Rep.bounded)
    (arguments_fit := fun o hv i _ => by exact impl_arguments_fit hw₀ hM hw o hv i)
    (encode_matches := fun o regs => by cases o <;> simp +decide [argMatch, encodeOp])
    (rep_supported := fun hreg hmem hbdd hr => hr.congr (hreg rBase rfl) hmem hbdd)
    (potential_supported := fun _ _ _ => rfl)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j <;> decide)
    (incCur_eval := fun h1 hfit_inc => by
      exact Cslib.DataStructure.WordRAM.incCurAdd_eval h1 hfit_inc)
    (span_exec := fun _ hfr hpar => by exact impl_span_exec hfit hfr hpar)
    (setup_exec := fun hbdd₁ hb₁ hfr₁ hpar₁ hzero => by
      exact impl_setup_exec hM hbdd₁ hb₁ hfr₁ hpar₁ hzero)
    (step_exec := fun o hr hv harg => by
      obtain ⟨y, n, he, hn, hdec, hrep, hmod⟩ := opCode_spec hw₀ hM hw hfit o hr hv harg
      exact ⟨y, n, he, hdec, hrep, hmod, by omega⟩)

/-- Standard-basis Count-Min `WordRAM.StateTransitionImpl`, lifted instruction-for-instruction from
`Basis.exact`. -/
abbrev implStandard {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode.toStandard (spec w d w₀ M hM) w
      base ![d, w₀, M] (SketchState.empty d w₀ M) :=
  (impl hw₀ hM hw hfit).toStandard

/-- Paid 1-instruction canonical result recoding for standalone `DynamicProgram` projection. -/
def recoding {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    NativeResultRecoding CountMinOp.Result .standard rCM w
      (implStandard hw₀ hM hw hfit).decode (implStandard hw₀ hM hw hfit).rep
      (implStandard hw₀ hM hw hfit).potential :=
  NativeResultRecoding.ofCanonical rAns (fun _ => rAns)
    (fun | .update _ _ => .unit | .query _ => .nat)
    (fun o => by cases o <;> rfl)
    fun {s x} o a _ hd => by
      cases o with
      | update _ _ => cases a; rfl
      | query _ =>
        change some (x.regs rAns) = some a at hd
        cases hd
        rfl

/-- Standalone `DynamicCertificate` over `Basis.standard` for the Word-RAM Count-Min sketch. -/
def certificate {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    DynamicCertificate (D := spec w d w₀ M hM)
      ((implStandard hw₀ hM hw hfit).toDynamicProgram (recoding hw₀ hM hw hfit)) w :=
  (implStandard hw₀ hM hw hfit).toCertificate (recoding hw₀ hM hw hfit) (fun _ _ _ _ => trivial)

/-- Worst-case instruction bound `opCharge d o + 2` (`17 * d + 21` per `update`, `20 * d + 21`
per `query`) for standalone `DynamicProgram` calls over `Basis.standard`, including 1-instruction
canonical recoding and final `halt`. -/
theorem instruction_bound {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    DataStructure.Bound (certificate hw₀ hM hw hfit).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ o => opCharge d o + 2) := by
  intro s x o a y tr hr hv he
  exact (implStandard hw₀ hM hw hfit).toBound (recoding hw₀ hM hw hfit)
    (fun _ _ _ _ => trivial) (fun _ => rfl) hr hv he

/-- Every admissible adaptive client executes on the standard-basis Word-RAM Count-Min sketch from
any valid representation `Rep base d w₀ M w hM s x` (for arbitrary fixed row seeds `s.seeds`),
returning the exact specification answer in at most `history.length * (20 * d + 21)`
instructions. -/
theorem client_bound {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {β : Type*} (p : (spec w d w₀ M hM).Client β) {s : SketchState d w₀ M} {x : Data rCM}
    (hr : Rep base d w₀ M w hM s x)
    (hv : (spec w d w₀ M hM).ValidHistory s ((spec w d w₀ M hM).clientHistory s p)) :
    ∃ y traces,
      DataStructure.Executes
        (((implStandard hw₀ hM hw hfit).toDynamicProgram (recoding hw₀ hM hw hfit)).ExecOp w)
        p x ((spec w d w₀ M hM).clientResult s p) y traces ∧
      Rep base d w₀ M w hM ((spec w d w₀ M hM).clientState s p) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((spec w d w₀ M hM).clientHistory s p).length * (20 * d + 21) := by
  obtain ⟨y, traces, he, hy, htot⟩ :=
    (implStandard hw₀ hM hw hfit).run_client_bound (recoding hw₀ hM hw hfit)
      (fun _ _ _ _ => trivial) (fun _ => rfl) p hr hv
  have hcost := (spec w d w₀ M hM).totalCost_le_length_mul (fun _ o => opCharge d o + 2)
    (20 * d + 21) (fun _ o _ => by cases o <;> (simp only [opCharge]; omega)) hv
  exact ⟨y, traces, he, hy, htot.trans hcost⟩

end Cslib.DataStructure.CountMin.WordRAM
