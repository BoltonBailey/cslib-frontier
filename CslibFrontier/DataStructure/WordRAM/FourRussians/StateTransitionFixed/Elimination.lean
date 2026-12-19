/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFixed.Confinement
public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFixed.SubroutineWrap
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Fixed-Capacity Four-Russians Elimination Theorems for `StateTransitionImpl`

Compiles deterministic (`WordRAM.StateTransitionImpl`) and randomized
(`WordRAM.Randomized.StateTransitionImpl`) fixed-capacity data-structure implementations over
`MixedOpFamily` into plain `Basis.standard` implementations with hidden lookup tables.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.elimMixed_stateTransition`,
  `Cslib.DataStructure.WordRAM.FourRussians.elimFriendly_space_stateTransition`,
  `Cslib.DataStructure.WordRAM.FourRussians.elimFriendly_fullWord_stateTransition`: deterministic
  fixed-capacity table elimination (`(Lc, Lf)`, `Lc = 0`, and full-word `L = w`).
* `Cslib.DataStructure.WordRAM.FourRussians.elimMixed_randStateTransition`,
  `Cslib.DataStructure.WordRAM.FourRussians.elimFriendly_space_randStateTransition`,
  `Cslib.DataStructure.WordRAM.FourRussians.elimFriendly_fullWord_randStateTransition`: randomized
  fixed-capacity table elimination in the same three regimes.
-/

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.SeedCoupled (CoupledState)
open scoped ENNReal Cslib.WordRAM.FourRussians

universe u v z

/-! ## §1. Internal Fixed-Capacity Lowering Engine -/

section LowerCore

private abbrev FixedSpace {qTab : ℕ} (B : BankSpec qTab) (Lc Lf space0 : ℕ) : ℕ :=
  B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)

private abbrev WrappedRep {qTab r_ds : ℕ} (B : BankSpec qTab)
    (mScr w base space' Lc Lf : ℕ) (C_rep : Data r_ds → Prop)
    (z : Data (r_ds + subAuxCount qTab mScr)) : Prop :=
  (B.bank base w Lc Lf).Rep z.mem ∧ z.Bounded w ∧
    (∀ j, z.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr base space' w Lc Lf j) ∧
    C_rep (z.comap (Fin.castAdd (subAuxCount qTab mScr)))

private abbrev wrapCode {F : MixedOpFamily} {r_ds k_init k' qTab nScr mScr : ℕ}
    (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (aSpan iSetup : Code .standard (r_ds + subAuxCount qTab mScr))
    (iParams : Fin k' → Fin (r_ds + subAuxCount qTab mScr)) :
    Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k' :=
  { allocSpan := aSpan, initSetup := iSetup, code := compileMixedSubCode hmS emitOp P.code
    frontierReg := subFrontierReg r_ds qTab mScr, baseReg := subBaseReg r_ds qTab mScr
    initParams := iParams, curReg := Fin.castAdd _ P.curReg, zeroReg := Fin.castAdd _ P.zeroReg
    oneReg := Fin.castAdd _ P.oneReg
    incCur := Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.oneReg)
    input := Fin.addCases P.input (fun _ => false), output := Fin.castAdd _ P.output }

private abbrev SpanHyp {F : MixedOpFamily} {qTab r_ds k_init : ℕ} (B : BankSpec qTab)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (w base Lc Lf space0 spanTime : ℕ) (params : Fin k_init → ℕ) : Prop :=
  ∀ {x : Data r_ds},
    x.Bounded w → x.regs P.frontierReg = base + B.tableWords Lc Lf →
    (∀ j, x.regs (P.initParams j) = params j) →
    ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
      y.regs P.baseReg = base + B.tableWords Lc Lf ∧
      y.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
      ∀ j, y.regs (P.initParams j) = params j

private theorem fixedSpace_le_extra {qTab : ℕ} (B : BankSpec qTab) (Lc Lf space0 : ℕ) :
    FixedSpace B Lc Lf space0 ≤ space0 + B.extraWords Lc Lf := by
  dsimp only [FixedSpace, BankSpec.extraWords]
  omega

private theorem bank_rep_of_mod {qTab w base space0 Lc Lf : ℕ} {B : BankSpec qTab}
    {m₁ m₂ : ℕ → ℕ} (hrep : (B.bank base w Lc Lf).Rep m₁)
    (hmod : Modifies (Block.mk (base + B.tableWords Lc Lf) space0).footprint m₁ m₂) :
    (B.bank base w Lc Lf).Rep m₂ :=
  bank_rep_preserves_outside hrep fun a ha1 ha2 => hmod a fun hf => by
    simp only [Block.mem_footprint, Block.Owns] at hf
    omega

private theorem sub_mod_outer {qTab base space0 Lc Lf : ℕ} {B : BankSpec qTab} {m₁ m₂ : ℕ → ℕ}
    (hmod : Modifies (Block.mk (base + B.tableWords Lc Lf) space0).footprint m₁ m₂) :
    Modifies (Block.mk base (FixedSpace B Lc Lf space0)).footprint m₁ m₂ :=
  fun a ha => hmod a fun hf =>
    ha (aux_mem_footprint_sub (Nat.add_le_add_left (le_max_left _ _) _) hf)

private theorem fits_lc_of_aux {r_ds qTab mScr w tabBase space' Lc Lf : ℕ} {B : BankSpec qTab}
    {d : Data (r_ds + subAuxCount qTab mScr)} (hd : d.Bounded w)
    (haux : ∀ j, d.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr tabBase space' w Lc Lf j) :
    Fits w Lc := by
  have h := hd.1 (Fin.natAdd r_ds ⟨0, by
    dsimp only [subAuxCount]
    omega⟩)
  rwa [haux] at h

variable {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init k' : ℕ}

private theorem sub_arguments_fit {w mScr : ℕ} {P_in : Fin r_ds → Bool} {enc : Fin r_ds → ℕ}
    (hfit : ∀ i, P_in i = true → Fits w (enc i))
    (i : Fin (r_ds + subAuxCount qTab mScr)) (hi : Fin.addCases P_in (fun _ => false) i = true) :
    Fits w (Fin.addCases enc (fun _ => 0) i) := by
  induction i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] at hi ⊢
  · exact hfit _ hi
  · exact absurd hi Bool.false_ne_true

private theorem sub_encode_matches {mScr : ℕ} {P_in : Fin r_ds → Bool} {enc : Fin r_ds → ℕ}
    {argMatch : (Fin r_ds → ℕ) → Prop}
    (hm : ∀ regs : Fin r_ds → ℕ, argMatch (fun i => if P_in i = true then enc i else regs i))
    (regs : Fin (r_ds + subAuxCount qTab mScr) → ℕ) :
    argMatch ((fun i => if Fin.addCases P_in (fun _ => false) i = true then
        Fin.addCases enc (fun _ => 0) i else regs i) ∘ Fin.castAdd _) := by
  simpa only [Function.comp_def, Fin.addCases_left] using hm (regs ∘ Fin.castAdd _)

private theorem sub_rep_supported {w base space Lc Lf mScr : ℕ} (B : BankSpec qTab)
    {P_in : Fin r_ds → Bool} {C_rep : Data r_ds → Prop}
    (hC_sup : ∀ {x x' : Data r_ds},
      (∀ i, P_in i = false → x'.regs i = x.regs i) →
      (∀ a ∈ (Block.mk (base + B.tableWords Lc Lf) space).footprint, x'.mem a = x.mem a) →
      x'.Bounded w → C_rep x → C_rep x')
    {z z' : Data (r_ds + subAuxCount qTab mScr)}
    (hreg : ∀ i, Fin.addCases P_in (fun _ => false) i = false → z'.regs i = z.regs i)
    (hmem : ∀ a ∈ (Block.mk base (FixedSpace B Lc Lf space)).footprint, z'.mem a = z.mem a)
    (hz' : z'.Bounded w) (hz : WrappedRep B mScr w base (FixedSpace B Lc Lf space) Lc Lf C_rep z) :
    WrappedRep B mScr w base (FixedSpace B Lc Lf space) Lc Lf C_rep z' := by
  obtain ⟨hrepB, _, haux, hrepC⟩ := hz
  exact ⟨bank_rep_preserves_outside hrepB (fun a ha1 ha2 => hmem a (Block.mem_footprint.mpr
      ⟨ha1, by
        dsimp only [Block.Owns, FixedSpace]
        omega⟩)),
    hz', fun j => (hreg (Fin.natAdd r_ds j) (Fin.addCases_right j)).trans (haux j),
    hC_sup (x := z.comap _) (x' := z'.comap _)
      (fun i hi => hreg (Fin.castAdd _ i) ((Fin.addCases_left i).trans hi))
      (fun a ha => hmem a (aux_mem_footprint_sub (Nat.add_le_add_left (le_max_left _ _) _) ha))
      (hz'.comap _) hrepC⟩

private theorem sub_pot_supported {w base space Lc Lf mScr K : ℕ} (B : BankSpec qTab)
    {P_in : Fin r_ds → Bool} {C_rep : Data r_ds → Prop} {pot : Data r_ds → ℕ}
    (hpot : ∀ {x x' : Data r_ds},
      (∀ i, P_in i = false → x'.regs i = x.regs i) →
      (∀ a ∈ (Block.mk (base + B.tableWords Lc Lf) space).footprint, x'.mem a = x.mem a) →
      C_rep x → pot x' = pot x)
    {z z' : Data (r_ds + subAuxCount qTab mScr)}
    (hreg : ∀ i, Fin.addCases P_in (fun _ => false) i = false → z'.regs i = z.regs i)
    (hmem : ∀ a ∈ (Block.mk base (FixedSpace B Lc Lf space)).footprint, z'.mem a = z.mem a)
    (hz : WrappedRep B mScr w base (FixedSpace B Lc Lf space) Lc Lf C_rep z) :
    K * pot (z'.comap (Fin.castAdd _)) = K * pot (z.comap (Fin.castAdd _)) :=
  congrArg (K * ·) (hpot
    (fun i hi => hreg (Fin.castAdd _ i) ((Fin.addCases_left i).trans hi))
    (fun a ha => hmem a (aux_mem_footprint_sub (Nat.add_le_add_left (le_max_left _ _) _) ha))
    hz.2.2.2)

variable (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
  {P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
  {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}

private abbrev WrapSpan {qTab r_ds k' mScr : ℕ} (B : BankSpec qTab)
    (aSpan : Code .standard (r_ds + subAuxCount qTab mScr))
    (iParams : Fin k' → Fin (r_ds + subAuxCount qTab mScr))
    (w base Lc Lf space0 spanTime' : ℕ) (params' : Fin k' → ℕ) : Prop :=
  ∀ {x : Data (r_ds + subAuxCount qTab mScr)}, x.Bounded w →
    x.regs (subFrontierReg r_ds qTab mScr) = base → (∀ j, x.regs (iParams j) = params' j) →
    ∃ x₁, ExecWithin w aSpan x x₁ spanTime' ∧ x₁.mem = x.mem ∧
      x₁.regs (subBaseReg r_ds qTab mScr) = base ∧
      x₁.regs (subFrontierReg r_ds qTab mScr) = base + FixedSpace B Lc Lf space0 ∧
      ∀ j, x₁.regs (iParams j) = params' j

private abbrev PrefCert
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (iSetup : Code .standard (r_ds + subAuxCount qTab mScr))
    (iParams : Fin k' → Fin (r_ds + subAuxCount qTab mScr))
    (w base Lc Lf space0 prefTime : ℕ) (params : Fin k_init → ℕ) (params' : Fin k' → ℕ) : Prop :=
  ∀ {x₁ : Data (r_ds + subAuxCount qTab mScr)},
    x₁.Bounded w → x₁.regs (subBaseReg r_ds qTab mScr) = base →
    x₁.regs (subFrontierReg r_ds qTab mScr) = base + FixedSpace L.B Lc Lf space0 →
    (∀ j, x₁.regs (iParams j) = params' j) →
    (∀ a ∈ (Block.mk base (FixedSpace L.B Lc Lf space0)).footprint, x₁.mem a = 0) →
    Fits w Lc ∧ ∃ y₄,
      (L.B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + L.B.tableWords Lc Lf + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + L.B.tableWords Lc Lf) space0).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base (FixedSpace L.B Lc Lf space0)).footprint x₁.mem y₄.mem ∧
      (∀ {y t}, ExecWithin w (compileMixedSubCode hmS L.emitOp P.initSetup)
          (embedData (subAuxRegs L.B mScr base (FixedSpace L.B Lc Lf space0) w Lc Lf) y₄) y t →
        ExecWithin w iSetup x₁ y (prefTime + t)) ∧
      (∀ {μ t}, ExecCodeDist w (compileMixedSubCode hmS L.emitOp P.initSetup)
          (embedData (subAuxRegs L.B mScr base (FixedSpace L.B Lc Lf space0) w Lc Lf) y₄) μ t →
        ExecCodeDist w iSetup x₁ μ (prefTime + t))

private theorem prefCert_mixed (hmB : L.B.buildScr ≤ mScr)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    (hw0 : L.B.w₀ ≤ w) (hprog : ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + FixedSpace L.B Lc Lf space0))
    (hspan : SpanHyp L.B P w base Lc Lf space0 spanTime params) :
    PrefCert L mScr hmS P (wrapSubroutine L.B mScr hmB hmS L.emitOp P).initSetup
      (wrapSubroutine L.B mScr hmB hmS L.emitOp P).initParams w base Lc Lf space0
      (L.B.buildTime Lc Lf + bankSpanTime qTab + spanTime + mScr + 1)
      params (Fin.append params ![Lc, Lf, w]) := fun hx₁ hb hfr hpar hz =>
  let ⟨y₄, hy₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄, hmod₄⟩ := mixed_wrap_initPrefix L hmB hmS P
    halloc hpar_fr hw0 hprog hfit_sp hx₁ hb hfr hpar hz hspan
  ⟨fits_lc_of_wrapPar hx₁ hpar, y₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄, hmod₄,
    fun hy => hy₄.seq hy, fun hd => (ExecCodeDist.of_execWithin hy₄).seq_pure hd⟩

private theorem prefCert_fw (hmB : L.B.buildScr ≤ mScr)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    (hw0 : L.B.w₀ ≤ w) (hprog : ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + FixedSpace L.B 0 w space0))
    (hspan : SpanHyp L.B P w base 0 w space0 spanTime params) :
    PrefCert L mScr hmS P (wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initSetup
      (wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P).initParams w base 0 w space0
      (3 + (L.B.buildTime 0 w + bankSpanTime qTab + spanTime + mScr + 1)) params params :=
  fun hx₁ hb hfr hpar hz =>
    let ⟨x0, y₄, hx0, hm0, hy₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄, hmod₄⟩ := fw_initPrefix_core
      L.B hmB hmS L.emitOp P halloc hpar_fr hw0 hprog hfit_sp hx₁ hb hfr hpar hz hspan
    ⟨fits_zero w, y₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄,
      fun a ha => (hmod₄ a ha).trans (congrFun hm0 a),
      fun hy => (hx0.seq (hy₄.seq hy)).mono (by omega),
      fun hd => ((ExecCodeDist.of_execWithin hx0).seq_pure
        ((ExecCodeDist.of_execWithin hy₄).seq_pure hd)).congr_dist rfl (by
          simp only [Nat.cast_add, add_assoc]
          exact le_rfl)⟩

variable {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
  {aSpan iSetup : Code .standard (r_ds + subAuxCount qTab mScr)}
  {iParams : Fin k' → Fin (r_ds + subAuxCount qTab mScr)}
  {spanTime' prefTime : ℕ} {params' : Fin k' → ℕ}

section DetCore

variable (C : WordRAM.StateTransitionImpl (capSubroutine Lc Lf P) D w (base + L.B.tableWords Lc Lf)
    params s₀)
  (haw : max (aMax * Lf) w₀ ≤ w) (hok : (L.B.bank base w Lc Lf).Ok w) (hflf : Fits w Lf)
  (hfit_sp : Fits w (base + FixedSpace L.B Lc Lf C.space))

include haw hok hflf hfit_sp

private theorem sub_det_setup (hpref : PrefCert L mScr hmS P iSetup iParams w base Lc Lf C.space
      prefTime params params')
    (hinit : DetInitWritesOutside base (base + L.B.tableWords Lc Lf) C)
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hx₁ : x₁.Bounded w) (hb : x₁.regs (subBaseReg r_ds qTab mScr) = base)
    (hfr : x₁.regs (subFrontierReg r_ds qTab mScr) = base + FixedSpace L.B Lc Lf C.space)
    (hpar : ∀ j, x₁.regs (iParams j) = params' j)
    (hz : ∀ a ∈ (Block.mk base (FixedSpace L.B Lc Lf C.space)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w iSetup x₁ y (prefTime + max 1 (K₀ + nScr) * C.setupTime) ∧
      y.regs (subFrontierReg r_ds qTab mScr) = base + FixedSpace L.B Lc Lf C.space ∧
      WrappedRep L.B mScr w base (FixedSpace L.B Lc Lf C.space) Lc Lf (C.rep s₀) y ∧
      max 1 (K₀ + nScr) * C.potential (y.comap (Fin.castAdd _)) ≤
        max 1 (K₀ + nScr) * C.initPotential ∧
      Modifies (Block.mk base (FixedSpace L.B Lc Lf C.space)).footprint x₁.mem y.mem := by
  obtain ⟨hflc, y₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄, hmod₄, hex_p, _⟩ :=
    hpref hx₁ hb hfr hpar hz
  obtain ⟨y, n, ts, hn, ht, hout, _, hyrep, hypot, hymod⟩ := hinit hbd₄ hb₄ hfr₄ hp₄ hz₄
  have hex := compileMixedSubCode_traceExec L hmS haw hok hflc hflf hfit_sp hrep₄ hbd₄ ht hout
  exact ⟨_, hex_p (hex.mono (Nat.mul_le_mul_left _ hn)), subFrontier_embedRegs _ y,
    ⟨bank_rep_of_mod hrep₄ hymod, subAuxRegs_bounded hok hflc hflf hfit_sp (C.bounded hyrep),
      embedData_regs_natAdd _ y, by simpa only [comap_embedData] using hyrep⟩,
    by simpa only [comap_embedData] using Nat.mul_le_mul_left _ hypot,
    fun a ha => (sub_mod_outer hymod a ha).trans (hmod₄ a ha)⟩

private theorem sub_det_step (hstep_w : DetStepWritesOutside base (base + L.B.tableWords Lc Lf) C)
    {s : D.State} {z : Data (r_ds + subAuxCount qTab mScr)} (o : D.Op)
    (hz : WrappedRep L.B mScr w base (FixedSpace L.B Lc Lf C.space) Lc Lf (C.rep s) z)
    (hv : D.valid s o) (harg : C.argMatch o (z.regs ∘ Fin.castAdd _)) :
    let space' := FixedSpace L.B Lc Lf C.space
    let K := max 1 (K₀ + nScr)
    ∃ y s' a n, Exec w (compileMixedSubCode hmS L.emitOp P.code) z y n ∧ D.step s o s' a ∧
      C.decode o (y.regs ∘ Fin.castAdd _) = some a ∧
      WrappedRep L.B mScr w base space' Lc Lf (C.rep s') y ∧
      Modifies (Block.mk base space').footprint z.mem y.mem ∧
      n + K * C.potential (y.comap (Fin.castAdd _)) ≤
        K * C.charge s o + K * C.potential (z.comap (Fin.castAdd _)) := by
  let aux := subAuxRegs L.B mScr base (FixedSpace L.B Lc Lf C.space) w Lc Lf
  let K := max 1 (K₀ + nScr)
  obtain ⟨hrepB, hbd, haux, hrepC⟩ := hz
  obtain ⟨y, s', a, n, ts, ht, hout, hstep, hdec, hrepY, hmodY, hpot⟩ := hstep_w o hrepC hv harg
  have hzeq : z = embedData aux (z.comap (Fin.castAdd _)) := embedData_eq_of aux haux
  have hflc := fits_lc_of_aux hbd haux
  obtain ⟨m, hm, hexm⟩ := compileMixedSubCode_traceExec L hmS haw hok hflc hflf hfit_sp
    (x := z.comap (Fin.castAdd _)) hrepB (hbd.comap _) ht hout
  refine ⟨embedData aux y, s', a, m, hzeq ▸ hexm, hstep,
    by simpa only [show (embedData aux y).regs ∘ Fin.castAdd _ = y.regs from
      funext (embedData_regs_castAdd aux y)] using hdec,
    ⟨bank_rep_of_mod hrepB hmodY, subAuxRegs_bounded hok hflc hflf hfit_sp (C.bounded hrepY),
      embedData_regs_natAdd aux y, by simpa only [comap_embedData] using hrepY⟩,
    hzeq ▸ sub_mod_outer hmodY, ?_⟩
  rw [comap_embedData]
  exact (Nat.add_le_add_right hm _).trans
    ((Nat.mul_add K n _).symm.trans_le ((Nat.mul_le_mul_left K hpot).trans_eq (Nat.mul_add K _ _)))

private def detFixedImpl
    (hpar_nc : ∀ j, iParams j ∉ [Fin.castAdd _ P.curReg, Fin.castAdd _ P.zeroReg,
      Fin.castAdd _ P.oneReg])
    (hspan : WrapSpan L.B aSpan iParams w base Lc Lf C.space spanTime' params')
    (hpref : PrefCert L mScr hmS P iSetup iParams w base Lc Lf C.space prefTime params params')
    (hinit : DetInitWritesOutside base (base + L.B.tableWords Lc Lf) C)
    (hstep_w : DetStepWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    WordRAM.StateTransitionImpl (wrapCode hmS L.emitOp P aSpan iSetup iParams) D w base
      params' s₀ :=
  { space := FixedSpace L.B Lc Lf C.space, spanTime := spanTime'
    setupTime := prefTime + max 1 (K₀ + nScr) * C.setupTime
    initPotential := max 1 (K₀ + nScr) * C.initPotential
    charge := fun s o => max 1 (K₀ + nScr) * C.charge s o
    rep := fun s z => WrappedRep L.B mScr w base (FixedSpace L.B Lc Lf C.space) Lc Lf (C.rep s) z
    potential := fun z => max 1 (K₀ + nScr) * C.potential (z.comap (Fin.castAdd _))
    encode := fun o => Fin.addCases (C.encode o) (fun _ => 0)
    argMatch := fun o regs => C.argMatch o (regs ∘ Fin.castAdd _)
    decode := fun o regs => C.decode o (regs ∘ Fin.castAdd _), bounded := fun hz => hz.2.1
    arguments_fit := fun o hv => sub_arguments_fit (C.arguments_fit o hv)
    encode_matches := fun o => sub_encode_matches (C.encode_matches o)
    rep_supported := sub_rep_supported L.B (fun hr hm hb h => C.rep_supported hr hm hb h)
    potential_supported := sub_pot_supported L.B (fun hr hm h => C.potential_supported hr hm h)
    clear_nodup := sub_clear_nodup C.clear_nodup, params_not_clear := hpar_nc
    incCur_eval := sub_incCur_eval P.curReg P.oneReg rfl rfl rfl, span_exec := hspan
    setup_exec := sub_det_setup L mScr hmS C haw hok hflf hfit_sp hpref hinit
    step_exec := sub_det_step L mScr hmS C haw hok hflf hfit_sp hstep_w }

end DetCore

section RandCore

variable (C : Randomized.StateTransitionImpl (capSubroutine Lc Lf P) D w
    (base + L.B.tableWords Lc Lf) params s₀)
  (haw : max (aMax * Lf) w₀ ≤ w) (hok : (L.B.bank base w Lc Lf).Ok w) (hflf : Fits w Lf)
  (hfit_sp : Fits w (base + FixedSpace L.B Lc Lf C.space))

include haw hok hflf hfit_sp

private theorem sub_rand_setup (hpref : PrefCert L mScr hmS P iSetup iParams w base Lc Lf C.space
      prefTime params params')
    (hinit : RandInitWritesOutside base (base + L.B.tableWords Lc Lf) C)
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hx₁ : x₁.Bounded w) (hb : x₁.regs (subBaseReg r_ds qTab mScr) = base)
    (hfr : x₁.regs (subFrontierReg r_ds qTab mScr) = base + FixedSpace L.B Lc Lf C.space)
    (hpar : ∀ j, x₁.regs (iParams j) = params' j)
    (hz : ∀ a ∈ (Block.mk base (FixedSpace L.B Lc Lf C.space)).footprint, x₁.mem a = 0) :
    ∃ ν₀ : PMF (C.Seed × Data (r_ds + subAuxCount qTab mScr)),
      ExecCodeDist w iSetup x₁ (ν₀.map Prod.snd)
          (prefTime + max 1 (K₀ + nScr) * C.setupTime) ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
        ∀ p ∈ ν₀.support,
          p.2.regs (subFrontierReg r_ds qTab mScr) = base + FixedSpace L.B Lc Lf C.space ∧
          WrappedRep L.B mScr w base (FixedSpace L.B Lc Lf C.space) Lc Lf (C.rep p.1 s₀) p.2 ∧
          max 1 (K₀ + nScr) * C.potential p.1 (p.2.comap (Fin.castAdd _)) ≤
            max 1 (K₀ + nScr) * C.initPotential ∧
          Modifies (Block.mk base (FixedSpace L.B Lc Lf C.space)).footprint x₁.mem p.2.mem := by
  let aux := subAuxRegs L.B mScr base (FixedSpace L.B Lc Lf C.space) w Lc Lf
  obtain ⟨hflc, y₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄, hmod₄, _, hdist_p⟩ :=
    hpref hx₁ hb hfr hpar hz
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := hinit hbd₄ hb₄ hfr₄ hp₄ hz₄
  obtain ⟨hc_dist, hsupp⟩ := compileMixedSubCode_execCodeDistAvoid L hmS haw hok
    hflc hflf hfit_sp hrep₄ hbd₄ hdist
  refine ⟨ν₀.map (Prod.map id (embedData aux)),
    hdist_p (hc_dist.congr_dist (by
      rw [PMF.map_comp, PMF.map_comp]
      rfl) le_rfl),
    fun θ => (PMF.map_comp ..).symm ▸ hseed θ, fun p hp => ?_⟩
  supp_cases hp with ⟨⟨θ, y⟩, hmem, rfl⟩
  obtain ⟨_, hyrep, hypot, hymod⟩ := hp₀ (θ, y) hmem
  obtain ⟨hrepY, hbdY⟩ := hsupp y ((PMF.mem_support_map_iff ..).2 ⟨(θ, y), hmem, rfl⟩)
  exact ⟨subFrontier_embedRegs aux y,
    ⟨hrepY, subAuxRegs_bounded hok hflc hflf hfit_sp hbdY, embedData_regs_natAdd aux y,
      by simpa only [Prod.map, id_eq, comap_embedData] using hyrep⟩,
    by simpa only [Prod.map, id_eq, comap_embedData] using Nat.mul_le_mul_left _ hypot,
    fun a ha => (sub_mod_outer hymod a ha).trans (hmod₄ a ha)⟩

private theorem sub_rand_step
    (hstep_w : RandStepWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    let space' := FixedSpace L.B Lc Lf C.space
    let K := max 1 (K₀ + nScr)
    ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)))),
      (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧
        WrappedRep L.B mScr w base space' Lc Lf (C.rep t.seed t.state) t.data ∧
        C.argMatch o (t.data.regs ∘ Fin.castAdd _)) →
      ∃ (μ_step : CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)) →
          PMF (CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr))))
        (T_step : CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          ExecCodeDist w (compileMixedSubCode hmS L.emitOp P.code) t.data
            ((μ_step t).map CoupledState.data) (T_step t) ∧
          ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
            D.step t.state o q.state a ∧ C.decode o (q.data.regs ∘ Fin.castAdd _) = some a ∧
            WrappedRep L.B mScr w base space' Lc Lf (C.rep q.seed q.state) q.data ∧
            Modifies (Block.mk base space').footprint t.data.mem q.data.mem) ∧
        (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
        (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q *
            ((K * C.potential q.seed (q.data.comap (Fin.castAdd _)) : ℕ) : ℝ≥0∞))) ≤
          ∑' t, ν t * (((K * C.charge t.state o : ℕ) : ℝ≥0∞) +
            ((K * C.potential t.seed (t.data.comap (Fin.castAdd _)) : ℕ) : ℝ≥0∞)) := by
  intro space' K o ν hss hseed hsupp
  let aux := subAuxRegs L.B mScr base space' w Lc Lf
  let proj (t : CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr))) :
      CoupledState C.Seed D.State (Data r_ds) := ⟨t.seed, t.state, t.data.comap (Fin.castAdd _)⟩
  let emb (q : CoupledState C.Seed D.State (Data r_ds)) :
      CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)) :=
    ⟨q.seed, q.state, embedData aux q.data⟩
  obtain ⟨μ_step, T_step, hstep, hseed', hss', hamort⟩ := hstep_w o (ν.map proj)
    (fun hs => let ⟨s, hs⟩ := hss hs
      ⟨s, fun _ ht => let ⟨u, hu, he⟩ := (PMF.mem_support_map_iff ..).mp ht
        he ▸ hs u hu⟩)
    (by simpa only [PMF.map_comp, Function.comp_def] using hseed)
    (fun _ ht => by
      supp_cases ht with ⟨u, hu, rfl⟩
      exact ⟨(hsupp u hu).1, (hsupp u hu).2.1.2.2.2, (hsupp u hu).2.2⟩)
  refine ⟨fun t => (μ_step (proj t)).map emb, fun t => (K : ℝ≥0∞) * T_step (proj t),
    fun t ht => ?_,
    fun θ' => by simpa only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      using hseed' θ',
    fun hs => let ⟨s', hs'⟩ := hss' hs
      ⟨s', fun _ hq => by
        supp_cases hq with ⟨t, ht, q0, hq0, rfl⟩
        exact hs' q0 ((PMF.mem_support_bind_iff ..).mpr
          ⟨proj t, (PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩, hq0⟩)⟩, ?_⟩
  · obtain ⟨hdist, hq⟩ := hstep (proj t) ((PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)
    obtain ⟨_, ⟨hrepB, hbd_t, haux, hrepC⟩, _⟩ := hsupp t ht
    have hteq : t.data = embedData aux (proj t).data := embedData_eq_of aux haux
    have hflc := fits_lc_of_aux hbd_t haux
    obtain ⟨hc_dist, hsupp_d⟩ := compileMixedSubCode_execCodeDistAvoid L hmS haw hok
      hflc hflf hfit_sp (x := (proj t).data) hrepB (C.bounded hrepC) hdist
    refine ⟨by simpa only [hteq, emb, PMF.map_comp, Function.comp_def] using hc_dist,
      fun q hqm => ?_⟩
    supp_cases hqm with ⟨q0, hq0, rfl⟩
    obtain ⟨a, ha, hdec, hrepq, hmodq⟩ := hq q0 hq0
    obtain ⟨hrepY, hbdY⟩ := hsupp_d q0.data ((PMF.mem_support_map_iff ..).mpr ⟨q0, hq0, rfl⟩)
    exact ⟨a, ha, by simpa only [emb, embedData_regs_castAdd, Function.comp_def] using hdec,
      ⟨hrepY, subAuxRegs_bounded hok hflc hflf hfit_sp hbdY,
        embedData_regs_natAdd aux q0.data, by simpa only [emb, comap_embedData] using hrepq⟩,
      hteq ▸ sub_mod_outer hmodq⟩
  · have ham' := mul_le_mul_of_nonneg_left hamort (a := (K : ℝ≥0∞)) bot_le
    simp only [Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left] at ham'
    refine (tsum_congr fun t => ?_).trans_le (ham'.trans_eq (tsum_congr fun t => ?_))
    · simp only [Cslib.Probability.PMF.tsum_map_mul, emb, comap_embedData, Nat.cast_mul,
        mul_left_comm _ (K : ℝ≥0∞), ENNReal.tsum_mul_left, mul_add]
    · simp only [proj, Nat.cast_mul, mul_add, mul_left_comm]

private noncomputable def randFixedImpl
    (hpar_nc : ∀ j, iParams j ∉ [Fin.castAdd _ P.curReg, Fin.castAdd _ P.zeroReg,
      Fin.castAdd _ P.oneReg])
    (hspan : WrapSpan L.B aSpan iParams w base Lc Lf C.space spanTime' params')
    (hpref : PrefCert L mScr hmS P iSetup iParams w base Lc Lf C.space prefTime params params')
    (hinit : RandInitWritesOutside base (base + L.B.tableWords Lc Lf) C)
    (hstep_w : RandStepWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    Randomized.StateTransitionImpl (wrapCode hmS L.emitOp P aSpan iSetup iParams) D w base
      params' s₀ :=
  { Seed := C.Seed, seedLaw := C.seedLaw, seedSlack := C.seedSlack
    seedSlack_ne_top := C.seedSlack_ne_top, singleState := C.singleState
    space := FixedSpace L.B Lc Lf C.space, spanTime := spanTime'
    setupTime := prefTime + max 1 (K₀ + nScr) * C.setupTime
    initPotential := max 1 (K₀ + nScr) * C.initPotential
    charge := fun s o => max 1 (K₀ + nScr) * C.charge s o
    rep := fun θ s z =>
      WrappedRep L.B mScr w base (FixedSpace L.B Lc Lf C.space) Lc Lf (C.rep θ s) z
    potential := fun θ z => max 1 (K₀ + nScr) * C.potential θ (z.comap (Fin.castAdd _))
    encode := fun o => Fin.addCases (C.encode o) (fun _ => 0)
    argMatch := fun o regs => C.argMatch o (regs ∘ Fin.castAdd _)
    decode := fun o regs => C.decode o (regs ∘ Fin.castAdd _), bounded := fun hz => hz.2.1
    arguments_fit := fun o hv => sub_arguments_fit (C.arguments_fit o hv)
    encode_matches := fun o => sub_encode_matches (C.encode_matches o)
    rep_supported := sub_rep_supported L.B (fun hr hm hb h => C.rep_supported hr hm hb h)
    potential_supported := sub_pot_supported L.B (fun hr hm h => C.potential_supported hr hm h)
    clear_nodup := sub_clear_nodup C.clear_nodup, params_not_clear := hpar_nc
    incCur_eval := sub_incCur_eval P.curReg P.oneReg rfl rfl rfl, span_exec := hspan
    setup_exec := sub_rand_setup L mScr hmS C haw hok hflf hfit_sp hpref hinit
    step_exec := sub_rand_step L mScr hmS C haw hok hflf hfit_sp hstep_w }

end RandCore

end LowerCore

/-! ## §2. Fixed-Capacity Table-Elimination Theorems -/

public section

/-- Eliminate `MixedOpFamily` operations from a deterministic `StateTransitionImpl` whose
`allocSpan` uses only standard ops (`Code.AllOps Op.IsStandard`), whose `initParams` avoid
`frontierReg`, and whose init/step memory writes satisfy `DetInitWritesOutside` and
`DetStepWritesOutside` outside the table region `[base, base + tabW Lc Lf)`, adding
parameters `(Lc, Lf, w)` (`k_init + 3`). -/
theorem elimMixed_stateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : WordRAM.StateTransitionImpl (capSubroutine Lc Lf P) D w
          (base + tabW Lc Lf) params s₀),
        max (aMax * Lf) wMin ≤ w →
        Fits w (base + C.space + extra Lc Lf) →
        DetInitWritesOutside base (base + tabW Lc Lf) C →
        DetStepWritesOutside base (base + tabW Lc Lf) C →
        ∃ C' : WordRAM.StateTransitionImpl P' D w base (Fin.append params ![Lc, Lf, w]) s₀,
          C'.space ≤ C.space + extra Lc Lf ∧ C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ K * C.setupTime + C.spanTime + build Lc Lf + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    hnw1, hnw2, hnw3, hbd, hbounds⟩ := exists_mixed_lower_ctx F P hε
  obtain ⟨hpf, hpi⟩ := wrap_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), C_bd,
    bankSpanTime qTab + 9, L.B.tableWords, L.B.extraWords,
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 4,
    wrapSubroutine L.B mScr hmB hmS L.emitOp P,
    hpf, hpi, rfl, rfl, hnw1, hnw2, hnw3, hbd, fun C haw' hfit hinit hstep_w => ?_⟩
  obtain ⟨haw, hw0, hprog, hflf, _, hfit_sp, hok⟩ := mixed_setup_ok hbounds haw' hfit
  refine ⟨detFixedImpl L mScr hmS C haw hok hflf hfit_sp
      (sub_params_not_clear_wrap C.params_not_clear)
      (sub_span_exec_wrap L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
      (prefCert_mixed L mScr hmS hmB halloc hpar_fr hw0 hprog hfit_sp C.span_exec) hinit hstep_w,
    fixedSpace_le_extra L.B _ _ _, ?_, ?_, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩
  · dsimp only [detFixedImpl]
    omega
  · dsimp only [detFixedImpl]
    omega

/-- Space-efficient `Lc = 0`, `Lf = L` deterministic specialization under `L ≤ logWidth Cw M`,
assuming standard `allocSpan`, `initParams` disjoint from `frontierReg`, and table-avoiding writes
(`DetInitWritesOutside`, `DetStepWritesOutside`), hoisting `(extra L, build L)` bounds outside
`Fits`. -/
theorem elimFriendly_space_stateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : WordRAM.StateTransitionImpl (capSubroutine 0 L P) D w
          (base + tabW L) params s₀),
        max (aMax * L) wMin ≤ w → Fits w (base + C.space + extra L) →
        DetInitWritesOutside base (base + tabW L) C →
        DetStepWritesOutside base (base + tabW L) C →
        ∃ C' : WordRAM.StateTransitionImpl P' D w base (Fin.append params ![0, L, w]) s₀,
          C'.space ≤ C.space + extra L ∧ C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ K * C.setupTime + C.spanTime + build L + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C₀, K_span, tabW, extra, build, P', hpf, hpi, hpin, hpout,
    hnw1, hnw2, hnw3, hbd, helim⟩ := elimMixed_stateTransition F P halloc hpar_fr
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  exact ⟨rAux, aMax, wMin, K, 3 * C₀, K_span, tabW 0, extra 0, build 0,
    P', hpf, hpi, hpin, hpout, hnw1, hnw2, hnw3, fun L => (hbd 0 L).1,
    fun {L M} hL_log => let ⟨_, he, hb⟩ := hbd 0 L
      ⟨bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using he),
        bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using hb)⟩,
    fun C haw hfit hinit hstep => helim C haw hfit hinit hstep⟩

/-- Full-word `L = w` deterministic specialization under `FullWordFriendly`, keeping unchanged
parameters `params : Fin k_init → ℕ` via `Op.width`, assuming standard `allocSpan`, `initParams`
disjoint from `frontierReg`, and table-avoiding writes (`DetInitWritesOutside`,
`DetStepWritesOutside`). At a fixed width, `wMin ≤ w` and the per-implementation
address-headroom guard `Fits w (base + C.space + extra w)` (i.e.
`base + C.space + extra w < 2 ^ w`) are the two numerical guards of the execution clause. The
`w ≤ logWidth Cw M` premise is used separately in the preceding conjunct to bound `extra w` and
`build w` by `O((max M 1) ^ δ)` in terms of `M`. -/
theorem elimFriendly_fullWord_stateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : WordRAM.StateTransitionImpl (capSubroutine 0 w P) D w
          (base + tabW w) params s₀),
        wMin ≤ w → Fits w (base + C.space + extra w) →
        DetInitWritesOutside base (base + tabW w) C →
        DetStepWritesOutside base (base + tabW w) C →
        ∃ C' : WordRAM.StateTransitionImpl P' D w base params s₀,
          C'.space ≤ C.space + extra w ∧ C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ K * C.setupTime + C.spanTime + build w + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hmS, hnw, htab, hbd_log, hbounds⟩ :=
    exists_fw_lower_ctx F hfull P Cw hδ
  obtain ⟨hpf, hpi⟩ := wrap_fw_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, bankSpanTime qTab + 9,
    L.B.tableWords 0, L.B.extraWords 0,
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 4,
    wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P,
    hpf, hpi, rfl, rfl, hnw, htab, hbd_log, ?_⟩
  intro D w base params s₀ C hwm hfit hinit hstep_w
  obtain ⟨hw0', hw0, hprog, _, hfit_sp, hok⟩ := fw_setup_ok hbounds hwm hfit
  refine ⟨detFixedImpl L mScr hmS C (max_le (one_mul w).le hw0') hok Nat.lt_two_pow_self hfit_sp
      (sub_params_not_clear_fw C.params_not_clear)
      (sub_span_exec_fw L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
      (prefCert_fw L mScr hmS hmB halloc hpar_fr hw0 hprog hfit_sp C.span_exec) hinit hstep_w,
    fixedSpace_le_extra L.B _ _ _, ?_, ?_, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩
  · dsimp only [detFixedImpl]
    omega
  · dsimp only [detFixedImpl]
    omega

/-- Randomized fixed-capacity `MixedOpFamily` table elimination preserving `Seed`, `seedLaw`,
`seedSlack`, and `singleState`, assuming standard `allocSpan`, `initParams` disjoint from
`frontierReg`, and table-avoiding writes (`RandInitWritesOutside`, `RandStepWritesOutside`),
adding parameters `(Lc, Lf, w)` (`k_init + 3`). -/
theorem elimMixed_randStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Randomized.StateTransitionImpl (capSubroutine Lc Lf P) D w
          (base + tabW Lc Lf) params s₀),
        max (aMax * Lf) wMin ≤ w →
        Fits w (base + C.space + extra Lc Lf) →
        RandInitWritesOutside base (base + tabW Lc Lf) C →
        RandStepWritesOutside base (base + tabW Lc Lf) C →
        ∃ C' : Randomized.StateTransitionImpl P' D w base (Fin.append params ![Lc, Lf, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ C'.space ≤ C.space + extra Lc Lf ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build Lc Lf + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : Data (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    hnw1, hnw2, hnw3, hbd, hbounds⟩ := exists_mixed_lower_ctx F P hε
  obtain ⟨hpf, hpi⟩ := wrap_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), C_bd,
    bankSpanTime qTab + 9, L.B.tableWords, L.B.extraWords,
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 4,
    wrapSubroutine L.B mScr hmB hmS L.emitOp P,
    hpf, hpi, rfl, rfl, hnw1, hnw2, hnw3, hbd, fun C haw' hfit hinit hstep_w => ?_⟩
  obtain ⟨haw, hw0, hprog, hflf, _, hfit_sp, hok⟩ := mixed_setup_ok hbounds haw' hfit
  refine ⟨randFixedImpl L mScr hmS C haw hok hflf hfit_sp
      (sub_params_not_clear_wrap C.params_not_clear)
      (sub_span_exec_wrap L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
      (prefCert_mixed L mScr hmS hmB halloc hpar_fr hw0 hprog hfit_sp C.span_exec) hinit hstep_w,
    rfl, HEq.rfl, rfl, rfl, fixedSpace_le_extra L.B _ _ _, ?_, ?_,
    rfl, fun _ _ => rfl, rfl, rfl, HEq.rfl⟩
  · dsimp only [randFixedImpl]
    omega
  · dsimp only [randFixedImpl]
    exact rand_setup_time_le (by omega)

/-- Space-efficient `Lc = 0`, `Lf = L` randomized specialization under `L ≤ logWidth Cw M`,
assuming standard `allocSpan`, `initParams` disjoint from `frontierReg`, and table-avoiding writes
(`RandInitWritesOutside`, `RandStepWritesOutside`), hoisting `(extra L, build L)` bounds outside
`Fits`. -/
theorem elimFriendly_space_randStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Randomized.StateTransitionImpl (capSubroutine 0 L P) D w
          (base + tabW L) params s₀),
        max (aMax * L) wMin ≤ w → Fits w (base + C.space + extra L) →
        RandInitWritesOutside base (base + tabW L) C →
        RandStepWritesOutside base (base + tabW L) C →
        ∃ C' : Randomized.StateTransitionImpl P' D w base (Fin.append params ![0, L, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ C'.space ≤ C.space + extra L ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build L + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : Data (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C₀, K_span, tabW, extra, build, P', hpf, hpi, hpin, hpout,
    hnw1, hnw2, hnw3, hbd, helim⟩ := elimMixed_randStateTransition F P halloc hpar_fr
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  exact ⟨rAux, aMax, wMin, K, 3 * C₀, K_span, tabW 0, extra 0, build 0,
    P', hpf, hpi, hpin, hpout, hnw1, hnw2, hnw3, fun L => (hbd 0 L).1,
    fun {L M} hL_log => let ⟨_, he, hb⟩ := hbd 0 L
      ⟨bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using he),
        bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using hb)⟩,
    fun C haw hfit hinit hstep => helim C haw hfit hinit hstep⟩

/-- Full-word `L = w` randomized specialization under `FullWordFriendly`, keeping unchanged
parameters `params : Fin k_init → ℕ` via `Op.width`, assuming standard `allocSpan`, `initParams`
disjoint from `frontierReg`, and table-avoiding writes (`RandInitWritesOutside`,
`RandStepWritesOutside`). At a fixed width, `wMin ≤ w` and the per-implementation
address-headroom guard `Fits w (base + C.space + extra w)` (i.e.
`base + C.space + extra w < 2 ^ w`) are the two numerical guards of the execution clause. The
`w ≤ logWidth Cw M` premise is used separately in the preceding conjunct to bound `extra w` and
`build w` by `O((max M 1) ^ δ)` in terms of `M`. -/
theorem elimFriendly_fullWord_randStateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Randomized.StateTransitionImpl (capSubroutine 0 w P) D w
          (base + tabW w) params s₀),
        wMin ≤ w → Fits w (base + C.space + extra w) →
        RandInitWritesOutside base (base + tabW w) C →
        RandStepWritesOutside base (base + tabW w) C →
        ∃ C' : Randomized.StateTransitionImpl P' D w base params s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ C'.space ≤ C.space + extra w ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build w + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : Data (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hmS, hnw, htab, hbd_log, hbounds⟩ :=
    exists_fw_lower_ctx F hfull P Cw hδ
  obtain ⟨hpf, hpi⟩ := wrap_fw_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, bankSpanTime qTab + 9,
    L.B.tableWords 0, L.B.extraWords 0,
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 4,
    wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P,
    hpf, hpi, rfl, rfl, hnw, htab, hbd_log, ?_⟩
  intro D w base params s₀ C hwm hfit hinit hstep_w
  obtain ⟨hw0', hw0, hprog, _, hfit_sp, hok⟩ := fw_setup_ok hbounds hwm hfit
  refine ⟨randFixedImpl L mScr hmS C (max_le (one_mul w).le hw0') hok Nat.lt_two_pow_self hfit_sp
      (sub_params_not_clear_fw C.params_not_clear)
      (sub_span_exec_fw L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
      (prefCert_fw L mScr hmS hmB halloc hpar_fr hw0 hprog hfit_sp C.span_exec) hinit hstep_w,
    rfl, HEq.rfl, rfl, rfl, fixedSpace_le_extra L.B _ _ _, ?_, ?_,
    rfl, fun _ _ => rfl, rfl, rfl, HEq.rfl⟩
  · dsimp only [randFixedImpl]
    omega
  · dsimp only [randFixedImpl]
    exact rand_setup_time_le (by omega)

end

/-! ## §3. Inline Non-Vacuous Sanity Checks -/

section NonVacuity

private def stfPopFam : MixedOpFamily :=
  ⟨0, 1, Fin.elim0, ![popcountBitOp], fun i => i.elim0,
    Fin.forall_fin_one.mpr popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly⟩

private abbrev stfPopSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn (Result := fun _ : Unit => ℕ)
    (fun (s : ℕ) _ => (s, popcountBitOp 3 ⟨s % 8, Nat.mod_lt s (by decide)⟩)) (fun _ _ => True)

private def stfPopRaw :
    Cslib.WordRAM.SubroutineCode (stfPopFam.toBasis .standard none none) 8 0 :=
  { allocSpan := .seq (.op (.copy 3 4))
      (.seq (.op (.const 6 1)) (.op (.alu (.inl (.bin .add)) 4 ![4, 6])))
    initSetup := .seq (.op (.const 6 5)) (.op (.store 3 6))
    code := .seq (.op (.load 6 3))
      (.seq (.op (.const 7 3)) (.op (.alu (.inr ⟨0, by decide⟩) 5 ![7, 6])))
    frontierReg := 4, baseReg := 3, initParams := Fin.elim0, curReg := 0, zeroReg := 1
    oneReg := 2, incCur := .alu (.inl (.bin .add)) 0 ![0, 2], input := fun _ => false
    output := 5 }

private theorem stfPop_span {w tabW : ℕ} (hft : Fits w (tabW + 1))
    {x : Data 8} (h4 : x.regs 4 = tabW) :
    ∃ y, ExecWithin w (capMixedCode 0 3 stfPopRaw.allocSpan) x y 3 ∧ y.mem = x.mem ∧
      y.regs 3 = tabW ∧ y.regs 4 = tabW + 1 ∧ ∀ j : Fin 0, y.regs (Fin.elim0 j) = Fin.elim0 j := by
  apply WP.exists_execWithin
  simp only [stfPopRaw, capMixedCode]
  refine WP.seq (WP.copy h4 (WP.seq (WP.const (by fits) (WP.alu ?_ hft
    ⟨le_rfl, rfl, rfl, Data.set_regs_self .., fun j => j.elim0⟩))))
  simp only [stfPopFam, MixedOpFamily.toBasis, extendBitOps, StandardOp.eval, BinOp.eval,
    StandardOp.arity, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Data.set_regs_of_ne (by decide : (4 : Fin 8) ≠ 6),
    Data.set_regs_of_ne (by decide : (4 : Fin 8) ≠ 3), h4, Data.set_regs_self]

private theorem stfPop_init {w tabW : ℕ} (hw : 4 ≤ w) {x₁ : Data 8} (hx₁ : x₁.Bounded w)
    (h3 : x₁.regs 3 = tabW) (h4 : x₁.regs 4 = tabW + 1) :
    ∃ y n ts, n ≤ 2 ∧ TraceExec w (capMixedCode 0 3 stfPopRaw.initSetup) x₁ y n ts ∧
      (∀ a ∈ Probe.writes ts, a < 0 ∨ tabW ≤ a) ∧ y.regs 4 = tabW + 1 ∧
      (5 = 5 ∧ y.Bounded w ∧ y.regs 3 = tabW ∧ y.mem tabW = 5) ∧ 0 ≤ 0 ∧
      Modifies (Block.mk tabW 1).footprint x₁.mem y.mem := by
  let Bw := stfPopFam.toBasis .standard (some 0) (some 3)
  have t1 : TraceExec (B := Bw) w (.op (.const 6 5)) x₁ (x₁.set 6 5) 1 _ :=
    .op (by simp only [Op.eval, Data.put_of_fits (by fits : Fits w 5)])
  have t2 : TraceExec (B := Bw) w (.op (.store 3 6)) (x₁.set 6 5)
      ((x₁.set 6 5).write tabW 5) 1 _ :=
    .op (by simp only [Op.eval, Data.set_regs_of_ne (by decide : (3 : Fin 8) ≠ 6),
      Data.set_regs_self, h3])
  exact ⟨_, 2, _, le_rfl, t1.seq t2, fun a ha => Or.inr (by
      simp only [Probe.writes_append, Op.probes, Probe.writes,
        Data.set_regs_of_ne (by decide : (3 : Fin 8) ≠ 6), h3, Finset.mem_union,
        Finset.notMem_empty, Finset.mem_singleton, or_false, false_or] at ha
      exact ha.symm.le),
    h4, ⟨rfl, (hx₁.set (by fits)).write (by fits), h3, Data.write_mem_self ..⟩, le_rfl, fun a ha =>
    Data.write_mem_of_ne (fun (he : a = tabW) => ha (Block.mem_footprint.mpr ⟨he ▸ le_rfl, by
      dsimp only [Block.Owns]
      omega⟩)) _⟩

private theorem stfPop_step {w tabW : ℕ} (hw : 4 ≤ w) {s : ℕ} {x : Data 8}
    (hs : s = 5) (hx : x.Bounded w) (h3 : x.regs 3 = tabW) (hm : x.mem tabW = 5) :
    ∃ y s' a n ts, TraceExec w (capMixedCode 0 3 stfPopRaw.code) x y n ts ∧
      (∀ addr ∈ Probe.writes ts, addr < 0 ∨ tabW ≤ addr) ∧
      stfPopSpec.step s () s' a ∧ some (y.regs 5) = some a ∧
      (s' = 5 ∧ y.Bounded w ∧ y.regs 3 = tabW ∧ y.mem tabW = 5) ∧
      Modifies (Block.mk tabW 1).footprint x.mem y.mem ∧ n + 0 ≤ 3 + 0 := by
  let Bw := stfPopFam.toBasis .standard (some 0) (some 3)
  let x1 := x.set 6 5
  let x2 := x1.set 7 3
  have t1 : TraceExec (B := Bw) w (.op (.load 6 3)) x x1 1 _ :=
    .op (by simp only [Op.eval, h3, hm, x1])
  have t2 : TraceExec (B := Bw) w (.op (.const 7 3)) x1 x2 1 _ :=
    .op (by simp only [Op.eval, Data.put_of_fits (by fits : Fits w 3), x2])
  have hval : Bw.interp w (.inr ⟨0, by decide⟩) (x2.regs ∘ ![7, 6]) = some 2 := by
    have hargs : x2.regs ∘ ![7, 6] = ![3, 5] := funext fun i => by fin_cases i <;> rfl
    simp only [Bw, stfPopFam, MixedOpFamily.toBasis, extendBitOps, hargs]
    decide
  have t3 : TraceExec (B := Bw) w (.op (.alu (.inr ⟨0, by decide⟩) 5 ![7, 6])) x2
      (x2.set 5 2) 1 _ :=
    .op (by
      change (Bw.interp w (.inr ⟨0, by decide⟩) (x2.regs ∘ ![7, 6]) >>= Data.put w x2 5) = _
      rw [hval]
      exact Data.put_of_fits (by fits))
  exact ⟨x2.set 5 2, 5, 2, 3, _, t1.seq (t2.seq t3), fun _ ha => by
      simp only [Probe.writes_append, Op.probes, Probe.writes, Finset.union_empty,
        Finset.notMem_empty] at ha,
    Prod.ext hs.symm (hs ▸ (by decide : popcountBitOp 3 ⟨5 % 8, by decide⟩ = 2).symm),
    congrArg some (Data.set_regs_self ..),
    ⟨rfl, ((hx.set (by fits)).set (by fits)).set (by fits), h3, hm⟩, fun _ _ => rfl, le_rfl⟩

private theorem stfPop_incCur {w : ℕ} {x : Data 8} (h1 : x.regs 2 = 1)
    (hf : Fits w (x.regs 0 + 1)) :
    (capSubroutine 0 3 stfPopRaw).incCur.eval w x = some (x.set 0 (x.regs 0 + 1)) := by
  simp only [capSubroutine, stfPopRaw, capMixedOp, Op.eval, MixedOpFamily.toBasis, extendBitOps,
    StandardOp.eval, BinOp.eval, StandardOp.arity, Fin.isValue, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, Option.bind_eq_bind,
    Option.bind_some, Data.put_of_fits hf]

private noncomputable def stfPopDetImpl {w tabW : ℕ} (hw : 4 ≤ w) (hft : Fits w (tabW + 1)) :
    WordRAM.StateTransitionImpl (capSubroutine 0 3 stfPopRaw) stfPopSpec w tabW Fin.elim0 5 :=
  { space := 1, spanTime := 3, setupTime := 2, initPotential := 0, charge := fun _ _ => 3
    rep := fun s x => s = 5 ∧ x.Bounded w ∧ x.regs 3 = tabW ∧ x.mem tabW = 5
    potential := fun _ => 0, encode := fun _ _ => 0, argMatch := fun _ _ => True
    decode := fun _ regs => some (regs 5), bounded := fun h => h.2.1
    arguments_fit := fun _ _ _ hi => absurd hi Bool.false_ne_true
    encode_matches := fun _ _ => trivial
    rep_supported := fun hr hm hx ⟨hs, _, h3, h5⟩ => ⟨hs, hx, (hr 3 rfl).trans h3,
      (hm tabW (Block.mem_footprint.mpr ⟨le_rfl, Nat.lt_succ_self tabW⟩)).trans h5⟩
    potential_supported := fun _ _ _ => rfl, clear_nodup := by decide
    params_not_clear := fun j => j.elim0, incCur_eval := stfPop_incCur
    span_exec := fun _ h4 _ => stfPop_span hft h4
    setup_exec := fun hx₁ h3 h4 _ _ =>
      let ⟨y, n, _, hn, ht, _, hf, hr, hp, hm⟩ := stfPop_init hw hx₁ h3 h4
      ⟨y, ⟨n, hn, ht.exec⟩, hf, hr, hp, hm⟩
    step_exec := fun _ ⟨hs, hx, h3, hm⟩ _ _ =>
      let ⟨y, s', a, n, _, ht, _, hst, hd, hr, hmd, hp⟩ := stfPop_step hw hs hx h3 hm
      ⟨y, s', a, n, ht.exec, hst, hd, hr, hmd, hp⟩ }

private theorem stfPop_env {r wMin aMax : ℕ} {tabW extra : ℕ → ℕ}
    (P' : Cslib.WordRAM.SubroutineCode .standard r 3) (htab : tabW 3 ≤ extra 3)
    (hpf : ∀ j, P'.initParams j ≠ P'.frontierReg) (hpi : Function.Injective P'.initParams) :
    let w := max (max 7 wMin) (max (aMax * 3) (extra 3 + 2))
    4 ≤ w ∧ w ≤ logWidth 1 (2 ^ w) ∧ max (aMax * 3) wMin ≤ w ∧
      Fits w (0 + 1 + extra 3) ∧ Fits w (0 + tabW 3 + 1) ∧
      ∀ sp : ℕ, (sp + 5 ∉ (Block.mk 0 sp).footprint) ∧
        ∃ x0 : Data r, x0.Bounded w ∧ x0.regs P'.frontierReg = 0 ∧
          (∀ j, x0.regs (P'.initParams j) = Fin.append Fin.elim0 ![0, 3, w] j) ∧
          (∀ a ∈ (Block.mk 0 sp).footprint, x0.mem a = 0) ∧ x0.mem (sp + 5) = 99 := by
  intro w
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hfit : Fits w (0 + 1 + extra 3) :=
    (show 0 + 1 + extra 3 < w by omega).trans Nat.lt_two_pow_self
  refine ⟨by omega, by simp only [logWidth, one_mul, Nat.log_pow Nat.one_lt_two, Nat.le_add_right],
    by omega, hfit, by fits, fun sp => ⟨fun h => by
      simp only [Block.mem_footprint, Block.Owns, zero_add] at h
      omega,
    ⟨fun i => if i = P'.initParams 1 then 3 else if i = P'.initParams 2 then w else 0,
      fun a => if a = sp + 5 then 99 else 0⟩,
    ⟨fun _ => by
        dsimp only
        split_ifs <;> fits,
      fun _ => by
        dsimp only
        split_ifs <;> fits⟩,
    by simp only [(hpf 1).symm, (hpf 2).symm, ↓reduceIte],
    fun j => by fin_cases j <;> simp [hpi.eq_iff],
    fun a ha => by
      simp only [Block.mem_footprint, Block.Owns, zero_add] at ha
      exact ite_eq_right_iff.mpr fun h => by omega,
    by simp only [↓reduceIte]⟩⟩

private theorem stfPop_input_false {rAux : ℕ}
    {P' : Cslib.WordRAM.SubroutineCode .standard (8 + rAux) 3}
    (hpin : P'.input = Fin.addCases stfPopRaw.input (fun _ => false)) (i : Fin (8 + rAux)) :
    P'.input i = false := by
  rw [hpin]
  induction i using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right, stfPopRaw]

private theorem stfPop_decode_out {rAux : ℕ}
    {P' : Cslib.WordRAM.SubroutineCode .standard (8 + rAux) 3}
    {dec : Unit → (Fin (8 + rAux) → ℕ) → Option ℕ} {regs : Fin (8 + rAux) → ℕ} {s' a : ℕ}
    (hpout : P'.output = Fin.castAdd rAux stfPopRaw.output)
    (hdec_eq : dec = fun _ r => some ((r ∘ Fin.castAdd rAux) 5))
    (hst : stfPopSpec.step 5 () s' a) (hdec : dec () regs = some a) :
    dec () regs = some 2 ∧ regs P'.output = 2 := by
  have hpc : popcountBitOp 3 ⟨5 % 8, by decide⟩ = 2 := by decide
  have hdec2 : dec () regs = some 2 := by
    rcases Prod.mk.inj hst with ⟨_, hw1⟩
    rwa [hw1, hpc] at hdec
  exact ⟨hdec2, hpout.symm ▸ Option.some.inj
    (by simpa only [hdec_eq, stfPopRaw, Function.comp_apply] using hdec2)⟩

private example :
    ∃ (rAux C_bd : ℕ) (extra : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (8 + rAux) 3) (w M : ℕ)
      (C' : WordRAM.StateTransitionImpl P' stfPopSpec w 0 (Fin.append Fin.elim0 ![0, 3, w]) 5)
      (y : Data (8 + rAux)),
      ¬P'.allocSpan.ReadsWidth ∧ ¬P'.initSetup.ReadsWidth ∧ ¬P'.code.ReadsWidth ∧
        ((extra 3 : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
        C'.decode () y.regs = some 2 ∧ y.regs P'.output = 2 ∧ y.mem (C'.space + 5) = 99 := by
  obtain ⟨rAux, aMax, wMin, _, C_bd, _, tabW, extra, _, P', hpf, hpi, hpin, hpout, hnw1, hnw2, hnw3,
    htab, hbd, helim⟩ := elimFriendly_space_stateTransition stfPopFam stfPopRaw
      ⟨trivial, trivial, trivial⟩ (fun j => j.elim0) 1 (δ := 1 / 2) (by norm_num)
  obtain ⟨hw4, hlog, haw, hfit, htw, henv⟩ :=
    stfPop_env (wMin := wMin) (aMax := aMax) P' (htab 3) hpf (hpi fun a => a.elim0)
  obtain ⟨C', _, _, _, _, _, _, hdec_eq, _⟩ := helim (base := 0) (stfPopDetImpl hw4 htw) haw hfit
    (fun hx₁ h3 h4 _ _ => stfPop_init hw4 hx₁ h3 h4)
    (fun _ ⟨hs, hx, h3, hm⟩ _ _ => stfPop_step hw4 hs hx h3 hm)
  obtain ⟨hout, x0, hx0, hf0, hp0, hz0, hs0⟩ := henv C'.space
  obtain ⟨x1, hx1, hm1, hb1, hf1, hp1⟩ := C'.span_exec hx0 hf0 hp0
  obtain ⟨x2, _, _, hr2, _, hm2⟩ := C'.setup_exec (hx1.bounded hx0) hb1 hf1 hp1
    (fun a ha => (congrFun hm1 a).trans (hz0 a ha))
  obtain ⟨y, _, _, _, _, hst, hdec, _, hmy, _⟩ := C'.step_exec () hr2 trivial (by
    simpa only [stfPop_input_false hpin, Bool.false_eq_true, ↓reduceIte] using
      C'.encode_matches () x2.regs)
  have hna : ¬stfPopRaw.allocSpan.ReadsWidth := by rintro (h | h | h) <;> cases h
  obtain ⟨hdec2, hout2⟩ := stfPop_decode_out hpout hdec_eq hst hdec
  exact ⟨rAux, C_bd, extra, P', _, 2 ^ _, C', y,
    hnw1 hna, hnw2 hna (by rintro (h | h) <;> cases h),
    hnw3 (by rintro (h | h | h) <;> cases h), (hbd ((by omega : 3 ≤ _).trans hlog)).1,
    hdec2, hout2, by rw [hmy _ hout, hm2 _ hout, congrFun hm1, hs0]⟩

private example :
    ∃ (rAux : ℕ) (P' : Cslib.WordRAM.SubroutineCode .standard (8 + rAux) 3) (w : ℕ)
      (C' : Randomized.StateTransitionImpl P' stfPopSpec w 0 (Fin.append Fin.elim0 ![0, 3, w]) 5)
      (q : Data (8 + rAux)),
      C'.decode () q.regs = some 2 ∧ q.regs P'.output = 2 ∧ q.mem (C'.space + 5) = 99 := by
  obtain ⟨rAux, aMax, wMin, _, _, _, tabW, extra, _, P', hpf, hpi, hpin, hpout, _, _, _, htab, _,
    helim⟩ := elimFriendly_space_randStateTransition stfPopFam stfPopRaw
      ⟨trivial, trivial, trivial⟩ (fun j => j.elim0) 1 (δ := 1 / 2) (by norm_num)
  obtain ⟨hw4, _, haw, hfit, htw, henv⟩ :=
    stfPop_env (wMin := wMin) (aMax := aMax) P' (htab 3) hpf (hpi fun a => a.elim0)
  obtain ⟨C', _, _, _, _, _, _, _, _, _, _, hdec_eq, _⟩ := helim (base := 0)
    (stfPopDetImpl hw4 htw).toRandomized haw hfit
    (DetInitWritesOutside.toRandomized (fun hx₁ h3 h4 _ _ => stfPop_init hw4 hx₁ h3 h4))
    (DetStepWritesOutside.toRandomized (fun _ ⟨hs, hx, h3, hm⟩ _ _ => stfPop_step hw4 hs hx h3 hm))
  obtain ⟨hout, x0, hx0, hf0, hp0, hz0, hs0⟩ := henv C'.space
  obtain ⟨x1, hx1, hm1, hb1, hf1, hp1⟩ := C'.span_exec hx0 hf0 hp0
  obtain ⟨ν₀, _, hs₀, hsp₀⟩ := C'.setup_exec (hx1.bounded hx0) hb1 hf1 hp1
    (fun a ha => (congrFun hm1 a).trans (hz0 a ha))
  obtain ⟨μs, _, hst, _, _, _⟩ := C'.step_exec () (ν₀.map fun p => ⟨p.1, 5, p.2⟩)
    (fun _ => ⟨5, fun _ h => by
      supp_cases h with ⟨_, _, rfl⟩
      rfl⟩)
    (fun θ' => by simpa only [PMF.map_comp, Function.comp_def] using hs₀ θ')
    (fun _ h => by
      supp_cases h with ⟨p, hp, rfl⟩
      exact ⟨trivial, (hsp₀ p hp).2.1, by
        simpa only [stfPop_input_false hpin, Bool.false_eq_true, ↓reduceIte] using
          C'.encode_matches () p.2.regs⟩)
  obtain ⟨p0, hp0m⟩ := ν₀.support_nonempty
  obtain ⟨q, hqm⟩ := (μs ⟨p0.1, 5, p0.2⟩).support_nonempty
  obtain ⟨_, ha, hdec, _, hmy⟩ :=
    (hst _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨p0, hp0m, rfl⟩)).2 q hqm
  obtain ⟨hdec2, hout2⟩ := stfPop_decode_out hpout hdec_eq ha hdec
  exact ⟨rAux, P', _, C', q.data, hdec2, hout2,
    by rw [hmy _ hout, (hsp₀ p0 hp0m).2.2.2 _ hout, congrFun hm1, hs0]⟩

end NonVacuity

end Cslib.DataStructure.WordRAM.FourRussians
