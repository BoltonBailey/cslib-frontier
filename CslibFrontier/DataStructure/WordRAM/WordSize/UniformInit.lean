/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.StateTransition
public import CslibFrontier.DataStructure.WordRAM.WordSize.Lanes

/-!
# Trailing-Parameter Binding and Uniform Word-RAM Initialization Gadgets

Basis-parametric trailing initialization-parameter binding (`bindLastInitParam` for
`SubroutineCode`, `SubroutineBase`, and `StateTransitionImpl`), uniform runtime span/allocation
preludes (`SpanAccessHyp`, `uniformSpanPrefix`, `uniformAllocSpan`), and parameterized
body/subroutine builders (`wrapBidirBodyWith`, `uniformInitSetupWith`, `adjustSubroutineCodeWith`).
-/

universe u v z

public section

namespace Cslib.WordRAM

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of a `SubroutineCode` by
prepending a 2-register initializer rule `initRule` (writing the bound parameter into
`P.initParams (Fin.last k_init)` using `P.curReg` as scratch) to `allocSpan` and `initSetup`,
leaving `code` untouched. -/
@[expose] def SubroutineCode.bindLastInitParam {B : Basis} {r k_init : ℕ}
    (P : SubroutineCode B r (k_init + 1)) (initRule : Code B 2) : SubroutineCode B r k_init :=
  let init := initRule.rename
    (fun | 0 => P.initParams (Fin.last k_init) | 1 => P.curReg : Fin 2 → Fin r)
  { allocSpan := .seq init P.allocSpan
    initSetup := .seq init P.initSetup
    code := P.code
    frontierReg := P.frontierReg
    baseReg := P.baseReg
    initParams j := P.initParams (Fin.castSucc j)
    curReg := P.curReg
    zeroReg := P.zeroReg
    oneReg := P.oneReg
    incCur := P.incCur
    input := P.input
    output := P.output }

/-- Shared `span_exec` transport across `SubroutineCode.bindLastInitParam`, reused by deterministic
and randomized certificate combinators. -/
theorem SubroutineCode.bindLastInitParam_span_exec {B : Basis} {r k_init w base space spanTime v
    T_init : ℕ} {P : SubroutineCode B r (k_init + 1)} {params : Fin k_init → ℕ}
    (hcl : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup)
    (hpc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg])
    {initRule : Code B 2}
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j))
    (hspan : ∀ {x : Data r}, x.Bounded w → x.regs P.frontierReg = base →
      (∀ j, x.regs (P.initParams j) = Fin.snoc (α := fun _ => ℕ) params v j) →
      ∃ x₁, ExecWithin w P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = base ∧ x₁.regs P.frontierReg = base + space ∧
        ∀ j, x₁.regs (P.initParams j) = Fin.snoc (α := fun _ => ℕ) params v j)
    {x : Data r} (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs ((P.bindLastInitParam initRule).initParams j) = params j) :
    ∃ x₁, ExecWithin w (P.bindLastInitParam initRule).allocSpan x x₁ (T_init + spanTime) ∧
      x₁.mem = x.mem ∧ x₁.regs P.baseReg = base ∧ x₁.regs P.frontierReg = base + space ∧
      ∀ j, x₁.regs ((P.bindLastInitParam initRule).initParams j) = params j := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl hpc
  obtain ⟨x', hx', hx'b, hm', hv', hout⟩ :=
    WordSize.runWidthRule_execWithin (hpc (Fin.last k_init)).1 hinit hx
  obtain ⟨x₁, hx₁, hm₁, hb₁, hfr₁, hpar₁⟩ := hspan hx'b
    ((hout P.frontierReg hlast_fr.symm (Ne.symm hcl.1.2.2.2)).trans hfr)
    (Fin.lastCases (by simpa using hv') fun j => by
      simpa using (hout _ (hlast_par j).symm (hpc (Fin.castSucc j)).1).trans (hpar j))
  exact ⟨x₁, hx'.seq hx₁, hm₁.trans hm', hb₁, hfr₁,
    fun j => by simpa [SubroutineCode.bindLastInitParam] using hpar₁ (Fin.castSucc j)⟩

/-- Shared `initSetup` prefix transport across `SubroutineCode.bindLastInitParam`, yielding an
intermediate state `x'` ready for `P.initSetup`. -/
theorem SubroutineCode.bindLastInitParam_setup_args {B : Basis} {r k_init w base space v
    T_init : ℕ} {P : SubroutineCode B r (k_init + 1)} {params : Fin k_init → ℕ}
    (hcl : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup)
    (hpc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg])
    {initRule : Code B 2}
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j))
    {x₁ : Data r} (hx₁ : x₁.Bounded w) (hb₁ : x₁.regs P.baseReg = base)
    (hfr₁ : x₁.regs P.frontierReg = base + space)
    (hpar₁ : ∀ j, x₁.regs ((P.bindLastInitParam initRule).initParams j) = params j)
    (hz₁ : ∀ a ∈ (Block.mk base space).footprint, x₁.mem a = 0) :
    ∃ x', ExecWithin w
        (initRule.rename
          (fun | 0 => P.initParams (Fin.last k_init) | 1 => P.curReg : Fin 2 → Fin r))
        x₁ x' T_init ∧
      x'.Bounded w ∧ x'.mem = x₁.mem ∧ x'.regs P.baseReg = base ∧
      x'.regs P.frontierReg = base + space ∧
      (∀ j, x'.regs (P.initParams j) = Fin.snoc (α := fun _ => ℕ) params v j) ∧
      ∀ a ∈ (Block.mk base space).footprint, x'.mem a = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl hpc
  obtain ⟨x', hx', hx'b, hm', hv', hout⟩ :=
    WordSize.runWidthRule_execWithin (hpc (Fin.last k_init)).1 hinit hx₁
  exact ⟨x', hx', hx'b, hm',
    (hout P.baseReg hlast_base.symm (Ne.symm hcl.1.2.2.1)).trans hb₁,
    (hout P.frontierReg hlast_fr.symm (Ne.symm hcl.1.2.2.2)).trans hfr₁,
    Fin.lastCases (by simpa using hv') fun j => by
      simpa using (hout _ (hlast_par j).symm (hpc (Fin.castSucc j)).1).trans (hpar₁ j),
    fun a ha => (congrFun hm' a).trans (hz₁ a ha)⟩

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of any `SubroutineBase` via a
write-free 2-register initializer rule `initRule`, preserving `space`, `charge`, `rep`, and `code`.
-/
@[expose] def SubroutineBase.bindLastInitParam {B : Basis} {r k_init w base v T_init : ℕ}
    {State : Type*} {O : Type*} {Result : O → Type*} {valid : State → O → Prop}
    {P : SubroutineCode B r (k_init + 1)} {params : Fin k_init → ℕ} {s₀ : State}
    (C : SubroutineBase P Result valid w base (Fin.snoc params v) s₀)
    (initRule : Code B 2)
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j)) :
    SubroutineBase (P.bindLastInitParam initRule) Result valid w base params s₀ where
  space := C.space
  spanTime := T_init + C.spanTime
  setupTime := T_init + C.setupTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  encode := C.encode
  argMatch := C.argMatch
  decode := C.decode
  bounded := C.bounded
  arguments_fit := C.arguments_fit
  encode_matches := C.encode_matches
  rep_supported := C.rep_supported
  potential_supported := C.potential_supported
  clear_nodup := C.clear_nodup
  params_not_clear j := C.params_not_clear (Fin.castSucc j)
  incCur_eval := C.incCur_eval
  span_exec hx hfr hpar := P.bindLastInitParam_span_exec C.clear_nodup C.params_not_clear hinit
    hlast_fr hlast_par C.span_exec hx hfr hpar
  setup_exec hx₁ hb₁ hfr₁ hpar₁ hz₁ :=
    let ⟨_, hx', hx'b, hm', hb', hfr', hpar', hz'⟩ :=
      P.bindLastInitParam_setup_args C.clear_nodup C.params_not_clear hinit hlast_base hlast_fr
        hlast_par hx₁ hb₁ hfr₁ hpar₁ hz₁
    let ⟨y, hy, hfry, hrep, hpot, hmod⟩ := C.setup_exec hx'b hb' hfr' hpar' hz'
    ⟨y, hx'.seq hy, hfry, hrep, hpot, hm' ▸ hmod⟩

end Cslib.WordRAM

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of any `StateTransitionImpl`
via a write-free 2-register initializer rule `initRule`, preserving `space`, `charge`, `rep`, and
`code` across arbitrary bases `B`. -/
@[expose] def Cslib.DataStructure.WordRAM.StateTransitionImpl.bindLastInitParam
    {B : Cslib.WordRAM.Basis} {r_ds k_init w base v T_init : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds (k_init + 1)}
    {D : Cslib.DataStructure.StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : Cslib.DataStructure.WordRAM.StateTransitionImpl P D w base (Fin.snoc params v) s₀)
    (initRule : Cslib.WordRAM.Code B 2)
    (hinit : ∀ x : Cslib.WordRAM.Data 2, x.Bounded w →
      ∃ y, Cslib.WordRAM.ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl (P.bindLastInitParam initRule) D w base params
      s₀ where
  toSubroutineBase :=
    C.toSubroutineBase.bindLastInitParam initRule hinit hlast_base hlast_fr hlast_par
  step_exec := C.step_exec

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize
open scoped Cslib.WordRAM.WordSize
open Cslib.WordRAM.Multiword (radix value_eq_zero_of_forall one_lt_radix)
open Cslib.WordRAM.Multiword.Exact (clearCode isRegOnly_clearCode exec_clearCode)
open Cslib.DataStructure Cslib.DataStructure.WordRAM

/-! ## §1. Uniform runtime initialization preludes and span computation -/

/-- Instruction bound for clearing `r * d` logical limbs and packing `k_init` parameters. -/
abbrev uniformInitPrefixSteps (r d k_init : ℕ) : ℕ := r * d + packSteps d k_init

/-- Additive overhead of `uniformAllocSpan` outside `detStepFactor * cert.spanTime`. -/
abbrev uniformSpanOverhead (r cap k_init w₁ w₂ : ℕ) : ℕ :=
  1 + uniformInitPrefixSteps r (3 * cap) k_init + detBodyOverhead r cap w₁ w₂ +
    unpackSteps (3 * cap) k_init + setFrontierLimbSteps (3 * cap)

/-- Additive deterministic setup overhead outside the scaled `detStepFactor * spanTime` and
`detStepFactor * setupTime` terms. -/
abbrev detSetupOverhead (r C k_init w₁ w₂ : ℕ) : ℕ :=
  uniformInitPrefixSteps r (3 * C) k_init + detBodyOverhead r C w₁ w₂ +
    detBodyOverhead r C w₁ w₂ + setFrontierLimbSteps (3 * C)

private def uniformInitPrefix (r d k_init : ℕ) (initParams : Fin k_init → Fin r) :
    Code .exact (multiRegs r d + r) :=
  .seq (clearCode (List.ofFn (Fin.castLE (show r * d ≤ multiRegs r d + r by grind))))
    (packSelectedRegs r d (List.ofFn initParams))

private theorem uniformInitPrefix_exec {r d k_init base w₁ w₂ : ℕ}
    (initParams : Fin k_init → Fin r) {params : Fin k_init → ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    {x : Data (multiRegs r d + r)} (hx : x.Bounded w₂) (hb : x.regs (subBaseReg r d) = base)
    (hw : x.regs (subWidthReg r d) = w₁)
    (hpar : ∀ j, x.regs (lane r d (initParams j)) = params j) :
    ∃ u xVirt,
      ExecWithin w₂ (uniformInitPrefix r d k_init initParams) x u
        (uniformInitPrefixSteps r d k_init) ∧
      u.Bounded w₂ ∧ u.mem = x.mem ∧
      MultiRel r d base 0 w₁ w₂ xVirt (u.comap (Fin.castAdd r)) ∧
      xVirt.Bounded w₁ ∧ (∀ i, i ∉ List.ofFn initParams → xVirt.regs i = 0) ∧
      (∀ j, xVirt.regs (initParams j) = params j) ∧ xVirt.mem = fun _ => 0 := by
  let clearDs := List.ofFn (Fin.castLE (show r * d ≤ multiRegs r d + r by grind))
  obtain ⟨u₁, h1, hz₁, hm₁, hp₁⟩ := exec_clearCode (w := w₂) clearDs x
  have hp₁_ge (i : Fin (multiRegs r d + r)) (hi : r * d ≤ i.val) : u₁.regs i = x.regs i :=
    hp₁ i fun hm => match List.mem_ofFn.mp hm with | ⟨k, hk⟩ => by grind
  have hlimb_z (i : Fin r) (j : _) (hj : j ∈ multiLimbList r d i) :
      u₁.regs (Fin.castAdd r j) = 0 :=
    match List.mem_ofFn.mp hj with
    | ⟨k, hk⟩ => hk ▸ hz₁ _ (List.mem_ofFn.mpr ⟨⟨_, multiLimb_lt r d i k⟩, Fin.ext rfl⟩)
  have h0_rel : MultiRel r d base 0 w₁ w₂ ⟨fun _ => 0, fun _ => 0⟩ (u₁.comap (Fin.castAdd r)) :=
    ⟨(h1.bounded hx).comap _, fun _ => fits_zero w₁,
      (hp₁_ge _ (by simp [multiBaseReg])).trans hb, (hp₁_ge _ (by simp [multiWidthReg])).trans hw,
      fun i j hj => by simpa [hlimb_z i j hj] using Nat.zero_lt_of_lt (one_lt_radix hw₂),
      fun i => value_eq_zero_of_forall (hlimb_z i),
      packedMem_zero (by omega) fun _ _ hhi => by grind [packedWords_zero]⟩
  have hl₁_par (j : Fin k_init) : u₁.regs (lane r d (initParams j)) = params j :=
    (hp₁_ge _ (by grind)).trans (hpar j)
  have hmem_fit : ∀ i ∈ List.ofFn initParams, Fits w₁ (u₁.regs (lane r d i)) := fun _ hi =>
    match List.mem_ofFn.mp hi with
    | ⟨j, hj⟩ => hj ▸ hl₁_par j ▸ (lt_or_ge w₁ w₂).elim (fun h => hparams_w₁ h j)
        fun h => (hpar j ▸ hx.1 _).mono h
  obtain ⟨u, h2, hbu, hmu, _, hru⟩ := packSelectedRegs_exec hw₂ hcap (List.ofFn initParams)
    (h1.bounded hx) h0_rel hmem_fit
  exact ⟨u, _, (h1.seq h2).mono (by simp [clearDs, uniformInitPrefixSteps]), hbu, hmu.trans hm₁,
    hru, (updateFromLanes_frame_bounded (input := fun _ => true) (fun _ _ => rfl) hmem_fit
      ⟨fun _ => fits_zero w₁, fun _ => fits_zero w₁⟩).2,
    fun _ hi => ite_eq_right hi, fun j => by simp [updateFromLanes, hl₁_par j], rfl⟩

/-- Zero-memory-access bound on `P.allocSpan` from `srcBase = 0` (`frontierReg = 0`), required to
lift `P.allocSpan` uniformly at runtime without touching memory outside `[base, base + packed)`. -/
abbrev SpanAccessHyp {B : Basis} {r k_init : ℕ} (P : SubroutineCode B r k_init)
    (w₁ : ℕ) (params : Fin k_init → ℕ) : Prop :=
  ∀ {x y : Data r} {n : ℕ}, x.Bounded w₁ → x.regs P.frontierReg = 0 →
    (∀ j, x.regs (P.initParams j) = params j) →
    Exec w₁ P.allocSpan x y n → ExecBoundedExact w₁ 0 P.allocSpan x y n

/-- Shared uniform span prelude clearing logical limbs, packing `initParams`, and running
`compileCode isExact cap allocSpan` directly at runtime. -/
def uniformSpanPrefix (isExact : Bool) (cap r k_init : ℕ) (initParams : Fin k_init → Fin r)
    (allocSpan : Code (wordBasis isExact) r) : Code .exact (bidirRegs r cap) :=
  .seq (uniformInitPrefix r (3 * cap) k_init initParams) (compileCode isExact cap allocSpan)

/-- Execute `uniformSpanPrefix` on memory zeroed across `[base, base + packedWords S w₁ w₂)`
(vacuous at `S = 0`), lifting `P.allocSpan` from `srcBase = 0` with zero memory modifications. -/
theorem uniformSpanPrefix_execBounded {isExact : Bool}
    {cap r k_init base S space spanTime w₁ w₂ : ℕ}
    (P : SubroutineCode (wordBasis isExact) r k_init) {params : Fin k_init → ℕ}
    (hw₂ : 2 ≤ w₂) (hcap_le : w₁ ≤ cap * w₂)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hspan_exec : ∀ {x : Data r}, x.Bounded w₁ → x.regs P.frontierReg = 0 →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ x₁, ExecWithin w₁ P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = 0 ∧ x₁.regs P.frontierReg = space ∧
        ∀ j, x₁.regs (P.initParams j) = params j)
    (hspan_acc : SpanAccessHyp P w₁ params)
    {x : Data (bidirRegs r cap)} (hx : x.Bounded w₂)
    (hb : x.regs (subBaseReg r (3 * cap)) = base)
    (hpar : ∀ j, x.regs (uniformInitParams (3 * cap) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hz : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, x.mem a = 0) :
    ∃ v x₁,
      ExecBounded w₂ (base + packedWords S w₁ w₂)
        (uniformSpanPrefix isExact cap r k_init P.initParams P.allocSpan) x v
        (detStepFactor cap w₁ w₂ (maxConstBits P.allocSpan) * spanTime +
          (uniformInitPrefixSteps r (3 * cap) k_init + detBodyOverhead r cap w₁ w₂)) ∧
      v.Bounded w₂ ∧ v.mem = x.mem ∧
      MultiRel r (3 * cap) base S w₁ w₂ x₁ (v.comap (Fin.castAdd r)) ∧
      x₁.Bounded w₁ ∧ x₁.regs P.baseReg = 0 ∧ x₁.regs P.frontierReg = space ∧
      (∀ j, x₁.regs (P.initParams j) = params j) ∧ x₁.mem = fun _ => 0 := by
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxV0, hxVp, hxVm⟩ :=
    uniformInitPrefix_exec P.initParams hw₂
      (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hcap_le)) hparams_w₁ hx hb
      (by simpa [uniformInitParams] using hpar (Fin.last k_init))
      fun j => by simpa [uniformInitParams] using hpar (Fin.castSucc j)
  have hxVf : xV.regs P.frontierReg = 0 := dite (P.frontierReg ∈ List.ofFn P.initParams)
    (fun hi => match List.mem_ofFn.mp hi with | ⟨j, hj⟩ => hj ▸ (hxVp j).trans (hpar_frontier j hj))
    (hxV0 _)
  obtain ⟨x₁, ⟨n, hn, hse⟩, hx₁m, hx₁b, hx₁f, hx₁p⟩ := hspan_exec hxVb hxVf hxVp
  obtain ⟨v, ⟨m, hm, hex⟩, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hcap_le
    (by simpa [packedWords_zero] using (hb ▸ hx.1 (subBaseReg r (3 * cap))).le) hub hru
    (hspan_acc hxVb hxVf hxVp hse)
  have hvm_eq : v.mem = x.mem := funext fun a => (lt_or_ge a base).elim
    (fun hlt => (hmv a hlt).trans (congrFun hum a))
    fun hge => (hex.mem_eq_of_ge (by simpa [packedWords_zero] using hge)).trans (congrFun hum a)
  have h2 : ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCode isExact cap P.allocSpan) u v
      (detStepFactor cap w₁ w₂ (maxConstBits P.allocSpan) * spanTime +
        detBodyOverhead r cap w₁ w₂) :=
    ⟨m, by
      simp only [detStepFactor, detBodyOverhead]
      split_ifs at hm ⊢ <;> nlinarith,
      hex.mono_bound (by simp [packedWords_zero])⟩
  have hreg : IsRegOnlyCode (uniformInitPrefix r (3 * cap) k_init P.initParams) :=
    ⟨isRegOnly_clearCode _, packSelectedRegs_isRegOnlyCode _ _ _⟩
  exact ⟨v, x₁, ((ExecBounded.of_execWithin_regOnly (L := base + packedWords S w₁ w₂) hreg hpre).seq
      h2).mono (by omega),
    hvb, hvm_eq,
    { hrv with packed := (hx₁m.trans hxVm).symm ▸ packedMem_zero (by omega) fun a hlo hhi =>
        (congrFun hvm_eq a).trans (hz a (Block.mem_footprint.mpr ⟨hlo, hhi⟩)) },
    hse.bounded hxVb, hx₁b, hx₁f, hx₁p, hx₁m.trans hxVm⟩

/-- Uniform write-free `allocSpan` lifting `P.allocSpan` directly at runtime from `srcBase = 0`
and computing `subFrontierReg ← base + packedWords space w₁ w₂` via `setFrontierFromLimb`
(constant AST size independent of `w₁, w₂, base, space`). -/
def uniformAllocSpan (isExact : Bool) (cap r k_init : ℕ) (frontierReg : Fin r)
    (initParams : Fin k_init → Fin r) (allocSpan : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r cap) :=
  .seq (.op (.copy (subBaseReg r (3 * cap)) (subFrontierReg r (3 * cap)))) <|
  .seq (uniformSpanPrefix isExact cap r k_init initParams allocSpan) <|
  .seq (unpackSelectedRegs r (3 * cap) (List.ofFn initParams))
    (setFrontierFromLimb r (3 * cap) frontierReg)

/-- Execute `uniformAllocSpan` under tight address bound `base` (so `0` memory accesses at
`base = 0`) without modifying memory, setting `subBaseReg = base`,
`subFrontierReg = base + packedWords space w₁ w₂`, and preserving `subWidthReg = w₁` and all
caller-facing parameter lanes. -/
theorem uniformAllocSpan_exec {isExact : Bool} {cap r k_init base space spanTime w₁ w₂ : ℕ}
    (P : SubroutineCode (wordBasis isExact) r k_init) {params : Fin k_init → ℕ}
    (hw₂ : 2 ≤ w₂) (hcap_le : w₁ ≤ cap * w₂)
    (hfit_end : Fits w₂ (base + packedWords space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hspan_exec : ∀ {x : Data r}, x.Bounded w₁ → x.regs P.frontierReg = 0 →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ x₁, ExecWithin w₁ P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = 0 ∧ x₁.regs P.frontierReg = space ∧
        ∀ j, x₁.regs (P.initParams j) = params j)
    (hspan_acc : SpanAccessHyp P w₁ params)
    {x : Data (bidirRegs r cap)} (hx : x.Bounded w₂)
    (hfr : x.regs (subFrontierReg r (3 * cap)) = base)
    (hpar : ∀ j, x.regs (uniformInitParams (3 * cap) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j) :
    ∃ x₁, ExecBounded w₂ base
        (uniformAllocSpan isExact cap r k_init P.frontierReg P.initParams P.allocSpan)
        x x₁ (detStepFactor cap w₁ w₂ (maxConstBits P.allocSpan) * spanTime +
          uniformSpanOverhead r cap k_init w₁ w₂) ∧
      x₁.mem = x.mem ∧ x₁.regs (subBaseReg r (3 * cap)) = base ∧
      x₁.regs (subFrontierReg r (3 * cap)) = base + packedWords space w₁ w₂ ∧
      ∀ j, x₁.regs (uniformInitParams (3 * cap) P.initParams j) =
        Fin.snoc (α := fun _ => ℕ) params w₁ j := by
  have hb0 := copyEq (w := w₂) (L := base) (d := subBaseReg r (3 * cap)) hfr
  obtain ⟨v, xV, hv, hvb, hvm, hrv, _, _, hxVf, hxVp, _⟩ :=
    uniformSpanPrefix_execBounded (base := base) (S := 0) P hw₂ hcap_le hparams_w₁ hpar_frontier
      hspan_exec hspan_acc (hb0.bounded hx) (by simp)
      (fun j => (Data.set_regs_of_ne (uniformInitParams_ne_subBaseReg P.initParams j) base).trans
        (hpar j))
      fun _ ha => absurd (Block.mem_footprint.mp ha) (by simp [Block.Owns])
  obtain ⟨u, hu, hub, hum, hru, hu_in, _⟩ :=
    unpackSelectedRegs_exec hw₂ (List.ofFn P.initParams) hvb hrv
  obtain ⟨y, hy, _, hym, hyfr, hry, hyl⟩ :=
    setFrontierFromLimb_exec P.frontierReg hw₂ hfit_end hub hru hxVf
  rw [packedWords_zero, Nat.add_zero] at hv
  exact ⟨y, (hb0.seq (hv.seq ((ExecBounded.of_execWithin_regOnly
        (unpackSelectedRegs_isRegOnlyCode ..) hu).seq
      (ExecBounded.of_execWithin_regOnly (setFrontierFromLimb_isRegOnlyCode ..) hy)))).mono (by
        simp only [uniformSpanOverhead, List.length_ofFn]
        omega),
    hym.trans (hum.trans hvm), hry.base_eq, hyfr,
    Fin.lastCases (by simpa [uniformInitParams] using hry.width_eq) fun j => by
      have hpar_j : x.regs (lane r (3 * cap) (P.initParams j)) = params j := by
        simpa [uniformInitParams] using hpar (Fin.castSucc j)
      simpa [uniformInitParams, hyl (P.initParams j), hu_in _ (List.mem_ofFn.mpr ⟨j, rfl⟩),
        hxVp j] using Nat.le_sub_one_of_lt (hpar_j ▸ hx.1 _)⟩

/-! ## §2. Shared parameterized body and subroutine builders -/

/-- Pack `inRegs` from caller-facing lanes, run `compile c` on `multiRegs r d + r` registers, and
unpack `outRegs` back into caller-facing lanes (uniform in `(w₁, w₂, base, space)`). -/
@[expose] def wrapBidirBodyWith {B : Basis} {r : ℕ} (d : ℕ)
    (compile : Code B r → Code .exact (multiRegs r d + r))
    (inRegs outRegs : List (Fin r)) (c : Code B r) : Code .exact (multiRegs r d + r) :=
  .seq (packSelectedRegs r d inRegs) (.seq (compile c) (unpackSelectedRegs r d outRegs))

/-- Build a uniform runtime `initSetup` body modulo `(cap, compile)`: lifts `P.allocSpan` and
`P.initSetup` from `srcBase = 0` and computes `subFrontierReg` from `P.frontierReg` via
`setFrontierFromLimb` (constant AST size independent of `w₁, w₂, base, space`). -/
@[expose] def uniformInitSetupWith (isExact : Bool) (cap : ℕ) {r_ds k_init : ℕ}
    (compile : Code (wordBasis isExact) r_ds → Code .exact (bidirRegs r_ds cap))
    (frontierReg : Fin r_ds) (initParams : Fin k_init → Fin r_ds)
    (allocSpan initSetup : Code (wordBasis isExact) r_ds) : Code .exact (bidirRegs r_ds cap) :=
  .seq (uniformSpanPrefix isExact cap r_ds k_init initParams allocSpan)
    (.seq (compile initSetup) (setFrontierFromLimb r_ds (3 * cap) frontierReg))

/-- Build a uniform word-size-adjusted `SubroutineCode` modulo `(cap, compile)` reading `w₁` from
its trailing initialization parameter register `subWidthReg` (`k_init + 1` parameters, constant AST
size across all `(w₁, w₂, base, space)`). -/
@[expose] def adjustSubroutineCodeWith (isExact : Bool) (cap : ℕ) {r_ds k_init : ℕ}
    (compile : Code (wordBasis isExact) r_ds → Code .exact (bidirRegs r_ds cap))
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (bidirRegs r_ds cap) (k_init + 1) where
  allocSpan := uniformAllocSpan isExact cap r_ds k_init P.frontierReg P.initParams P.allocSpan
  initSetup := uniformInitSetupWith isExact cap compile P.frontierReg P.initParams P.allocSpan
    P.initSetup
  code := wrapBidirBodyWith (3 * cap) compile inRegs outRegs P.code
  frontierReg := subFrontierReg r_ds (3 * cap)
  baseReg := subBaseReg r_ds (3 * cap)
  initParams := uniformInitParams (3 * cap) P.initParams
  curReg := subCurReg r_ds (3 * cap)
  zeroReg := subZeroReg r_ds (3 * cap)
  oneReg := subOneReg r_ds (3 * cap)
  incCur := .exactBin .add (subCurReg r_ds (3 * cap)) (subCurReg r_ds (3 * cap))
    (subOneReg r_ds (3 * cap))
  input := laneInput r_ds (3 * cap) P.input
  output := lane r_ds (3 * cap) P.output

/-- Frontier-bounded `initSetup` prefix transport across `SubroutineCode.bindLastInitParam` for
`adjustSubroutineCodeWith` and any register-only 2-register width rule `initW : Code .exact 2`,
shared by deterministic and randomized width-rule register-reduction wrappers. -/
theorem adjustSubroutineCodeWith_bindLastInitParam_setup_args_bounded {isExact : Bool}
    {cap r_ds k_init base space w₁ w₂ T_w : ℕ}
    {compile : Code (wordBasis isExact) r_ds → Code .exact (bidirRegs r_ds cap)}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {inRegs outRegs : List (Fin r_ds)}
    {params : Fin k_init → ℕ} {initW : Code .exact 2}
    (hreg : IsRegOnlyCode initW)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    {x₂ : Data (bidirRegs r_ds cap)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * cap)) = base)
    (hfr₂ : x₂.regs (subFrontierReg r_ds (3 * cap)) = base + space)
    (hpar₂ : ∀ j, x₂.regs (((adjustSubroutineCodeWith isExact cap compile P inRegs
      outRegs).bindLastInitParam initW).initParams j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base space).footprint, x₂.mem a = 0) :
    let P' := adjustSubroutineCodeWith isExact cap compile P inRegs outRegs
    ∃ x', ExecBounded w₂ (base + space)
        (initW.rename
          (fun | 0 => P'.initParams (Fin.last k_init) | 1 => P'.curReg : Fin 2 → Fin _))
        x₂ x' T_w ∧
      x'.Bounded w₂ ∧ x'.mem = x₂.mem ∧ x'.regs (subBaseReg r_ds (3 * cap)) = base ∧
      x'.regs (subFrontierReg r_ds (3 * cap)) = base + space ∧
      (∀ j, x'.regs (uniformInitParams (3 * cap) P.initParams j) =
        Fin.snoc (α := fun _ => ℕ) params w₁ j) ∧
      ∀ a ∈ (Block.mk base space).footprint, x'.mem a = 0 := by
  let P' := adjustSubroutineCodeWith isExact cap compile P inRegs outRegs
  have hlast : P'.initParams (Fin.last k_init) = subWidthReg r_ds (3 * cap) := by
    simp [P', adjustSubroutineCodeWith, uniformInitParams]
  have hcur : P'.curReg = subCurReg r_ds (3 * cap) := rfl
  obtain ⟨x', hx', hx'b, hm', hv', hout⟩ := runWidthRule_execBounded (L := base + space)
    (d := P'.initParams (Fin.last k_init)) (s := P'.curReg) (by grind) hreg hinitW hx₂
  exact ⟨x', hx', hx'b, hm',
    (hout _ (by grind) (by grind)).trans hb₂, (hout _ (by grind) (by grind)).trans hfr₂,
    Fin.lastCases (by simpa [P', adjustSubroutineCodeWith] using hv') fun j => by
      simpa only [uniformInitParams, Fin.snoc_castSucc] using
        (hout _ (by grind) (by grind)).trans
          (by simpa [SubroutineCode.bindLastInitParam, adjustSubroutineCodeWith, uniformInitParams]
            using hpar₂ j),
    fun a ha => (congrFun hm' a).trans (hz₂ a ha)⟩

end Cslib.DataStructure.WordRAM.WordSize

end
