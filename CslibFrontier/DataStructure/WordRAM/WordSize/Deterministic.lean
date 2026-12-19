/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.WordSize.UniformInit

/-!
# Deterministic Bidirectional Word-Size Wrappers for Fixed-Memory Data Structures

Deterministic fixed-memory Word-RAM data-structure wrappers built on `WordSize.Lanes` and
`WordSize.UniformInit`: compiled bodies (`wrapBidirBody`), standalone `DynamicProgram` /
`DynamicCertificate` transport (`dynamicProgramToStandard`, `adjustDynamicProgram`, `initBidirData`,
`bidirDynamicRep`, `adjustDynamicCertificate`, amortized/worst-case bounds), and uniform
`SubroutineCode` / `StateTransitionImpl` transport (`adjustSubroutineCode`,
`adjustStateTransition`).
-/

universe u v z

public section

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize
open Cslib.DataStructure Cslib.DataStructure.WordRAM

private theorem one_le_detStepFactor (C w₁ w₂ maxBits : ℕ) : 1 ≤ detStepFactor C w₁ w₂ maxBits := by
  simp only [detStepFactor, singleStepFactor, multiStepFactor]
  split_ifs <;> omega

private theorem fits_of_regime {w₁ w₂ v : ℕ} (h₁ : Fits w₁ v)
    (hshrink : w₂ < w₁ → Fits w₂ v) : Fits w₂ v :=
  (le_or_gt w₁ w₂).elim h₁.mono hshrink

private theorem fixedDecode_eq_of_modifies_zero {r d base S w₁ w₂ : ℕ} {m₀ : ℕ → ℕ} {y : Data r}
    {z : Data (multiRegs r d + r)} (hr : MultiRel r d base S w₁ w₂ y (z.comap (Fin.castAdd r)))
    (hm : Modifies (Block.mk 0 S).footprint m₀ y.mem) (hz : ∀ a, S ≤ a → m₀ a = 0) :
    fixedDecode r d base S w₁ w₂ z = y :=
  fixedDecode_eq hr fun a ha =>
    (hm a (mt Block.mem_footprint.mp fun h =>
      Nat.not_lt_of_ge ha (by simpa [Block.Owns] using h.2))).trans (hz a ha)

/-! ## §1. Deterministic body wrapper, `DynamicProgram`, and `DynamicCertificate` -/

/-- Pack `inRegs` from caller-facing lanes, run `compileCode isExact C c`, and unpack `outRegs`
back into caller-facing lanes (uniform in `(w₁, w₂, base, space)`). -/
@[expose] def wrapBidirBody (isExact : Bool) (C : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  wrapBidirBodyWith (3 * C) (compileCode isExact C) inRegs outRegs c

/-- Frontier-bounded deterministic simulation of `wrapBidirBody` across both `w₁ ≤ w₂` and
`w₂ < w₁ ≤ C * w₂` under tight frontier `base + packedWords S w₁ w₂`. -/
theorem wrapBidirBody_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (inRegs outRegs : List (Fin r)) {c : Code (wordBasis isExact) r} {src src' : Data r}
    {tgt : Data (bidirRegs r C)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (tgt.regs (lane r (3 * C) i)))
    (h : ExecBoundedExact w₁ S c (updateFromLanes r (3 * C) inRegs tgt.regs src) src' n) :
    let L := base + packedWords S w₁ w₂
    let T := detStepFactor C w₁ w₂ (maxConstBits c) * n + detBodyOverhead r C w₁ w₂ +
      ioOverhead (3 * C) inRegs.length outRegs.length
    ∃ y, ExecBounded w₂ L (wrapBidirBody isExact C inRegs outRegs c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      (∀ i ∈ outRegs, y.regs (lane r (3 * C) i) = min (src'.regs i) (2 ^ w₂ - 1)) ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint tgt.mem y.mem := by
  let L := base + packedWords S w₁ w₂
  obtain ⟨u, hu, hub, hum, _, hru⟩ := packSelectedRegs_exec hw₂
    (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)) inRegs htb hrel hfit_in
  obtain ⟨v, hv, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hC hfit hub hru h
  obtain ⟨y, hy, hyb, hym, hry, hyout, _⟩ := unpackSelectedRegs_exec hw₂ outRegs hvb hrv
  obtain ⟨m, hm, hex⟩ :=
    ((ExecBounded.of_execWithin_regOnly (L := L) (packSelectedRegs_isRegOnlyCode _ _ _) hu).seq
      (hv.seq (ExecBounded.of_execWithin_regOnly (L := L)
        (unpackSelectedRegs_isRegOnlyCode _ _ _) hy))).mono
      (T₂ := detStepFactor C w₁ w₂ (maxConstBits c) * n + detBodyOverhead r C w₁ w₂ +
        ioOverhead (3 * C) inRegs.length outRegs.length) (by
          simp only [detStepFactor, detBodyOverhead, ioOverhead]
          split_ifs <;> omega)
  exact ⟨y, ⟨m, hm, hex⟩, hyb, hry, hyout, modifies_packed
    (fun a ha => (congrFun hym a).trans ((hmv a ha).trans (congrFun hum a)))
    fun a ha => hex.mem_eq_of_ge ha⟩

/-- Lift an exact-basis `DynamicProgram` to `Basis.standard`. -/
@[expose] def dynamicProgramToStandard {S : PFunctor.{v, 0}} {r : ℕ}
    (P : DynamicProgram S r .exact) : DynamicProgram S r .standard where
  code := P.code.mapSimulates .exactStandard
  output := P.output
  input := P.input
  encode := P.encode
  resultBank := P.resultBank
  resultType := P.resultType
  resultType_eq := P.resultType_eq

/-- Compile a standalone `DynamicProgram S r (wordBasis isExact)` onto `bidirRegs r C` registers
over `Basis.exact`, routing `inRegs` and `outRegs` through the upper single-word lanes. -/
@[expose] def adjustDynamicProgram (isExact : Bool) (C : ℕ) {S : PFunctor.{v, 0}} {r : ℕ}
    (P : DynamicProgram S r (wordBasis isExact)) (inRegs outRegs : List (Fin r)) :
    DynamicProgram S (bidirRegs r C) .exact where
  code := wrapBidirBody isExact C inRegs outRegs P.code
  output := lane r (3 * C) P.output
  input := laneInput r (3 * C) P.input
  encode := laneEncode r (3 * C) P.encode
  resultBank t := lane r (3 * C) (P.resultBank t)
  resultType := P.resultType
  resultType_eq := P.resultType_eq

/-- Build a canonical initial `Data (multiRegs r d + r)` representing `x₀ : Data r` on active
prefix `[0, S)` at target base `base` and logical width `w₁`, preserving `bgMem` outside
`[base, base + packedWords S w₁ w₂)`. -/
def initBidirData (r d base S w₁ w₂ : ℕ) (x₀ : Data r) (bgMem : ℕ → ℕ := fun _ => 0) :
    Data (multiRegs r d + r) where
  regs q := multiEncodeRegs r d base w₁ w₂ x₀.regs q.val
  mem := packMemPrefix base S w₁ w₂ x₀.mem bgMem S

/-- `initBidirData` satisfies `Data.Bounded w₂` and `MultiRel` once `base`, `w₁`, and `bgMem` fit
in `w₂` bits and `2 ^ w₁ ≤ radix w₂ ^ d`. -/
theorem initBidirData_multiRel {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ Multiword.radix w₂ ^ d) (hbase : Fits w₂ base) (hw₁_fit : Fits w₂ w₁)
    {x₀ : Data r} (hx₀ : x₀.Bounded w₁) {bgMem : ℕ → ℕ} (hbg : ∀ a, Fits w₂ (bgMem a)) :
    let z₀ := initBidirData r d base S w₁ w₂ x₀ bgMem
    z₀.Bounded w₂ ∧ MultiRel r d base S w₁ w₂ x₀ (z₀.comap (Fin.castAdd r)) ∧
      ∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a → z₀.mem a = bgMem a := by
  obtain ⟨hp, hmb, hout⟩ :=
    packMemPrefix_spec (base := base) (S := S) (w₁ := w₁) (w₂ := w₂) (srcMem := x₀.mem)
      (bgMem := bgMem) (by omega) S le_rfl
  have hp := hp fun i _ => hx₀.2 i
  have hmb' := hmb fun a _ => hbg a
  have hrb (q : Fin (multiRegs r d + r)) :
      Fits w₂ ((initBidirData r d base S w₁ w₂ x₀ bgMem).regs q) :=
    multiEncodeRegs_fits hbase hw₁_fit x₀.regs q.val
  exact ⟨⟨hrb, hmb'⟩, multiEncodeRegs_multiRel hcap ⟨fun _ => hrb _, hmb'⟩ hx₀.1
    (fun _ _ => rfl) ⟨fun i hi => by
      simpa only [initBidirData, Data.comap_mem, hi, ↓reduceIte] using hp.read_eq i hi,
      hp.mem_lt, hp.trailing⟩, hout⟩

/-- Representation invariant induced on `Data (bidirRegs r C)` for `adjustDynamicCertificate`. -/
@[expose] def bidirDynamicRep {D : StateTransitionSpec.{u, 0, 0}} {r : ℕ}
    (C base S w₁ w₂ : ℕ) (rep : D.State → Data r → Prop) (s : D.State)
    (z : Data (bidirRegs r C)) : Prop :=
  z.Bounded w₂ ∧ ∃ x, rep s x ∧ MultiRel r (3 * C) base S w₁ w₂ x (z.comap (Fin.castAdd r))

/-- `initBidirData` satisfies `bidirDynamicRep` whenever `x₀` satisfies `rep s₀`. -/
theorem initBidirData_rep {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ}
    {rep : D.State → Data r → Prop} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : Fits w₂ base) (hw₁_fit : Fits w₂ w₁) {s₀ : D.State} {x₀ : Data r}
    (hx₀ : x₀.Bounded w₁) (hr : rep s₀ x₀) {bgMem : ℕ → ℕ} (hbg : ∀ a, Fits w₂ (bgMem a)) :
    bidirDynamicRep C base S w₁ w₂ rep s₀ (initBidirData r (3 * C) base S w₁ w₂ x₀ bgMem) :=
  let h := initBidirData_multiRel hw₂ (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC))
    hbase hw₁_fit hx₀ hbg
  ⟨h.1, x₀, hr, h.2.1⟩

section DynamicCert

variable {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r}
  (cert : DynamicCertificate P w₁) (inRegs outRegs : List (Fin r))
  (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
  (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
  (hin_only : ∀ i ∈ inRegs, P.input i = true)
  (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i))
  (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
  (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
    Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
  (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
    Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n)

include cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess

/-- Tight frontier-bounded single-step execution theorem backing `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_step_execBounded
    {s : D.State} {z : Data (bidirRegs r C)} {x y : Data r} {n : ℕ} (o : D.Op)
    (hzb : z.Bounded w₂) (hx : cert.rep s x)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ x (z.comap (Fin.castAdd r))) (hv : D.valid s o)
    (hex : Exec w₁ P.code (P.prepare o x) y n) {a : D.Result o}
    (hdec : P.decode o y.regs = some a) :
    let P' := dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)
    ∃ z' n', n' ≤ detStepFactor C w₁ w₂ (maxConstBits P.code) * n + detBodyOverhead r C w₁ w₂ +
        ioOverhead (3 * C) inRegs.length outRegs.length ∧
      ExecBoundedExact w₂ (base + packedWords S w₁ w₂) P'.code (P'.prepare o z) z' n' ∧
      P'.decode o z'.regs = some a ∧ z'.Bounded w₂ ∧
      MultiRel r (3 * C) base S w₁ w₂ y (z'.comap (Fin.castAdd r)) := by
  let P' := dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)
  obtain ⟨hpb, hprel, hprep_eq⟩ := prepare_lane_spec hin_cov hin_only o hzb hrel fun i hi =>
    fits_of_regime (cert.arguments_fit o hv i hi) fun h => hin_fit_w₂ h o hv i hi
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, _⟩ :=
    wrapBidirBody_execBounded (isExact := false) hw₂ hC hfit inRegs outRegs hpb hprel
      (fun i hi => by
        simpa [DynamicProgram.prepare, Data.prepare, P', dynamicProgramToStandard,
          adjustDynamicProgram, hin_only i hi] using cert.arguments_fit o hv i (hin_only i hi))
      (by
        rw [hprep_eq]
        exact haccess o hx hv hex)
  have hfit_y (i : Fin r) (hi : i ∈ outRegs) := fits_of_regime
    ((hex.bounded (P.prepare_bounded (cert.bounded hx) (cert.arguments_fit o hv))).1 i)
    fun h => hout_fit_w₂ h o hx hv hex i hi
  have hcongr : (P.resultType o).decode (z'.regs ∘ P'.resultBank) 0 =
      (P.resultType o).decode (y.regs ∘ P.resultBank) 0 := ResultType.decode_congr fun t _ ht => by
    have hm := hout_cov o t (by omega)
    simpa [P', dynamicProgramToStandard, adjustDynamicProgram, hz'out _ hm] using
      Nat.min_eq_left (Nat.le_sub_one_of_lt (hfit_y _ hm))
  exact ⟨z', n', hn', hrun.mapSimulates .exactStandard, (congrArg (Option.map _) hcongr).trans hdec,
    hz'b, hz'rel⟩

/-- Lift a standalone `DynamicCertificate P w₁` bidirectionally to width `w₂` (`2 ≤ w₂`,
`w₁ ≤ C * w₂`; `Fits w₂ w₁` is required to construct an initial `bidirDynamicRep` via
`initBidirData_rep`) over `bidirRegs r C` registers, packing `[0, S)` into
`[base, base + packedWords S w₁ w₂)` given the caller-supplied `ExecBoundedExact w₁ S` access
bound `haccess` and shrinking-regime (`w₂ < w₁ →`) `Fits w₂` bounds on single-word lane inputs
and outputs. -/
@[expose] def adjustDynamicCertificate :
    DynamicCertificate
      (dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)) w₂ where
  rep := bidirDynamicRep C base S w₁ w₂ cert.rep
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (fun i hi =>
    (le_or_gt w₁ w₂).elim (fun h => (cert.arguments_fit o hv i hi).mono h)
      fun h => hin_fit_w₂ h o hv i hi) hq
  execute o hr hv :=
    let ⟨hzb, _, hx, hrel⟩ := hr
    let ⟨y, s', a, _, hex, hstep, hdec, hrep'⟩ := cert.execute o hx hv
    let ⟨z', n', _, hrun, hdec', hz'b, hz'rel⟩ :=
      adjustDynamicCertificate_step_execBounded cert inRegs outRegs hw₂ hC hfit hin_cov hin_only
        hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
    ⟨z', s', a, n', hrun.toExec, hstep, hdec', hz'b, y, hrep', hz'rel⟩

section Bounds

variable {cert} {inRegs outRegs} {hw₂} {hC} {hfit} {hin_cov} {hin_only} {hin_fit_w₂} {hout_cov}
  {hout_fit_w₂} {haccess}

/-- Transport a native `DataStructure.Amortized` bound through `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_amortized
    {potential : D.State → Data r → ℕ} {charge : D.State → D.Op → ℕ}
    (hpot_sup : ∀ s x₁ x₂, x₁.regs = x₂.regs → (∀ a < S, x₁.mem a = x₂.mem a) →
      potential s x₁ = potential s x₂)
    (A : DataStructure.Amortized cert.impl DynamicProgram.OperationTrace.instructions
      potential charge) :
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let ov := detBodyOverhead r C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length
    DataStructure.Amortized
      (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
        hout_cov hout_fit_w₂ haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s z => F * potential s (fixedDecode r (3 * C) base S w₁ w₂ z))
      (fun s o => F * charge s o + ov) where
  step {s z o a z' trace} hr hv he := by
    obtain ⟨hzb, x, hx, hrel⟩ := hr
    obtain ⟨y, _, a₀, n, hex, _, hdec, _⟩ := cert.execute o hx hv
    obtain ⟨ts, hts⟩ := hex.exists_trace
    obtain ⟨s', hstep, hrep', hpot⟩ := A.step hx hv (trace := ⟨n + 1, ts⟩)
      ⟨P.prepare_bounded (cert.bounded hx) (cert.arguments_fit o hv), n, hts, hdec, rfl⟩
    obtain ⟨z₀, n', hn', hrun, hdec', hz'b, hz'rel⟩ :=
      adjustDynamicCertificate_step_execBounded cert inRegs outRegs hw₂ hC hfit hin_cov hin_only
        hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
    obtain ⟨rfl, hinst⟩ := he.eq_of_exec hrun.toExec
    obtain ⟨_, _, _, ha_tr, _⟩ := he
    obtain rfl : a = a₀ := Option.some.inj (ha_tr.symm.trans hdec')
    have hpeq (s₁) {u : Data r} {w : Data (bidirRegs r C)}
        (h : MultiRel r (3 * C) base S w₁ w₂ u (w.comap (Fin.castAdd r))) :
        potential s₁ (fixedDecode r (3 * C) base S w₁ w₂ w) = potential s₁ u :=
      hpot_sup s₁ _ u (funext h.reg_eq) fun k hk => by
        simpa only [fixedDecode, Data.comap_mem, hk, ↓reduceIte] using h.packed.read_eq k hk
    refine ⟨s', hstep, ⟨hz'b, y, hrep', hz'rel⟩, ?_⟩
    rw [hinst, hpeq s hrel, hpeq s' hz'rel]
    nlinarith [one_le_detStepFactor C w₁ w₂ (maxConstBits P.code)]

/-- Transport a worst-case native `DataStructure.Bound` through `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_bound
    {charge : D.State → D.Op → ℕ}
    (Bnd : DataStructure.Bound cert.impl DynamicProgram.OperationTrace.instructions charge) :
    DataStructure.Bound
      (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
        hout_cov hout_fit_w₂ haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s o => detStepFactor C w₁ w₂ (maxConstBits P.code) * charge s o +
        (detBodyOverhead r C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length)) := by
  have hA := adjustDynamicCertificate_amortized (hw₂ := hw₂) (hC := hC) (hfit := hfit)
    (hin_cov := hin_cov) (hin_only := hin_only) (hin_fit_w₂ := hin_fit_w₂) (hout_cov := hout_cov)
    (hout_fit_w₂ := hout_fit_w₂) (haccess := haccess) (potential := fun _ _ => 0)
    (fun _ _ _ _ _ => rfl) ⟨fun hr hv he =>
      let ⟨s', hstep, hr'⟩ := cert.impl.correct hr hv he
      ⟨s', hstep, hr', by simpa using Bnd hr hv he⟩⟩
  intro s z o a z' trace hr hv he
  obtain ⟨_, _, _, hle⟩ := hA.step hr hv he
  simpa using hle

end Bounds

end DynamicCert

/-! ## §2. Uniform deterministic `SubroutineCode` and `StateTransitionImpl` -/

/-- Uniform deterministic wrapper compiling `P : SubroutineCode (wordBasis isExact) r_ds k_init`
onto `bidirRegs r_ds C` registers over `Basis.exact` with `k_init + 1` initialization parameters
(appending `w₁` in `subWidthReg`). `allocSpan`, `initSetup`, and `code` are all independent of
`(w₁, w₂, base, space)` and pack `[0, space)` tightly into `packedWords space w₁ w₂` words. -/
@[expose] def adjustSubroutineCode (isExact : Bool) (C : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (bidirRegs r_ds C) (k_init + 1) :=
  adjustSubroutineCodeWith isExact C (compileCode isExact C) P inRegs outRegs

section StateTransitionAdjust

variable {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
  {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}
  (cert : StateTransitionImpl P D w₁ 0 params s₀)
  (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)

include cert inRegs outRegs hw₂ hC

/-- Tight frontier-bounded setup execution theorem backing `adjustStateTransition`. -/
theorem adjustStateTransition_setup_execBounded
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = 0 →
      x₁.regs P.frontierReg = cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk 0 cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ cert.space P.initSetup x₁ y n)
    {x₂ : Data (bidirRegs r_ds C)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * C)) = base)
    (hpar₂ : ∀ j, x₂.regs (uniformInitParams (3 * C) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hz₂ : ∀ a ∈ (Block.mk base (packedWords cert.space w₁ w₂)).footprint, x₂.mem a = 0) :
    let S := cert.space
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let P' := adjustSubroutineCode isExact C P inRegs outRegs
    ∃ zOut, ExecBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂ zOut
        (detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
          detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
          detSetupOverhead r_ds C k_init w₁ w₂) ∧
      zOut.regs (subFrontierReg r_ds (3 * C)) = base + packedWords S w₁ w₂ ∧
      fixedRep r_ds (3 * C) base S w₁ w₂ cert.rep s₀ zOut ∧
      F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ zOut) ≤ F * cert.initPotential ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem zOut.mem := by
  let S := cert.space
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxVb_r, hxVf_r, hxVp_r, hxVm⟩ :=
    uniformSpanPrefix_execBounded (S := S) P hw₂ hC hparams_w₁ hpar_frontier
      (fun hx hfr hp => by simpa using cert.span_exec hx hfr hp) hspan_acc hx₂ hb₂ hpar₂ hz₂
  have hxVz : ∀ a ∈ (Block.mk 0 S).footprint, xV.mem a = 0 := fun _ _ => congrFun hxVm _
  obtain ⟨y, ⟨ns, hns, hse⟩, hy_fr, hy_rep, hy_pot, hmod_s⟩ :=
    cert.setup_exec hxVb hxVb_r (by simpa using hxVf_r) hxVp_r hxVz
  obtain ⟨v, hv, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hC hfit_end.le hub hru
    (hsetup_acc hxVb hxVb_r hxVf_r hxVp_r hxVz hse)
  obtain ⟨zOut, hsuf, hzb, hzm, hzfr, hrz, _⟩ := setFrontierFromLimb_exec P.frontierReg hw₂
    hfit_end hvb hrv (by simpa using hy_fr)
  obtain ⟨m, hm, hex⟩ := (hpre.seq (hv.seq (ExecBounded.of_execWithin_regOnly
    (L := base + packedWords S w₁ w₂) (setFrontierFromLimb_isRegOnlyCode _ _ _) hsuf))).mono
      (T₂ := detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
        detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
        detSetupOverhead r_ds C k_init w₁ w₂) (by
          simp only [detStepFactor, detBodyOverhead, detSetupOverhead]
          split_ifs <;> nlinarith)
  have hdec_y := fixedDecode_eq_of_modifies_zero hrz hmod_s fun a _ => congrFun hxVm a
  exact ⟨zOut, ⟨m, hm, hex⟩, hzfr, ⟨hzb, hdec_y ▸ hrz, hdec_y ▸ hy_rep⟩,
    hdec_y ▸ Nat.mul_le_mul_left _ hy_pot, modifies_packed
      (fun a ha => (congrFun hzm a).trans ((hmv a ha).trans (congrFun hum a)))
      fun a ha => hex.mem_eq_of_ge ha⟩

/-- Tight frontier-bounded single-step execution theorem backing `adjustStateTransition`. -/
theorem adjustStateTransition_step_execBounded
    (hfit_end : base + packedWords cert.space w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ cert.space P.code x y n)
    {s : D.State} {z : Data (bidirRegs r_ds C)} (o : D.Op)
    (hr : fixedRep r_ds (3 * C) base cert.space w₁ w₂ cert.rep s z)
    (hv : D.valid s o)
    (harg : laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch o z.regs) :
    let S := cert.space
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let ov := detBodyOverhead r_ds C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length
    let P' := adjustSubroutineCode isExact C P inRegs outRegs
    ∃ z' s' a n', ExecBoundedExact w₂ (base + packedWords S w₁ w₂) P'.code z z' n' ∧
      D.step s o s' a ∧ laneDecode r_ds (3 * C) outRegs cert.decode o z'.regs = some a ∧
      fixedRep r_ds (3 * C) base S w₁ w₂ cert.rep s' z' ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint z.mem z'.mem ∧
      n' + F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ z') ≤
        F * cert.charge s o + ov +
          F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ z) := by
  have hfit_in := laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
  obtain ⟨hxIn_reg, hxIn_bdd⟩ :=
    updateFromLanes_frame_bounded hin_only hfit_in (cert.bounded hr.2.2)
  have hxIn_rep := cert.rep_supported hxIn_reg (fun _ _ => rfl) hxIn_bdd hr.2.2
  have hxIn_pot := cert.potential_supported hxIn_reg (fun _ _ => rfl) hr.2.2
  have hxIn_arg := laneArgMatch_update harg hin_cov
    (fixedDecode r_ds (3 * C) base cert.space w₁ w₂ z)
  obtain ⟨y, s', a, n, hex, hstep, hdec, hrep', hmod, hpot⟩ := cert.step_exec o hxIn_rep hv hxIn_arg
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, hmod'⟩ := wrapBidirBody_execBounded hw₂ hC
    hfit_end inRegs outRegs hr.1 hr.2.1 hfit_in (hstep_acc o hxIn_rep hv hxIn_arg hex)
  have hdec_y := fixedDecode_eq_of_modifies_zero hz'rel hmod fun k hk => by
    simp [updateFromLanes, fixedDecode, show ¬k < cert.space by omega]
  refine ⟨z', s', a, n', hrun, hstep, (laneDecode_eq hout_cov hz'out fun i hi =>
      fits_of_regime ((cert.bounded hrep').1 i) fun h =>
        hout_fit_w₂ h o hxIn_rep hv hxIn_arg hex i hi).trans hdec,
    ⟨hz'b, hdec_y ▸ hz'rel, hdec_y ▸ hrep'⟩, hmod', ?_⟩
  rw [hdec_y, ← hxIn_pot]
  nlinarith [one_le_detStepFactor C w₁ w₂ (maxConstBits P.code)]

/-- Uniform deterministic wrapper lifting a `StateTransitionImpl` (at `srcBase = 0`)
bidirectionally from `w₁` to `w₂` (`2 ≤ w₂`, `w₁ ≤ C * w₂`) over `Basis.exact`, with tight packed
capacity `packedWords cert.space w₁ w₂` (zero trailing slack words), given caller-supplied
`ExecBoundedExact` access bounds `hspan_acc` (`SpanAccessHyp`, zero memory accesses for
`P.allocSpan` from `srcBase = 0`), `hsetup_acc`, and `hstep_acc`. The compiled `SubroutineCode`
(`adjustSubroutineCode isExact C P inRegs outRegs`) is completely independent of
`(w₁, w₂, base, cert.space)` and reads `w₁` from its trailing initialization parameter register
`subWidthReg` (`Fin.snoc params w₁`). `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) is implicit for non-vacuity of
the produced certificate (since `subWidthReg` holds `w₁` in a `w₂`-bounded state and `fixedRep`
embeds `MultiRel`). Width-fit premises are guarded by their nontrivial regime (`hparams_w₁` by
`w₁ < w₂ →`; `hin_fit_w₂` and `hout_fit_w₂` by `w₂ < w₁ →`). Compose with
`StateTransitionImpl.bindLastInitParam` to eliminate the extra `w₁` parameter via a write-free
2-register width rule, and use `.toStandard` to lift to `Basis.standard`. -/
@[expose] def adjustStateTransition
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = 0 →
      x₁.regs P.frontierReg = cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk 0 cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ cert.space P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ cert.space P.code x y n) :
    StateTransitionImpl (adjustSubroutineCode isExact C P inRegs outRegs)
      D w₂ base (Fin.snoc params w₁) s₀ where
  space := packedWords cert.space w₁ w₂
  spanTime := detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
    uniformSpanOverhead r_ds C k_init w₁ w₂
  setupTime := detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
    detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
    detSetupOverhead r_ds C k_init w₁ w₂
  initPotential := detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.initPotential
  charge s o := detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.charge s o +
    (detBodyOverhead r_ds C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length)
  rep := fixedRep r_ds (3 * C) base cert.space w₁ w₂ cert.rep
  potential z := detStepFactor C w₁ w₂ (maxConstBits P.code) *
    cert.potential (fixedDecode r_ds (3 * C) base cert.space w₁ w₂ z)
  encode := laneEncode r_ds (3 * C) cert.encode
  argMatch := laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch
  decode := laneDecode r_ds (3 * C) outRegs cert.decode
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (fun i hi =>
    (le_or_gt w₁ w₂).elim (fun h => (cert.arguments_fit o hv i hi).mono h)
      fun h => hin_fit_w₂ h o hv i hi) hq
  encode_matches := laneEncode_matches cert.encode_matches
  rep_supported := fixedRep_supported (by omega)
  potential_supported hreg hmem _ :=
    congrArg (fun d => detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.potential d)
      (fixedDecode_congr (by omega) hreg hmem)
  clear_nodup := subClear_nodup r_ds (3 * C)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec hx hfr hpar :=
    let ⟨x₁, he, hrest⟩ := uniformAllocSpan_exec P hw₂ hC hfit_end hparams_w₁ hpar_frontier
      (fun hx' hfr' hp' => by simpa using cert.span_exec hx' hfr' hp') hspan_acc hx hfr hpar
    ⟨x₁, he.toExecWithin, hrest⟩
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ :=
    let ⟨zOut, he, hrest⟩ := adjustStateTransition_setup_execBounded cert inRegs outRegs hw₂ hC
      hfit_end hparams_w₁ hpar_frontier hspan_acc hsetup_acc hx₂ hb₂ hpar₂ hz₂
    ⟨zOut, he.toExecWithin, hrest⟩
  step_exec o hr hv harg :=
    let ⟨z', s', a, n', he, hrest⟩ := adjustStateTransition_step_execBounded cert inRegs outRegs
      hw₂ hC hfit_end.le hin_cov hin_only hout_cov hout_fit_w₂ hstep_acc o hr hv harg
    ⟨z', s', a, n', he.toExec, hrest⟩

end StateTransitionAdjust

end Cslib.DataStructure.WordRAM.WordSize

end
