/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.RegisterReduce
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Sim
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.FinCases

/-!
# Deterministic 2-register reduction for three-address-space data structures

This module lifts the generic `r`-to-`2` memory-parking compiler from
`CslibFrontier.Computability.WordRAM.AddressSpace.RegisterReduce` to three-address-space code
bundles (`DSCode`), shared simulation certificates (`DSSim`), and deterministic certificates
(`StateTransitionImpl`), uniformly over `resizeMode : ResizeMode`. The `r` virtual registers are
parked in cells `[0, r)` of the persistent `.state` bank and cleared to `0` at the end of every
initialization and operation call, so every subsequent call starts with zeroed virtual registers and
`.input`/`.output` banks (including their cell widths and encoders/decoders) remain completely
unchanged.

For `.full` resizable `.state` banks, `reduceDSCodeGrow`, `reduceGrowDSSim`, and
`reduceStateTransitionGrow` prepend `growZeroPrefix` to `initCode`, allocating the `r` zeroed prefix
cells on entry and restoring the source `initFrontier` (whether `0` or positive) at additive
initialization cost `growZeroCost r`. All constructions apply uniformly for every `r : ℕ`, including
`r = 0`, whenever `B` simulates `exactAdditive`, every operation of `B` has arity at most `2`, and
`w ≤ stateWidth`.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.HasZeroPrefix`: invariant asserting that
  a `.state` bank begins with `r` allocated zeroed cells.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCode`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCodeGrow`: `r`-to-`2` structured
  code reductions, parameterized by `resizeMode` and with entry prefix growth for `.full`.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSSim`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceGrowDSSim`: computable strict
  (`q = 0`) `DSSim` certificates backing both deterministic and randomized `r`-to-`2` reductions.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceStateTransition`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceStateTransitionGrow`: computable
  `r`-to-`2` deterministic `StateTransitionImpl` reductions adding `r` to resting and peak `.state`
  bounds, scaling potentials and step costs by `dilation`, and adding `clearCost r` per call.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.HasZeroPrefix.prependBank_dropBank`:
  right-inverse reconstruction of a zero-prefixed bank from `dropBank r`.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCode_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceDSCodeGrow_not_readsWidth`:
  neither code reduction introduces CPU-register-width reads.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

open Cslib.WordRAM Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.AddressSpace.RegisterReduce
open Cslib.WordRAM.RegisterReduce (exactAdditive)
open Cslib.DataStructure (StateTransitionSpec)

universe u v z

/-! ## Zero-prefix layout and three-address-space helpers -/

/-- `b` has at least `r` allocated cells and holds `0` throughout the parked prefix `[0, r)`. -/
@[expose] def HasZeroPrefix (r : ℕ) (b : WordRAM.AddressSpace) : Prop :=
  r ≤ b.frontier ∧ ∀ a < r, b.mem a = 0

/-- Prepend `r` zeroed parked-register cells onto the `.state` bank of `st`, leaving `.input` and
`.output` unchanged. -/
private def prependStore (r : ℕ) (st : AddressSpaceStore ThreeAddressSpacePort) :
    AddressSpaceStore ThreeAddressSpacePort :=
  Function.update st .state (prependBank (fun _ : Fin r => 0) (st .state))

/-- Prepending `r` zeros to any bank establishes `HasZeroPrefix r`. -/
theorem hasZeroPrefix_prependBank_zero (r : ℕ) (b : WordRAM.AddressSpace) :
    HasZeroPrefix r (prependBank (fun _ : Fin r => 0) b) :=
  ⟨Nat.le_add_left r b.frontier, fun a ha => prependMem_lt (fun _ : Fin r => 0) b.mem ⟨a, ha⟩⟩

/-- Prepending `r` zeros reconstructs a bank satisfying `HasZeroPrefix r` from `dropBank r b`. -/
theorem HasZeroPrefix.prependBank_dropBank {r : ℕ} {b : WordRAM.AddressSpace}
    (h : HasZeroPrefix r b) : prependBank (fun _ : Fin r => 0) (dropBank r b) = b := by
  rw [show (fun _ : Fin r => 0) = fun j : Fin r => b.mem j.val from
    funext fun j => (h.2 j.val j.isLt).symm]
  exact WordRAM.AddressSpace.prependBank_dropBank h.1

/-- A bank with `HasZeroPrefix r` is bounded whenever `dropBank r b` is bounded. -/
theorem HasZeroPrefix.bounded {r : ℕ} {b : WordRAM.AddressSpace}
    (h : HasZeroPrefix r b) (hb : (dropBank r b).Bounded) : b.Bounded :=
  h.prependBank_dropBank ▸ hb.prependBank (fun _ => fits_zero _)

/-- Prepending `r` zeros to a zero-filled bank increases its frontier by `r`. -/
private theorem prependBank_zeroAddressSpace (r width frontier : ℕ) :
    prependBank (fun _ : Fin r => 0) (zeroAddressSpace width frontier) =
      zeroAddressSpace width (frontier + r) :=
  WordRAM.AddressSpace.ext rfl rfl
    (funext fun _ => by simp [prependBank, prependMem, zeroAddressSpace])

/-- `prependStore` acts solely on the `.state` argument of `callStore`. -/
private theorem prependStore_callStore (r : ℕ) (state input : WordRAM.AddressSpace)
    (outWidth outLen : ℕ) :
    prependStore r (callStore state input outWidth outLen) =
      callStore (prependBank (fun _ : Fin r => 0) state) input outWidth outLen := by
  funext p
  cases p <;> simp [prependStore, callStore, threeAddressSpaceStore, packDSStore]

/-- Embedding a zero-register initial state matches `Data.init` on `prependStore`. -/
private theorem emb_init_eq (r : ℕ) (st : AddressSpaceStore ThreeAddressSpacePort) :
    emb .state (Data.init (r := r) st) = Data.init (prependStore r st) :=
  Data.ext (funext fun j => by fin_cases j <;> rfl) rfl

/-- Shifting a `threeAddressSpacePeak` at `.state` adds `r` only to its `.state` component. -/
private theorem shiftPeak_threeAddressSpacePeak (r statePeak inLen outLen : ℕ) :
    shiftPeak r .state (threeAddressSpacePeak statePeak inLen outLen) =
      threeAddressSpacePeak (statePeak + r) inLen outLen := by
  funext p
  cases p <;> simp [shiftPeak, threeAddressSpacePeak]

/-- Growing `.state` by `r` zeroed cells from an initial zero-filled `callStore` yields the
`initFrontier + r` zero-filled `callStore` with peaks bounded by its final frontiers. -/
theorem growZeroPrefix_callStore_execPeak {B : Basis}
    {r w stateWidth initFrontier outWidth initOutLen : ℕ}
    (initInput : WordRAM.AddressSpace) (hfit : 0 < r → Fits w (initFrontier + r)) :
    let st₀ := callStore (zeroAddressSpace stateWidth initFrontier) initInput outWidth initOutLen
    let st₁ :=
      callStore (zeroAddressSpace stateWidth (initFrontier + r)) initInput outWidth initOutLen
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := B) w
      (growZeroPrefix .state rfl r) (.init st₀)
      (fun u pk => u = .init st₁ ∧ ∀ p, pk p ≤ (st₁ p).frontier) (growZeroCost r) := by
  intro st₀ st₁
  have hst : prependStore r st₀ = st₁ := by
    simp only [st₀, st₁, prependStore_callStore, prependBank_zeroAddressSpace]
  refine (growZeroPrefix_init_execPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (r := r)
    .state rfl (st := st₀) (fun _ _ => rfl) hfit).mono (fun _ _ ⟨hu, hp⟩ => ?_) le_rfl
  refine ⟨hu.trans ((emb_init_eq r st₀).trans (congrArg AddressSpace.Data.init hst)), fun p => ?_⟩
  rw [hp, ← hst]
  cases p <;> simp [shiftPeak, prependStore, prependBank]

/-! ## Structured code reduction -/

/-- Compile both `initCode` and `opCode` of `P` to `2` CPU registers by parking the `r` virtual
registers in cells `[0, r)` of `.state` and clearing them to `0` on exit. -/
@[expose] def reduceDSCode {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) (P : DSCode resizeMode B r) : DSCode resizeMode B 2 where
  initCode := compileWithClear .state rfl φ P.initCode
  opCode := compileWithClear .state rfl φ P.opCode

/-- `reduceDSCode` does not introduce CPU-register-width reads. -/
theorem reduceDSCode_not_readsWidth {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) {P : DSCode resizeMode B r} (h : ¬P.ReadsWidth) :
    ¬(reduceDSCode φ P).ReadsWidth := by
  rintro (hi | ho)
  · exact compileWithClear_not_readsWidth ThreeAddressSpacePort.state rfl φ
      (fun h' => h (.inl h')) hi
  · exact compileWithClear_not_readsWidth ThreeAddressSpacePort.state rfl φ
      (fun h' => h (.inr h')) ho

/-- Variant of `reduceDSCode` for `.full` resizable `.state` banks that prepends `growZeroPrefix`
to `initCode`, keeping `opCode` definitionally equal to `(reduceDSCode φ P).opCode`. -/
@[expose] def reduceDSCodeGrow {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) (P : DSCode .full B r) : DSCode .full B 2 where
  initCode := .seq (growZeroPrefix .state rfl r) (reduceDSCode φ P).initCode
  opCode := (reduceDSCode φ P).opCode

/-- `reduceDSCodeGrow` does not introduce CPU-register-width reads. -/
theorem reduceDSCodeGrow_not_readsWidth {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) {P : DSCode .full B r} (h : ¬P.ReadsWidth) :
    ¬(reduceDSCodeGrow φ P).ReadsWidth := by
  have hr := reduceDSCode_not_readsWidth φ h
  rintro (hi | ho)
  · rcases (Code.readsWidth_seq _ _).mp hi with hg | hc
    · exact growZeroPrefix_not_readsWidth ThreeAddressSpacePort.state rfl r hg
    · exact hr (.inl hc)
  · exact hr (.inr ho)

/-! ## `DSSim` certificates and deterministic `StateTransitionImpl` reduction -/

private theorem shiftPeak_callStore_le (r : ℕ) {st inp : WordRAM.AddressSpace}
    {outW outL pk₁ : ℕ} (hfr : st.frontier ≤ pk₁) :
    shiftPeak r .state (fun t => (callStore st inp outW outL t).frontier) ≤
      threeAddressSpacePeak (pk₁ + r) inp.frontier outL := by
  rw [← shiftPeak_threeAddressSpacePeak]
  refine shiftPeak_mono fun p => ?_
  cases p <;> simp [callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace,
    threeAddressSpacePeak, hfr]

private theorem reduce_exit_post {r : ℕ}
    {fin₁ fin₂ : AddressSpaceStore ThreeAddressSpacePort}
    (h : fin₂ = Function.update fin₁ .state (prependBank (fun _ : Fin r => 0) (fin₁ .state))) :
    HasZeroPrefix r (fin₂ .state) ∧ dropBank r (fin₂ .state) = fin₁ .state ∧
      fin₂ .output = fin₁ .output := by
  subst h
  exact ⟨by simpa using hasZeroPrefix_prependBank_zero r (fin₁ .state), by simp, by simp⟩

private theorem reduce_call_sim {resizeMode : ResizeMode} {B : Basis}
    {r w outW outL pk₁ : ℕ} (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {c : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {st₁ st₂ inp : WordRAM.AddressSpace}
    (hwid : w ≤ st₁.width) (hfr : st₁.frontier ≤ pk₁) (hfit : Fits w (pk₁ + r))
    (hst₂ : prependBank (fun _ : Fin r => 0) st₁ = st₂) :
    ∃ W : WrappedSim w w c.program (compileWithClear .state rfl φ c).program
      (.init (callStore st₁ inp outW outL)) (.init (callStore st₂ inp outW outL)),
      W.sim.c ≤ dilation ∧ W.cPre + W.sim.cHalt ≤ clearCost r + 1 ∧ W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak pk₁ inp.frontier outL) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak pk₁ inp.frontier outL)) ≤
        threeAddressSpacePeak (pk₁ + r) inp.frontier outL ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        HasZeroPrefix r (fin₂ .state) ∧ dropBank r (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  have hinit : (⟨0, emb .state (Data.init (r := r) (callStore st₁ inp outW outL))⟩ :
      State ThreeAddressSpacePort 2) = .init (callStore st₂ inp outW outL) := by
    rw [emb_init_eq, prependStore_callStore, hst₂]
    rfl
  rw [← hinit]
  refine ⟨compileWithClearWrappedSim w .state rfl φ hArity c ⟨fun _ => fits_zero w, hwid⟩,
    le_rfl, (Nat.zero_add _).le, le_rfl, fun _ => hfit,
    sup_le (fun p => (embWith_frontier ..).le.trans (shiftPeak_callStore_le r hfr p))
      (shiftPeak_threeAddressSpacePeak ..).le,
    fun _ _ => reduce_exit_post⟩

private theorem reduceGrow_init_sim {B : Basis}
    {r w stateWidth outW initFr initPk initOutL : ℕ} {initIn : WordRAM.AddressSpace}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {P : DSCode .full B r} (hwid : w ≤ stateWidth)
    (hfr : initFr ≤ initPk) (hfit : Fits w (initPk + r)) :
    ∃ W : WrappedSim w w P.initProg (reduceDSCodeGrow φ P).initProg
      (.init (callStore (zeroAddressSpace stateWidth initFr) initIn outW initOutL))
      (.init (callStore (zeroAddressSpace stateWidth initFr) initIn outW initOutL)),
      W.sim.c ≤ dilation ∧ W.cPre + W.sim.cHalt ≤ growZeroCost r + clearCost r + 1 ∧
      W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak initPk initIn.frontier initOutL) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak initPk initIn.frontier initOutL)) ≤
        threeAddressSpacePeak (initPk + r) initIn.frontier initOutL ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        HasZeroPrefix r (fin₂ .state) ∧ dropBank r (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  let st := callStore (zeroAddressSpace stateWidth initFr) initIn outW initOutL
  exact ⟨prependGrowWrappedSim w ThreeAddressSpacePort.state rfl φ hArity P.initCode st
      (fun _ _ => rfl) (fun _ => show Fits w (initFr + r) by fits) hwid,
    le_rfl, (Nat.add_assoc ..).ge, le_rfl, fun _ => hfit,
    sup_le (shiftPeak_callStore_le (st := zeroAddressSpace stateWidth initFr) r hfr)
      (shiftPeak_threeAddressSpacePeak ..).le,
    fun _ _ => reduce_exit_post⟩

/-- Computable strict (`qInit = 0`, `qOp = 0`) `DSSim` certificate reducing `P` from `r` CPU
registers to `2` via `reduceDSCode`, uniformly over `resizeMode`. Parks virtual registers in
`[0, r)` of `.state` (`stateInv := HasZeroPrefix r`, `decodeState := dropBank r`,
`spaceMap := (· + r)`), shifts `initFrontier` and `initPeak` by `+ r`, uses dilation `dilation`
and additive overhead `clearCost r` on both initialization and operations, and leaves `.input` and
`.output` unchanged. -/
@[expose] def reduceDSSim {resizeMode : ResizeMode} {B : Basis} {r w stateWidth : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (P : DSCode resizeMode B r)
    (outWidth initFrontier initPeak initOutLen : ℕ) (initInput : WordRAM.AddressSpace) :
    DSSim w w stateWidth stateWidth outWidth outWidth P (reduceDSCode φ P)
      initFrontier initPeak initOutLen initInput where
  spaceMap := (· + r)
  spaceMap_mono _ _ h := Nat.add_le_add_right h r
  initFr₂ := initFrontier + r
  initPk₂ := initPeak + r
  initIn₂ := initInput
  initIn₂_bounded := id
  mapOpIn inp _ := inp
  mapOpIn_bounded := id
  outLenMap := id
  decodeOut _ := id
  stateInv := HasZeroPrefix r
  decodeState := dropBank r
  state_bounded hzp hb hw := ⟨hzp.bounded hb, hw⟩
  state_frontier_le hzp := (Nat.sub_add_cancel hzp.1).ge
  cInit := dilation
  ovInit := clearCost r
  qInit := 0
  qInit_lt_one := zero_lt_one
  cOp := dilation
  ovOp := clearCost r
  qOp := 0
  qOp_lt_one := zero_lt_one
  opCallOk _ _ _ _ := True
  init_sim _ hfr hfit _ := by
    exact reduce_call_sim φ hArity hwid hfr hfit (prependBank_zeroAddressSpace r _ _)
  op_sim hzp _ hw hfr _ _ hfit _ := by
    exact reduce_call_sim φ hArity (hw.symm ▸ hwid) hfr hfit hzp.prependBank_dropBank

/-- Variant of `reduceDSSim` for `.full` resizable `.state` banks that allocates the `r` zeroed
prefix cells on entry via `growZeroPrefix`, restoring `initFr₂ := initFrontier` at additive
initialization overhead `ovInit := growZeroCost r + clearCost r` while reusing `reduceDSSim`'s
operation simulation. -/
@[expose] def reduceGrowDSSim {B : Basis} {r w stateWidth : ℕ}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (P : DSCode .full B r)
    (outWidth initFrontier initPeak initOutLen : ℕ) (initInput : WordRAM.AddressSpace) :
    DSSim w w stateWidth stateWidth outWidth outWidth P (reduceDSCodeGrow φ P)
      initFrontier initPeak initOutLen initInput :=
  { reduceDSSim φ hArity hwid P outWidth initFrontier initPeak initOutLen initInput with
    initFr₂ := initFrontier
    ovInit := growZeroCost r + clearCost r
    init_sim := fun _ hfr hfit _ => by exact reduceGrow_init_sim φ hArity hwid hfr hfit }

/-- Reduce a deterministic `StateTransitionImpl` from `r` CPU registers to `2`, uniformly over
`resizeMode`, via `reduceDSSim` and `DSSim.liftDet`. Shifts `spaceBound`, `peakSpaceBound`,
`initFrontier`, and `initPeak` by `+ r`, scales `initPotential` and `potential` by `dilation`, sets
`initTime := dilation * C.initTime + clearCost r` and
`charge s o := dilation * C.charge s o + clearCost r`, and preserves all `.input` and `.output`
fields (and their cell widths) definitionally. -/
@[expose] def reduceStateTransition {resizeMode : ResizeMode} {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl (reduceDSCode φ P) D w stateWidth s₀ :=
  (reduceDSSim φ hArity hwid P C.outWidth C.initFrontier C.initPeak C.initOutLen
    C.initInput).liftDet C
    (fun h => h.of_le (Nat.le_add_right _ _))
    (fun _ _ _ _ _ h => ⟨h.of_le (Nat.le_add_right _ _), trivial⟩)

/-- Variant of `reduceStateTransition` for `.full` resizable `.state` banks that allocates the `r`
zeroed prefix cells on entry via `growZeroPrefix`, restoring `initFrontier := C.initFrontier` at
initialization time `dilation * C.initTime + (growZeroCost r + clearCost r)`. -/
@[expose] def reduceStateTransitionGrow {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode .full B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl (reduceDSCodeGrow φ P) D w stateWidth s₀ :=
  (reduceGrowDSSim φ hArity hwid P C.outWidth C.initFrontier C.initPeak C.initOutLen
    C.initInput).liftDet C
    (fun h => h.of_le (Nat.le_add_right _ _))
    (fun _ _ _ _ _ h => ⟨h.of_le (Nat.le_add_right _ _), trivial⟩)

end Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

end
