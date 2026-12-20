/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.ResizeWord
import CslibFrontier.Tactic.Fits

/-!
# Shared scaffolding for address-space word-size simulations

Layout-parametric packed-frontier helpers, simulation postconditions, port-free register-list
clearing, flat-operation lifting, and single-word grow/shrink routines shared by
`WordSize.AddressSpace.Single` and `WordSize.AddressSpace.Multi`.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.SimPost`: generic structured simulation postcondition
  parametric in the step relation and scratch-zero predicate.
* `Cslib.WordRAM.WordSize.AddressSpace.clearListCode`: port-free code zeroing a list of registers.
* `Cslib.WordRAM.WordSize.AddressSpace.ASLayout`, `ASPortRel`, `FlatOpSim`: shared register-file
  layout, port-level simulation invariant, and flat-operation `ExecBounded` simulation contract.
* `Cslib.WordRAM.WordSize.AddressSpace.compilePortOp`, `growPortCode`: shared `AddressSpace.Op`
  compiler and packed single-word grow sequence (after storing the old logical frontier).

## Main results

* `withClear_exec`: frontier-preserving epilogue folding for `SimPost` (supporting relation and
  scratch-predicate transitions).
* `clearList_exec`: `CodeExecPeak` specification for `clearListCode`.
* `ASPortRel.of_kept`: preservation of `ASPortRel` across steps preserving kept registers and
  address spaces.
* `compilePortOp_exec`, `growPort_exec`: `CodeExecPeak` simulation theorems for `compilePortOp` and
  `growPortCode`.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.Multiword.Exact (clearCode isRegOnly_clearCode exec_clearCode)

variable {ι : Type*} {σ : AddressSpaceSig ι}

@[local grind =] private theorem asData_set_regs_apply {r : ℕ} (x : AddressSpace.Data ι r)
    (i j : Fin r) (v : ℕ) : (x.set i v).regs j = if j = i then v else x.regs j := by
  simp [AddressSpace.Data.set, Function.update_apply]

@[local grind =] private theorem asData_setAddressSpace_apply [DecidableEq ι] {r : ℕ}
    (x : AddressSpace.Data ι r) (t p : ι) (bank : WordRAM.AddressSpace) :
    (x.setAddressSpace t bank).addressSpaces p = if p = t then bank else x.addressSpaces p := by
  simp [AddressSpace.Data.setAddressSpace, Function.update_apply]

/-! ## Packed-frontier bounds and simulation postconditions -/

/-- Monotonicity of `Fits w₂ (base + packedWords s w₁ w₂)` in the logical frontier `s`. -/
theorem fits_packed_mono {base s₁ s₂ w₁ w₂ : ℕ}
    (hf : Fits w₂ (base + packedWords s₂ w₁ w₂)) (hs : s₁ ≤ s₂) :
    Fits w₂ (base + packedWords s₁ w₁ w₂) := by
  have := packedWords_mono (w₁ := w₁) (w₂ := w₂) hs le_rfl
  fits

private theorem seq_eq_tail [DecidableEq ι] {R w T₁ T₂ : ℕ}
    {c₁ c₂ : AddressSpace.Code σ .exact R} {x : AddressSpace.Data ι R}
    {mid post : AddressSpace.Data ι R → (ι → ℕ) → Prop}
    (h₁ : CodeExecPeak w c₁ x mid T₁)
    (h₂ : ∀ u pk, mid u pk → ∃ z : AddressSpace.Data ι R,
      CodeExecPeak w c₂ u (fun v pk₂ => v = z ∧ ∀ p, pk₂ p = (u.addressSpaces p).frontier) T₂ ∧
      post z pk) :
    CodeExecPeak w (.seq c₁ c₂) x post (T₁ + T₂) :=
  h₁.frontier_le.seq fun u pk ⟨hm, hfr⟩ => by
    obtain ⟨z, e, hpz⟩ := h₂ u pk hm
    refine e.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
    rw [show (fun p => max (pk p) (pk₂ p)) = pk from
      funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
    exact hz ▸ hpz

/-- Structured simulation postcondition tracking `Rel`, exact packed peaks, scratch-zero
preservation, unused `sizeReg` slots, and background cells below `baseOf`. -/
@[expose] def SimPost {ι : Type*} {r R k : ℕ} (w₁ w₂ : ℕ) (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) (sizeReg : Fin k → Fin R)
    (Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop)
    (ScratchZero : AddressSpace.Data ι R → Prop)
    (tgt : AddressSpace.Data ι R) (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (z : AddressSpace.Data ι R) (pk₂ : ι → ℕ) : Prop :=
  (∃ y pk₁, post y pk₁ ∧ Rel y z ∧
    ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
  (ScratchZero tgt → ScratchZero z) ∧
  (∀ j : Fin k, j ∉ Set.range portIdx → z.regs (sizeReg j) = tgt.regs (sizeReg j)) ∧
  ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

/-- Append a frontier-preserving epilogue `clr`, folding its peaks into `c`'s via `frontier_le` and
transitioning the tracked relation from `Rel₁` to `Rel₂` and scratch predicate to `S₂`. -/
theorem withClear_exec [DecidableEq ι] {r R k w₁ w₂ T Tc : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {sizeReg : Fin k → Fin R}
    {Rel₁ Rel₂ : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop}
    {S₁ S₂ : AddressSpace.Data ι R → Prop}
    {c clr : AddressSpace.Code σ .exact R} {x tgt : AddressSpace.Data ι R}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w₂ c x (SimPost w₁ w₂ portIdx baseOf sizeReg Rel₁ S₁ tgt post) T)
    (hclear : ∀ {y u}, Rel₁ y u → ∃ z : AddressSpace.Data ι R,
      CodeExecPeak w₂ clr u (fun v pk => v = z ∧ ∀ p, pk p = (u.addressSpaces p).frontier) Tc ∧
      Rel₂ y z ∧ z.addressSpaces = u.addressSpaces ∧ S₂ z ∧
      ∀ q : Fin k, z.regs (sizeReg q) = u.regs (sizeReg q)) :
    CodeExecPeak w₂ (.seq c clr) x
      (SimPost w₁ w₂ portIdx baseOf sizeReg Rel₂ S₂ tgt post) (T + Tc) :=
  seq_eq_tail h fun _ _ ⟨⟨y, pk₁, hp, hru, hpk⟩, _, hout, hbg⟩ =>
    let ⟨z, e, hrz, has, hrest⟩ := hclear hru
    ⟨z, e, ⟨y, pk₁, hp, hrz, hpk⟩, fun _ => hrest.1,
      fun j hj => (hrest.2 j).trans (hout j hj), fun p a ha => has ▸ hbg p a ha⟩

private theorem mk_sim_same {r R k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {sizeReg : Fin k → Fin R} {Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop}
    {src src' : AddressSpace.Data ι r} {tgt u : AddressSpace.Data ι R}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop} {pk : ι → ℕ}
    (hfr : ∀ p, (tgt.addressSpaces p).frontier =
      baseOf p + packedWords (src.addressSpaces p).frontier w₁ w₂)
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) (hru : Rel src' u)
    (hpk : ∀ p, pk p = (tgt.addressSpaces p).frontier)
    (hout : ∀ j : Fin k, j ∉ Set.range portIdx → u.regs (sizeReg j) = tgt.regs (sizeReg j))
    (hbg : ∀ p a, a < baseOf p → (u.addressSpaces p).mem a = (tgt.addressSpaces p).mem a) :
    SimPost w₁ w₂ portIdx baseOf sizeReg Rel (fun _ => True) tgt post u pk :=
  ⟨⟨src', _, hp, hru, fun p => (hpk p).trans (hfr p)⟩, id, hout, hbg⟩

/-! ## Port-free register-list clearing -/

/-- Port-free code zeroing every register in `ds` (`ds.length` steps). -/
def clearListCode {R : ℕ} (ds : List (Fin R)) : AddressSpace.Code σ .exact R :=
  AddressSpace.Code.ofCodeRegOnly (clearCode ds)

/-- `clearListCode ds` zeroes every register in `ds` in `ds.length` steps, preserving boundedness,
address spaces, and every register outside `ds`. -/
theorem clearList_exec [DecidableEq ι] {R w : ℕ} (ds : List (Fin R))
    {x : AddressSpace.Data ι R} (hx : x.Bounded w) :
    ∃ y : AddressSpace.Data ι R,
      CodeExecPeak (σ := σ) w (clearListCode ds) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) ds.length ∧
      y.Bounded w ∧ y.addressSpaces = x.addressSpaces ∧
      (∀ q ∈ ds, y.regs q = 0) ∧ ∀ q ∉ ds, y.regs q = x.regs q := by
  obtain ⟨yd, hyd, hy0, _, hyf⟩ := exec_clearCode (w := w) ds ⟨x.regs, fun _ => 0⟩
  have hrun := CodeExecPeak.of_execBounded_zero (σ := σ) (x := x)
    (ExecBounded.of_execWithin_regOnly (isRegOnly_clearCode ds) hyd)
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (hrun.post_bounded hx).exists_post
  exact ⟨⟨yd.regs, x.addressSpaces⟩, hrun, hyb, rfl, hy0, hyf⟩

/-! ## Shared layout, port-level invariant, and flat-op contract -/

/-- Register-file layout embedding a flat `r₀`-register word-size compiler window, `k` per-port
logical-frontier slots, and twelve resize scratch lanes into `R` target registers, together with
the predicate `kept` of registers preserved across scratch-only steps. -/
structure ASLayout (r₀ R k : ℕ) where
  /-- Embedding of the flat compiler's `r₀` registers into the target register file. -/
  embed : Fin r₀ → Fin R
  /-- Flat-window slot holding the per-operation base anchor (scratch). -/
  baseSlot : Fin r₀
  /-- Flat-window slot holding the source word width `w₁` (kept). -/
  widthSlot : Fin r₀
  /-- Per-port logical-frontier register slots (kept and disjoint from `embed`). -/
  sizeReg : Fin k → Fin R
  /-- Twelve scratch lanes used by `growWordCode` and `shrinkWordCode`. -/
  rmap : Fin 12 → Fin R
  /-- Predicate selecting registers preserved by scratch-only steps. -/
  kept : Fin R → Prop
  /-- `embed` is injective. -/
  embed_inj : Function.Injective embed
  /-- `sizeReg` is injective. -/
  size_inj : Function.Injective sizeReg
  /-- `rmap` is injective. -/
  rmap_inj : Function.Injective rmap
  /-- The width register is kept. -/
  width_kept : kept (embed widthSlot)
  /-- Every logical-frontier slot is kept. -/
  size_kept : ∀ q, kept (sizeReg q)
  /-- The base-anchor register is scratch. -/
  base_not_kept : ¬kept (embed baseSlot)
  /-- Every resize lane is scratch. -/
  rmap_not_kept : ∀ m, ¬kept (rmap m)
  /-- Logical-frontier slots are disjoint from the embedded flat window. -/
  size_ne_embed : ∀ q i, sizeReg q ≠ embed i

/-- Port-level simulation invariant shared by single-word and multi-limb address-space simulations,
parameterized by a layout `L` and a flat-window register relation `regRel`. -/
structure ASPortRel {ι : Type*} {r r₀ R k : ℕ} (L : ASLayout r₀ R k)
    (regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop)
    (w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι R) : Prop where
  /-- Source data is bounded at CPU width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target data is bounded at CPU width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Every source port has cell width `w₁`. -/
  src_width : ∀ t, (src.addressSpaces t).width = w₁
  /-- Every target port has cell width `w₂`. -/
  tgt_width : ∀ t, (tgt.addressSpaces t).width = w₂
  /-- The width register holds `w₁`. -/
  width_eq : tgt.regs (L.embed L.widthSlot) = w₁
  /-- The embedded flat-window registers represent `src.regs`. -/
  reg_rel : regRel src.regs (tgt.regs ∘ L.embed)
  /-- Each target port's frontier is `baseOf t + packedWords (src t).frontier w₁ w₂`. -/
  frontier_eq : ∀ t, (tgt.addressSpaces t).frontier =
    baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂
  /-- Each port's `sizeReg` stores its source logical frontier. -/
  size_eq : ∀ t, tgt.regs (L.sizeReg (portIdx t)) = (src.addressSpaces t).frontier
  /-- Each target port tightly packs the corresponding source port above `baseOf t`. -/
  packed : ∀ t, PackedMem (baseOf t) (src.addressSpaces t).frontier w₁ w₂
    (src.addressSpaces t).mem (tgt.addressSpaces t).mem

/-- `ASPortRel` is preserved when boundedness holds, address spaces are unchanged, and all `L.kept`
registers agree with the prior target state. -/
theorem ASPortRel.of_kept {r r₀ R k w₁ w₂ : ℕ} {L : ASLayout r₀ R k}
    {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x y : AddressSpace.Data ι R}
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src x)
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hyb : y.Bounded w₂) (has : y.addressSpaces = x.addressSpaces)
    (hkept : ∀ j, L.kept j → y.regs j = x.regs j) :
    ASPortRel L regRel w₁ w₂ portIdx baseOf src y where
  src_bounded := hrel.src_bounded
  tgt_bounded := hyb
  src_width := hrel.src_width
  tgt_width t := has ▸ hrel.tgt_width t
  width_eq := (hkept _ L.width_kept).trans hrel.width_eq
  reg_rel := hcongr (fun _ hi => (hkept _ hi).symm) hrel.reg_rel
  frontier_eq t := has ▸ hrel.frontier_eq t
  size_eq t := (hkept _ (L.size_kept (portIdx t))).trans (hrel.size_eq t)
  packed t := has ▸ hrel.packed t

private theorem port_update_rel [DecidableEq ι] {r r₀ R k w₁ w₂ nxt : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι} {sbank : AddressSpace}
    {src : AddressSpace.Data ι r} {tgt y : AddressSpace.Data ι R}
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hsbb : sbank.Bounded) (hsbw : sbank.width = w₁) (hsbf : sbank.frontier = nxt)
    (hyb : y.Bounded w₂) (hweq : y.regs (L.embed L.widthSlot) = w₁)
    (hreg : regRel src.regs (y.regs ∘ L.embed))
    (hytw : (y.addressSpaces t).width = w₂)
    (hytf : (y.addressSpaces t).frontier = baseOf t + packedWords nxt w₁ w₂)
    (hyo : ∀ p, p ≠ t → y.addressSpaces p = tgt.addressSpaces p)
    (hypack : PackedMem (baseOf t) nxt w₁ w₂ sbank.mem (y.addressSpaces t).mem)
    (hybg : ∀ addr < baseOf t, (y.addressSpaces t).mem addr = (tgt.addressSpaces t).mem addr)
    (hynxt : y.regs (L.sizeReg (portIdx t)) = nxt)
    (hysz : ∀ p, p ≠ t → y.regs (L.sizeReg (portIdx p)) = tgt.regs (L.sizeReg (portIdx p))) :
    ASPortRel L regRel w₁ w₂ portIdx baseOf (src.setAddressSpace t sbank) y ∧
      ∀ p a, a < baseOf p → (y.addressSpaces p).mem a = (tgt.addressSpaces p).mem a :=
  ⟨⟨hrel.src_bounded.setAddressSpace hsbb, hyb,
    fun p => by grind [hrel.src_width p],
    fun p => by by_cases hp : p = t <;> grind [hrel.tgt_width p],
    hweq, hreg,
    fun p => by grind [hrel.frontier_eq p], fun p => by grind [hrel.size_eq p],
    fun p => by
      rcases eq_or_ne p t with rfl | hne
      · simpa [AddressSpace.Data.setAddressSpace, hsbf] using hypack
      · rw [hyo p hne, asData_setAddressSpace_apply, ite_eq_right hne]
        exact hrel.packed p⟩,
    fun p addr ha => by by_cases hp : p = t <;> grind⟩

/-- Bounded flat-memory simulation contract for compiling a single `WordRAM.Op` into `code` within
`T` target steps, preserving `widthSlot`, `regRel`, `PackedMem`, and cells below `base`. -/
@[expose] def FlatOpSim {B : Basis} {r r₀ : ℕ} (w₁ w₂ T : ℕ) (baseSlot widthSlot : Fin r₀)
    (regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop)
    (o : WordRAM.Op B r) (code : WordRAM.Code .exact r₀) : Prop :=
  ∀ {base S : ℕ} {srcF srcF' : WordRAM.Data r} {x : WordRAM.Data r₀},
    base + packedWords S w₁ w₂ ≤ 2 ^ w₂ →
    x.Bounded w₂ → (∀ i, Fits w₁ (srcF.regs i)) →
    x.regs baseSlot = base → x.regs widthSlot = w₁ →
    regRel srcF.regs x.regs → PackedMem base S w₁ w₂ srcF.mem x.mem →
    o.BoundedAccess S srcF → o.eval w₁ srcF = some srcF' →
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) code x y T ∧
      y.regs widthSlot = w₁ ∧ regRel srcF'.regs y.regs ∧
      PackedMem base S w₁ w₂ srcF'.mem y.mem ∧ ∀ a < base, y.mem a = x.mem a

/-! ## Shared per-atom code builders -/

private def liftFlatOpCode {r₀ R k : ℕ} (L : ASLayout r₀ R k) (t : ι)
    (ht : (σ t).canWrite = true) (base : ℕ) (code : WordRAM.Code .exact r₀) :
    AddressSpace.Code σ .exact R :=
  .seq (.op (.const (L.embed L.baseSlot) base))
    ((AddressSpace.Code.ofCode t ht code).rename L.embed)

private def liftFlatOpROCode {r₀ R k : ℕ} (L : ASLayout r₀ R k) (t : ι) (base : ℕ)
    (code : WordRAM.Code .exact r₀) : AddressSpace.Code σ .exact R :=
  .seq (.op (.const (L.embed L.baseSlot) base))
    ((AddressSpace.Code.ofCodeReadOnly t code).rename L.embed)

private def liftFlatOpRegCode {r₀ R k : ℕ} (L : ASLayout r₀ R k)
    (code : WordRAM.Code .exact r₀) : AddressSpace.Code σ .exact R :=
  .seq (.op (.const (L.embed L.baseSlot) 0))
    ((AddressSpace.Code.ofCodeRegOnly code).rename L.embed)

private def setupResizeCode {r₀ R k : ℕ} (L : ASLayout r₀ R k) (q : Fin k) (base : ℕ) :
    AddressSpace.Code σ .exact R :=
  .seq (.op (.const (L.rmap 0) base)) <|
  .seq (.op (.copy (L.rmap 9) (L.embed L.widthSlot))) <|
  .op (.copy (L.rmap 10) (L.sizeReg q))

private def bumpSizeCode {r₀ R k : ℕ} (L : ASLayout r₀ R k) (op : BinOp) (q : Fin k) :
    AddressSpace.Code σ .exact R :=
  .seq (.op (.const (L.rmap 0) 1)) (.op (.exactBin op (L.sizeReg q) (L.sizeReg q) (L.rmap 0)))

private def shrinkPortCode {r₀ R k : ℕ} (L : ASLayout r₀ R k) (q : Fin k) (base : ℕ)
    (t : ι) (hs : (σ t).canShrink = true) : AddressSpace.Code σ .exact R :=
  .seq (setupResizeCode L q base) <|
  .seq ((shrinkWordCode t hs).rename L.rmap) <|
  bumpSizeCode L .sub q

/-- Populate resize lanes, run `growWordCode` on port `t`, and increment `L.sizeReg q` by `1`. -/
def growPortCode {r₀ R k : ℕ} (L : ASLayout r₀ R k) (q : Fin k) (base : ℕ)
    (t : ι) (hg : (σ t).canGrow = true) : AddressSpace.Code σ .exact R :=
  .seq (setupResizeCode L q base) <|
  .seq ((growWordCode t hg).rename L.rmap) <|
  bumpSizeCode L .add q

/-- Compile a single `AddressSpace.Op` over `L` using flat-op compiler `compileFlat`,
scratch-clearing epilogue `clr`, metadata-read handler `readKept` for `addressSpaceLen` and
`addressSpaceWidth`, and old-frontier preamble `growPre` for `grow`. -/
def compilePortOp {B : Basis} {r r₀ R k : ℕ} (L : ASLayout r₀ R k)
    (compileFlat : WordRAM.Op B r → WordRAM.Code .exact r₀)
    (clr : AddressSpace.Code σ .exact R)
    (readKept growPre : Fin r → Fin R → AddressSpace.Code σ .exact R)
    (portIdx : ι → Fin k) (baseOf : ι → ℕ) :
    AddressSpace.Op σ B r → AddressSpace.Code σ .exact R
  | .const d v => .seq (liftFlatOpRegCode L (compileFlat (.const d v))) clr
  | .copy d s => .seq (liftFlatOpRegCode L (compileFlat (.copy d s))) clr
  | .alu f d args => .seq (liftFlatOpRegCode L (compileFlat (.alu f d args))) clr
  | .store t ht a s => .seq (liftFlatOpCode L t ht (baseOf t) (compileFlat (.store a s))) clr
  | .load d t a => .seq (liftFlatOpROCode L t (baseOf t) (compileFlat (.load d a))) clr
  | .grow d t hg =>
    .seq (.seq (growPre d (L.sizeReg (portIdx t))) (growPortCode L (portIdx t) (baseOf t) t hg)) clr
  | .shrink t hs => .seq (shrinkPortCode L (portIdx t) (baseOf t) t hs) clr
  | .addressSpaceLen d t => readKept d (L.sizeReg (portIdx t))
  | .addressSpaceWidth d _ => readKept d (L.embed L.widthSlot)

/-- Every `AddressSpace.Op` lowered by `compilePortOp` assembles to at least one instruction
whenever the metadata-read handler `readKept` does. -/
theorem compilePortOp_size_pos {B : Basis} {r r₀ R k : ℕ} (L : ASLayout r₀ R k)
    (compileFlat : WordRAM.Op B r → WordRAM.Code .exact r₀)
    (clr : AddressSpace.Code σ .exact R)
    (readKept growPre : Fin r → Fin R → AddressSpace.Code σ .exact R)
    (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (hread : ∀ d s, 0 < (readKept d s).size) (o : AddressSpace.Op σ B r) :
    0 < (compilePortOp L compileFlat clr readKept growPre portIdx baseOf o).size := by
  cases o <;>
    simp only [compilePortOp, liftFlatOpRegCode, liftFlatOpCode, liftFlatOpROCode, growPortCode,
      shrinkPortCode, setupResizeCode, Cslib.Program.Code.size] <;>
    first | exact hread _ _ | omega

/-! ## Flat-operation lifting -/

private structure LiftCompiledPost [DecidableEq ι] {r r₀ R k : ℕ} (L : ASLayout r₀ R k)
    (regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop) (base S w₁ w₂ T : ℕ) (mem : ℕ → ℕ)
    (lifted : AddressSpace.Code σ .exact r₀) (Has : AddressSpaceStore ι → (ℕ → ℕ) → Prop)
    (srcF' : WordRAM.Data r) (tgt y : AddressSpace.Data ι R) (ym : ℕ → ℕ) : Prop where
  exec : CodeExecPeak w₂ (.seq (.op (.const (L.embed L.baseSlot) base)) (lifted.rename L.embed)) tgt
    (fun u pk => u = y ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier) (1 + T)
  bdd : y.Bounded w₂
  width_eq : y.regs (L.embed L.widthSlot) = w₁
  reg_rel : regRel srcF'.regs (y.regs ∘ L.embed)
  size_eq : ∀ q : Fin k, y.regs (L.sizeReg q) = tgt.regs (L.sizeReg q)
  packed : PackedMem base S w₁ w₂ srcF'.mem ym
  mem_below : ∀ a < base, ym a = mem a
  has : Has y.addressSpaces ym

private theorem liftCompiled_exec [DecidableEq ι] {B : Basis} {r r₀ R k base S w₁ w₂ T : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {mem : ℕ → ℕ}
    {code : WordRAM.Code .exact r₀} {lifted : AddressSpace.Code σ .exact r₀}
    {Has : AddressSpaceStore ι → (ℕ → ℕ) → Prop}
    {o : WordRAM.Op B r} {src : AddressSpace.Data ι r}
    {srcF srcF' : WordRAM.Data r} {tgt : AddressSpace.Data ι R}
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hsim : FlatOpSim w₁ w₂ T L.baseSlot L.widthSlot regRel o code)
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hfitB : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hmemF : ∀ a, Fits w₂ (mem a)) (hsregs : srcF.regs = src.regs)
    (hpack : PackedMem base S w₁ w₂ srcF.mem mem)
    (hb : o.BoundedAccess S srcF) (he : o.eval w₁ srcF = some srcF')
    (hlift : ∀ {x₁ : AddressSpace.Data ι r₀} {yd : WordRAM.Data r₀},
      x₁.Bounded w₂ → x₁.addressSpaces = tgt.addressSpaces →
      ExecBounded w₂ (base + packedWords S w₁ w₂) code ⟨x₁.regs, mem⟩ yd T →
      ∃ y₁ : AddressSpace.Data ι r₀,
        CodeExecPeak w₂ lifted x₁
          (fun u pk => u = y₁ ∧ ∀ p, pk p = (x₁.addressSpaces p).frontier) T ∧
        y₁.regs = yd.regs ∧ Has y₁.addressSpaces yd.mem) :
    ∃ (y : AddressSpace.Data ι R) (ym : ℕ → ℕ),
      LiftCompiledPost L regRel base S w₁ w₂ T mem lifted Has srcF' tgt y ym := by
  let tgt₁ := tgt.set (L.embed L.baseSlot) base
  have hrel₁ := hrel.of_kept hcongr (hrel.tgt_bounded.set hfitB) rfl fun j hj =>
    Function.update_of_ne (fun h : j = L.embed L.baseSlot => L.base_not_kept (h ▸ hj)) _ _
  obtain ⟨yd, hyd, hyw, hyr, hpm⟩ := hsim (x := ⟨(tgt₁.comap L.embed).regs, mem⟩) hfit
    ⟨(hrel₁.tgt_bounded.comap _).1, hmemF⟩ (fun i => hsregs ▸ hrel.src_bounded.1 i)
    (Function.update_self _ _ _) hrel₁.width_eq (hsregs ▸ hrel₁.reg_rel) hpack hb he
  obtain ⟨y₁, hy₁, hy₁r, hhas⟩ := hlift (hrel₁.tgt_bounded.comap _) rfl hyd
  have e2 := hy₁.rename_eq L.embed_inj
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (e2.post_bounded hrel₁.tgt_bounded).exists_post
  have hin : (y₁.extend L.embed tgt₁).regs ∘ L.embed = yd.regs :=
    funext fun i => (AddressSpace.Data.extend_regs_apply L.embed_inj _ _ i).trans (congrFun hy₁r i)
  exact ⟨_, yd.mem, CodeExecPeak.seq_eq_same (CodeExecPeak.const hfitB) (fun _ => le_rfl) e2,
    hyb, (congrFun hin L.widthSlot).trans hyw, hin.symm ▸ hyr,
    fun q => (AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨j, hj⟩ =>
      L.size_ne_embed q j hj.symm).trans (Function.update_of_ne (L.size_ne_embed q _) _ _),
    hpm.1, hpm.2, hhas⟩

private theorem liftRO_sim [DecidableEq ι] {B : Basis} {r r₀ R k base S w₁ w₂ T : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {mem : ℕ → ℕ}
    {code : WordRAM.Code .exact r₀} {lifted : AddressSpace.Code σ .exact r₀}
    {o : WordRAM.Op B r} {src : AddressSpace.Data ι r}
    {srcF srcF' : WordRAM.Data r} {tgt : AddressSpace.Data ι R}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hsim : FlatOpSim w₁ w₂ T L.baseSlot L.widthSlot regRel o code)
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hfitB : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hmemF : ∀ a, Fits w₂ (mem a)) (hsregs : srcF.regs = src.regs)
    (hpack : PackedMem base S w₁ w₂ srcF.mem mem)
    (hb : o.BoundedAccess S srcF) (he : o.eval w₁ srcF = some srcF')
    (hsrc' : (⟨srcF'.regs, src.addressSpaces⟩ : AddressSpace.Data ι r).Bounded w₁)
    (hp : post ⟨srcF'.regs, src.addressSpaces⟩ (fun p => (src.addressSpaces p).frontier))
    (hlift : ∀ {x₁ : AddressSpace.Data ι r₀} {yd : WordRAM.Data r₀},
      x₁.addressSpaces = tgt.addressSpaces →
      ExecBounded w₂ (base + packedWords S w₁ w₂) code ⟨x₁.regs, mem⟩ yd T →
      CodeExecPeak w₂ lifted x₁ (fun u pk => u = ⟨yd.regs, x₁.addressSpaces⟩ ∧
        ∀ p, pk p = (x₁.addressSpaces p).frontier) T) :
    CodeExecPeak (σ := σ) w₂
      (.seq (.op (.const (L.embed L.baseSlot) base)) (lifted.rename L.embed)) tgt
      (SimPost w₁ w₂ portIdx baseOf L.sizeReg
        (ASPortRel L regRel w₁ w₂ portIdx baseOf) (fun _ => True) tgt post) (1 + T) := by
  obtain ⟨y, _, hlc⟩ := liftCompiled_exec (σ := σ)
    (Has := fun as _ => as = tgt.addressSpaces) @hcongr hsim hrel hfitB hfit hmemF hsregs hpack
    hb he fun _ hx₁as hyd => ⟨_, hlift hx₁as hyd, rfl, hx₁as⟩
  have hru : ASPortRel L regRel w₁ w₂ portIdx baseOf ⟨srcF'.regs, src.addressSpaces⟩ y :=
    ⟨hsrc', hlc.bdd, hrel.src_width, fun p => hlc.has ▸ hrel.tgt_width p, hlc.width_eq, hlc.reg_rel,
      fun p => hlc.has ▸ hrel.frontier_eq p, fun p => (hlc.size_eq _).trans (hrel.size_eq p),
      fun p => hlc.has ▸ hrel.packed p⟩
  exact hlc.exec.mono (fun _ pk ⟨hu, hpk⟩ => hu ▸ mk_sim_same hrel.frontier_eq hp hru hpk
    (fun j _ => hlc.size_eq j) (fun p a _ => by rw [hlc.has])) le_rfl

private theorem regOp_exec [DecidableEq ι] {B : Basis} {r r₀ R k w₁ w₂ T : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {code : WordRAM.Code .exact r₀}
    {o : WordRAM.Op B r} {src : AddressSpace.Data ι r} {srcF' : WordRAM.Data r}
    {tgt : AddressSpace.Data ι R} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 0 < w₂)
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hsim : FlatOpSim w₁ w₂ T L.baseSlot L.widthSlot regRel o code)
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hb : o.BoundedAccess 0 ⟨src.regs, fun _ => 0⟩)
    (he : o.eval w₁ ⟨src.regs, fun _ => 0⟩ = some srcF')
    (hsrc' : (⟨srcF'.regs, src.addressSpaces⟩ : AddressSpace.Data ι r).Bounded w₁)
    (hp : post ⟨srcF'.regs, src.addressSpaces⟩ (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂ (liftFlatOpRegCode L code) tgt
      (SimPost w₁ w₂ portIdx baseOf L.sizeReg
        (ASPortRel L regRel w₁ w₂ portIdx baseOf) (fun _ => True) tgt post) (1 + T) :=
  liftRO_sim (base := 0) (S := 0) (mem := fun _ => 0) @hcongr hsim hrel (fits_zero w₂) (by simp)
    (fun _ => fits_zero w₂) rfl (packedMem_zero hw₂ fun _ _ _ => rfl) hb he hsrc' hp
    fun _ hyd => CodeExecPeak.of_execBounded_zero (σ := σ) (by simpa using hyd)

private theorem loadOp_exec [DecidableEq ι] {B : Basis} {r r₀ R k w₁ w₂ T : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι} {d a : Fin r}
    {code : WordRAM.Code .exact r₀} {src src' : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι R} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hsim : FlatOpSim w₁ w₂ T L.baseSlot L.widthSlot regRel (WordRAM.Op.load (B := B) d a) code)
    (hsf : code.StoreFree)
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.load (σ := σ) (B := B) d t a).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂ (liftFlatOpROCode L t (baseOf t) code) tgt
      (SimPost w₁ w₂ portIdx baseOf L.sizeReg
        (ASPortRel L regRel w₁ w₂ portIdx baseOf) (fun _ => True) tgt post) (1 + T) := by
  obtain ⟨v, hrd, hput⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨halt, rfl⟩ := AddressSpace.read?_eq_some.mp hrd
  obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp hput
  have hmf (addr : ℕ) : Fits w₂ ((tgt.addressSpaces t).mem addr) :=
    hrel.tgt_width t ▸ (hrel.tgt_bounded.2 t).mem_fits addr
  exact liftRO_sim (S := (src.addressSpaces t).frontier) (srcF := src.toWordRAMData t)
    @hcongr hsim hrel (by fits) hfit.le hmf rfl (hrel.packed t) halt rfl
    (hrel.src_bounded.set hv) hp fun hx₁as hyd =>
      CodeExecPeak.of_execBounded_storeFree (σ := σ) hsf
        (hx₁as ▸ (hrel.frontier_eq t).symm.le) (fun addr _ => hx₁as ▸ hmf addr)
        (by simpa [AddressSpace.Data.toWordRAMData, hx₁as] using hyd)

private theorem storeOp_exec [DecidableEq ι] {B : Basis} {r r₀ R k w₁ w₂ T : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι} {ht : (σ t).canWrite = true} {a s : Fin r}
    {code : WordRAM.Code .exact r₀} {src src' : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι R} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hsim : FlatOpSim w₁ w₂ T L.baseSlot L.widthSlot regRel (WordRAM.Op.store (B := B) a s) code)
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.store (B := B) t ht a s).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (liftFlatOpCode L t ht (baseOf t) code) tgt
      (SimPost w₁ w₂ portIdx baseOf L.sizeReg
        (ASPortRel L regRel w₁ w₂ portIdx baseOf) (fun _ => True) tgt post) (1 + T) := by
  have hsb := AddressSpace.Op.eval_bounded hrel.src_bounded he
  obtain ⟨bank, hwr, rfl⟩ := Option.map_eq_some_iff.mp he
  have hsbb : bank.Bounded := by simpa [AddressSpace.Data.setAddressSpace] using hsb.2 t
  obtain ⟨halt, _, rfl⟩ := AddressSpace.write?_eq_some.mp hwr
  have hmf (addr : ℕ) : Fits w₂ ((tgt.addressSpaces t).mem addr) :=
    hrel.tgt_width t ▸ (hrel.tgt_bounded.2 t).mem_fits addr
  obtain ⟨y, _, hlc⟩ := liftCompiled_exec
    (Has := fun as m => (as t).width = w₂ ∧ (as t).frontier = (tgt.addressSpaces t).frontier ∧
      (∀ p, p ≠ t → as p = tgt.addressSpaces p) ∧ (as t).mem = m)
    (srcF := src.toWordRAMData t) @hcongr hsim hrel (by fits) hfit.le hmf rfl (hrel.packed t)
    halt rfl fun {x₁ yd} hx₁b hx₁as hyd =>
      ⟨x₁.embedWordRAM t yd, CodeExecPeak.of_execBounded ht
        (fun _ => hx₁as ▸ (hrel.tgt_width t).symm.le) (hx₁as ▸ (hrel.frontier_eq t).symm.le)
        (fun _ => hx₁b.1) (fun addr _ => hx₁as ▸ hmf addr)
        (by simpa [AddressSpace.Data.toWordRAMData, hx₁as] using hyd), rfl,
        by simp [hx₁as, hrel.tgt_width t], by simp [hx₁as],
        fun p hpne => (AddressSpace.Data.embedWordRAM_addressSpaces_ne hpne x₁ yd).trans
          (congrFun hx₁as p), by simp⟩
  obtain ⟨hyw, hyf, hyne, hytm⟩ := hlc.has
  obtain ⟨hru, hbg⟩ := port_update_rel hrel hsbb (hrel.src_width t) rfl hlc.bdd hlc.width_eq
    hlc.reg_rel hyw (hyf.trans (hrel.frontier_eq t)) hyne
    (hytm ▸ hlc.packed) (fun addr ha => hytm ▸ hlc.mem_below addr ha)
    ((hlc.size_eq _).trans (hrel.size_eq t)) (fun p _ => hlc.size_eq _)
  exact hlc.exec.mono (fun _ pk ⟨hu, hpk⟩ =>
    hu ▸ mk_sim_same hrel.frontier_eq hp hru hpk (fun j _ => hlc.size_eq j) hbg) le_rfl

/-! ## Shared packed grow and shrink -/

private structure SetupResizePost [DecidableEq ι] {r₀ R k : ℕ} (L : ASLayout r₀ R k) (q : Fin k)
    (base w w₁ sf : ℕ) (x u : AddressSpace.Data ι R) : Prop where
  exec : CodeExecPeak (σ := σ) w (setupResizeCode L q base) x
    (fun z pk => z = u ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 3
  bdd : u.Bounded w
  as_eq : u.addressSpaces = x.addressSpaces
  kept : ∀ j, L.kept j → u.regs j = x.regs j
  r0 : u.regs (L.rmap 0) = base
  r9 : u.regs (L.rmap 9) = w₁
  r10 : u.regs (L.rmap 10) = sf

private theorem setupResizeCode_exec [DecidableEq ι] {r₀ R k w w₁ sf : ℕ}
    (L : ASLayout r₀ R k) (q : Fin k) (base : ℕ) {x : AddressSpace.Data ι R} (hx : x.Bounded w)
    (hfitB : Fits w base) (hweq : x.regs (L.embed L.widthSlot) = w₁)
    (hseq : x.regs (L.sizeReg q) = sf) :
    ∃ u : AddressSpace.Data ι R, SetupResizePost (σ := σ) L q base w w₁ sf x u := by
  have hne (j : Fin R) (hj : L.kept j) (m : Fin 12) : j ≠ L.rmap m :=
    fun h => L.rmap_not_kept m (h ▸ hj)
  let x₁ := x.set (L.rmap 0) base
  let x₂ := x₁.set (L.rmap 9) w₁
  have hr1 : x₁.regs (L.embed L.widthSlot) = w₁ := by grind [hne _ L.width_kept 0]
  have hr2 : x₂.regs (L.sizeReg q) = sf := by
    grind [hne _ (L.size_kept q) 9, hne _ (L.size_kept q) 0]
  have hc1 : CodeExecPeak (σ := σ) (B := .exact) w (.op (.copy (L.rmap 9) (L.embed L.widthSlot)))
      x₁ (fun z pk => z = x₁.set (L.rmap 9) w₁ ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
    hr1 ▸ CodeExecPeak.copy
  have hc2 : CodeExecPeak (σ := σ) (B := .exact) w (.op (.copy (L.rmap 10) (L.sizeReg q)))
      x₂ (fun z pk => z = x₂.set (L.rmap 10) sf ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
    hr2 ▸ CodeExecPeak.copy
  exact ⟨x₂.set (L.rmap 10) sf,
    CodeExecPeak.seq_eq_same (CodeExecPeak.const hfitB) (fun _ => le_rfl)
      (CodeExecPeak.seq_eq_same hc1 (fun _ => le_rfl) hc2),
    ((hx.set hfitB).set (hweq ▸ hx.1 _)).set (hseq ▸ hx.1 _), rfl,
    fun j hj => by grind [hne j hj 10, hne j hj 9, hne j hj 0],
    by grind [L.rmap_inj.ne (show (0 : Fin 12) ≠ 10 by decide),
      L.rmap_inj.ne (show (0 : Fin 12) ≠ 9 by decide)],
    by grind [L.rmap_inj.ne (show (9 : Fin 12) ≠ 10 by decide)], by grind⟩

private theorem bumpSizeCode_exec [DecidableEq ι] {r₀ R k w cur nxt : ℕ}
    (L : ASLayout r₀ R k) {op : BinOp} {q : Fin k} {x : AddressSpace.Data ι R}
    (hw : 0 < w) (hx : x.Bounded w) (hcur : x.regs (L.sizeReg q) = cur)
    (hev : op.evalExact cur 1 = some nxt) (hfit : Fits w nxt) :
    let y := (x.set (L.rmap 0) 1).set (L.sizeReg q) nxt
    CodeExecPeak (σ := σ) w (bumpSizeCode L op q) x
      (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 ∧
    y.Bounded w ∧ y.addressSpaces = x.addressSpaces ∧ y.regs (L.sizeReg q) = nxt ∧
    ∀ j, L.kept j → j ≠ L.sizeReg q → y.regs j = x.regs j := by
  have h1 : Fits w 1 := Nat.one_lt_two_pow hw.ne'
  have hne0 : L.sizeReg q ≠ L.rmap 0 := fun h => L.rmap_not_kept 0 (h ▸ L.size_kept q)
  exact ⟨CodeExecPeak.seq_eq_same (CodeExecPeak.const h1) (fun _ => le_rfl)
      (CodeExecPeak.exactBin (by grind) hfit),
    (hx.set h1).set hfit, rfl, by grind,
    fun j hjk hjn => by grind [show j ≠ L.rmap 0 from fun h => L.rmap_not_kept 0 (h ▸ hjk)]⟩

private theorem resize_bump_step [DecidableEq ι] {r r₀ R k w₁ w₂ nxt : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {op : BinOp} {t : ι} {sbank : AddressSpace}
    {src : AddressSpace.Data ι r} {u tgt : AddressSpace.Data ι R} {gz : AddressSpace.Data ι 12}
    (hpInj : Function.Injective portIdx) (hw₂ : 0 < w₂)
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hub : u.Bounded w₂) (huasc : (u.comap L.rmap).addressSpaces = tgt.addressSpaces)
    (huk : ∀ j, L.kept j → u.regs j = tgt.regs j)
    (hev : op.evalExact (src.addressSpaces t).frontier 1 = some nxt) (hfitNxt : Fits w₂ nxt)
    (hsbb : sbank.Bounded) (hsbw : sbank.width = w₁) (hsbf : sbank.frontier = nxt)
    (hgzb : gz.Bounded w₂) (hgzw : (gz.addressSpaces t).width = w₂)
    (hgzf : (gz.addressSpaces t).frontier = baseOf t + packedWords nxt w₁ w₂)
    (hgzo : ∀ p, p ≠ t → gz.addressSpaces p = (u.comap L.rmap).addressSpaces p)
    (hgzm : ∀ addr < baseOf t,
      (gz.addressSpaces t).mem addr = ((u.comap L.rmap).addressSpaces t).mem addr)
    (hpack : PackedMem (baseOf t) nxt w₁ w₂ sbank.mem (gz.addressSpaces t).mem) :
    ∃ y : AddressSpace.Data ι R,
      CodeExecPeak (σ := σ) w₂ (bumpSizeCode L op (portIdx t)) (gz.extend L.rmap u)
        (fun z pk => z = y ∧ ∀ p, pk p = ((gz.extend L.rmap u).addressSpaces p).frontier) 2 ∧
      ASPortRel L regRel w₁ w₂ portIdx baseOf (src.setAddressSpace t sbank) y ∧
      (∀ j : Fin k, j ∉ Set.range portIdx → y.regs (L.sizeReg j) = tgt.regs (L.sizeReg j)) ∧
      ∀ p a, a < baseOf p → (y.addressSpaces p).mem a = (tgt.addressSpaces p).mem a := by
  have hext {j : Fin R} (hj : L.kept j) : (gz.extend L.rmap u).regs j = tgt.regs j :=
    (AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨m, hm⟩ =>
      L.rmap_not_kept m (hm ▸ hj)).trans (huk j hj)
  obtain ⟨eb, hyb, _, hynxt, hybk⟩ := bumpSizeCode_exec (σ := σ) L hw₂
    (hgzb.extend fun j _ => hub.1 j) ((hext (L.size_kept _)).trans (hrel.size_eq t)) hev hfitNxt
  have hyk {j : Fin R} (hj : L.kept j) (hjn : j ≠ L.sizeReg (portIdx t)) :=
    (hybk j hj hjn).trans (hext hj)
  obtain ⟨hr', hbg⟩ := port_update_rel hrel hsbb hsbw hsbf hyb
    ((hyk L.width_kept (L.size_ne_embed _ _).symm).trans hrel.width_eq)
    (hcongr (fun _ hi => (hyk hi (L.size_ne_embed _ _).symm).symm) hrel.reg_rel)
    hgzw hgzf (fun p hne => (hgzo p hne).trans (congrFun huasc p)) hpack
    (fun addr ha => (hgzm addr ha).trans (by rw [huasc])) hynxt
    (fun p hne => hyk (L.size_kept _) (L.size_inj.ne (hpInj.ne hne)))
  exact ⟨_, eb, hr', fun j hj => hyk (L.size_kept j) (L.size_inj.ne fun he => hj ⟨t, he.symm⟩), hbg⟩

private theorem shrinkPort_exec [DecidableEq ι] {B : Basis} {C r r₀ R k w₁ w₂ : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι} {hs : (σ t).canShrink = true}
    {src src' : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι R}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 0 < w₂) (hC : w₁ ≤ C * w₂)
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.shrink (B := B) t hs).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (shrinkPortCode L (portIdx t) (baseOf t) t hs) tgt
      (SimPost w₁ w₂ portIdx baseOf L.sizeReg
        (ASPortRel L regRel w₁ w₂ portIdx baseOf) (fun _ => True) tgt post) (4 * C + 40) := by
  obtain ⟨sbank, hpop, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hpos, hsbeq⟩ := AddressSpace.pop?_eq_some.mp hpop
  obtain ⟨S, hS⟩ : ∃ S, (src.addressSpaces t).frontier = S + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨u, hsu⟩ := setupResizeCode_exec (σ := σ) L (portIdx t)
    (baseOf t) hrel.tgt_bounded (by fits) hrel.width_eq (hrel.size_eq t)
  have huasc : (u.comap L.rmap).addressSpaces = tgt.addressSpaces := hsu.as_eq
  have hsh := (shrinkWordCode_exec (hs := hs) (x := u.comap L.rmap) (hsu.bdd.comap _)
    (huasc ▸ hrel.tgt_width t) hsu.r0 hsu.r9 (hsu.r10.trans hS)
    (huasc ▸ (hrel.frontier_eq t).trans (by rw [hS]))
    (huasc ▸ hS ▸ hrel.packed t) (hS ▸ hfit)).rename L.rmap_inj
  have hfitSS : Fits w₂ (S + 1) := (hrel.size_eq t).trans hS ▸ hrel.tgt_bounded.1 _
  have hdlt := packedWords_succ_le (S := S) hC
  refine (CodeExecPeak.seq_eq_same hsu.exec (fun p => by rw [hsu.as_eq])
    (seq_eq_tail (T₂ := 2) hsh ?_)).mono_bound (by omega)
  rintro _ pk₁ ⟨gz, hgz, rfl⟩
  obtain ⟨hgzb, hgzw, hgzf, hgzo, hgz₁⟩ := hgz
  obtain ⟨_, _, _, hpack, hgz₂⟩ := hgz₁
  obtain ⟨hgzm, hpk₁⟩ := hgz₂
  have hpack' : PackedMem (baseOf t) S w₁ w₂ sbank.mem (gz.addressSpaces t).mem :=
    ⟨fun i hi => (hpack.read_eq i hi).trans (by
      rw [← hsbeq, hS]
      exact (Function.update_of_ne hi.ne _ _).symm), hpack.mem_lt, hpack.trailing⟩
  obtain ⟨y, eb, hr', hout, hbg⟩ := resize_bump_step (σ := σ) (op := .sub) (nxt := S) hpInj hw₂
    @hcongr hrel hsu.bdd huasc hsu.kept (by simp [BinOp.evalExact, hS]) (by fits)
    ((hrel.src_bounded.2 t).pop? hpop) (hsbeq ▸ hrel.src_width t) (by simp [← hsbeq, hS])
    hgzb hgzw hgzf hgzo hgzm hpack'
  exact ⟨y, eb, mk_sim_same hrel.frontier_eq hp hr' (fun p => (hpk₁ p).trans (by rw [huasc]))
    hout hbg⟩

/-- Simulate `Op.grow dst t hg` by running a `Tpre`-step preamble `pre` that stores the old
logical frontier into `dst` (without modifying address spaces or `sizeReg` slots), followed by
`growPortCode` (`4 * C + 41` steps for `w₁ ≤ C * w₂`). -/
theorem growPort_exec [DecidableEq ι] {C r r₀ R k w₁ w₂ Tpre : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι} {hg : (σ t).canGrow = true} {dst : Fin r}
    {pre : AddressSpace.Code σ .exact R} {src : AddressSpace.Data ι r} {t' : AddressSpace}
    {tgt u₀ : AddressSpace.Data ι R} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hC : w₁ ≤ C * w₂)
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hpre : CodeExecPeak w₂ pre tgt
      (fun z pk => z = u₀ ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier) Tpre)
    (hru₀ : ASPortRel L regRel w₁ w₂ portIdx baseOf
      (src.set dst (src.addressSpaces t).frontier) u₀)
    (hu₀as : u₀.addressSpaces = tgt.addressSpaces)
    (hu₀sz : ∀ q : Fin k, u₀.regs (L.sizeReg q) = tgt.regs (L.sizeReg q))
    (hfitEnd : Fits w₂ (baseOf t + packedWords ((src.addressSpaces t).frontier + 1) w₁ w₂))
    (hfitS₂ : Fits w₂ ((src.addressSpaces t).frontier + 1))
    (hpush : (src.addressSpaces t).push? 0 = some t')
    (hp : post ((src.setAddressSpace t t').set dst (src.addressSpaces t).frontier)
      (fun i => max (src.addressSpaces i).frontier
        ((src.setAddressSpace t t').addressSpaces i).frontier)) :
    CodeExecPeak w₂ (.seq pre (growPortCode L (portIdx t) (baseOf t) t hg)) tgt
      (SimPost w₁ w₂ portIdx baseOf L.sizeReg
        (ASPortRel L regRel w₁ w₂ portIdx baseOf) (fun _ => True) tgt post)
      (Tpre + (4 * C + 41)) := by
  set S := (src.addressSpaces t).frontier
  have hw₂ : 0 < w₂ := Nat.pos_of_ne_zero fun h => by simp [Fits, h] at hfitS₂
  obtain ⟨u, hsu⟩ := setupResizeCode_exec (σ := σ) L (portIdx t)
    (baseOf t) hru₀.tgt_bounded (by fits) hru₀.width_eq (hru₀.size_eq t)
  have huasc : (u.comap L.rmap).addressSpaces = u₀.addressSpaces := hsu.as_eq
  have hgr := (growWordCode_exec (hg := hg) (x := u.comap L.rmap) (hsu.bdd.comap _)
    (huasc ▸ hru₀.tgt_width t) hsu.r0 hsu.r9 hsu.r10 (huasc ▸ hru₀.frontier_eq t)
    (huasc ▸ hru₀.packed t) hfitS₂ hfitEnd).rename L.rmap_inj
  have hdlt := packedWords_succ_le (S := S) hC
  refine (CodeExecPeak.seq_eq_same hpre (fun p => by rw [hu₀as])
    (CodeExecPeak.seq_eq_same hsu.exec (fun p => by rw [hsu.as_eq])
      (seq_eq_tail (T₂ := 2) hgr ?_))).mono_bound (by
      dsimp only [S, AddressSpace.Data.set] at hdlt ⊢
      omega)
  rintro _ pk₁ ⟨gz, hgz, rfl⟩
  obtain ⟨hgzb, hgzw, hgzf, hgzo, hgz₁⟩ := hgz
  obtain ⟨_, _, _, hpack, hgz₂⟩ := hgz₁
  obtain ⟨hgzm, hpkt, hpko⟩ := hgz₂
  obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
  obtain ⟨y, eb, hr', hout, hbg⟩ := resize_bump_step (σ := σ) (op := .add) (nxt := S + 1) hpInj
    hw₂ @hcongr hru₀ hsu.bdd huasc hsu.kept rfl hfitS₂ ((hru₀.src_bounded.2 t).push? hpush)
    (hru₀.src_width t) rfl hgzb hgzw hgzf hgzo hgzm hpack
  refine ⟨y, eb, ⟨_, _, hp, hr', fun p => ?_⟩, id,
    fun j hj => (hout j hj).trans (hu₀sz j), fun p addr ha => hu₀as ▸ hbg p addr ha⟩
  rcases eq_or_ne p t with rfl | hne
  · rw [hpkt]
    simp [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace, S]
  · rw [hpko p hne, huasc, hru₀.frontier_eq p]
    simp [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace, Function.update_of_ne hne]

/-- Simulate any `AddressSpace.Op` compiled by `compilePortOp` within `K` target steps. -/
theorem compilePortOp_exec [DecidableEq ι] {B : Basis} {C r r₀ R k w₁ w₂ Tf Tc K : ℕ}
    {L : ASLayout r₀ R k} {regRel : (Fin r → ℕ) → (Fin r₀ → ℕ) → Prop}
    {Rel : AddressSpace.Data ι r → AddressSpace.Data ι R → Prop}
    {ScratchZero : AddressSpace.Data ι R → Prop}
    {compileFlat : WordRAM.Op B r → WordRAM.Code .exact r₀}
    {clr : AddressSpace.Code σ .exact R}
    {readKept growPre : Fin r → Fin R → AddressSpace.Code σ .exact R}
    {portIdx : ι → Fin k} {baseOf S_peak : ι → ℕ}
    {o : AddressSpace.Op σ B r} {src src' : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι R} {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 0 < w₂) (hC : w₁ ≤ C * w₂)
    (hcongr : ∀ {sr tr₁ tr₂}, (∀ i, L.kept (L.embed i) → tr₁ i = tr₂ i) →
      regRel sr tr₁ → regRel sr tr₂)
    (hflat : ∀ fo : WordRAM.Op B r, (∀ d v, fo = .const d v → o = .const d v) →
      FlatOpSim w₁ w₂ Tf L.baseSlot L.widthSlot regRel fo (compileFlat fo))
    (hloadSF : ∀ d a, (compileFlat (.load d a)).StoreFree)
    (hclear : ∀ {y u}, ASPortRel L regRel w₁ w₂ portIdx baseOf y u →
      ∃ z : AddressSpace.Data ι R,
        CodeExecPeak w₂ clr u (fun v pk => v = z ∧ ∀ p, pk p = (u.addressSpaces p).frontier) Tc ∧
        Rel y z ∧ z.addressSpaces = u.addressSpaces ∧ ScratchZero z ∧
        ∀ q : Fin k, z.regs (L.sizeReg q) = u.regs (L.sizeReg q))
    (hTflat : Tf + (Tc + 1) ≤ K) (hTshrink : 4 * C + 40 + Tc ≤ K)
    (hread : ∀ d s v, tgt.regs s = v → Fits w₁ v →
      post (src.set d v) (fun p => (src.addressSpaces p).frontier) →
      CodeExecPeak w₂ (readKept d s) tgt
        (SimPost w₁ w₂ portIdx baseOf L.sizeReg Rel ScratchZero tgt post) K)
    (hgrow : ∀ d t (hg : (σ t).canGrow = true) t',
      Fits w₂ (baseOf t + packedWords ((src.addressSpaces t).frontier + 1) w₁ w₂) →
      Fits w₁ ((src.addressSpaces t).frontier + 1) →
      (src.addressSpaces t).push? 0 = some t' →
      post ((src.setAddressSpace t t').set d (src.addressSpaces t).frontier)
        (fun p => max (src.addressSpaces p).frontier
          ((src.setAddressSpace t t').addressSpaces p).frontier) →
      CodeExecPeak w₂
        (.seq (.seq (growPre d (L.sizeReg (portIdx t)))
          (growPortCode L (portIdx t) (baseOf t) t hg)) clr) tgt
        (SimPost w₁ w₂ portIdx baseOf L.sizeReg Rel ScratchZero tgt post) K)
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    (hrel : ASPortRel L regRel w₁ w₂ portIdx baseOf src tgt)
    (hS : ∀ p, max (src.addressSpaces p).frontier (src'.addressSpaces p).frontier ≤ S_peak p)
    (he : o.eval w₁ src = some src')
    (hp : post src' (fun p => max (src.addressSpaces p).frontier (src'.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (compilePortOp L compileFlat clr readKept growPre portIdx baseOf o) tgt
      (SimPost w₁ w₂ portIdx baseOf L.sizeReg Rel ScratchZero tgt post) K := by
  have hfitP (p : ι) : Fits w₂ (baseOf p + packedWords (src.addressSpaces p).frontier w₁ w₂) :=
    fits_packed_mono (hfitEnd p) ((Nat.le_max_left _ _).trans (hS p))
  have hwrap {c} (hc : CodeExecPeak w₂ c tgt (SimPost w₁ w₂ portIdx baseOf L.sizeReg
      (ASPortRel L regRel w₁ w₂ portIdx baseOf) (fun _ => True) tgt post) (1 + Tf)) :=
    (withClear_exec hc @hclear).mono_bound (by omega : 1 + Tf + Tc ≤ K)
  have hhp (hng : ∀ p d ht, o ≠ .grow d p ht) :
      post src' (fun p => (src.addressSpaces p).frontier) :=
    (funext fun p =>
      Nat.max_eq_left (AddressSpace.Op.eval_frontier_le_of_ne_grow he (hng p))) ▸ hp
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    exact hwrap (regOp_exec hw₂ @hcongr (hflat (.const d v) fun | _, _, rfl => rfl) hrel
      trivial (WordRAM.Data.put_eq_some.mpr ⟨hv, rfl⟩) (hrel.src_bounded.set hv)
      (hhp fun _ _ _ h => nomatch h))
  | copy d s =>
    cases he
    exact hwrap (regOp_exec hw₂ @hcongr (hflat (.copy d s) fun _ _ h => by cases h) hrel trivial rfl
      (hrel.src_bounded.set (hrel.src_bounded.1 s)) (hhp fun _ _ _ h => nomatch h))
  | alu f d args =>
    obtain ⟨v, hinterp, hput⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp hput
    exact hwrap (regOp_exec hw₂ @hcongr (hflat (.alu f d args) fun _ _ h => by cases h) hrel trivial
      (Option.bind_eq_some_iff.mpr ⟨v, hinterp, WordRAM.Data.put_eq_some.mpr ⟨hv, rfl⟩⟩)
      (hrel.src_bounded.set hv) (hhp fun _ _ _ h => nomatch h))
  | store t ht a s => exact hwrap (storeOp_exec @hcongr (hflat (.store a s) fun _ _ h => nomatch h)
      hrel (hfitP t) he (hhp fun _ _ _ h => nomatch h))
  | load d t a => exact hwrap (loadOp_exec @hcongr (hflat (.load d a) fun _ _ h => nomatch h)
      (hloadSF d a) hrel (hfitP t) he (hhp fun _ _ _ h => nomatch h))
  | grow d t hg =>
    obtain ⟨hfitS, b', hpush, rfl⟩ := AddressSpace.Op.eval_grow_eq_some.mp he
    exact hgrow d t hg b' (fits_packed_mono (hfitEnd t) (by
      simpa [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace,
        ← (AddressSpace.push?_eq_some.mp hpush).2] using (Nat.le_max_right _ _).trans (hS t)))
      hfitS hpush hp
  | shrink t hs => exact (withClear_exec (shrinkPort_exec hpInj hw₂ hC @hcongr hrel (hfitP t) he
      (hhp fun _ _ _ h => nomatch h)) @hclear).mono_bound hTshrink
  | addressSpaceLen d t =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    exact hread d _ _ (hrel.size_eq t) hv (hhp fun _ _ _ h => nomatch h)
  | addressSpaceWidth d t =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    exact hread d _ _ hrel.width_eq (hrel.src_width t ▸ hv)
      (hrel.src_width t ▸ hhp fun _ _ _ h => nomatch h)

end Cslib.WordRAM.WordSize.AddressSpace

end
