/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Reductions.HeteroSum
public import CslibFrontier.Computability.CostedIR.WordRAM.Compile.Core
public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Realize
public import CslibFrontier.Computability.CostedIR.WordRAM.Realize
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Word-RAM Realization Combinators and Split Contracts for `CostedIR` Reductions

Connects the syntactic `CostedIR` reduction and heterogeneous precomposition layer
(`CslibFrontier/Computability/CostedIR/Reductions/Basic.lean`,
`CslibFrontier/Computability/CostedIR/Reductions/HeteroSum.lean`) to the width-uniform Word-RAM
realization and expression-compiler contract layer (`TotalBaseRepr`, `UniformOpsRealization`,
`MapOpsRealization`, `UniformOrdFamily.toMapOpsRealization`, `OpsMapValid`, and
`CodeSizeBounded`), tracked under `#2205`:

1. **Disjoint-sum base representations (`BaseRepr.sum`, `TotalBaseRepr.sum`,
   `valRep_mapBase_iff`):** combines total, arena-materializing `TotalBaseRepr` families over
   `SortInterp.sum` and transports `ValRep` across any base-sort embedding `SortEmbed`.
2. **Register normalization and bridge realizations (`UniformOpsRealization.normalize`,
   `OpSig.single`, `OpsInterp.single`, `UniformOpsRealization.sumBridge`,
   `UniformOpsRealization.RightOpsBounded`, `OrdRealization.liftBridgeRight`,
   `UniformOrdFamily.liftBridgeRight`):** normalizes arbitrary (possibly result-aliasing) register
   layouts to canonical I/O registers `(arg = 0, res = 1, hp = 2, one = 3)` with `+5` instructions,
   combines atomic-operation realizations and single-op boundary cast realizations over
   `OpsInterp.sumBridge` with per-operation `CodeSizeBounded` preservation, certifies tighter
   per-operation Word-RAM bounds `RightOpsBounded` on `.right o` routines within that same bridge
   realization, and lifts persistent-AVL key comparators across `OpSig.sumBridge` with zero
   overhead.
3. **Word-RAM realization bundles and split precomposition contracts (`WordRAMBundle`,
   `WordRAMBundle.Bounded`, `WordRAMRealizable`, `CostedRed.MeetsWordRAMContract`,
   `CostedRed.MeetsSplitWordRAMContract`):** packages `TotalBaseRepr`,
   `UniformOpsRealization`, `MapOpsRealization`, `LawfulMapEqFamily`, `OpsMapCompatible`,
   `OpsMapValid`, and `SampMapCompatible` (matching the hypotheses of `compileExpr_spec`), lifts
   time/space and per-op/map code-size bounds into `WordRAMBundle.Bounded` and `WordRAMRealizable`,
   and closes `CostedRed.precomposeSum` under `CostedRed.MeetsSplitWordRAMContract` so that one
   shared bridge `WordRAMBundle` certifies both the global bridge ops and tighter per-`.right`-op
   bounds for operations reachable from `R.handle` (`R.handle.UsesOnlyRightOps`).

**Scope note:** `WordRAMBundle` packages deterministic atomic-operation realizations
(`UniformOpsRealization`), persistent-AVL map realizations (`MapOpsRealization`), total
arena-materializing base representations (`TotalBaseRepr`), and map-order/validity invariants
(`LawfulMapEqFamily`, `OpsMapCompatible`, `OpsMapValid`, `SampMapCompatible`);
`WordRAMBundle.Bounded` and `WordRAMRealizable` additionally bound atomic-op and map-op time/space
factors and per-op/map assembled code sizes. Probabilistic sampler and external oracle marshalling
realizations live separately in
`CslibFrontier/Computability/CostedIR/WordRAM/EffectRealize.lean` (`UniformSampRealization`,
`UniformIfaceRealization`), and whole-`Comp` compilation of reduction handlers into a single
Word-RAM program remains open under `#2205` (so `CostedRed.MeetsSplitWordRAMContract` isolates
per-atomic-op Word-RAM bounds on `W.opsReal.code (.right o)` rather than compiling `R.handle` as a
whole computation).

## Main definitions

- `BaseRepr.sum`, `TotalBaseRepr.sum`: disjoint-sum `BaseRepr` and `TotalBaseRepr` over
  `SortInterp.sum`.
- `OpSig.single`, `OpsInterp.single`, `OpSig.bridgeCastIn`, `OpsInterp.bridgeCastIn`,
  `OpSig.bridgeCastOut`, `OpsInterp.bridgeCastOut`: one-operation signatures and interpretations
  for boundary casts.
- `UniformOpsRealization.normalize`, `UniformOpsRealization.sumBridge`,
  `UniformOpsRealization.RightOpsBounded`: register normalization, heterogeneous bridge-sum
  realization, and per-`.right`-operation execution/size isolation on a bridge realization.
- `OrdRealization.liftBridgeRight`, `UniformOrdFamily.liftBridgeRight`: heterogeneous bridge-sum
  key-comparator realizations.
- `WordRAMBundle`, `WordRAMBundle.ofUniformOrdFamily`, `WordRAMBundle.Bounded`,
  `WordRAMRealizable`, `CostedRed.MeetsWordRAMContract`, `CostedRed.MeetsSplitWordRAMContract`:
  realization bundles (aligned with `compileExpr_spec`), bundle-level and existential bounds, and
  split bridge contracts.

## Main results

- `valRep_mapBase_iff`: `ValRep` transport along base-sort embeddings.
- `UniformOpsRealization.sumBridge_rightOpsBounded`: per-`.right`-op Word-RAM execution and
  code-size isolation inside `UniformOpsRealization.sumBridge`.
- `CostedRed.precomposeSum_meetsSplitWordRAMContract`: shared-bundle split Word-RAM contract
  composition for `CostedRed.precomposeSum` (for map-free atomic ops, samplers, and cast types
  with map-free outer reduction `R_out`).
-/

public section

open scoped BigOperators

namespace Cslib.Computability.CostedIR

open Cslib Cslib.DataStructure Cslib.WordRAM

/-! ## 1. Disjoint-Sum Base Representations and `ValRep` Transport -/

section BaseReprSum

variable {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}

/-- Disjoint sum of base-sort representations over `S₁.sum S₂` at word width `w`. -/
@[expose] def BaseRepr.sum {w : ℕ} (R₁ : BaseRepr S₁ w) (R₂ : BaseRepr S₂ w) :
    BaseRepr (S₁.sum S₂) w where
  Rep
    | .inl b, hp, mem, x, ptr => R₁.Rep b hp mem x ptr
    | .inr b, hp, mem, x, ptr => R₂.Rep b hp mem x ptr
  fits := fun {b} => by cases b with | inl _ => exact R₁.fits | inr _ => exact R₂.fits
  frame := fun {b} => by cases b with | inl _ => exact R₁.frame | inr _ => exact R₂.frame
  unique := fun {b} => by cases b with | inl _ => exact R₁.unique | inr _ => exact R₂.unique

/-- Disjoint sum of total, arena-materializing `TotalBaseRepr`s over `S₁.sum S₂`. -/
@[expose] def TotalBaseRepr.sum {w : ℕ} (R₁ : TotalBaseRepr S₁ w) (R₂ : TotalBaseRepr S₂ w) :
    TotalBaseRepr (S₁.sum S₂) w where
  toBaseRepr := R₁.toBaseRepr.sum R₂.toBaseRepr
  words_pos
    | .inl b, x => R₁.words_pos b x
    | .inr b, x => R₂.words_pos b x
  exists_rep
    | .inl b, x, hx => R₁.exists_rep b x hx
    | .inr b, x, hx => R₂.exists_rep b x hx

private theorem listRep_map_iff {α β : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {R₁ : α → ℕ → Prop} {R₂ : β → ℕ → Prop} (f : α → β) (g : β → α)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) (hR : ∀ x p, R₂ (f x) p ↔ R₁ x p) :
    ∀ {xs : List α} {ptr : ℕ}, ListRep w hp mem R₂ (xs.map f) ptr ↔ ListRep w hp mem R₁ xs ptr := by
  have hImp : ∀ {α' β' : Type} {Ra : α' → ℕ → Prop} {Rb : β' → ℕ → Prop} (h : α' → β')
      (hRab : ∀ x p, Ra x p → Rb (h x) p) {l : List α'} {ptr : ℕ},
      ListRep w hp mem Ra l ptr → ListRep w hp mem Rb (l.map h) ptr := by
    intro α' β' Ra Rb h hRab l ptr hl
    induction hl with
    | nil => exact .nil
    | cons hpos hb hfp hfl hcell hhd _ ih =>
        exact .cons hpos hb hfp (by simpa only [List.length_map] using hfl)
          (by simpa only [List.length_map] using hcell) (hRab _ _ hhd) ih
  intro xs ptr
  refine ⟨fun h => ?_, hImp f (fun x p => (hR x p).2)⟩
  have hback := hImp g (fun y p hy => by
    rw [← hgf y] at hy
    exact (hR (g y) p).1 hy) h
  rw [List.map_map] at hback
  have hid : xs.map (g ∘ f) = xs := List.map_id'' hfg xs
  exact hid ▸ hback

private def mapAVLMap {α₁ α₂ β₁ β₂ : Type} (fK : α₁ → α₂) (fV : β₁ → β₂) :
    MapAVL α₁ β₁ → MapAVL α₂ β₂
  | .nil => .nil
  | .node (k, v) h l r => .node (fK k, fV v) h (mapAVLMap fK fV l) (mapAVLMap fK fV r)

private theorem mapAVLMap_toList {α₁ α₂ β₁ β₂ : Type} (fK : α₁ → α₂) (fV : β₁ → β₂) :
    ∀ t : MapAVL α₁ β₁, (mapAVLMap fK fV t).toList = t.toList.map fun p => (fK p.1, fV p.2)
  | .nil => rfl
  | .node (_, _) _ l r => by
      simp [mapAVLMap, MapAVL.toList, mapAVLMap_toList fK fV l, mapAVLMap_toList fK fV r]

private theorem mapAVLMap_cachedHeight {α₁ α₂ β₁ β₂ : Type} (fK : α₁ → α₂) (fV : β₁ → β₂) :
    ∀ t : MapAVL α₁ β₁, (mapAVLMap fK fV t).cachedHeight = t.cachedHeight
  | .nil => rfl
  | .node (_, _) _ _ _ => rfl

private theorem mapAVLMap_numNodes {α₁ α₂ β₁ β₂ : Type} (fK : α₁ → α₂) (fV : β₁ → β₂) :
    ∀ t : MapAVL α₁ β₁, (mapAVLMap fK fV t).numNodes = t.numNodes
  | .nil => rfl
  | .node (_, _) _ l r => by
      have hl := mapAVLMap_numNodes fK fV l
      have hr := mapAVLMap_numNodes fK fV r
      simp only [AVLTree.numNodes] at hl hr ⊢
      simp [mapAVLMap, AVLTree.toBinaryTree, BinaryTree.numNodes, hl, hr]

private theorem mapAVLMap_rep {α₁ α₂ β₁ β₂ : Type} {w hp : ℕ} {mem : ℕ → ℕ}
    {Rk₁ : α₁ → ℕ → Prop} {Rk₂ : α₂ → ℕ → Prop} {Rv₁ : β₁ → ℕ → Prop} {Rv₂ : β₂ → ℕ → Prop}
    (fK : α₁ → α₂) (fV : β₁ → β₂)
    (hK : ∀ k p, Rk₁ k p → Rk₂ (fK k) p) (hV : ∀ v p, Rv₁ v p → Rv₂ (fV v) p)
    {t : MapAVL α₁ β₁} {ptr : ℕ} (ht : MapAVL.Rep w hp mem Rk₁ Rv₁ t ptr) :
    MapAVL.Rep w hp mem Rk₂ Rv₂ (mapAVLMap fK fV t) ptr := by
  induction ht with
  | nil => exact .nil
  | node hpos hb hfp hfh hfsz hh hcell hk hv _ _ ihl ihr =>
      exact .node hpos hb hfp hfh
        (by simpa only [mapAVLMap_numNodes] using hfsz)
        (by simpa only [mapAVLMap_cachedHeight] using hh)
        (by simpa only [mapAVLMap_numNodes] using hcell) (hK _ _ hk) (hV _ _ hv) ihl ihr

private theorem mapTreeRep_map_iff {α₁ α₂ β₁ β₂ : Type} {w hp h ptr : ℕ} {mem : ℕ → ℕ}
    {Rk₁ : α₁ → ℕ → Prop} {Rk₂ : α₂ → ℕ → Prop} {Rv₁ : β₁ → ℕ → Prop} {Rv₂ : β₂ → ℕ → Prop}
    (fK : α₁ → α₂) (gK : α₂ → α₁) (hKfg : ∀ k, gK (fK k) = k) (hKgf : ∀ k, fK (gK k) = k)
    (fV : β₁ → β₂) (gV : β₂ → β₁) (hVfg : ∀ v, gV (fV v) = v) (hVgf : ∀ v, fV (gV v) = v)
    (hRk : ∀ k p, Rk₂ (fK k) p ↔ Rk₁ k p) (hRv : ∀ v p, Rv₂ (fV v) p ↔ Rv₁ v p)
    {l : List (α₁ × β₁)} :
    MapTreeRep w hp mem Rk₂ Rv₂ (l.map fun p => (fK p.1, fV p.2)) h ptr ↔
      MapTreeRep w hp mem Rk₁ Rv₁ l h ptr := by
  refine ⟨fun ⟨t, ht, hl, hh⟩ => ?_, fun ⟨t, ht, hl, hh⟩ =>
    ⟨mapAVLMap fK fV t, mapAVLMap_rep fK fV (fun k p => (hRk k p).2) (fun v p => (hRv v p).2) ht,
      by rw [mapAVLMap_toList, hl], by rw [mapAVLMap_cachedHeight, hh]⟩⟩
  refine ⟨mapAVLMap gK gV t, mapAVLMap_rep gK gV
      (fun k p hk => by rw [← hKgf k] at hk; exact (hRk _ p).1 hk)
      (fun v p hv => by rw [← hVgf v] at hv; exact (hRv _ p).1 hv) ht, ?_,
    by rw [mapAVLMap_cachedHeight, hh]⟩
  rw [mapAVLMap_toList, hl, List.map_map]
  exact List.map_id'' (fun p => Prod.ext (hKfg p.1) (hVfg p.2)) l

/-- `ValRep` is invariant under any base-sort embedding `emb` whose base predicate agrees with
`R₁.Rep` via `R₂.Rep`. -/
theorem valRep_mapBase_iff {mapB : B₁ → B₂} {w hp : ℕ} {mem : ℕ → ℕ}
    (emb : SortEmbed mapB S₁ S₂) (R₁ : BaseRepr S₁ w) (R₂ : BaseRepr S₂ w)
    (hRep : ∀ b x ptr, R₂.Rep (mapB b) hp mem (emb.equiv b x) ptr ↔ R₁.Rep b hp mem x ptr) :
    ∀ (t : Ty B₁) (x : t.denote S₁) (ptr : ℕ),
      ValRep R₂ hp mem (t.mapBase mapB) (emb.toVal t x) ptr ↔ ValRep R₁ hp mem t x ptr
  | .base b, x, ptr => hRep b x ptr
  | .unit, (), _ | .bool, _, _ | .nat, _, _ | .opt _, none, _ => Iff.rfl
  | .opt t, some a, ptr => by
      simp only [Ty.mapBase, SortEmbed.toVal, Option.map_some, ValRep,
        valRep_mapBase_iff emb R₁ R₂ hRep t a]
  | .prod t u, (a, b), ptr => by
      simp only [Ty.mapBase, SortEmbed.toVal, ValRep,
        valRep_mapBase_iff emb R₁ R₂ hRep t a, valRep_mapBase_iff emb R₁ R₂ hRep u b]
  | .sum t _, .inl a, ptr => by
      simp only [Ty.mapBase, SortEmbed.toVal, ValRep, valRep_mapBase_iff emb R₁ R₂ hRep t a]
  | .sum _ u, .inr b, ptr => by
      simp only [Ty.mapBase, SortEmbed.toVal, ValRep, valRep_mapBase_iff emb R₁ R₂ hRep u b]
  | .list t, xs, ptr =>
      listRep_map_iff (emb.toVal t) (emb.ofVal t) (emb.ofVal_toVal t) (emb.toVal_ofVal t)
        (valRep_mapBase_iff emb R₁ R₂ hRep t)
  | .map cap k v, l, ptr => by
      simp only [Ty.mapBase, SortEmbed.toVal, ValRep, List.length_map, List.pairwise_map]
      have hInj : Function.Injective (emb.toVal k) :=
        Function.LeftInverse.injective (emb.ofVal_toVal k)
      have hPair : l.Pairwise (fun a b => emb.toVal k a.1 ≠ emb.toVal k b.1) ↔
          l.Pairwise (fun a b => a.1 ≠ b.1) := by
        simp only [List.pairwise_iff_get, hInj.ne_iff]
      exact and_congr Iff.rfl <| and_congr hPair <| exists_congr fun _ =>
        mapTreeRep_map_iff (emb.toVal k) (emb.ofVal k) (emb.ofVal_toVal k) (emb.toVal_ofVal k)
          (emb.toVal v) (emb.ofVal v) (emb.ofVal_toVal v) (emb.toVal_ofVal v)
          (valRep_mapBase_iff emb R₁ R₂ hRep k) (valRep_mapBase_iff emb R₁ R₂ hRep v)

/-- Left-summand `ValRep` invariance over `R₁.sum R₂`. -/
theorem valRep_sum_left_iff {w hp : ℕ} {mem : ℕ → ℕ} (R₁ : BaseRepr S₁ w) (R₂ : BaseRepr S₂ w)
    (t : Ty B₁) (x : t.denote S₁) (ptr : ℕ) :
    ValRep (R₁.sum R₂) hp mem (t.mapBase Sum.inl) ((SortEmbed.inl S₁ S₂).toVal t x) ptr ↔
      ValRep R₁ hp mem t x ptr :=
  valRep_mapBase_iff (SortEmbed.inl S₁ S₂) R₁ (R₁.sum R₂) (fun _ _ _ => Iff.rfl) t x ptr

/-- Right-summand `ValRep` invariance over `R₁.sum R₂`. -/
theorem valRep_sum_right_iff {w hp : ℕ} {mem : ℕ → ℕ} (R₁ : BaseRepr S₁ w) (R₂ : BaseRepr S₂ w)
    (t : Ty B₂) (x : t.denote S₂) (ptr : ℕ) :
    ValRep (R₁.sum R₂) hp mem (t.mapBase Sum.inr) ((SortEmbed.inr S₁ S₂).toVal t x) ptr ↔
      ValRep R₂ hp mem t x ptr :=
  valRep_mapBase_iff (SortEmbed.inr S₁ S₂) R₂ (R₁.sum R₂) (fun _ _ _ => Iff.rfl) t x ptr

end BaseReprSum

/-! ## 2. Register Normalization and Heterogeneous Bridge Realizations -/

section Normalize

/-- Wraps any `r`-register routine `(argReg, resReg, hpReg, oneReg)` into canonical I/O registers
`(arg = 0, res = 1, hp = 2, one = 3)` on `4 + r` registers using 5 register-copy instructions. -/
private def wrapCanonicalCode {r : ℕ} (argReg resReg hpReg oneReg : Fin r)
    (c : Code .standard r) : Code .standard (4 + r) :=
  let f : Fin r → Fin (4 + r) := Fin.natAdd 4
  .seq (.op (.copy (f argReg) ⟨0, by omega⟩)) <|
  .seq (.op (.copy (f hpReg) ⟨2, by omega⟩)) <|
  .seq (.op (.copy (f oneReg) ⟨3, by omega⟩)) <|
  .seq (c.rename f) <|
  .seq (.op (.copy ⟨1, by omega⟩ (f resReg))) <|
       (.op (.copy ⟨2, by omega⟩ (f hpReg)))

private theorem wrapCanonicalCode_size {r : ℕ} (argReg resReg hpReg oneReg : Fin r)
    (c : Code .standard r) :
    (wrapCanonicalCode argReg resReg hpReg oneReg c).size = c.size + 5 := by
  simp only [wrapCanonicalCode, Code.op, Cslib.Program.Code.size, Code.size_rename]
  omega

private theorem wrapCanonicalCode_isRandFree {r : ℕ} {argReg resReg hpReg oneReg : Fin r}
    {c : Code .standard r} (hc : c.IsRandFree) :
    (wrapCanonicalCode argReg resReg hpReg oneReg c).IsRandFree :=
  ⟨trivial, trivial, trivial, Code.isRandFree_rename _ hc, trivial, trivial⟩

private theorem wrapCanonicalCode_not_readsWidth {r : ℕ} {argReg resReg hpReg oneReg : Fin r}
    {c : Code .standard r} (hc : ¬c.ReadsWidth) :
    ¬(wrapCanonicalCode argReg resReg hpReg oneReg c).ReadsWidth := by
  have hrw : ¬(c.rename (Fin.natAdd 4)).ReadsWidth := mt (Code.readsWidth_rename _ _).1 hc
  simp only [wrapCanonicalCode, Code.ReadsWidth, Op.ReadsWidth, false_or, or_false]
  exact hrw

private theorem wrapCanonicalCode_exec {w r T : ℕ} {argReg resReg hpReg oneReg : Fin r}
    (hnd : List.Nodup [argReg, hpReg, oneReg]) {c : Code .standard r}
    {x : Data (4 + r)} (hbdd : x.Bounded w) {P : ℕ → (ℕ → ℕ) → ℕ → Prop}
    (hRun : ∀ xSub : Data r, xSub.Bounded w →
      xSub.regs argReg = x.regs ⟨0, by omega⟩ →
      xSub.regs hpReg = x.regs ⟨2, by omega⟩ →
      xSub.regs oneReg = x.regs ⟨3, by omega⟩ →
      xSub.mem = x.mem →
      ∃ ySub, ExecWithin w c xSub ySub T ∧
        PrefixFrame (xSub.regs hpReg) (xSub.regs hpReg) (ySub.regs hpReg) xSub.mem ySub.mem ∧
        P (ySub.regs hpReg) ySub.mem (ySub.regs resReg)) :
    ∃ y, ExecWithin w (wrapCanonicalCode argReg resReg hpReg oneReg c) x y (T + 5) ∧
      PrefixFrame (x.regs ⟨2, by omega⟩) (x.regs ⟨2, by omega⟩) (y.regs ⟨2, by omega⟩)
        x.mem y.mem ∧
      P (y.regs ⟨2, by omega⟩) y.mem (y.regs ⟨1, by omega⟩) := by
  let f : Fin r → Fin (4 + r) := Fin.natAdd 4
  have hf : Function.Injective f := Fin.natAdd_injective r 4
  have hlow (u : Fin r) {j : Fin (4 + r)} (hj : j.val < 4) : f u ≠ j := fun h => by
    have := congrArg Fin.val h
    simp only [f, Fin.val_natAdd] at this
    omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hnd
  have h01 : f argReg ≠ f hpReg := hf.ne hnd.1.1
  have h02 : f argReg ≠ f oneReg := hf.ne hnd.1.2
  have h12 : f hpReg ≠ f oneReg := hf.ne hnd.2
  have hspec (z : Data r) (hzB : z.Bounded w) (hzArg : z.regs argReg = x.regs ⟨0, by omega⟩)
      (hzHp : z.regs hpReg = x.regs ⟨2, by omega⟩) (hzOne : z.regs oneReg = x.regs ⟨3, by omega⟩)
      (hzMem : z.mem = x.mem) :
      ∃ ySub, ExecWithin w c z ySub T ∧
        PrefixFrame (x.regs ⟨2, by omega⟩) (x.regs ⟨2, by omega⟩) (ySub.regs hpReg)
          x.mem ySub.mem ∧
        P (ySub.regs hpReg) ySub.mem (ySub.regs resReg) := by
    obtain ⟨ySub, hySub, hext, hP⟩ := hRun z hzB hzArg hzHp hzOne hzMem
    exact ⟨ySub, hySub, hzHp ▸ hzMem ▸ hext, hP⟩
  dsimp only [wrapCanonicalCode]
  wram_exec
  wram_call (hspec _) renamed hf with y ⟨⟨hext, hP⟩, _⟩
  · wram_exec
    have hhp1 : f hpReg ≠ ⟨1, by omega⟩ := hlow hpReg (by simp)
    have h12' : (⟨1, by omega⟩ : Fin (4 + r)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    refine ⟨?_, ?_⟩
    · wram_simp [hhp1]
      exact hext
    · wram_simp [hhp1, h12']
      exact hP
  · have hx3 := ((hbdd.set (i := f argReg) (hbdd.1 ⟨0, by omega⟩)).set (i := f hpReg)
      (hbdd.1 ⟨2, by omega⟩)).set (i := f oneReg) (hbdd.1 ⟨3, by omega⟩)
    exact ⟨fun i => hx3.1 (f i), hx3.2⟩

private theorem canonicalInputRegs_nodup (r : ℕ) :
    List.Nodup ([⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] : List (Fin (4 + r))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, Fin.ext_iff]
  omega

section NormalizeAPI

variable {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
  {BRep : ∀ w, BaseRepr S w} {r : ℕ} (R : UniformOpsRealization OI BRep r)

/-- Normalizes any `UniformOpsRealization` on `r` registers to canonical I/O registers
`(arg = 0, res = 1, hp = 2, one = 3)` on `4 + r` registers, adding `+5` instructions per op and
`+5` to `timeFactor` while leaving `spaceFactor` unchanged. -/
def UniformOpsRealization.normalize : UniformOpsRealization OI BRep (4 + r) where
  argReg := ⟨0, by omega⟩
  resReg := ⟨1, by omega⟩
  hpReg := ⟨2, by omega⟩
  oneReg := ⟨3, by omega⟩
  inputRegs_nodup := canonicalInputRegs_nodup r
  timeFactor := R.timeFactor + 5
  spaceFactor := R.spaceFactor
  code o := wrapCanonicalCode R.argReg R.resReg R.hpReg R.oneReg (R.code o)
  isRandFree o := wrapCanonicalCode_isRandFree (R.isRandFree o)
  not_readsWidth o := wrapCanonicalCode_not_readsWidth (R.not_readsWidth o)
  exec w o x a W hbdd hpos hone haFits hW haRep hSpace := by
    obtain ⟨y, hy, hext, hsp, hres⟩ :=
      wrapCanonicalCode_exec R.inputRegs_nodup hbdd
        (P := fun hp' mem' res' =>
          hp' ≤ x.regs ⟨2, by omega⟩ + R.spaceFactor * (O.cost o + 1) ∧
          ValRep (BRep w) hp' mem' (O.cod o) (OI.eval o a) res')
        fun xSub hxB hxArg hxHp hxOne hxMem => by
          obtain ⟨ySub, hySub, hext, hsp, hres⟩ :=
            R.exec w o xSub a W hxB (hxHp ▸ hpos) (hxOne ▸ hone) haFits hW
              (hxArg ▸ hxHp ▸ hxMem ▸ haRep) (hxHp ▸ hSpace)
          exact ⟨ySub, hySub, hext, hxHp ▸ hsp, hres⟩
    have hT : R.timeFactor * (O.cost o + 1) + 5 ≤ (R.timeFactor + 5) * (O.cost o + 1) := by
      have : 5 ≤ 5 * (O.cost o + 1) := Nat.le_mul_of_pos_right 5 (Nat.succ_pos _)
      linarith
    exact ⟨y, hy.mono hT, hext, hsp, hres⟩

/-- Canonical argument register `0` of `UniformOpsRealization.normalize`. -/
@[simp] theorem UniformOpsRealization.normalize_argReg :
    R.normalize.argReg = ⟨0, by omega⟩ := by rfl

/-- Canonical result register `1` of `UniformOpsRealization.normalize`. -/
@[simp] theorem UniformOpsRealization.normalize_resReg :
    R.normalize.resReg = ⟨1, by omega⟩ := by rfl

/-- Canonical heap-pointer register `2` of `UniformOpsRealization.normalize`. -/
@[simp] theorem UniformOpsRealization.normalize_hpReg :
    R.normalize.hpReg = ⟨2, by omega⟩ := by rfl

/-- Canonical constant-one register `3` of `UniformOpsRealization.normalize`. -/
@[simp] theorem UniformOpsRealization.normalize_oneReg :
    R.normalize.oneReg = ⟨3, by omega⟩ := by rfl

/-- Time factor of `UniformOpsRealization.normalize`. -/
@[simp] theorem UniformOpsRealization.normalize_timeFactor :
    R.normalize.timeFactor = R.timeFactor + 5 := by rfl

/-- Space factor of `UniformOpsRealization.normalize`. -/
@[simp] theorem UniformOpsRealization.normalize_spaceFactor :
    R.normalize.spaceFactor = R.spaceFactor := by rfl

/-- `UniformOpsRealization.normalize` adds exactly `5` instructions to every operation routine. -/
theorem UniformOpsRealization.code_size_normalize (o : O.Op) :
    (R.normalize.code o).size = (R.code o).size + 5 :=
  wrapCanonicalCode_size R.argReg R.resReg R.hpReg R.oneReg (R.code o)

/-- `UniformOpsRealization.normalize` preserves `CodeSizeBounded` with `+5` per operation. -/
theorem UniformOpsRealization.CodeSizeBounded.normalize {R : UniformOpsRealization OI BRep r}
    {cap : O.Op → ℕ} (h : R.CodeSizeBounded cap) :
    R.normalize.CodeSizeBounded (fun o => cap o + 5) := fun o =>
  (R.code_size_normalize o).trans_le (Nat.add_le_add_right (h o) 5)

end NormalizeAPI

end Normalize

section BridgeRealization

variable {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
  {O₁ : OpSig B₁} {O₂ : OpSig B₂}
  {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}

/-- One-operation signature for realizing a single deterministic boundary operation `dom → cod`
with declared cost `c` and zero width delta. -/
@[expose] def OpSig.single {B : Type} (dom cod : Ty B) (c : ℕ) : OpSig B where
  Op := Unit
  dom _ := dom
  cod _ := cod
  cost _ := c
  widthDelta _ := 0
  widthDelta_le_cost _ := Nat.zero_le _

/-- Operation interpretation for a single deterministic boundary operation `f : dom → cod`. -/
@[expose] def OpsInterp.single {B : Type} {S : SortInterp B} {dom cod : Ty B} {c : ℕ}
    (f : dom.denote S → cod.denote S) : OpsInterp S (OpSig.single dom cod c) where
  eval _ x := f x

/-- One-operation signature for the incoming bridge cast `aIn₁.mapBase .inl → rIn₂.mapBase .inr`. -/
abbrev OpSig.bridgeCastIn (aIn₁ : Ty B₁) (rIn₂ : Ty B₂) (cCastIn : ℕ) :
    OpSig (B₁ ⊕ B₂) :=
  OpSig.single (aIn₁.mapBase .inl) (rIn₂.mapBase .inr) cCastIn

/-- Operation interpretation for the incoming bridge cast `fIn : aIn₁ → rIn₂` over `S₁.sum S₂`. -/
abbrev OpsInterp.bridgeCastIn {aIn₁ : Ty B₁} {rIn₂ : Ty B₂} {cCastIn : ℕ}
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) :
    OpsInterp (S₁.sum S₂) (OpSig.bridgeCastIn aIn₁ rIn₂ cCastIn) :=
  OpsInterp.single fun x =>
    (SortEmbed.inr S₁ S₂).toVal rIn₂ (fIn ((SortEmbed.inl S₁ S₂).ofVal aIn₁ x))

/-- One-operation signature for the outgoing bridge cast
`out₂.mapBase .inr → aOut₁.mapBase .inl`. -/
abbrev OpSig.bridgeCastOut (out₂ : Ty B₂) (aOut₁ : Ty B₁) (cCastOut : ℕ) :
    OpSig (B₁ ⊕ B₂) :=
  OpSig.single (out₂.mapBase .inr) (aOut₁.mapBase .inl) cCastOut

/-- Operation interpretation for the outgoing bridge cast `fOut : out₂ → aOut₁` over
`S₁.sum S₂`. -/
abbrev OpsInterp.bridgeCastOut {out₂ : Ty B₂} {aOut₁ : Ty B₁} {cCastOut : ℕ}
    (fOut : out₂.denote S₂ → aOut₁.denote S₁) :
    OpsInterp (S₁.sum S₂) (OpSig.bridgeCastOut out₂ aOut₁ cCastOut) :=
  OpsInterp.single fun x =>
    (SortEmbed.inl S₁ S₂).toVal aOut₁ (fOut ((SortEmbed.inr S₁ S₂).ofVal out₂ x))

private theorem sumBridge_exec_embed {B B' : Type} {mapB : B → B'}
    {S : SortInterp B} {S' : SortInterp B'} {O : OpSig B} {OI : OpsInterp S O}
    {BRep : ∀ w, BaseRepr S w} {BRep' : ∀ w, BaseRepr S' w} {R tF sF : ℕ} (hR : 4 ≤ R)
    (emb : SortEmbed mapB S S')
    (hVal : ∀ w hp mem t x ptr,
      ValRep (BRep' w) hp mem (t.mapBase mapB) (emb.toVal t x) ptr ↔ ValRep (BRep w) hp mem t x ptr)
    (N : UniformOpsRealization OI BRep R)
    (hArg : N.argReg = ⟨0, by omega⟩) (hRes : N.resReg = ⟨1, by omega⟩)
    (hHp : N.hpReg = ⟨2, by omega⟩) (hOne : N.oneReg = ⟨3, by omega⟩)
    (htF : N.timeFactor ≤ tF) (hsF : N.spaceFactor ≤ sF)
    (w : ℕ) (o : O.Op) (x : Data R) (a : ((O.dom o).mapBase mapB).denote S') (W : ℕ)
    (hbdd : x.Bounded w) (hpos : 1 ≤ x.regs ⟨2, by omega⟩) (hone : x.regs ⟨3, by omega⟩ = 1)
    (haFits : ((O.dom o).mapBase mapB).Fits S' W a) (hW : W + O.widthDelta o ≤ w)
    (haRep : ValRep (BRep' w) (x.regs ⟨2, by omega⟩) x.mem ((O.dom o).mapBase mapB) a
      (x.regs ⟨0, by omega⟩))
    (hSpace : Fits w (x.regs ⟨2, by omega⟩ + sF * (O.cost o + 1))) :
    ∃ y, ExecWithin w (N.code o) x y (tF * (O.cost o + 1)) ∧
      PrefixFrame (x.regs ⟨2, by omega⟩) (x.regs ⟨2, by omega⟩) (y.regs ⟨2, by omega⟩)
        x.mem y.mem ∧
      y.regs ⟨2, by omega⟩ ≤ x.regs ⟨2, by omega⟩ + sF * (O.cost o + 1) ∧
      ValRep (BRep' w) (y.regs ⟨2, by omega⟩) y.mem ((O.cod o).mapBase mapB)
        (emb.toVal (O.cod o) (OI.eval o (emb.ofVal (O.dom o) a))) (y.regs ⟨1, by omega⟩) := by
  have haF := (emb.fits_ofVal_iff W (O.dom o) a).2 haFits
  have haR : ValRep (BRep w) (x.regs N.hpReg) x.mem (O.dom o) (emb.ofVal (O.dom o) a)
      (x.regs N.argReg) := by
    rw [hHp, hArg]
    exact (hVal w _ _ (O.dom o) _ _).1 ((emb.toVal_ofVal (O.dom o) a).symm ▸ haRep)
  have hspLe : N.spaceFactor * (O.cost o + 1) ≤ sF * (O.cost o + 1) :=
    Nat.mul_le_mul_right _ hsF
  obtain ⟨y, hy, hext, hsp, hres⟩ :=
    N.exec w o x (emb.ofVal (O.dom o) a) W hbdd (hHp ▸ hpos) (hOne ▸ hone) haF hW haR
      (by rw [hHp]; fits [hspLe])
  rw [hHp] at hext hsp hres
  rw [hRes] at hres
  exact ⟨y, hy.mono (Nat.mul_le_mul_right _ htF), hext,
    hsp.trans (Nat.add_le_add_left hspLe _), (hVal w _ _ (O.cod o) _ _).2 hres⟩

private theorem sumBridge_exec_cast {B : Type} {S : SortInterp B} {dom cod : Ty B} {c : ℕ}
    {f : dom.denote S → cod.denote S} {BRep : ∀ w, BaseRepr S w} {R tF sF : ℕ} (hR : 4 ≤ R)
    (N : UniformOpsRealization (OpsInterp.single (c := c) f) BRep R)
    (hArg : N.argReg = ⟨0, by omega⟩) (hRes : N.resReg = ⟨1, by omega⟩)
    (hHp : N.hpReg = ⟨2, by omega⟩) (hOne : N.oneReg = ⟨3, by omega⟩)
    (htF : N.timeFactor ≤ tF) (hsF : N.spaceFactor ≤ sF)
    (w : ℕ) (x : Data R) (a : dom.denote S) (W : ℕ)
    (hbdd : x.Bounded w) (hpos : 1 ≤ x.regs ⟨2, by omega⟩) (hone : x.regs ⟨3, by omega⟩ = 1)
    (haFits : dom.Fits S W a) (hW : W + 0 ≤ w)
    (haRep : ValRep (BRep w) (x.regs ⟨2, by omega⟩) x.mem dom a (x.regs ⟨0, by omega⟩))
    (hSpace : Fits w (x.regs ⟨2, by omega⟩ + sF * (c + 1))) :
    ∃ y, ExecWithin w (N.code ()) x y (tF * (c + 1)) ∧
      PrefixFrame (x.regs ⟨2, by omega⟩) (x.regs ⟨2, by omega⟩) (y.regs ⟨2, by omega⟩)
        x.mem y.mem ∧
      y.regs ⟨2, by omega⟩ ≤ x.regs ⟨2, by omega⟩ + sF * (c + 1) ∧
      ValRep (BRep w) (y.regs ⟨2, by omega⟩) y.mem cod (f a) (y.regs ⟨1, by omega⟩) := by
  have hspLe : N.spaceFactor * (c + 1) ≤ sF * (c + 1) := Nat.mul_le_mul_right _ hsF
  obtain ⟨y, hy, hext, hsp, hres⟩ :=
    N.exec w () x a W hbdd (hHp ▸ hpos) (hOne ▸ hone) haFits hW
      (by rw [hHp, hArg]; exact haRep) (by dsimp only [OpSig.single]; rw [hHp]; fits [hspLe])
  rw [hHp] at hext hsp hres
  rw [hRes] at hres
  dsimp only [OpSig.single] at hsp
  exact ⟨y, hy.mono (Nat.mul_le_mul_right _ htF), hext,
    hsp.trans (Nat.add_le_add_left hspLe _), hres⟩

/-- Tight per-operation Word-RAM time, space, and code-size bounds restricted to the right-summand
routines `R.code (.right o)` of a bridge `UniformOpsRealization`, on the same realization `R` and
base representation `BRep` used by the full bridge contract. -/
structure UniformOpsRealization.RightOpsBounded {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    {BRep : ∀ w, BaseRepr (S₁.sum S₂) w} {r : ℕ}
    (R : UniformOpsRealization
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut) BRep r)
    (tFRight sFRight : ℕ) (capRight : O₂.Op → ℕ) : Prop where
  /-- Code size of each `.right o` routine is bounded by `capRight o`. -/
  code_size_le : ∀ o : O₂.Op, (R.code (.right o)).size ≤ capRight o
  /-- Every `.right o` routine executes within `(tFRight, sFRight)` rather than the bridge's
  global `(R.timeFactor, R.spaceFactor)`. -/
  exec_right : ∀ (w : ℕ) (o : O₂.Op) (x : Data r)
      (a : ((O₂.dom o).mapBase Sum.inr).denote (S₁.sum S₂)) (W : ℕ),
    x.Bounded w →
    1 ≤ x.regs R.hpReg →
    x.regs R.oneReg = 1 →
    ((O₂.dom o).mapBase Sum.inr).Fits (S₁.sum S₂) W a →
    W + O₂.widthDelta o ≤ w →
    ValRep (BRep w) (x.regs R.hpReg) x.mem ((O₂.dom o).mapBase Sum.inr) a (x.regs R.argReg) →
    Fits w (x.regs R.hpReg + sFRight * (O₂.cost o + 1)) →
    ∃ y,
      ExecWithin w (R.code (.right o)) x y (tFRight * (O₂.cost o + 1)) ∧
      PrefixFrame (x.regs R.hpReg) (x.regs R.hpReg) (y.regs R.hpReg) x.mem y.mem ∧
      y.regs R.hpReg ≤ x.regs R.hpReg + sFRight * (O₂.cost o + 1) ∧
      ValRep (BRep w) (y.regs R.hpReg) y.mem ((O₂.cod o).mapBase Sum.inr)
        ((OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
          OI₁ OI₂ fIn fOut).eval (.right o) a)
        (y.regs R.resReg)

/-- Monotonicity of `UniformOpsRealization.RightOpsBounded` in its time, space, and size caps. -/
theorem UniformOpsRealization.RightOpsBounded.mono {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    {BRep : ∀ w, BaseRepr (S₁.sum S₂) w} {r tF₁ sF₁ tF₂ sF₂ : ℕ}
    {cap₁ cap₂ : O₂.Op → ℕ}
    {R : UniformOpsRealization
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut) BRep r}
    (h : R.RightOpsBounded tF₁ sF₁ cap₁) (ht : tF₁ ≤ tF₂) (hs : sF₁ ≤ sF₂)
    (hc : ∀ o, cap₁ o ≤ cap₂ o) :
    R.RightOpsBounded tF₂ sF₂ cap₂ where
  code_size_le o := (h.code_size_le o).trans (hc o)
  exec_right w o x a W hbdd hpos hone haFits hW haRep hSpace := by
    have hspLe : sF₁ * (O₂.cost o + 1) ≤ sF₂ * (O₂.cost o + 1) := Nat.mul_le_mul_right _ hs
    obtain ⟨y, hy, hext, hsp, hres⟩ :=
      h.exec_right w o x a W hbdd hpos hone haFits hW haRep (by fits [hspLe])
    exact ⟨y, hy.mono (Nat.mul_le_mul_right _ ht), hext,
      hsp.trans (Nat.add_le_add_left hspLe _), hres⟩

section SumBridge

variable {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
  {BRep₁ : ∀ w, BaseRepr S₁ w} {BRep₂ : ∀ w, BaseRepr S₂ w}
  {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
  {r₁ r₂ rIn rOut : ℕ}
  (R₁ : UniformOpsRealization OI₁ BRep₁ r₁) (R₂ : UniformOpsRealization OI₂ BRep₂ r₂)
  (cIn : UniformOpsRealization (OpsInterp.bridgeCastIn (cCastIn := cCastIn) fIn)
    (fun w => (BRep₁ w).sum (BRep₂ w)) rIn)
  (cOut : UniformOpsRealization (OpsInterp.bridgeCastOut (cCastOut := cCastOut) fOut)
    (fun w => (BRep₁ w).sum (BRep₂ w)) rOut)

private theorem sumBridge_exec :
    let R := 4 + max (max r₁ r₂) (max rIn rOut)
    let N₁ := R₁.normalize.rename (Fin.castLE (by omega : 4 + r₁ ≤ R)) (Fin.castLE_injective _)
    let N₂ := R₂.normalize.rename (Fin.castLE (by omega : 4 + r₂ ≤ R)) (Fin.castLE_injective _)
    let NIn := cIn.normalize.rename (Fin.castLE (by omega : 4 + rIn ≤ R)) (Fin.castLE_injective _)
    let NOut := cOut.normalize.rename (Fin.castLE (by omega : 4 + rOut ≤ R))
      (Fin.castLE_injective _)
    let tF := max (max R₁.timeFactor R₂.timeFactor) (max cIn.timeFactor cOut.timeFactor) + 5
    let sF := max (max R₁.spaceFactor R₂.spaceFactor) (max cIn.spaceFactor cOut.spaceFactor)
    let OB := OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
    let OIB := OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut
    let code : OB.Op → Code .standard R := fun
      | .left o => N₁.code o
      | .right o => N₂.code o
      | .castIn => NIn.code ()
      | .castOut => NOut.code ()
    ∀ (w : ℕ) (o : OB.Op) (x : Data R) (a : (OB.dom o).denote (S₁.sum S₂)) (W : ℕ),
      x.Bounded w → 1 ≤ x.regs ⟨2, by omega⟩ → x.regs ⟨3, by omega⟩ = 1 →
      (OB.dom o).Fits (S₁.sum S₂) W a → W + OB.widthDelta o ≤ w →
      ValRep ((BRep₁ w).sum (BRep₂ w)) (x.regs ⟨2, by omega⟩) x.mem (OB.dom o) a
        (x.regs ⟨0, by omega⟩) →
      Fits w (x.regs ⟨2, by omega⟩ + sF * (OB.cost o + 1)) →
      ∃ y, ExecWithin w (code o) x y (tF * (OB.cost o + 1)) ∧
        PrefixFrame (x.regs ⟨2, by omega⟩) (x.regs ⟨2, by omega⟩) (y.regs ⟨2, by omega⟩)
          x.mem y.mem ∧
        y.regs ⟨2, by omega⟩ ≤ x.regs ⟨2, by omega⟩ + sF * (OB.cost o + 1) ∧
        ValRep ((BRep₁ w).sum (BRep₂ w)) (y.regs ⟨2, by omega⟩) y.mem (OB.cod o)
          (OIB.eval o a) (y.regs ⟨1, by omega⟩) := by
  intro R N₁ N₂ NIn NOut tF sF OB OIB code w o x a W hbdd hpos hone haFits hW haRep hSpace
  cases o with
  | left o =>
      exact sumBridge_exec_embed (by omega : 4 ≤ R) (SortEmbed.inl S₁ S₂)
        (fun w _ _ => valRep_sum_left_iff (BRep₁ w) (BRep₂ w)) N₁ rfl rfl rfl rfl
        (by simp only [N₁, tF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_timeFactor]; omega)
        (by simp only [N₁, sF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_spaceFactor]; omega)
        w o x a W hbdd hpos hone haFits hW haRep hSpace
  | right o =>
      exact sumBridge_exec_embed (by omega : 4 ≤ R) (SortEmbed.inr S₁ S₂)
        (fun w _ _ => valRep_sum_right_iff (BRep₁ w) (BRep₂ w)) N₂ rfl rfl rfl rfl
        (by simp only [N₂, tF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_timeFactor]; omega)
        (by simp only [N₂, sF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_spaceFactor]; omega)
        w o x a W hbdd hpos hone haFits hW haRep hSpace
  | castIn =>
      exact sumBridge_exec_cast (by omega : 4 ≤ R) NIn rfl rfl rfl rfl
        (by simp only [NIn, tF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_timeFactor]; omega)
        (by simp only [NIn, sF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_spaceFactor]; omega)
        w x a W hbdd hpos hone haFits hW haRep hSpace
  | castOut =>
      exact sumBridge_exec_cast (by omega : 4 ≤ R) NOut rfl rfl rfl rfl
        (by simp only [NOut, tF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_timeFactor]; omega)
        (by simp only [NOut, sF, UniformOpsRealization.rename,
              UniformOpsRealization.normalize_spaceFactor]; omega)
        w x a W hbdd hpos hone haFits hW haRep hSpace

/-- Combines two `UniformOpsRealization`s and two single-op cast realizations into a single
width-uniform realization over `OpsInterp.sumBridge OI₁ OI₂ fIn fOut` on
`4 + max (max r₁ r₂) (max rIn rOut)` registers with canonical I/O registers `(0, 1, 2, 3)`. -/
def UniformOpsRealization.sumBridge :
    UniformOpsRealization
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      (fun w => (BRep₁ w).sum (BRep₂ w)) (4 + max (max r₁ r₂) (max rIn rOut)) :=
  let R := 4 + max (max r₁ r₂) (max rIn rOut)
  let N₁ := R₁.normalize.rename (Fin.castLE (by omega : 4 + r₁ ≤ R)) (Fin.castLE_injective _)
  let N₂ := R₂.normalize.rename (Fin.castLE (by omega : 4 + r₂ ≤ R)) (Fin.castLE_injective _)
  let NIn := cIn.normalize.rename (Fin.castLE (by omega : 4 + rIn ≤ R)) (Fin.castLE_injective _)
  let NOut := cOut.normalize.rename (Fin.castLE (by omega : 4 + rOut ≤ R)) (Fin.castLE_injective _)
  let tF := max (max R₁.timeFactor R₂.timeFactor) (max cIn.timeFactor cOut.timeFactor) + 5
  let sF := max (max R₁.spaceFactor R₂.spaceFactor) (max cIn.spaceFactor cOut.spaceFactor)
  { argReg := ⟨0, by omega⟩
    resReg := ⟨1, by omega⟩
    hpReg := ⟨2, by omega⟩
    oneReg := ⟨3, by omega⟩
    inputRegs_nodup := canonicalInputRegs_nodup _
    timeFactor := tF
    spaceFactor := sF
    code
      | .left o => N₁.code o
      | .right o => N₂.code o
      | .castIn => NIn.code ()
      | .castOut => NOut.code ()
    isRandFree
      | .left o => N₁.isRandFree o
      | .right o => N₂.isRandFree o
      | .castIn => NIn.isRandFree ()
      | .castOut => NOut.isRandFree ()
    not_readsWidth
      | .left o => N₁.not_readsWidth o
      | .right o => N₂.not_readsWidth o
      | .castIn => NIn.not_readsWidth ()
      | .castOut => NOut.not_readsWidth ()
    exec := sumBridge_exec R₁ R₂ cIn cOut }

/-- Canonical argument register `0` of `UniformOpsRealization.sumBridge`. -/
@[simp] theorem UniformOpsRealization.sumBridge_argReg :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).argReg = ⟨0, by omega⟩ := by rfl

/-- Canonical result register `1` of `UniformOpsRealization.sumBridge`. -/
@[simp] theorem UniformOpsRealization.sumBridge_resReg :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).resReg = ⟨1, by omega⟩ := by rfl

/-- Canonical heap-pointer register `2` of `UniformOpsRealization.sumBridge`. -/
@[simp] theorem UniformOpsRealization.sumBridge_hpReg :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).hpReg = ⟨2, by omega⟩ := by rfl

/-- Canonical constant-one register `3` of `UniformOpsRealization.sumBridge`. -/
@[simp] theorem UniformOpsRealization.sumBridge_oneReg :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).oneReg = ⟨3, by omega⟩ := by rfl

/-- Time factor of `UniformOpsRealization.sumBridge`. -/
@[simp] theorem UniformOpsRealization.sumBridge_timeFactor :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).timeFactor =
      max (max R₁.timeFactor R₂.timeFactor) (max cIn.timeFactor cOut.timeFactor) + 5 := by rfl

/-- Space factor of `UniformOpsRealization.sumBridge`. -/
@[simp] theorem UniformOpsRealization.sumBridge_spaceFactor :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).spaceFactor =
      max (max R₁.spaceFactor R₂.spaceFactor) (max cIn.spaceFactor cOut.spaceFactor) := by rfl

/-- `UniformOpsRealization.sumBridge` preserves per-operation `CodeSizeBounded` with `+5`
normalization overhead on every branch (`left`, `right`, `castIn`, `castOut`). -/
theorem UniformOpsRealization.code_size_sumBridge_le {capIn capOut : ℕ}
    {cap₁ : O₁.Op → ℕ} {cap₂ : O₂.Op → ℕ}
    (h₁ : R₁.CodeSizeBounded cap₁) (h₂ : R₂.CodeSizeBounded cap₂)
    (hIn : (cIn.code ()).size ≤ capIn) (hOut : (cOut.code ()).size ≤ capOut) :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).CodeSizeBounded
      (BridgeOp.opSize (fun o => cap₁ o + 5) (fun o => cap₂ o + 5) (capIn + 5) (capOut + 5))
  | .left o =>
      ((UniformOpsRealization.CodeSizeBounded.rename_iff _ _ (Fin.castLE_injective _) _).2
        h₁.normalize) o
  | .right o =>
      ((UniformOpsRealization.CodeSizeBounded.rename_iff _ _ (Fin.castLE_injective _) _).2
        h₂.normalize) o
  | .castIn =>
      ((UniformOpsRealization.CodeSizeBounded.rename_iff _ _ (Fin.castLE_injective _) _).2
        (UniformOpsRealization.CodeSizeBounded.normalize (cap := fun _ => capIn)
          fun _ => hIn)) ()
  | .castOut =>
      ((UniformOpsRealization.CodeSizeBounded.rename_iff _ _ (Fin.castLE_injective _) _).2
        (UniformOpsRealization.CodeSizeBounded.normalize (cap := fun _ => capOut)
          fun _ => hOut)) ()

/-- In `UniformOpsRealization.sumBridge R₁ R₂ cIn cOut`, every `.right o` routine executes within
the inner realization's own normalized factors `(R₂.timeFactor + 5, R₂.spaceFactor)` and code size
`cap₂ o + 5`, independent of `R₁`, `cIn`, and `cOut`. -/
theorem UniformOpsRealization.sumBridge_rightOpsBounded {cap₂ : O₂.Op → ℕ}
    (h₂ : R₂.CodeSizeBounded cap₂) :
    (UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      R₁ R₂ cIn cOut).RightOpsBounded (R₂.timeFactor + 5) R₂.spaceFactor (fun o => cap₂ o + 5) where
  code_size_le o :=
    ((UniformOpsRealization.CodeSizeBounded.rename_iff _ _ (Fin.castLE_injective _) _).2
      h₂.normalize) o
  exec_right w o x a W hbdd hpos hone haFits hW haRep hSpace :=
    sumBridge_exec_embed (by omega) (SortEmbed.inr S₁ S₂)
      (fun w _ _ => valRep_sum_right_iff (BRep₁ w) (BRep₂ w))
      (R₂.normalize.rename (Fin.castLE (by omega)) (Fin.castLE_injective _))
      rfl rfl rfl rfl le_rfl le_rfl w o x a W hbdd hpos hone haFits hW haRep hSpace

end SumBridge

end BridgeRealization

/-! ## 3. Lifting Persistent-AVL Comparators Across `OpSig.sumBridge` -/

section BridgeOrd

variable {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
  {O₁ : OpSig B₁} {O₂ : OpSig B₂}
  {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}

private theorem ordRealization_liftBridgeRight_exec {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    {w rOrd : ℕ} {BRep₁ : BaseRepr S₁ w} {BRep₂ : BaseRepr S₂ w}
    {k : Ty B₂} {e : Expr O₂ [k, k] .bool}
    {lhsReg rhsReg resReg hpReg oneReg : Fin rOrd} {code : Code .standard rOrd} {time space : ℕ}
    (hExec : ∀ (x : Data rOrd) (a b : k.denote S₂) (W : ℕ),
      1 ≤ x.regs hpReg → x.regs oneReg = 1 → k.Fits S₂ W a → k.Fits S₂ W b →
      e.staticWidth W ≤ w →
      ValRep BRep₂ (x.regs hpReg) x.mem k a (x.regs lhsReg) →
      ValRep BRep₂ (x.regs hpReg) x.mem k b (x.regs rhsReg) →
      Fits w (x.regs hpReg + space) →
      ∃ y, ExecWithin w code x y time ∧
        PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
        y.regs hpReg ≤ x.regs hpReg + space ∧
        y.regs resReg = if e.eval OI₂ (.cons a (.cons b .nil)) then 1 else 0)
    (x : Data rOrd) (a b : (k.mapBase Sum.inr).denote (S₁.sum S₂)) (W : ℕ)
    (hpos : 1 ≤ x.regs hpReg) (hone : x.regs oneReg = 1)
    (haF : (k.mapBase Sum.inr).Fits (S₁.sum S₂) W a)
    (hbF : (k.mapBase Sum.inr).Fits (S₁.sum S₂) W b)
    (hW : (e.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁
      cCastIn cCastOut)).staticWidth W ≤ w)
    (haR : ValRep (BRep₁.sum BRep₂) (x.regs hpReg) x.mem (k.mapBase Sum.inr) a (x.regs lhsReg))
    (hbR : ValRep (BRep₁.sum BRep₂) (x.regs hpReg) x.mem (k.mapBase Sum.inr) b (x.regs rhsReg))
    (hSp : Fits w (x.regs hpReg + space)) :
    ∃ y, ExecWithin w code x y time ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + space ∧
      y.regs resReg = if Expr.eval
        (OI₁.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₂ fIn fOut)
        (Γ := [k.mapBase Sum.inr, k.mapBase Sum.inr]) (t := .bool)
        (e.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut))
        (.cons a (.cons b .nil)) then 1 else 0 := by
  let emb := SortEmbed.inr S₁ S₂
  have hSW := Expr.mapBase_staticWidth
    (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
    (fun _ => rfl) (fun _ => rfl) W e
  obtain ⟨y, hy, hext, hsp, hres⟩ := hExec x (emb.ofVal k a) (emb.ofVal k b) W hpos hone
    ((emb.fits_ofVal_iff W k a).2 haF) ((emb.fits_ofVal_iff W k b).2 hbF) (hSW ▸ hW)
    ((valRep_sum_right_iff BRep₁ BRep₂ k _ _).1
      (by dsimp only [emb]; simpa only [SortEmbed.toVal_ofVal] using haR))
    ((valRep_sum_right_iff BRep₁ BRep₂ k _ _).1
      (by dsimp only [emb]; simpa only [SortEmbed.toVal_ofVal] using hbR))
    hSp
  have hEq := Expr.eval_mapBase_bridgeRight_binary (cCastIn := cCastIn) (cCastOut := cCastOut)
    OI₁ OI₂ fIn fOut e a b
  exact ⟨y, hy, hext, hsp, hEq ▸ hres⟩

/-- Lifts a single `OrdRealization` over `OI₂` into `OpsInterp.sumBridge` with zero overhead. -/
def OrdRealization.liftBridgeRight (OI₁ : OpsInterp S₁ O₁) {OI₂ : OpsInterp S₂ O₂}
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
    {w : ℕ} (BRep₁ : BaseRepr S₁ w) {BRep₂ : BaseRepr S₂ w}
    {k : Ty B₂} {eqE ltE : Expr O₂ [k, k] .bool} {rOrd : ℕ}
    (R : OrdRealization OI₂ BRep₂ eqE ltE rOrd) :
    OrdRealization
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      (BRep₁.sum BRep₂)
      (eqE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut))
      (ltE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut))
      rOrd where
  lhsReg := R.lhsReg
  rhsReg := R.rhsReg
  resReg := R.resReg
  hpReg := R.hpReg
  oneReg := R.oneReg
  inputs_nodup := R.inputs_nodup
  eqTime := R.eqTime
  ltTime := R.ltTime
  eqSpace := R.eqSpace
  ltSpace := R.ltSpace
  eqCode := R.eqCode
  ltCode := R.ltCode
  eq_isRandFree := R.eq_isRandFree
  lt_isRandFree := R.lt_isRandFree
  eq_not_readsWidth := R.eq_not_readsWidth
  lt_not_readsWidth := R.lt_not_readsWidth
  eq_exec x a b W hpos hone haF hbF hW haR hbR hSp :=
    ordRealization_liftBridgeRight_exec R.eq_exec x a b W hpos hone haF hbF hW haR hbR hSp
  lt_exec x a b W hpos hone haF hbF hW haR hbR hSp :=
    ordRealization_liftBridgeRight_exec R.lt_exec x a b W hpos hone haF hbF hW haR hbR hSp

private structure LiftedBridgeOrdEntry (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
    (BRep₁ : ∀ w, BaseRepr S₁ w) (BRep₂ : ∀ w, BaseRepr S₂ w)
    (rOrd ordTimeFactor ordSpaceFactor : ℕ) (k : Ty (B₁ ⊕ B₂))
    (ord : MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k) where
  code : OrdCode rOrd
  lawful : LawfulMapOrd
    (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
    ord.eqE ord.ltE
  realize : ∀ w, OrdRealization
    (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
    ((BRep₁ w).sum (BRep₂ w)) ord.eqE ord.ltE rOrd
  toOrdCode_eq : ∀ w, (realize w).toOrdCode = code
  eqTime_le : ∀ w, (realize w).eqTime ≤ ordTimeFactor * (ord.eqE.cost + 1)
  ltTime_le : ∀ w, (realize w).ltTime ≤ ordTimeFactor * (ord.ltE.cost + 1)
  eqSpace_le : ∀ w, (realize w).eqSpace ≤ ordSpaceFactor * (ord.eqE.cost + 1)
  ltSpace_le : ∀ w, (realize w).ltSpace ≤ ordSpaceFactor * (ord.ltE.cost + 1)

section BridgeOrdFamily

variable (OI₁ : OpsInterp S₁ O₁) {OI₂ : OpsInterp S₂ O₂}
  (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
  (BRep₁ : ∀ w, BaseRepr S₁ w) {BRep₂ : ∀ w, BaseRepr S₂ w}
  {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)} {rOrd : ℕ}
  (F : UniformOrdFamily OI₂ BRep₂ keyOrd₂ rOrd)

private def liftedBridgeOrdEntry (k : Ty (B₁ ⊕ B₂))
    (ord : MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k)
    (h : liftKeyOrdBridgeRight keyOrd₂ k = some ord) :
    LiftedBridgeOrdEntry (cCastIn := cCastIn) (cCastOut := cCastOut)
      OI₁ OI₂ fIn fOut BRep₁ BRep₂ rOrd F.ordTimeFactor F.ordSpaceFactor k ord :=
  liftKeyOrdBridgeRightRec
    (motive := fun k ord _ =>
      LiftedBridgeOrdEntry (cCastIn := cCastIn) (cCastOut := cCastOut)
        OI₁ OI₂ fIn fOut BRep₁ BRep₂ rOrd F.ordTimeFactor F.ordSpaceFactor k ord)
    (fun k₂ ko hk =>
      { code := F.code k₂ ko hk
        lawful := LawfulMapOrd.liftBridgeRight (F.lawful k₂ ko hk)
        realize := fun w => OrdRealization.liftBridgeRight OI₁ fIn fOut (BRep₁ w)
          (F.realize w k₂ ko hk)
        toOrdCode_eq := fun w => F.toOrdCode_eq w k₂ ko hk
        eqTime_le := fun w => (F.eqTime_le w k₂ ko hk).trans_eq
          (congrArg (fun c => F.ordTimeFactor * (c + 1))
            (Expr.mapBase_cost _ (fun _ => rfl) ko.eqE).symm)
        ltTime_le := fun w => (F.ltTime_le w k₂ ko hk).trans_eq
          (congrArg (fun c => F.ordTimeFactor * (c + 1))
            (Expr.mapBase_cost _ (fun _ => rfl) ko.ltE).symm)
        eqSpace_le := fun w => (F.eqSpace_le w k₂ ko hk).trans_eq
          (congrArg (fun c => F.ordSpaceFactor * (c + 1))
            (Expr.mapBase_cost _ (fun _ => rfl) ko.eqE).symm)
        ltSpace_le := fun w => (F.ltSpace_le w k₂ ko hk).trans_eq
          (congrArg (fun c => F.ordSpaceFactor * (c + 1))
            (Expr.mapBase_cost _ (fun _ => rfl) ko.ltE).symm) })
    k ord h

/-- Lifts a `UniformOrdFamily` over `OI₂` into `OpsInterp.sumBridge OI₁ OI₂ fIn fOut` over
`BRep₁.sum BRep₂` with zero time/space overhead. -/
def UniformOrdFamily.liftBridgeRight :
    UniformOrdFamily
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      (fun w => (BRep₁ w).sum (BRep₂ w))
      (liftKeyOrdBridgeRight keyOrd₂) rOrd where
  code k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).code
  lawful k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).lawful
  ordTimeFactor := F.ordTimeFactor
  ordSpaceFactor := F.ordSpaceFactor
  realize w k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).realize w
  toOrdCode_eq w k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).toOrdCode_eq w
  eqTime_le w k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).eqTime_le w
  ltTime_le w k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).ltTime_le w
  eqSpace_le w k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).eqSpace_le w
  ltSpace_le w k ord h := (liftedBridgeOrdEntry OI₁ fIn fOut BRep₁ F k ord h).ltSpace_le w

/-- Time factor of `UniformOrdFamily.liftBridgeRight`. -/
@[simp] theorem UniformOrdFamily.liftBridgeRight_ordTimeFactor :
    (F.liftBridgeRight (cCastIn := cCastIn) (cCastOut := cCastOut)
      OI₁ fIn fOut BRep₁).ordTimeFactor = F.ordTimeFactor := by rfl

/-- Space factor of `UniformOrdFamily.liftBridgeRight`. -/
@[simp] theorem UniformOrdFamily.liftBridgeRight_ordSpaceFactor :
    (F.liftBridgeRight (cCastIn := cCastIn) (cCastOut := cCastOut)
      OI₁ fIn fOut BRep₁).ordSpaceFactor = F.ordSpaceFactor := by rfl

/-- On canonical right-summand keys, `UniformOrdFamily.liftBridgeRight` reuses `F.code` directly.
-/
theorem UniformOrdFamily.liftBridgeRight_code_mapBase {k₂ : Ty B₂} {ko : MapKeyOrd O₂ k₂}
    (hk : keyOrd₂ k₂ = some ko) :
    (F.liftBridgeRight (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ fIn fOut BRep₁).code
      (k₂.mapBase Sum.inr) _ (liftKeyOrdBridgeRight_mapBase keyOrd₂ hk) = F.code k₂ ko hk := by
  dsimp only [UniformOrdFamily.liftBridgeRight, liftedBridgeOrdEntry]
  rw [liftKeyOrdBridgeRightRec_mapBase]

/-- `UniformOrdFamily.liftBridgeRight` preserves `UniformOrdFamily.CodeSizeBounded`. -/
theorem UniformOrdFamily.liftBridgeRight_codeSizeBounded {eqCap ltCap : ℕ}
    (hSz : F.CodeSizeBounded eqCap ltCap) :
    (F.liftBridgeRight (cCastIn := cCastIn) (cCastOut := cCastOut)
      OI₁ fIn fOut BRep₁).CodeSizeBounded eqCap ltCap := fun k ord h =>
  liftKeyOrdBridgeRightRec
    (motive := fun k ord h =>
      let C := (F.liftBridgeRight (cCastIn := cCastIn) (cCastOut := cCastOut)
        OI₁ fIn fOut BRep₁).code k ord h
      C.eqCode.size ≤ eqCap ∧ C.ltCode.size ≤ ltCap)
    (fun k₂ ko hk =>
      (congrArg (fun C : OrdCode rOrd => C.eqCode.size ≤ eqCap ∧ C.ltCode.size ≤ ltCap)
        (F.liftBridgeRight_code_mapBase (cCastIn := cCastIn) (cCastOut := cCastOut)
          OI₁ fIn fOut BRep₁ hk)).mpr (hSz k₂ ko hk))
    k ord h

end BridgeOrdFamily

end BridgeOrd

/-! ## 4. Word-RAM Realization Bundles and Split Precomposition Contracts -/

section WordRAMContracts

/-- Width-uniform Word-RAM realization bundle for `(OI, SI, keyOrd)`: total arena-materializing
base representations (`TotalBaseRepr`), deterministic atomic-op realizations
(`UniformOpsRealization`), persistent-AVL map realizations (`MapOpsRealization`), and the
map-order/validity invariants (`LawfulMapEqFamily`, `OpsMapCompatible`, `OpsMapValid`,
`SampMapCompatible`) matching `compileExpr_spec`. Code-size bounds live in `WordRAMRealizable`;
sampler and oracle-marshalling realizations live in `EffectRealize.lean`. -/
structure WordRAMBundle {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    (OI : OpsInterp S O) (SI : SampInterp S X)
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) where
  /-- Total arena-materializing base-sort representation family across all widths `w`. -/
  baseRepr : ∀ w, TotalBaseRepr S w
  /-- Register-file size for atomic operation routines. -/
  rOps : ℕ
  /-- Register-file size for persistent map routines. -/
  rMap : ℕ
  /-- Width-uniform Word-RAM realization of all atomic operations in `O`. -/
  opsReal : UniformOpsRealization OI (fun w => (baseRepr w).toBaseRepr) rOps
  /-- Width-uniform Word-RAM realization of persistent map `mGet`/`mSet` under `keyOrd`. -/
  mapReal : MapOpsRealization OI (fun w => (baseRepr w).toBaseRepr) keyOrd rMap
  /-- Every registered key comparator satisfies `LawfulMapEq`. -/
  ordLawful : LawfulMapEqFamily OI keyOrd
  /-- Atomic operations preserve `WellFormedVal` and respect `SemEquiv`. -/
  opsCompat : OpsMapCompatible OI keyOrd
  /-- Atomic-operation outputs preserve `ValMapValid` (required by `compileExpr_spec`). -/
  opsValid : OpsMapValid OI keyOrd (fun w => (baseRepr w).toBaseRepr)
  /-- Internal samplers preserve `WellFormedVal` and respect `SemEquiv`. -/
  smpCompat : SampMapCompatible OI SI keyOrd

/-- One-call `WordRAMBundle` constructor wiring `UniformOrdFamily.toMapOpsRealization` (`42 + rOrd`
registers, `mtF = F.ordTimeFactor + 15`, `msF = F.ordSpaceFactor + 2`). -/
@[expose] def WordRAMBundle.ofUniformOrdFamily {B : Type} {S : SortInterp B} {O : OpSig B}
    {X : SampSig B} (OI : OpsInterp S O) (SI : SampInterp S X)
    (baseRepr : ∀ w, TotalBaseRepr S w) {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {rOps rOrd : ℕ}
    (opsReal : UniformOpsRealization OI (fun w => (baseRepr w).toBaseRepr) rOps)
    (F : UniformOrdFamily OI (fun w => (baseRepr w).toBaseRepr) keyOrd rOrd)
    (opsCompat : OpsMapCompatible OI keyOrd)
    (opsValid : OpsMapValid OI keyOrd (fun w => (baseRepr w).toBaseRepr))
    (smpCompat : SampMapCompatible OI SI keyOrd) :
    WordRAMBundle OI SI keyOrd where
  baseRepr := baseRepr
  rOps := rOps
  rMap := 42 + rOrd
  opsReal := opsReal
  mapReal := F.toMapOpsRealization
  ordLawful := fun k ko h => (F.lawful k ko h).toLawfulMapEq
  opsCompat := opsCompat
  opsValid := opsValid
  smpCompat := smpCompat

/-- Bundle-level upper bounds on a `WordRAMBundle`'s deterministic atomic-op time/space/per-op code
size `(tF, sF, opCap)` and persistent-map time/space/code size `(mtF, msF, mGetCap, mSetCap)`. -/
@[expose] def WordRAMBundle.Bounded {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (W : WordRAMBundle OI SI keyOrd) (tF sF : ℕ) (opCap : O.Op → ℕ)
    (mtF msF mGetCap mSetCap : ℕ) : Prop :=
  W.opsReal.timeFactor ≤ tF ∧ W.opsReal.spaceFactor ≤ sF ∧
  W.opsReal.CodeSizeBounded opCap ∧
  W.mapReal.timeFactor ≤ mtF ∧ W.mapReal.spaceFactor ≤ msF ∧
  W.mapReal.CodeSizeBounded mGetCap mSetCap

/-- Monotonicity of `WordRAMBundle.Bounded` in all time, space, and code-size caps. -/
theorem WordRAMBundle.Bounded.mono {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {W : WordRAMBundle OI SI keyOrd}
    {tF₁ sF₁ tF₂ sF₂ mtF₁ msF₁ mtF₂ msF₂ mGet₁ mSet₁ mGet₂ mSet₂ : ℕ}
    {opCap₁ opCap₂ : O.Op → ℕ}
    (h : W.Bounded tF₁ sF₁ opCap₁ mtF₁ msF₁ mGet₁ mSet₁)
    (ht : tF₁ ≤ tF₂) (hs : sF₁ ≤ sF₂) (hc : ∀ o, opCap₁ o ≤ opCap₂ o)
    (hmt : mtF₁ ≤ mtF₂) (hms : msF₁ ≤ msF₂) (hmGet : mGet₁ ≤ mGet₂) (hmSet : mSet₁ ≤ mSet₂) :
    W.Bounded tF₂ sF₂ opCap₂ mtF₂ msF₂ mGet₂ mSet₂ :=
  ⟨h.1.trans ht, h.2.1.trans hs, fun o => (h.2.2.1 o).trans (hc o),
    h.2.2.2.1.trans hmt, h.2.2.2.2.1.trans hms,
    ⟨fun cap k v ord ho => (h.2.2.2.2.2.1 cap k v ord ho).trans hmGet,
      fun cap k v ord ho => (h.2.2.2.2.2.2 cap k v ord ho).trans hmSet⟩⟩

/-- Exact `WordRAMBundle.Bounded` certificate for `WordRAMBundle.ofUniformOrdFamily`. -/
theorem WordRAMBundle.ofUniformOrdFamily_bounded {B : Type} {S : SortInterp B} {O : OpSig B}
    {X : SampSig B} {OI : OpsInterp S O} {SI : SampInterp S X}
    {baseRepr : ∀ w, TotalBaseRepr S w} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {rOps rOrd eqCap ltCap : ℕ} {opCap : O.Op → ℕ}
    (opsReal : UniformOpsRealization OI (fun w => (baseRepr w).toBaseRepr) rOps)
    (F : UniformOrdFamily OI (fun w => (baseRepr w).toBaseRepr) keyOrd rOrd)
    (opsCompat : OpsMapCompatible OI keyOrd)
    (opsValid : OpsMapValid OI keyOrd (fun w => (baseRepr w).toBaseRepr))
    (smpCompat : SampMapCompatible OI SI keyOrd)
    (hOpSz : opsReal.CodeSizeBounded opCap) (hOrdSz : F.CodeSizeBounded eqCap ltCap) :
    (WordRAMBundle.ofUniformOrdFamily OI SI baseRepr opsReal F
      opsCompat opsValid smpCompat).Bounded
      opsReal.timeFactor opsReal.spaceFactor opCap
      (F.ordTimeFactor + 15) (F.ordSpaceFactor + 2)
      (eqCap + ltCap + 37) (eqCap + ltCap + balanceCode.size + 129) :=
  ⟨le_rfl, le_rfl, hOpSz, F.toMapOpsRealization_timeFactor.le,
    F.toMapOpsRealization_spaceFactor.le, F.toMapOpsRealization_codeSizeBounded hOrdSz⟩

/-- `Prop`-level width-uniform Word-RAM realizability: existence of a `WordRAMBundle` satisfying
`WordRAMBundle.Bounded`. -/
@[expose] def WordRAMRealizable {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    (OI : OpsInterp S O) (SI : SampInterp S X)
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    (tF sF : ℕ) (opCap : O.Op → ℕ) (mtF msF mGetCap mSetCap : ℕ) : Prop :=
  ∃ W : WordRAMBundle OI SI keyOrd, W.Bounded tF sF opCap mtF msF mGetCap mSetCap

/-- Monotonicity of `WordRAMRealizable` in all time, space, and code-size caps. -/
theorem WordRAMRealizable.mono {B : Type} {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {OI : OpsInterp S O} {SI : SampInterp S X} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {tF₁ sF₁ tF₂ sF₂ mtF₁ msF₁ mtF₂ msF₂ mGet₁ mSet₁ mGet₂ mSet₂ : ℕ}
    {opCap₁ opCap₂ : O.Op → ℕ}
    (h : WordRAMRealizable OI SI keyOrd tF₁ sF₁ opCap₁ mtF₁ msF₁ mGet₁ mSet₁)
    (ht : tF₁ ≤ tF₂) (hs : sF₁ ≤ sF₂) (hc : ∀ o, opCap₁ o ≤ opCap₂ o)
    (hmt : mtF₁ ≤ mtF₂) (hms : msF₁ ≤ msF₂) (hmGet : mGet₁ ≤ mGet₂) (hmSet : mSet₁ ≤ mSet₂) :
    WordRAMRealizable OI SI keyOrd tF₂ sF₂ opCap₂ mtF₂ msF₂ mGet₂ mSet₂ :=
  let ⟨W, hW⟩ := h
  ⟨W, hW.mono ht hs hc hmt hms hmGet hmSet⟩

/-- Single-phase `CostedRed` contract pairing syntactic `MeetsContract` and `UsesKeyOrd` with
deterministic atomic-op and persistent-map `WordRAMRealizable` bounds (samplers, external oracle
marshalling, and whole-`Comp` compilation remain separate under `EffectRealize.lean` and `#2205`).
-/
structure CostedRed.MeetsWordRAMContract {B : Type} {O : OpSig B} {I : IfaceSig B}
    {qTy rTy rIn aIn aOut out : Ty B} (R : CostedRed O I qTy rTy rIn aIn aOut out)
    {S : SortInterp B} {ι : Type} {T : OracleSpec ι}
    (OI : OpsInterp S O) (II : IfaceInterp S I T)
    (uCost : ℕ) (opSz : O.Op → ℕ)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S qTy rTy ASpec κ)
    {n m : ℕ} (kind : κ → Fin n) (tKind : I.Tag → Fin m)
    (rc : ResourceContract n m) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    (tF sF : ℕ) (opCap : O.Op → ℕ) (mtF msF mGetCap mSetCap : ℕ) : Prop where
  meetsContract : R.MeetsContract OI II uCost opSz C kind tKind rc
  usesKeyOrd : R.UsesKeyOrd keyOrd
  realizable : WordRAMRealizable OI II.smp keyOrd tF sF opCap mtF msF mGetCap mSetCap

section SplitContract

variable {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂}
  {aIn₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {aOut₁ : Ty B₁} {cCastIn cCastOut : ℕ}
  {qTy rTy rIn aIn aOut out : Ty (B₁ ⊕ B₂)}
  {S₁ : SortInterp B₁} {S₂ : SortInterp B₂} {ι : Type} {T : OracleSpec ι}
  {α : Type} {ASpec : OracleSpec α} {κ : Type} {n m : ℕ}

/-- Split Word-RAM contract for heterogeneous `OpSig.sumBridge` reductions: packages ONE shared
bridge `WordRAMBundle` certifying both the global bridge bounds `(tF, sF, opCap)` via
`WordRAMBundle.Bounded` and tighter per-`.right`-op bounds
`W.opsReal.RightOpsBounded tFRight sFRight opCapRight` on that same `W.opsReal`, together with
`R.handle.UsesOnlyRightOps`. Whole-`Comp` compilation of `R.handle` remains open under `#2205`. -/
structure CostedRed.MeetsSplitWordRAMContract
    (R : CostedRed (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
      (I₁.sumCoinOnly X₂) qTy rTy rIn aIn aOut out)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
    (II : IfaceInterp (S₁.sum S₂) (I₁.sumCoinOnly X₂) T)
    (uCost : ℕ) (opSz : BridgeOp O₁.Op O₂.Op → ℕ)
    (C : GameCodec (S₁.sum S₂) qTy rTy ASpec κ)
    (kind : κ → Fin n) (tKind : I₁.Tag → Fin m)
    (rc : ResourceContract n m) (keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k))
    (tF sF : ℕ) (opCap : BridgeOp O₁.Op O₂.Op → ℕ)
    (tFRight sFRight : ℕ) (opCapRight : O₂.Op → ℕ)
    (mtF msF mGetCap mSetCap : ℕ) : Prop where
  /-- Syntactic contract for the composed bridge reduction. -/
  meetsContract :
    R.MeetsContract
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      II uCost opSz C kind tKind rc
  /-- Comparator admissibility under the lifted right-summand comparator family. -/
  usesKeyOrd : R.UsesKeyOrd (liftKeyOrdBridgeRight keyOrd₂)
  /-- Every atomic op in `R.handle` is `BridgeOp.right` (no outer or cast ops). -/
  handleOnlyRight : R.handle.UsesOnlyRightOps
  /-- Single shared bridge `WordRAMBundle` certifying both global bridge bounds and tighter
  per-`.right`-op bounds on the same `W.opsReal` and `W.baseRepr`. -/
  realizable :
    ∃ W : WordRAMBundle
        (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
        II.smp (liftKeyOrdBridgeRight keyOrd₂),
      W.Bounded tF sF opCap mtF msF mGetCap mSetCap ∧
      W.opsReal.RightOpsBounded tFRight sFRight opCapRight

/-- Forget the tighter per-`.right`-op bounds of a `CostedRed.MeetsSplitWordRAMContract` to obtain
`CostedRed.MeetsWordRAMContract`. -/
theorem CostedRed.MeetsSplitWordRAMContract.toMeetsWordRAMContract
    {R : CostedRed (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
      (I₁.sumCoinOnly X₂) qTy rTy rIn aIn aOut out}
    {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    {II : IfaceInterp (S₁.sum S₂) (I₁.sumCoinOnly X₂) T}
    {uCost : ℕ} {opSz : BridgeOp O₁.Op O₂.Op → ℕ} {C : GameCodec (S₁.sum S₂) qTy rTy ASpec κ}
    {kind : κ → Fin n} {tKind : I₁.Tag → Fin m}
    {rc : ResourceContract n m} {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    {tF sF tFRight sFRight mtF msF mGetCap mSetCap : ℕ}
    {opCap : BridgeOp O₁.Op O₂.Op → ℕ} {opCapRight : O₂.Op → ℕ}
    (h : R.MeetsSplitWordRAMContract OI₁ OI₂ fIn fOut II uCost opSz C kind tKind rc keyOrd₂
      tF sF opCap tFRight sFRight opCapRight mtF msF mGetCap mSetCap) :
    R.MeetsWordRAMContract
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      II uCost opSz C kind tKind rc (liftKeyOrdBridgeRight keyOrd₂)
      tF sF opCap mtF msF mGetCap mSetCap :=
  { meetsContract := h.meetsContract
    usesKeyOrd := h.usesKeyOrd
    realizable :=
      let ⟨W, hB, _⟩ := h.realizable
      ⟨W, hB⟩ }

end SplitContract

section PrecomposeWordRAM

variable {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
  {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂}
  {ι : Type} {T : OracleSpec ι}
  {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁} {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂}
  {cCastIn cCastOut : ℕ}
  {R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁}
  {R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂}
  {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
  {II₁ : IfaceInterp S₁ I₁ T} {SI₂ : SampInterp S₂ X₂}
  {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
  {uCost : ℕ} {opSz₁ : O₁.Op → ℕ} {opSz₂ : O₂.Op → ℕ} {szCastIn szCastOut : ℕ}
  {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S₂ qTy₂ rTy₂ ASpec κ}
  {n m : ℕ} {kind : κ → Fin n} {tKind : I₁.Tag → Fin m}
  {rcOut : ResourceContract 0 m} {rcIn : ResourceContract n 0} {rc : ResourceContract n m}
  {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
  {BRep₁ : ∀ w, TotalBaseRepr S₁ w} {BRep₂ : ∀ w, TotalBaseRepr S₂ w}
  {r₁ r₂ rIn rOut rOrd capIn capOut eqCap ltCap : ℕ}
  {cap₁ : O₁.Op → ℕ} {cap₂ : O₂.Op → ℕ}

/-- Shared-bundle split Word-RAM contract composition for `CostedRed.precomposeSum`: assuming
map-free atomic ops, samplers, and boundary cast types together with a map-free outer reduction
`R_out`, produces ONE bridge `WordRAMBundle` certifying global bridge bounds
`(max (max ops₁.timeFactor ops₂.timeFactor) (max cIn.timeFactor cOut.timeFactor) + 5, ...)` and
tighter per-`.right`-op bounds `(ops₂.timeFactor + 5, ops₂.spaceFactor, fun o => cap₂ o + 5)` on
that same bridge realization alongside `R.handle.UsesOnlyRightOps`. Callers needing only
`CostedRed.MeetsWordRAMContract` project via `.toMeetsWordRAMContract`. -/
theorem CostedRed.precomposeSum_meetsSplitWordRAMContract
    (hfIn : ∀ W x, aIn₁.Fits S₁ W x → rIn₂.Fits S₂ W (fIn x))
    (hfOut : ∀ W x, out₂.Fits S₂ W x → aOut₁.Fits S₁ W (fOut x))
    (hOut : R_out.MeetsContract OI₁ II₁ uCost opSz₁ (GameCodec.probComp S₁) Empty.elim tKind rcOut)
    (hOutKey : R_out.UsesKeyOrd (fun _ => none))
    (hIn : R_in.MeetsContract OI₂ (IfaceInterp.coinOnly SI₂) uCost opSz₂ C kind Empty.elim rcIn)
    (hInKey : R_in.UsesKeyOrd keyOrd₂)
    (hSize : rcOut.descSizeCap + rcIn.descSizeCap +
      CostedRed.precomposeSumSizeOverhead szCastIn szCastOut ≤ rc.descSizeCap)
    (hStep : ∀ qKind qCoins,
      rcOut.stepBudget Fin.elim0 0 + rcIn.stepBudget qKind qCoins +
        CostedRed.precomposeSumInitFinishOverhead cCastIn cCastOut +
        ∑ i : Fin n, qKind i * CostedRed.precomposeHandleOverhead ≤ rc.stepBudget qKind qCoins)
    (hQuery : ∀ j qKind, rcOut.queryOutMap j Fin.elim0 ≤ rc.queryOutMap j qKind)
    (hOps1MF : ∀ o, (O₁.dom o).mapFree = true ∧ (O₁.cod o).mapFree = true)
    (hOps2MF : ∀ o, (O₂.dom o).mapFree = true ∧ (O₂.cod o).mapFree = true)
    (hSmp1MF : ∀ s, (I₁.smp.sDom s).mapFree = true ∧ (I₁.smp.sTy s).mapFree = true)
    (hSmp2MF : ∀ s, (X₂.sDom s).mapFree = true ∧ (X₂.sTy s).mapFree = true)
    (hAIn1MF : aIn₁.mapFree = true) (hRIn2MF : rIn₂.mapFree = true)
    (hOut2MF : out₂.mapFree = true) (hAOut1MF : aOut₁.mapFree = true)
    (ops₁ : UniformOpsRealization OI₁ (fun w => (BRep₁ w).toBaseRepr) r₁)
    (ops₂ : UniformOpsRealization OI₂ (fun w => (BRep₂ w).toBaseRepr) r₂)
    (cIn : UniformOpsRealization (OpsInterp.bridgeCastIn (cCastIn := cCastIn) fIn)
      (fun w => (BRep₁ w).toBaseRepr.sum (BRep₂ w).toBaseRepr) rIn)
    (cOut : UniformOpsRealization (OpsInterp.bridgeCastOut (cCastOut := cCastOut) fOut)
      (fun w => (BRep₁ w).toBaseRepr.sum (BRep₂ w).toBaseRepr) rOut)
    (ordFam : UniformOrdFamily OI₂ (fun w => (BRep₂ w).toBaseRepr) keyOrd₂ rOrd)
    (hCode₁ : ops₁.CodeSizeBounded cap₁) (hCode₂ : ops₂.CodeSizeBounded cap₂)
    (hCodeIn : (cIn.code ()).size ≤ capIn) (hCodeOut : (cOut.code ()).size ≤ capOut)
    (hOrdSz : ordFam.CodeSizeBounded eqCap ltCap) :
    (R_out.precomposeSum R_in cCastIn cCastOut).MeetsSplitWordRAMContract
      OI₁ OI₂ fIn fOut (II₁.sumCoinOnly SI₂) uCost
      (BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut)
      (C.mapBase (SortEmbed.inr S₁ S₂)) kind tKind rc keyOrd₂
      (max (max ops₁.timeFactor ops₂.timeFactor) (max cIn.timeFactor cOut.timeFactor) + 5)
      (max (max ops₁.spaceFactor ops₂.spaceFactor) (max cIn.spaceFactor cOut.spaceFactor))
      (BridgeOp.opSize (fun o => cap₁ o + 5) (fun o => cap₂ o + 5) (capIn + 5) (capOut + 5))
      (ops₂.timeFactor + 5) ops₂.spaceFactor (fun o => cap₂ o + 5)
      (ordFam.ordTimeFactor + 15) (ordFam.ordSpaceFactor + 2)
      (eqCap + ltCap + 37) (eqCap + ltCap + balanceCode.size + 129) := by
  have hOpsMF : ∀ o : BridgeOp O₁.Op O₂.Op,
      ((OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut).dom o).mapFree = true ∧
      ((OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut).cod o).mapFree = true
    | .left o => by simpa [OpSig.sumBridge] using hOps1MF o
    | .right o => by simpa [OpSig.sumBridge] using hOps2MF o
    | .castIn => by simp [OpSig.sumBridge, hAIn1MF, hRIn2MF]
    | .castOut => by simp [OpSig.sumBridge, hOut2MF, hAOut1MF]
  have hSmpMF : ∀ s : (I₁.sumCoinOnly X₂).smp.Samp,
      ((I₁.sumCoinOnly X₂).smp.sDom s).mapFree = true ∧
      ((I₁.sumCoinOnly X₂).smp.sTy s).mapFree = true
    | .inl s => by simpa [IfaceSig.sumCoinOnly, SampSig.sumHetero] using hSmp1MF s
    | .inr s => by simpa [IfaceSig.sumCoinOnly, SampSig.sumHetero] using hSmp2MF s
  let ordB := ordFam.liftBridgeRight (cCastIn := cCastIn) (cCastOut := cCastOut)
    OI₁ fIn fOut (fun w => (BRep₁ w).toBaseRepr)
  let opsB := UniformOpsRealization.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
    ops₁ ops₂ cIn cOut
  let W := WordRAMBundle.ofUniformOrdFamily
    (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
    (II₁.sumCoinOnly SI₂).smp (fun w => (BRep₁ w).sum (BRep₂ w)) opsB ordB
    (OpsMapCompatible.of_mapFree _ _ hOpsMF)
    (OpsMapValid.of_mapFree _ _ _ fun o => (hOpsMF o).2)
    (SampMapCompatible.of_mapFree _ _ _ hSmpMF)
  have hWB := (WordRAMBundle.ofUniformOrdFamily_bounded (SI := (II₁.sumCoinOnly SI₂).smp)
    (baseRepr := fun w => (BRep₁ w).sum (BRep₂ w)) opsB ordB
    (OpsMapCompatible.of_mapFree _ _ hOpsMF)
    (OpsMapValid.of_mapFree _ _ _ fun o => (hOpsMF o).2)
    (SampMapCompatible.of_mapFree _ _ _ hSmpMF)
    (UniformOpsRealization.code_size_sumBridge_le ops₁ ops₂ cIn cOut hCode₁ hCode₂ hCodeIn hCodeOut)
    (ordFam.liftBridgeRight_codeSizeBounded OI₁ fIn fOut _ hOrdSz)).mono
    (UniformOpsRealization.sumBridge_timeFactor (cCastIn := cCastIn) (cCastOut := cCastOut)
      ops₁ ops₂ cIn cOut).le
    (UniformOpsRealization.sumBridge_spaceFactor (cCastIn := cCastIn) (cCastOut := cCastOut)
      ops₁ ops₂ cIn cOut).le
    (fun _ => le_rfl)
    (Nat.add_le_add_right (ordFam.liftBridgeRight_ordTimeFactor OI₁ fIn fOut _).le 15)
    (Nat.add_le_add_right (ordFam.liftBridgeRight_ordSpaceFactor OI₁ fIn fOut _).le 2)
    le_rfl le_rfl
  exact
    { meetsContract := CostedRed.precomposeSum_meetsContract hfIn hfOut hOut hIn hSize hStep hQuery
      usesKeyOrd := CostedRed.precomposeSum_usesKeyOrd hOutKey hInKey
      handleOnlyRight := CostedRed.precomposeSum_handle_usesOnlyRightOps R_out R_in
      realizable :=
        ⟨W, hWB, UniformOpsRealization.sumBridge_rightOpsBounded ops₁ ops₂ cIn cOut hCode₂⟩ }

end PrecomposeWordRAM

end WordRAMContracts

/-! ## 5. Non-Degenerate Concrete `w = 64` Non-Vacuity Witnesses -/

section Witness

private abbrev witnessSort₁ : SortInterp Unit where
  den _ := ℕ
  words _ n := RAM.bitLength n
  heapWords _ _ := 1

private abbrev witnessSort₂ : SortInterp Bool where
  den
    | false => ℕ
    | true => Bool
  words
    | false, n => RAM.bitLength n
    | true, _ => 1
  heapWords _ _ := 1

private noncomputable def witnessTotalBRep₁ (w : ℕ) : TotalBaseRepr witnessSort₁ w where
  Rep _ _ _ n ptr := ptr = n ∧ Fits w n
  fits h := h.1 ▸ h.2
  frame _ h := h
  unique h₁ h₂ := h₁.1.symm.trans h₂.1
  words_pos _ _ := Nat.succ_le_succ (Nat.zero_le _)
  exists_rep := fun _ n hn {_ _} hmem _ _ =>
    ⟨_, _, n, PrefixFrame.refl le_rfl, Nat.le_add_right _ _, hmem, rfl, fits_of_bitLength_le hn⟩

private noncomputable def witnessTotalBRep₂ (w : ℕ) : TotalBaseRepr witnessSort₂ w where
  Rep
    | false, _, _, n, ptr => ptr = n ∧ Fits w n
    | true, _, _, b, ptr => ptr = (if b then 1 else 0) ∧ Fits w ptr
  fits := fun {b} => by
    cases b with
    | false => exact fun h => h.1 ▸ h.2
    | true => exact fun h => h.2
  frame := fun {b} => by cases b with | false => exact fun _ h => h | true => exact fun _ h => h
  unique := fun {b} => by
    cases b with
    | false => exact fun h₁ h₂ => h₁.1.symm.trans h₂.1
    | true =>
        intro _ _ x₁ x₂ _ h₁ h₂
        cases x₁ <;> cases x₂ <;> simp_all
  words_pos
    | false, _ => Nat.succ_le_succ (Nat.zero_le _)
    | true, _ => le_rfl
  exists_rep := fun b => match b with
    | false => fun n hn {_ _} hmem _ _ =>
        ⟨_, _, n, PrefixFrame.refl le_rfl, Nat.le_add_right _ _, hmem, rfl,
          fits_of_bitLength_le hn⟩
    | true => fun b hb {_ _} hmem _ _ =>
        ⟨_, _, if b then 1 else 0, PrefixFrame.refl le_rfl, Nat.le_add_right _ _, hmem, rfl, by
          cases b
          · exact fits_zero w
          · exact fits_of_bitLength_le hb⟩

private theorem witness_fits64 {n : ℕ} (hn : n < 64) : Fits 64 n :=
  lt_trans hn (by decide)

private abbrev witnessOp₁ : OpSig Unit where
  Op := Unit
  dom _ := .base ()
  cod _ := .base ()
  cost _ := 200
  widthDelta _ := 0
  widthDelta_le_cost _ := Nat.zero_le _

private abbrev witnessOp₂ : OpSig Bool where
  Op := Unit
  dom _ := .nat
  cod _ := .nat
  cost _ := 1
  widthDelta _ := 0
  widthDelta_le_cost _ := Nat.zero_le _

private noncomputable abbrev witnessOI₁ : OpsInterp witnessSort₁ witnessOp₁ := ⟨fun _ n => n - 1⟩
private noncomputable abbrev witnessOI₂ : OpsInterp witnessSort₂ witnessOp₂ := ⟨fun _ n => n - 1⟩
private noncomputable abbrev witnessFIn :
    (Ty.base ()).denote witnessSort₁ → (Ty.base false).denote witnessSort₂ := fun n => n / 2
private noncomputable abbrev witnessFOut :
    (Ty.base true).denote witnessSort₂ → Ty.bool.denote witnessSort₁ := Bool.not

/-- Helper building a 3-register aliasing (`resReg = argReg = 0`) single-instruction
`UniformOpsRealization`, exercising `normalize` on non-canonical aliasing registers. -/
private noncomputable def witnessUnaryReal {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w} (tF : ℕ) (htF : 1 ≤ tF)
    (op : O.Op → Op .standard 3) (hNoW : ∀ o, ¬(op o).ReadsWidth)
    (hExec : ∀ (w : ℕ) (o : O.Op) (x : Data 3) (a : (O.dom o).denote S) (W : ℕ),
      x.Bounded w → 1 ≤ x.regs 1 → x.regs 2 = 1 → (O.dom o).Fits S W a → W + O.widthDelta o ≤ w →
      ValRep (BRep w) (x.regs 1) x.mem (O.dom o) a (x.regs 0) →
      ∃ y, ExecWithin w (.op (op o)) x y 1 ∧ y.regs 1 = x.regs 1 ∧ y.mem = x.mem ∧
        ValRep (BRep w) (x.regs 1) x.mem (O.cod o) (OI.eval o a) (y.regs 0)) :
    UniformOpsRealization OI BRep 3 where
  argReg := 0
  resReg := 0
  hpReg := 1
  oneReg := 2
  inputRegs_nodup := by decide
  timeFactor := tF
  spaceFactor := 0
  code o := .op (op o)
  isRandFree _ := trivial
  not_readsWidth o := hNoW o
  exec w o x a W hbdd hpos hone haFits hW haRep _ := by
    obtain ⟨y, hy, hhp, hmem, hres⟩ := hExec w o x a W hbdd hpos hone haFits hW haRep
    exact ⟨y, hy.mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))),
      hhp ▸ hmem ▸ PrefixFrame.refl le_rfl, hhp ▸ Nat.le_add_right _ _, hhp ▸ hmem ▸ hres⟩

/-- Non-identity, heap-allocating (`spaceFactor = 1`, 3-instruction) outer atomic-op realization on
aliasing registers (`argReg = resReg = 0`), storing one scratch word at `hp`, advancing `hp` by `1`,
and computing `n ↦ n - 1`. -/
private noncomputable def witnessOpsReal₁ :
    UniformOpsRealization witnessOI₁ (fun w => (witnessTotalBRep₁ w).toBaseRepr) 3 where
  argReg := 0
  resReg := 0
  hpReg := 1
  oneReg := 2
  inputRegs_nodup := by decide
  timeFactor := 10
  spaceFactor := 1
  code _ :=
    .seq (.op (.store 1 0)) <|
    .seq (.op (.bin .add 1 1 2)) <|
         (.op (.bin .sub 0 0 2))
  isRandFree _ := ⟨trivial, trivial, trivial⟩
  not_readsWidth _ := by simp [Code.ReadsWidth, Op.ReadsWidth, Op.bin]
  exec w _ x n _ hbdd _ hone _ _ haRep hSpace := by
    have hAdd : Fits w (BinOp.add.eval (x.regs 1) (x.regs 2)) := by
      dsimp only [BinOp.eval]
      rw [hone]
      exact lt_of_le_of_lt (by omega : x.regs 1 + 1 ≤ x.regs 1 + 1 * (200 + 1)) hSpace
    have hSub : Fits w (BinOp.sub.eval (x.regs 0) (x.regs 2)) :=
      lt_of_le_of_lt (Nat.sub_le _ _) (hbdd.1 0)
    dsimp only [witnessOp₁]
    wram_exec
    refine ⟨⟨le_rfl, ?_, fun a ha => ?_⟩, ?_, ?_⟩
    · simp [hone]
    · simp [Data.write, Function.update, Nat.ne_of_lt ha]
    · wram_simp
      omega
    · rcases haRep with ⟨hptr, hfit⟩
      exact ⟨by simp [hptr, hone], lt_of_le_of_lt (Nat.sub_le n 1) hfit⟩

private noncomputable def witnessOpsReal₂ :
    UniformOpsRealization witnessOI₂ (fun w => (witnessTotalBRep₂ w).toBaseRepr) 3 :=
  witnessUnaryReal 2 (by decide) (fun _ => .bin .sub 0 0 2)
    (fun _ => by simp [Op.ReadsWidth, Op.bin])
    fun w _ x n _ hbdd _ hone _ _ haRep => by
      have hSub : Fits w (BinOp.sub.eval (x.regs 0) (x.regs 2)) :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hbdd.1 0)
      refine ⟨x.set 0 (BinOp.sub.eval (x.regs 0) (x.regs 2)), ExecWithin.bin hSub,
        by simp [Data.set], rfl, ?_⟩
      rcases haRep with ⟨hptr, hfit⟩
      exact ⟨by simp [Data.set, BinOp.eval, hptr, hone], lt_of_le_of_lt (Nat.sub_le n 1) hfit⟩

private noncomputable def witnessCastInReal :
    UniformOpsRealization (OpsInterp.bridgeCastIn (cCastIn := 2) witnessFIn)
      (fun w => (witnessTotalBRep₁ w).toBaseRepr.sum (witnessTotalBRep₂ w).toBaseRepr) 3 :=
  witnessUnaryReal 1 (by decide) (fun _ => .bin .shiftRight 0 0 2)
    (fun _ => by simp [Op.ReadsWidth, Op.bin])
    fun w o x n _ _ _ hone _ _ haRep => by
      cases o
      change ℕ at n
      dsimp only [OpSig.bridgeCastIn, OpSig.single, Ty.mapBase, ValRep, BaseRepr.sum,
        witnessTotalBRep₁] at haRep
      rcases haRep with ⟨hptr, hfit⟩
      have hShr : BinOp.shiftRight.eval (x.regs 0) (x.regs 2) = n / 2 := by
        simp [BinOp.eval, hptr, hone, Nat.shiftRight_eq_div_pow]
      have hFit' : Fits w (BinOp.shiftRight.eval (x.regs 0) (x.regs 2)) :=
        hShr ▸ lt_of_le_of_lt (Nat.div_le_self n 2) hfit
      exact ⟨x.set 0 (BinOp.shiftRight.eval (x.regs 0) (x.regs 2)), ExecWithin.bin hFit',
        by simp [Data.set], rfl, by
          dsimp only [OpSig.bridgeCastIn, OpSig.single, OpsInterp.bridgeCastIn, OpsInterp.single,
            Ty.mapBase, ValRep, BaseRepr.sum, witnessTotalBRep₂, SortEmbed.toVal, SortEmbed.ofVal,
            SortEmbed.inl, SortEmbed.inr, witnessFIn]
          exact ⟨by simp only [Data.set]; exact hShr, hShr ▸ hFit'⟩⟩

private noncomputable def witnessCastOutReal :
    UniformOpsRealization (OpsInterp.bridgeCastOut (cCastOut := 3) witnessFOut)
      (fun w => (witnessTotalBRep₁ w).toBaseRepr.sum (witnessTotalBRep₂ w).toBaseRepr) 3 :=
  witnessUnaryReal 1 (by decide) (fun _ => .bin .sub 0 2 0)
    (fun _ => by simp [Op.ReadsWidth, Op.bin])
    fun w o x b _ hbdd _ hone _ _ haRep => by
      cases o
      change Bool at b
      have hSub : Fits w (BinOp.sub.eval (x.regs 2) (x.regs 0)) :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hbdd.1 2)
      refine ⟨x.set 0 (BinOp.sub.eval (x.regs 2) (x.regs 0)), ExecWithin.bin hSub,
        by simp [Data.set], rfl, ?_⟩
      dsimp only [OpSig.bridgeCastOut, OpSig.single, Ty.mapBase, ValRep, BaseRepr.sum,
        witnessTotalBRep₂] at haRep ⊢
      rcases haRep with ⟨hptr, _⟩
      cases b <;> simp [Data.set, OpsInterp.bridgeCastOut, OpsInterp.single, SortEmbed.toVal,
        SortEmbed.ofVal, SortEmbed.inr, witnessFOut, hptr, hone] <;> rfl

private abbrev witnessNatCodec :
    GameCodec witnessSort₂ .nat .nat (probOracleSpec fun _ : ℕ => ℕ) ℕ :=
  GameCodec.ofUnifPlus witnessSort₂ .nat .nat (fun _ : ℕ => ℕ) id (fun _ r => r) 1

private abbrev witnessROut :
    CostedRed witnessOp₁ (IfaceSig.coinOnly (SampSig.empty Unit)) .unit .unit
      (.base ()) (.base ()) .bool .bool where
  σ := .base ()
  init := .ret (.pair (.op () .v0) .v0)
  handle := .ret (.pair .unit .v0)
  finish := .ret .v1

private abbrev witnessRInMap :
    CostedRed witnessOp₂ (IfaceSig.coinOnly (SampSig.empty Bool)) .nat .nat
      (.base false) (.base false) (.base true) (.base true) where
  σ := .map 16 .nat .nat
  init := .ret (.pair .v0 .mEmpty)
  handle := .ret (.pair .v1 (.mSet (MapKeyOrd.nat witnessOp₂).eqE
    (MapKeyOrd.nat witnessOp₂).ltE .v0 .v1 (.op () .v1)))
  finish := .ret .v1

/-- Non-degenerate split-contract witness over inhabited distinct base sorts `Unit` and `Bool` with
non-identity casts (`n ↦ n / 2` at cost `2`, `b ↦ !b` at cost `3`), aliasing `resReg = argReg`
realizations, non-identity heap-allocating outer op (`cost = 200 > 64`, `widthDelta = 0`,
`timeFactor = 10`, `spaceFactor = 1`, `code.size = 3`), light inner op (`cost = 1`,
`timeFactor = 2`, `spaceFactor = 0`, `code.size = 1`), and map-using inner reduction whose handler
reaches `.op (.right ())` (applying the inner op to the query and inserting into the `cap = 16` map
where `mapSetOverhead 16 3 3 = 309 > 64`), certifying `CostedRed.MeetsSplitWordRAMContract` with
shared-bundle `tFRight = 7 < 15 = tF`, `sFRight = 0 < 1 = sF`, and
`opCapRight () = 6 < 8 = opCap (.left ())`. -/
private example :
    let SI₁ : SampInterp witnessSort₁ (SampSig.empty Unit) := ⟨fun s => s.elim⟩
    let SI₂ : SampInterp witnessSort₂ (SampSig.empty Bool) := ⟨fun s => s.elim⟩
    let rc : ResourceContract 1 0 :=
      ⟨256, fun qK qC => 512 + qC + qK 0 * 1024, fun j => j.elim0⟩
    let opSzB := BridgeOp.opSize (Op₁ := Unit) (Op₂ := Unit) (fun _ => 1) (fun _ => 1) 1 1
    (witnessROut.precomposeSum witnessRInMap 2 3).MeetsSplitWordRAMContract
      witnessOI₁ witnessOI₂ witnessFIn witnessFOut ((IfaceInterp.coinOnly SI₁).sumCoinOnly SI₂) 1
      opSzB (witnessNatCodec.mapBase (SortEmbed.inr witnessSort₁ witnessSort₂)) (fun _ => 0)
      Empty.elim rc (natKeyOrd witnessOp₂) 15 1
      (BridgeOp.opSize (fun _ => 8) (fun _ => 6) 6 6) 7 0 (fun _ => 6) 16 2 45
      (4 + 4 + balanceCode.size + 129) ∧
    64 < witnessOp₁.cost () ∧
    64 < mapSetOverhead 16 (MapKeyOrd.nat witnessOp₂).eqE.cost
      (MapKeyOrd.nat witnessOp₂).ltE.cost := by
  intro SI₁ SI₂ rc opSzB
  let rcOut : ResourceContract 0 0 := ⟨64, fun _ qC => 256 + qC, fun j => j.elim0⟩
  let rcIn : ResourceContract 1 0 := ⟨64, fun qK qC => 64 + qC + qK 0 * 960, fun j => j.elim0⟩
  have hOut : witnessROut.MeetsContract witnessOI₁ (IfaceInterp.coinOnly SI₁) 1 (fun _ => 1)
      (GameCodec.probComp witnessSort₁) Empty.elim Empty.elim rcOut :=
    { isStatic := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
      size_le := by decide
      opsSizeHonest := fun _ x _ hx => (RAM.bitLength_mono (Nat.sub_le x 1)).trans hx
      ifaceSizeHonest := ⟨fun s => s.elim, fun g => g.elim⟩
      stepBudget := ⟨Fin.elim0, fun _ _ k => k.elim, fun _ qC => by
        simp only [witnessROut, rcOut, CostedRed.totalCostByKind, GameCodec.probComp,
          Finset.univ_eq_empty, Finset.sum_empty, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
          witnessOp₁]
        omega⟩
      queryBudget := fun j => j.elim0 }
  have hIn : witnessRInMap.MeetsContract witnessOI₂ (IfaceInterp.coinOnly SI₂) 1 (fun _ => 1)
      witnessNatCodec (fun _ => 0) Empty.elim rcIn :=
    { isStatic := ⟨⟨trivial, trivial⟩,
        ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩⟩, trivial⟩
      size_le := by decide
      opsSizeHonest := fun _ x _ hx => (RAM.bitLength_mono (Nat.sub_le x 1)).trans hx
      ifaceSizeHonest := ⟨fun s => s.elim, fun g => g.elim⟩
      stepBudget := ⟨fun _ => 950, fun _ _ _ _ _ _ => by
          simp only [witnessRInMap, Comp.costAt, Expr.costAt, Expr.cost, Expr.v0, Expr.v1,
            MapKeyOrd.nat, witnessOp₂, mapSetOverhead, show RAM.bitLength 16 = 5 by decide]
          decide,
        fun qK qC => by
          simp only [witnessRInMap, witnessNatCodec, rcIn, CostedRed.totalCostByKind,
            GameCodec.ofUnifPlus, Fin.sum_univ_one, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
            witnessOp₂]
          omega⟩
      queryBudget := fun j => j.elim0 }
  have hSplit := CostedRed.precomposeSum_meetsSplitWordRAMContract
    (OI₁ := witnessOI₁) (OI₂ := witnessOI₂) (II₁ := IfaceInterp.coinOnly SI₁) (SI₂ := SI₂)
    (fIn := witnessFIn) (fOut := witnessFOut) (cCastIn := 2) (cCastOut := 3)
    (szCastIn := 1) (szCastOut := 1) (rc := rc)
    (fun _ x hx => (RAM.bitLength_mono (Nat.div_le_self x 2)).trans hx) (fun _ _ _ => trivial)
    hOut ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
    hIn ⟨⟨trivial, ⟨rfl, rfl, rfl⟩⟩,
      ⟨trivial, ⟨⟨MapKeyOrd.nat witnessOp₂, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial, trivial⟩⟩,
      trivial⟩
    (by decide)
    (fun qK qC => by
      simp only [rcOut, rcIn, rc, CostedRed.precomposeSumInitFinishOverhead,
        CostedRed.precomposeInitFinishOverhead, CostedRed.precomposeHandleOverhead,
        Fin.sum_univ_one]
      omega)
    (fun j => j.elim0) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun s => s.elim)
    (fun s => s.elim) rfl rfl rfl rfl
    witnessOpsReal₁ witnessOpsReal₂ witnessCastInReal witnessCastOutReal
    (UniformOrdFamily.nat witnessOI₂ _)
    (cap₁ := fun _ => 3) (fun () => by decide) (fun _ => le_rfl) le_rfl le_rfl
    (UniformOrdFamily.nat_codeSizeBounded _ _)
  exact ⟨by simpa [witnessOpsReal₁, witnessOpsReal₂, witnessCastInReal, witnessCastOutReal,
      witnessUnaryReal] using hSplit, by decide, by decide⟩

/-- Concrete `w = 64, W = 8` execution witness on the composed bridge realization, running
non-identity heap-allocating `.left ()` (`5 ↦ 4`, `cost = 200 > 64`, `sF = 1`), non-identity
`.right ()` (`5 ↦ 4`, `hp = 1`) at the tight `RightOpsBounded` budget `7 * 2 = 14 < 15 * 2 = 30`
and `sFRight = 0 < 1 = sF`, `.castIn` (`6 ↦ 3`), and `.castOut` (`false ↦ true`). -/
private example :
    let opsB := UniformOpsRealization.sumBridge (cCastIn := 2) (cCastOut := 3)
      witnessOpsReal₁ witnessOpsReal₂ witnessCastInReal witnessCastOutReal
    let x0 (v : ℕ) : Data 7 := Data.mk (fun i : Fin 7 =>
      if i = 0 then v else if i = 2 then 1 else if i = 3 then 1 else 0) (fun _ => 0)
    (∃ y, ExecWithin 64 (opsB.code (.left ())) (x0 5) y (15 * 201) ∧
      y.regs 1 = 4 ∧ y.regs 2 ≤ 202) ∧
    (∃ y, ExecWithin 64 (opsB.code (.right ())) (x0 5) y (7 * 2) ∧
      y.regs 1 = 4 ∧ y.regs 2 = 1) ∧
    (∃ y, ExecWithin 64 (opsB.code .castIn) (x0 6) y (15 * 3) ∧ y.regs 1 = 3) ∧
    (∃ y, ExecWithin 64 (opsB.code .castOut) (x0 0) y (15 * 4) ∧ y.regs 1 = 1) := by
  intro opsB x0
  have hx0Bdd : ∀ v < 64, (x0 v).Bounded 64 := fun v hv =>
    ⟨fun i => by
        dsimp only [x0]
        split_ifs <;> exact witness_fits64 (by omega),
      fun _ => fits_zero 64⟩
  have hRight := UniformOpsRealization.sumBridge_rightOpsBounded
    (cCastIn := 2) (cCastOut := 3) witnessOpsReal₁ witnessOpsReal₂ witnessCastInReal
    witnessCastOutReal (fun _ => le_rfl)
  obtain ⟨yL, hyL, _, hspL, hresL⟩ := opsB.exec 64 (.left ()) (x0 5) (5 : ℕ) 8
    (hx0Bdd 5 (by decide))
    (by decide) (by decide)
    (by
      simp only [OpSig.sumBridge, Ty.mapBase, Ty.Fits, SortInterp.sum]
      decide)
    (by decide)
    (by
      dsimp only [witnessTotalBRep₁, BaseRepr.sum, ValRep]
      exact ⟨rfl, witness_fits64 (by decide)⟩)
    (lt_trans (show 1 + 1 * 201 < 256 by decide) (by decide))
  obtain ⟨yR, hyR, hextR, hspR, hresR⟩ := hRight.exec_right 64 () (x0 5) (5 : ℕ) 8
    (hx0Bdd 5 (by decide)) (by decide) (by decide)
    (by
      simp only [Ty.mapBase, Ty.Fits, SortInterp.sum]
      decide)
    (by decide)
    (by
      dsimp only [ValRep]
      exact ⟨rfl, witness_fits64 (by decide)⟩)
    (witness_fits64 (by decide))
  obtain ⟨yIn, hyIn, _, _, hresIn⟩ := opsB.exec 64 .castIn (x0 6) (6 : ℕ) 8 (hx0Bdd 6 (by decide))
    (by decide) (by decide)
    (by
      simp only [OpSig.sumBridge, Ty.mapBase, Ty.Fits, SortInterp.sum]
      decide)
    (by decide)
    (by
      dsimp only [witnessTotalBRep₁, BaseRepr.sum, ValRep]
      exact ⟨rfl, witness_fits64 (by decide)⟩)
    (lt_trans (show 1 + 1 * 3 < 64 by decide) (by decide))
  obtain ⟨yOut, hyOut, _, _, hresOut⟩ := opsB.exec 64 .castOut (x0 0) false 8
    (hx0Bdd 0 (by decide)) (by decide) (by decide)
    (by
      simp only [OpSig.sumBridge, Ty.mapBase, Ty.Fits, SortInterp.sum]
      decide)
    (by decide)
    (by
      dsimp only [witnessTotalBRep₂, BaseRepr.sum, ValRep]
      exact ⟨rfl, witness_fits64 (by decide)⟩)
    (lt_trans (show 1 + 1 * 4 < 64 by decide) (by decide))
  dsimp only [witnessTotalBRep₁, witnessTotalBRep₂, BaseRepr.sum, ValRep] at hresL hresR
  dsimp only [witnessTotalBRep₁, witnessTotalBRep₂, BaseRepr.sum, ValRep] at hresIn hresOut
  exact ⟨⟨yL, hyL, hresL.1, hspL⟩, ⟨yR, hyR, hresR.1, le_antisymm hspR hextR.2.1⟩,
    ⟨yIn, hyIn, hresIn.1⟩, ⟨yOut, hyOut, hresOut⟩⟩

private noncomputable abbrev witnessBridgeMapReal :=
  ((UniformOrdFamily.nat witnessOI₂ (fun w => (witnessTotalBRep₂ w).toBaseRepr)).liftBridgeRight
    (cCastIn := 2) (cCastOut := 3) witnessOI₁ witnessFIn witnessFOut
    (fun w => (witnessTotalBRep₁ w).toBaseRepr)).toMapOpsRealization

private theorem witness_avl_step
    (x : Data 47) (l : List (ℕ × ℕ)) (key val : ℕ)
    (hBdd : x.Bounded 64) (hpos : 1 ≤ x.regs witnessBridgeMapReal.hpReg)
    (hHpBound : x.regs witnessBridgeMapReal.hpReg ≤ 1000)
    (hZero : x.regs witnessBridgeMapReal.zeroReg = 0)
    (hOne : x.regs witnessBridgeMapReal.oneReg = 1)
    (hKey : x.regs witnessBridgeMapReal.keyReg = key)
    (hVal : x.regs witnessBridgeMapReal.valReg = val)
    (hKeySmall : key < 64) (hValSmall : val < 64)
    (hwf : WellFormedVal (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3)
      witnessOI₁ witnessOI₂ witnessFIn witnessFOut) (liftKeyOrdBridgeRight (natKeyOrd witnessOp₂))
      (.map 16 .nat .nat) l)
    (hfit : (Ty.map 16 .nat .nat).Fits (witnessSort₁.sum witnessSort₂) 8 l)
    (hrep : ValRep ((witnessTotalBRep₁ 64).sum (witnessTotalBRep₂ 64)).toBaseRepr
      (x.regs witnessBridgeMapReal.hpReg) x.mem (.map 16 .nat .nat) l
      (x.regs witnessBridgeMapReal.mapReg))
    (hval : ValMapValid (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3)
      witnessOI₁ witnessOI₂ witnessFIn witnessFOut) (liftKeyOrdBridgeRight (natKeyOrd witnessOp₂))
      ((witnessTotalBRep₁ 64).sum (witnessTotalBRep₂ 64)).toBaseRepr
      (x.regs witnessBridgeMapReal.hpReg) x.mem (.map 16 .nat .nat) l
      (x.regs witnessBridgeMapReal.mapReg)) :
    let h := liftKeyOrdBridgeRight_mapBase (O₁ := witnessOp₁) (aIn₁ := .base ())
      (rIn₂ := .base false) (out₂ := .base true) (aOut₁ := .bool) (cCastIn := 2) (cCastOut := 3)
      (natKeyOrd witnessOp₂) (k := .nat) rfl
    ∃ y res,
      ExecWithin 64 (witnessBridgeMapReal.setCode 16 .nat .nat _ h) x y
        (16 * mapSetOverhead 16 (MapKeyOrd.nat witnessOp₂).eqE.cost
          (MapKeyOrd.nat witnessOp₂).ltE.cost) ∧
      1 ≤ y.regs witnessBridgeMapReal.hpReg ∧
      y.regs witnessBridgeMapReal.hpReg ≤ x.regs witnessBridgeMapReal.hpReg + 2 * 309 ∧
      WellFormedVal (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3)
        witnessOI₁ witnessOI₂ witnessFIn witnessFOut)
        (liftKeyOrdBridgeRight (natKeyOrd witnessOp₂)) (.map 16 .nat .nat) res ∧
      SemEquiv (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3)
        witnessOI₁ witnessOI₂ witnessFIn witnessFOut)
        (liftKeyOrdBridgeRight (natKeyOrd witnessOp₂)) (.map 16 .nat .nat) res
        (mSetVal (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3)
          witnessOI₁ witnessOI₂ witnessFIn witnessFOut) 16
          ((MapKeyOrd.nat witnessOp₂).eqE.mapBase
            (HeteroOpHom.bridgeRight witnessOp₁ witnessOp₂ (.base ()) (.base false) (.base true)
              .bool 2 3)) l key val) ∧
      (Ty.map 16 .nat .nat).Fits (witnessSort₁.sum witnessSort₂) 8 res ∧
      ValRep ((witnessTotalBRep₁ 64).sum (witnessTotalBRep₂ 64)).toBaseRepr
        (y.regs witnessBridgeMapReal.hpReg) y.mem (.map 16 .nat .nat) res
        (y.regs witnessBridgeMapReal.resReg) ∧
      ValMapValid (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3)
        witnessOI₁ witnessOI₂ witnessFIn witnessFOut)
        (liftKeyOrdBridgeRight (natKeyOrd witnessOp₂))
        ((witnessTotalBRep₁ 64).sum (witnessTotalBRep₂ 64)).toBaseRepr
        (y.regs witnessBridgeMapReal.hpReg) y.mem (.map 16 .nat .nat) res
        (y.regs witnessBridgeMapReal.resReg) := by
  intro h
  let eqB : Expr (OpSig.sumBridge witnessOp₁ witnessOp₂ (.base ()) (.base false) (.base true)
      .bool 2 3) [.nat, .nat] .bool :=
    (MapKeyOrd.nat witnessOp₂).eqE.mapBase
      (HeteroOpHom.bridgeRight witnessOp₁ witnessOp₂ (.base ()) (.base false) (.base true) .bool
        2 3)
  let ltB : Expr (OpSig.sumBridge witnessOp₁ witnessOp₂ (.base ()) (.base false) (.base true)
      .bool 2 3) [.nat, .nat] .bool :=
    (MapKeyOrd.nat witnessOp₂).ltE.mapBase
      (HeteroOpHom.bridgeRight witnessOp₁ witnessOp₂ (.base ()) (.base false) (.base true) .bool
        2 3)
  have hW64 : max (max (eqB.staticWidth 8) (ltB.staticWidth 8)) (RAM.bitLength 16) ≤ 64 := by
    simp only [Nat.max_assoc, sup_le_iff]
    decide
  have hSpCost : witnessBridgeMapReal.spaceFactor * mapSetOverhead 16 eqB.cost ltB.cost =
      2 * 309 := by
    simp only [witnessBridgeMapReal, eqB, ltB, UniformOrdFamily.toMapOpsRealization_spaceFactor,
      UniformOrdFamily.liftBridgeRight_ordSpaceFactor, UniformOrdFamily.nat_ordSpaceFactor,
      MapKeyOrd.nat, Expr.mapBase, Expr.cost, Expr.v0, Expr.v1, mapSetOverhead,
      show RAM.bitLength 16 = 5 by decide]
  have hFits8 : ∀ n < 64, Ty.Fits (witnessSort₁.sum witnessSort₂) 8 .nat n := fun n hn =>
    (RAM.bitLength_mono (Nat.le_of_lt_succ hn)).trans (by decide)
  obtain ⟨y, res, hy, hext, hsp, hwf', heq', hfit', hrep', hval'⟩ :=
    witnessBridgeMapReal.set_exec 64 16 .nat .nat _ h x l key val 8 rfl rfl hBdd hpos hZero hOne
      hwf hfit (hFits8 key hKeySmall) (hFits8 val hValSmall) hW64 hrep hval
      ⟨hKey, witness_fits64 hKeySmall⟩ ⟨hVal, witness_fits64 hValSmall⟩
      (by
        rw [hSpCost]
        unfold Fits
        have : 1000 + 2 * 309 < 2 ^ 64 := by decide
        omega)
  exact ⟨y, res,
    by simpa only [witnessBridgeMapReal, UniformOrdFamily.toMapOpsRealization_timeFactor,
      UniformOrdFamily.liftBridgeRight_ordTimeFactor, UniformOrdFamily.nat_ordTimeFactor,
      MapKeyOrd.nat, Expr.mapBase, Expr.cost, Expr.v0, Expr.v1,
      show (1 + 15 : ℕ) = 16 by decide] using hy,
    hpos.trans hext.2.1,
    by
      rw [hSpCost] at hsp
      exact hsp,
    hwf', heq',
    by simpa only [show max 8 (RAM.bitLength 16) = 8 by decide] using hfit',
    hrep', hval'⟩

private noncomputable abbrev witnessAvlNextState (y : Data 47) (key val : ℕ) : Data 47 :=
  ((((y.set witnessBridgeMapReal.mapReg (y.regs witnessBridgeMapReal.resReg)).set
    witnessBridgeMapReal.keyReg key).set witnessBridgeMapReal.valReg val).set
    witnessBridgeMapReal.zeroReg 0).set witnessBridgeMapReal.oneReg 1

private theorem witnessAvlNextState_spec (y : Data 47) (key val : ℕ)
    (hBdd : y.Bounded 64) (hKeySmall : key < 64) (hValSmall : val < 64) :
    let x := witnessAvlNextState y key val
    x.Bounded 64 ∧
    x.regs witnessBridgeMapReal.hpReg = y.regs witnessBridgeMapReal.hpReg ∧
    x.regs witnessBridgeMapReal.mapReg = y.regs witnessBridgeMapReal.resReg ∧
    x.regs witnessBridgeMapReal.zeroReg = 0 ∧
    x.regs witnessBridgeMapReal.oneReg = 1 ∧
    x.regs witnessBridgeMapReal.keyReg = key ∧
    x.regs witnessBridgeMapReal.valReg = val ∧
    x.mem = y.mem := by
  have hnd := witnessBridgeMapReal.inputRegs_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨hMapKey, hMapVal, hMapHp, _, hMapOne⟩,
    ⟨hKeyVal, hKeyHp, hKeyZero, hKeyOne⟩, ⟨hValHp, hValZero, hValOne⟩,
    ⟨hHpZero, hHpOne⟩, hZeroOne⟩
  refine ⟨(((((hBdd.set (hBdd.1 _)).set (witness_fits64 hKeySmall)).set
      (witness_fits64 hValSmall)).set (fits_zero 64)).set (witness_fits64 (by decide))),
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals dsimp only [witnessAvlNextState]
  all_goals update_simp

/-- Concrete `w = 64` witness discharging `liftKeyOrdBridgeRight` via
`liftKeyOrdBridgeRight_mapBase` and executing two chained persistent-AVL `setCode` insertions at
`W = 8, cap = 16` (`mapSetOverhead 16 3 3 = 309 > 64`): `[] → [(1, 10)] → [(1, 10), (2, 20)]`,
exercising the bridge-lifted comparator (`OrdRealization.liftBridgeRight`) on a non-empty tree and
verifying that both keys `1 ↦ 10` and `2 ↦ 20` are retained by `mapLookup`. -/
private example :
    let OI := OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3)
      witnessOI₁ witnessOI₂ witnessFIn witnessFOut
    let BRep (w : ℕ) := (witnessTotalBRep₁ w).sum (witnessTotalBRep₂ w)
    let M := witnessBridgeMapReal
    let h := liftKeyOrdBridgeRight_mapBase (O₁ := witnessOp₁) (aIn₁ := .base ())
      (rIn₂ := .base false) (out₂ := .base true) (aOut₁ := .bool) (cCastIn := 2) (cCastOut := 3)
      (natKeyOrd witnessOp₂) (k := .nat) rfl
    let eqB : Expr (OpSig.sumBridge witnessOp₁ witnessOp₂ (.base ()) (.base false) (.base true)
        .bool 2 3) [.nat, .nat] .bool :=
      (MapKeyOrd.nat witnessOp₂).eqE.mapBase
        (HeteroOpHom.bridgeRight witnessOp₁ witnessOp₂ (.base ()) (.base false) (.base true) .bool
          2 3)
    ∃ y₁ res₁ y₂ res₂,
      ExecWithin 64 (M.setCode 16 .nat .nat _ h)
        (Data.mk (fun i : Fin 47 =>
          if i = M.hpReg then 1 else if i = M.oneReg then 1
          else if i = M.keyReg then 1 else if i = M.valReg then 10 else 0) (fun _ => 0)) y₁
        (16 * mapSetOverhead 16 (MapKeyOrd.nat witnessOp₂).eqE.cost
          (MapKeyOrd.nat witnessOp₂).ltE.cost) ∧
      ExecWithin 64 (M.setCode 16 .nat .nat _ h) (witnessAvlNextState y₁ 2 20) y₂
        (16 * mapSetOverhead 16 (MapKeyOrd.nat witnessOp₂).eqE.cost
          (MapKeyOrd.nat witnessOp₂).ltE.cost) ∧
      ValRep (BRep 64).toBaseRepr (y₁.regs M.hpReg) y₁.mem (.map 16 .nat .nat) res₁
        (y₁.regs M.resReg) ∧
      ValRep (BRep 64).toBaseRepr (y₂.regs M.hpReg) y₂.mem (.map 16 .nat .nat) res₂
        (y₂.regs M.resReg) ∧
      mapLookup OI eqB res₂ 1 = some 10 ∧
      mapLookup OI eqB res₂ 2 = some 20 := by
  intro OI BRep M h eqB
  have hnd := witnessBridgeMapReal.inputRegs_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨hMapKey, hMapVal, hMapHp, _, hMapOne⟩,
    ⟨hKeyVal, hKeyHp, hKeyZero, hKeyOne⟩, ⟨hValHp, hValZero, hValOne⟩,
    ⟨hHpZero, hHpOne⟩, hZeroOne⟩
  let x₀ : Data 47 := Data.mk (fun i : Fin 47 =>
    if i = witnessBridgeMapReal.hpReg then 1 else if i = witnessBridgeMapReal.oneReg then 1
    else if i = witnessBridgeMapReal.keyReg then 1
    else if i = witnessBridgeMapReal.valReg then 10 else 0) (fun _ => 0)
  have hBdd₀ : x₀.Bounded 64 :=
    ⟨fun i => by dsimp only [x₀]; split_ifs <;> exact witness_fits64 (by decide),
      fun _ => fits_zero 64⟩
  have hMap0 : x₀.regs witnessBridgeMapReal.mapReg = 0 := by
    simp [x₀, hMapHp, hMapOne, hMapKey, hMapVal]
  obtain ⟨y₁, res₁, hy₁, hpos₁, hsp₁, hwf₁, heq₁, hfit₁, hrep₁, hval₁⟩ :=
    witness_avl_step x₀ [] 1 10 hBdd₀ (by simp [x₀]) (by simp [x₀])
      (by simp [x₀, Ne.symm hHpZero, hZeroOne, Ne.symm hKeyZero, Ne.symm hValZero])
      (by simp [x₀, Ne.symm hHpOne]) (by simp [x₀, hKeyHp, hKeyOne])
      (by simp [x₀, hValHp, hValOne, Ne.symm hKeyVal]) (by decide) (by decide)
      ⟨_, h, by simp [MapWellFormed]⟩ ⟨by decide, fun _ hp => nomatch hp⟩
      ⟨by decide, .nil, 0, .nil, hMap0 ▸ .nil, rfl, rfl⟩
      ⟨_, h, .nil, ⟨trivial, trivial, trivial⟩, Nat.zero_le _, hMap0 ▸ .nil, rfl⟩
  obtain ⟨hBdd₁, hx₁Hp, hx₁Map, hx₁Zero, hx₁One, hx₁Key, hx₁Val, hx₁Mem⟩ :=
    witnessAvlNextState_spec y₁ 2 20 (hy₁.bounded hBdd₀) (by decide) (by decide)
  obtain ⟨y₂, res₂, hy₂, _, _, _, heq₂, _, hrep₂, _⟩ :=
    witness_avl_step (witnessAvlNextState y₁ 2 20) res₁ 2 20 hBdd₁ (hx₁Hp ▸ hpos₁)
      (by
        have : x₀.regs witnessBridgeMapReal.hpReg = 1 := by simp [x₀]
        omega)
      hx₁Zero hx₁One hx₁Key hx₁Val (by decide) (by decide) hwf₁ hfit₁
      (by simpa only [hx₁Hp, hx₁Map, hx₁Mem] using hrep₁)
      (by simpa only [hx₁Hp, hx₁Map, hx₁Mem] using hval₁)
  obtain ⟨_, hko₁, heq₁'⟩ := heq₁
  obtain ⟨_, hko₂, heq₂'⟩ := heq₂
  obtain ⟨_, hkoW, hwf₁'⟩ := hwf₁
  rcases Option.some.inj (h.symm.trans hko₁), Option.some.inj (h.symm.trans hko₂),
    Option.some.inj (h.symm.trans hkoW) with ⟨rfl, rfl, rfl⟩
  have hLaw : LawfulMapEq OI eqB :=
    (LawfulMapOrd.liftBridgeRight (LawfulMapOrd.nat witnessOI₂)).toLawfulMapEq
  have hlen₁ : res₁.length = 1 :=
    (MapEquiv.length_eq hLaw hwf₁'.2 (by simp [mSetVal]) heq₁').trans (by decide)
  have hL1 : mapLookup OI eqB res₂ 1 = some 10 := by
    rw [heq₂' 1, mapLookup_mSetVal hLaw (by omega),
      show eqB.eval OI (.cons (1 : ℕ) (.cons (2 : ℕ) .nil)) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (heq₁' 1).trans (by decide)
  have hL2 : mapLookup OI eqB res₂ 2 = some 20 := by
    rw [heq₂' 2, mapLookup_mSetVal hLaw (by omega),
      show eqB.eval OI (.cons (2 : ℕ) (.cons (2 : ℕ) .nil)) = true by decide]
    simp [hlen₁]
  exact ⟨y₁, res₁, y₂, res₂, hy₁, hy₂, hrep₁, hrep₂, hL1, hL2⟩

end Witness

end Cslib.Computability.CostedIR
