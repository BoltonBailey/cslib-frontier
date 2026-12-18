/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Reductions.Compose
public import CslibFrontier.Computability.CostedIR.Reductions.HeteroMap
public import CslibFrontier.Computability.CostedIR.Reductions.KeyOrd

/-!
# Heterogeneous Bridge Signatures and Reduction Precomposition for `CostedIR`

Builds heterogeneous reduction precomposition (`CostedRed.precomposeSum`) atop the base-sort
transport layer in `CslibFrontier/Computability/CostedIR/Reductions/HeteroMap.lean`, the
same-signature composition combinator `CostedRed.precompose` (defined in
`CslibFrontier/Computability/CostedIR/Reductions/Basic.lean`, with composition theorems in
`CslibFrontier/Computability/CostedIR/Reductions/Compose.lean`), and same-sort comparator
admissibility (`CostedRed.UsesKeyOrd`, `CostedRed.precompose_usesKeyOrd`) in
`CslibFrontier/Computability/CostedIR/Reductions/KeyOrd.lean`:

1. **Heterogeneous bridge sums (`BridgeOp`, `OpSig.sumBridge`, `OpsInterp.sumBridge`,
   `SampSig.sumHetero`, `IfaceSig.sumCoinOnly`, `IfaceInterp.sumCoinOnly`):** combines an outer
   signature `(O₁, I₁)` over `B₁` and an inner coin-only signature `(O₂, IfaceSig.coinOnly X₂)`
   over `B₂` into `B₁ ⊕ B₂` with explicit boundary cast operations `BridgeOp.castIn` and
   `BridgeOp.castOut` carrying zero width delta (`widthDelta = 0`) and configurable declared cast
   costs, together with bridge homomorphisms (`HeteroOpHom.bridgeLeft`/`bridgeRight`,
   `HeteroSigHom.bridgeLeft`/`bridgeRight`), `GameCodec.mapBase`, and right-summand comparator
   lifting (`liftKeyOrdBridgeRight`).
2. **Right-op isolation and `CostedRed.precomposeSum`:** defines right-summand operation isolation
   (`Expr.UsesOnlyRightOps`, `Comp.UsesOnlyRightOps`) with semantic invariance under changing left
   or cast interpretations (`Expr.UsesOnlyRightOps.eval_eq`, `Comp.UsesOnlyRightOps.eval_eq`),
   lifts `R_out` (with boundary casts) and `R_in` into the bridge signature, and delegates to
   `CostedRed.precompose` to obtain semantic composition, structured contract composition,
   comparator preservation, and right-only handler structure.

**Scope note:** Like `CslibFrontier/Computability/CostedIR/Reductions/Basic.lean` and
`CslibFrontier/Computability/CostedIR/Reductions/Compose.lean`, the contract bounds in this module
track declared `CostedIR` syntactic annotations (`size`, `cost`, `queries`, `Ty.Fits`) rather than
machine running times, and `fIn` / `fOut` are arbitrary Lean functions with caller-declared costs
`cCastIn` / `cCastOut` (matching `OpsInterp.eval`). Width-uniform Word-RAM realization and split
init/handle contracts stack on top of this module (tracked under `#2205`). Because `Ty.unmapRight?`
claims base-free key types (such as `.nat`, `.bool`, `.unit`) for the right summand,
`CostedRed.precomposeSum_usesKeyOrd` requires the outer reduction `R_out` to use no maps
(`fun _ => none`); general compatible bridge comparator families are supported via
`CostedRed.precomposeSum_usesKeyOrd_of_compat`.

## Main definitions

- `BridgeOp`, `BridgeOp.opSize`, `OpSig.sumBridge`, `OpsInterp.sumBridge`, `SampSig.sumHetero`,
  `SampInterp.sumHetero`, `IfaceSig.sumCoinOnly`, `IfaceInterp.sumCoinOnly`,
  `HeteroOpHom.bridgeLeft`, `HeteroOpHom.bridgeRight`, `HeteroSigHom.bridgeLeft`,
  `HeteroSigHom.bridgeRight`, `GameCodec.mapBase`: heterogeneous bridge sums, homomorphisms, and
  codec transport.
- `Ty.unmapRight?`, `liftKeyOrdBridgeRight`, `liftKeyOrdBridgeRightRec`: right-summand
  key-comparator lifting and its dependent eliminator.
- `Expr.UsesOnlyRightOps`, `Comp.UsesOnlyRightOps`: right-summand operation isolation predicates.
- `CostedRed.liftBridgeLeftCast`, `CostedRed.liftBridgeRight`, `CostedRed.precomposeSum`,
  `CostedRed.precomposeSumSizeOverhead`, `CostedRed.precomposeSumInitFinishOverhead`:
  heterogeneous reduction lifts, precomposition, and syntactic glue overhead constants.

## Main results

- `OpsInterp.sumBridge_sizeHonest`, `SampInterp.sumHetero_sizeHonest`,
  `IfaceInterp.sumCoinOnly_sizeHonest`: size-honesty closure for bridge interpretations.
- `Ty.mapBase_eq_of_unmapRight?_eq_some`, `liftKeyOrdBridgeRight_mapBase`,
  `liftKeyOrdBridgeRight_eq_some_iff`, `Expr.eval_mapBase_bridgeRight_binary`,
  `LawfulMapOrd.liftBridgeRight`: right-summand key-comparator lifting and evaluation laws.
- `Expr.UsesOnlyRightOps.eval_eq`, `Comp.UsesOnlyRightOps.eval_eq`: semantic invariance of
  right-only expressions and computations under changing outer/cast operation semantics.
- `CostedRed.liftBridgeRight_run_eq`, `CostedRed.liftBridgeLeftCast_meetsContract`,
  `CostedRed.liftBridgeRight_meetsContract`, `CostedRed.liftBridgeLeftCast_usesKeyOrd`,
  `CostedRed.liftBridgeRight_usesKeyOrd`: semantic, contract, and comparator-admissibility
  specifications for the bridge lifts.
- `CostedRed.precomposeSum_run_eq`, `CostedRed.precomposeSum_meetsContract`,
  `CostedRed.precomposeSum_usesKeyOrd_of_compat`, `CostedRed.precomposeSum_usesKeyOrd`,
  `CostedRed.precomposeSum_handle_usesOnlyRightOps`: semantic, contract, comparator-admissibility,
  and handler-isolation theorems for `CostedRed.precomposeSum`.
-/

public section

open scoped BigOperators

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Heterogeneous Bridge Signatures, Codecs, and Key-Comparator Lifting -/

section BridgeSignatures

/-- Operation tag type for heterogeneous `OpSig.sumBridge`: operations from `O₁` and `O₂` plus
boundary bridge casts `castIn` (`aIn₁ → rIn₂`) and `castOut` (`out₂ → aOut₁`). -/
inductive BridgeOp (Op₁ Op₂ : Type) where
  /-- Atomic operation from the outer signature `O₁`. -/
  | left : Op₁ → BridgeOp Op₁ Op₂
  /-- Atomic operation from the inner signature `O₂`. -/
  | right : Op₂ → BridgeOp Op₁ Op₂
  /-- Boundary cast from outer adversary input `aIn₁` to inner reduction input `rIn₂`. -/
  | castIn : BridgeOp Op₁ Op₂
  /-- Boundary cast from inner reduction output `out₂` to outer adversary output `aOut₁`. -/
  | castOut : BridgeOp Op₁ Op₂
  deriving DecidableEq

/-- Per-operation description-size table on `BridgeOp Op₁ Op₂` combining `opSz₁`, `opSz₂`, and
boundary cast sizes `szCastIn`, `szCastOut`. -/
@[expose] def BridgeOp.opSize {Op₁ Op₂ : Type} (opSz₁ : Op₁ → ℕ) (opSz₂ : Op₂ → ℕ)
    (szCastIn szCastOut : ℕ) : BridgeOp Op₁ Op₂ → ℕ
  | .left o => opSz₁ o
  | .right o => opSz₂ o
  | .castIn => szCastIn
  | .castOut => szCastOut

/-- Heterogeneous sum of operation signatures over `B₁ ⊕ B₂` with boundary casts (`widthDelta = 0`
on casts; optional declared cast costs `cCastIn`, `cCastOut` default to `0`). -/
@[expose] def OpSig.sumBridge {B₁ B₂ : Type} (O₁ : OpSig B₁) (O₂ : OpSig B₂)
    (aIn₁ : Ty B₁) (rIn₂ : Ty B₂) (out₂ : Ty B₂) (aOut₁ : Ty B₁)
    (cCastIn : ℕ := 0) (cCastOut : ℕ := 0) : OpSig (B₁ ⊕ B₂) where
  Op := BridgeOp O₁.Op O₂.Op
  dom
    | .left o => (O₁.dom o).mapBase .inl
    | .right o => (O₂.dom o).mapBase .inr
    | .castIn => aIn₁.mapBase .inl
    | .castOut => out₂.mapBase .inr
  cod
    | .left o => (O₁.cod o).mapBase .inl
    | .right o => (O₂.cod o).mapBase .inr
    | .castIn => rIn₂.mapBase .inr
    | .castOut => aOut₁.mapBase .inl
  cost
    | .left o => O₁.cost o
    | .right o => O₂.cost o
    | .castIn => cCastIn
    | .castOut => cCastOut
  widthDelta
    | .left o => O₁.widthDelta o
    | .right o => O₂.widthDelta o
    | .castIn => 0
    | .castOut => 0
  widthDelta_le_cost
    | .left o => O₁.widthDelta_le_cost o
    | .right o => O₂.widthDelta_le_cost o
    | .castIn => Nat.zero_le _
    | .castOut => Nat.zero_le _

/-- Heterogeneous operation interpretation over `S₁.sum S₂` with boundary maps `(fIn, fOut)`. -/
@[expose] def OpsInterp.sumBridge {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂}
    {cCastIn cCastOut : ℕ}
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁) :
    OpsInterp (S₁.sum S₂) (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) where
  eval
    | .left o, x =>
        (SortEmbed.inl S₁ S₂).toVal (O₁.cod o) (OI₁.eval o ((SortEmbed.inl S₁ S₂).ofVal _ x))
    | .right o, x =>
        (SortEmbed.inr S₁ S₂).toVal (O₂.cod o) (OI₂.eval o ((SortEmbed.inr S₁ S₂).ofVal _ x))
    | .castIn, x =>
        (SortEmbed.inr S₁ S₂).toVal rIn₂ (fIn ((SortEmbed.inl S₁ S₂).ofVal aIn₁ x))
    | .castOut, x =>
        (SortEmbed.inl S₁ S₂).toVal aOut₁ (fOut ((SortEmbed.inr S₁ S₂).ofVal out₂ x))

/-- `OpsInterp.sumBridge` is `SizeHonest` when `OI₁`, `OI₂`, `fIn`, and `fOut` preserve `Fits`. -/
theorem OpsInterp.sumBridge_sizeHonest {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂}
    {cCastIn cCastOut : ℕ} {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    (h₁ : OI₁.SizeHonest) (h₂ : OI₂.SizeHonest)
    (hfIn : ∀ W x, aIn₁.Fits S₁ W x → rIn₂.Fits S₂ W (fIn x))
    (hfOut : ∀ W x, out₂.Fits S₂ W x → aOut₁.Fits S₁ W (fOut x)) :
    (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut).SizeHonest
  | .left o, x, W, hx =>
      ((SortEmbed.inl S₁ S₂).fits_toVal_iff _ _ _).2
        (h₁ o _ W (((SortEmbed.inl S₁ S₂).fits_ofVal_iff W _ x).2 hx))
  | .right o, x, W, hx =>
      ((SortEmbed.inr S₁ S₂).fits_toVal_iff _ _ _).2
        (h₂ o _ W (((SortEmbed.inr S₁ S₂).fits_ofVal_iff W _ x).2 hx))
  | .castIn, x, W, hx =>
      ((SortEmbed.inr S₁ S₂).fits_toVal_iff _ _ _).2
        (by simpa only [OpSig.sumBridge, Nat.add_zero] using
          hfIn W _ (((SortEmbed.inl S₁ S₂).fits_ofVal_iff W _ x).2 hx))
  | .castOut, x, W, hx =>
      ((SortEmbed.inl S₁ S₂).fits_toVal_iff _ _ _).2
        (by simpa only [OpSig.sumBridge, Nat.add_zero] using
          hfOut W _ (((SortEmbed.inr S₁ S₂).fits_ofVal_iff W _ x).2 hx))

/-- Heterogeneous sum of sampler signatures over `B₁ ⊕ B₂`, preserving decoupled `sWidthDelta`. -/
@[expose] def SampSig.sumHetero {B₁ B₂ : Type} (X₁ : SampSig B₁) (X₂ : SampSig B₂) :
    SampSig (B₁ ⊕ B₂) where
  Samp := X₁.Samp ⊕ X₂.Samp
  sDom
    | .inl s => (X₁.sDom s).mapBase .inl
    | .inr s => (X₂.sDom s).mapBase .inr
  sTy
    | .inl s => (X₁.sTy s).mapBase .inl
    | .inr s => (X₂.sTy s).mapBase .inr
  sCost := Sum.elim X₁.sCost X₂.sCost
  sWidthDelta := Sum.elim X₁.sWidthDelta X₂.sWidthDelta
  sWidthDelta_le_sCost
    | .inl s => X₁.sWidthDelta_le_sCost s
    | .inr s => X₂.sWidthDelta_le_sCost s

/-- Heterogeneous sum of sampler interpretations over `S₁.sum S₂`. -/
@[expose] def SampInterp.sumHetero {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {X₁ : SampSig B₁} {X₂ : SampSig B₂}
    (SI₁ : SampInterp S₁ X₁) (SI₂ : SampInterp S₂ X₂) :
    SampInterp (S₁.sum S₂) (X₁.sumHetero X₂) where
  samp
    | .inl s, x =>
        (SortEmbed.inl S₁ S₂).toVal (X₁.sTy s) <$> SI₁.samp s ((SortEmbed.inl S₁ S₂).ofVal _ x)
    | .inr s, x =>
        (SortEmbed.inr S₁ S₂).toVal (X₂.sTy s) <$> SI₂.samp s ((SortEmbed.inr S₁ S₂).ofVal _ x)

/-- `SampInterp.sumHetero` preserves `SizeHonest`. -/
theorem SampInterp.sumHetero_sizeHonest {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {X₁ : SampSig B₁} {X₂ : SampSig B₂} {SI₁ : SampInterp S₁ X₁} {SI₂ : SampInterp S₂ X₂}
    (h₁ : SI₁.SizeHonest) (h₂ : SI₂.SizeHonest) : (SI₁.sumHetero SI₂).SizeHonest
  | .inl s, x, W, hx, _, hy => by
      obtain ⟨y', hy', rfl⟩ := OracleComp.mem_supportWith_map_iff.1 hy
      exact ((SortEmbed.inl S₁ S₂).fits_toVal_iff _ _ _).2
        (h₁ s _ W (((SortEmbed.inl S₁ S₂).fits_ofVal_iff W _ x).2 hx) y' hy')
  | .inr s, x, W, hx, _, hy => by
      obtain ⟨y', hy', rfl⟩ := OracleComp.mem_supportWith_map_iff.1 hy
      exact ((SortEmbed.inr S₁ S₂).fits_toVal_iff _ _ _).2
        (h₂ s _ W (((SortEmbed.inr S₁ S₂).fits_ofVal_iff W _ x).2 hx) y' hy')

/-- Extends `I₁ : IfaceSig B₁` with coin-only samplers `X₂ : SampSig B₂` over `B₁ ⊕ B₂`. -/
@[expose] def IfaceSig.sumCoinOnly {B₁ B₂ : Type} (I₁ : IfaceSig B₁) (X₂ : SampSig B₂) :
    IfaceSig (B₁ ⊕ B₂) where
  Tag := I₁.Tag
  dom g := (I₁.dom g).mapBase .inl
  cod g := (I₁.cod g).mapBase .inl
  qCost := I₁.qCost
  qWidthDelta := I₁.qWidthDelta
  qWidthDelta_le_qCost := I₁.qWidthDelta_le_qCost
  smp := I₁.smp.sumHetero X₂

/-- Heterogeneous sum of `IfaceInterp` and coin-only `SampInterp` over `S₁.sum S₂`. -/
@[expose] def IfaceInterp.sumCoinOnly {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {ι : Type} {T : OracleSpec ι}
    (II₁ : IfaceInterp S₁ I₁ T) (SI₂ : SampInterp S₂ X₂) :
    IfaceInterp (S₁.sum S₂) (I₁.sumCoinOnly X₂) T where
  fwdU := II₁.fwdU
  enc g x := II₁.enc g ((SortEmbed.inl S₁ S₂).ofVal (I₁.dom g) x)
  dec g x r :=
    (SortEmbed.inl S₁ S₂).toVal (I₁.cod g) (II₁.dec g ((SortEmbed.inl S₁ S₂).ofVal (I₁.dom g) x) r)
  smp := II₁.smp.sumHetero SI₂

/-- `IfaceInterp.sumCoinOnly` preserves `SizeHonest`. -/
theorem IfaceInterp.sumCoinOnly_sizeHonest {B₁ B₂ : Type} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {ι : Type} {T : OracleSpec ι}
    {II₁ : IfaceInterp S₁ I₁ T} {SI₂ : SampInterp S₂ X₂}
    (h₁ : II₁.SizeHonest) (h₂ : SI₂.SizeHonest) : (II₁.sumCoinOnly SI₂).SizeHonest :=
  ⟨SampInterp.sumHetero_sizeHonest h₁.1 h₂, fun g x W hx r =>
    ((SortEmbed.inl S₁ S₂).fits_toVal_iff _ _ _).2
      (h₁.2 g _ W (((SortEmbed.inl S₁ S₂).fits_ofVal_iff W _ x).2 hx) r)⟩

/-- Left operation homomorphism `O₁ → OpSig.sumBridge O₁ O₂ ...` (definitionally cast-free). -/
@[expose] def HeteroOpHom.bridgeLeft {B₁ B₂ : Type} (O₁ : OpSig B₁) (O₂ : OpSig B₂)
    (aIn₁ : Ty B₁) (rIn₂ : Ty B₂) (out₂ : Ty B₂) (aOut₁ : Ty B₁)
    (cCastIn cCastOut : ℕ := 0) :
    HeteroOpHom Sum.inl O₁ (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) where
  mapOp := BridgeOp.left
  dom_eq _ := rfl
  cod_eq _ := rfl

/-- Right operation homomorphism `O₂ → OpSig.sumBridge O₁ O₂ ...` (definitionally cast-free). -/
@[expose] def HeteroOpHom.bridgeRight {B₁ B₂ : Type} (O₁ : OpSig B₁) (O₂ : OpSig B₂)
    (aIn₁ : Ty B₁) (rIn₂ : Ty B₂) (out₂ : Ty B₂) (aOut₁ : Ty B₁)
    (cCastIn cCastOut : ℕ := 0) :
    HeteroOpHom Sum.inr O₂ (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) where
  mapOp := BridgeOp.right
  dom_eq _ := rfl
  cod_eq _ := rfl

/-- Left signature homomorphism `(O₁, I₁) → (OpSig.sumBridge ..., I₁.sumCoinOnly X₂)`. -/
@[expose] def HeteroSigHom.bridgeLeft {B₁ B₂ : Type} (O₁ : OpSig B₁) (O₂ : OpSig B₂)
    (I₁ : IfaceSig B₁) (X₂ : SampSig B₂) (aIn₁ : Ty B₁) (rIn₂ : Ty B₂) (out₂ : Ty B₂)
    (aOut₁ : Ty B₁) (cCastIn cCastOut : ℕ := 0) :
    HeteroSigHom Sum.inl O₁ (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
      I₁ (I₁.sumCoinOnly X₂) where
  op := HeteroOpHom.bridgeLeft O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  mapSamp := Sum.inl
  sDom_eq _ := rfl
  sTy_eq _ := rfl
  mapTag := id
  qDom_eq _ := rfl
  qCod_eq _ := rfl

/-- Right coin-only signature homomorphism
`(O₂, IfaceSig.coinOnly X₂) → (OpSig.sumBridge ..., I₁.sumCoinOnly X₂)`. -/
@[expose] def HeteroSigHom.bridgeRight {B₁ B₂ : Type} (O₁ : OpSig B₁) (O₂ : OpSig B₂)
    (I₁ : IfaceSig B₁) (X₂ : SampSig B₂) (aIn₁ : Ty B₁) (rIn₂ : Ty B₂) (out₂ : Ty B₂)
    (aOut₁ : Ty B₁) (cCastIn cCastOut : ℕ := 0) :
    HeteroSigHom Sum.inr O₂ (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
      (IfaceSig.coinOnly X₂) (I₁.sumCoinOnly X₂) where
  op := HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  mapSamp := Sum.inr
  sDom_eq _ := rfl
  sTy_eq _ := rfl
  mapTag := Empty.elim
  qDom_eq g := g.elim
  qCod_eq g := g.elim

/-- Transport a `GameCodec` along a sort embedding `emb : SortEmbed mapB S₁ S₂`. -/
@[expose] def GameCodec.mapBase {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {Q R : Ty B₁} {α : Type} {ASpec : OracleSpec α} {κ : Type}
    (emb : SortEmbed mapB S₁ S₂) (C : GameCodec S₁ Q R ASpec κ) :
    GameCodec S₂ (Q.mapBase mapB) (R.mapBase mapB) ASpec κ where
  classify q :=
    match C.classify q with
    | .coin n ret => .coin n ret
    | .game k qVal decAns => .game k (emb.toVal Q qVal) (fun r => decAns (emb.ofVal R r))
  codecCost := C.codecCost

/-- Partial inverse of `Ty.mapBase Sum.inr`, recognizing right-summand types in `Ty (B₁ ⊕ B₂)`.
Base-free types (`.unit`, `.bool`, `.nat`, and combinations thereof) are claimed by the right
summand. -/
@[expose] def Ty.unmapRight? {B₁ B₂ : Type} : Ty (B₁ ⊕ B₂) → Option (Ty B₂)
  | .base (.inl _) => none
  | .base (.inr b) => some (.base b)
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .opt t => (Ty.unmapRight? t).map .opt
  | .prod t u => (Ty.unmapRight? t).bind fun t' => (Ty.unmapRight? u).map (.prod t')
  | .sum t u => (Ty.unmapRight? t).bind fun t' => (Ty.unmapRight? u).map (.sum t')
  | .list t => (Ty.unmapRight? t).map .list
  | .map cap k v => (Ty.unmapRight? k).bind fun k' => (Ty.unmapRight? v).map (.map cap k')

/-- If `Ty.unmapRight? k = some k₂`, then `k₂.mapBase Sum.inr = k`. -/
theorem Ty.mapBase_eq_of_unmapRight?_eq_some {B₁ B₂ : Type} :
    ∀ {k : Ty (B₁ ⊕ B₂)} {k₂ : Ty B₂}, Ty.unmapRight? k = some k₂ → k₂.mapBase Sum.inr = k
  | .base (.inl _), _, h => nomatch h
  | .base (.inr _), _, h | .unit, _, h | .bool, _, h | .nat, _, h => by
      cases Option.some.inj h; rfl
  | .opt _, _, h => by
      obtain ⟨_, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      exact congrArg Ty.opt (Ty.mapBase_eq_of_unmapRight?_eq_some ht)
  | .list _, _, h => by
      obtain ⟨_, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      exact congrArg Ty.list (Ty.mapBase_eq_of_unmapRight?_eq_some ht)
  | .prod _ _, _, h => by
      obtain ⟨_, ht, h₂⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.1 h₂
      exact congrArg₂ Ty.prod (Ty.mapBase_eq_of_unmapRight?_eq_some ht)
        (Ty.mapBase_eq_of_unmapRight?_eq_some hu)
  | .sum _ _, _, h => by
      obtain ⟨_, ht, h₂⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.1 h₂
      exact congrArg₂ Ty.sum (Ty.mapBase_eq_of_unmapRight?_eq_some ht)
        (Ty.mapBase_eq_of_unmapRight?_eq_some hu)
  | .map _ _ _, _, h => by
      obtain ⟨_, hk, h₂⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.1 h₂
      exact congrArg₂ (Ty.map _) (Ty.mapBase_eq_of_unmapRight?_eq_some hk)
        (Ty.mapBase_eq_of_unmapRight?_eq_some hv)

/-- `Ty.unmapRight?` is a left inverse to `Ty.mapBase Sum.inr`. -/
@[simp] theorem Ty.unmapRight?_mapBase {B₁ B₂ : Type} :
    ∀ (k : Ty B₂), Ty.unmapRight? (B₁ := B₁) (k.mapBase Sum.inr) = some k
  | .base _ | .unit | .bool | .nat => rfl
  | .opt t | .list t => by simp [Ty.mapBase, Ty.unmapRight?, Ty.unmapRight?_mapBase t]
  | .prod t u | .sum t u | .map _ t u => by
      simp [Ty.mapBase, Ty.unmapRight?, Ty.unmapRight?_mapBase t, Ty.unmapRight?_mapBase u]

/-- Lifts a right-hand `MapKeyOrd` family over `O₂` into `OpSig.sumBridge`. Base-free key types
(such as `.nat`, `.bool`, `.unit`) are resolved via `Ty.unmapRight?` as right-summand keys. -/
@[expose] def liftKeyOrdBridgeRight {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    (keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)) :
    (k : Ty (B₁ ⊕ B₂)) →
      Option (MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k) :=
  fun k =>
    match h : Ty.unmapRight? k with
    | none => none
    | some k₂ =>
        match keyOrd₂ k₂ with
        | none => none
        | some ko =>
            let hOp := HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
            some (Ty.mapBase_eq_of_unmapRight?_eq_some h ▸
              ⟨ko.eqE.mapBase hOp, ko.ltE.mapBase hOp⟩)

/-- `liftKeyOrdBridgeRight` returns `some` on every lifted registered right-summand key type. -/
theorem liftKeyOrdBridgeRight_mapBase {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    (keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k))
    {k : Ty B₂} {ko : MapKeyOrd O₂ k} (hk : keyOrd₂ k = some ko) :
    liftKeyOrdBridgeRight (O₁ := O₁) (aIn₁ := aIn₁) (rIn₂ := rIn₂) (out₂ := out₂)
      (aOut₁ := aOut₁) (cCastIn := cCastIn) (cCastOut := cCastOut) keyOrd₂ (k.mapBase Sum.inr) =
      some ⟨ko.eqE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut),
        ko.ltE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)⟩ := by
  dsimp only [liftKeyOrdBridgeRight]
  split
  · next h =>
      rw [Ty.unmapRight?_mapBase] at h
      cases h
  · next k₂ h =>
      rw [Ty.unmapRight?_mapBase] at h
      cases Option.some.inj h
      simp [hk]

/-- Inversion characterization of `liftKeyOrdBridgeRight`: a bridge key type `k` has a lifted
comparator `ord` iff `k = k₂.mapBase Sum.inr` for some `k₂` with `keyOrd₂ k₂ = some ko` whose
mapped comparator transports to `ord`. -/
theorem liftKeyOrdBridgeRight_eq_some_iff {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    (keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)) {k : Ty (B₁ ⊕ B₂)}
    {ord : MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k} :
    liftKeyOrdBridgeRight (O₁ := O₁) (aIn₁ := aIn₁) (rIn₂ := rIn₂) (out₂ := out₂)
      (aOut₁ := aOut₁) (cCastIn := cCastIn) (cCastOut := cCastOut) keyOrd₂ k = some ord ↔
      ∃ (k₂ : Ty B₂) (ko : MapKeyOrd O₂ k₂) (hk : k₂.mapBase Sum.inr = k),
        keyOrd₂ k₂ = some ko ∧
        ord = hk ▸ ⟨ko.eqE.mapBase
            (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut),
          ko.ltE.mapBase
            (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)⟩ := by
  constructor
  · intro h
    unfold liftKeyOrdBridgeRight at h
    split at h
    · cases h
    · next k₂ hu =>
        split at h
        · cases h
        · next ko hko =>
            exact ⟨k₂, ko, Ty.mapBase_eq_of_unmapRight?_eq_some hu, hko, (Option.some.inj h).symm⟩
  · rintro ⟨k₂, ko, rfl, hko, rfl⟩
    exact liftKeyOrdBridgeRight_mapBase keyOrd₂ hko

/-- Dependent eliminator for `liftKeyOrdBridgeRight keyOrd₂ k = some ord`, reducing any
registered bridge comparator proof to the canonical lifted right-summand case
`k = k₂.mapBase Sum.inr`, `keyOrd₂ k₂ = some ko`. -/
def liftKeyOrdBridgeRightRec {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    {motive : (k : Ty (B₁ ⊕ B₂)) →
      (ord : MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k) →
      liftKeyOrdBridgeRight keyOrd₂ k = some ord → Sort*}
    (f : ∀ (k₂ : Ty B₂) (ko : MapKeyOrd O₂ k₂) (hk : keyOrd₂ k₂ = some ko),
      let hOp := HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
      motive (k₂.mapBase Sum.inr) ⟨ko.eqE.mapBase hOp, ko.ltE.mapBase hOp⟩
        (liftKeyOrdBridgeRight_mapBase keyOrd₂ hk))
    (k : Ty (B₁ ⊕ B₂))
    (ord : MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k)
    (h : liftKeyOrdBridgeRight keyOrd₂ k = some ord) : motive k ord h :=
  match hu : Ty.unmapRight? k with
  | none => nomatch (by
      unfold liftKeyOrdBridgeRight at h
      split at h <;> simp_all : False)
  | some k₂ =>
      match hk : keyOrd₂ k₂ with
      | none => nomatch (by
          unfold liftKeyOrdBridgeRight at h
          split at h
          · simp_all
          · rename_i k₂' hEq
            rw [hu] at hEq
            cases Option.some.inj hEq
            simp [hk] at h : False)
      | some ko =>
          (Ty.mapBase_eq_of_unmapRight?_eq_some hu).rec
            (motive := fun k' (_ : k₂.mapBase Sum.inr = k') =>
              ∀ (ord' : MapKeyOrd _ k')
                (h' : liftKeyOrdBridgeRight keyOrd₂ k' = some ord'),
                motive k' ord' h')
            (fun ord' h' =>
              (Option.some.inj ((liftKeyOrdBridgeRight_mapBase keyOrd₂ hk).symm.trans h')).rec
                (motive := fun ord'' _ =>
                  ∀ (h'' : liftKeyOrdBridgeRight keyOrd₂ (k₂.mapBase Sum.inr) = some ord''),
                    motive (k₂.mapBase Sum.inr) ord'' h'')
                (fun _ => f k₂ ko hk) h')
            ord h

/-- Computation rule for `liftKeyOrdBridgeRightRec` on a canonical lifted right-summand key. -/
theorem liftKeyOrdBridgeRightRec_mapBase {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    {motive : (k : Ty (B₁ ⊕ B₂)) →
      (ord : MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k) →
      liftKeyOrdBridgeRight keyOrd₂ k = some ord → Sort*}
    (f : ∀ (k₂ : Ty B₂) (ko : MapKeyOrd O₂ k₂) (hk : keyOrd₂ k₂ = some ko),
      let hOp := HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
      motive (k₂.mapBase Sum.inr) ⟨ko.eqE.mapBase hOp, ko.ltE.mapBase hOp⟩
        (liftKeyOrdBridgeRight_mapBase keyOrd₂ hk))
    (k₂ : Ty B₂) (ko : MapKeyOrd O₂ k₂) (hk : keyOrd₂ k₂ = some ko) :
    liftKeyOrdBridgeRightRec f (k₂.mapBase Sum.inr)
      ⟨ko.eqE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut),
       ko.ltE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)⟩
      (liftKeyOrdBridgeRight_mapBase keyOrd₂ hk) = f k₂ ko hk := by
  unfold liftKeyOrdBridgeRightRec
  split
  · rename_i hu; rw [Ty.unmapRight?_mapBase] at hu; cases hu
  · rename_i k₂' hu
    rw [Ty.unmapRight?_mapBase] at hu
    cases Option.some.inj hu
    split
    · rename_i hk'; rw [hk] at hk'; cases hk'
    · rename_i ko' hk'
      rw [hk] at hk'
      cases Option.some.inj hk'
      rfl

/-- Evaluating a right-summand operation under `OpsInterp.sumBridge` agrees with `OI₂.eval`
transported through `SortEmbed.inr`. -/
theorem OpsInterp.sumBridge_eval_right {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂}
    {cCastIn cCastOut : ℕ} (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
    (o : O₂.Op) (x : (O₂.dom o).denote S₂) :
    (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut).eval
      (.right o) ((SortEmbed.inr S₁ S₂).toVal _ x) =
      (SortEmbed.inr S₁ S₂).toVal _ (OI₂.eval o x) := by
  simp only [OpsInterp.sumBridge, SortEmbed.ofVal_toVal]
  rfl

/-- Evaluating a binary Boolean expression lifted along `HeteroOpHom.bridgeRight` under
`OpsInterp.sumBridge` agrees with evaluating it directly under `OI₂` via `SortEmbed.inr`. -/
theorem Expr.eval_mapBase_bridgeRight_binary {B₁ B₂ : Type} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {aIn₁ aOut₁ : Ty B₁}
    {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ} (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
    {k : Ty B₂} (e : Expr O₂ [k, k] .bool)
    (x y : (k.mapBase Sum.inr).denote (S₁.sum S₂)) :
    Expr.eval (OI₁.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₂ fIn fOut)
      (Γ := [k.mapBase Sum.inr, k.mapBase Sum.inr]) (t := .bool)
      (e.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut))
      (.cons x (.cons y .nil)) =
    e.eval OI₂ (.cons ((SortEmbed.inr S₁ S₂).ofVal k x)
      (.cons ((SortEmbed.inr S₁ S₂).ofVal k y) .nil)) := by
  have := Expr.mapBase_eval (SortEmbed.inr S₁ S₂)
    (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) OI₂
    (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
    (OpsInterp.sumBridge_eval_right OI₁ OI₂ fIn fOut) e
    (.cons ((SortEmbed.inr S₁ S₂).ofVal k x) (.cons ((SortEmbed.inr S₁ S₂).ofVal k y) .nil))
  simp only [Ty.mapBase, List.map, SortEmbed.toEnv, SortEmbed.toVal,
    SortEmbed.toVal_ofVal] at this
  exact this

/-- `LawfulMapOrd` lifts from `OI₂` to `OpsInterp.sumBridge`. -/
theorem LawfulMapOrd.liftBridgeRight {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂}
    {cCastIn cCastOut : ℕ} {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    {k : Ty B₂} {eqE ltE : Expr O₂ [k, k] .bool} (hOrd : LawfulMapOrd OI₂ eqE ltE) :
    LawfulMapOrd (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      (eqE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut))
      (ltE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)) := by
  have hEv := fun (e : Expr O₂ [k, k] .bool) x y =>
    Expr.eval_mapBase_bridgeRight_binary (cCastIn := cCastIn) (cCastOut := cCastOut)
      OI₁ OI₂ fIn fOut e x y
  refine ⟨⟨fun x => by simpa only [hEv] using hOrd.eq_refl _,
      fun x y => by simpa only [hEv] using hOrd.eq_symm _ _,
      fun x y z hxy hyz => by
        simpa only [hEv] using hOrd.eq_trans _ _ _ (hEv .. ▸ hxy) (hEv .. ▸ hyz)⟩,
    fun x => by simpa only [hEv] using hOrd.lt_irrefl _,
    fun x y z hxy hyz => by
      simpa only [hEv] using hOrd.lt_trans _ _ _ (hEv .. ▸ hxy) (hEv .. ▸ hyz),
    fun x x' y hxx' => by simpa only [hEv] using hOrd.lt_congr_left _ _ _ (hEv .. ▸ hxx'),
    fun x y y' hyy' => by simpa only [hEv] using hOrd.lt_congr_right _ _ _ (hEv .. ▸ hyy'),
    fun x y => by simpa only [hEv] using hOrd.trichotomy _ _⟩

end BridgeSignatures

/-! ## 2. Right-Op Isolation and `CostedRed.precomposeSum` -/

section PrecomposeSum

/-- Structural predicate: every atomic operation in an `OpSig.sumBridge` expression is
`BridgeOp.right` (never `.left`, `.castIn`, or `.castOut`). -/
@[expose] def Expr.UsesOnlyRightOps {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {aIn₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {aOut₁ : Ty B₁} {cCastIn cCastOut : ℕ} :
    {Γ : List (Ty (B₁ ⊕ B₂))} → {t : Ty (B₁ ⊕ B₂)} →
    Expr (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil | _, _, .mEmpty => True
  | _, _, .op o a => (∃ o₂, o = .right o₂) ∧ a.UsesOnlyRightOps
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a => a.UsesOnlyRightOps
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b
  | _, _, .take a b | _, _, .appendL a b | _, _, .findB a b | _, _, .anyB a b
  | _, _, .mapB a b => a.UsesOnlyRightOps ∧ b.UsesOnlyRightOps
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .caseList a b c | _, _, .foldrB a b c | _, _, .whileB a b c =>
      a.UsesOnlyRightOps ∧ b.UsesOnlyRightOps ∧ c.UsesOnlyRightOps
  | _, _, .mGet eqE ltE m k =>
      eqE.UsesOnlyRightOps ∧ ltE.UsesOnlyRightOps ∧ m.UsesOnlyRightOps ∧ k.UsesOnlyRightOps
  | _, _, .mSet eqE ltE m k v =>
      eqE.UsesOnlyRightOps ∧ ltE.UsesOnlyRightOps ∧ m.UsesOnlyRightOps ∧
        k.UsesOnlyRightOps ∧ v.UsesOnlyRightOps

/-- Structural predicate: every atomic operation in an `OpSig.sumBridge` computation is
`BridgeOp.right`. -/
@[expose] def Comp.UsesOnlyRightOps {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I : IfaceSig (B₁ ⊕ B₂)} {aIn₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {aOut₁ : Ty B₁}
    {cCastIn cCastOut : ℕ} :
    {Γ : List (Ty (B₁ ⊕ B₂))} → {t : Ty (B₁ ⊕ B₂)} →
    Comp (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) I Γ t → Prop
  | _, _, .ret e => e.UsesOnlyRightOps
  | _, _, .bind c k => c.UsesOnlyRightOps ∧ k.UsesOnlyRightOps
  | _, _, .ite b c d => b.UsesOnlyRightOps ∧ c.UsesOnlyRightOps ∧ d.UsesOnlyRightOps
  | _, _, .caseOpt e n s => e.UsesOnlyRightOps ∧ n.UsesOnlyRightOps ∧ s.UsesOnlyRightOps
  | _, _, .caseSum e l r => e.UsesOnlyRightOps ∧ l.UsesOnlyRightOps ∧ r.UsesOnlyRightOps
  | _, _, .sample _ e | _, _, .query _ e => e.UsesOnlyRightOps
  | _, _, .iter _ e b => e.UsesOnlyRightOps ∧ b.UsesOnlyRightOps
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p =>
      l.UsesOnlyRightOps ∧ p.UsesOnlyRightOps
  | _, _, .consumeFirstM _ l p mk =>
      l.UsesOnlyRightOps ∧ p.UsesOnlyRightOps ∧ mk.UsesOnlyRightOps
  | _, _, .foldM _ l z f => l.UsesOnlyRightOps ∧ z.UsesOnlyRightOps ∧ f.UsesOnlyRightOps

private theorem expr_map_id_usesOnlyRightOps {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {aIn₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {aOut₁ : Ty B₁} {cCastIn cCastOut : ℕ}
    {Γ Δ : List (Ty (B₁ ⊕ B₂))} {t : Ty (B₁ ⊕ B₂)}
    (f : ∀ {u}, Var Γ u → Var Δ u)
    (e : Expr (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) Γ t)
    (h : e.UsesOnlyRightOps) :
    (e.map (OpHom.id _) f).UsesOnlyRightOps := by
  induction e generalizing Δ with
  | var | unit | bool | nat | none | nil | mEmpty => trivial
  | op _ _ ih => exact ⟨h.1, ih f h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih f h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb
  | take _ _ iha ihb | appendL _ _ iha ihb => exact ⟨iha f h.1, ihb f h.2⟩
  | letE _ _ iha ihb | findB _ _ iha ihb | anyB _ _ iha ihb | mapB _ _ iha ihb =>
      exact ⟨iha f h.1, ihb (Var.lift f) h.2⟩
  | ite _ _ _ iha ihb ihc => exact ⟨iha f h.1, ihb f h.2.1, ihc f h.2.2⟩
  | caseOpt _ _ _ iha ihb ihc => exact ⟨iha f h.1, ihb f h.2.1, ihc (Var.lift f) h.2.2⟩
  | caseSum _ _ _ iha ihb ihc =>
      exact ⟨iha f h.1, ihb (Var.lift f) h.2.1, ihc (Var.lift f) h.2.2⟩
  | caseList _ _ _ iha ihb ihc =>
      exact ⟨iha f h.1, ihb f h.2.1, ihc (Var.lift (Var.lift f)) h.2.2⟩
  | foldrB _ _ _ iha ihb ihc =>
      exact ⟨iha f h.1, ihb f h.2.1, ihc (Var.lift (Var.lift f)) h.2.2⟩
  | whileB _ _ _ iha ihb ihc =>
      exact ⟨iha f h.1, ihb f h.2.1, ihc (Var.lift f) h.2.2⟩
  | mGet _ _ _ _ iheq ihlt ihm ihk =>
      exact ⟨iheq id h.1, ihlt id h.2.1, ihm f h.2.2.1, ihk f h.2.2.2⟩
  | mSet _ _ _ _ _ iheq ihlt ihm ihk ihv =>
      exact ⟨iheq id h.1, ihlt id h.2.1, ihm f h.2.2.1, ihk f h.2.2.2.1, ihv f h.2.2.2.2⟩

private theorem comp_rename_usesOnlyRightOps {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I : IfaceSig (B₁ ⊕ B₂)} {aIn₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {aOut₁ : Ty B₁}
    {cCastIn cCastOut : ℕ} {Γ Δ : List (Ty (B₁ ⊕ B₂))} {t : Ty (B₁ ⊕ B₂)}
    (f : ∀ {u}, Var Γ u → Var Δ u)
    (c : Comp (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) I Γ t)
    (h : c.UsesOnlyRightOps) :
    (c.rename f).UsesOnlyRightOps := by
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e => exact expr_map_id_usesOnlyRightOps f e h
  | bind _ _ ihc ihk => exact ⟨ihc f h.1, ihk (Var.lift f) h.2⟩
  | ite b _ _ ihc ihd => exact ⟨expr_map_id_usesOnlyRightOps f b h.1, ihc f h.2.1, ihd f h.2.2⟩
  | caseOpt e _ _ ihn ihs =>
      exact ⟨expr_map_id_usesOnlyRightOps f e h.1, ihn f h.2.1, ihs (Var.lift f) h.2.2⟩
  | caseSum e _ _ ihl ihr =>
      exact ⟨expr_map_id_usesOnlyRightOps f e h.1, ihl (Var.lift f) h.2.1, ihr (Var.lift f) h.2.2⟩
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      exact ⟨expr_map_id_usesOnlyRightOps f e h.1, ihb (Var.lift f) h.2⟩
  | consumeFirstM _ l _ mk ihp =>
      exact ⟨expr_map_id_usesOnlyRightOps f l h.1, ihp (Var.lift f) h.2.1,
        expr_map_id_usesOnlyRightOps (Var.lift f) mk h.2.2⟩
  | foldM _ l z _ ihg =>
      exact ⟨expr_map_id_usesOnlyRightOps f l h.1, expr_map_id_usesOnlyRightOps f z h.2.1,
        ihg (Var.lift (Var.lift f)) h.2.2⟩

private theorem expr_mapBase_bridgeRight_usesOnlyRightOps {B₁ B₂ : Type} {O₁ : OpSig B₁}
    {O₂ : OpSig B₂} {aIn₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {aOut₁ : Ty B₁} {cCastIn cCastOut : ℕ}
    {Γ : List (Ty B₂)} {t : Ty B₂} (e : Expr O₂ Γ t) :
    (e.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁
      cCastIn cCastOut)).UsesOnlyRightOps := by
  induction e with
  | var | unit | bool | nat | none | nil | mEmpty => trivial
  | op o _ ih => exact ⟨⟨o, rfl⟩, ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb
  | take _ _ iha ihb | appendL _ _ iha ihb | findB _ _ iha ihb | anyB _ _ iha ihb
  | mapB _ _ iha ihb => exact ⟨iha, ihb⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | caseList _ _ _ iha ihb ihc | foldrB _ _ _ iha ihb ihc | whileB _ _ _ iha ihb ihc =>
      exact ⟨iha, ihb, ihc⟩
  | mGet _ _ _ _ iheq ihlt ihm ihk => exact ⟨iheq, ihlt, ihm, ihk⟩
  | mSet _ _ _ _ _ iheq ihlt ihm ihk ihv => exact ⟨iheq, ihlt, ihm, ihk, ihv⟩

private theorem comp_mapBase_bridgeRight_usesOnlyRightOps {B₁ B₂ : Type} {O₁ : OpSig B₁}
    {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {aIn₁ : Ty B₁} {rIn₂ out₂ : Ty B₂}
    {aOut₁ : Ty B₁} {cCastIn cCastOut : ℕ} {Γ : List (Ty B₂)} {t : Ty B₂}
    (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) :
    (c.mapBase (HeteroSigHom.bridgeRight O₁ O₂ I₁ X₂ aIn₁ rIn₂ out₂ aOut₁
      cCastIn cCastOut)).UsesOnlyRightOps := by
  induction c with
  | ret e | sample _ e => exact expr_mapBase_bridgeRight_usesOnlyRightOps e
  | query g _ => exact g.elim
  | bind _ _ ihc ihk => exact ⟨ihc, ihk⟩
  | ite b _ _ ihc ihd => exact ⟨expr_mapBase_bridgeRight_usesOnlyRightOps b, ihc, ihd⟩
  | caseOpt e _ _ ihn ihs => exact ⟨expr_mapBase_bridgeRight_usesOnlyRightOps e, ihn, ihs⟩
  | caseSum e _ _ ihl ihr => exact ⟨expr_mapBase_bridgeRight_usesOnlyRightOps e, ihl, ihr⟩
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      exact ⟨expr_mapBase_bridgeRight_usesOnlyRightOps e, ihb⟩
  | consumeFirstM _ l _ mk ihp =>
      exact ⟨expr_mapBase_bridgeRight_usesOnlyRightOps l, ihp,
        expr_mapBase_bridgeRight_usesOnlyRightOps mk⟩
  | foldM _ l z _ ihg =>
      exact ⟨expr_mapBase_bridgeRight_usesOnlyRightOps l,
        expr_mapBase_bridgeRight_usesOnlyRightOps z, ihg⟩

/-- Semantic invariance for `Expr.UsesOnlyRightOps`: any two interpretations of `OpSig.sumBridge`
that agree on `BridgeOp.right` evaluate every right-only expression identically (independent of
left or boundary-cast interpretations). -/
theorem Expr.UsesOnlyRightOps.eval_eq {B₁ B₂ : Type} {S : SortInterp (B₁ ⊕ B₂)}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂}
    {cCastIn cCastOut : ℕ}
    {OI₁ OI₂ : OpsInterp S (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)}
    (hRight : ∀ o₂ x, OI₁.eval (.right o₂) x = OI₂.eval (.right o₂) x)
    {Γ : List (Ty (B₁ ⊕ B₂))} {t : Ty (B₁ ⊕ B₂)}
    {e : Expr (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) Γ t}
    (h : e.UsesOnlyRightOps) (ρ : Env S Γ) :
    e.eval OI₁ ρ = e.eval OI₂ ρ := by
  induction e with
  | var | unit | bool | nat | none | nil | mEmpty => rfl
  | op o _ ih =>
      obtain ⟨⟨o₂, rfl⟩, ha⟩ := h
      simp only [Expr.eval, ih ha ρ, hRight]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih => simp only [Expr.eval, ih h ρ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ iha ihb =>
      simp only [Expr.eval, iha h.1 ρ, ihb h.2 ρ]
  | letE _ _ iha ihb => simp only [Expr.eval, iha h.1 ρ, ihb h.2]
  | ite a _ _ iha ihb ihc =>
      simp only [Expr.eval, iha h.1 ρ]
      cases a.eval OI₂ ρ <;> simp only [ihb h.2.1 ρ, ihc h.2.2 ρ, Bool.false_eq_true, ↓reduceIte]
  | caseOpt a _ _ iha ihb ihc =>
      simp only [Expr.eval, iha h.1 ρ]
      cases a.eval OI₂ ρ with
      | none => exact ihb h.2.1 ρ
      | some x => exact ihc h.2.2 (.cons x ρ)
  | caseSum a _ _ iha ihb ihc =>
      simp only [Expr.eval, iha h.1 ρ]
      cases a.eval OI₂ ρ with
      | inl x => exact ihb h.2.1 (.cons x ρ)
      | inr y => exact ihc h.2.2 (.cons y ρ)
  | caseList a _ _ iha ihb ihc =>
      simp only [Expr.eval, iha h.1 ρ]
      cases a.eval OI₂ ρ with
      | nil => exact ihb h.2.1 ρ
      | cons hd tl => exact ihc h.2.2 (.cons hd (.cons tl ρ))
  | findB _ _ iha ihb =>
      simp only [Expr.eval, iha h.1 ρ]
      exact congrArg (List.find? · _) (funext fun x => ihb h.2 (.cons x ρ))
  | anyB _ _ iha ihb =>
      simp only [Expr.eval, iha h.1 ρ]
      exact congrArg (List.any _ ·) (funext fun x => ihb h.2 (.cons x ρ))
  | mapB _ _ iha ihb =>
      simp only [Expr.eval, iha h.1 ρ]
      exact congrArg (List.map · _) (funext fun x => ihb h.2 (.cons x ρ))
  | foldrB _ _ _ iha ihb ihc =>
      simp only [Expr.eval, iha h.1 ρ, ihb h.2.1 ρ]
      exact congrArg (fun f => List.foldr f _ _) (funext fun a => funext fun b =>
        ihc h.2.2 (.cons a (.cons b ρ)))
  | whileB _ _ _ iha ihb ihc =>
      simp only [Expr.eval, iha h.1 ρ, ihb h.2.1 ρ]
      exact congrArg (fun f => whileEval f _ _) (funext fun x => ihc h.2.2 (.cons x ρ))
  | mGet _ _ _ _ iheq _ ihm ihk =>
      have heqFn : ∀ x y, _ = _ := fun x y => iheq h.1 (.cons x (.cons y .nil))
      simp only [Expr.eval, ihm h.2.2.1 ρ, ihk h.2.2.2 ρ, heqFn]
  | mSet _ _ _ _ _ iheq _ ihm ihk ihv =>
      have heqFn : ∀ x y, _ = _ := fun x y => iheq h.1 (.cons x (.cons y .nil))
      simp only [Expr.eval, ihm h.2.2.1 ρ, ihk h.2.2.2.1 ρ, ihv h.2.2.2.2 ρ, heqFn]

/-- Semantic invariance for `Comp.UsesOnlyRightOps`: any two interpretations of `OpSig.sumBridge`
that agree on `BridgeOp.right` evaluate every right-only computation identically (independent of
left or boundary-cast interpretations). -/
theorem Comp.UsesOnlyRightOps.eval_eq {B₁ B₂ : Type} {S : SortInterp (B₁ ⊕ B₂)}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I : IfaceSig (B₁ ⊕ B₂)} {ι : Type} {T : OracleSpec ι}
    {aIn₁ aOut₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {OI₁ OI₂ : OpsInterp S (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)}
    (hRight : ∀ o₂ x, OI₁.eval (.right o₂) x = OI₂.eval (.right o₂) x)
    (II : IfaceInterp S I T) {Γ : List (Ty (B₁ ⊕ B₂))} {t : Ty (B₁ ⊕ B₂)}
    {c : Comp (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) I Γ t}
    (h : c.UsesOnlyRightOps) (ρ : Env S Γ) :
    c.eval OI₁ II ρ = c.eval OI₂ II ρ := by
  induction c with
  | ret e | sample _ e | query _ e =>
      have he := Expr.UsesOnlyRightOps.eval_eq hRight h ρ
      simp only [Comp.eval]
      rw [he]
  | bind _ _ ihc ihk =>
      simp only [Comp.eval, ihc h.1 ρ]
      exact congrArg (_ >>= ·) (funext fun x => ihk h.2 (.cons x ρ))
  | ite b _ _ ihc ihd =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      cases b.eval OI₂ ρ <;> simp only [ihc h.2.1 ρ, ihd h.2.2 ρ, Bool.false_eq_true, ↓reduceIte]
  | caseOpt e _ _ ihn ihs =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      cases e.eval OI₂ ρ with
      | none => exact ihn h.2.1 ρ
      | some a => exact ihs h.2.2 (.cons a ρ)
  | caseSum e _ _ ihl ihr =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      cases e.eval OI₂ ρ with
      | inl a => exact ihl h.2.1 (.cons a ρ)
      | inr b => exact ihr h.2.2 (.cons b ρ)
  | iter n e _ ihb =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      exact congrArg (fun f => OracleComp.iterate n f (e.eval OI₂ ρ))
        (funext fun x => ihb h.2 (.cons x ρ))
  | findM K l _ ihp =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      exact congrArg (List.findM? · (List.take K (l.eval OI₂ ρ)))
        (funext fun x => ihp h.2 (.cons x ρ))
  | anyM K l _ ihp =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      exact congrArg (List.anyM · (List.take K (l.eval OI₂ ρ)))
        (funext fun x => ihp h.2 (.cons x ρ))
  | mapM K l _ ihp =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      exact congrArg (List.mapM · (List.take K (l.eval OI₂ ρ)))
        (funext fun x => ihp h.2 (.cons x ρ))
  | consumeFirstM K l _ mk ihp =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ]
      exact congrArg₂ (fun f g => consumeFirstML f g (List.take K (l.eval OI₂ ρ)))
        (funext fun x => ihp h.2.1 (.cons x ρ))
        (funext fun x => Expr.UsesOnlyRightOps.eval_eq hRight h.2.2 (.cons x ρ))
  | foldM K l z _ ihg =>
      simp only [Comp.eval, Expr.UsesOnlyRightOps.eval_eq hRight h.1 ρ,
        Expr.UsesOnlyRightOps.eval_eq hRight h.2.1 ρ]
      exact congrArg (fun f => List.foldlM f (z.eval OI₂ ρ) (List.take K (l.eval OI₂ ρ)))
        (funext fun acc => funext fun x => ihg h.2.2 (.cons x (.cons acc ρ)))

/-- Lifts an outer `CostedRed` over `(O₁, I₁)` into the heterogeneous bridge signature, inserting
`BridgeOp.castIn` on its adversary input and `BridgeOp.castOut` on its adversary output. -/
@[expose] def CostedRed.liftBridgeLeftCast {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁}
    (R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁)
    (X₂ : SampSig B₂) (rIn₂ out₂ : Ty B₂) (cCastIn cCastOut : ℕ := 0) :
    CostedRed (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
      (I₁.sumCoinOnly X₂) .unit .unit
      (rIn₁.mapBase .inl) (rIn₂.mapBase .inr) (out₂.mapBase .inr) (out₁.mapBase .inl) :=
  let hL := HeteroSigHom.bridgeLeft O₁ O₂ I₁ X₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  let O := OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  let initL : Comp O (I₁.sumCoinOnly X₂) [rIn₁.mapBase .inl]
      (.prod (aIn₁.mapBase .inl) (R_out.σ.mapBase .inl)) := R_out.init.mapBase hL
  let finishL : Comp O (I₁.sumCoinOnly X₂) [R_out.σ.mapBase .inl, aOut₁.mapBase .inl]
      (out₁.mapBase .inl) := R_out.finish.mapBase hL
  { σ := R_out.σ.mapBase .inl
    init :=
      .bind initL (
      .ret (.pair (Expr.op (O := O) .castIn (.fst .v0)) (.snd .v0)))
    handle := R_out.handle.mapBase hL
    finish :=
      .bind (.ret (Expr.op (O := O) .castOut .v1)) (
      finishL.rename (Var.sub2 (.succ .zero) .zero)) }

/-- Lifts an inner coin-only `CostedRed` over `(O₂, IfaceSig.coinOnly X₂)` into the heterogeneous
bridge signature. -/
@[expose] def CostedRed.liftBridgeRight {B₁ B₂ : Type} {O₂ : OpSig B₂}
    {X₂ : SampSig B₂} {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂}
    (R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂)
    (O₁ : OpSig B₁) (I₁ : IfaceSig B₁) (aIn₁ aOut₁ : Ty B₁) (cCastIn cCastOut : ℕ := 0) :
    CostedRed (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
      (I₁.sumCoinOnly X₂)
      (qTy₂.mapBase .inr) (rTy₂.mapBase .inr)
      (rIn₂.mapBase .inr) (aIn₂.mapBase .inr) (aOut₂.mapBase .inr) (out₂.mapBase .inr) :=
  let hR := HeteroSigHom.bridgeRight O₁ O₂ I₁ X₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  { σ := R_in.σ.mapBase .inr
    init := R_in.init.mapBase hR
    handle := R_in.handle.mapBase hR
    finish := R_in.finish.mapBase hR }

/-- Heterogeneous precomposition combining an outer `(O₁, I₁)` reduction `R_out` over `B₁` with an
inner coin-only `(O₂, IfaceSig.coinOnly X₂)` reduction `R_in` over `B₂` into the bridge signature
`(OpSig.sumBridge ..., I₁.sumCoinOnly X₂)`, delegating directly to `CostedRed.precompose`. -/
@[expose] def CostedRed.precomposeSum {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁}
    {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂}
    (R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁)
    (R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂)
    (cCastIn cCastOut : ℕ := 0) :
    CostedRed (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)
      (I₁.sumCoinOnly X₂)
      (qTy₂.mapBase .inr) (rTy₂.mapBase .inr)
      (rIn₁.mapBase .inl) (aIn₂.mapBase .inr) (aOut₂.mapBase .inr) (out₁.mapBase .inl) :=
  (R_out.liftBridgeLeftCast X₂ rIn₂ out₂ cCastIn cCastOut).precompose
    (R_in.liftBridgeRight O₁ I₁ aIn₁ aOut₁ cCastIn cCastOut)

/-- Syntactic description-size glue overhead added by `CostedRed.precomposeSum` (for cast op-sizes
`szCastIn`, `szCastOut`). -/
@[expose] def CostedRed.precomposeSumSizeOverhead (szCastIn szCastOut : ℕ) : ℕ :=
  CostedRed.precomposeSizeOverhead + szCastIn + szCastOut + 12

/-- Static init+finish cost glue overhead added by `CostedRed.precomposeSum`. -/
@[expose] def CostedRed.precomposeSumInitFinishOverhead (cCastIn cCastOut : ℕ) : ℕ :=
  CostedRed.precomposeInitFinishOverhead + cCastIn + cCastOut + 12

/-- Semantic transport for `CostedRed.liftBridgeRight`: running `R_in.liftBridgeRight` over
`OpsInterp.sumBridge` and `II₁.sumCoinOnly SI₂` equals `R_in.run` forwarded through `II₁.fwdU`,
mapped via `SortEmbed.inr`. -/
theorem CostedRed.liftBridgeRight_run_eq {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂}
    {ι : Type} {T : OracleSpec ι}
    {aIn₁ aOut₁ : Ty B₁} {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    (R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (II₁ : IfaceInterp S₁ I₁ T) (SI₂ : SampInterp S₂ X₂)
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S₂ qTy₂ rTy₂ ASpec κ)
    (A : aIn₂.denote S₂ → OracleComp ASpec (aOut₂.denote S₂)) (m : rIn₂.denote S₂) :
    (R_in.liftBridgeRight O₁ I₁ aIn₁ aOut₁ cCastIn cCastOut).run
        (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
        (II₁.sumCoinOnly SI₂) (C.mapBase (SortEmbed.inr S₁ S₂))
        (fun a => (SortEmbed.inr S₁ S₂).toVal aOut₂ <$> A ((SortEmbed.inr S₁ S₂).ofVal aIn₂ a))
        ((SortEmbed.inr S₁ S₂).toVal rIn₂ m) =
      (SortEmbed.inr S₁ S₂).toVal out₂ <$> OracleComp.interpret II₁.fwdU
        (R_in.run OI₂ (IfaceInterp.coinOnly SI₂) C A m) := by
  let embR := SortEmbed.inr S₁ S₂
  let OIB := OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut
  let IIB := II₁.sumCoinOnly SI₂
  let II₂ := IfaceInterp.ofCoinForwarder II₁.fwdU SI₂
  let hR := HeteroSigHom.bridgeRight O₁ O₂ I₁ X₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  have hMapR : ∀ {Γ t} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) (ρ : Env S₂ Γ),
      (c.mapBase hR).eval OIB IIB (embR.toEnv ρ) = embR.toVal t <$> c.eval OI₂ II₂ ρ :=
    Comp.mapBase_eval embR hR OI₂ OIB II₂ IIB (OpsInterp.sumBridge_eval_right OI₁ OI₂ fIn fOut) rfl
      (fun s x => congrArg (embR.toVal (X₂.sTy s) <$> SI₂.samp s ·) (embR.ofVal_toVal _ x))
      (fun g => g.elim)
  have hInterpRun : OracleComp.interpret II₁.fwdU
      (R_in.run OI₂ (IfaceInterp.coinOnly SI₂) C A m) = R_in.run OI₂ II₂ C A m := by
    unfold CostedRed.run
    rw [OracleComp.interpret_bind, ← Comp.eval_ofCoinForwarder]
    refine congrArg (_ >>= ·) (funext fun ⟨a, s⟩ => ?_)
    rw [OracleComp.interpret_bind]
    have hHand : (fun q st => OracleComp.interpret II₁.fwdU
          (handlerImpl OI₂ (IfaceInterp.coinOnly SI₂) C R_in.handle q st)) =
        handlerImpl OI₂ II₂ C R_in.handle := by
      funext q st
      cases hcls : C.classify q with
      | coin n ret =>
          simp only [handlerImpl, hcls, StateT.lift, IfaceInterp.coinOnly,
            IfaceInterp.ofCoinForwarder, II₂, map_eq_bind_pure_comp, bind_assoc, pure_bind,
            Function.comp_apply, OracleComp.interpret_bind, OracleComp.interpret_pure,
            ProbComp.unifFin, OracleComp.interpret_query]
      | game k qVal decAns =>
          simp only [handlerImpl, hcls, StateT.mk, II₂, Comp.eval_ofCoinForwarder,
            OracleComp.interpret_bind, OracleComp.interpret_pure]
    rw [OracleComp.map_run_interpret
      (.mk' (OracleComp.interpret_pure II₁.fwdU) (OracleComp.interpret_bind II₁.fwdU))
      (handlerImpl OI₂ (IfaceInterp.coinOnly SI₂) C R_in.handle) (A a) s, hHand]
    exact congrArg (_ >>= ·) (funext fun ⟨b, s'⟩ => (Comp.eval_ofCoinForwarder ..).symm)
  have hStateMap : ∀ (oa : OracleComp ASpec (aOut₂.denote S₂)) (s : R_in.σ.denote S₂),
      (OracleComp.interpret (handlerImpl OIB IIB (C.mapBase embR) (R_in.handle.mapBase hR))
        oa).run (embR.toVal R_in.σ s) =
      Prod.map id (embR.toVal R_in.σ) <$>
        (OracleComp.interpret (handlerImpl OI₂ II₂ C R_in.handle) oa).run s := by
    intro oa
    induction oa using OracleComp.induction with
    | pure b => exact fun _ => rfl
    | query_bind q cont ih =>
        intro s
        rw [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
          OracleComp.run_interpret_query, OracleComp.run_interpret_bind,
          OracleComp.run_interpret_query, map_bind]
        cases hcls : C.classify q with
        | coin n ret =>
            rw [show handlerImpl OIB IIB (C.mapBase embR) (R_in.handle.mapBase hR) q
                  (embR.toVal R_in.σ s) = II₁.fwdU n >>= fun u => pure (ret u, embR.toVal R_in.σ s)
                by simp only [handlerImpl, GameCodec.mapBase, hcls, StateT.lift, IIB,
                  IfaceInterp.sumCoinOnly, map_eq_bind_pure_comp, bind_assoc, pure_bind,
                  Function.comp_apply],
              show handlerImpl OI₂ II₂ C R_in.handle q s = II₁.fwdU n >>= fun u => pure (ret u, s)
                by simp only [handlerImpl, hcls, StateT.lift, II₂, map_eq_bind_pure_comp,
                  bind_assoc, pure_bind, Function.comp_apply],
              bind_assoc, bind_assoc]
            exact congrArg (II₁.fwdU n >>= ·) (funext fun u => by
              simpa only [pure_bind] using ih (ret u) s)
        | game k qVal decAns =>
            rw [show handlerImpl OIB IIB (C.mapBase embR) (R_in.handle.mapBase hR) q
                  (embR.toVal R_in.σ s) =
                  (R_in.handle.mapBase hR).eval OIB IIB (embR.toEnv (.cons s (.cons qVal .nil))) >>=
                    fun p => pure (decAns (embR.ofVal rTy₂ p.1), p.2)
                by
                  simp only [handlerImpl, GameCodec.mapBase, hcls, StateT.mk, SortEmbed.toEnv]
                  rfl,
              show handlerImpl OI₂ II₂ C R_in.handle q s =
                  R_in.handle.eval OI₂ II₂ (.cons s (.cons qVal .nil)) >>=
                    fun p => pure (decAns p.1, p.2)
                by simp only [handlerImpl, hcls, StateT.mk],
              hMapR R_in.handle (.cons s (.cons qVal .nil)), bind_map_left, bind_assoc, bind_assoc]
            refine congrArg (_ >>= ·) (funext fun (p : rTy₂.denote S₂ × R_in.σ.denote S₂) => ?_)
            simpa only [pure_bind, SortEmbed.toVal, SortEmbed.ofVal_toVal] using ih (decAns p.1) p.2
  rw [hInterpRun]
  unfold CostedRed.run
  dsimp only [CostedRed.liftBridgeRight]
  refine (congrArg (· >>= _) (hMapR R_in.init (.cons m .nil))).trans ?_
  refine Eq.trans (bind_map_left _ _ _) (Eq.trans ?_ (map_bind _ _ _).symm)
  refine congrArg (_ >>= ·) (funext fun ⟨a, s⟩ => ?_)
  simp only [embR, SortEmbed.toVal, SortEmbed.ofVal_toVal]
  have hF : (OracleComp.interpret (handlerImpl OIB IIB (C.mapBase embR) (R_in.handle.mapBase hR))
        (embR.toVal aOut₂ <$> A a)).run (embR.toVal R_in.σ s) =
      Prod.map (embR.toVal aOut₂) (embR.toVal R_in.σ) <$>
        (OracleComp.interpret (handlerImpl OI₂ II₂ C R_in.handle) (A a)).run s := by
    rw [OracleComp.run_interpret_map, hStateMap (A a) s, Functor.map_map]
    rfl
  refine (congrArg (· >>= _) hF).trans ?_
  refine Eq.trans (bind_map_left _ _ _) (Eq.trans ?_ (map_bind _ _ _).symm)
  exact congrArg (_ >>= ·) (funext fun ⟨b, s'⟩ => hMapR R_in.finish (.cons s' (.cons b .nil)))

/-- Exact semantic composition for `CostedRed.precomposeSum`: running `R_out.precomposeSum R_in`
over `OpsInterp.sumBridge OI₁ OI₂ fIn fOut` executes `R_out.init`, applies `fIn`, runs
`R_in.run` forwarded through `II₁.fwdU`, applies `fOut`, and runs `R_out.finish`. -/
theorem CostedRed.precomposeSum_run_eq {B₁ B₂ : Type} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂}
    {ι : Type} {T : OracleSpec ι}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁} {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂}
    {cCastIn cCastOut : ℕ}
    (R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁)
    (R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (II₁ : IfaceInterp S₁ I₁ T) (SI₂ : SampInterp S₂ X₂)
    (fIn : aIn₁.denote S₁ → rIn₂.denote S₂) (fOut : out₂.denote S₂ → aOut₁.denote S₁)
    {α : Type} {ASpec : OracleSpec α} {κ : Type} (C : GameCodec S₂ qTy₂ rTy₂ ASpec κ)
    (A : aIn₂.denote S₂ → OracleComp ASpec (aOut₂.denote S₂)) (x : rIn₁.denote S₁) :
    (R_out.precomposeSum R_in cCastIn cCastOut).run
        (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
        (II₁.sumCoinOnly SI₂) (C.mapBase (SortEmbed.inr S₁ S₂))
        (fun a => (SortEmbed.inr S₁ S₂).toVal aOut₂ <$> A ((SortEmbed.inr S₁ S₂).ofVal aIn₂ a))
        ((SortEmbed.inl S₁ S₂).toVal rIn₁ x) =
      (SortEmbed.inl S₁ S₂).toVal out₁ <$> (do
        let (m, sOut) ← R_out.init.eval OI₁ II₁ (.cons x .nil)
        let o ← OracleComp.interpret II₁.fwdU
          (R_in.run OI₂ (IfaceInterp.coinOnly SI₂) C A (fIn m))
        R_out.finish.eval OI₁ II₁ (.cons sOut (.cons (fOut o) .nil))) := by
  let embL := SortEmbed.inl S₁ S₂
  let embR := SortEmbed.inr S₁ S₂
  let OIB := OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut
  let IIB := II₁.sumCoinOnly SI₂
  rw [CostedRed.precomposeSum, CostedRed.precompose_run_eq]
  have hMapL : ∀ {Γ t} (c : Comp O₁ I₁ Γ t) (ρ : Env S₁ Γ),
      (c.mapBase (HeteroSigHom.bridgeLeft O₁ O₂ I₁ X₂ aIn₁ rIn₂ out₂ aOut₁
        cCastIn cCastOut)).eval OIB IIB (embL.toEnv ρ) =
      embL.toVal t <$> c.eval OI₁ II₁ ρ := fun c ρ =>
    Comp.mapBase_eval embL _ OI₁ OIB II₁ IIB
      (fun _ _ => by simp only [OIB, OpsInterp.sumBridge, HeteroSigHom.bridgeLeft,
        HeteroOpHom.bridgeLeft, embL, SortEmbed.ofVal_toVal]) rfl
      (fun _ _ => by simp only [IIB, IfaceInterp.sumCoinOnly, SampInterp.sumHetero,
        HeteroSigHom.bridgeLeft, embL, SortEmbed.ofVal_toVal]; rfl)
      (fun _ _ => by
        simp only [IIB, IfaceInterp.sumCoinOnly, HeteroSigHom.bridgeLeft, id_eq, embL]
        rw [SortEmbed.ofVal_toVal]
        simp only [map_eq_bind_pure_comp, bind_assoc]; rfl) c ρ
  have hInit := hMapL R_out.init (.cons x .nil)
  simp only [CostedRed.liftBridgeLeftCast, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get,
    pure_bind, bind_assoc]
  refine (congrArg (· >>= _) hInit).trans ?_
  refine Eq.trans (bind_map_left _ _ _) (Eq.trans ?_ (map_bind _ _ _).symm)
  refine congrArg (_ >>= ·) (funext fun ⟨m, sOut⟩ => ?_)
  have hCastIn : OIB.eval BridgeOp.castIn
      ((Env.cons (embL.toVal (aIn₁.prod R_out.σ) (m, sOut))
        (Env.cons (embL.toVal rIn₁ x) .nil)).get .zero).1 = embR.toVal rIn₂ (fIn m) := by
    change embR.toVal rIn₂ (fIn (embL.ofVal aIn₁ (embL.toVal aIn₁ m))) = embR.toVal rIn₂ (fIn m)
    rw [SortEmbed.ofVal_toVal]
  have hMid := (congrArg ((R_in.liftBridgeRight O₁ I₁ aIn₁ aOut₁ cCastIn cCastOut).run OIB IIB
      (C.mapBase embR) (fun a => embR.toVal aOut₂ <$> A (embR.ofVal aIn₂ a))) hCastIn).trans
    (CostedRed.liftBridgeRight_run_eq (cCastIn := cCastIn) (cCastOut := cCastOut)
      R_in OI₁ OI₂ II₁ SI₂ fIn fOut C A (fIn m))
  refine (congrArg (· >>= _) hMid).trans ?_
  refine Eq.trans (bind_map_left _ _ _) (Eq.trans ?_ (map_bind _ _ _).symm)
  refine congrArg (_ >>= ·) (funext fun o => ?_)
  have hCastOut : OIB.eval BridgeOp.castOut
      ((Env.cons (embL.toVal (aIn₁.prod R_out.σ) (m, sOut)).2
        (Env.cons (embR.toVal out₂ o) .nil)).get (.succ .zero)) = embL.toVal aOut₁ (fOut o) := by
    change embL.toVal aOut₁ (fOut (embR.ofVal out₂ (embR.toVal out₂ o))) = embL.toVal aOut₁ (fOut o)
    rw [SortEmbed.ofVal_toVal]
  refine (Comp.rename_eval OIB IIB _ _ (ρ := embL.toEnv (.cons sOut (.cons (fOut o) .nil)))
      ?_).trans (hMapL R_out.finish (.cons sOut (.cons (fOut o) .nil)))
  intro _ v
  cases v with
  | zero => rfl
  | succ v' => cases v' with | zero => exact hCastOut | succ v'' => exact nomatch v''

/-- Contract preservation for `CostedRed.liftBridgeLeftCast`: lifting an outer reduction adds
`szCastIn + szCastOut + 12` to description size and `cCastIn + cCastOut + 12` to static init+finish
cost, while preserving `queryOutMap`. -/
theorem CostedRed.liftBridgeLeftCast_meetsContract {B₁ B₂ : Type} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂}
    {ι : Type} {T : OracleSpec ι}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁} {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁}
    {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {II₁ : IfaceInterp S₁ I₁ T} {SI₂ : SampInterp S₂ X₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    (hOIB : (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      OI₁ OI₂ fIn fOut).SizeHonest)
    (hIIB : (II₁.sumCoinOnly SI₂).SizeHonest)
    {uCost : ℕ} {opSz₁ : O₁.Op → ℕ} {opSz₂ : O₂.Op → ℕ} {szCastIn szCastOut : ℕ}
    {m : ℕ} {tKind : I₁.Tag → Fin m} {rcOut : ResourceContract 0 m}
    (hOut : R_out.MeetsContract OI₁ II₁ uCost opSz₁
      (GameCodec.probComp S₁) Empty.elim tKind rcOut) :
    (R_out.liftBridgeLeftCast (O₂ := O₂) X₂ rIn₂ out₂ cCastIn cCastOut).MeetsContract
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      (II₁.sumCoinOnly SI₂) uCost (BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut)
      (GameCodec.probComp (S₁.sum S₂)) Empty.elim tKind
      ⟨rcOut.descSizeCap + szCastIn + szCastOut + 12,
       fun qK qC => rcOut.stepBudget qK qC + cCastIn + cCastOut + 12,
       rcOut.queryOutMap⟩ := by
  let hL := HeteroSigHom.bridgeLeft O₁ O₂ I₁ X₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  let O := OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  let opSzB := BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut
  let initL : Comp O (I₁.sumCoinOnly X₂) [rIn₁.mapBase .inl]
      (.prod (aIn₁.mapBase .inl) (R_out.σ.mapBase .inl)) := R_out.init.mapBase hL
  let finishL : Comp O (I₁.sumCoinOnly X₂) [R_out.σ.mapBase .inl, aOut₁.mapBase .inl]
      (out₁.mapBase .inl) := R_out.finish.mapBase hL
  let renFin : Comp O (I₁.sumCoinOnly X₂) [aOut₁.mapBase .inl, R_out.σ.mapBase .inl,
      out₂.mapBase .inr] (out₁.mapBase .inl) := finishL.rename (Var.sub2 (.succ .zero) .zero)
  refine ⟨⟨⟨R_out.init.mapBase_isStatic hL hOut.isStatic.init, ⟨trivial, trivial⟩⟩,
      R_out.handle.mapBase_isStatic hL hOut.isStatic.handle,
      ⟨trivial, Comp.rename_isStatic _ _ (R_out.finish.mapBase_isStatic hL hOut.isStatic.finish)⟩⟩,
    ?_, hOIB, hIIB, ?_, ?_⟩
  · have h1 : initL.size opSzB = R_out.init.size opSz₁ :=
      Comp.mapBase_size hL opSz₁ opSzB (fun _ => rfl) R_out.init
    have h2 : (R_out.handle.mapBase hL).size opSzB = R_out.handle.size opSz₁ :=
      Comp.mapBase_size hL opSz₁ opSzB (fun _ => rfl) R_out.handle
    have h3 : renFin.size opSzB = R_out.finish.size opSz₁ :=
      (Comp.rename_size opSzB _ finishL).trans
        (Comp.mapBase_size hL opSz₁ opSzB (fun _ => rfl) R_out.finish)
    have hsz := hOut.size_le
    simp only [CostedRed.liftBridgeLeftCast, CostedRed.size, Comp.size, Expr.size, Expr.v0,
      Expr.v1] at hsz ⊢
    change initL.size opSzB + (1 + 1 + opSzB .castIn + 1 + (1 + 1) + 1 + 1) + 1 +
        (R_out.handle.mapBase hL).size opSzB +
        (1 + opSzB .castOut + 1 + 1 + renFin.size opSzB + 1) ≤ _
    rw [h1, h2, h3]
    simp only [opSzB, BridgeOp.opSize]
    omega
  · obtain ⟨_, _, hB⟩ := hOut.stepBudget
    refine ⟨Fin.elim0, fun _ _ k => k.elim, fun qK qC => ?_⟩
    have h1 : initL.cost = R_out.init.cost :=
      Comp.mapBase_cost hL (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) R_out.init
    have h2 : renFin.cost = R_out.finish.cost :=
      (Comp.rename_cost _ finishL).trans
        (Comp.mapBase_cost hL (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) R_out.finish)
    have hB' := hB qK qC
    simp only [CostedRed.liftBridgeLeftCast, CostedRed.totalCostByKind, GameCodec.probComp,
      Finset.univ_eq_empty, Finset.sum_empty, Comp.cost, Expr.cost, Expr.v0, Expr.v1] at hB' ⊢
    change initL.cost + (1 + 1 + O.cost .castIn + 1 + (1 + 1) + 1 + 1) + 1 + qC * uCost + 0 +
        (1 + O.cost .castOut + 1 + 1 + renFin.cost + 1) ≤ _
    rw [h1, h2]
    simp only [O, OpSig.sumBridge]
    omega
  · intro j
    obtain ⟨_, _, hQ⟩ := hOut.queryBudget j
    refine ⟨Fin.elim0, fun _ _ k => k.elim, fun qK => ?_⟩
    let wJ : (I₁.sumCoinOnly X₂).Tag → ℕ := fun g => if tKind g = j then 1 else 0
    have h1 : initL.queries wJ (fun _ => 0) =
        R_out.init.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) :=
      Comp.mapBase_queries hL wJ (fun _ => 0) R_out.init
    have h2 : renFin.queries wJ (fun _ => 0) =
        R_out.finish.queries (fun g => if tKind g = j then 1 else 0) (fun _ => 0) :=
      (Comp.rename_queries wJ (fun _ => 0) _ finishL).trans
        (Comp.mapBase_queries hL wJ (fun _ => 0) R_out.finish)
    have hQ' := hQ qK
    simp only [CostedRed.liftBridgeLeftCast, CostedRed.totalQueriesByKind, Finset.univ_eq_empty,
      Finset.sum_empty, Comp.queries] at hQ' ⊢
    change initL.queries wJ (fun _ => 0) + 0 + 0 + (0 + renFin.queries wJ (fun _ => 0)) ≤ _
    rw [h1, h2]
    omega

/-- Contract preservation for `CostedRed.liftBridgeRight`: lifting a coin-only inner reduction
preserves `descSizeCap` and `stepBudget` exactly and emits zero outer target queries. -/
theorem CostedRed.liftBridgeRight_meetsContract {B₁ B₂ : Type} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂}
    {ι : Type} {T : OracleSpec ι}
    {aIn₁ aOut₁ : Ty B₁} {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂}
    {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {II₁ : IfaceInterp S₁ I₁ T} {SI₂ : SampInterp S₂ X₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    (hOIB : (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut)
      OI₁ OI₂ fIn fOut).SizeHonest)
    (hIIB : (II₁.sumCoinOnly SI₂).SizeHonest)
    {uCost : ℕ} {opSz₁ : O₁.Op → ℕ} {opSz₂ : O₂.Op → ℕ} {szCastIn szCastOut : ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S₂ qTy₂ rTy₂ ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I₁.Tag → Fin m} {rcIn : ResourceContract n 0}
    (hIn : R_in.MeetsContract OI₂ (IfaceInterp.coinOnly SI₂) uCost opSz₂ C kind Empty.elim rcIn) :
    (R_in.liftBridgeRight O₁ I₁ aIn₁ aOut₁ cCastIn cCastOut).MeetsContract
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      (II₁.sumCoinOnly SI₂) uCost (BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut)
      (C.mapBase (SortEmbed.inr S₁ S₂)) kind tKind
      ⟨rcIn.descSizeCap, rcIn.stepBudget, fun _ _ => 0⟩ := by
  let OIB := OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut
  let hR := HeteroSigHom.bridgeRight O₁ O₂ I₁ X₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut
  refine ⟨⟨R_in.init.mapBase_isStatic hR hIn.isStatic.init,
      R_in.handle.mapBase_isStatic hR hIn.isStatic.handle,
      R_in.finish.mapBase_isStatic hR hIn.isStatic.finish⟩,
    ?_, hOIB, hIIB, ?_, ?_⟩
  · have h1 := Comp.mapBase_size hR opSz₂ (BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut)
      (fun _ => rfl) R_in.init
    have h2 := Comp.mapBase_size hR opSz₂ (BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut)
      (fun _ => rfl) R_in.handle
    have h3 := Comp.mapBase_size hR opSz₂ (BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut)
      (fun _ => rfl) R_in.finish
    simp only [hR, Ty.mapBase, List.map] at h1 h2 h3
    simpa only [CostedRed.liftBridgeRight, CostedRed.size, h1, h2, h3] using hIn.size_le
  · obtain ⟨hC, hVC, hB⟩ := hIn.stepBudget
    refine ⟨hC, fun s q k qVal d hcls => ?_, fun qK qC => ?_⟩
    · cases hcls' : C.classify q with
      | coin => simp [GameCodec.mapBase, hcls'] at hcls
      | game k' qVal' decAns' =>
          simp only [GameCodec.mapBase, hcls'] at hcls
          cases hcls
          dsimp only [CostedRed.liftBridgeRight] at s ⊢
          have hca := Comp.mapBase_costAt (SortEmbed.inr S₁ S₂) hR (fun _ => rfl)
            (fun _ => rfl) (fun g => g.elim) OI₂ OIB
            (OpsInterp.sumBridge_eval_right OI₁ OI₂ fIn fOut)
            R_in.handle (.cons ((SortEmbed.inr S₁ S₂).ofVal _ s) (.cons qVal' .nil))
          have hEnv : (SortEmbed.inr S₁ S₂).toEnv
              (.cons ((SortEmbed.inr S₁ S₂).ofVal _ s) (.cons qVal' .nil)) =
              .cons s (.cons ((SortEmbed.inr S₁ S₂).toVal _ qVal') .nil) := by
            simp only [SortEmbed.toEnv, SortEmbed.toVal_ofVal]
          rw [hEnv] at hca
          dsimp only [hR] at hca
          exact hca.trans_le (hVC _ q k qVal' decAns' hcls')
    · have h1 := Comp.mapBase_cost hR (fun _ => rfl) (fun _ => rfl) (fun g => g.elim) R_in.init
      have h2 := Comp.mapBase_cost hR (fun _ => rfl) (fun _ => rfl) (fun g => g.elim) R_in.finish
      simp only [hR, Ty.mapBase, List.map] at h1 h2
      simpa only [CostedRed.liftBridgeRight, CostedRed.totalCostByKind, GameCodec.mapBase,
        h1, h2] using hB qK qC
  · intro j
    let wJ : (I₁.sumCoinOnly X₂).Tag → ℕ := fun g => if tKind g = j then 1 else 0
    have hq0 : ∀ {Γ t} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t),
        (c.mapBase hR).queries wJ (fun _ => 0) = 0 := fun c =>
      (Comp.mapBase_queries hR wJ (fun _ => 0) c).trans
        (Comp.queries_zero_of_zero (wJ ∘ hR.mapTag) ((fun _ => 0) ∘ hR.mapSamp)
          (fun g => g.elim) (fun _ => rfl) c)
    have hqInit := hq0 R_in.init
    have hqHandle := hq0 R_in.handle
    have hqFin := hq0 R_in.finish
    simp only [hR, wJ, Ty.mapBase, List.map] at hqInit hqHandle hqFin
    refine ⟨fun _ => 0, fun _ _ _ _ _ _ =>
        (Comp.queriesAt_le_queries _ _ _ _ _).trans_eq hqHandle, fun _ => ?_⟩
    simp only [CostedRed.liftBridgeRight, CostedRed.totalQueriesByKind, hqInit, hqFin, mul_zero,
      Finset.sum_const_zero, add_zero, le_refl]

/-- Contract composition for heterogeneous `CostedRed.precomposeSum`: given width-preserving
boundary casts (`hfIn`, `hfOut`), an outer `ProbComp`-codec contract `hOut`, a coin-only inner
contract `hIn` sharing the same coin-draw unit cost `uCost`, and arithmetic budget inequalities
(`hSize`, `hStep`, `hQuery`), the precomposed reduction meets `rc` under `OpsInterp.sumBridge`,
`II₁.sumCoinOnly SI₂`, `BridgeOp.opSize`, and `C.mapBase (SortEmbed.inr S₁ S₂)`. -/
theorem CostedRed.precomposeSum_meetsContract {B₁ B₂ : Type} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂}
    {ι : Type} {T : OracleSpec ι}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁} {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂}
    {cCastIn cCastOut : ℕ}
    {R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁}
    {R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂}
    {OI₁ : OpsInterp S₁ O₁} {OI₂ : OpsInterp S₂ O₂}
    {II₁ : IfaceInterp S₁ I₁ T} {SI₂ : SampInterp S₂ X₂}
    {fIn : aIn₁.denote S₁ → rIn₂.denote S₂} {fOut : out₂.denote S₂ → aOut₁.denote S₁}
    (hfIn : ∀ W x, aIn₁.Fits S₁ W x → rIn₂.Fits S₂ W (fIn x))
    (hfOut : ∀ W x, out₂.Fits S₂ W x → aOut₁.Fits S₁ W (fOut x))
    {uCost : ℕ} {opSz₁ : O₁.Op → ℕ} {opSz₂ : O₂.Op → ℕ} {szCastIn szCastOut : ℕ}
    {α : Type} {ASpec : OracleSpec α} {κ : Type} {C : GameCodec S₂ qTy₂ rTy₂ ASpec κ}
    {n m : ℕ} {kind : κ → Fin n} {tKind : I₁.Tag → Fin m}
    {rcOut : ResourceContract 0 m} {rcIn : ResourceContract n 0} {rc : ResourceContract n m}
    (hOut : R_out.MeetsContract OI₁ II₁ uCost opSz₁ (GameCodec.probComp S₁) Empty.elim tKind rcOut)
    (hIn : R_in.MeetsContract OI₂ (IfaceInterp.coinOnly SI₂) uCost opSz₂ C kind Empty.elim rcIn)
    (hSize : rcOut.descSizeCap + rcIn.descSizeCap +
      CostedRed.precomposeSumSizeOverhead szCastIn szCastOut ≤ rc.descSizeCap)
    (hStep : ∀ qKind qCoins,
      rcOut.stepBudget Fin.elim0 0 + rcIn.stepBudget qKind qCoins +
        CostedRed.precomposeSumInitFinishOverhead cCastIn cCastOut +
        ∑ i : Fin n, qKind i * CostedRed.precomposeHandleOverhead ≤ rc.stepBudget qKind qCoins)
    (hQuery : ∀ j qKind, rcOut.queryOutMap j Fin.elim0 ≤ rc.queryOutMap j qKind) :
    (R_out.precomposeSum R_in cCastIn cCastOut).MeetsContract
      (OpsInterp.sumBridge (cCastIn := cCastIn) (cCastOut := cCastOut) OI₁ OI₂ fIn fOut)
      (II₁.sumCoinOnly SI₂) uCost (BridgeOp.opSize opSz₁ opSz₂ szCastIn szCastOut)
      (C.mapBase (SortEmbed.inr S₁ S₂)) kind tKind rc :=
  have hOIB := OpsInterp.sumBridge_sizeHonest (cCastIn := cCastIn) (cCastOut := cCastOut)
    hOut.opsSizeHonest hIn.opsSizeHonest hfIn hfOut
  have hIIB := IfaceInterp.sumCoinOnly_sizeHonest hOut.ifaceSizeHonest hIn.ifaceSizeHonest.1
  CostedRed.precompose_meetsContract
    (CostedRed.liftBridgeLeftCast_meetsContract (opSz₂ := opSz₂) (szCastIn := szCastIn)
      (szCastOut := szCastOut) hOIB hIIB hOut)
    (CostedRed.liftBridgeRight_meetsContract (opSz₁ := opSz₁) (szCastIn := szCastIn)
      (szCastOut := szCastOut) hOIB hIIB hIn)
    (by simp only [CostedRed.precomposeSumSizeOverhead] at hSize ⊢; omega)
    (fun qK qC => by
      have hs := hStep qK qC
      simp only [CostedRed.precomposeSumInitFinishOverhead] at hs ⊢
      omega)
    (fun j qK => by simpa only [add_zero] using hQuery j qK)

/-- Comparator admissibility preservation for `CostedRed.liftBridgeLeftCast` under any compatible
bridge comparator family `keyOrdB`. -/
theorem CostedRed.liftBridgeLeftCast_usesKeyOrd {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁}
    {rIn₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁}
    {keyOrd₁ : (k : Ty B₁) → Option (MapKeyOrd O₁ k)}
    {keyOrdB : (k : Ty (B₁ ⊕ B₂)) →
      Option (MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k)}
    (hOL : ∀ k ko, keyOrd₁ k = some ko →
      keyOrdB (k.mapBase Sum.inl) = some
        ⟨ko.eqE.mapBase (HeteroOpHom.bridgeLeft O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut),
         ko.ltE.mapBase (HeteroOpHom.bridgeLeft O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)⟩)
    (hOut : R_out.UsesKeyOrd keyOrd₁) :
    (R_out.liftBridgeLeftCast (O₂ := O₂) X₂ rIn₂ out₂ cCastIn cCastOut).UsesKeyOrd keyOrdB where
  init := ⟨R_out.init.mapBase_usesKeyOrd _ hOL hOut.init, ⟨trivial, trivial⟩⟩
  handle := R_out.handle.mapBase_usesKeyOrd _ hOL hOut.handle
  finish :=
    ⟨trivial, Comp.rename_usesKeyOrd _ _ (R_out.finish.mapBase_usesKeyOrd _ hOL hOut.finish)⟩

/-- Comparator admissibility preservation for `CostedRed.liftBridgeRight` under any compatible
bridge comparator family `keyOrdB`. -/
theorem CostedRed.liftBridgeRight_usesKeyOrd {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {aIn₁ aOut₁ : Ty B₁}
    {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂}
    {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    {keyOrdB : (k : Ty (B₁ ⊕ B₂)) →
      Option (MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k)}
    (hOR : ∀ k ko, keyOrd₂ k = some ko →
      keyOrdB (k.mapBase Sum.inr) = some
        ⟨ko.eqE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut),
         ko.ltE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)⟩)
    (hIn : R_in.UsesKeyOrd keyOrd₂) :
    (R_in.liftBridgeRight O₁ I₁ aIn₁ aOut₁ cCastIn cCastOut).UsesKeyOrd keyOrdB where
  init := R_in.init.mapBase_usesKeyOrd _ hOR hIn.init
  handle := R_in.handle.mapBase_usesKeyOrd _ hOR hIn.handle
  finish := R_in.finish.mapBase_usesKeyOrd _ hOR hIn.finish

/-- General comparator admissibility preservation for `CostedRed.precomposeSum`: holds for any
bridge comparator family `keyOrdB` compatible with `keyOrd₁` on the left and `keyOrd₂` on the
right, delegating directly to `CostedRed.precompose_usesKeyOrd`. -/
theorem CostedRed.precomposeSum_usesKeyOrd_of_compat {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁}
    {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁}
    {R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂}
    {keyOrd₁ : (k : Ty B₁) → Option (MapKeyOrd O₁ k)}
    {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    {keyOrdB : (k : Ty (B₁ ⊕ B₂)) →
      Option (MapKeyOrd (OpSig.sumBridge O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut) k)}
    (hOL : ∀ k ko, keyOrd₁ k = some ko →
      keyOrdB (k.mapBase Sum.inl) = some
        ⟨ko.eqE.mapBase (HeteroOpHom.bridgeLeft O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut),
         ko.ltE.mapBase (HeteroOpHom.bridgeLeft O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)⟩)
    (hOR : ∀ k ko, keyOrd₂ k = some ko →
      keyOrdB (k.mapBase Sum.inr) = some
        ⟨ko.eqE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut),
         ko.ltE.mapBase (HeteroOpHom.bridgeRight O₁ O₂ aIn₁ rIn₂ out₂ aOut₁ cCastIn cCastOut)⟩)
    (hOut : R_out.UsesKeyOrd keyOrd₁) (hIn : R_in.UsesKeyOrd keyOrd₂) :
    (R_out.precomposeSum R_in cCastIn cCastOut).UsesKeyOrd keyOrdB :=
  CostedRed.precompose_usesKeyOrd
    (CostedRed.liftBridgeLeftCast_usesKeyOrd hOL hOut)
    (CostedRed.liftBridgeRight_usesKeyOrd hOR hIn)

/-- `CostedRed.precomposeSum` preserves comparator admissibility under `liftKeyOrdBridgeRight` when
`R_out` uses no maps (`fun _ => none`) and `R_in` uses `keyOrd₂`. -/
theorem CostedRed.precomposeSum_usesKeyOrd {B₁ B₂ : Type} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁}
    {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    {R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁}
    {R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂}
    {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    (hOut : R_out.UsesKeyOrd (fun _ => none)) (hIn : R_in.UsesKeyOrd keyOrd₂) :
    (R_out.precomposeSum R_in cCastIn cCastOut).UsesKeyOrd (liftKeyOrdBridgeRight keyOrd₂) :=
  CostedRed.precomposeSum_usesKeyOrd_of_compat
    (fun _ _ h => by simp at h)
    (fun _ _ hk => liftKeyOrdBridgeRight_mapBase keyOrd₂ hk)
    hOut hIn

/-- Every atomic operation inside `(R_out.precomposeSum R_in).handle` comes strictly from
`BridgeOp.right` (never `R_out` or the boundary casts), isolating handler evaluation from left and
boundary-cast operations via `Comp.UsesOnlyRightOps.eval_eq`. -/
theorem CostedRed.precomposeSum_handle_usesOnlyRightOps {B₁ B₂ : Type} {O₁ : OpSig B₁}
    {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {X₂ : SampSig B₂} {rIn₁ aIn₁ aOut₁ out₁ : Ty B₁}
    {qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂ : Ty B₂} {cCastIn cCastOut : ℕ}
    (R_out : CostedRed O₁ I₁ .unit .unit rIn₁ aIn₁ aOut₁ out₁)
    (R_in : CostedRed O₂ (IfaceSig.coinOnly X₂) qTy₂ rTy₂ rIn₂ aIn₂ aOut₂ out₂) :
    (R_out.precomposeSum R_in cCastIn cCastOut).handle.UsesOnlyRightOps :=
  ⟨trivial, ⟨comp_rename_usesOnlyRightOps _ _
    (comp_mapBase_bridgeRight_usesOnlyRightOps R_in.handle), ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩

end PrecomposeSum

/-! ## 3. Concrete Heterogeneous Witness -/

section Witness

private abbrev witnessSort₁ : SortInterp Unit where
  den _ := ℕ
  words _ n := RAM.bitLength n
  heapWords _ _ := 0

private abbrev witnessSort₂ : SortInterp Bool where
  den
    | false => ℕ
    | true => Bool
  words
    | false, n => RAM.bitLength n
    | true, _ => 1
  heapWords _ _ := 0

private def witnessOp₁ : OpSig Unit where
  Op := Unit
  dom _ := .base ()
  cod _ := .base ()
  cost _ := 3
  widthDelta _ := 1

private def witnessOp₂ : OpSig Bool where
  Op := Bool
  dom
    | false => .base true
    | true => .bool
  cod
    | false => .base true
    | true => .bool
  cost _ := 2
  widthDelta _ := 0

private def witnessROut :
    CostedRed witnessOp₁ (IfaceSig.coinOnly (SampSig.empty Unit))
      .unit .unit (.base ()) (.base ()) .bool .bool where
  σ := .unit
  init := .ret (.pair (.op () Expr.v0) .unit)
  handle := .ret (.pair .unit .unit)
  finish := .ret Expr.v1

private def witnessRIn :
    CostedRed witnessOp₂ (IfaceSig.coinOnly (SampSig.empty Bool))
      .nat .bool (.base false) (.base false) (.base true) (.base true) where
  σ := .map 4 .nat .nat
  init := .ret (.pair Expr.v0 .mEmpty)
  handle := .ret (.pair (Expr.op (O := witnessOp₂) true (.bool false))
    (.mSet (MapKeyOrd.nat witnessOp₂).eqE (MapKeyOrd.nat witnessOp₂).ltE Expr.v0 Expr.v1 Expr.v1))
  finish := .ret (Expr.op (O := witnessOp₂) false Expr.v1)

private abbrev witnessCodec₂ :
    GameCodec witnessSort₂ .nat .bool (probOracleSpec fun _ : ℕ => Bool) ℕ :=
  GameCodec.ofUnifPlus witnessSort₂ .nat .bool (fun _ : ℕ => Bool) id (fun _ r => r) 1

private def witnessNatKeyOrd : (k : Ty Bool) → Option (MapKeyOrd witnessOp₂ k)
  | .nat => some (MapKeyOrd.nat witnessOp₂)
  | _ => none

private abbrev witnessRcOut : ResourceContract 0 0 :=
  ⟨32, fun _ qC => 32 + qC, fun j => j.elim0⟩

private abbrev witnessRcIn : ResourceContract 1 0 :=
  ⟨64, fun qK qC => 32 + qC + qK 0 * 480, fun j => j.elim0⟩

private theorem witnessROut_meetsContract :
    witnessROut.MeetsContract ⟨fun _ n => n⟩ (IfaceInterp.coinOnly ⟨fun s => s.elim⟩) 1
      (fun _ => 1) (GameCodec.probComp witnessSort₁) Empty.elim Empty.elim witnessRcOut where
  isStatic := ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
  size_le := by decide
  opsSizeHonest := fun _ _ _ hx => by
    simp only [witnessOp₁, Ty.Fits, witnessSort₁] at hx ⊢
    omega
  ifaceSizeHonest := ⟨fun s => s.elim, fun g => g.elim⟩
  stepBudget := ⟨Fin.elim0, fun _ _ k => k.elim, fun _ qC => by
    simp only [witnessROut, CostedRed.totalCostByKind, GameCodec.probComp, Finset.univ_eq_empty,
      Finset.sum_empty, Comp.cost, Expr.cost, Expr.v0, Expr.v1, witnessOp₁]
    omega⟩
  queryBudget := fun j => j.elim0

private theorem witnessRIn_meetsContract :
    witnessRIn.MeetsContract ⟨fun | false, b => !b | true, b => !b⟩
      (IfaceInterp.coinOnly ⟨fun s => s.elim⟩) 1 (fun _ => 1)
      witnessCodec₂ (fun _ => 0) Empty.elim witnessRcIn where
  isStatic := ⟨⟨trivial, trivial⟩,
    ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩⟩, trivial⟩
  size_le := by decide
  opsSizeHonest := fun o _ _ hx => by cases o <;> exact hx
  ifaceSizeHonest := ⟨fun s => s.elim, fun g => g.elim⟩
  stepBudget := ⟨fun _ => 475, fun _ _ _ _ _ _ => by
      simp only [witnessRIn, Comp.costAt, Expr.costAt, Expr.cost, Expr.v0, Expr.v1,
        MapKeyOrd.nat, witnessOp₂, mapSetOverhead, show RAM.bitLength 4 = 3 by decide]
      decide,
    fun qK qC => by
      simp only [witnessRIn, witnessCodec₂, CostedRed.totalCostByKind, GameCodec.ofUnifPlus,
        Fin.sum_univ_one, Comp.cost, Expr.cost, Expr.v0, Expr.v1, witnessOp₂]
      omega⟩
  queryBudget := fun j => j.elim0

/-- Concrete non-vacuity witness with genuinely distinct base-sort universes `B₁ = Unit` and
`B₂ = Bool`, non-identity input and output casts (`fun n => n / 2` and `Bool.not`), non-zero cast
costs `(2, 3)`, and a map- and op-using inner handler: simultaneously exercises closed semantic
evaluation (with an oracle-querying adversary executing `R.handle` and `fIn` / `fOut`) via
`CostedRed.precomposeSum_run_eq`, `CostedRed.precomposeSum_meetsContract`,
`LawfulMapOrd.liftBridgeRight`, `CostedRed.precomposeSum_usesKeyOrd`, non-vacuous
`CostedRed.precomposeSum_handle_usesOnlyRightOps` (reaching `.op (.right true)` in the handler),
and the negative separation `¬ R.init.UsesOnlyRightOps`. -/
private example :
    let OI₁ : OpsInterp witnessSort₁ witnessOp₁ := ⟨fun _ n => n⟩
    let OI₂ : OpsInterp witnessSort₂ witnessOp₂ :=
      ⟨fun | false, b => !b | true, b => !b⟩
    let SI₁ : SampInterp witnessSort₁ (SampSig.empty Unit) := ⟨fun s => s.elim⟩
    let SI₂ : SampInterp witnessSort₂ (SampSig.empty Bool) := ⟨fun s => s.elim⟩
    let fIn : (Ty.base ()).denote witnessSort₁ → (Ty.base false).denote witnessSort₂ :=
      fun (n : ℕ) => n / 2
    let fOut : (Ty.base true).denote witnessSort₂ → Ty.bool.denote witnessSort₁ := fun b => !b
    let rc : ResourceContract 1 0 :=
      ⟨256, fun qK qC => 256 + qC + qK 0 * 512, fun j => j.elim0⟩
    let R := witnessROut.precomposeSum witnessRIn 2 3
    let A : ℕ → OracleComp (probOracleSpec fun _ : ℕ => Bool) Bool :=
      fun m => OracleComp.query (Sum.inr m)
    let hOp := HeteroOpHom.bridgeRight witnessOp₁ witnessOp₂ (.base ()) (.base false)
      (.base true) .bool 2 3
    R.run (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3) OI₁ OI₂ fIn fOut)
      ((IfaceInterp.coinOnly SI₁).sumCoinOnly SI₂)
      (witnessCodec₂.mapBase (SortEmbed.inr witnessSort₁ witnessSort₂))
      (fun a => (SortEmbed.inr witnessSort₁ witnessSort₂).toVal (.base true) <$>
        A ((SortEmbed.inr witnessSort₁ witnessSort₂).ofVal (.base false) a))
      ((SortEmbed.inl witnessSort₁ witnessSort₂).toVal (.base ()) (2 : ℕ)) = pure true ∧
    R.MeetsContract (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3) OI₁ OI₂ fIn fOut)
      ((IfaceInterp.coinOnly SI₁).sumCoinOnly SI₂) 1
      (BridgeOp.opSize (Op₁ := witnessOp₁.Op) (Op₂ := witnessOp₂.Op) (fun _ => 1) (fun _ => 1) 1 1)
      (witnessCodec₂.mapBase (SortEmbed.inr witnessSort₁ witnessSort₂)) (fun _ => 0) Empty.elim rc ∧
    LawfulMapOrd (OpsInterp.sumBridge (cCastIn := 2) (cCastOut := 3) OI₁ OI₂ fIn fOut)
      ((MapKeyOrd.nat witnessOp₂).eqE.mapBase hOp)
      ((MapKeyOrd.nat witnessOp₂).ltE.mapBase hOp) ∧
    R.UsesKeyOrd (liftKeyOrdBridgeRight witnessNatKeyOrd) ∧
    R.handle.UsesOnlyRightOps ∧
    ¬ R.init.UsesOnlyRightOps := by
  intro OI₁ OI₂ SI₁ SI₂ fIn fOut rc R A hOp
  refine ⟨?_, ?_, LawfulMapOrd.liftBridgeRight (LawfulMapOrd.nat OI₂), ?_,
    CostedRed.precomposeSum_handle_usesOnlyRightOps _ _, ?_⟩
  · have hRunIn : witnessRIn.run OI₂ (IfaceInterp.coinOnly SI₂) witnessCodec₂ A 1 =
        pure false := by
      unfold CostedRed.run
      let s0 : witnessRIn.σ.denote witnessSort₂ := []
      have hInitIn : witnessRIn.init.eval OI₂ (IfaceInterp.coinOnly SI₂) (.cons 1 .nil) =
          pure (1, s0) := rfl
      rw [hInitIn, pure_bind]
      dsimp only [A]
      rw [OracleComp.run_interpret_query]
      simp only [handlerImpl, witnessCodec₂, GameCodec.ofUnifPlus, witnessRIn, StateT.mk,
        Comp.eval, Expr.eval, Expr.v0, Expr.v1, OI₂, pure_bind, Bool.not_false]
      rfl
    rw [CostedRed.precomposeSum_run_eq witnessROut witnessRIn OI₁ OI₂
      (IfaceInterp.coinOnly SI₁) SI₂ fIn fOut witnessCodec₂ A 2]
    let sOut0 : witnessROut.σ.denote witnessSort₁ := ()
    have hInitOut : witnessROut.init.eval OI₁ (IfaceInterp.coinOnly SI₁) (.cons 2 .nil) =
        pure (2, sOut0) := rfl
    rw [hInitOut, pure_bind]
    dsimp only
    rw [show fIn 2 = 1 from rfl, hRunIn, OracleComp.interpret_pure, pure_bind]
    simp only [witnessROut, Comp.eval, Expr.eval, Expr.v1, fOut, SortEmbed.toVal, Bool.not_false]
    rfl
  · exact CostedRed.precomposeSum_meetsContract (OI₁ := OI₁) (OI₂ := OI₂) (fIn := fIn)
      (fOut := fOut) (cCastIn := 2) (cCastOut := 3) (szCastIn := 1) (szCastOut := 1)
      (rcIn := witnessRcIn) (rc := rc)
      (fun _ x hx => (RAM.bitLength_mono (Nat.div_le_self x 2)).trans hx)
      (fun _ _ _ => trivial) witnessROut_meetsContract witnessRIn_meetsContract (by decide)
      (fun qK qC => by
        simp only [rc, CostedRed.precomposeSumInitFinishOverhead,
          CostedRed.precomposeInitFinishOverhead, CostedRed.precomposeHandleOverhead,
          Fin.sum_univ_one]
        omega)
      (fun j => j.elim0)
  · exact CostedRed.precomposeSum_usesKeyOrd
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
      ⟨⟨trivial, ⟨rfl, rfl, rfl⟩⟩,
        ⟨trivial, ⟨⟨MapKeyOrd.nat witnessOp₂, rfl, rfl, rfl⟩, rfl, rfl, trivial, trivial, trivial⟩⟩,
        trivial⟩
  · intro hInit
    obtain ⟨⟨⟨⟨⟨o₂, ho⟩, _⟩, _⟩, _⟩, _⟩ := hInit
    cases ho

end Witness

end Cslib.Computability.CostedIR
