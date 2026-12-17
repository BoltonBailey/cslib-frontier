/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Comp
import Cslib.Foundations.Control.Monad.IsMonadHom.List

/-!
# CostedIR Description Size, Signature Homomorphisms, and Unified Syntax Mapping

Extends `CslibFrontier.Computability.CostedIR.Comp` with syntactic description size, same-sort
signature sums, and a single unified syntax traversal (`Expr.map`, `Comp.map`) parameterized by an
operation/interface homomorphism (`OpHom`, `SigHom`) and a context variable renaming:

1. **Syntactic description size (`Expr.size`, `Comp.size`):** counts both arms of every branch,
   integer/loop/map-lookup/map-update literal bit-lengths (with `.var _` and `.mEmpty` charging
   `1`, and `.sample` and `.query` charging `1` plus their argument expression size), and
   `opSz o + 1` per atomic operation.
2. **Same-sort signature sums (`OpSig.sumSame`, `IfaceSig.sumCoinOnlySame`,
   `OpsInterp.sumSame`, `IfaceInterp.sumCoinOnlySame`):** combines two signatures over the same
   sort tag type `B` while preserving decoupled `widthDelta`, `sWidthDelta`, and `qWidthDelta`.
3. **Unified signature/context mapping (`OpHom`, `SigHom`, `Var.lift`, `Var.sub1`, `Var.sub2`,
   `Expr.map`, `Comp.map`):** captures context renaming (`Comp.rename`) and
   same-sort sum liftings (`Comp.liftLeft`, `Comp.liftCoinOnlyRight`) as definitional
   specializations of one traversal, with unified preservation laws for `size`, `cost`, `queries`,
   `IsStatic`, `eval`, `pureEval?`, `costAt`, and `queriesAt`.
4. **Coin-forwarder evaluation (`Comp.eval_ofCoinForwarder`):** forwarding a coin-only `Comp`
   through `IfaceInterp.ofCoinForwarder fwdU SI` agrees with `OracleComp.interpret fwdU` applied to
   `IfaceInterp.coinOnly SI`.

## Main definitions

- `Expr.size`, `Comp.size`.
- `Var.lift`, `Var.sub1`, `Var.sub2`.
- `OpSig.sumSame`, `IfaceSig.sumCoinOnlySame`, `OpsInterp.sumSame`,
  `IfaceInterp.sumCoinOnlySame`.
- `OpHom`, `OpHom.id`, `OpHom.inl`, `OpHom.inr`, `SigHom`, `SigHom.id`, `SigHom.inl`,
  `SigHom.inrCoinOnly`.
- `Expr.map`, `Comp.map`, `Comp.rename`, `Comp.liftLeft`, `Comp.liftCoinOnlyRight`.

## Main results

- `OpsInterp.sumSame_sizeHonest`, `IfaceInterp.sumCoinOnlySame_sizeHonest`.
- `Comp.eval_ofCoinForwarder`.
- `Expr.map_id`, `Expr.map_size`, `Expr.map_cost`, `Expr.map_isStatic`, `Expr.map_eval`,
  `Expr.map_costAt`, `Comp.map_size`, `Comp.map_cost`, `Comp.map_queries`, `Comp.map_isStatic`,
  `Comp.map_eval`, `Comp.map_pureEval?`, `Comp.map_costAt`, `Comp.map_queriesAt`, and their
  `rename` / `liftLeft` / `liftCoinOnlyRight` specializations.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Syntactic Description Size (`Expr.size`, `Comp.size`) -/

section DescSize

variable {B : Type} {O : OpSig B} {I : IfaceSig B}

/-- Syntactic description size of an expression `e`, counting both arms of every branch, the
bit-length of integer constants and `.mGet`/`.mSet` capacity indices (`.var _` and `.mEmpty` each
charge `1` without de Bruijn depth weight), and `opSz o + 1` per atomic operation. -/
@[expose] def Expr.size (opSz : O.Op → ℕ := fun _ => 1) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil | _, _, .mEmpty => 1
  | _, _, .nat n => RAM.bitLength n
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => a.size opSz + RAM.bitLength k + 1
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a => a.size opSz + 1
  | _, _, .op o a => a.size opSz + opSz o + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL a b
  | _, _, .findB a b | _, _, .anyB a b | _, _, .mapB a b => a.size opSz + b.size opSz + 1
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .caseList a b c
  | _, _, .foldrB a b c | _, _, .whileB a b c => a.size opSz + b.size opSz + c.size opSz + 1
  | _, _, @Expr.mGet _ _ _ cap _ _ eqE ltE m k =>
      eqE.size opSz + ltE.size opSz + m.size opSz + k.size opSz + RAM.bitLength cap + 1
  | _, _, @Expr.mSet _ _ _ cap _ _ eqE ltE m k v =>
      eqE.size opSz + ltE.size opSz + m.size opSz + k.size opSz + v.size opSz +
        RAM.bitLength cap + 1

/-- Syntactic description size of a monadic program `c`, summing both arms of every branch and the
bit-length of static loop caps (`.ret`, `.sample`, and `.query` each charge `1` plus their argument
expression size, without sampler- or tag-specific weights). -/
@[expose] def Comp.size (opSz : O.Op → ℕ := fun _ => 1) :
    {Γ : List (Ty B)} → {t : Ty B} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => e.size opSz + 1
  | _, _, .bind c k => c.size opSz + k.size opSz + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      b.size opSz + c.size opSz + d.size opSz + 1
  | _, _, .iter K e b | _, _, .findM K e b | _, _, .anyM K e b | _, _, .mapM K e b =>
      e.size opSz + b.size opSz + RAM.bitLength K + 1
  | _, _, .consumeFirstM K l p mk =>
      l.size opSz + p.size opSz + mk.size opSz + RAM.bitLength K + 1
  | _, _, .foldM K l z f => l.size opSz + z.size opSz + f.size opSz + RAM.bitLength K + 1

end DescSize

/-! ## 2. Same-Sort Signature Sums and Coin-Forwarder Evaluation -/

section SameSortSum

variable {B : Type}

/-- Disjoint sum of two atomic operation signatures over the same base sort set `B`, preserving
decoupled `widthDelta`. -/
@[expose] def OpSig.sumSame (O₁ O₂ : OpSig B) : OpSig B where
  Op := O₁.Op ⊕ O₂.Op
  dom := Sum.elim O₁.dom O₂.dom
  cod := Sum.elim O₁.cod O₂.cod
  cost := Sum.elim O₁.cost O₂.cost
  widthDelta := Sum.elim O₁.widthDelta O₂.widthDelta
  widthDelta_le_cost
    | .inl o => O₁.widthDelta_le_cost o
    | .inr o => O₂.widthDelta_le_cost o

/-- Extends an interface `I` with additional coin-only samplers `X₂` on the same sort set `B`. -/
@[expose] def IfaceSig.sumCoinOnlySame (I : IfaceSig B) (X₂ : SampSig B) : IfaceSig B :=
  { I with smp := I.smp.sum X₂ }

/-- Disjoint sum of atomic operation interpretations over the same `SortInterp S`. -/
@[expose] def OpsInterp.sumSame {S : SortInterp B} {O₁ O₂ : OpSig B}
    (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂) : OpsInterp S (O₁.sumSame O₂) where
  eval
    | .inl o, x => OI₁.eval o x
    | .inr o, x => OI₂.eval o x

/-- `OpsInterp.sumSame` preserves `SizeHonest`. -/
theorem OpsInterp.sumSame_sizeHonest {S : SortInterp B} {O₁ O₂ : OpSig B}
    {OI₁ : OpsInterp S O₁} {OI₂ : OpsInterp S O₂}
    (h₁ : OI₁.SizeHonest) (h₂ : OI₂.SizeHonest) : (OI₁.sumSame OI₂).SizeHonest
  | .inl o, x, W, hx => h₁ o x W hx
  | .inr o, x, W, hx => h₂ o x W hx

/-- Extends `II` with additional coin-only samplers `SI₂` on the same target `OracleSpec T`. -/
@[expose] def IfaceInterp.sumCoinOnlySame {S : SortInterp B} {I : IfaceSig B} {X₂ : SampSig B}
    {ι : Type} {T : OracleSpec ι} (II : IfaceInterp S I T) (SI₂ : SampInterp S X₂) :
    IfaceInterp S (I.sumCoinOnlySame X₂) T where
  fwdU := II.fwdU
  enc := II.enc
  dec := II.dec
  smp := II.smp.sum SI₂

/-- `IfaceInterp.sumCoinOnlySame` preserves `SizeHonest`. -/
theorem IfaceInterp.sumCoinOnlySame_sizeHonest {S : SortInterp B} {I : IfaceSig B}
    {X₂ : SampSig B} {ι : Type} {T : OracleSpec ι} {II : IfaceInterp S I T}
    {SI₂ : SampInterp S X₂} (h₁ : II.SizeHonest) (h₂ : SI₂.SizeHonest) :
    (II.sumCoinOnlySame SI₂).SizeHonest :=
  ⟨SampInterp.sum_sizeHonest h₁.1 h₂, h₁.2⟩

private theorem map_consumeFirstML {m n : Type → Type} [Monad m] [Monad n]
    {F : ∀ {α}, m α → n α} (hf : IsMonadHom m n F) {α : Type}
    (p : α → m Bool) (mark : α → α) :
    ∀ (xs : List α), F (consumeFirstML p mark xs) = consumeFirstML (F ∘ p) mark xs
  | [] => hf.map_pure _
  | x :: xs => by
      simp only [consumeFirstML, hf.map_bind, Function.comp_apply]
      refine congrArg (_ >>= ·) (funext fun b => ?_)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hf.map_bind, map_consumeFirstML hf p mark xs,
          hf.map_pure]
      · simp only [↓reduceIte, hf.map_pure]

/-- Evaluating a coin-only `Comp` under `IfaceInterp.ofCoinForwarder fwdU SI` equals forwarding
its `IfaceInterp.coinOnly SI` evaluation through `OracleComp.interpret fwdU`. -/
theorem Comp.eval_ofCoinForwarder {S : SortInterp B} {O : OpSig B} {X : SampSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O)
    (fwdU : (n : ℕ) → OracleComp T (Fin (n + 1))) (SI : SampInterp S X) :
    ∀ {Γ : List (Ty B)} {t : Ty B} (c : Comp O (IfaceSig.coinOnly X) Γ t) (ρ : Env S Γ),
      c.eval OI (IfaceInterp.ofCoinForwarder fwdU SI) ρ =
        OracleComp.interpret fwdU (c.eval OI (IfaceInterp.coinOnly SI) ρ) := by
  have hom : IsMonadHom ProbComp (OracleComp T) (OracleComp.interpret fwdU) :=
    .mk' (OracleComp.interpret_pure fwdU) (OracleComp.interpret_bind fwdU)
  intro Γ t c
  induction c with
  | ret _ => intro _; exact (OracleComp.interpret_pure _ _).symm
  | bind _ _ ihc ihk =>
      intro ρ
      simp only [Comp.eval, OracleComp.interpret_bind, ihc ρ]
      exact congrArg (_ >>= ·) (funext fun x => ihk (.cons x ρ))
  | ite b _ _ ihc ihd =>
      intro ρ
      simp only [Comp.eval]
      cases b.eval OI ρ
      · exact ihd ρ
      · exact ihc ρ
  | caseOpt e _ _ ihn ihs =>
      intro ρ
      simp only [Comp.eval]
      cases e.eval OI ρ with
      | none => exact ihn ρ
      | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
      intro ρ
      simp only [Comp.eval]
      cases e.eval OI ρ with
      | inl x => exact ihl (.cons x ρ)
      | inr y => exact ihr (.cons y ρ)
  | sample _ _ =>
      intro _
      simp only [Comp.eval, IfaceInterp.coinOnly, IfaceInterp.ofCoinForwarder,
        ProbComp.interpret_unifFin]
  | query g _ => exact g.elim
  | iter n _ _ ihb =>
      intro ρ
      simp only [Comp.eval, OracleComp.interpret_iterate]
      exact congrArg (fun k => OracleComp.iterate n k _) (funext fun a => ihb (.cons a ρ))
  | findM _ _ _ ihp =>
      intro ρ
      simp only [Comp.eval, hom.map_listFindM?, Function.comp_def]
      exact congrArg (List.findM? · _) (funext fun x => ihp (.cons x ρ))
  | anyM _ _ _ ihp =>
      intro ρ
      simp only [Comp.eval, hom.map_listAnyM, Function.comp_def]
      exact congrArg (List.anyM · _) (funext fun x => ihp (.cons x ρ))
  | mapM _ _ _ ihf =>
      intro ρ
      simp only [Comp.eval, hom.map_listMapM, Function.comp_def]
      exact congrArg (List.mapM · _) (funext fun x => ihf (.cons x ρ))
  | consumeFirstM _ _ _ _ ihp =>
      intro ρ
      simp only [Comp.eval, map_consumeFirstML hom, Function.comp_def]
      exact congrArg (fun k => consumeFirstML k _ _) (funext fun x => ihp (.cons x ρ))
  | foldM _ _ _ _ ihf =>
      intro ρ
      simp only [Comp.eval, hom.map_listFoldlM]
      exact congrArg (fun k => List.foldlM k _ _)
        (funext₂ fun acc x => ihf (.cons x (.cons acc ρ)))

end SameSortSum

/-! ## 3. Signature Homomorphisms and Unified Mapping (`Expr.map`, `Comp.map`) -/

section Mapping

variable {B : Type}

/-- Lifts a variable renaming `Γ → Δ` across one bound variable `u`. -/
@[expose] def Var.lift {Γ Δ : List (Ty B)} {u : Ty B}
    (f : ∀ {t}, Var Γ t → Var Δ t) : ∀ {t}, Var (u :: Γ) t → Var (u :: Δ) t
  | _, .zero => .zero
  | _, .succ v => .succ (f v)

/-- Substitutes a 1-variable context `[a]` into `Δ`. -/
@[expose] def Var.sub1 {Δ : List (Ty B)} {a : Ty B} (va : Var Δ a) :
    ∀ {t}, Var [a] t → Var Δ t
  | _, .zero => va

/-- Substitutes a 2-variable context `[a, b]` into `Δ`. -/
@[expose] def Var.sub2 {Δ : List (Ty B)} {a b : Ty B} (va : Var Δ a) (vb : Var Δ b) :
    ∀ {t}, Var [a, b] t → Var Δ t
  | _, .zero => va
  | _, .succ .zero => vb

/-- Type-preserving homomorphism between two atomic operation signatures over `B`. -/
structure OpHom (O₁ O₂ : OpSig B) where
  /-- Maps each atomic operation of `O₁` to one in `O₂`. -/
  mapOp : O₁.Op → O₂.Op
  /-- Domain type preservation. -/
  dom_eq : ∀ o, O₁.dom o = O₂.dom (mapOp o)
  /-- Codomain type preservation. -/
  cod_eq : ∀ o, O₂.cod (mapOp o) = O₁.cod o

/-- Identity operation-signature homomorphism (definitionally cast-free). -/
@[expose] def OpHom.id (O : OpSig B) : OpHom O O where
  mapOp := _root_.id
  dom_eq _ := rfl
  cod_eq _ := rfl

/-- Left injection `O₁ → O₁.sumSame O₂` (definitionally cast-free). -/
@[expose] def OpHom.inl (O₁ O₂ : OpSig B) : OpHom O₁ (O₁.sumSame O₂) where
  mapOp := Sum.inl
  dom_eq _ := rfl
  cod_eq _ := rfl

/-- Right injection `O₂ → O₁.sumSame O₂` (definitionally cast-free). -/
@[expose] def OpHom.inr (O₁ O₂ : OpSig B) : OpHom O₂ (O₁.sumSame O₂) where
  mapOp := Sum.inr
  dom_eq _ := rfl
  cod_eq _ := rfl

/-- Type-preserving homomorphism between pairs of operation and interface signatures over `B`. -/
structure SigHom (O₁ O₂ : OpSig B) (I₁ I₂ : IfaceSig B) where
  /-- Atomic operation homomorphism. -/
  op : OpHom O₁ O₂
  /-- Internal sampler map. -/
  mapSamp : I₁.smp.Samp → I₂.smp.Samp
  /-- Sampler domain preservation. -/
  sDom_eq : ∀ s, I₁.smp.sDom s = I₂.smp.sDom (mapSamp s)
  /-- Sampler result-type preservation. -/
  sTy_eq : ∀ s, I₂.smp.sTy (mapSamp s) = I₁.smp.sTy s
  /-- External oracle tag map. -/
  mapTag : I₁.Tag → I₂.Tag
  /-- External query domain preservation. -/
  qDom_eq : ∀ g, I₁.dom g = I₂.dom (mapTag g)
  /-- External query codomain preservation. -/
  qCod_eq : ∀ g, I₂.cod (mapTag g) = I₁.cod g

/-- Identity signature homomorphism (definitionally cast-free). -/
@[expose] def SigHom.id (O : OpSig B) (I : IfaceSig B) : SigHom O O I I where
  op := OpHom.id O
  mapSamp := _root_.id
  sDom_eq _ := rfl
  sTy_eq _ := rfl
  mapTag := _root_.id
  qDom_eq _ := rfl
  qCod_eq _ := rfl

/-- Left injection `(O₁, I₁) → (O₁.sumSame O₂, I₁.sumCoinOnlySame X₂)`. -/
@[expose] def SigHom.inl (O₁ O₂ : OpSig B) (I₁ : IfaceSig B) (X₂ : SampSig B) :
    SigHom O₁ (O₁.sumSame O₂) I₁ (I₁.sumCoinOnlySame X₂) where
  op := OpHom.inl O₁ O₂
  mapSamp := Sum.inl
  sDom_eq _ := rfl
  sTy_eq _ := rfl
  mapTag := _root_.id
  qDom_eq _ := rfl
  qCod_eq _ := rfl

/-- Right coin-only injection `(O₂, coinOnly X₂) → (O₁.sumSame O₂, I₁.sumCoinOnlySame X₂)`. -/
@[expose] def SigHom.inrCoinOnly (O₁ O₂ : OpSig B) (I₁ : IfaceSig B) (X₂ : SampSig B) :
    SigHom O₂ (O₁.sumSame O₂) (IfaceSig.coinOnly X₂) (I₁.sumCoinOnlySame X₂) where
  op := OpHom.inr O₁ O₂
  mapSamp := Sum.inr
  sDom_eq _ := rfl
  sTy_eq _ := rfl
  mapTag := Empty.elim
  qDom_eq g := g.elim
  qCod_eq g := g.elim

/-- Simultaneously maps atomic operations along `h : OpHom O₁ O₂` and free variables along `f`
(closed map comparators are mapped along `h` with the identity renaming). -/
@[expose] def Expr.map {O₁ O₂ : OpSig B} (h : OpHom O₁ O₂) :
    {Γ Δ : List (Ty B)} → {t : Ty B} → (∀ {u}, Var Γ u → Var Δ u) → Expr O₁ Γ t → Expr O₂ Δ t
  | _, _, _, f, .var v => .var (f v)
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .bool b => .bool b
  | _, _, _, _, .nat n => .nat n
  | _, _, _, f, .add a b => .add (a.map h f) (b.map h f)
  | _, _, _, f, .sub a b => .sub (a.map h f) (b.map h f)
  | _, _, _, f, .mulK k a => .mulK k (a.map h f)
  | _, _, _, f, .divK k a => .divK k (a.map h f)
  | _, _, _, f, .modK k a => .modK k (a.map h f)
  | _, _, _, f, .lt a b => .lt (a.map h f) (b.map h f)
  | _, _, _, f, .eqN a b => .eqN (a.map h f) (b.map h f)
  | _, _, _, f, .not a => .not (a.map h f)
  | _, _, _, f, .and a b => .and (a.map h f) (b.map h f)
  | _, _, _, f, .ite c a b => .ite (c.map h f) (a.map h f) (b.map h f)
  | _, _, _, f, .pair a b => .pair (a.map h f) (b.map h f)
  | _, _, _, f, .fst a => .fst (a.map h f)
  | _, _, _, f, .snd a => .snd (a.map h f)
  | _, _, _, f, .inl a => .inl (a.map h f)
  | _, _, _, f, .inr a => .inr (a.map h f)
  | _, _, _, _, .none => .none
  | _, _, _, f, .some a => .some (a.map h f)
  | _, _, _, f, .caseOpt e n s => .caseOpt (e.map h f) (n.map h f) (s.map h (Var.lift f))
  | _, _, _, f, .caseSum e l r =>
      .caseSum (e.map h f) (l.map h (Var.lift f)) (r.map h (Var.lift f))
  | _, _, _, f, .caseList e n c =>
      .caseList (e.map h f) (n.map h f) (c.map h (Var.lift (Var.lift f)))
  | _, _, _, f, .letE e b => .letE (e.map h f) (b.map h (Var.lift f))
  | _, _, _, f, .op o a => h.cod_eq o ▸ .op (h.mapOp o) (h.dom_eq o ▸ a.map h f)
  | _, _, _, _, .nil => .nil
  | _, _, _, f, .cons x l => .cons (x.map h f) (l.map h f)
  | _, _, _, f, .len l => .len (l.map h f)
  | _, _, _, f, .take n l => .take (n.map h f) (l.map h f)
  | _, _, _, f, .appendL a b => .appendL (a.map h f) (b.map h f)
  | _, _, _, f, .findB l p => .findB (l.map h f) (p.map h (Var.lift f))
  | _, _, _, f, .anyB l p => .anyB (l.map h f) (p.map h (Var.lift f))
  | _, _, _, f, .mapB l g => .mapB (l.map h f) (g.map h (Var.lift f))
  | _, _, _, f, .foldrB l z g =>
      .foldrB (l.map h f) (z.map h f) (g.map h (Var.lift (Var.lift f)))
  | _, _, _, f, .whileB b i s => .whileB (b.map h f) (i.map h f) (s.map h (Var.lift f))
  | _, _, _, _, .mEmpty => .mEmpty
  | _, _, _, f, .mGet eqE ltE m key =>
      .mGet (eqE.map h _root_.id) (ltE.map h _root_.id) (m.map h f) (key.map h f)
  | _, _, _, f, .mSet eqE ltE m key val =>
      .mSet (eqE.map h _root_.id) (ltE.map h _root_.id) (m.map h f) (key.map h f) (val.map h f)

/-- Simultaneously maps operations, samplers, and oracle tags along `h : SigHom O₁ O₂ I₁ I₂` and
free variables along `f`. -/
@[expose] def Comp.map {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B} (h : SigHom O₁ O₂ I₁ I₂) :
    {Γ Δ : List (Ty B)} → {t : Ty B} →
    (∀ {u}, Var Γ u → Var Δ u) → Comp O₁ I₁ Γ t → Comp O₂ I₂ Δ t
  | _, _, _, f, .ret e => .ret (e.map h.op f)
  | _, _, _, f, .bind c k => .bind (c.map h f) (k.map h (Var.lift f))
  | _, _, _, f, .ite b c d => .ite (b.map h.op f) (c.map h f) (d.map h f)
  | _, _, _, f, .caseOpt e n s => .caseOpt (e.map h.op f) (n.map h f) (s.map h (Var.lift f))
  | _, _, _, f, .caseSum e l r =>
      .caseSum (e.map h.op f) (l.map h (Var.lift f)) (r.map h (Var.lift f))
  | _, _, _, f, .sample s e =>
      h.sTy_eq s ▸ .sample (I := I₂) (h.mapSamp s) (h.sDom_eq s ▸ e.map h.op f)
  | _, _, _, f, .query g e =>
      h.qCod_eq g ▸ .query (I := I₂) (h.mapTag g) (h.qDom_eq g ▸ e.map h.op f)
  | _, _, _, f, .iter n e body => .iter n (e.map h.op f) (body.map h (Var.lift f))
  | _, _, _, f, .findM K l p => .findM K (l.map h.op f) (p.map h (Var.lift f))
  | _, _, _, f, .anyM K l p => .anyM K (l.map h.op f) (p.map h (Var.lift f))
  | _, _, _, f, .mapM K l g => .mapM K (l.map h.op f) (g.map h (Var.lift f))
  | _, _, _, f, .consumeFirstM K l p mk =>
      .consumeFirstM K (l.map h.op f) (p.map h (Var.lift f)) (mk.map h.op (Var.lift f))
  | _, _, _, f, .foldM K l z g =>
      .foldM K (l.map h.op f) (z.map h.op f) (g.map h (Var.lift (Var.lift f)))

/-- Renames free variables in `Comp O I Γ t` (specializing `Comp.map` to `SigHom.id O I`). -/
@[expose] def Comp.rename {O : OpSig B} {I : IfaceSig B} {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) : Comp O I Δ t :=
  c.map (SigHom.id O I) f

/-- Lifts a `Comp` over `(O₁, I₁)` into `(O₁.sumSame O₂, I₁.sumCoinOnlySame X₂)`. -/
@[expose] def Comp.liftLeft {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) :
    Comp (O₁.sumSame O₂) (I₁.sumCoinOnlySame X₂) Γ t :=
  c.map (SigHom.inl O₁ O₂ I₁ X₂) _root_.id

/-- Lifts a coin-only `Comp` over `(O₂, coinOnly X₂)` into
`(O₁.sumSame O₂, I.sumCoinOnlySame X₂)`. -/
@[expose] def Comp.liftCoinOnlyRight {O₁ O₂ : OpSig B} {I : IfaceSig B} {X₂ : SampSig B}
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) :
    Comp (O₁.sumSame O₂) (I.sumCoinOnlySame X₂) Γ t :=
  c.map (SigHom.inrCoinOnly O₁ O₂ I X₂) _root_.id

private theorem env_get_lift {S : SortInterp B} {Γ Δ : List (Ty B)} {u : Ty B}
    {f : ∀ {t}, Var Γ t → Var Δ t} {ρ : Env S Γ} {ρ' : Env S Δ}
    (hρ : ∀ {t} (v : Var Γ t), ρ'.get (f v) = ρ.get v) (x : u.denote S) :
    ∀ {t} (v : Var (u :: Γ) t), (Env.cons x ρ').get (Var.lift f v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hρ v

/-- Transporting an `Expr` along a type equality preserves `Expr.size`. -/
theorem expr_cast_size {O : OpSig B} (opSz : O.Op → ℕ) {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (h : t₁ = t₂) (e : Expr O Γ t₁) : (h ▸ e).size opSz = e.size opSz := by cases h; rfl

/-- Transporting an `Expr` along a type equality preserves `Expr.cost`. -/
theorem expr_cast_cost {O : OpSig B} {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (h : t₁ = t₂) (e : Expr O Γ t₁) : (h ▸ e).cost = e.cost := by cases h; rfl

/-- Transporting an `Expr` along a type equality preserves `Expr.IsStatic`. -/
theorem expr_cast_isStatic {O : OpSig B} {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (h : t₁ = t₂) (e : Expr O Γ t₁) : (h ▸ e).IsStatic ↔ e.IsStatic := by cases h; rfl

/-- Transporting an `Expr` along a type equality commutes with `Expr.eval`. -/
theorem expr_cast_eval {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)
    {Γ : List (Ty B)} {t₁ t₂ : Ty B} (h : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env S Γ) :
    (h ▸ e).eval OI ρ = h ▸ e.eval OI ρ := by cases h; rfl

/-- Transporting an `Expr` along a type equality preserves `Expr.costAt`. -/
theorem expr_cast_costAt {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)
    {Γ : List (Ty B)} {t₁ t₂ : Ty B} (h : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env S Γ) :
    (h ▸ e).costAt OI ρ = e.costAt OI ρ := by cases h; rfl

/-- Transporting a `Comp` along a type equality preserves `Comp.size`. -/
theorem comp_cast_size {O : OpSig B} {I : IfaceSig B} (opSz : O.Op → ℕ)
    {Γ : List (Ty B)} {t₁ t₂ : Ty B} (h : t₁ = t₂) (c : Comp O I Γ t₁) :
    (h ▸ c).size opSz = c.size opSz := by cases h; rfl

/-- Transporting a `Comp` along a type equality preserves `Comp.cost`. -/
theorem comp_cast_cost {O : OpSig B} {I : IfaceSig B} {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (h : t₁ = t₂) (c : Comp O I Γ t₁) : (h ▸ c).cost = c.cost := by cases h; rfl

/-- Transporting a `Comp` along a type equality preserves `Comp.queries`. -/
theorem comp_cast_queries {O : OpSig B} {I : IfaceSig B}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (h : t₁ = t₂) (c : Comp O I Γ t₁) : (h ▸ c).queries w ws = c.queries w ws := by cases h; rfl

/-- Transporting a `Comp` along a type equality preserves `Comp.IsStatic`. -/
theorem comp_cast_isStatic {O : OpSig B} {I : IfaceSig B} {Γ : List (Ty B)}
    {t₁ t₂ : Ty B} (h : t₁ = t₂) (c : Comp O I Γ t₁) :
    (h ▸ c).IsStatic ↔ c.IsStatic := by cases h; rfl

/-- Transporting a `Comp` along a type equality commutes with `Comp.eval`. -/
theorem comp_cast_eval {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {Γ : List (Ty B)} {t₁ t₂ : Ty B} (h : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env S Γ) :
    (h ▸ c).eval OI II ρ = h ▸ c.eval OI II ρ := by cases h; rfl

/-- Transporting a `Comp` along a type equality commutes with `Comp.pureEval?`. -/
theorem comp_cast_pureEval? {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) {Γ : List (Ty B)} {t₁ t₂ : Ty B} (h : t₁ = t₂)
    (c : Comp O I Γ t₁) (ρ : Env S Γ) :
    (h ▸ c).pureEval? OI ρ = h ▸ c.pureEval? OI ρ := by cases h; rfl

/-- Transporting a `Comp` along a type equality preserves `Comp.costAt`. -/
theorem comp_cast_costAt {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) {Γ : List (Ty B)} {t₁ t₂ : Ty B} (h : t₁ = t₂)
    (c : Comp O I Γ t₁) (ρ : Env S Γ) :
    (h ▸ c).costAt OI ρ = c.costAt OI ρ := by cases h; rfl

/-- Transporting a `Comp` along a type equality preserves `Comp.queriesAt`. -/
theorem comp_cast_queriesAt {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (h : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env S Γ) :
    (h ▸ c).queriesAt OI w ws ρ = c.queriesAt OI w ws ρ := by cases h; rfl

private theorem var_lift_id {Γ : List (Ty B)} {u : Ty B} :
    (fun {t} => Var.lift (Γ := Γ) (u := u) (fun {_} => id) (t := t)) =
      fun {t} => (id : Var (u :: Γ) t → Var (u :: Γ) t) := by
  funext t x
  cases x <;> rfl

/-- `Expr.map (OpHom.id O) id` acts as the identity on every expression. -/
theorem Expr.map_id {O : OpSig B} {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) :
    e.map (OpHom.id O) (fun {_} => id) = e := by
  induction e with
  | op _ _ ih => exact congrArg (Expr.op _) ih
  | _ => simp only [Expr.map, var_lift_id, id_eq, *]

/-- `Expr.map` preserves `Expr.size` whenever `opSz₂ (h.mapOp o) = opSz₁ o`. -/
theorem Expr.map_size {O₁ O₂ : OpSig B} (h : OpHom O₁ O₂) (opSz₁ : O₁.Op → ℕ) (opSz₂ : O₂.Op → ℕ)
    (hSz : ∀ o, opSz₂ (h.mapOp o) = opSz₁ o) {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O₁ Γ t) :
    (e.map h f).size opSz₂ = e.size opSz₁ := by
  induction e generalizing Δ <;>
    simp only [Expr.map, Expr.size, expr_cast_size, *]

/-- `Expr.map` preserves `Expr.cost` whenever `O₂.cost (h.mapOp o) = O₁.cost o`. -/
theorem Expr.map_cost {O₁ O₂ : OpSig B} (h : OpHom O₁ O₂)
    (hCost : ∀ o, O₂.cost (h.mapOp o) = O₁.cost o) {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O₁ Γ t) :
    (e.map h f).cost = e.cost := by
  induction e generalizing Δ <;>
    simp only [Expr.map, Expr.cost, expr_cast_cost, *]

/-- `Expr.map` preserves `Expr.IsStatic`. -/
theorem Expr.map_isStatic {O₁ O₂ : OpSig B} (h : OpHom O₁ O₂) {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O₁ Γ t) (hs : e.IsStatic) :
    (e.map h f).IsStatic := by
  induction e generalizing Δ with
  | var | unit | bool | nat | none | nil | mEmpty => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih f hs
  | op _ _ ih =>
      rw [Expr.map, expr_cast_isStatic]
      exact (expr_cast_isStatic _ _).2 (ih f hs)
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb =>
      exact ⟨iha f hs.1, ihb _ hs.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | caseList _ _ _ iha ihb ihc => exact ⟨iha f hs.1, ihb _ hs.2.1, ihc _ hs.2.2⟩
  | mGet _ _ _ _ iheq ihlt ihm ihk =>
      exact ⟨iheq _root_.id hs.1, ihlt _root_.id hs.2.1, ihm f hs.2.2.1, ihk f hs.2.2.2⟩
  | mSet _ _ _ _ _ iheq ihlt ihm ihk ihv =>
      exact ⟨iheq _root_.id hs.1, ihlt _root_.id hs.2.1, ihm f hs.2.2.1, ihk f hs.2.2.2.1,
        ihv f hs.2.2.2.2⟩
  | take | appendL | findB | anyB | mapB | foldrB | whileB => exact hs.elim

/-- `Expr.map` preserves `Expr.eval` whenever `OI₂` agrees with `OI₁` along `h`. -/
theorem Expr.map_eval {S : SortInterp B} {O₁ O₂ : OpSig B} (h : OpHom O₁ O₂)
    (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (hEval : ∀ o x, h.cod_eq o ▸ OI₂.eval (h.mapOp o) (h.dom_eq o ▸ x) = OI₁.eval o x)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O₁ Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (e.map h f).eval OI₂ ρ' = e.eval OI₁ ρ := by
  induction e generalizing Δ with
  | var v => exact hρ v
  | unit | bool | nat | none | nil | mEmpty => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih =>
      simp only [Expr.map, Expr.eval, ih f hρ]
  | op o _ ih =>
      rw [Expr.map, expr_cast_eval, Expr.eval, expr_cast_eval, ih f hρ]
      exact hEval o _
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ iha ihb =>
      simp only [Expr.map, Expr.eval, iha f hρ, ihb f hρ]
  | letE _ _ ihe ihb =>
      simp only [Expr.map, Expr.eval, ihe f hρ]
      exact ihb (Var.lift f) (env_get_lift hρ _)
  | ite _ _ _ ihc iha ihb => simp only [Expr.map, Expr.eval, ihc f hρ, iha f hρ, ihb f hρ]
  | caseOpt e _ _ ihe ihn ihs =>
      simp only [Expr.map, Expr.eval, ihe f hρ]
      cases e.eval OI₁ ρ with
      | none => exact ihn f hρ
      | some x => exact ihs (Var.lift f) (env_get_lift hρ x)
  | caseSum e _ _ ihe ihl ihr =>
      simp only [Expr.map, Expr.eval, ihe f hρ]
      cases e.eval OI₁ ρ with
      | inl x => exact ihl (Var.lift f) (env_get_lift hρ x)
      | inr y => exact ihr (Var.lift f) (env_get_lift hρ y)
  | caseList e _ _ ihe ihn ihc =>
      simp only [Expr.map, Expr.eval, ihe f hρ]
      cases e.eval OI₁ ρ with
      | nil => exact ihn f hρ
      | cons x xs =>
          exact ihc (Var.lift (Var.lift f)) (env_get_lift (env_get_lift (u := .list _) hρ xs) x)
  | findB _ _ ihl ihp =>
      simp only [Expr.map, Expr.eval, ihl f hρ]
      exact congrArg (fun p => List.find? p _)
        (funext fun x => ihp (Var.lift f) (env_get_lift hρ x))
  | anyB _ _ ihl ihp =>
      simp only [Expr.map, Expr.eval, ihl f hρ]
      exact congrArg (List.any _) (funext fun x => ihp (Var.lift f) (env_get_lift hρ x))
  | mapB _ _ ihl ihg =>
      simp only [Expr.map, Expr.eval, ihl f hρ]
      exact congrArg (fun g => List.map g _) (funext fun x => ihg (Var.lift f) (env_get_lift hρ x))
  | foldrB _ _ _ ihl ihz ihg =>
      simp only [Expr.map, Expr.eval, ihl f hρ, ihz f hρ]
      exact congrArg (fun k => List.foldr k _ _) (funext₂ fun x acc =>
        ihg (Var.lift (Var.lift f)) (env_get_lift (env_get_lift hρ acc) x))
  | whileB _ _ _ ihb ihi ihs =>
      simp only [Expr.map, Expr.eval, ihb f hρ, ihi f hρ]
      exact congrArg (fun k => whileEval k _ _)
        (funext fun s => ihs (Var.lift f) (env_get_lift hρ s))
  | mGet eqE _ _ _ iheq _ ihm ihk =>
      have heq : ∀ a b, (eqE.map h _root_.id).eval OI₂ (.cons a (.cons b .nil)) =
          eqE.eval OI₁ (.cons a (.cons b .nil)) := fun a b =>
        iheq _root_.id (ρ := .cons a (.cons b .nil)) fun _ => rfl
      simp only [Expr.map, Expr.eval, ihm f hρ, ihk f hρ, heq]
  | mSet eqE _ _ _ _ iheq _ ihm ihk ihv =>
      have heq : ∀ a b, (eqE.map h _root_.id).eval OI₂ (.cons a (.cons b .nil)) =
          eqE.eval OI₁ (.cons a (.cons b .nil)) := fun a b =>
        iheq _root_.id (ρ := .cons a (.cons b .nil)) fun _ => rfl
      simp only [Expr.map, Expr.eval, ihm f hρ, ihk f hρ, ihv f hρ, heq]

/-- `Expr.map` preserves `Expr.costAt` whenever `OI₂` agrees with `OI₁` in cost and evaluation. -/
theorem Expr.map_costAt {S : SortInterp B} {O₁ O₂ : OpSig B} (h : OpHom O₁ O₂)
    (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (hCost : ∀ o, O₂.cost (h.mapOp o) = O₁.cost o)
    (hEval : ∀ o x, h.cod_eq o ▸ OI₂.eval (h.mapOp o) (h.dom_eq o ▸ x) = OI₁.eval o x)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O₁ Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (e.map h f).costAt OI₂ ρ' = e.costAt OI₁ ρ := by
  have hev {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O₁ Γ t)
      {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :=
    Expr.map_eval h OI₁ OI₂ hEval f e hρ
  induction e generalizing Δ with
  | var | unit | bool | nat | none | nil | mEmpty => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih =>
      simp only [Expr.map, Expr.costAt, ih f hρ]
  | op o _ ih =>
      rw [Expr.map, expr_cast_costAt, Expr.costAt, expr_cast_costAt, ih f hρ, hCost o]
      rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb =>
      simp only [Expr.map, Expr.costAt, iha f hρ, ihb f hρ]
  | mGet _ _ _ _ _ _ ihm ihk =>
      simp only [Expr.map, Expr.costAt, Expr.map_cost h hCost, ihm f hρ, ihk f hρ]
  | mSet _ _ _ _ _ _ _ ihm ihk ihv =>
      simp only [Expr.map, Expr.costAt, Expr.map_cost h hCost, ihm f hρ, ihk f hρ, ihv f hρ]
  | take _ _ iha ihb | appendL _ _ iha ihb =>
      simp only [Expr.map, Expr.costAt, iha f hρ, ihb f hρ, hev f _ hρ]
  | letE _ _ iha ihb =>
      simp only [Expr.map, Expr.costAt, iha f hρ, hev f _ hρ, ihb (Var.lift f) (env_get_lift hρ _)]
  | ite _ _ _ ihc iha ihb =>
      simp only [Expr.map, Expr.costAt, ihc f hρ, hev f _ hρ, iha f hρ, ihb f hρ]
  | caseOpt e _ _ ihe ihl ihr | caseSum e _ _ ihe ihl ihr =>
      simp only [Expr.map, Expr.costAt, ihe f hρ, hev f _ hρ]
      cases e.eval OI₁ ρ <;> exact congrArg (fun k => (e.costAt OI₁ ρ + k) + 1)
        (by first | exact ihl f hρ | exact ihl (Var.lift f) (env_get_lift hρ _)
                  | exact ihr (Var.lift f) (env_get_lift hρ _))
  | caseList e _ _ ihe ihn ihc =>
      simp only [Expr.map, Expr.costAt, ihe f hρ, hev f _ hρ]
      cases e.eval OI₁ ρ with
      | nil => exact congrArg (fun k => (e.costAt OI₁ ρ + k) + 1) (ihn f hρ)
      | cons x xs =>
          exact congrArg (fun k => (e.costAt OI₁ ρ + k) + 1)
            (ihc (Var.lift (Var.lift f)) (env_get_lift (env_get_lift (u := .list _) hρ xs) x))
  | findB _ _ ihl ihp | anyB _ _ ihl ihp =>
      simp only [Expr.map, Expr.costAt, ihl f hρ, hev f _ hρ,
        hev (Var.lift f) _ (env_get_lift hρ _), ihp (Var.lift f) (env_get_lift hρ _)]
  | mapB _ _ ihl ihg =>
      simp only [Expr.map, Expr.costAt, ihl f hρ, hev f _ hρ,
        ihg (Var.lift f) (env_get_lift hρ _)]
  | foldrB _ _ _ ihl ihz ihg =>
      simp only [Expr.map, Expr.costAt, ihl f hρ, ihz f hρ, hev f _ hρ,
        hev (Var.lift (Var.lift f)) _ (env_get_lift (env_get_lift hρ _) _),
        ihg (Var.lift (Var.lift f)) (env_get_lift (env_get_lift hρ _) _)]
  | whileB _ _ _ ihb ihi ihs =>
      simp only [Expr.map, Expr.costAt, ihb f hρ, ihi f hρ, hev f _ hρ,
        hev (Var.lift f) _ (env_get_lift hρ _), ihs (Var.lift f) (env_get_lift hρ _)]

/-- `Comp.map` preserves `Comp.size`. -/
theorem Comp.map_size {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B} (h : SigHom O₁ O₂ I₁ I₂)
    (opSz₁ : O₁.Op → ℕ) (opSz₂ : O₂.Op → ℕ) (hSz : ∀ o, opSz₂ (h.op.mapOp o) = opSz₁ o)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t) :
    (c.map h f).size opSz₂ = c.size opSz₁ := by
  induction c generalizing Δ <;>
    simp only [Comp.map, Comp.size, comp_cast_size, expr_cast_size,
      Expr.map_size h.op opSz₁ opSz₂ hSz, *]

/-- `Comp.map` preserves `Comp.cost`. -/
theorem Comp.map_cost {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B} (h : SigHom O₁ O₂ I₁ I₂)
    (hOC : ∀ o, O₂.cost (h.op.mapOp o) = O₁.cost o)
    (hSC : ∀ s, I₂.smp.sCost (h.mapSamp s) = I₁.smp.sCost s)
    (hGC : ∀ g, I₂.qCost (h.mapTag g) = I₁.qCost g)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t) :
    (c.map h f).cost = c.cost := by
  induction c generalizing Δ <;>
    simp only [Comp.map, Comp.cost, comp_cast_cost, expr_cast_cost, Expr.map_cost h.op hOC, *]

/-- `Comp.map` pulls arbitrary target query weights `(w, ws)` back along `(h.mapTag, h.mapSamp)`. -/
theorem Comp.map_queries {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B} (h : SigHom O₁ O₂ I₁ I₂)
    (w : I₂.Tag → ℕ) (ws : I₂.smp.Samp → ℕ)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t) :
    (c.map h f).queries w ws = c.queries (w ∘ h.mapTag) (ws ∘ h.mapSamp) := by
  induction c generalizing Δ <;>
    simp only [Comp.map, Comp.queries, comp_cast_queries, Function.comp_apply, *]

/-- `Comp.map` preserves `Comp.IsStatic`. -/
theorem Comp.map_isStatic {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B} (h : SigHom O₁ O₂ I₁ I₂)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t)
    (hs : c.IsStatic) : (c.map h f).IsStatic := by
  induction c generalizing Δ with
  | ret e => exact e.map_isStatic h.op f hs
  | sample _ e | query _ e =>
      rw [Comp.map, comp_cast_isStatic]
      exact (expr_cast_isStatic _ _).2 (e.map_isStatic h.op f hs)
  | bind _ _ ihc ihk => exact ⟨ihc f hs.1, ihk (Var.lift f) hs.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      exact ⟨b.map_isStatic h.op f hs.1, ihc _ hs.2.1, ihd _ hs.2.2⟩
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      exact ⟨e.map_isStatic h.op f hs.1, ihb (Var.lift f) hs.2⟩
  | consumeFirstM _ l _ mk ihp =>
      exact ⟨l.map_isStatic h.op f hs.1, ihp (Var.lift f) hs.2.1,
        mk.map_isStatic h.op (Var.lift f) hs.2.2⟩
  | foldM _ l z _ ihg =>
      exact ⟨l.map_isStatic h.op f hs.1, z.map_isStatic h.op f hs.2.1,
        ihg (Var.lift (Var.lift f)) hs.2.2⟩

/-- `Comp.map` preserves `Comp.eval` whenever `(OI₂, II₂)` agrees with `(OI₁, II₁)` along `h`. -/
theorem Comp.map_eval {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (h : SigHom O₁ O₂ I₁ I₂)
    (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (II₁ : IfaceInterp S I₁ T) (II₂ : IfaceInterp S I₂ T)
    (hOEval : ∀ o x, h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ x) = OI₁.eval o x)
    (hFwdU : II₂.fwdU = II₁.fwdU)
    (hSEval : ∀ s x, h.sTy_eq s ▸ II₂.smp.samp (h.mapSamp s) (h.sDom_eq s ▸ x) = II₁.smp.samp s x)
    (hGEval : ∀ g x,
      h.qCod_eq g ▸
        (II₂.dec (h.mapTag g) (h.qDom_eq g ▸ x) <$>
          OracleComp.query (II₂.enc (h.mapTag g) (h.qDom_eq g ▸ x))) =
        (II₁.dec g x <$> OracleComp.query (II₁.enc g x)))
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (c.map h f).eval OI₂ II₂ ρ' = c.eval OI₁ II₁ ρ := by
  induction c generalizing Δ with
  | ret e => simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
  | sample s e =>
      rw [Comp.map, comp_cast_eval, Comp.eval, expr_cast_eval,
        Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ, hFwdU]
      have hcast : ∀ {t₁ t₂ : Ty B} (ht : t₁ = t₂) (p : ProbComp (t₁.denote S)),
          ht ▸ OracleComp.interpret II₁.fwdU p = OracleComp.interpret II₁.fwdU (ht ▸ p) := by
        intro _ _ ht _; cases ht; rfl
      rw [hcast (h.sTy_eq s), hSEval s]
      rfl
  | query g e =>
      rw [Comp.map, comp_cast_eval, Comp.eval, expr_cast_eval,
        Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      exact hGEval g (e.eval OI₁ ρ)
  | bind _ _ ihc ihk =>
      simp only [Comp.map, Comp.eval, ihc f hρ]
      exact congrArg (_ >>= ·) (funext fun x => ihk (Var.lift f) (env_get_lift hρ x))
  | ite b _ _ ihc ihd =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f b hρ, ihc f hρ, ihd f hρ]
  | caseOpt e _ _ ihn ihs =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | none => exact ihn f hρ
      | some x => exact ihs (Var.lift f) (env_get_lift hρ x)
  | caseSum e _ _ ihl ihr =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | inl x => exact ihl (Var.lift f) (env_get_lift hρ x)
      | inr y => exact ihr (Var.lift f) (env_get_lift hρ y)
  | iter _ e _ ihb =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      exact congrArg (fun k => OracleComp.iterate _ k _)
        (funext fun a => ihb (Var.lift f) (env_get_lift hρ a))
  | findM _ l _ ihp =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f l hρ]
      exact congrArg (List.findM? · _) (funext fun x => ihp (Var.lift f) (env_get_lift hρ x))
  | anyM _ l _ ihp =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f l hρ]
      exact congrArg (List.anyM · _) (funext fun x => ihp (Var.lift f) (env_get_lift hρ x))
  | mapM _ l _ ihg =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f l hρ]
      exact congrArg (List.mapM · _) (funext fun x => ihg (Var.lift f) (env_get_lift hρ x))
  | consumeFirstM _ l _ mk ihp =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f l hρ]
      rw [show (fun x => (Comp.map h (Var.lift f) _).eval OI₂ II₂ (.cons x ρ')) = _ from
          funext fun x => ihp (Var.lift f) (env_get_lift hρ x),
        show (fun x => (mk.map h.op (Var.lift f)).eval OI₂ (.cons x ρ')) = _ from
          funext fun x => Expr.map_eval h.op OI₁ OI₂ hOEval (Var.lift f) mk (env_get_lift hρ x)]
  | foldM _ l z _ ihg =>
      simp only [Comp.map, Comp.eval, Expr.map_eval h.op OI₁ OI₂ hOEval f l hρ,
        Expr.map_eval h.op OI₁ OI₂ hOEval f z hρ]
      exact congrArg (fun k => List.foldlM k _ _) (funext₂ fun acc x =>
        ihg (Var.lift (Var.lift f)) (env_get_lift (env_get_lift hρ acc) x))

/-- `Comp.map` preserves `Comp.pureEval?`. -/
theorem Comp.map_pureEval? {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B}
    (h : SigHom O₁ O₂ I₁ I₂) (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (hOEval : ∀ o x, h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ x) = OI₁.eval o x)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (c.map h f).pureEval? OI₂ ρ' = c.pureEval? OI₁ ρ := by
  induction c generalizing Δ with
  | ret e => simp only [Comp.map, Comp.pureEval?, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
  | sample s _ =>
      have hnone : ∀ {t₁ t₂ : Ty B} (ht : t₁ = t₂),
          (ht ▸ (none : Option (t₁.denote S))) = none := by rintro _ _ rfl; rfl
      rw [Comp.map, comp_cast_pureEval?, Comp.pureEval?, hnone (h.sTy_eq s)]
      rfl
  | query g _ =>
      have hnone : ∀ {t₁ t₂ : Ty B} (ht : t₁ = t₂),
          (ht ▸ (none : Option (t₁.denote S))) = none := by rintro _ _ rfl; rfl
      rw [Comp.map, comp_cast_pureEval?, Comp.pureEval?, hnone (h.qCod_eq g)]
      rfl
  | iter | findM | anyM | mapM | consumeFirstM | foldM => rfl
  | bind c _ ihc ihk =>
      simp only [Comp.map, Comp.pureEval?, ihc f hρ]
      cases c.pureEval? OI₁ ρ with
      | none => rfl
      | some x => exact ihk (Var.lift f) (env_get_lift hρ x)
  | ite b _ _ ihc ihd =>
      simp only [Comp.map, Comp.pureEval?, Expr.map_eval h.op OI₁ OI₂ hOEval f b hρ,
        ihc f hρ, ihd f hρ]
  | caseOpt e _ _ ihn ihs =>
      simp only [Comp.map, Comp.pureEval?, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | none => exact ihn f hρ
      | some x => exact ihs (Var.lift f) (env_get_lift hρ x)
  | caseSum e _ _ ihl ihr =>
      simp only [Comp.map, Comp.pureEval?, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | inl x => exact ihl (Var.lift f) (env_get_lift hρ x)
      | inr y => exact ihr (Var.lift f) (env_get_lift hρ y)

/-- `Comp.map` preserves `Comp.costAt`. -/
theorem Comp.map_costAt {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B}
    (h : SigHom O₁ O₂ I₁ I₂) (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (hOC : ∀ o, O₂.cost (h.op.mapOp o) = O₁.cost o)
    (hSC : ∀ s, I₂.smp.sCost (h.mapSamp s) = I₁.smp.sCost s)
    (hGC : ∀ g, I₂.qCost (h.mapTag g) = I₁.qCost g)
    (hOEval : ∀ o x, h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ x) = OI₁.eval o x)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (c.map h f).costAt OI₂ ρ' = c.costAt OI₁ ρ := by
  induction c generalizing Δ with
  | ret e => simp only [Comp.map, Comp.costAt, Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f e hρ]
  | sample s e =>
      rw [Comp.map, comp_cast_costAt, Comp.costAt, expr_cast_costAt,
        Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f e hρ, hSC s]
      rfl
  | query g e =>
      rw [Comp.map, comp_cast_costAt, Comp.costAt, expr_cast_costAt,
        Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f e hρ, hGC g]
      rfl
  | bind c _ ihc ihk =>
      simp only [Comp.map, Comp.costAt, ihc f hρ, Comp.map_pureEval? h OI₁ OI₂ hOEval f c hρ]
      cases c.pureEval? OI₁ ρ with
      | none => simp only [Comp.map_cost h hOC hSC hGC]
      | some x => dsimp only; rw [ihk (Var.lift f) (env_get_lift hρ x)]
  | ite b _ _ ihc ihd =>
      simp only [Comp.map, Comp.costAt, Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f b hρ,
        Expr.map_eval h.op OI₁ OI₂ hOEval f b hρ, ihc f hρ, ihd f hρ]
  | caseOpt e _ _ ihn ihs =>
      simp only [Comp.map, Comp.costAt, Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f e hρ,
        Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | none => dsimp only; rw [ihn f hρ]
      | some x => dsimp only; rw [ihs (Var.lift f) (env_get_lift hρ x)]
  | caseSum e _ _ ihl ihr =>
      simp only [Comp.map, Comp.costAt, Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f e hρ,
        Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | inl x => dsimp only; rw [ihl (Var.lift f) (env_get_lift hρ x)]
      | inr y => dsimp only; rw [ihr (Var.lift f) (env_get_lift hρ y)]
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      simp only [Comp.map, Comp.costAt, Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f e hρ,
        Comp.map_cost h hOC hSC hGC]
  | consumeFirstM _ l _ _ _ =>
      simp only [Comp.map, Comp.costAt, Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f l hρ,
        Comp.map_cost h hOC hSC hGC, Expr.map_cost h.op hOC]
  | foldM _ l z _ _ =>
      simp only [Comp.map, Comp.costAt, Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f l hρ,
        Expr.map_costAt h.op OI₁ OI₂ hOC hOEval f z hρ, Comp.map_cost h hOC hSC hGC]

/-- `Comp.map` pulls arbitrary target query weights `(w, ws)` in `Comp.queriesAt` back along
`(h.mapTag, h.mapSamp)`. -/
theorem Comp.map_queriesAt {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ I₂ : IfaceSig B}
    (h : SigHom O₁ O₂ I₁ I₂) (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (hOEval : ∀ o x, h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ x) = OI₁.eval o x)
    (w : I₂.Tag → ℕ) (ws : I₂.smp.Samp → ℕ)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O₁ I₁ Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (c.map h f).queriesAt OI₂ w ws ρ' =
      c.queriesAt OI₁ (w ∘ h.mapTag) (ws ∘ h.mapSamp) ρ := by
  induction c generalizing Δ with
  | ret => rfl
  | sample _ _ | query _ _ =>
      rw [Comp.map, comp_cast_queriesAt]; rfl
  | bind c _ ihc ihk =>
      simp only [Comp.map, Comp.queriesAt, ihc f hρ, Comp.map_pureEval? h OI₁ OI₂ hOEval f c hρ]
      cases c.pureEval? OI₁ ρ with
      | none => simp only [Comp.map_queries]
      | some x => dsimp only; rw [ihk (Var.lift f) (env_get_lift hρ x)]
  | ite b _ _ ihc ihd =>
      simp only [Comp.map, Comp.queriesAt, Expr.map_eval h.op OI₁ OI₂ hOEval f b hρ,
        ihc f hρ, ihd f hρ]
  | caseOpt e _ _ ihn ihs =>
      simp only [Comp.map, Comp.queriesAt, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | none => dsimp only; rw [ihn f hρ]
      | some x => dsimp only; rw [ihs (Var.lift f) (env_get_lift hρ x)]
  | caseSum e _ _ ihl ihr =>
      simp only [Comp.map, Comp.queriesAt, Expr.map_eval h.op OI₁ OI₂ hOEval f e hρ]
      cases e.eval OI₁ ρ with
      | inl x => dsimp only; rw [ihl (Var.lift f) (env_get_lift hρ x)]
      | inr y => dsimp only; rw [ihr (Var.lift f) (env_get_lift hρ y)]
  | iter | findM | anyM | mapM | consumeFirstM | foldM =>
      simp only [Comp.map, Comp.queriesAt, Comp.map_queries]

/-! ### Specializations for `rename`, `liftLeft`, and `liftCoinOnlyRight` -/

/-- Variable renaming preserves `Comp.size`. -/
@[simp] theorem Comp.rename_size {O : OpSig B} {I : IfaceSig B} (opSz : O.Op → ℕ)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (c.rename f).size opSz = c.size opSz :=
  c.map_size (SigHom.id O I) opSz opSz (fun _ => rfl) f

/-- Variable renaming preserves `Comp.cost`. -/
@[simp] theorem Comp.rename_cost {O : OpSig B} {I : IfaceSig B} {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) : (c.rename f).cost = c.cost :=
  c.map_cost (SigHom.id O I) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f

/-- Variable renaming preserves `Comp.queries`. -/
@[simp] theorem Comp.rename_queries {O : OpSig B} {I : IfaceSig B}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (c.rename f).queries w ws = c.queries w ws :=
  c.map_queries (SigHom.id O I) w ws f

/-- Variable renaming preserves `Comp.IsStatic`. -/
theorem Comp.rename_isStatic {O : OpSig B} {I : IfaceSig B} {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) (h : c.IsStatic) :
    (c.rename f).IsStatic :=
  c.map_isStatic (SigHom.id O I) f h

/-- Variable renaming commutes with `Comp.eval` under a matching environment. -/
theorem Comp.rename_eval {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    {ι : Type} {T : OracleSpec ι} (OI : OpsInterp S O) (II : IfaceInterp S I T)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (c.rename f).eval OI II ρ' = c.eval OI II ρ :=
  c.map_eval (SigHom.id O I) OI OI II II (fun _ _ => rfl) rfl (fun _ _ => rfl)
    (fun _ _ => rfl) f hρ

/-- Variable renaming preserves `Comp.costAt` under a matching environment. -/
theorem Comp.rename_costAt {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u)
    (c : Comp O I Γ t) {ρ : Env S Γ} {ρ' : Env S Δ}
    (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (c.rename f).costAt OI ρ' = c.costAt OI ρ :=
  c.map_costAt (SigHom.id O I) OI OI (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) f hρ

/-- Variable renaming preserves `Comp.queriesAt` under a matching environment. -/
theorem Comp.rename_queriesAt {S : SortInterp B} {O : OpSig B} {I : IfaceSig B}
    (OI : OpsInterp S O) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ Δ : List (Ty B)} {t : Ty B} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t)
    {ρ : Env S Γ} {ρ' : Env S Δ} (hρ : ∀ {u} (v : Var Γ u), ρ'.get (f v) = ρ.get v) :
    (c.rename f).queriesAt OI w ws ρ' = c.queriesAt OI w ws ρ :=
  c.map_queriesAt (SigHom.id O I) OI OI (fun _ _ => rfl) w ws f hρ

/-- Lifting a program into the left side pulls `opSz` back along `Sum.inl`. -/
@[simp] theorem Comp.liftLeft_size {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    (opSz : (O₁.sumSame O₂).Op → ℕ) {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) :
    (c.liftLeft (O₂ := O₂) (X₂ := X₂)).size opSz = c.size (opSz ∘ Sum.inl) :=
  c.map_size (SigHom.inl O₁ O₂ I₁ X₂) (opSz ∘ Sum.inl) opSz (fun _ => rfl) _root_.id

/-- Lifting a program into the left side preserves `Comp.cost`. -/
@[simp] theorem Comp.liftLeft_cost {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) :
    (c.liftLeft (O₂ := O₂) (X₂ := X₂)).cost = c.cost :=
  c.map_cost (SigHom.inl O₁ O₂ I₁ X₂) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _root_.id

/-- Lifting a program into the left side pulls sampler weights back along `Sum.inl`. -/
@[simp] theorem Comp.liftLeft_queries {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    (w : (I₁.sumCoinOnlySame X₂).Tag → ℕ) (ws : (I₁.sumCoinOnlySame X₂).smp.Samp → ℕ)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) :
    Comp.queries (I := I₁.sumCoinOnlySame X₂) w ws (c.liftLeft (O₂ := O₂) (X₂ := X₂)) =
      Comp.queries (I := I₁) w (ws ∘ Sum.inl) c :=
  c.map_queries (SigHom.inl O₁ O₂ I₁ X₂) w ws _root_.id

/-- Lifting a program into the left side preserves `Comp.IsStatic`. -/
theorem Comp.liftLeft_isStatic {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) (h : c.IsStatic) :
    (c.liftLeft (O₂ := O₂) (X₂ := X₂)).IsStatic :=
  c.map_isStatic (SigHom.inl O₁ O₂ I₁ X₂) _root_.id h

/-- Evaluating a left-lifted program in the sum interpretation agrees with evaluating it in
`(OI₁, II₁)`. -/
theorem Comp.liftLeft_eval {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ : IfaceSig B}
    {X₂ : SampSig B} {ι : Type} {T : OracleSpec ι}
    (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (II₁ : IfaceInterp S I₁ T) (SI₂ : SampInterp S X₂)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) (ρ : Env S Γ) :
    (c.liftLeft (O₂ := O₂) (X₂ := X₂)).eval (OI₁.sumSame OI₂) (II₁.sumCoinOnlySame SI₂) ρ =
      c.eval OI₁ II₁ ρ :=
  c.map_eval (SigHom.inl O₁ O₂ I₁ X₂) OI₁ (OI₁.sumSame OI₂) II₁ (II₁.sumCoinOnlySame SI₂)
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) _root_.id fun _ => rfl

/-- Lifting a program into the left side preserves `Comp.costAt`. -/
theorem Comp.liftLeft_costAt {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ : IfaceSig B}
    {X₂ : SampSig B} (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) (ρ : Env S Γ) :
    (c.liftLeft (O₂ := O₂) (X₂ := X₂)).costAt (OI₁.sumSame OI₂) ρ = c.costAt OI₁ ρ :=
  c.map_costAt (SigHom.inl O₁ O₂ I₁ X₂) OI₁ (OI₁.sumSame OI₂) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) _root_.id fun _ => rfl

/-- Lifting a program into the left side pulls `Comp.queriesAt` sampler weights back along
`Sum.inl`. -/
theorem Comp.liftLeft_queriesAt {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ : IfaceSig B}
    {X₂ : SampSig B} (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (w : (I₁.sumCoinOnlySame X₂).Tag → ℕ) (ws : (I₁.sumCoinOnlySame X₂).smp.Samp → ℕ)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₁ I₁ Γ t) (ρ : Env S Γ) :
    Comp.queriesAt (I := I₁.sumCoinOnlySame X₂) (OI₁.sumSame OI₂) w ws
        (c.liftLeft (O₂ := O₂) (X₂ := X₂)) ρ =
      Comp.queriesAt (I := I₁) OI₁ w (ws ∘ Sum.inl) c ρ :=
  c.map_queriesAt (SigHom.inl O₁ O₂ I₁ X₂) OI₁ (OI₁.sumSame OI₂) (fun _ _ => rfl) w ws
    _root_.id fun _ => rfl

/-- Lifting a coin-only program into the right side pulls `opSz` back along `Sum.inr`. -/
@[simp] theorem Comp.liftCoinOnlyRight_size {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    (opSz : (O₁.sumSame O₂).Op → ℕ) {Γ : List (Ty B)} {t : Ty B}
    (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) :
    (c.liftCoinOnlyRight (O₁ := O₁) (I := I₁)).size opSz = c.size (opSz ∘ Sum.inr) :=
  c.map_size (SigHom.inrCoinOnly O₁ O₂ I₁ X₂) (opSz ∘ Sum.inr) opSz (fun _ => rfl) _root_.id

/-- Lifting a coin-only program into the right side preserves `Comp.cost`. -/
@[simp] theorem Comp.liftCoinOnlyRight_cost {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) :
    (c.liftCoinOnlyRight (O₁ := O₁) (I := I₁)).cost = c.cost :=
  c.map_cost (SigHom.inrCoinOnly O₁ O₂ I₁ X₂) (fun _ => rfl) (fun _ => rfl)
    (fun g => g.elim) _root_.id

/-- Lifting a coin-only program into the right side pulls `(w, ws)` back to
`(Empty.elim, ws ∘ Sum.inr)`. -/
@[simp] theorem Comp.liftCoinOnlyRight_queries {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    (w : (I₁.sumCoinOnlySame X₂).Tag → ℕ) (ws : (I₁.sumCoinOnlySame X₂).smp.Samp → ℕ)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) :
    Comp.queries (I := I₁.sumCoinOnlySame X₂) w ws (c.liftCoinOnlyRight (O₁ := O₁) (I := I₁)) =
      c.queries Empty.elim (ws ∘ Sum.inr) :=
  (c.map_queries (SigHom.inrCoinOnly O₁ O₂ I₁ X₂) w ws _root_.id).trans
    (congrArg (fun f => c.queries f (ws ∘ Sum.inr)) (funext fun x => x.elim))

/-- A coin-only program has zero weighted target queries when sampler weights are `0`. -/
@[simp] theorem Comp.queries_coinOnly_zero {O : OpSig B} {X : SampSig B}
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O (IfaceSig.coinOnly X) Γ t) :
    c.queries Empty.elim (fun _ => 0) = 0 :=
  c.queries_zero_of_zero Empty.elim (fun _ => 0) (fun g => Empty.elim g) (fun _ => rfl)

/-- Lifting a coin-only program into the right side preserves `Comp.IsStatic`. -/
theorem Comp.liftCoinOnlyRight_isStatic {O₁ O₂ : OpSig B} {I₁ : IfaceSig B} {X₂ : SampSig B}
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) (h : c.IsStatic) :
    (c.liftCoinOnlyRight (O₁ := O₁) (I := I₁)).IsStatic :=
  c.map_isStatic (SigHom.inrCoinOnly O₁ O₂ I₁ X₂) _root_.id h

/-- Evaluating a right-lifted coin-only program in the sum interpretation agrees with evaluating it
under `IfaceInterp.ofCoinForwarder II₁.fwdU SI₂`. -/
theorem Comp.liftCoinOnlyRight_eval {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ : IfaceSig B}
    {X₂ : SampSig B} {ι : Type} {T : OracleSpec ι}
    (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (II₁ : IfaceInterp S I₁ T) (SI₂ : SampInterp S X₂)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) (ρ : Env S Γ) :
    (c.liftCoinOnlyRight (O₁ := O₁) (I := I₁)).eval (OI₁.sumSame OI₂) (II₁.sumCoinOnlySame SI₂) ρ =
      c.eval OI₂ (IfaceInterp.ofCoinForwarder II₁.fwdU SI₂) ρ :=
  c.map_eval (SigHom.inrCoinOnly O₁ O₂ I₁ X₂) OI₂ (OI₁.sumSame OI₂)
    (IfaceInterp.ofCoinForwarder II₁.fwdU SI₂) (II₁.sumCoinOnlySame SI₂)
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun g => g.elim) _root_.id fun _ => rfl

/-- Lifting a coin-only program into the right side preserves `Comp.costAt`. -/
theorem Comp.liftCoinOnlyRight_costAt {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ : IfaceSig B}
    {X₂ : SampSig B} (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) (ρ : Env S Γ) :
    (c.liftCoinOnlyRight (O₁ := O₁) (I := I₁)).costAt (OI₁.sumSame OI₂) ρ = c.costAt OI₂ ρ :=
  c.map_costAt (SigHom.inrCoinOnly O₁ O₂ I₁ X₂) OI₂ (OI₁.sumSame OI₂) (fun _ => rfl)
    (fun _ => rfl) (fun g => g.elim) (fun _ _ => rfl) _root_.id fun _ => rfl

/-- Lifting a coin-only program into the right side pulls `Comp.queriesAt` back to
`(Empty.elim, ws ∘ Sum.inr)`. -/
theorem Comp.liftCoinOnlyRight_queriesAt {S : SortInterp B} {O₁ O₂ : OpSig B} {I₁ : IfaceSig B}
    {X₂ : SampSig B} (OI₁ : OpsInterp S O₁) (OI₂ : OpsInterp S O₂)
    (w : (I₁.sumCoinOnlySame X₂).Tag → ℕ) (ws : (I₁.sumCoinOnlySame X₂).smp.Samp → ℕ)
    {Γ : List (Ty B)} {t : Ty B} (c : Comp O₂ (IfaceSig.coinOnly X₂) Γ t) (ρ : Env S Γ) :
    Comp.queriesAt (I := I₁.sumCoinOnlySame X₂) (OI₁.sumSame OI₂) w ws
        (c.liftCoinOnlyRight (O₁ := O₁) (I := I₁)) ρ =
      c.queriesAt OI₂ Empty.elim (ws ∘ Sum.inr) ρ :=
  (c.map_queriesAt (SigHom.inrCoinOnly O₁ O₂ I₁ X₂) OI₂ (OI₁.sumSame OI₂) (fun _ _ => rfl)
    w ws _root_.id (ρ := ρ) fun _ => rfl).trans
    (congrArg (fun f => c.queriesAt OI₂ f (ws ∘ Sum.inr) ρ) (funext fun x => x.elim))

end Mapping

/-! ## 4. Concrete Closed-Form Evaluation Witness -/

/-- Closed-form evaluation witness verifying that `Comp.liftLeft` (on a program with both `sample`
and `query` nodes) and `Comp.liftCoinOnlyRight` (on a coin-only `sample` program) evaluate to their
expected `OracleComp` terms and preserve syntactic size under the default unit `opSz`. -/
private example :
    let O : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim,
        widthDelta := Empty.elim, widthDelta_le_cost := fun o => o.elim }
    let X : SampSig Empty :=
      { Samp := Unit, sDom := fun _ => .unit, sTy := fun _ => .bool,
        sCost := fun _ => 1, sWidthDelta := fun _ => 1, sWidthDelta_le_sCost := fun _ => le_rfl }
    let I : IfaceSig Empty :=
      { Tag := Unit, dom := fun _ => .bool, cod := fun _ => .bool,
        qCost := fun _ => 1, qWidthDelta := fun _ => 1, qWidthDelta_le_qCost := fun _ => le_rfl,
        smp := X }
    let S : SortInterp Empty := ⟨Empty.elim, fun b => b.elim, fun b => b.elim⟩
    let OI : OpsInterp S O := ⟨fun o => o.elim⟩
    let SI : SampInterp S X := ⟨fun () () => ProbComp.uniform Bool⟩
    let II : IfaceInterp S I (unifSpec ⊕ₒ fun _ : Bool => Bool) :=
      { fwdU := fun n => OracleComp.query (Sum.inl n)
        enc := fun () b => Sum.inr b
        dec := fun () _ r => r
        smp := SI }
    let cLeft : Comp O I [.bool] .bool :=
      .bind (.sample () .unit) (.bind (.query () .v0) (.ret (.and .v0 .v2)))
    let cRight : Comp O (IfaceSig.coinOnly X) [.bool] .bool :=
      .bind (.sample () .unit) (.ret (.and .v0 .v1))
    (cLeft.liftLeft (O₂ := O) (X₂ := X)).size = cLeft.size ∧
    (cRight.liftCoinOnlyRight (O₁ := O) (I := I)).size = cRight.size ∧
    (cLeft.liftLeft (O₂ := O) (X₂ := X)).eval (OI.sumSame OI) (II.sumCoinOnlySame SI)
        (.cons true .nil) =
      (OracleComp.interpret II.fwdU (ProbComp.uniform Bool) >>= fun b =>
        OracleComp.query (Sum.inr b) >>= fun r => pure (r && true)) ∧
    (cRight.liftCoinOnlyRight (O₁ := O) (I := I)).eval (OI.sumSame OI) (II.sumCoinOnlySame SI)
        (.cons true .nil) =
      OracleComp.interpret II.fwdU (ProbComp.uniform Bool >>= fun b => pure (b && true)) := by
  intro O X I S OI SI II cLeft cRight
  refine ⟨Comp.liftLeft_size _ _, Comp.liftCoinOnlyRight_size _ _, ?_, ?_⟩
  · rw [Comp.liftLeft_eval]
    simp only [cLeft, Comp.eval, Expr.eval, Expr.v0, Expr.v2, II, SI,
      map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
    rfl
  · rw [Comp.liftCoinOnlyRight_eval, Comp.eval_ofCoinForwarder]
    change OracleComp.interpret II.fwdU
      (OracleComp.interpret ProbComp.unifFin (ProbComp.uniform Bool) >>=
        fun b => pure (b && true)) = _
    rw [ProbComp.interpret_unifFin]

end Cslib.Computability.CostedIR
