/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Combinators
public import CslibFrontier.Computability.CostedIR.CompSemEquiv
import CslibFrontier.Foundations.Control.Monad.FindM
import CslibFrontier.Foundations.Control.Monad.MapM

/-!
# Heterogeneous-Sort Signature Embeddings and Syntax Transport for `CostedIR`

Extends the same-sort signature homomorphisms (`OpHom`, `SigHom`) of
`CslibFrontier/Computability/CostedIR/Combinators.lean` to embeddings between **distinct**
base-sort universes `B₁` and `B₂`:

1. **Base-sort transport and embeddings (`SortEmbed`):** maps types (`Ty.mapBase`), de Bruijn
   variables (`Var.mapBase`), values (`SortEmbed.toVal` / `SortEmbed.ofVal`), and environments
   (`SortEmbed.toEnv`) across any base-sort equivalence `S₁ → S₂` preserving `words`, with
   disjoint-sum sort interpretations (`SortInterp.sum`) and canonical injections
   (`SortEmbed.inl`, `SortEmbed.inr`).
2. **Heterogeneous signature homomorphisms (`HeteroOpHom`, `HeteroSigHom`):** transports
   expressions (`Expr.mapBase`) and computations (`Comp.mapBase`) across base-sort maps,
   preserving AST size, static cost, static width, staticness, comparator admissibility
   (`UsesKeyOrd`), query counts, pure evaluation, dynamic `costAt` / `queriesAt`, and monadic
   evaluation (`Comp.mapBase_eval`).

## Main definitions

- `Ty.mapBase`, `Var.mapBase`, `SortInterp.sum`, `SortEmbed`, `SortEmbed.inl`, `SortEmbed.inr`,
  `SortEmbed.toVal`, `SortEmbed.ofVal`, `SortEmbed.toEnv`: base-sort transport and embeddings.
- `HeteroOpHom`, `HeteroSigHom`, `Expr.mapBase`, `Comp.mapBase`: heterogeneous signature
  homomorphisms and syntax transport.

## Main results

- `SortEmbed.ofVal_toVal`, `SortEmbed.toVal_ofVal`, `SortEmbed.fits_toVal_iff`,
  `SortEmbed.fits_ofVal_iff`: round-trip and width-bound invariance of sort embeddings.
- `Expr.mapBase_size`, `Expr.mapBase_cost`, `Expr.mapBase_staticWidth`, `Expr.mapBase_isStatic`,
  `Expr.mapBase_eval`, `Expr.mapBase_costAt`, `Expr.mapBase_usesKeyOrd`: expression transport laws.
- `Comp.mapBase_size`, `Comp.mapBase_cost`, `Comp.mapBase_queries`, `Comp.mapBase_isStatic`,
  `Comp.mapBase_usesKeyOrd`, `Comp.mapBase_pureEval?`, `Comp.mapBase_costAt`,
  `Comp.mapBase_queriesAt`, `Comp.mapBase_eval`: computation transport laws.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib
open Cslib.ForMathlib.List (findM?_nil findM?_cons)

/-! ## 1. Base-Sort Transport and Embeddings (`SortEmbed`) -/

section SortTransport

/-- Maps base-sort tags `f : B₁ → B₂` functorially across `Ty`. -/
@[expose] def Ty.mapBase {B₁ B₂ : Type} (f : B₁ → B₂) : Ty B₁ → Ty B₂
  | .base b => .base (f b)
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .opt t => .opt (t.mapBase f)
  | .prod t u => .prod (t.mapBase f) (u.mapBase f)
  | .sum t u => .sum (t.mapBase f) (u.mapBase f)
  | .list t => .list (t.mapBase f)
  | .map cap k v => .map cap (k.mapBase f) (v.mapBase f)

/-- `Ty.mapBase` preserves `Ty.mapFree`. -/
@[simp] theorem Ty.mapFree_mapBase {B₁ B₂ : Type} (f : B₁ → B₂) :
    ∀ (t : Ty B₁), (t.mapBase f).mapFree = t.mapFree
  | .base _ | .unit | .bool | .nat | .map _ _ _ => rfl
  | .opt t | .list t => t.mapFree_mapBase f
  | .prod t u | .sum t u => by
      simp only [Ty.mapBase, Ty.mapFree, t.mapFree_mapBase f, u.mapFree_mapBase f]

/-- Maps de Bruijn variables through `Ty.mapBase f`. -/
@[expose] def Var.mapBase {B₁ B₂ : Type} (f : B₁ → B₂) :
    {Γ : List (Ty B₁)} → {t : Ty B₁} → Var Γ t → Var (Γ.map (Ty.mapBase f)) (t.mapBase f)
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (v.mapBase f)

/-- Disjoint sum of sort interpretations over `B₁ ⊕ B₂`, preserving `words` and `heapWords`. -/
@[expose] def SortInterp.sum {B₁ B₂ : Type} (S₁ : SortInterp B₁) (S₂ : SortInterp B₂) :
    SortInterp (B₁ ⊕ B₂) where
  den := Sum.elim S₁.den S₂.den
  words
    | .inl b, x => S₁.words b x
    | .inr b, x => S₂.words b x
  heapWords
    | .inl b, x => S₁.heapWords b x
    | .inr b, x => S₂.heapWords b x

/-- Bit-width-preserving base-sort equivalence along `mapB : B₁ → B₂` from `S₁` into `S₂`. -/
structure SortEmbed {B₁ B₂ : Type} (mapB : B₁ → B₂) (S₁ : SortInterp B₁) (S₂ : SortInterp B₂) where
  /-- Per-sort carrier equivalence. -/
  equiv : ∀ b, S₁.den b ≃ S₂.den (mapB b)
  /-- Bit-width preservation (`words`). -/
  words_eq : ∀ b x, S₂.words (mapB b) (equiv b x) = S₁.words b x

/-- Left summand embedding `S₁ → S₁.sum S₂`. -/
@[expose] def SortEmbed.inl {B₁ B₂ : Type} (S₁ : SortInterp B₁) (S₂ : SortInterp B₂) :
    SortEmbed Sum.inl S₁ (S₁.sum S₂) where
  equiv _ := Equiv.refl _
  words_eq _ _ := rfl

/-- Right summand embedding `S₂ → S₁.sum S₂`. -/
@[expose] def SortEmbed.inr {B₁ B₂ : Type} (S₁ : SortInterp B₁) (S₂ : SortInterp B₂) :
    SortEmbed Sum.inr S₂ (S₁.sum S₂) where
  equiv _ := Equiv.refl _
  words_eq _ _ := rfl

namespace SortEmbed

variable {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
  (e : SortEmbed mapB S₁ S₂)

/-- Forward value transport `t.denote S₁ → (t.mapBase mapB).denote S₂`. -/
@[expose] def toVal : (t : Ty B₁) → t.denote S₁ → (t.mapBase mapB).denote S₂
  | .base b, x => e.equiv b x
  | .unit, x | .bool, x | .nat, x => x
  | .opt t, x => x.map (toVal t)
  | .prod t u, (a, b) => (toVal t a, toVal u b)
  | .sum t _, .inl a => .inl (toVal t a)
  | .sum _ u, .inr b => .inr (toVal u b)
  | .list t, l => l.map (toVal t)
  | .map _ k v, l => l.map fun (a, b) => (toVal k a, toVal v b)

/-- Inverse value transport `(t.mapBase mapB).denote S₂ → t.denote S₁`. -/
@[expose] def ofVal : (t : Ty B₁) → (t.mapBase mapB).denote S₂ → t.denote S₁
  | .base b, x => (e.equiv b).symm x
  | .unit, x | .bool, x | .nat, x => x
  | .opt t, x => x.map (ofVal t)
  | .prod t u, (a, b) => (ofVal t a, ofVal u b)
  | .sum t _, .inl a => .inl (ofVal t a)
  | .sum _ u, .inr b => .inr (ofVal u b)
  | .list t, l => l.map (ofVal t)
  | .map _ k v, l => l.map fun (a, b) => (ofVal k a, ofVal v b)

/-- `ofVal` is left-inverse to `toVal`. -/
@[simp] theorem ofVal_toVal : ∀ (t : Ty B₁) (x : t.denote S₁), e.ofVal t (e.toVal t x) = x
  | .base b, x => (e.equiv b).symm_apply_apply x
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt _, none => rfl
  | .opt t, some x => congrArg some (ofVal_toVal t x)
  | .prod t u, (a, b) => Prod.ext (ofVal_toVal t a) (ofVal_toVal u b)
  | .sum t _, .inl a => congrArg Sum.inl (ofVal_toVal t a)
  | .sum _ u, .inr b => congrArg Sum.inr (ofVal_toVal u b)
  | .list t, l => by
      simp only [toVal, ofVal, List.map_map]
      exact List.map_id'' (fun x => ofVal_toVal t x) l
  | .map _ k v, l => by
      simp only [toVal, ofVal, List.map_map]
      exact List.map_id'' (fun p => Prod.ext (ofVal_toVal k p.1) (ofVal_toVal v p.2)) l

/-- `toVal` is left-inverse to `ofVal`. -/
@[simp] theorem toVal_ofVal :
    ∀ (t : Ty B₁) (y : (t.mapBase mapB).denote S₂), e.toVal t (e.ofVal t y) = y
  | .base b, y => (e.equiv b).apply_symm_apply y
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt _, none => rfl
  | .opt t, some y => congrArg some (toVal_ofVal t y)
  | .prod t u, (a, b) => Prod.ext (toVal_ofVal t a) (toVal_ofVal u b)
  | .sum t _, .inl a => congrArg Sum.inl (toVal_ofVal t a)
  | .sum _ u, .inr b => congrArg Sum.inr (toVal_ofVal u b)
  | .list t, l => by
      dsimp only [Ty.mapBase, Ty.denote] at l
      dsimp only [toVal, ofVal]
      rw [List.map_map]
      exact List.map_id'' (fun y => toVal_ofVal t y) l
  | .map _ k v, l => by
      dsimp only [Ty.mapBase, Ty.denote] at l
      dsimp only [toVal, ofVal]
      rw [List.map_map]
      exact List.map_id'' (fun p => Prod.ext (toVal_ofVal k p.1) (toVal_ofVal v p.2)) l

/-- `toVal` preserves `Ty.Fits` exactly. -/
theorem fits_toVal_iff (W : ℕ) :
    ∀ (t : Ty B₁) (x : t.denote S₁), (t.mapBase mapB).Fits S₂ W (e.toVal t x) ↔ t.Fits S₁ W x
  | .base b, x => by simp only [Ty.mapBase, Ty.Fits, toVal, e.words_eq]
  | .unit, _ | .bool, _ | .nat, _ => Iff.rfl
  | .opt _, none => Iff.rfl
  | .opt t, some x => fits_toVal_iff W t x
  | .prod t u, (a, b) => and_congr (fits_toVal_iff W t a) (fits_toVal_iff W u b)
  | .sum t _, .inl a => fits_toVal_iff W t a
  | .sum _ u, .inr b => fits_toVal_iff W u b
  | .list t, l => by
      simp only [Ty.mapBase, toVal, Ty.Fits, List.length_map, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ =>
        fits_toVal_iff W t x)
  | .map _ k v, l => by
      simp only [Ty.mapBase, toVal, Ty.Fits, List.length_map, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact and_congr Iff.rfl (forall_congr' fun p => imp_congr_right fun _ =>
        and_congr (fits_toVal_iff W k p.1) (fits_toVal_iff W v p.2))

/-- `ofVal` preserves `Ty.Fits` exactly. -/
theorem fits_ofVal_iff (W : ℕ) (t : Ty B₁) (y : (t.mapBase mapB).denote S₂) :
    t.Fits S₁ W (e.ofVal t y) ↔ (t.mapBase mapB).Fits S₂ W y := by
  rw [← e.fits_toVal_iff W t (e.ofVal t y), e.toVal_ofVal]

/-- Transport an environment `Env S₁ Γ` along `e`. -/
@[expose] def toEnv : {Γ : List (Ty B₁)} → Env S₁ Γ → Env S₂ (Γ.map (Ty.mapBase mapB))
  | [], .nil => .nil
  | t :: _, .cons x ρ => .cons (e.toVal t x) (toEnv ρ)

/-- `toEnv` commutes with variable lookup. -/
@[simp] theorem get_toEnv :
    ∀ {Γ : List (Ty B₁)} {t : Ty B₁} (v : Var Γ t) (ρ : Env S₁ Γ),
      (e.toEnv ρ).get (v.mapBase mapB) = e.toVal t (ρ.get v)
  | _ :: _, _, .zero, .cons _ _ => rfl
  | _ :: _, _, .succ v, .cons _ ρ => get_toEnv v ρ

end SortEmbed

end SortTransport

/-! ## 2. Heterogeneous Signature Homomorphisms and Syntax Transport -/

section HeteroSyntax

/-- Type-preserving homomorphism between operation signatures over distinct base-sort types
`B₁` and `B₂` along a fixed base-sort tag map `mapB : B₁ → B₂`. -/
structure HeteroOpHom {B₁ B₂ : Type} (mapB : B₁ → B₂) (O₁ : OpSig B₁) (O₂ : OpSig B₂) where
  /-- Atomic operation map. -/
  mapOp : O₁.Op → O₂.Op
  /-- Domain type preservation. -/
  dom_eq : ∀ o, (O₁.dom o).mapBase mapB = O₂.dom (mapOp o)
  /-- Codomain type preservation. -/
  cod_eq : ∀ o, O₂.cod (mapOp o) = (O₁.cod o).mapBase mapB

/-- Type-preserving homomorphism between `(O₁, I₁)` over `B₁` and `(O₂, I₂)` over `B₂` along a fixed
base-sort tag map `mapB : B₁ → B₂`. -/
structure HeteroSigHom {B₁ B₂ : Type} (mapB : B₁ → B₂) (O₁ : OpSig B₁) (O₂ : OpSig B₂)
    (I₁ : IfaceSig B₁) (I₂ : IfaceSig B₂) where
  /-- Underlying atomic operation homomorphism. -/
  op : HeteroOpHom mapB O₁ O₂
  /-- Internal sampler tag map. -/
  mapSamp : I₁.smp.Samp → I₂.smp.Samp
  /-- Sampler domain preservation. -/
  sDom_eq : ∀ s, (I₁.smp.sDom s).mapBase mapB = I₂.smp.sDom (mapSamp s)
  /-- Sampler codomain preservation. -/
  sTy_eq : ∀ s, I₂.smp.sTy (mapSamp s) = (I₁.smp.sTy s).mapBase mapB
  /-- External oracle tag map. -/
  mapTag : I₁.Tag → I₂.Tag
  /-- Query domain preservation. -/
  qDom_eq : ∀ g, (I₁.dom g).mapBase mapB = I₂.dom (mapTag g)
  /-- Query codomain preservation. -/
  qCod_eq : ∀ g, I₂.cod (mapTag g) = (I₁.cod g).mapBase mapB

/-- Maps an `Expr` across `h : HeteroOpHom mapB O₁ O₂`. -/
@[expose] def Expr.mapBase {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    (h : HeteroOpHom mapB O₁ O₂) :
    {Γ : List (Ty B₁)} → {t : Ty B₁} →
    Expr O₁ Γ t → Expr O₂ (Γ.map (Ty.mapBase mapB)) (t.mapBase mapB)
  | _, _, .var v => .var (v.mapBase mapB)
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (a.mapBase h) (b.mapBase h)
  | _, _, .sub a b => .sub (a.mapBase h) (b.mapBase h)
  | _, _, .mulK k a => .mulK k (a.mapBase h)
  | _, _, .divK k a => .divK k (a.mapBase h)
  | _, _, .modK k a => .modK k (a.mapBase h)
  | _, _, .lt a b => .lt (a.mapBase h) (b.mapBase h)
  | _, _, .eqN a b => .eqN (a.mapBase h) (b.mapBase h)
  | _, _, .not a => .not (a.mapBase h)
  | _, _, .and a b => .and (a.mapBase h) (b.mapBase h)
  | _, _, .ite c a b => .ite (c.mapBase h) (a.mapBase h) (b.mapBase h)
  | _, _, .pair a b => .pair (a.mapBase h) (b.mapBase h)
  | _, _, .fst a => .fst (a.mapBase h)
  | _, _, .snd a => .snd (a.mapBase h)
  | _, _, .inl a => .inl (a.mapBase h)
  | _, _, .inr a => .inr (a.mapBase h)
  | _, _, .none => .none
  | _, _, .some a => .some (a.mapBase h)
  | _, _, .caseOpt e n s => .caseOpt (e.mapBase h) (n.mapBase h) (s.mapBase h)
  | _, _, .caseSum e l r => .caseSum (e.mapBase h) (l.mapBase h) (r.mapBase h)
  | _, _, .caseList e n c => .caseList (e.mapBase h) (n.mapBase h) (c.mapBase h)
  | _, _, .letE e b => .letE (e.mapBase h) (b.mapBase h)
  | _, _, .op o a => h.cod_eq o ▸ .op (h.mapOp o) (h.dom_eq o ▸ a.mapBase h)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (x.mapBase h) (l.mapBase h)
  | _, _, .len l => .len (l.mapBase h)
  | _, _, .take n l => .take (n.mapBase h) (l.mapBase h)
  | _, _, .appendL a b => .appendL (a.mapBase h) (b.mapBase h)
  | _, _, .findB l p => .findB (l.mapBase h) (p.mapBase h)
  | _, _, .anyB l p => .anyB (l.mapBase h) (p.mapBase h)
  | _, _, .mapB l g => .mapB (l.mapBase h) (g.mapBase h)
  | _, _, .foldrB l z g => .foldrB (l.mapBase h) (z.mapBase h) (g.mapBase h)
  | _, _, .whileB b i s => .whileB (b.mapBase h) (i.mapBase h) (s.mapBase h)
  | _, _, .mEmpty => .mEmpty
  | _, _, .mGet eqE ltE m k =>
      .mGet (eqE.mapBase h) (ltE.mapBase h) (m.mapBase h) (k.mapBase h)
  | _, _, .mSet eqE ltE m k v =>
      .mSet (eqE.mapBase h) (ltE.mapBase h) (m.mapBase h) (k.mapBase h) (v.mapBase h)

/-- Maps a `Comp` across `h : HeteroSigHom mapB O₁ O₂ I₁ I₂`. -/
@[expose] def Comp.mapBase {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂} (h : HeteroSigHom mapB O₁ O₂ I₁ I₂) :
    {Γ : List (Ty B₁)} → {t : Ty B₁} →
    Comp O₁ I₁ Γ t → Comp O₂ I₂ (Γ.map (Ty.mapBase mapB)) (t.mapBase mapB)
  | _, _, .ret e => .ret (e.mapBase h.op)
  | _, _, .bind c k => .bind (c.mapBase h) (k.mapBase h)
  | _, _, .ite b c d => .ite (b.mapBase h.op) (c.mapBase h) (d.mapBase h)
  | _, _, .caseOpt e n s => .caseOpt (e.mapBase h.op) (n.mapBase h) (s.mapBase h)
  | _, _, .caseSum e l r => .caseSum (e.mapBase h.op) (l.mapBase h) (r.mapBase h)
  | _, _, .sample s e => h.sTy_eq s ▸ .sample (h.mapSamp s) (h.sDom_eq s ▸ e.mapBase h.op)
  | _, _, .query g e => h.qCod_eq g ▸ .query (h.mapTag g) (h.qDom_eq g ▸ e.mapBase h.op)
  | _, _, .iter n e body => .iter n (e.mapBase h.op) (body.mapBase h)
  | _, _, .findM K l p => .findM K (l.mapBase h.op) (p.mapBase h)
  | _, _, .anyM K l p => .anyM K (l.mapBase h.op) (p.mapBase h)
  | _, _, .mapM K l g => .mapM K (l.mapBase h.op) (g.mapBase h)
  | _, _, .consumeFirstM K l p mk =>
      .consumeFirstM K (l.mapBase h.op) (p.mapBase h) (mk.mapBase h.op)
  | _, _, .foldM K l z g => .foldM K (l.mapBase h.op) (z.mapBase h.op) (g.mapBase h)

section TransportProofs

private theorem expr_cast_staticWidth {B : Type} {O : OpSig B} {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (W : ℕ) (ht : t₁ = t₂) (e : Expr O Γ t₁) :
    (ht ▸ e : Expr O Γ t₂).staticWidth W = e.staticWidth W := by cases ht; rfl

private theorem expr_cast_usesKeyOrd {B : Type} {O : OpSig B} {Γ : List (Ty B)} {t₁ t₂ : Ty B}
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (ht : t₁ = t₂) (e : Expr O Γ t₁) :
    UsesKeyOrd keyOrd (ht ▸ e : Expr O Γ t₂) ↔ UsesKeyOrd keyOrd e := by cases ht; rfl

private theorem comp_cast_usesKeyOrd {B : Type} {O : OpSig B} {I : IfaceSig B} {Γ : List (Ty B)}
    {t₁ t₂ : Ty B} (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (ht : t₁ = t₂)
    (c : Comp O I Γ t₁) :
    (ht ▸ c : Comp O I Γ t₂).UsesKeyOrd keyOrd ↔ c.UsesKeyOrd keyOrd := by cases ht; rfl

/-- `Expr.mapBase` preserves syntactic `Expr.size`. -/
theorem Expr.mapBase_size {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    (h : HeteroOpHom mapB O₁ O₂) (opSz₁ : O₁.Op → ℕ) (opSz₂ : O₂.Op → ℕ)
    (hSz : ∀ o, opSz₂ (h.mapOp o) = opSz₁ o)
    {Γ : List (Ty B₁)} {t : Ty B₁} (e : Expr O₁ Γ t) :
    (e.mapBase h).size opSz₂ = e.size opSz₁ := by
  induction e with
  | op o a ih => simp only [Expr.mapBase, expr_cast_size, Expr.size, ih, hSz]
  | _ => simp_all only [Expr.mapBase, Expr.size, Ty.mapBase, List.map]

/-- `Expr.mapBase` preserves declared `Expr.cost`. -/
theorem Expr.mapBase_cost {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    (h : HeteroOpHom mapB O₁ O₂) (hCost : ∀ o, O₂.cost (h.mapOp o) = O₁.cost o)
    {Γ : List (Ty B₁)} {t : Ty B₁} (e : Expr O₁ Γ t) :
    (e.mapBase h).cost = e.cost := by
  induction e with
  | op o a ih => simp only [Expr.mapBase, expr_cast_cost, Expr.cost, ih, hCost]
  | _ => simp_all only [Expr.mapBase, Expr.cost, Ty.mapBase, List.map]

/-- `Expr.mapBase` preserves `Expr.staticWidth`. -/
theorem Expr.mapBase_staticWidth {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    (h : HeteroOpHom mapB O₁ O₂) (hCost : ∀ o, O₂.cost (h.mapOp o) = O₁.cost o)
    (hW : ∀ o, O₂.widthDelta (h.mapOp o) = O₁.widthDelta o)
    {Γ : List (Ty B₁)} {t : Ty B₁} (W : ℕ) (e : Expr O₁ Γ t) :
    (e.mapBase h).staticWidth W = e.staticWidth W := by
  induction e generalizing W with
  | op o a ih => simp only [Expr.mapBase, expr_cast_staticWidth, Expr.staticWidth, ih, hW]
  | take | appendL | findB | anyB | mapB | foldrB | whileB =>
      simp only [Expr.staticWidth, ← Expr.mapBase_cost h hCost]; rfl
  | _ => simp_all only [Expr.mapBase, Expr.staticWidth, Ty.mapBase, List.map]

/-- `Expr.mapBase` preserves `Expr.IsStatic`. -/
theorem Expr.mapBase_isStatic {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    (h : HeteroOpHom mapB O₁ O₂) {Γ : List (Ty B₁)} {t : Ty B₁} (e : Expr O₁ Γ t)
    (hs : e.IsStatic) : (e.mapBase h).IsStatic := by
  induction e with
  | var | unit | bool | nat | none | nil | mEmpty => trivial
  | op o a ih => exact (expr_cast_isStatic _ _).2 ((expr_cast_isStatic _ _).2 (ih hs))
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih hs
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb =>
      exact ⟨iha hs.1, ihb hs.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | caseList _ _ _ iha ihb ihc => exact ⟨iha hs.1, ihb hs.2.1, ihc hs.2.2⟩
  | mGet _ _ _ _ iheq ihlt ihm ihk => exact ⟨iheq hs.1, ihlt hs.2.1, ihm hs.2.2.1, ihk hs.2.2.2⟩
  | mSet _ _ _ _ _ iheq ihlt ihm ihk ihv =>
      exact ⟨iheq hs.1, ihlt hs.2.1, ihm hs.2.2.1, ihk hs.2.2.2.1, ihv hs.2.2.2.2⟩
  | take | appendL | findB | anyB | mapB | foldrB | whileB => exact hs.elim

private theorem whileEval_mapBase {α β : Type} (f : α → β)
    (step₁ : α → Option α) (step₂ : β → Option β)
    (hstep : ∀ x, step₂ (f x) = (step₁ x).map f) :
    ∀ (n : ℕ) (a : α), whileEval step₂ n (f a) = f (whileEval step₁ n a)
  | 0, _ => rfl
  | n + 1, a => by
      simp only [whileEval, hstep a]
      cases step₁ a with
      | none => rfl
      | some a' => exact whileEval_mapBase f step₁ step₂ hstep n a'

private theorem map_mapBase_mSet {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂)
    (eq₁ : α₁ → α₁ → Bool) (eq₂ : α₂ → α₂ → Bool) (cap : ℕ)
    (heq : ∀ x y, eq₂ (f x) (f y) = eq₁ x y) (l : List (α₁ × β₁)) (k : α₁) (v : β₁) :
    (let l' := (l.map fun p => (f p.1, g p.2)).take cap
     let filtered := l'.filter fun p => !eq₂ p.1 (f k)
     if filtered.length < l'.length then (f k, g v) :: filtered
     else if l'.length < cap then (f k, g v) :: l'
     else l') =
    (let l' := l.take cap
     let filtered := l'.filter fun p => !eq₁ p.1 k
     if filtered.length < l'.length then (k, v) :: filtered
     else if l'.length < cap then (k, v) :: l'
     else l').map fun p => (f p.1, g p.2) := by
  dsimp only
  rw [← List.map_take, List.filter_map]
  have hf : (fun x => !eq₂ x.1 (f k)) ∘ (fun p : α₁ × β₁ => (f p.1, g p.2)) =
      fun p => !eq₁ p.1 k := funext fun p => by simp [heq]
  rw [hf, List.length_map, List.length_map]
  split_ifs <;> rfl

/-- `Expr.mapBase` commutes with `Expr.eval` along any sort embedding `emb`. -/
theorem Expr.mapBase_eval {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} (emb : SortEmbed mapB S₁ S₂)
    (h : HeteroOpHom mapB O₁ O₂) (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (hOEval : ∀ o x,
      h.cod_eq o ▸ OI₂.eval (h.mapOp o) (h.dom_eq o ▸ emb.toVal (O₁.dom o) x) =
        emb.toVal (O₁.cod o) (OI₁.eval o x))
    {Γ : List (Ty B₁)} {t : Ty B₁} (e : Expr O₁ Γ t) (ρ : Env S₁ Γ) :
    (e.mapBase h).eval OI₂ (emb.toEnv ρ) = emb.toVal t (e.eval OI₁ ρ) := by
  induction e with
  | var v => exact emb.get_toEnv v ρ
  | unit | bool | nat | none | nil | mEmpty => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | len _ ih =>
      simp only [Ty.mapBase, SortEmbed.toVal] at ih
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, ih, List.length_map]
      rfl
  | fst _ ih | snd _ ih =>
      simp only [Ty.mapBase, SortEmbed.toVal] at ih
      simp only [Expr.mapBase, Expr.eval, ih]
  | inl _ ih | inr _ ih | some _ ih =>
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, ih, Option.map_some]
      rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | take _ _ iha ihb | appendL _ _ iha ihb =>
      simp only [Ty.mapBase, SortEmbed.toVal] at iha ihb
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, iha, ihb, List.map_take,
        List.map_append]
      rfl
  | pair _ _ iha ihb =>
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, iha, ihb]
      rfl
  | cons _ _ iha ihb =>
      simp only [Ty.mapBase, SortEmbed.toVal] at ihb
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, iha, ihb, List.map_cons]
      rfl
  | ite c _ _ ihc iha ihb =>
      simp only [Ty.mapBase, SortEmbed.toVal] at ihc
      simp only [Expr.mapBase, Expr.eval, ihc]
      cases c.eval OI₁ ρ <;> simp only [iha, ihb, Bool.false_eq_true, ↓reduceIte]
  | caseOpt e _ _ ihe ihn ihs =>
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihe ihs
      simp only [Expr.mapBase, Expr.eval, ihe]
      cases e.eval OI₁ ρ with
      | none => exact ihn ρ
      | some a => simpa only [Option.map_some, SortEmbed.toEnv] using ihs (.cons a ρ)
  | caseSum e _ _ ihe ihl ihr =>
      simp only [Ty.mapBase, List.map] at ihe ihl ihr
      simp only [Expr.mapBase, Expr.eval, ihe]
      cases e.eval OI₁ ρ with
      | inl a => simpa only [SortEmbed.toVal, SortEmbed.toEnv] using ihl (.cons a ρ)
      | inr b => simpa only [SortEmbed.toVal, SortEmbed.toEnv] using ihr (.cons b ρ)
  | caseList e _ _ ihe ihn ihc =>
      simp only [Ty.mapBase, SortEmbed.toVal] at ihe ihc
      simp only [Expr.mapBase, Expr.eval, ihe]
      cases e.eval OI₁ ρ with
      | nil => exact ihn ρ
      | cons hd tl => exact ihc (.cons hd (.cons tl ρ))
  | letE e _ ihe ihb =>
      simp only [List.map] at ihb
      simp only [Expr.mapBase, Expr.eval, ihe]
      simpa only [SortEmbed.toEnv] using ihb (.cons (e.eval OI₁ ρ) ρ)
  | op o a iha =>
      rw [Expr.mapBase, expr_cast_eval, Expr.eval, expr_cast_eval, iha ρ]
      exact hOEval o _
  | findB l p ihl ihp =>
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihl ihp
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, ihl, List.find?_map]
      congr 2
      exact funext fun x => by
        simpa only [Function.comp_apply, SortEmbed.toEnv] using ihp (.cons x ρ)
  | anyB l p ihl ihp =>
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihl ihp
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, ihl, List.any_map]
      congr 1
      exact funext fun x => by
        simpa only [Function.comp_apply, SortEmbed.toEnv] using ihp (.cons x ρ)
  | mapB l g ihl ihg =>
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihl ihg
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, ihl, List.map_map]
      exact List.map_congr_left fun x _ => by
        simpa only [Function.comp_apply, SortEmbed.toEnv] using ihg (.cons x ρ)
  | foldrB l z g ihl ihz ihg =>
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihl ihg
      simp only [Expr.mapBase, Expr.eval, ihl, ihz, List.foldr_map]
      exact List.foldr_hom (emb.toVal _) fun a b => by
        simpa only [SortEmbed.toEnv] using ihg (.cons a (.cons b ρ))
  | whileB b init step ihb ihi ihs =>
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihb ihs
      simp only [Expr.mapBase, Expr.eval, ihb, ihi]
      exact whileEval_mapBase (emb.toVal _) _ _
        (fun x => by simpa only [SortEmbed.toEnv] using ihs (.cons x ρ)) _ _
  | mGet eqE _ m k iheq _ ihm ihk =>
      simp only [Ty.mapBase, SortEmbed.toVal] at ihm
      simp only [Expr.mapBase, Expr.eval, SortEmbed.toVal, ihm, ihk, ← List.map_take,
        List.find?_map, Option.map_map]
      congr 1
      congr 1
      exact funext fun p => iheq (.cons p.1 (.cons (k.eval OI₁ ρ) .nil))
  | mSet eqE _ m k v iheq _ ihm ihk ihv =>
      simp only [Ty.mapBase, SortEmbed.toVal] at ihm
      simp only [Expr.mapBase, Expr.eval, ihm, ihk, ihv]
      exact map_mapBase_mSet (emb.toVal _) (emb.toVal _)
        (fun x y => eqE.eval OI₁ (.cons x (.cons y .nil)))
        (fun x y => (eqE.mapBase h).eval OI₂ (.cons x (.cons y .nil))) _
        (fun x y => iheq (.cons x (.cons y .nil))) _ _ _

private theorem findCostAt_mapBase {α β : Type} (f : α → β)
    (p₁ : α → Bool) (p₂ : β → Bool) (c₁ : α → ℕ) (c₂ : β → ℕ)
    (hp : ∀ x, p₂ (f x) = p₁ x) (hc : ∀ x, c₂ (f x) = c₁ x) :
    ∀ l : List α, findCostAt p₂ c₂ (l.map f) = findCostAt p₁ c₁ l
  | [] => rfl
  | a :: tl => by
      simp only [List.map_cons, findCostAt, hp a, hc a, findCostAt_mapBase f p₁ p₂ c₁ c₂ hp hc tl]

private theorem mapCostAt_mapBase {α β : Type} (f : α → β) (c₁ : α → ℕ) (c₂ : β → ℕ)
    (hc : ∀ x, c₂ (f x) = c₁ x) :
    ∀ l : List α, mapCostAt c₂ (l.map f) = mapCostAt c₁ l
  | [] => rfl
  | a :: tl => by simp only [List.map_cons, mapCostAt, hc a, mapCostAt_mapBase f c₁ c₂ hc tl]

private theorem foldrCostAt_mapBase {α₁ α₂ β₁ β₂ : Type} (f : α₁ → α₂) (g : β₁ → β₂)
    (s₁ : α₁ → β₁ → β₁) (s₂ : α₂ → β₂ → β₂) (c₁ : α₁ → β₁ → ℕ) (c₂ : α₂ → β₂ → ℕ)
    (hs : ∀ a b, s₂ (f a) (g b) = g (s₁ a b)) (hc : ∀ a b, c₂ (f a) (g b) = c₁ a b) (z : β₁) :
    ∀ l : List α₁, foldrCostAt s₂ c₂ (g z) (l.map f) = foldrCostAt s₁ c₁ z l
  | [] => rfl
  | a :: tl => by
      have hfold : (tl.map f).foldr s₂ (g z) = g (tl.foldr s₁ z) := by
        rw [List.foldr_map]
        exact List.foldr_hom g fun x y => hs x y
      simp only [List.map_cons, foldrCostAt, foldrCostAt_mapBase f g s₁ s₂ c₁ c₂ hs hc z tl,
        hfold, hc]

private theorem whileCostAt_mapBase {α β : Type} (f : α → β)
    (step₁ : α → Option α) (step₂ : β → Option β) (c₁ : α → ℕ) (c₂ : β → ℕ)
    (hstep : ∀ x, step₂ (f x) = (step₁ x).map f) (hc : ∀ x, c₂ (f x) = c₁ x) :
    ∀ (n : ℕ) (a : α), whileCostAt step₂ c₂ n (f a) = whileCostAt step₁ c₁ n a
  | 0, _ => rfl
  | n + 1, a => by
      simp only [whileCostAt, hc a, hstep a]
      cases step₁ a with
      | none => rfl
      | some a' =>
          simp only [Option.map_some, whileCostAt_mapBase f step₁ step₂ c₁ c₂ hstep hc n a']

/-- `Expr.mapBase` preserves input-specialized `Expr.costAt`. -/
theorem Expr.mapBase_costAt {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} (emb : SortEmbed mapB S₁ S₂)
    (h : HeteroOpHom mapB O₁ O₂) (hCost : ∀ o, O₂.cost (h.mapOp o) = O₁.cost o)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (hOEval : ∀ o x,
      h.cod_eq o ▸ OI₂.eval (h.mapOp o) (h.dom_eq o ▸ emb.toVal (O₁.dom o) x) =
        emb.toVal (O₁.cod o) (OI₁.eval o x))
    {Γ : List (Ty B₁)} {t : Ty B₁} (e : Expr O₁ Γ t) (ρ : Env S₁ Γ) :
    (e.mapBase h).costAt OI₂ (emb.toEnv ρ) = e.costAt OI₁ ρ := by
  have hev := @Expr.mapBase_eval _ _ _ _ _ _ _ emb h OI₁ OI₂ hOEval
  induction e with
  | var | unit | bool | nat | none | nil | mEmpty => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | len _ ih
  | inl _ ih | inr _ ih | some _ ih =>
      simp_all only [Expr.mapBase, Expr.costAt, Ty.mapBase]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb =>
      simp_all only [Expr.mapBase, Expr.costAt, Ty.mapBase]
  | op o a iha => simp only [Expr.mapBase, expr_cast_costAt, Expr.costAt, iha ρ, hCost]
  | ite c _ _ ihc iha ihb =>
      have hc := hev c ρ
      simp only [Ty.mapBase, SortEmbed.toVal] at ihc hc
      simp only [Expr.mapBase, Expr.costAt, ihc, hc]
      cases c.eval OI₁ ρ <;> simp only [iha, ihb, Bool.false_eq_true, ↓reduceIte]
  | caseOpt e _ _ ihe ihn ihs =>
      have he := hev e ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihe ihs he
      simp only [Expr.mapBase, Expr.costAt, ihe, he]
      cases e.eval OI₁ ρ with
      | none => simp only [Option.map_none, ihn ρ]
      | some a =>
          simpa only [Option.map_some, SortEmbed.toEnv] using
            congrArg (fun k => e.costAt OI₁ ρ + k + 1) (ihs (.cons a ρ))
  | caseSum e _ _ ihe ihl ihr =>
      have he := hev e ρ
      simp only [Ty.mapBase, List.map] at ihe ihl ihr he
      simp only [Expr.mapBase, Expr.costAt, ihe, he]
      cases e.eval OI₁ ρ with
      | inl a =>
          simpa only [SortEmbed.toVal, SortEmbed.toEnv] using
            congrArg (fun k => e.costAt OI₁ ρ + k + 1) (ihl (.cons a ρ))
      | inr b =>
          simpa only [SortEmbed.toVal, SortEmbed.toEnv] using
            congrArg (fun k => e.costAt OI₁ ρ + k + 1) (ihr (.cons b ρ))
  | caseList e _ _ ihe ihn ihc =>
      have he := hev e ρ
      simp only [Ty.mapBase, SortEmbed.toVal] at ihe ihc he
      simp only [Expr.mapBase, Expr.costAt, ihe, he]
      cases e.eval OI₁ ρ with
      | nil => simp only [List.map_nil, ihn ρ]
      | cons hd tl =>
          simp only [List.map_cons]
          exact congrArg (fun k => e.costAt OI₁ ρ + k + 1) (ihc (.cons hd (.cons tl ρ)))
  | letE e _ ihe ihb =>
      have h1 := ihb (.cons (e.eval OI₁ ρ) ρ)
      simp only [List.map, SortEmbed.toEnv] at h1
      simp only [Expr.mapBase, Expr.costAt, ihe, hev e ρ, h1]
  | take n l ihn ihl =>
      have hn := hev n ρ
      have hl := hev l ρ
      simp_all only [Expr.mapBase, Expr.costAt, Ty.mapBase, SortEmbed.toVal, List.length_map]
  | appendL a b iha ihb =>
      have ha := hev a ρ
      simp_all only [Expr.mapBase, Expr.costAt, Ty.mapBase, SortEmbed.toVal, List.length_map]
  | findB l p ihl ihp | anyB l p ihl ihp =>
      have hl := hev l ρ
      have hp := fun x => hev p (.cons x ρ)
      simp only [Ty.mapBase, List.map, SortEmbed.toVal, SortEmbed.toEnv] at ihl ihp hl hp
      simp only [Expr.mapBase, Expr.costAt, ihl, hl]
      exact congrArg (fun k => l.costAt OI₁ ρ + k + 1) (findCostAt_mapBase (emb.toVal _) _ _ _ _ hp
        (fun x => by simpa only [SortEmbed.toEnv] using ihp (.cons x ρ)) _)
  | mapB l g ihl ihg =>
      have hl := hev l ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at ihl ihg hl
      simp only [Expr.mapBase, Expr.costAt, ihl, hl]
      exact congrArg (fun k => l.costAt OI₁ ρ + k + 1) (mapCostAt_mapBase (emb.toVal _) _ _
        (fun x => by simpa only [SortEmbed.toEnv] using ihg (.cons x ρ)) _)
  | foldrB l z g ihl ihz ihg =>
      have hl := hev l ρ
      have hg := fun a b => hev g (.cons a (.cons b ρ))
      simp only [Ty.mapBase, List.map, SortEmbed.toVal, SortEmbed.toEnv] at ihl ihg hl hg
      simp only [Expr.mapBase, Expr.costAt, ihl, ihz, hl, hev z ρ]
      exact congrArg (fun k => l.costAt OI₁ ρ + z.costAt OI₁ ρ + k + 1)
        (foldrCostAt_mapBase (emb.toVal _) (emb.toVal _) _ _ _ _ hg
          (fun a b => by simpa only [SortEmbed.toEnv] using ihg (.cons a (.cons b ρ))) _ _)
  | whileB b init step ihb ihi ihs =>
      have hb := hev b ρ
      have hs := fun x => hev step (.cons x ρ)
      simp only [Ty.mapBase, List.map, SortEmbed.toVal, SortEmbed.toEnv] at ihb ihs hb hs
      simp only [Expr.mapBase, Expr.costAt, ihb, ihi, hb, hev init ρ]
      exact congrArg (fun k => b.costAt OI₁ ρ + init.costAt OI₁ ρ + k + 1)
        (whileCostAt_mapBase (emb.toVal _) _ _ _ _ hs
          (fun x => by simpa only [SortEmbed.toEnv] using ihs (.cons x ρ)) _ _)
  | mGet eqE ltE _ _ _ _ ihm ihk =>
      have heqC := Expr.mapBase_cost h hCost eqE
      have hltC := Expr.mapBase_cost h hCost ltE
      simp only [Ty.mapBase, List.map] at ihm heqC hltC
      simp only [Expr.mapBase, Expr.costAt, ihm, ihk, heqC, hltC]
  | mSet eqE ltE _ _ _ _ _ ihm ihk ihv =>
      have heqC := Expr.mapBase_cost h hCost eqE
      have hltC := Expr.mapBase_cost h hCost ltE
      simp only [Ty.mapBase, List.map] at ihm heqC hltC
      simp only [Expr.mapBase, Expr.costAt, ihm, ihk, ihv, heqC, hltC]

/-- `Expr.mapBase` preserves `UsesKeyOrd` whenever `keyOrd₂` maps every registered comparator of
`keyOrd₁` through `Expr.mapBase h`. -/
theorem Expr.mapBase_usesKeyOrd {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    (h : HeteroOpHom mapB O₁ O₂)
    {keyOrd₁ : (k : Ty B₁) → Option (MapKeyOrd O₁ k)}
    {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    (hOrd : ∀ k ko, keyOrd₁ k = Option.some ko →
      keyOrd₂ (k.mapBase mapB) = Option.some ⟨ko.eqE.mapBase h, ko.ltE.mapBase h⟩)
    {Γ : List (Ty B₁)} {t : Ty B₁} (e : Expr O₁ Γ t) (hu : UsesKeyOrd keyOrd₁ e) :
    UsesKeyOrd keyOrd₂ (e.mapBase h) := by
  induction e with
  | var | unit | bool | nat | none | nil => trivial
  | op _ _ ih => exact (expr_cast_usesKeyOrd _ _ _).2 ((expr_cast_usesKeyOrd _ _ _).2 (ih hu))
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih hu
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb
  | take _ _ iha ihb | appendL _ _ iha ihb | findB _ _ iha ihb | anyB _ _ iha ihb
  | mapB _ _ iha ihb => exact ⟨iha hu.1, ihb hu.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | caseList _ _ _ iha ihb ihc | foldrB _ _ _ iha ihb ihc | whileB _ _ _ iha ihb ihc =>
      exact ⟨iha hu.1, ihb hu.2.1, ihc hu.2.2⟩
  | mEmpty =>
      obtain ⟨hReg, hk, hv⟩ := hu
      obtain ⟨ko, hko⟩ := Option.isSome_iff_exists.1 hReg
      exact ⟨by simp [hOrd _ ko hko], by simpa using hk, by simpa using hv⟩
  | mGet _ _ _ _ _ _ ihm ihk =>
      obtain ⟨⟨ko, hko, rfl, rfl⟩, hk, hv, hm, hkey⟩ := hu
      exact ⟨⟨_, hOrd _ ko hko, rfl, rfl⟩, by simpa using hk, by simpa using hv, ihm hm, ihk hkey⟩
  | mSet _ _ _ _ _ _ _ ihm ihk ihv =>
      obtain ⟨⟨ko, hko, rfl, rfl⟩, hk, hv, hm, hkey, hval⟩ := hu
      exact ⟨⟨_, hOrd _ ko hko, rfl, rfl⟩, by simpa using hk, by simpa using hv,
        ihm hm, ihk hkey, ihv hval⟩

/-- `Comp.mapBase` preserves syntactic `Comp.size`. -/
theorem Comp.mapBase_size {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂} (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    (opSz₁ : O₁.Op → ℕ) (opSz₂ : O₂.Op → ℕ) (hSz : ∀ o, opSz₂ (h.op.mapOp o) = opSz₁ o)
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) :
    (c.mapBase h).size opSz₂ = c.size opSz₁ := by
  induction c with
  | sample | query =>
      simp only [Comp.mapBase, comp_cast_size, Comp.size, expr_cast_size,
        Expr.mapBase_size h.op opSz₁ opSz₂ hSz]
  | ret e => simp only [Comp.mapBase, Comp.size, Expr.mapBase_size h.op opSz₁ opSz₂ hSz]
  | bind _ _ ihc ihk => simp only [List.map] at ihk; simp only [Comp.mapBase, Comp.size, ihc, ihk]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have hb := Expr.mapBase_size h.op opSz₁ opSz₂ hSz b
      simp only [Ty.mapBase, List.map] at hb ihc ihd
      simp only [Comp.mapBase, Comp.size, hb, ihc, ihd]
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      have he := Expr.mapBase_size h.op opSz₁ opSz₂ hSz e
      simp only [Ty.mapBase, List.map] at he ihb
      simp only [Comp.mapBase, Comp.size, he, ihb]
  | consumeFirstM _ l _ mk ihp =>
      have hl := Expr.mapBase_size h.op opSz₁ opSz₂ hSz l
      have hmk := Expr.mapBase_size h.op opSz₁ opSz₂ hSz mk
      simp only [Ty.mapBase, List.map] at hl hmk ihp
      simp only [Comp.mapBase, Comp.size, hl, hmk, ihp]
  | foldM _ l z _ ihg =>
      have hl := Expr.mapBase_size h.op opSz₁ opSz₂ hSz l
      have hz := Expr.mapBase_size h.op opSz₁ opSz₂ hSz z
      simp only [Ty.mapBase, List.map] at hl ihg
      simp only [Comp.mapBase, Comp.size, hl, hz, ihg]

/-- `Comp.mapBase` preserves declared `Comp.cost`. -/
theorem Comp.mapBase_cost {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂} (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    (hCost : ∀ o, O₂.cost (h.op.mapOp o) = O₁.cost o)
    (hSCost : ∀ s, I₂.smp.sCost (h.mapSamp s) = I₁.smp.sCost s)
    (hQCost : ∀ g, I₂.qCost (h.mapTag g) = I₁.qCost g)
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) :
    (c.mapBase h).cost = c.cost := by
  induction c with
  | sample s e =>
      simp only [Comp.mapBase, comp_cast_cost, Comp.cost, expr_cast_cost,
        Expr.mapBase_cost h.op hCost, hSCost]
  | query g e =>
      simp only [Comp.mapBase, comp_cast_cost, Comp.cost, expr_cast_cost,
        Expr.mapBase_cost h.op hCost, hQCost]
  | ret e => simp only [Comp.mapBase, Comp.cost, Expr.mapBase_cost h.op hCost]
  | bind _ _ ihc ihk => simp only [List.map] at ihk; simp only [Comp.mapBase, Comp.cost, ihc, ihk]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have hb := Expr.mapBase_cost h.op hCost b
      simp only [Ty.mapBase, List.map] at hb ihc ihd
      simp only [Comp.mapBase, Comp.cost, hb, ihc, ihd]
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      have he := Expr.mapBase_cost h.op hCost e
      simp only [Ty.mapBase, List.map] at he ihb
      simp only [Comp.mapBase, Comp.cost, he, ihb]
  | consumeFirstM _ l _ mk ihp =>
      have hl := Expr.mapBase_cost h.op hCost l
      have hmk := Expr.mapBase_cost h.op hCost mk
      simp only [Ty.mapBase, List.map] at hl hmk ihp
      simp only [Comp.mapBase, Comp.cost, hl, hmk, ihp]
  | foldM _ l z _ ihg =>
      have hl := Expr.mapBase_cost h.op hCost l
      have hz := Expr.mapBase_cost h.op hCost z
      simp only [Ty.mapBase, List.map] at hl ihg
      simp only [Comp.mapBase, Comp.cost, hl, hz, ihg]

/-- `Comp.mapBase` preserves weighted target query counts `Comp.queries`. -/
theorem Comp.mapBase_queries {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂} (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    (w : I₂.Tag → ℕ) (ws : I₂.smp.Samp → ℕ)
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) :
    (c.mapBase h).queries w ws = c.queries (w ∘ h.mapTag) (ws ∘ h.mapSamp) := by
  induction c with
  | sample | query => simp only [Comp.mapBase, comp_cast_queries, Comp.queries, Function.comp_apply]
  | _ => simp_all only [Comp.mapBase, Comp.queries, Ty.mapBase, List.map]

/-- `Comp.mapBase` preserves `Comp.IsStatic`. -/
theorem Comp.mapBase_isStatic {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂} (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) (hs : c.IsStatic) :
    (c.mapBase h).IsStatic := by
  induction c with
  | ret e => exact e.mapBase_isStatic h.op hs
  | sample _ e | query _ e =>
      exact (comp_cast_isStatic _ _).2 ((expr_cast_isStatic _ _).2 (e.mapBase_isStatic h.op hs))
  | bind _ _ ihc ihk => exact ⟨ihc hs.1, ihk hs.2⟩
  | ite b _ _ ihc ihd => exact ⟨b.mapBase_isStatic h.op hs.1, ihc hs.2.1, ihd hs.2.2⟩
  | caseOpt e _ _ ihn ihs => exact ⟨e.mapBase_isStatic h.op hs.1, ihn hs.2.1, ihs hs.2.2⟩
  | caseSum e _ _ ihl ihr => exact ⟨e.mapBase_isStatic h.op hs.1, ihl hs.2.1, ihr hs.2.2⟩
  | iter _ e _ ihb => exact ⟨e.mapBase_isStatic h.op hs.1, ihb hs.2⟩
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      exact ⟨l.mapBase_isStatic h.op hs.1, ihp hs.2⟩
  | consumeFirstM _ l _ mk ihp =>
      exact ⟨l.mapBase_isStatic h.op hs.1, ihp hs.2.1, mk.mapBase_isStatic h.op hs.2.2⟩
  | foldM _ l z _ ihg =>
      exact ⟨l.mapBase_isStatic h.op hs.1, z.mapBase_isStatic h.op hs.2.1, ihg hs.2.2⟩

/-- `Comp.mapBase` preserves `Comp.UsesKeyOrd`. -/
theorem Comp.mapBase_usesKeyOrd {B₁ B₂ : Type} {mapB : B₁ → B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂}
    {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂} (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    {keyOrd₁ : (k : Ty B₁) → Option (MapKeyOrd O₁ k)}
    {keyOrd₂ : (k : Ty B₂) → Option (MapKeyOrd O₂ k)}
    (hOrd : ∀ k ko, keyOrd₁ k = Option.some ko →
      keyOrd₂ (k.mapBase mapB) = Option.some ⟨ko.eqE.mapBase h.op, ko.ltE.mapBase h.op⟩)
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) (hu : c.UsesKeyOrd keyOrd₁) :
    (c.mapBase h).UsesKeyOrd keyOrd₂ := by
  induction c with
  | ret e => exact e.mapBase_usesKeyOrd h.op hOrd hu
  | sample _ e | query _ e =>
      exact (comp_cast_usesKeyOrd _ _ _).2
        ((expr_cast_usesKeyOrd _ _ _).2 (e.mapBase_usesKeyOrd h.op hOrd hu))
  | bind _ _ ihc ihk => exact ⟨ihc hu.1, ihk hu.2⟩
  | ite b _ _ ihc ihd => exact ⟨b.mapBase_usesKeyOrd h.op hOrd hu.1, ihc hu.2.1, ihd hu.2.2⟩
  | caseOpt e _ _ ihn ihs => exact ⟨e.mapBase_usesKeyOrd h.op hOrd hu.1, ihn hu.2.1, ihs hu.2.2⟩
  | caseSum e _ _ ihl ihr => exact ⟨e.mapBase_usesKeyOrd h.op hOrd hu.1, ihl hu.2.1, ihr hu.2.2⟩
  | iter _ e _ ihb => exact ⟨e.mapBase_usesKeyOrd h.op hOrd hu.1, ihb hu.2⟩
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      exact ⟨l.mapBase_usesKeyOrd h.op hOrd hu.1, ihp hu.2⟩
  | consumeFirstM _ l _ mk ihp =>
      exact ⟨l.mapBase_usesKeyOrd h.op hOrd hu.1, ihp hu.2.1,
        mk.mapBase_usesKeyOrd h.op hOrd hu.2.2⟩
  | foldM _ l z _ ihg =>
      exact ⟨l.mapBase_usesKeyOrd h.op hOrd hu.1, z.mapBase_usesKeyOrd h.op hOrd hu.2.1,
        ihg hu.2.2⟩

/-- `Comp.mapBase` commutes with `Comp.pureEval?`. -/
theorem Comp.mapBase_pureEval? {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂}
    (emb : SortEmbed mapB S₁ S₂) (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (hOEval : ∀ o x,
      h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ emb.toVal (O₁.dom o) x) =
        emb.toVal (O₁.cod o) (OI₁.eval o x))
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) (ρ : Env S₁ Γ) :
    (c.mapBase h).pureEval? OI₂ (emb.toEnv ρ) = (c.pureEval? OI₁ ρ).map (emb.toVal t) := by
  induction c with
  | ret e =>
      simp only [Comp.mapBase, Comp.pureEval?, Option.map_some,
        Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ]
  | sample s _ =>
      have hnone : ∀ {t₁ t₂ : Ty B₂} (ht : t₁ = t₂),
          (ht ▸ (none : Option (t₁.denote S₂))) = none := by rintro _ _ rfl; rfl
      rw [Comp.mapBase, comp_cast_pureEval?, Comp.pureEval?, hnone (h.sTy_eq s)]; rfl
  | query g _ =>
      have hnone : ∀ {t₁ t₂ : Ty B₂} (ht : t₁ = t₂),
          (ht ▸ (none : Option (t₁.denote S₂))) = none := by rintro _ _ rfl; rfl
      rw [Comp.mapBase, comp_cast_pureEval?, Comp.pureEval?, hnone (h.qCod_eq g)]; rfl
  | iter | findM | anyM | mapM | consumeFirstM | foldM => rfl
  | bind c _ ihc ihk =>
      simp only [List.map] at ihk
      simp only [Comp.mapBase, Comp.pureEval?, ihc ρ]
      cases c.pureEval? OI₁ ρ with
      | none => rfl
      | some a =>
          simpa only [Option.map_some, Option.bind_some, SortEmbed.toEnv] using ihk (.cons a ρ)
  | ite b _ _ ihc ihd =>
      have hb := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval b ρ
      simp only [Ty.mapBase, SortEmbed.toVal] at hb
      simp only [Comp.mapBase, Comp.pureEval?, hb]
      cases b.eval OI₁ ρ <;> simp only [ihc, ihd, Bool.false_eq_true, ↓reduceIte]
  | caseOpt e _ _ ihn ihs =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at he ihs
      simp only [Comp.mapBase, Comp.pureEval?, he]
      cases e.eval OI₁ ρ with
      | none => exact ihn ρ
      | some a => simpa only [Option.map_some, SortEmbed.toEnv] using ihs (.cons a ρ)
  | caseSum e _ _ ihl ihr =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map] at he ihl ihr
      simp only [Comp.mapBase, Comp.pureEval?, he]
      cases e.eval OI₁ ρ with
      | inl a => simpa only [SortEmbed.toVal, SortEmbed.toEnv] using ihl (.cons a ρ)
      | inr b => simpa only [SortEmbed.toVal, SortEmbed.toEnv] using ihr (.cons b ρ)

/-- `Comp.mapBase` preserves input-specialized `Comp.costAt`. -/
theorem Comp.mapBase_costAt {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂}
    (emb : SortEmbed mapB S₁ S₂) (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    (hCost : ∀ o, O₂.cost (h.op.mapOp o) = O₁.cost o)
    (hSCost : ∀ s, I₂.smp.sCost (h.mapSamp s) = I₁.smp.sCost s)
    (hQCost : ∀ g, I₂.qCost (h.mapTag g) = I₁.qCost g)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (hOEval : ∀ o x,
      h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ emb.toVal (O₁.dom o) x) =
        emb.toVal (O₁.cod o) (OI₁.eval o x))
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) (ρ : Env S₁ Γ) :
    (c.mapBase h).costAt OI₂ (emb.toEnv ρ) = c.costAt OI₁ ρ := by
  induction c with
  | ret e =>
      simp only [Comp.mapBase, Comp.costAt,
        Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval e ρ]
  | sample s e =>
      rw [Comp.mapBase, comp_cast_costAt, Comp.costAt, expr_cast_costAt,
        Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval e ρ, hSCost]; rfl
  | query g e =>
      rw [Comp.mapBase, comp_cast_costAt, Comp.costAt, expr_cast_costAt,
        Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval e ρ, hQCost]; rfl
  | bind c k ihc ihk =>
      have hkC := Comp.mapBase_cost h hCost hSCost hQCost k
      simp only [List.map] at ihk hkC
      simp only [Comp.mapBase, Comp.costAt, ihc ρ,
        Comp.mapBase_pureEval? emb h OI₁ OI₂ hOEval c ρ]
      cases c.pureEval? OI₁ ρ with
      | none => simp only [Option.map_none, hkC]
      | some a =>
          have h1 := ihk (.cons a ρ); simp only [SortEmbed.toEnv] at h1
          simp only [Option.map_some, h1]
  | ite b _ _ ihc ihd =>
      have hb := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval b ρ
      have hbc := Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval b ρ
      simp only [Ty.mapBase, SortEmbed.toVal] at hb hbc
      simp only [Comp.mapBase, Comp.costAt, hbc, hb]
      cases b.eval OI₁ ρ <;> simp only [ihc, ihd, Bool.false_eq_true, ↓reduceIte]
  | caseOpt e _ _ ihn ihs =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      have hec := Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at he hec ihs
      simp only [Comp.mapBase, Comp.costAt, hec, he]
      cases e.eval OI₁ ρ with
      | none => simp only [Option.map_none, ihn ρ]
      | some a =>
          have h1 := ihs (.cons a ρ); simp only [SortEmbed.toEnv] at h1
          simp only [Option.map_some, h1]
  | caseSum e _ _ ihl ihr =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      have hec := Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map] at he hec ihl ihr
      simp only [Comp.mapBase, Comp.costAt, hec, he]
      cases e.eval OI₁ ρ with
      | inl a =>
          have h1 := ihl (.cons a ρ); simp only [SortEmbed.toEnv] at h1
          simp only [SortEmbed.toVal, h1]
      | inr b =>
          have h1 := ihr (.cons b ρ); simp only [SortEmbed.toEnv] at h1
          simp only [SortEmbed.toVal, h1]
  | iter _ e body _ =>
      have hbc := Comp.mapBase_cost h hCost hSCost hQCost body
      simp only [List.map] at hbc
      simp only [Comp.mapBase, Comp.costAt,
        Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval e ρ, hbc]
  | findM _ l body _ | anyM _ l body _ | mapM _ l body _ =>
      have hlc := Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval l ρ
      have hbc := Comp.mapBase_cost h hCost hSCost hQCost body
      simp only [Ty.mapBase, List.map] at hlc hbc
      simp only [Comp.mapBase, Comp.costAt, hlc, hbc]
  | consumeFirstM _ l p mk _ =>
      have hlc := Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval l ρ
      have hpc := Comp.mapBase_cost h hCost hSCost hQCost p
      have hmk := Expr.mapBase_cost h.op hCost mk
      simp only [Ty.mapBase, List.map] at hlc hpc hmk
      simp only [Comp.mapBase, Comp.costAt, hlc, hpc, hmk]
  | foldM _ l z g _ =>
      have hlc := Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval l ρ
      have hgc := Comp.mapBase_cost h hCost hSCost hQCost g
      simp only [Ty.mapBase, List.map] at hlc hgc
      simp only [Comp.mapBase, Comp.costAt, hlc,
        Expr.mapBase_costAt emb h.op hCost OI₁ OI₂ hOEval z ρ, hgc]

/-- `Comp.mapBase` preserves input-specialized `Comp.queriesAt`. -/
theorem Comp.mapBase_queriesAt {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁}
    {S₂ : SortInterp B₂} {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂}
    (emb : SortEmbed mapB S₁ S₂) (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (hOEval : ∀ o x,
      h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ emb.toVal (O₁.dom o) x) =
        emb.toVal (O₁.cod o) (OI₁.eval o x))
    (w : I₂.Tag → ℕ) (ws : I₂.smp.Samp → ℕ)
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) (ρ : Env S₁ Γ) :
    (c.mapBase h).queriesAt OI₂ w ws (emb.toEnv ρ) =
      c.queriesAt OI₁ (w ∘ h.mapTag) (ws ∘ h.mapSamp) ρ := by
  induction c with
  | ret => rfl
  | sample | query => simp only [Comp.mapBase, comp_cast_queriesAt, Comp.queriesAt]; rfl
  | bind c k ihc ihk =>
      have hkq := Comp.mapBase_queries h w ws k
      simp only [List.map] at ihk hkq
      simp only [Comp.mapBase, Comp.queriesAt, ihc ρ,
        Comp.mapBase_pureEval? emb h OI₁ OI₂ hOEval c ρ]
      cases c.pureEval? OI₁ ρ with
      | none => simp only [Option.map_none, hkq]
      | some a =>
          have h1 := ihk (.cons a ρ); simp only [SortEmbed.toEnv] at h1
          simp only [Option.map_some, h1]
  | ite b _ _ ihc ihd =>
      have hb := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval b ρ
      simp only [Ty.mapBase, SortEmbed.toVal] at hb
      simp only [Comp.mapBase, Comp.queriesAt, hb]
      cases b.eval OI₁ ρ <;> simp only [ihc, ihd, Bool.false_eq_true, ↓reduceIte]
  | caseOpt e _ _ ihn ihs =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at he ihs
      simp only [Comp.mapBase, Comp.queriesAt, he]
      cases e.eval OI₁ ρ with
      | none => simp only [Option.map_none, ihn ρ]
      | some a =>
          have h1 := ihs (.cons a ρ); simp only [SortEmbed.toEnv] at h1
          simp only [Option.map_some, h1]
  | caseSum e _ _ ihl ihr =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map] at he ihl ihr
      simp only [Comp.mapBase, Comp.queriesAt, he]
      cases e.eval OI₁ ρ with
      | inl a =>
          have h1 := ihl (.cons a ρ); simp only [SortEmbed.toEnv] at h1
          simp only [SortEmbed.toVal, h1]
      | inr b =>
          have h1 := ihr (.cons b ρ); simp only [SortEmbed.toEnv] at h1
          simp only [SortEmbed.toVal, h1]
  | iter _ _ body _ | findM _ _ body _ | anyM _ _ body _ | mapM _ _ body _
  | consumeFirstM _ _ body _ _ | foldM _ _ _ body _ =>
      have hbq := Comp.mapBase_queries h w ws body
      simp only [Ty.mapBase, List.map] at hbq
      simp only [Comp.mapBase, Comp.queriesAt, hbq]

private theorem findM_map_comm {ι : Type} {T : OracleSpec ι} {α β : Type} (f : α → β)
    (p₁ : α → OracleComp T Bool) (p₂ : β → OracleComp T Bool) (hp : ∀ a, p₂ (f a) = p₁ a) :
    ∀ (l : List α), List.findM? p₂ (l.map f) = Option.map f <$> List.findM? p₁ l
  | [] => by simp [findM?_nil]
  | a :: tl => by
      simp only [List.map_cons, findM?_cons, hp a, map_eq_bind_pure_comp, bind_assoc]
      exact congrArg (p₁ a >>= ·) (funext fun b => by
        cases b
        · simpa only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp] using
            findM_map_comm f p₁ p₂ hp tl
        · simp)

private theorem anyM_map_comm {ι : Type} {T : OracleSpec ι} {α β : Type} (f : α → β)
    (p₁ : α → OracleComp T Bool) (p₂ : β → OracleComp T Bool) (hp : ∀ a, p₂ (f a) = p₁ a) :
    ∀ (l : List α), List.anyM p₂ (l.map f) = List.anyM p₁ l
  | [] => by simp [List.anyM_nil]
  | a :: tl => by
      simp only [List.map_cons, List.anyM_cons, hp a]
      exact congrArg (p₁ a >>= ·) (funext fun b => by
        cases b
        · exact anyM_map_comm f p₁ p₂ hp tl
        · rfl)

private theorem consumeFirstML_map_comm {ι : Type} {T : OracleSpec ι} {α β : Type} (f : α → β)
    (p₁ : α → OracleComp T Bool) (p₂ : β → OracleComp T Bool) (hp : ∀ a, p₂ (f a) = p₁ a)
    (mk₁ : α → α) (mk₂ : β → β) (hmk : ∀ a, mk₂ (f a) = f (mk₁ a)) :
    ∀ (l : List α),
      consumeFirstML p₂ mk₂ (l.map f) =
        Prod.map id (List.map f) <$> consumeFirstML p₁ mk₁ l
  | [] => by simp [consumeFirstML]
  | a :: tl => by
      simp only [List.map_cons, consumeFirstML, hp a, map_eq_bind_pure_comp, bind_assoc]
      exact congrArg (p₁ a >>= ·) (funext fun b => by
        cases b
        · rw [consumeFirstML_map_comm f p₁ p₂ hp mk₁ mk₂ hmk tl, map_eq_bind_pure_comp, bind_assoc]
          simp [Prod.map]
        · simp [hmk a, Prod.map])

private theorem foldlM_map_comm {ι : Type} {T : OracleSpec ι} {α β γ δ : Type}
    (f : α → β) (g : γ → δ) (k₁ : γ → α → OracleComp T γ) (k₂ : δ → β → OracleComp T δ)
    (hk : ∀ acc a, k₂ (g acc) (f a) = g <$> k₁ acc a) :
    ∀ (l : List α) (z : γ), List.foldlM k₂ (g z) (l.map f) = g <$> List.foldlM k₁ z l
  | [], z => by simp [List.foldlM]
  | a :: tl, z => by
      simp only [List.map_cons, List.foldlM_cons, hk z a, map_eq_bind_pure_comp, bind_assoc,
        pure_bind, Function.comp_apply]
      exact congrArg (k₁ z a >>= ·) (funext fun acc' => by
        simpa only [map_eq_bind_pure_comp] using foldlM_map_comm f g k₁ k₂ hk tl acc')

/-- `Comp.mapBase` commutes with `Comp.eval` along any sort embedding `emb`. -/
theorem Comp.mapBase_eval {B₁ B₂ : Type} {mapB : B₁ → B₂} {S₁ : SortInterp B₁} {S₂ : SortInterp B₂}
    {O₁ : OpSig B₁} {O₂ : OpSig B₂} {I₁ : IfaceSig B₁} {I₂ : IfaceSig B₂}
    {ι : Type} {T : OracleSpec ι}
    (emb : SortEmbed mapB S₁ S₂) (h : HeteroSigHom mapB O₁ O₂ I₁ I₂)
    (OI₁ : OpsInterp S₁ O₁) (OI₂ : OpsInterp S₂ O₂)
    (II₁ : IfaceInterp S₁ I₁ T) (II₂ : IfaceInterp S₂ I₂ T)
    (hOEval : ∀ o x,
      h.op.cod_eq o ▸ OI₂.eval (h.op.mapOp o) (h.op.dom_eq o ▸ emb.toVal (O₁.dom o) x) =
        emb.toVal (O₁.cod o) (OI₁.eval o x))
    (hFwdU : II₂.fwdU = II₁.fwdU)
    (hSEval : ∀ s x,
      h.sTy_eq s ▸ II₂.smp.samp (h.mapSamp s) (h.sDom_eq s ▸ emb.toVal (I₁.smp.sDom s) x) =
        (emb.toVal (I₁.smp.sTy s) <$> II₁.smp.samp s x))
    (hGEval : ∀ g x,
      h.qCod_eq g ▸
        (II₂.dec (h.mapTag g) (h.qDom_eq g ▸ emb.toVal (I₁.dom g) x) <$>
          OracleComp.query (II₂.enc (h.mapTag g) (h.qDom_eq g ▸ emb.toVal (I₁.dom g) x))) =
      (emb.toVal (I₁.cod g) <$> (II₁.dec g x <$> OracleComp.query (II₁.enc g x))))
    {Γ : List (Ty B₁)} {t : Ty B₁} (c : Comp O₁ I₁ Γ t) (ρ : Env S₁ Γ) :
    (c.mapBase h).eval OI₂ II₂ (emb.toEnv ρ) = emb.toVal t <$> c.eval OI₁ II₁ ρ := by
  induction c with
  | ret e =>
      simp only [Comp.mapBase, Comp.eval, map_pure, Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval]
  | sample s e =>
      rw [Comp.mapBase, comp_cast_eval, Comp.eval, expr_cast_eval,
        Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ, hFwdU]
      have hcast : ∀ {t₁ t₂ : Ty B₂} (ht : t₁ = t₂) (p : ProbComp (t₁.denote S₂)),
          ht ▸ OracleComp.interpret II₁.fwdU p = OracleComp.interpret II₁.fwdU (ht ▸ p) := by
        rintro _ _ rfl _
        rfl
      rw [hcast (h.sTy_eq s), hSEval s, OracleComp.interpret_map]
      rfl
  | query g e =>
      rw [Comp.mapBase, comp_cast_eval, Comp.eval, expr_cast_eval,
        Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ]
      exact hGEval g (e.eval OI₁ ρ)
  | bind _ _ ihc ihk =>
      simp only [List.map] at ihk
      simp only [Comp.mapBase, Comp.eval, ihc ρ, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact congrArg (_ >>= ·) (funext fun x => by
        simpa only [SortEmbed.toEnv, map_eq_bind_pure_comp] using ihk (.cons x ρ))
  | ite b _ _ ihc ihd =>
      have hb := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval b ρ
      simp only [Ty.mapBase, SortEmbed.toVal] at hb
      simp only [Comp.mapBase, Comp.eval, hb]
      cases b.eval OI₁ ρ <;> simp only [ihc, ihd, Bool.false_eq_true, ↓reduceIte]
  | caseOpt e _ _ ihn ihs =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at he ihs
      simp only [Comp.mapBase, Comp.eval, he]
      cases e.eval OI₁ ρ with
      | none => exact ihn ρ
      | some a => simpa only [Option.map_some, SortEmbed.toEnv] using ihs (.cons a ρ)
  | caseSum e _ _ ihl ihr =>
      have he := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ
      simp only [Ty.mapBase, List.map] at he ihl ihr
      simp only [Comp.mapBase, Comp.eval, he]
      cases e.eval OI₁ ρ with
      | inl a => simpa only [SortEmbed.toVal, SortEmbed.toEnv] using ihl (.cons a ρ)
      | inr b => simpa only [SortEmbed.toVal, SortEmbed.toEnv] using ihr (.cons b ρ)
  | iter n e _ ihb =>
      simp only [List.map] at ihb
      simp only [Comp.mapBase, Comp.eval, Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval e ρ]
      exact OracleComp.iterate_map n _ _ (emb.toVal _)
        (fun a => by simpa only [SortEmbed.toEnv] using ihb (.cons a ρ)) _
  | findM K l _ ihp =>
      have hl := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval l ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at hl ihp
      simp only [Comp.mapBase, Comp.eval, SortEmbed.toVal, hl, ← List.map_take]
      exact findM_map_comm (emb.toVal _) _ _
        (fun x => by simpa only [SortEmbed.toEnv, id_map'] using ihp (.cons x ρ)) _
  | anyM K l _ ihp =>
      have hl := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval l ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at hl ihp
      simp only [Comp.mapBase, Comp.eval, SortEmbed.toVal, hl, ← List.map_take]
      exact (anyM_map_comm (emb.toVal _) _ _
        (fun x => by simpa only [SortEmbed.toEnv, id_map'] using ihp (.cons x ρ)) _).trans
        (id_map' _).symm
  | mapM K l _ ihg =>
      have hl := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval l ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at hl ihg
      simp only [Comp.mapBase, Comp.eval, Ty.mapBase, SortEmbed.toVal, hl, ← List.map_take,
        List.mapM_map]
      rw [show (fun x => List.map (emb.toVal _) x) = List.map (emb.toVal _) from rfl,
        List.map_mapM]
      exact List.mapM_congr_left fun x _ => by
        simpa only [Function.comp_apply, SortEmbed.toEnv] using ihg (.cons x ρ)
  | consumeFirstM K l _ mk ihp =>
      have hl := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval l ρ
      have hmk := fun x => Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval mk (.cons x ρ)
      simp only [Ty.mapBase, List.map, SortEmbed.toVal, SortEmbed.toEnv] at hl ihp hmk
      simp only [Comp.mapBase, Comp.eval, SortEmbed.toVal, hl, ← List.map_take]
      exact consumeFirstML_map_comm (emb.toVal _) _ _
        (fun x => by simpa only [SortEmbed.toEnv, id_map'] using ihp (.cons x ρ)) _ _ hmk _
  | foldM K l z _ ihg =>
      have hl := Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval l ρ
      simp only [Ty.mapBase, List.map, SortEmbed.toVal] at hl ihg
      simp only [Comp.mapBase, Comp.eval, hl, Expr.mapBase_eval emb h.op OI₁ OI₂ hOEval z ρ,
        ← List.map_take]
      exact foldlM_map_comm (emb.toVal _) (emb.toVal _) _ _
        (fun acc x => by simpa only [SortEmbed.toEnv] using ihg (.cons x (.cons acc ρ))) _ _

end TransportProofs

end HeteroSyntax

end Cslib.Computability.CostedIR
