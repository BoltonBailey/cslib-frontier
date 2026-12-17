/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.CompSemEquiv
public import CslibFrontier.Computability.CostedIR.Reductions.Basic

/-!
# Comparator Admissibility (`UsesKeyOrd`) for Same-Sort `CostedIR` Reductions

Lifts comparator admissibility (`UsesKeyOrd`, `Comp.UsesKeyOrd` from
`CslibFrontier/Computability/CostedIR/CompSemEquiv.lean`) to same-sort variable renamings and
black-box reductions (`CostedRed` from
`CslibFrontier/Computability/CostedIR/Reductions/Basic.lean`), matching `CostedRed.IsStatic` and
closing `CostedRed.precompose` under `UsesKeyOrd`.

## Main definitions

- `CostedRed.UsesKeyOrd`: comparator admissibility for a single-phase `CostedRed`.

## Main results

- `Expr.rename_usesKeyOrd`, `Comp.rename_usesKeyOrd`: context variable renaming preserves
  `UsesKeyOrd`.
- `CostedRed.precompose_usesKeyOrd`: same-signature `CostedRed.precompose` preserves
  `CostedRed.UsesKeyOrd`.
-/

public section

namespace Cslib.Computability.CostedIR

/-- Context variable renaming preserves `UsesKeyOrd` on expressions. -/
theorem Expr.rename_usesKeyOrd {B : Type} {O : OpSig B}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) (hu : UsesKeyOrd keyOrd e) :
    UsesKeyOrd keyOrd (e.map (OpHom.id O) f) := by
  induction e generalizing Δ with
  | var | unit | bool | nat | none | nil => trivial
  | mEmpty => exact hu
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih f hu
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb
  | take _ _ iha ihb | appendL _ _ iha ihb => exact ⟨iha f hu.1, ihb f hu.2⟩
  | letE _ _ iha ihb | findB _ _ iha ihb | anyB _ _ iha ihb | mapB _ _ iha ihb =>
      exact ⟨iha f hu.1, ihb (Var.lift f) hu.2⟩
  | ite _ _ _ iha ihb ihc => exact ⟨iha f hu.1, ihb f hu.2.1, ihc f hu.2.2⟩
  | caseOpt _ _ _ iha ihb ihc => exact ⟨iha f hu.1, ihb f hu.2.1, ihc (Var.lift f) hu.2.2⟩
  | caseSum _ _ _ iha ihb ihc =>
      exact ⟨iha f hu.1, ihb (Var.lift f) hu.2.1, ihc (Var.lift f) hu.2.2⟩
  | caseList _ _ _ iha ihb ihc =>
      exact ⟨iha f hu.1, ihb f hu.2.1, ihc (Var.lift (Var.lift f)) hu.2.2⟩
  | foldrB _ _ _ iha ihb ihc =>
      exact ⟨iha f hu.1, ihb f hu.2.1, ihc (Var.lift (Var.lift f)) hu.2.2⟩
  | whileB _ _ _ iha ihb ihc => exact ⟨iha f hu.1, ihb f hu.2.1, ihc (Var.lift f) hu.2.2⟩
  | mGet _ _ _ _ _ _ ihm ihk =>
      obtain ⟨⟨ko, hko, rfl, rfl⟩, hk, hv, hm, hkey⟩ := hu
      exact ⟨⟨ko, hko, (Expr.map_id ko.eqE).symm, (Expr.map_id ko.ltE).symm⟩,
        hk, hv, ihm f hm, ihk f hkey⟩
  | mSet _ _ _ _ _ _ _ ihm ihk ihv =>
      obtain ⟨⟨ko, hko, rfl, rfl⟩, hk, hv, hm, hkey, hval⟩ := hu
      exact ⟨⟨ko, hko, (Expr.map_id ko.eqE).symm, (Expr.map_id ko.ltE).symm⟩,
        hk, hv, ihm f hm, ihk f hkey, ihv f hval⟩

/-- Context variable renaming preserves `Comp.UsesKeyOrd`. -/
theorem Comp.rename_usesKeyOrd {B : Type} {O : OpSig B} {I : IfaceSig B}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {Γ Δ : List (Ty B)} {t : Ty B}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) (hu : c.UsesKeyOrd keyOrd) :
    (c.rename f).UsesKeyOrd keyOrd := by
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e => exact e.rename_usesKeyOrd f hu
  | bind _ _ ihc ihk => exact ⟨ihc f hu.1, ihk (Var.lift f) hu.2⟩
  | ite b _ _ ihc ihd => exact ⟨b.rename_usesKeyOrd f hu.1, ihc f hu.2.1, ihd f hu.2.2⟩
  | caseOpt e _ _ ihn ihs =>
      exact ⟨e.rename_usesKeyOrd f hu.1, ihn f hu.2.1, ihs (Var.lift f) hu.2.2⟩
  | caseSum e _ _ ihl ihr =>
      exact ⟨e.rename_usesKeyOrd f hu.1, ihl (Var.lift f) hu.2.1, ihr (Var.lift f) hu.2.2⟩
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      exact ⟨e.rename_usesKeyOrd f hu.1, ihb (Var.lift f) hu.2⟩
  | consumeFirstM _ l _ mk ihp =>
      exact ⟨l.rename_usesKeyOrd f hu.1, ihp (Var.lift f) hu.2.1,
        mk.rename_usesKeyOrd (Var.lift f) hu.2.2⟩
  | foldM _ l z _ ihg =>
      exact ⟨l.rename_usesKeyOrd f hu.1, z.rename_usesKeyOrd f hu.2.1,
        ihg (Var.lift (Var.lift f)) hu.2.2⟩

/-- Comparator admissibility for a single-phase `CostedRed`, requiring `init`, `handle`, and
`finish` to use only comparators registered in `keyOrd`. -/
structure CostedRed.UsesKeyOrd {B : Type} {O : OpSig B} {I : IfaceSig B}
    {qTy rTy rIn aIn aOut out : Ty B} (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    (R : CostedRed O I qTy rTy rIn aIn aOut out) : Prop where
  /-- `init` uses only registered comparators. -/
  init : R.init.UsesKeyOrd keyOrd
  /-- `handle` uses only registered comparators. -/
  handle : R.handle.UsesKeyOrd keyOrd
  /-- `finish` uses only registered comparators. -/
  finish : R.finish.UsesKeyOrd keyOrd

/-- Same-signature `CostedRed.precompose` preserves `CostedRed.UsesKeyOrd`. -/
theorem CostedRed.precompose_usesKeyOrd {B : Type} {O : OpSig B} {I : IfaceSig B}
    {rIn₁ aIn₁ aOut₁ out₁ qTy₂ rTy₂ aIn₂ aOut₂ : Ty B}
    {R_out : CostedRed O I .unit .unit rIn₁ aIn₁ aOut₁ out₁}
    {R_in : CostedRed O I qTy₂ rTy₂ aIn₁ aIn₂ aOut₂ aOut₁}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    (hOut : R_out.UsesKeyOrd keyOrd) (hIn : R_in.UsesKeyOrd keyOrd) :
    (R_out.precompose R_in).UsesKeyOrd keyOrd where
  init := ⟨hOut.init, ⟨trivial, ⟨Comp.rename_usesKeyOrd _ _ hIn.init,
    ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩
  handle := ⟨trivial, ⟨Comp.rename_usesKeyOrd _ _ hIn.handle, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
  finish := ⟨trivial, ⟨trivial, ⟨Comp.rename_usesKeyOrd _ _ hIn.finish,
    Comp.rename_usesKeyOrd _ _ hOut.finish⟩⟩⟩

end Cslib.Computability.CostedIR
