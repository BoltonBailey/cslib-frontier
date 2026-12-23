/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundle
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundleMatch
import CslibFrontier.Foundations.Data.Fin.SigmaFinEquiv

/-!
# Bundles at two positions with equal data

`Recipe.Bundle.Match` compares two bundles at one position by their skeletons. This file compares
two bundles at two positions `v` and `v'` of one placement, whose addresses and owners correspond
by equivalences `τ` and `ρ`: `Recipe.Bundle.ShiftMatch` asks for equal local data, and for address
and owner orders that agree as numbers under the correspondences.

Shift matches are preserved by the constructions of bundles (`Recipe.Bundle.identity`,
`Recipe.Bundle.rekey`, `Recipe.Bundle.append`, `Recipe.Bundle.ofHEq`), under the conditions stated
at each lemma: corresponding address orders and equal received widths for identity bundles,
corresponding new address orders for rekeyed bundles, and record decoders that commute with the
correspondences for rekeyed and appended bundles. For an appended bundle the owner correspondence
is `PreparedContraction.composeFiberCongr`, which moves the middle position by the correspondence
of the upper owners and the owner within it by the correspondence of the lower owners there.

## Main definitions

* `Recipe.Bundle.ShiftMatch`: equal data and corresponding orders at two positions.
* `PreparedContraction.composeFiberCongr`: the correspondence of composite fibers built from
  correspondences of the middle positions and of their fibers.

## Main results

* `Recipe.Bundle.ShiftMatch.append`: appended bundles of shift-matching bundles shift-match.
* `Recipe.Bundle.ShiftMatch.identity`, `Recipe.Bundle.ShiftMatch.rekey`,
  `Recipe.Bundle.ShiftMatch.ofHEq_left`, `Recipe.Bundle.ShiftMatch.ofHEq_right`: shift matches
  along the other constructions.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open PreparedContraction LocalRecipe

section Basic

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N N' : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} {k : ℕ} {scalar : Fin k → K}

/-- **Two bundles at two positions shift-match** under correspondences `τ` of their addresses and
`ρ` of their owners when they have equal data and number corresponding addresses and owners alike
along `τ` and `ρ`: `b'.order (τ a) = b.order a` and `b'.owners (ρ u) = b.owners u`. -/
structure Bundle.ShiftMatch {eval : PreparedContraction N M place A}
    {eval' : PreparedContraction N' M' place A} {v v' : W} {bank : eval.ScalarBank v scalar}
    {bank' : eval'.ScalarBank v' scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // place u = v'} → ((e : E) → BitString (N'.width e)) → List Bool}
    (b : Bundle eval v bank recOf lowerRec) (b' : Bundle eval' v' bank' recOf' lowerRec')
    (τ : A v ≃ A v') (ρ : {u : V // place u = v} ≃ {u : V // place u = v'}) : Prop where
  /-- The data agree. -/
  data : b'.data = b.data
  /-- Corresponding addresses have the same number. -/
  order : ∀ a, (b'.order (τ a) : ℕ) = b.order a
  /-- Corresponding owners have the same number. -/
  owners : ∀ u, (b'.owners (ρ u) : ℕ) = b.owners u

variable {eval : PreparedContraction N M place A} {eval' : PreparedContraction N' M' place A}
  {v v' : W} {bank : eval.ScalarBank v scalar} {bank' : eval'.ScalarBank v' scalar}
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
  {lowerRec' : {u : V // place u = v'} → ((e : E) → BitString (N'.width e)) → List Bool}
  {τ : A v ≃ A v'} {ρ : {u : V // place u = v} ≃ {u : V // place u = v'}}

namespace Bundle.ShiftMatch

variable {b : Bundle eval v bank recOf lowerRec} {b' : Bundle eval' v' bank' recOf' lowerRec'}

/-- Shift-matching bundles number corresponding owners alike. -/
theorem owners_symm (h : ShiftMatch b b' τ ρ) (i : ℕ) (hi : i < b.data.recipe.oldOut.length)
    (hi' : i < b'.data.recipe.oldOut.length) :
    b'.owners.symm ⟨i, hi'⟩ = ρ (b.owners.symm ⟨i, hi⟩) :=
  b'.owners.injective (Fin.ext (by rw [h.owners, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

/-- Shift-matching bundles number corresponding addresses alike. -/
private theorem order_symm (h : ShiftMatch b b' τ ρ) (i : ℕ)
    (hi : i < b.data.recipe.fields.length) (hi' : i < b'.data.recipe.fields.length) :
    b'.order.symm ⟨i, hi'⟩ = τ (b.order.symm ⟨i, hi⟩) :=
  b'.order.injective (Fin.ext (by rw [h.order, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

/-- A shift match under one owner correspondence is a shift match under every owner
correspondence with the same values. -/
theorem congr_fiber {ρ' : {u : V // place u = v} ≃ {u : V // place u = v'}}
    (hρ : ∀ u, (ρ' u).val = (ρ u).val) (h : ShiftMatch b b' τ ρ) : ShiftMatch b b' τ ρ' :=
  ⟨h.data, h.order, fun u =>
    (congrArg (fun x => (b'.owners x : ℕ)) (Subtype.ext (hρ u))).trans (h.owners u)⟩

end Bundle.ShiftMatch

/-- Identity bundles with corresponding address orders and equal received widths shift-match. -/
theorem Bundle.ShiftMatch.identity (A : V → Type) {v v' : V}
    {bank : (PreparedContraction.identity N A).ScalarBank v scalar}
    {bank' : (PreparedContraction.identity N' A).ScalarBank v' scalar}
    {recOf : ((e : E) → BitString (N.width e)) → List Bool}
    {recOf' : ((e : E) → BitString (N'.width e)) → List Bool}
    {lowerRec : {u : V // id u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // id u = v'} → ((e : E) → BitString (N'.width e)) → List Bool}
    {fields fields' width width' : ℕ} (order : A v ≃ Fin fields) (order' : A v' ≃ Fin fields')
    (hlen : ∀ bits, (recOf bits).length = width) (hlen' : ∀ bits, (recOf' bits).length = width')
    (hrec : ∀ u bits, lowerRec u bits = recOf bits)
    (hrec' : ∀ u bits, lowerRec' u bits = recOf' bits) (τ : A v ≃ A v')
    (ρ : {u : V // id u = v} ≃ {u : V // id u = v'})
    (horder : ∀ a, (order' (τ a) : ℕ) = order a) (hwidth : width' = width) :
    Bundle.ShiftMatch (Bundle.identity A v bank order hlen hrec)
      (Bundle.identity A v' bank' order' hlen' hrec') τ ρ := by
  obtain rfl : fields' = fields := Fin.equiv_iff_eq.mp ⟨order'.symm.trans (τ.symm.trans order)⟩
  subst hwidth
  exact ⟨rfl, horder, fun _ => rfl⟩

/-- Rekeyed bundles of shift-matching bundles, with corresponding new orders and record decoders
that commute with the correspondences, shift-match. -/
theorem Bundle.ShiftMatch.rekey {A' : W → Type} (key : ∀ v, A v → A' v)
    (decode : ∀ v, A' v → Option (A v)) {bank : (eval.rekey key decode).ScalarBank v scalar}
    {bank' : (eval'.rekey key decode).ScalarBank v' scalar} {c c' : ℕ} (order : A' v ≃ Fin c)
    (order' : A' v' ≃ Fin c') (τ' : A' v ≃ A' v')
    {inner : Bundle eval v bank.unrekey recOf lowerRec}
    {inner' : Bundle eval' v' bank'.unrekey recOf' lowerRec'}
    (h : Bundle.ShiftMatch inner inner' τ ρ)
    (horder : ∀ a, (order' (τ' a) : ℕ) = order a)
    (hdecode : ∀ a, decode v' (τ' a) = (decode v a).map τ) :
    Bundle.ShiftMatch (Bundle.rekey key decode order inner) (Bundle.rekey key decode order' inner')
      τ' ρ := by
  obtain rfl : c' = c := Fin.equiv_iff_eq.mp ⟨order'.symm.trans (τ'.symm.trans order)⟩
  refine ⟨congrArg₂ LocalData.rekey h.data (congrArg List.ofFn <| funext fun i => ?_),
    horder, h.owners⟩
  have hi : order'.symm i = τ' (order.symm i) :=
    order'.injective (Fin.ext (by rw [horder, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  rw [hi, hdecode]
  cases decode v (order.symm i) with
  | none => rfl
  | some a => exact congrArg some (h.order a)

/-! ### Transported bundles -/

section OfHEq

variable {M'' : WidthNetwork src' dst' K} (hM : M = M'')
  {eval₀ : PreparedContraction N M place A} {eval'' : PreparedContraction N M'' place A}
  (he : HEq eval₀ eval'') {v₀ : W} {bank'' : eval''.ScalarBank v₀ scalar}
  (recOf₀ : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
  {lowerRec₀ : {u : V // place u = v₀} → ((e : E) → BitString (N.width e)) → List Bool}
  (b₀ : ∀ bank : eval₀.ScalarBank v₀ scalar, Bundle eval₀ v₀ bank (recOf₀ M.width) lowerRec₀)

/-- A transported bundle shift-matches what the bundle at every scalar bank shift-matches. -/
theorem Bundle.ShiftMatch.ofHEq_left {X : Bundle eval' v' bank' recOf' lowerRec'}
    {τ : A v₀ ≃ A v'} {ρ : {u : V // place u = v₀} ≃ {u : V // place u = v'}}
    (h : ∀ bank, Bundle.ShiftMatch (b₀ bank) X τ ρ) :
    Bundle.ShiftMatch (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')) X τ ρ := by
  obtain ⟨bank, hd, ho, hw⟩ := Bundle.ofHEq_spec hM he recOf₀ b₀ (bank'' := bank'')
  exact ⟨(h bank).data.trans hd.symm, fun a => ((h bank).order a).trans (ho a).symm,
    fun u => ((h bank).owners u).trans (hw u).symm⟩

/-- A bundle shift-matching the bundle at every scalar bank shift-matches the transported
bundle. -/
theorem Bundle.ShiftMatch.ofHEq_right {X : Bundle eval' v' bank' recOf' lowerRec'}
    {τ : A v' ≃ A v₀} {ρ : {u : V // place u = v'} ≃ {u : V // place u = v₀}}
    (h : ∀ bank, Bundle.ShiftMatch X (b₀ bank) τ ρ) :
    Bundle.ShiftMatch X (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')) τ ρ := by
  obtain ⟨bank, hd, ho, hw⟩ := Bundle.ofHEq_spec hM he recOf₀ b₀ (bank'' := bank'')
  exact ⟨hd.trans (h bank).data, fun a => (ho _).trans ((h bank).order a),
    fun u => (hw _).trans ((h bank).owners u)⟩

end OfHEq

end Basic

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

variable {V W U : Type} {first : V → W} {last : W → U} {v v' : U}

/-- The correspondence of the fibers of `last ∘ first` over `v` and `v'` that moves the middle
position by `ρB` and the owner within it by `ρA`. -/
def composeFiberCongr (ρB : {z // last z = v} ≃ {z // last z = v'})
    (ρA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} ≃
      {u : V // first u = (ρB mid).val}) :
    {u : V // (last ∘ first) u = v} ≃ {u : V // (last ∘ first) u = v'} :=
  (composeFiber first last v).trans ((Equiv.sigmaCongr ρB ρA).trans
    (composeFiber first last v').symm)

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open PreparedContraction LocalRecipe

/-! ### Appended bundles -/

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N N' : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K}
  {T T' : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {a' : PreparedContraction N' M' first A} {b' : PreparedContraction M' T' last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v v' : U}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {recOf' : ((e : H) → BitString (T'.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerB' : {z // last z = v'} → ((e : F) → BitString (M'.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}
  {lowerA' : ∀ mid : {z // last z = v'}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N'.width e)) → List Bool}
  (bank : (a.append b earlierKey decode).ScalarBank v scalar)
  (bank' : (a'.append b' earlierKey decode).ScalarBank v' scalar)
  {ub : Bundle b v bank.upper recOf lowerB} {ub' : Bundle b' v' bank'.upper recOf' lowerB'}
  {lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid)}
  {lb' : ∀ mid, Bundle a' mid.val (bank'.lower mid) (lowerB' mid) (lowerA' mid)}
  {τB : B v ≃ B v'} {ρB : {z // last z = v} ≃ {z // last z = v'}}
  {τA : ∀ mid : {z // last z = v}, A mid.val ≃ A (ρB mid).val}
  {ρA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} ≃ {u : V // first u = (ρB mid).val}}

/-- The owner number of an appended bundle, lexicographically. -/
private theorem appendOwners_val {v : U}
    (bank : (a.append b earlierKey decode).ScalarBank v scalar)
    {recOf : ((e : H) → BitString (T.width e)) → List Bool}
    {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
    {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
      ((e : E) → BitString (N.width e)) → List Bool}
    (ub : Bundle b v bank.upper recOf lowerB)
    (lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid))
    (u : {u : V // (last ∘ first) u = v}) :
    (Bundle.appendOwners bank ub lb u : ℕ) =
      finSigmaFinEquiv (⟨ub.owners (composeFiber first last v u).1,
        Bundle.lowerOwners bank ub lb _ (composeFiber first last v u).2⟩ :
          (i : Fin ub.data.recipe.oldOut.length) × Fin (Bundle.lowerCounts bank ub lb i)) :=
  rfl

omit [Finite V] [Finite W] in
/-- `composeFiberCongr` moves the middle position by `ρB` and the owner by `ρA`. -/
private theorem composeFiber_composeFiberCongr (u : {u : V // (last ∘ first) u = v}) :
    composeFiber first last v' (composeFiberCongr ρB ρA u) =
      ⟨ρB (composeFiber first last v u).1, ρA _ (composeFiber first last v u).2⟩ :=
  (composeFiber first last v').apply_symm_apply _

/-- **Appended bundles of shift-matching bundles shift-match** under the address correspondence
`τB` of the upper bundles and the owner correspondence
`PreparedContraction.composeFiberCongr ρB ρA`, when the upper bundles shift-match under `τB` and
`ρB`, the lower bundles at each middle position `mid` and at `ρB mid` shift-match under `τA mid`
and `ρA mid`, and the record decoder commutes with the correspondences. -/
theorem Bundle.ShiftMatch.append (hu : Bundle.ShiftMatch ub ub' τB ρB)
    (hl : ∀ mid, Bundle.ShiftMatch (lb mid) (lb' (ρB mid)) (τA mid) (ρA mid))
    (hdecode : ∀ x, decode v' (τB x) = (decode v x).map fun p => ⟨ρB p.1, τA p.1 p.2⟩) :
    Bundle.ShiftMatch (Bundle.append bank ub lb) (Bundle.append bank' ub' lb') τB
      (composeFiberCongr ρB ρA) := by
  have hlen : ub'.data.recipe.oldOut.length = ub.data.recipe.oldOut.length := hu.data ▸ rfl
  have hfields : ub'.data.recipe.fields.length = ub.data.recipe.fields.length := hu.data ▸ rfl
  have hcount (i : ℕ) (hi : i < ub'.data.recipe.oldOut.length) :
      Bundle.lowerCounts bank' ub' lb' ⟨i, hi⟩ = Bundle.lowerCounts bank ub lb ⟨i, hlen ▸ hi⟩ := by
    rw [Bundle.lowerCounts_eq, Bundle.lowerCounts_eq, hu.owners_symm i (hlen ▸ hi) hi]
    exact congrArg (fun d : LocalData => d.recipe.oldOut.length) (hl _).data
  refine ⟨?_, hu.order, fun u => ?_⟩
  · change LocalData.append ub'.data (Bundle.lowers bank' ub' lb')
      (Bundle.appendRoute bank' ub' lb') = _
    rw [hu.data]
    congr 1
    · unfold Bundle.lowers
      rw [List.ofFn_congr hlen]
      exact congrArg List.ofFn (funext fun i =>
        (congrArg (fun x => (lb' x).data)
          (hu.owners_symm i i.isLt (Fin.cast hlen.symm i).isLt)).trans (hl _).data)
    · refine Route.ofOrders_eq _ _ _ _ _ hfields hlen (fun i => hcount i i.isLt) fun i => ?_
      rw [show ub'.order.symm i = τB (ub.order.symm (Fin.cast hfields i)) from
        hu.order_symm i (Fin.cast hfields i).isLt i.isLt, hdecode]
      cases decode v (ub.order.symm (Fin.cast hfields i)) with
      | none => rfl
      | some p => simp [hu.owners, (hl p.1).order]
  · change (Bundle.appendOwners bank' ub' lb' (composeFiberCongr ρB ρA u) : ℕ) =
      Bundle.appendOwners bank ub lb u
    rw [appendOwners_val, appendOwners_val, composeFiber_composeFiberCongr]
    exact ForMathlib.finSigmaFinEquiv_congr hlen hcount _ _ _ _ (hu.owners _) ((hl _).owners _)

end Append

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
