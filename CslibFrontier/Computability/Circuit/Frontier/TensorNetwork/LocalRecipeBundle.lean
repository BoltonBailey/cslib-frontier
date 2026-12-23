/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeAppend
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeCopyStage
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRekeyOrders
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStage

/-!
# Local data of composite recipes, and represented bundles

`Recipe.LocalData` is plain data describing a composite recipe: stage data of shrinking and
refresh stages, identity stages, rekeyed stages, and appended stages with their routes. Its
recipe `Recipe.LocalData.recipe` is a total list function.

A `Recipe.Bundle` of a prepared contraction at a position consists of local data together with
orders of the addresses and owners for which its recipe represents the contraction. Bundles are
built along the constructions of prepared contractions:

* `Recipe.Bundle.identity` for `PreparedContraction.identity`;
* `Recipe.Bundle.rekey` for `PreparedContraction.rekey`, given an order of the new addresses;
* `Recipe.Bundle.append` for `PreparedContraction.append`, for any scalar bank of the appended
  contraction;
* `Recipe.Bundle.ofHEq` across an equality of output networks.

The composite order of `Bundle.append` is the order of the upper bundle, its owners are
numbered lexicographically, and its route is `LocalRecipe.Route.ofOrders`, as in
`Recipe.Represents.appendOfOrders`. Appending adds the leaves and nodes of the lower data once
for each owner of the upper bundle.

## Main definitions

* `Recipe.LocalData`, `Recipe.LocalData.recipe`: local data and its recipe.
* `Recipe.LocalData.leafCount`, `Recipe.LocalData.nodeCount`: the numbers of leaves and of nodes
  of local data.
* `Recipe.Bundle`: local data whose recipe represents a prepared contraction.
* `Recipe.Bundle.identity`, `Recipe.Bundle.rekey`, `Recipe.Bundle.append`,
  `Recipe.Bundle.ofHEq`: bundles along the constructions of prepared contractions.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open PreparedContraction LocalRecipe

/-- Plain local data describing a composite recipe. -/
inductive LocalData
  /-- The stage data of a shrinking stage. -/
  | shrink (data : StageData)
  /-- The stage data of a refresh stage. -/
  | refresh (data : CopyStageData)
  /-- The identity stage with `fields` addresses and `width` received bits. -/
  | identity (fields width : ℕ)
  /-- A stage installed under a larger address family. -/
  | rekey (data : LocalData) (route : List (Option ℕ))
  /-- An upper stage appended to the lower stages of its owners, in owner order. -/
  | append (upper : LocalData) (lower : List LocalData) (route : Route)

mutual

/-- The recipe of local data. -/
def LocalData.recipe : LocalData → LocalRecipe
  | .shrink data => data.recipe
  | .refresh data => data.recipe
  | .identity fields width => LocalRecipe.identity fields width
  | .rekey data route => data.recipe.rekey route
  | .append upper lower route => upper.recipe.compose (LocalData.recipes lower) route

/-- The recipes of a list of local data. -/
def LocalData.recipes : List LocalData → List LocalRecipe
  | [] => []
  | data :: rest => data.recipe :: LocalData.recipes rest

end

/-- The recipes of a list of local data are its pointwise recipes. -/
theorem LocalData.recipes_eq_map (l : List LocalData) : LocalData.recipes l = l.map recipe := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [LocalData.recipes, ih]

/-- The lower recipe at a position of a list of local data is the recipe of that entry. -/
theorem lowerAt_recipes_ofFn {m : ℕ} (f : Fin m → LocalData) (i : Fin m) :
    lowerAt (LocalData.recipes (List.ofFn f)) i = (f i).recipe := by
  simp [lowerAt, LocalData.recipes_eq_map, List.getD_eq_getElem?_getD]

mutual

/-- The number of leaves of local data: its shrinking, refresh and identity stages. -/
def LocalData.leafCount : LocalData → ℕ
  | .shrink _ => 1
  | .refresh _ => 1
  | .identity _ _ => 1
  | .rekey data _ => data.leafCount
  | .append upper lower _ => LocalData.leafCountList lower + upper.leafCount

/-- The total number of leaves of a list of local data. -/
def LocalData.leafCountList : List LocalData → ℕ
  | [] => 0
  | data :: rest => data.leafCount + LocalData.leafCountList rest

end

mutual

/-- The number of nodes of local data, counting each leaf, `rekey` and `append` once. -/
def LocalData.nodeCount : LocalData → ℕ
  | .shrink _ => 1
  | .refresh _ => 1
  | .identity _ _ => 1
  | .rekey data _ => data.nodeCount + 1
  | .append upper lower _ => LocalData.nodeCountList lower + upper.nodeCount + 1

/-- The total number of nodes of a list of local data. -/
def LocalData.nodeCountList : List LocalData → ℕ
  | [] => 0
  | data :: rest => data.nodeCount + LocalData.nodeCountList rest

end

private theorem LocalData.leafCountList_eq_sum (l : List LocalData) :
    LocalData.leafCountList l = (l.map leafCount).sum := by
  induction l <;> simp [LocalData.leafCountList, *]

private theorem LocalData.nodeCountList_eq_sum (l : List LocalData) :
    LocalData.nodeCountList l = (l.map nodeCount).sum := by
  induction l <;> simp [LocalData.nodeCountList, *]

/-- Local data with orders for which its recipe represents a prepared contraction at a
position. -/
structure Bundle {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
    {A : W → Type} {k : ℕ} {scalar : Fin k → K}
    (eval : PreparedContraction N M place A) (v : W) (bank : eval.ScalarBank v scalar)
    (recOf : ((e : F) → BitString (M.width e)) → List Bool)
    (lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool) where
  /-- The local data. -/
  data : LocalData
  /-- The order of the addresses. -/
  order : A v ≃ Fin data.recipe.fields.length
  /-- The order of the owners. -/
  owners : {u : V // place u = v} ≃ Fin data.recipe.oldOut.length
  /-- The recipe of the data represents the contraction. -/
  rep : Represents data.recipe eval v bank recOf lowerRec order owners

section Basic

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A A' : W → Type} {k : ℕ} {scalar : Fin k → K}

/-- Transport `Represents` along an equality of recipes and of the numbers of the orders. -/
def Represents.congr {eval : PreparedContraction N M place A} {v : W}
    {bank : eval.ScalarBank v scalar} {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {R R' : LocalRecipe} {order : A v ≃ Fin R.fields.length}
    {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (r : Represents R eval v bank recOf lowerRec order owners) (h : R = R')
    {order' : A v ≃ Fin R'.fields.length}
    {owners' : {u : V // place u = v} ≃ Fin R'.oldOut.length}
    (horder : ∀ a, (order' a : ℕ) = order a) (howners : ∀ u, (owners' u : ℕ) = owners u) :
    Represents R' eval v bank recOf lowerRec order' owners' :=
  match R', h, order', owners', horder, howners with
  | _, rfl, order', owners', horder, howners =>
    (Equiv.ext fun a => Fin.ext (horder a) : order' = order) ▸
      (Equiv.ext fun u => Fin.ext (howners u) : owners' = owners) ▸ r

/-- The owner of a position under the identity placement. -/
def identityOwners (v : V) : {u : V // id u = v} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨v, rfl⟩
  left_inv u := Subtype.ext u.property.symm
  right_inv _ := Subsingleton.elim _ _

/-- The bundle of the identity contraction, for any order of its addresses. -/
noncomputable def Bundle.identity (A : V → Type) (v : V)
    (bank : (PreparedContraction.identity N A).ScalarBank v scalar)
    {recOf : ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec : {u : V // id u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {fields width : ℕ} (order : A v ≃ Fin fields) (hlen : ∀ bits, (recOf bits).length = width)
    (hrec : ∀ u bits, lowerRec u bits = recOf bits) :
    Bundle (PreparedContraction.identity N A) v bank recOf lowerRec where
  data := .identity fields width
  order := order.trans (finCongr (LocalRecipe.length_identity_fields fields width).symm)
  owners := identityOwners v
  rep := Represents.identity A v bank hlen hrec _ _

/-- The bundle of a rekeyed contraction: the new addresses are numbered by `order'`, and the
route `LocalRecipe.rekeyRoute` copies the field of every decoded address. -/
noncomputable def Bundle.rekey {eval : PreparedContraction N M place A}
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) {v : W}
    {bank : (eval.rekey key decode).ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {c : ℕ} (order' : A' v ≃ Fin c) (inner : Bundle eval v bank.unrekey recOf lowerRec) :
    Bundle (eval.rekey key decode) v bank recOf lowerRec where
  data := .rekey inner.data (rekeyRoute (decode v) order' fun a => inner.order a)
  order := order'.trans (finCongr (by simp [LocalData.recipe, rekeyRoute]))
  owners := inner.owners
  rep := inner.rep.rekeyOfOrders key decode order'

/-- Transport a bundle across an equality of output networks, for a received-bit reader that
is defined for every width function. -/
def Bundle.ofHEq {M' : WidthNetwork src' dst' K} (hM : M = M')
    {eval : PreparedContraction N M place A} {eval' : PreparedContraction N M' place A}
    (he : HEq eval eval') {v : W} {bank' : eval'.ScalarBank v scalar}
    (recOf : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    (b : ∀ bank : eval.ScalarBank v scalar, Bundle eval v bank (recOf M.width) lowerRec) :
    Bundle eval' v bank' (recOf M'.width) lowerRec :=
  match M', hM, eval', he, bank' with
  | _, rfl, _, .refl _, bank' => b bank'

end Basic

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}

variable (bank : (a.append b earlierKey decode).ScalarBank v scalar)
  (ub : Bundle b v bank.upper recOf lowerB)
  (lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid))

/-- The lower data of an appended bundle, in the owner order of the upper bundle. -/
def Bundle.lowers : List LocalData :=
  List.ofFn fun i : Fin ub.data.recipe.oldOut.length => (lb (ub.owners.symm i)).data

/-- The lower recipe at the owner number of a middle position is the recipe of its lower
bundle. -/
theorem Bundle.lowerAt_lowers (mid : {z // last z = v}) :
    lowerAt (LocalData.recipes (Bundle.lowers bank ub lb)) (ub.owners mid) =
      (lb mid).data.recipe :=
  (lowerAt_recipes_ofFn _ _).trans
    (congrArg (fun x => (lb x).data.recipe) (ub.owners.symm_apply_apply mid))

/-- The number of owners of each lower stage. -/
def Bundle.lowerCounts (i : Fin ub.data.recipe.oldOut.length) : ℕ :=
  (lowerAt (LocalData.recipes (Bundle.lowers bank ub lb)) i).oldOut.length

/-- The owner count of lower stage `i` is that of the lower bundle of upper owner `i`. -/
theorem Bundle.lowerCounts_eq (i : Fin ub.data.recipe.oldOut.length) :
    Bundle.lowerCounts bank ub lb i = (lb (ub.owners.symm i)).data.recipe.oldOut.length := by
  unfold Bundle.lowerCounts Bundle.lowers
  rw [lowerAt_recipes_ofFn]

/-- The route of an appended bundle. -/
def Bundle.appendRoute : Route :=
  Route.ofOrders (decode v) ub.order (fun mid => ub.owners mid) (fun mid lk => (lb mid).order lk)
    (Bundle.lowerCounts bank ub lb)

/-- The address order of the lower stage at a middle position. -/
def Bundle.lowerOrder (mid : {z // last z = v}) :
    A mid.val ≃ Fin (lowerAt (LocalData.recipes (Bundle.lowers bank ub lb))
      (ub.owners mid)).fields.length :=
  (lb mid).order.trans
    (finCongr (congrArg (fun R => R.fields.length) (Bundle.lowerAt_lowers bank ub lb mid)).symm)

/-- The owner order of the lower stage at a middle position. -/
def Bundle.lowerOwners (mid : {z // last z = v}) :
    {u : V // first u = mid.val} ≃ Fin (Bundle.lowerCounts bank ub lb (ub.owners mid)) :=
  (lb mid).owners.trans
    (finCongr (congrArg (fun R => R.oldOut.length) (Bundle.lowerAt_lowers bank ub lb mid)).symm)

/-- The owner order of an appended bundle: lexicographic in the upper and lower owner orders. -/
def Bundle.appendOwners : {u : V // (last ∘ first) u = v} ≃ Fin (ub.data.recipe.compose
    (LocalData.recipes (Bundle.lowers bank ub lb)) (Bundle.appendRoute bank ub lb)).oldOut.length :=
  (composeFiber first last v).trans ((Equiv.sigmaCongrRight (Bundle.lowerOwners bank ub lb)).trans
    ((Equiv.sigmaCongrLeft (β := fun i => Fin (Bundle.lowerCounts bank ub lb i)) ub.owners).trans
      (finSigmaFinEquiv.trans
        (finCongr (by simp [compose, Bundle.appendRoute, Route.ofOrders])))))

/-- **Bundles compose along appended contractions**, for any scalar bank of the composite. -/
noncomputable def Bundle.append :
    Bundle (a.append b earlierKey decode) v bank recOf
      (fun u => lowerA (composeFiber first last v u).1 (composeFiber first last v u).2) where
  data := .append ub.data (Bundle.lowers bank ub lb) (Bundle.appendRoute bank ub lb)
  order := ub.order.trans
    (finCongr (by simp [LocalData.recipe, compose, Bundle.appendRoute, Route.ofOrders]))
  owners := Bundle.appendOwners bank ub lb
  rep := Represents.appendOfOrders (Ra := LocalData.recipes (Bundle.lowers bank ub lb))
    (orderA := Bundle.lowerOrder bank ub lb) (ownersA := Bundle.lowerOwners bank ub lb) bank
    ub.rep fun mid => (lb mid).rep.congr (Bundle.lowerAt_lowers bank ub lb mid).symm
      (fun _ => rfl) (fun _ => rfl)

/-- If the upper bundle has at most `n` owners and `ul` leaves, and each lower bundle at most
`ll` leaves, the appended bundle has at most `n * ll + ul` leaves. -/
theorem Bundle.leafCount_append_le {n ul ll : ℕ} (hn : ub.data.recipe.oldOut.length ≤ n)
    (hu : ub.data.leafCount ≤ ul) (hl : ∀ mid, (lb mid).data.leafCount ≤ ll) :
    (Bundle.append bank ub lb).data.leafCount ≤ n * ll + ul := by
  simp only [Bundle.append, Bundle.lowers, LocalData.leafCount, LocalData.leafCountList_eq_sum,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  refine Nat.add_le_add ((Finset.sum_le_card_nsmul _ _ ll fun i _ => hl _).trans ?_) hu
  simpa using Nat.mul_le_mul_right ll hn

/-- If the upper bundle has at most `n` owners and `uo` nodes, and each lower bundle at most
`lo` nodes, the appended bundle has at most `n * lo + uo + 1` nodes, counting the `append`
node. -/
theorem Bundle.nodeCount_append_le {n uo lo : ℕ} (hn : ub.data.recipe.oldOut.length ≤ n)
    (hu : ub.data.nodeCount ≤ uo) (hl : ∀ mid, (lb mid).data.nodeCount ≤ lo) :
    (Bundle.append bank ub lb).data.nodeCount ≤ n * lo + uo + 1 := by
  simp only [Bundle.append, Bundle.lowers, LocalData.nodeCount, LocalData.nodeCountList_eq_sum,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  refine Nat.add_le_add_right (Nat.add_le_add
    ((Finset.sum_le_card_nsmul _ _ lo fun i _ => hl _).trans ?_) hu) 1
  simpa using Nat.mul_le_mul_right lo hn

/-- The lower stages of an appended bundle have at most `n * m` owners in total, when the upper
bundle has at most `n` owners and each lower bundle at most `m`. -/
theorem Bundle.sum_lowerCounts_le {n m : ℕ} (hn : ub.data.recipe.oldOut.length ≤ n)
    (hm : ∀ mid, (lb mid).data.recipe.oldOut.length ≤ m) :
    ∑ i, Bundle.lowerCounts bank ub lb i ≤ n * m := by
  refine (Finset.sum_le_card_nsmul _ _ m fun i _ =>
    (Bundle.lowerCounts_eq bank ub lb i).trans_le (hm _)).trans ?_
  simpa using Nat.mul_le_mul_right m hn

end Append

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
