/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalRecipePolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeCompose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time composition of local recipes

`eRoute` records which fields and old outputs to retain. With unary indices,
`LocalRecipe.compose_polyTime` computes the composite from its upper recipe,
the list of lower recipes and this route.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

-- As for eLocalRecipe, the fields projection would collide with the generated tuple rule.
/-- The tuple of the fields of a route. -/
abbrev LocalRecipe.Route.tuple (r : LocalRecipe.Route) :
    List (ℕ ⊕ ℕ × ℕ) × List (ℕ × ℕ) :=
  (r.fields, r.old)

/-- Encoding of the tuple of the fields of a route: the framed list of field sources (an upper
field index, or a lower stage and field index, tagged and in unary), then the list of old
outputs (pairs of a lower stage and an old output index, in unary). -/
abbrev eRouteFields : (List (ℕ ⊕ ℕ × ℕ) × List (ℕ × ℕ)) ↪ List Bool :=
  encProd (encList (encSum encUnary (encProd encUnary encUnary)))
    (encList (encProd encUnary encUnary))

/-- Encoding of a route: its field sources (tagged, in unary) and its old outputs (pairs in
unary), as framed lists. -/
def eRoute : LocalRecipe.Route ↪ List Bool :=
  ⟨fun r => eRouteFields r.tuple, fun ⟨_, _⟩ ⟨_, _⟩ h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eRouteFields.injective h); rfl⟩

/-- The route encoding uses the two framed lists in declaration order. -/
@[simp] theorem eRoute_apply (r : LocalRecipe.Route) : eRoute r = eRouteFields r.tuple :=
  rfl

variable {γ : Type} {encIn : γ ↪ List Bool}

namespace LocalRecipe.Route

variable {r : γ → LocalRecipe.Route}

private theorem tuple_polyTime : ComputableInPolyTime LocalRecipe.Route.tuple eRoute eRouteFields :=
  of_eq fun _ => rfl

private theorem fields_polyTime (hr : ComputableInPolyTime r encIn eRoute) :
    ComputableInPolyTime (fun x => (r x).fields) encIn
      (encList (encSum encUnary (encProd encUnary encUnary))) :=
  ((fst _ _).comp tuple_polyTime).comp hr

private theorem old_polyTime (hr : ComputableInPolyTime r encIn eRoute) :
    ComputableInPolyTime (fun x => (r x).old) encIn (encList (encProd encUnary encUnary)) :=
  ((snd _ _).comp tuple_polyTime).comp hr

end LocalRecipe.Route

attribute [local fun_prop] LocalRecipe.Route.fields_polyTime LocalRecipe.Route.old_polyTime

/-- A substituted computed source. -/
private theorem Src.subst_polyTime {hidden offset : γ → ℕ} {received : γ → ℕ → Src}
    {s : γ → Src}
    (hh : ComputableInPolyTime hidden encIn encUnary)
    (ho : ComputableInPolyTime offset encIn encUnary)
    (hr : ComputableInPolyTime (fun p : γ × ℕ => received p.1 p.2) (encProd encIn encUnary)
      eSrc)
    (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => (s x).subst (hidden x) (offset x) (received x)) encIn eSrc :=
  ((eSrc_elim_polyTime (encP := encIn) (encE := eSrc)
    (g0 := fun q : γ × ℕ => if q.2 < hidden q.1 then .hid (offset q.1 + q.2) else .const false)
    (g1 := fun q : γ × ℕ => received q.1 q.2)
    (g2 := fun q : γ × Bool => .const q.2)
    (by polytime) hr (by polytime)).comp (id'.prod hs)).of_enc_eq fun x => by
    apply congrArg eSrc; cases h : s x <;> simp [h, eSrc_elim, eSrc_toSum, Src.subst]

/-- A substituted computed selector map. -/
private theorem SelectorMap.subst_polyTime {d : γ → SelectorMap} {f : γ → Src → Src}
    (hd : ComputableInPolyTime d encIn eSelectorMap)
    (hf : ComputableInPolyTime (fun p : γ × Src => f p.1 p.2) (encProd encIn eSrc) eSrc) :
    ComputableInPolyTime (fun x => (d x).subst (f x)) encIn eSelectorMap := by
  unfold SelectorMap.subst
  have hmaps (l : γ → List (List Src))
      (hl : ComputableInPolyTime l encIn (encList (encList eSrc))) :
      ComputableInPolyTime (fun x => (l x).map (·.map (f x))) encIn (encList (encList eSrc)) :=
    mapWithInput hl (mapWithInput (snd _ _) (hf.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))
  exact eSelectorMap_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (hmaps _ (by fun_prop)) (by fun_prop) (by fun_prop) (hmaps _ (by fun_prop)) (by fun_prop)

namespace LocalRecipe

variable {Rb : γ → LocalRecipe} {Ra : γ → List LocalRecipe}

/-- The lower recipe at a computed owner. -/
@[local fun_prop]
private theorem lowerAt_polyTime {i : γ → ℕ}
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => lowerAt (Ra x) (i x)) encIn eLocalRecipe := by
  polytime [lowerAt]

/-- The offset of a computed lower stage. -/
@[local fun_prop]
private theorem lowerOffset_polyTime {i : γ → ℕ} (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => lowerOffset (Rb x) (Ra x) (i x)) encIn encUnary := by
  polytime [lowerOffset]

/-- An upper source of a computed recipe in the composite. -/
@[local fun_prop]
private theorem upperSubst_polyTime {s : γ → Src} (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => (Rb x).upperSubst (s x)) encIn eSrc :=
  Src.subst_polyTime (received := fun _ => Src.recv) (by fun_prop) (const 0) (by polytime) hs

/-- A source of a computed lower stage in the composite. -/
@[local fun_prop]
private theorem lowerSubst_polyTime {i : γ → ℕ} {s : γ → Src}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hi : ComputableInPolyTime i encIn encUnary) (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => lowerSubst (Rb x) (Ra x) (i x) (s x)) encIn eSrc :=
  Src.subst_polyTime (by polytime) (by polytime) (by polytime) hs

/-- One computed composite field. -/
@[local fun_prop]
private theorem routeField_polyTime {r : γ → ℕ ⊕ ℕ × ℕ}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hr : ComputableInPolyTime r encIn (encSum encUnary (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun x => routeField (Rb x) (Ra x) (r x)) encIn (encList eSrc) :=
  (sumElimWithInput
    (left := fun x p => ((Rb x).fields.getD p []).map (Rb x).upperSubst)
    (right := fun x iq => ((lowerAt (Ra x) iq.1).fields.getD iq.2 []).map
      (lowerSubst (Rb x) (Ra x) iq.1))
    hr (by polytime) (by polytime)).of_enc_eq fun x => by
      apply congrArg (encList eSrc); rcases r x with p | ⟨i, q⟩ <;> rfl

/-- One computed composite old output. -/
@[local fun_prop]
private theorem routeOld_polyTime {r : γ → ℕ × ℕ}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hr : ComputableInPolyTime r encIn (encProd encUnary encUnary)) :
    ComputableInPolyTime (fun x => routeOld (Rb x) (Ra x) (r x)) encIn (encList eSrc) := by
  polytime [routeOld]

/-- **Composing computed recipes is polynomial-time.** -/
@[fun_prop]
theorem compose_polyTime {route : γ → Route}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hroute : ComputableInPolyTime route encIn eRoute) :
    ComputableInPolyTime (fun x => (Rb x).compose (Ra x) (route x)) encIn eLocalRecipe := by
  unfold compose
  refine mk_polyTime (by polytime) (by polytime) (listAppend'
    (mapWithInput (by fun_prop) (SelectorMap.subst_polyTime (snd _ _) (by polytime)))
    (flatMapWithInput (by polytime) (mapWithInput (by polytime)
      (SelectorMap.subst_polyTime (snd _ _) (by polytime))))) (by polytime)

end LocalRecipe

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
