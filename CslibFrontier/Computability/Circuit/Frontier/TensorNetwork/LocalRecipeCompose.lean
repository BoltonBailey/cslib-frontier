/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Composition of local recipes by source substitution

Place the hidden words of the lower stages after the upper hidden word, in owner order.
Each lower stage receives the bits of its corresponding upper output. An out-of-range
hidden bit must still read as false even if the next stage stores a bit at that offset.

## Main results

* `LocalRecipe.compose_admit_iff` splits admission into the upper and lower checks.
* `LocalRecipe.count_compose_labels` adds the scalar counts of the respective stages.

Both results assume that the environments agree on the substituted sources. They are
independent of the route chosen for the output fields.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- Substitute a source of one stage by a source of the composite. Hidden bit `i` below
`hidden` moves to `offset + i`, a hidden bit past `hidden` reads `false` (as it does in the
stage's own word), and received bit `i` becomes `received i`. -/
def Src.subst (hidden offset : ℕ) (received : ℕ → Src) : Src → Src
  | .hid i => if i < hidden then .hid (offset + i) else .const false
  | .recv i => received i
  | .const b => .const b

/-- A substituted source reads in the composite environment what the source reads in the
stage's own environment, when the moved hidden bits and the received sources agree. -/
theorem Src.read_subst {env env' : Env} {hidden offset : ℕ} {received : ℕ → Src}
    (hid : ∀ i < hidden, env.1.getD (offset + i) false = env'.1.getD i false)
    (len : env'.1.length ≤ hidden)
    (recv : ∀ i, (received i).read env = env'.2.getD i false) (s : Src) :
    (s.subst hidden offset received).read env = s.read env' := by
  cases s with
  | hid i =>
    by_cases hi : i < hidden
    · simp only [subst, ite_eq_left hi, read]
      exact hid i hi
    · simp only [subst, ite_eq_right hi, read]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  | recv i => exact recv i
  | const b => rfl

/-- Reading substituted sources equals reading the original sources elsewhere. -/
theorem Src.readAll_map {env env' : Env} {f : Src → Src}
    (hf : ∀ s, (f s).read env = s.read env') (l : List Src) :
    Src.readAll env (l.map f) = Src.readAll env' l := by
  simp [readAll, Function.comp_def, hf]

/-- Bit `i` of a read list is the read of source `i` (`false` past the end). -/
theorem Src.getD_readAll (env : Env) (l : List Src) (i : ℕ) :
    (Src.readAll env l).getD i false = (l.getD i (.const false)).read env := by
  exact List.getD_map l (.const false) (Src.read env) (n := i)

/-- Substitute the sources of a selector map. -/
def SelectorMap.subst (d : SelectorMap) (f : Src → Src) : SelectorMap :=
  { d with supply := d.supply.map (·.map f), demand := d.demand.map (·.map f) }

namespace SelectorMap

variable (d : SelectorMap) {f : Src → Src} {env env' : Env}

private theorem supplyBits_subst (hf : ∀ s, (f s).read env = s.read env') :
    (d.subst f).supplyBits env = d.supplyBits env' := by
  simp only [subst, supplyBits, List.map_map]
  exact List.map_congr_left fun l _ => Src.readAll_map hf l

private theorem admit_subst (hf : ∀ s, (f s).read env = s.read env') :
    (d.subst f).admit env = d.admit env' := by
  unfold admit selectorNumbers anchorHeader
  rw [d.supplyBits_subst hf]
  rfl

private theorem labels_subst (hf : ∀ s, (f s).read env = s.read env') :
    (d.subst f).labels env = d.labels env' := by
  have hd (i : ℕ) : Src.readAll env ((d.subst f).demand.getD i []) =
      Src.readAll env' (d.demand.getD i []) := by
    rw [← Src.readAll_map hf]
    exact congrArg (Src.readAll env) (List.getD_map d.demand [] (·.map f) (n := i))
  have hlen : (d.subst f).supply.length = d.supply.length := List.length_map ..
  unfold labels key slice selectorNumbers anchorHeader
  rw [d.supplyBits_subst hf, hlen]
  simp only [hd]
  rfl

end SelectorMap

namespace LocalRecipe

/-- The recipe with no hidden bits, fields, maps or owners. -/
def empty : LocalRecipe :=
  ⟨0, [], [], []⟩

/-- The lower recipe at owner `i` of the upper recipe (`empty` past the end of the list). -/
def lowerAt (Ra : List LocalRecipe) (i : ℕ) : LocalRecipe :=
  Ra.getD i empty

/-- The offset of the hidden word of lower stage `i` in the composite hidden word. -/
def lowerOffset (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) : ℕ :=
  Rb.hidden + ((List.range i).map fun l => (lowerAt Ra l).hidden).sum

/-- An upper source in the composite: the upper hidden word is the prefix. -/
def upperSubst (Rb : LocalRecipe) : Src → Src :=
  Src.subst Rb.hidden 0 .recv

/-- A source of lower stage `i` in the composite: hidden bits move to the stage's offset, and
received bit `j` is bit `j` of the upper old output `i`. -/
def lowerSubst (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) : Src → Src :=
  Src.subst (lowerAt Ra i).hidden (lowerOffset Rb Ra i) fun j =>
    Rb.upperSubst ((Rb.oldOut.getD i []).getD j (.const false))

/-- Where the composite fields and old outputs come from: field `.inl p` is upper field `p`,
field `.inr (i, q)` is field `q` of lower stage `i`, and old output `(i, q)` is old output `q`
of lower stage `i`. -/
structure Route where
  /-- The source of each composite field. -/
  fields : List (ℕ ⊕ ℕ × ℕ)
  /-- The source of each composite old output. -/
  old : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- One composite field, read from its routed stage. -/
def routeField (Rb : LocalRecipe) (Ra : List LocalRecipe) : ℕ ⊕ ℕ × ℕ → List Src
  | .inl p => (Rb.fields.getD p []).map Rb.upperSubst
  | .inr (i, q) => ((lowerAt Ra i).fields.getD q []).map (lowerSubst Rb Ra i)

/-- One composite old output, read from its routed lower stage. -/
def routeOld (Rb : LocalRecipe) (Ra : List LocalRecipe) (r : ℕ × ℕ) : List Src :=
  ((lowerAt Ra r.1).oldOut.getD r.2 []).map (lowerSubst Rb Ra r.1)

/-- Compose an upper recipe with the lower recipes of its owners (lower recipe `i` receives the
upper old output `i`). The maps are the upper maps followed by the maps of each lower stage. -/
def compose (Rb : LocalRecipe) (Ra : List LocalRecipe) (route : Route) : LocalRecipe where
  hidden := lowerOffset Rb Ra Rb.oldOut.length
  fields := route.fields.map (routeField Rb Ra)
  maps := Rb.maps.map (·.subst Rb.upperSubst) ++
    (List.range Rb.oldOut.length).flatMap fun i =>
      (lowerAt Ra i).maps.map (·.subst (lowerSubst Rb Ra i))
  oldOut := route.old.map (routeOld Rb Ra)

variable {Rb : LocalRecipe} {Ra : List LocalRecipe} {route : Route} {envC envB : Env}
  {envs : ℕ → Env}

/-- A composite recipe admits exactly when the upper recipe and every lower recipe admit, on
environments that agree with the substitutions. -/
theorem compose_admit_iff (upper : ∀ s, (Rb.upperSubst s).read envC = s.read envB)
    (lower : ∀ i < Rb.oldOut.length, ∀ s, (lowerSubst Rb Ra i s).read envC = s.read (envs i)) :
    (Rb.compose Ra route).admit envC = true ↔
      Rb.admit envB = true ∧ ∀ i < Rb.oldOut.length, (lowerAt Ra i).admit (envs i) = true := by
  simp only [LocalRecipe.admit, compose, List.all_append, List.all_map, List.all_flatMap,
    Bool.and_eq_true, List.all_eq_true, List.mem_range, Function.comp_apply]
  refine and_congr (forall₂_congr fun d _ => by rw [d.admit_subst upper])
    (forall_congr' fun i => forall₂_congr fun hi d => by rw [d.admit_subst (lower i hi)])

/-- The labels of a composite recipe count as the upper labels plus the labels of every lower
stage, on environments that agree with the substitutions. -/
theorem count_compose_labels (upper : ∀ s, (Rb.upperSubst s).read envC = s.read envB)
    (lower : ∀ i < Rb.oldOut.length, ∀ s, (lowerSubst Rb Ra i s).read envC = s.read (envs i))
    (j : ℕ) :
    ((Rb.compose Ra route).labels envC).count j = (Rb.labels envB).count j +
      ((List.range Rb.oldOut.length).map fun i =>
        ((lowerAt Ra i).labels (envs i)).count j).sum := by
  simp only [LocalRecipe.labels, compose, List.flatMap_append, List.count_append,
    List.flatMap_map, List.flatMap_assoc]
  congr 1
  · exact congrArg (fun l => l.count j)
      (congrArg (Rb.maps.flatMap ·) (funext fun d => d.labels_subst upper))
  · rw [List.count_flatMap]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    exact congrArg (fun l => l.count j) (congrArg ((lowerAt Ra i).maps.flatMap ·)
      (funext fun d => d.labels_subst (lower i hi)))

/-- The hidden width of a composite recipe is the upper width plus all lower widths. -/
theorem lowerOffset_eq_sum (Rb : LocalRecipe) (Ra : List LocalRecipe) (i : ℕ) :
    lowerOffset Rb Ra i = Rb.hidden + ∑ l : Fin i, (lowerAt Ra l).hidden := by
  rw [lowerOffset, List.sum_map_range]

end LocalRecipe

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
