/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeSourcePolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Tactic.PolyTime

/-!
# Selector maps in polynomial time

Map dimensions, widths and output labels are unary. Selector fields stay binary so that a
large or invalid index never needs a unary expansion. The interpreter checks admission,
slices the selected payloads and looks up the resulting keys in the label table.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

section Primitives

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Read a computed unary row at each of a computed list of binary indices. -/
private theorem map_getD_binary {row : γ → List ℕ} {sels : γ → List ℕ}
    (hrow : ComputableInPolyTime row encIn (encList encUnary))
    (hsels : ComputableInPolyTime sels encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (sels x).map ((row x).getD · 0)) encIn
      (encList encUnary) :=
  mapWithInput hsels (listGetD_binary 0 (hrow.comp (fst encIn encNat)) (snd encIn encNat))

end Primitives

/-- Encoding of a selector map: its four numbers in unary, then its supply fields, width rows,
checks, demand chunks and table rows as framed lists, every entry in unary. -/
enc_structure eSelectorMap : SelectorMap where
  copies : encUnary, headerBits : encUnary, selectors : encUnary, anchor : encUnary,
  supply : (encList (encList eSrc)), widths : (encList (encList encUnary)),
  checks : (encList (encProd (encList encUnary) encUnary)), demand : (encList (encList eSrc)),
  table : (encList (encList encUnary))

namespace SelectorMap

variable {γ : Type} {encIn : γ ↪ List Bool} {d : γ → SelectorMap} {env : γ → Env}

/-- The supply fields of a computed map, as raw words. -/
@[fun_prop]
private theorem supplyBits_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).supplyBits (env x)) encIn (encList encBits) := by
  polytime [supplyBits]

/-- The header length of a computed map, in unary. -/
@[fun_prop]
private theorem headerLength_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap) :
    ComputableInPolyTime (fun x => (d x).headerLength) encIn encUnary := by
  polytime [headerLength]

/-- The anchor header of a computed map. -/
@[fun_prop]
private theorem anchorHeader_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).anchorHeader (env x)) encIn encBits := by
  polytime [anchorHeader]

/-- The selector numbers of a computed map, in binary. -/
@[fun_prop]
private theorem selectorNumbers_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).selectorNumbers (env x)) encIn (encList encNat) := by
  polytime [selectorNumbers]

/-- The admission check of a computed map. -/
@[fun_prop]
theorem admit_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).admit (env x)) encIn encBool := by
  unfold admit
  have hsel := selectorNumbers_polyTime hd henv
  have hhead : ComputableInPolyTime (fun x => (d x).supplyBits (env x)
      |>.all fun bits => bits.take (d x).headerLength == (d x).anchorHeader (env x))
      encIn encBool := by polytime
  have hlt : ComputableInPolyTime (fun x => (d x).selectorNumbers (env x)
      |>.all (· < (d x).selectors)) encIn encBool :=
    allWithInput hsel (binary_lt' (snd encIn encNat) (unary_to_binary.comp (by polytime)))
  have hcheck : ComputableInPolyTime (fun x => (d x).checks.all fun check =>
      (((d x).selectorNumbers (env x)).map (check.1.getD · 0)).sum == check.2)
      encIn encBool :=
    allWithInput (by fun_prop) (unary_beq (unary_sum.comp
      (map_getD_binary (by fun_prop) (hsel.comp (fst encIn _)))) (by fun_prop))
  exact bool_and' (bool_and' hhead hlt) hcheck

/-- The payload slice of a computed copy on a computed incident field. -/
@[fun_prop]
private theorem slice_polyTime {e i : γ → ℕ} (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv)
    (he : ComputableInPolyTime e encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (d x).slice (env x) (e x) (i x)) encIn encBits := by
  unfold slice
  have hsel := selectorNumbers_polyTime hd henv
  have hrow : ComputableInPolyTime (fun x => (d x).widths.getD (e x) []) encIn
      (encList encUnary) := by fun_prop
  have hoffset := unary_sum.comp (map_getD_binary hrow (listTakeWithInput hsel hi))
  have hwidth := listGetD_binary (encA := encUnary) (encL := encList encUnary) 0 hrow
    (listGetDWithInput hsel hi 0)
  have bits := listGetDWithInput (supplyBits_polyTime hd henv) he []
  exact bitsTakeWithInput (bitsDropWithInput bits (unary_add' (headerLength_polyTime hd) hoffset))
    hwidth

/-- The key of a computed copy. -/
@[fun_prop]
private theorem key_polyTime {i : γ → ℕ} (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (d x).key (env x) (i x)) encIn encBits := by
  unfold key
  have hslices : ComputableInPolyTime (fun x => (List.range (d x).supply.length).flatMap
      fun e => (d x).slice (env x) e (i x)) encIn encBits :=
    flatMapToBitsWithInput (by fun_prop) (by polytime)
  polytime

/-- The labels of a computed map, in unary. -/
@[fun_prop]
theorem labels_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).labels (env x)) encIn (encList encUnary) := by
  unfold labels
  refine mapWithInput (by fun_prop) ?_
  exact listGetD_binary (encA := encUnary) (encL := encList encUnary) 0
    (listGetD_binary (encA := encList encUnary) (encL := encList (encList encUnary))
      [] (by fun_prop) (by polytime)) (by polytime)

end SelectorMap

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
