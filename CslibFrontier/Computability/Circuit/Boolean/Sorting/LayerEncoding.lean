/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.Comparison.KeyEncoding
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Foundations.Data.Fin.Prod
public import CslibFrontier.Computability.Circuit.Boolean.SortingTrace
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Native generation of forward and inverse bitonic layers

The forward layer pairs records across the two halves and retains both polarities of every
comparison flag. The inverse layer uses those saved controls to switch new payloads.

## Main results

* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.comparator_uniform`: the code of one comparator
  is generated in polynomial time from the record width and the key wires.
* `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.layer_uniform` and
  `Cslib.Circuits.Boolean.bitonicSortTraceCircuit.unlayer_uniform`: the same for a forward and an
  inverse layer.

## References

* [Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.Circuits.Boolean.bitonicSortTraceCircuit

open Turing.MultiTapeTM ComputableInPolyTime compareSwapCircuit bitonicLayerCircuit

private theorem swap_val (r : ℕ) (j : Fin (r + r)) :
    (swapInput r j).val = if j.val < r then r + j.val else j.val-r := by
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j <;>
    simp [swapInput, -Fin.natAdd_eq_addNat]

/-- Generate one shared-control switch for two supplied records. -/
theorem switch_uniform {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (switch (r x)).code) enc encCode := by
  have hn : ComputableInPolyTime (fun x => 2 + (r x + r x)) enc encNat := by polytime
  let ei := Circuit.encWithFinUnary enc (fun x => r x + r x)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  unfold switch
  apply Circuit.computableInPolyTime_code_pi hn (by polytime)
  unfold selectBit
  apply computableInPolyTime_code_or_toCircuit (hn.comp hp)
  · apply computableInPolyTime_code_and_toCircuit (hn.comp hp)
    · exact computableInPolyTime_code_input_toCircuit (const 0)
    · apply computableInPolyTime_code_input_toCircuit
      simp only [Fin.val_natAdd, swap_val]
      polytime
  · exact computableInPolyTime_code_and_toCircuit (hn.comp hp)
      (computableInPolyTime_code_input_toCircuit (const 1))
      (computableInPolyTime_code_input_toCircuit (by polytime))

/-- Generate both saved controls and all switched record bits from the comparison flag. -/
private theorem record_uniform {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    {flag : (x : α) → Circuit signature (r x + r x) 1}
    (hr : ComputableInPolyTime r enc encUnary)
    (hf : ComputableInPolyTime (fun x => (flag x).code) enc encCode) :
    ComputableInPolyTime (fun x => (record (flag x)).code) enc encCode := by
  have hn : ComputableInPolyTime (fun x => r x + r x) enc encNat := by polytime
  unfold record
  apply Circuit.computableInPolyTime_code_comp hn
  · apply Circuit.computableInPolyTime_code_append (by polytime) _ (switch_uniform hr)
    apply Circuit.computableInPolyTime_code_wiring (const 2)
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  · exact Circuit.computableInPolyTime_code_append hn
      (Circuit.computableInPolyTime_code_comp hn (const flagPair.code) hf)
      (Circuit.computableInPolyTime_code_id (by polytime))

private theorem flip_val (r : ℕ) (i : Fin (2 + (r + r))) :
    ((Fin.addCases (motive := fun _ : Fin (2 + (r + r)) => Fin (2 + (r + r)))
      (Fin.castAdd (r + r) ∘ Fin.rev)
      (Fin.natAdd 2 ∘ swapInput r)) i : Fin (2 + (r + r))).val =
      if i.val < 2 then 1-i.val else if i.val-2 < r then 2 + (r + (i.val-2))
      else 2 + ((i.val-2)-r) := by
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i
  · fin_cases lo <;> rfl
  · have h : ¬ 2 + hi.val ≤ 1 := by omega
    by_cases he : hi.val < r <;> simp [swap_val, Function.comp_def, h, he]

/-- Generate the ascending or descending pair, including its paired control bits. -/
theorem pair_uniform {α : Type} {enc : α ↪ List Bool} {r : α → ℕ} (up : Bool)
    {flag : (x : α) → Circuit signature (r x + r x) 1}
    (hr : ComputableInPolyTime r enc encUnary)
    (hf : ComputableInPolyTime (fun x => (flag x).code) enc encCode) :
    ComputableInPolyTime (fun x => (pair (flag x) up).code) enc encCode := by
  cases up
  · unfold pair
    simp only [Bool.false_eq_true, ite_false]
    apply Circuit.computableInPolyTime_code_comp (by polytime) _ (record_uniform hr hf)
    apply Circuit.computableInPolyTime_code_wiring (by polytime)
    simp only [flip_val]
    polytime
  · exact record_uniform hr hf

/-- Generate one comparator of a traced layer from the record width and the key wires. -/
theorem comparator_uniform {α : Type} {enc : α ↪ List Bool} {r k : α → ℕ}
    {key : (x : α) → Fin (k x) → Fin (r x)} (up : Bool)
    (hr : ComputableInPolyTime r enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x) => (key q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun x => (comparator (key x) up).code) enc encCode := by
  let ekey := Circuit.encWithFinUnary enc k
  have hp : ComputableInPolyTime (fun q : Σ x, Fin (k x) => q.1) ekey enc :=
    Circuit.computableInPolyTime_withFinUnary_fst id'
  exact pair_uniform up hr <| lexLt_uniform (l := fun x => Fin.natAdd (r x) ∘ key x)
    (r := fun x => Fin.castAdd (r x) ∘ key x) (by polytime) hk
      (by simp only [Function.comp_apply, Fin.val_natAdd]; polytime) hkey

/-- The flat input index for each position of an adjacent pair of records. -/
theorem gather_val (n r : ℕ) (i : Fin (n * (r + r))) :
    (gather n r i).val = if i.val%(r + r) < r then i.val%(r + r) + r*(i.val/(r + r))
      else (i.val%(r + r)-r) + r*(n+i.val/(r + r)) := by
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hd := finProdFinEquiv_val_div (j, b)
  have hm := finProdFinEquiv_val_mod (j, b)
  rw [hd,hm]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) b <;>
    simp [gather, pairInput, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

/-- Generate all physical references that gather corresponding records from the two halves. -/
private theorem gather_uniform {α : Type} {enc : α ↪ List Bool} {n r : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (Circuit.wiring signature (gather (n x) (r x))).code)
      enc encCode := by
  apply Circuit.computableInPolyTime_code_wiring (by polytime)
  simp only [gather_val]
  polytime

/-- Wire index for a control or payload bit in the forward layer. -/
theorem scatterTrace_val (n r : ℕ) (i : Fin (n * 2 + (n + n) * r)) :
    (layerScatter n r i).val =
      if i.val < n * 2 then i.val % 2 + (2 + (r + r)) * (i.val / 2)
      else
        let j := (i.val - n * 2) / r
        let b := (i.val - n * 2) % r
        if j < n then 2 + b + (2 + (r + r)) * j
        else 2 + (r + b) + (2 + (r + r)) * (j - n) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [layerScatter, finProdFinEquiv_apply_val, j.isLt, -Fin.natAdd_eq_addNat]
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [layerScatter, Fin.addCases_right, Fin.val_natAdd,
      Nat.not_lt_of_ge (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left,
      finProdFinEquiv_val_div, finProdFinEquiv_val_mod, Equiv.symm_apply_apply]
    refine Fin.addCases (fun lo => ?_) (fun hi => ?_) a <;>
      simp [finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

/-- Generate the existing traced layer code from unary block dimensions and the key wires. -/
theorem layer_uniform {α : Type} {enc : α ↪ List Bool} {n r k : α → ℕ}
    {key : (x : α) → Fin (k x) → Fin (r x)} (up : Bool)
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hkey : ComputableInPolyTime (fun q : Σ x, Fin (k x) => (key q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun x => (layer (key x) (n x) up).code) enc encCode := by
  have hi : ComputableInPolyTime (fun x => (n x + n x) * r x) enc encNat := by polytime
  unfold layer
  apply Circuit.computableInPolyTime_code_comp hi
  · apply Circuit.computableInPolyTime_code_wiring (by polytime)
    simp only [scatterTrace_val]
    polytime
  · exact Circuit.computableInPolyTime_code_comp hi
      (Circuit.computableInPolyTime_code_replicate (by polytime) hn
        (comparator_uniform up hr hk hkey)) (gather_uniform hn hr)

/-- Payload wire index in the inverse permutation. -/
theorem scatter_val (n r : ℕ) (i : Fin ((n + n) * r)) :
    (scatter n r i).val =
      if i.val / r < n then i.val % r + (r + r) * (i.val / r)
      else r + i.val % r + (r + r) * (i.val / r - n) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hd := finProdFinEquiv_val_div (j, b)
  have hm := finProdFinEquiv_val_mod (j, b)
  rw [hd, hm]
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) j <;>
    simp [scatter, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]

/-- Input index for a switch control or one of its two payloads. -/
theorem gatherTrace_val (n r : ℕ) (i : Fin (n * (2 + (r + r)))) :
    (unlayerGather n r i).val =
      let j := i.val / (2 + (r + r))
      let b := i.val % (2 + (r + r))
      if b < 2 then b + 2 * j
      else if b - 2 < r then n * 2 + (b - 2 + r * j)
      else n * 2 + (b - 2 - r + r * (n + j)) := by
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [unlayerGather, Equiv.symm_apply_apply, finProdFinEquiv_val_div,
    finProdFinEquiv_val_mod]
  refine Fin.addCases (fun lo => ?_) (Fin.addCases (fun l => ?_) (fun h => ?_)) b
  · simp [finProdFinEquiv_apply_val, lo.isLt, -Fin.natAdd_eq_addNat]
  · simp [finProdFinEquiv_apply_val, l.isLt, -Fin.natAdd_eq_addNat]; omega
  · simp [finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]; omega

/-- Generate the existing reverse comparison layer with its saved controls as inputs. -/
theorem unlayer_uniform {α : Type} {enc : α ↪ List Bool} {n r : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => (unlayer (n x) (r x)).code) enc encCode := by
  have hi : ComputableInPolyTime (fun x => n x * 2 + (n x + n x) * r x) enc encNat := by
    polytime
  unfold unlayer
  apply Circuit.computableInPolyTime_code_comp hi
  · apply Circuit.computableInPolyTime_code_wiring (by polytime)
    simp only [scatter_val]
    polytime
  · apply Circuit.computableInPolyTime_code_comp hi
      (Circuit.computableInPolyTime_code_replicate (by polytime) hn (switch_uniform hr))
    apply Circuit.computableInPolyTime_code_wiring (by polytime)
    simp only [gatherTrace_val]
    polytime

end Cslib.Circuits.Boolean.bitonicSortTraceCircuit
