/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SortingTrace
public import CslibFrontier.Computability.Circuit.Boolean.WireExpr
import CslibFrontier.Computability.Circuit.Boolean.Sorting.LayerEncoding
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Arithmetic wire expressions for a bitonic layer

The forward layer gathers corresponding records, compares them, and separates the
control pairs from the payloads. Reversing the layer gathers controls and payloads
back to the switches and scatters their outputs. Each wiring can be represented by
a fixed number of digit splits and affine maps, independently of the number of records.

## Main definitions

* `DagSort.gatherExpr` and `DagSort.layerScatterExpr` describe the forward layer.
* `DagSort.unlayerGatherExpr` and `DagSort.scatterExpr` describe the inverse layer.

## Main results

* `eval_gatherExpr`, `eval_layerScatterExpr`, `eval_unlayerGatherExpr` and `eval_scatterExpr`
  identify the output of each expression with the corresponding typed wire index.
* `eval_gatherExpr_one`: with a single comparator pair the gather wiring is the identity.
* The nondegeneracy lemmas allow `WireExpr.length_preimages_le` to bound the
  number of possible sources at a given index.
* `injOn_eval_gatherExpr` and `injOn_eval_layerScatterExpr`: the forward layer sends distinct
  outputs to distinct wires, so `WireExpr.length_preimages_le_one` gives each wire at most one
  source.
* `injOn_eval_unlayerGatherExpr` and `injOn_eval_scatterExpr`: so does the inverse layer.
-/

public section

namespace Cslib.Circuits.Boolean.DagSort

open bitonicSortTraceCircuit WireExpr

/-- `layerScatter n r`: control pairs, then the two halves of the compared records. -/
@[expose] def layerScatterExpr (n r : ℕ) : WireExpr :=
  cond 0 (n * 2) (digits 2 (affine (2 + (r + r)) 0) idE)
    (digits r (cond 0 n (affine (2 + (r + r)) 2) (affine (2 + (r + r)) (2 + r))) idE)

/-- `unlayerGather n r`: each switch reads its control pair and its two records. -/
@[expose] def unlayerGatherExpr (n r : ℕ) : WireExpr :=
  cond (2 + (r + r)) 2 (digits (2 + (r + r)) (affine 2 0) idE)
    (cond (2 + (r + r)) r (digits (2 + (r + r)) (affine r (n * 2)) idE)
      (digits (2 + (r + r)) (affine r (n * 2 + n * r)) idE))

/-- `bitonicLayerCircuit.gather n r`: corresponding records of both halves, side by side. -/
@[expose] def gatherExpr (n r : ℕ) : WireExpr :=
  cond (r + r) r (digits (r + r) (affine r 0) idE) (digits (r + r) (affine r (n * r)) idE)

/-- `bitonicLayerCircuit.scatter n r`: compared pairs back into the two halves. -/
@[expose] def scatterExpr (n r : ℕ) : WireExpr :=
  digits r (cond 0 n (affine (r + r) 0) (affine (r + r) r)) idE

theorem eval_gatherExpr (n r : ℕ) (i : Fin (n * (r + r))) :
    (gatherExpr n r).eval i = (bitonicLayerCircuit.gather n r i).val := by
  rw [gather_val]
  obtain ⟨⟨q, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [finProdFinEquiv_val_mod, finProdFinEquiv_val_div]
  simp only [finProdFinEquiv_apply_val, gatherExpr]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) b
  · rw [Fin.val_castAdd, eval_cond_of_lt s.isLt, eval_digits_add_mul (by omega)]
    simp [s.isLt, Nat.add_comm]
  · rw [Fin.val_natAdd, eval_cond_add (by omega), eval_digits_add_mul (by omega)]
    simp [Nat.mul_add, Nat.mul_comm, Nat.add_comm]

/-- With a single comparator pair the gather wiring is the identity on its `r + r` outputs. -/
theorem eval_gatherExpr_one {r u : ℕ} (hu : u < r + r) : (gatherExpr 1 r).eval u = u := by
  have h := eval_gatherExpr 1 r ⟨u, by omega⟩
  rw [gather_val] at h
  simp only [Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu] at h
  rw [h]
  split_ifs <;> omega

theorem eval_scatterExpr (n r : ℕ) (i : Fin ((n + n) * r)) :
    (scatterExpr n r).eval i = (bitonicLayerCircuit.scatter n r i).val := by
  rw [scatter_val]
  simp only [scatterExpr, WireExpr.eval, Nat.mod_zero, one_mul, add_zero]
  split <;> omega

theorem eval_layerScatterExpr (n r : ℕ) (i : Fin (n * 2 + (n + n) * r)) :
    (layerScatterExpr n r).eval i = (layerScatter n r i).val := by
  rw [scatterTrace_val]
  simp only [layerScatterExpr, WireExpr.eval, Nat.mod_zero, one_mul, add_zero]
  split_ifs <;> omega

theorem eval_unlayerGatherExpr (n r : ℕ) (i : Fin (n * (2 + (r + r)))) :
    (unlayerGatherExpr n r).eval i = (unlayerGather n r i).val := by
  rw [gatherTrace_val]
  obtain ⟨⟨q, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [finProdFinEquiv_val_mod, finProdFinEquiv_val_div]
  simp only [finProdFinEquiv_apply_val, unlayerGatherExpr]
  refine Fin.addCases (fun bit => ?_) (fun b => ?_) b
  · rw [Fin.val_castAdd, eval_cond_of_lt bit.isLt, eval_digits_add_mul (by omega)]
    simp [bit.isLt, Nat.add_comm]
  rw [Fin.val_natAdd, eval_cond_add (by omega)]
  refine Fin.addCases (fun s => ?_) (fun s => ?_) b
  · rw [Fin.val_castAdd, eval_cond_of_lt s.isLt, eval_digits_add_mul (by omega)]
    simp [s.isLt, Nat.add_assoc, Nat.add_comm]
  · rw [Fin.val_natAdd, eval_cond_add (by omega), eval_digits_add_mul (by omega)]
    simp only [WireExpr.eval_affine, one_mul, Nat.mul_add, Nat.mul_comm r n]
    split_ifs <;> omega

theorem nondeg_layerScatterExpr (n r : ℕ) : (layerScatterExpr n r).Nondeg := by
  simp [layerScatterExpr, Nondeg]

theorem nondeg_unlayerGatherExpr {n r : ℕ} (hr : 0 < r) : (unlayerGatherExpr n r).Nondeg := by
  simp [unlayerGatherExpr, Nondeg]
  omega

theorem nondeg_gatherExpr (n r : ℕ) : (gatherExpr n r).Nondeg := by
  simp [gatherExpr, Nondeg]
  omega

theorem nondeg_scatterExpr (n r : ℕ) : (scatterExpr n r).Nondeg := by
  simp only [scatterExpr, Nondeg]
  omega

/-! ### Injectivity on the declared outputs -/

private theorem scatter_gather (n r : ℕ) :
    Function.LeftInverse (bitonicLayerCircuit.scatter n r) (bitonicLayerCircuit.gather n r) := by
  intro i
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
    simp only [bitonicLayerCircuit.gather, bitonicLayerCircuit.pairInput,
      bitonicLayerCircuit.scatter, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]

private theorem layerScatter_unlayerGather (n r : ℕ) :
    Function.LeftInverse (layerScatter n r) (unlayerGather n r) := by
  intro i
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  refine Fin.addCases (fun b => ?_) (fun b => Fin.addCases (fun b => ?_) (fun b => ?_) b) b <;>
    simp only [layerScatter, unlayerGather, Equiv.symm_apply_apply, Fin.addCases_left,
      Fin.addCases_right]

/-- Gathering sends distinct outputs to distinct wires, since scattering undoes it. -/
theorem injOn_eval_gatherExpr (n r : ℕ) :
    Set.InjOn (gatherExpr n r).eval (Set.Iio (n * (r + r))) :=
  injOn_eval_of_wiring (eval_gatherExpr n r) (scatter_gather n r).injective

/-- Scattering the controls and the compared records sends distinct outputs to distinct wires,
since it undoes `unlayerGather` between two sets of the same size. -/
theorem injOn_eval_layerScatterExpr (n r : ℕ) :
    Set.InjOn (layerScatterExpr n r).eval (Set.Iio (n * 2 + (n + n) * r)) :=
  injOn_eval_of_wiring (eval_layerScatterExpr n r)
    ((Finite.injective_iff_surjective_of_equiv (finCongr (by ring))).2
      (layerScatter_unlayerGather n r).surjective)

/-- Gathering the controls and records of each switch sends distinct outputs to distinct wires,
since scattering the controls and the compared records undoes it. -/
theorem injOn_eval_unlayerGatherExpr (n r : ℕ) :
    Set.InjOn (unlayerGatherExpr n r).eval (Set.Iio (n * (2 + (r + r)))) :=
  injOn_eval_of_wiring (eval_unlayerGatherExpr n r) (layerScatter_unlayerGather n r).injective

/-- Scattering the compared records sends distinct outputs to distinct wires, since it undoes
`bitonicLayerCircuit.gather` between two sets of the same size. -/
theorem injOn_eval_scatterExpr (n r : ℕ) :
    Set.InjOn (scatterExpr n r).eval (Set.Iio ((n + n) * r)) :=
  injOn_eval_of_wiring (eval_scatterExpr n r)
    ((Finite.injective_iff_surjective_of_equiv (finCongr (by ring))).2
      (scatter_gather n r).surjective)

end Cslib.Circuits.Boolean.DagSort
