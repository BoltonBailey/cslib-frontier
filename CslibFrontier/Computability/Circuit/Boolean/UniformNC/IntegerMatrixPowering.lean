/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Circuit.Boolean.DepthTime
import CslibFrontier.Computability.Circuit.Boolean.Modular.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.IntervalCases

/-!
# Uniform De Morgan circuits for exact integer matrix powering

Given `n` input wires, `V ≥ 1` vertices, a horizon `T ≥ 1`, and a depth-1 input-reading
specification `baseBitGate u v b` (`b ∈ {0, 1}`) encoding a `V × V` integer matrix
`A(x)[u, v] ∈ {0, 1, 2}` whose row sums are at most `2`, this module constructs a fan-in-2
De Morgan circuit `Cslib.Circuits.Boolean.IntMatPow.matPowCircuit` deciding whether the filtered
row sum `∑_{v : acceptRow v} (A(x)^T)[start, v]` is at least `2 ^ (T - 1)`.

Since every row sum of `A(x)^t` is at most `2 ^ t`, working in exact unsigned `W`-bit binary
arithmetic with `W = T + 1` avoids all modular overflow (`2 ^ T < 2 ^ W`), eliminating rational
division, prime moduli, and Chinese remaindering
[Borodin, Cook and Pippenger][BorodinCookPippenger1983],
[Chandra, Stockmeyer and Vishkin][ChandraStockmeyerVishkin1984],
[Ladner and Fischer][LadnerFischer1980].

The circuit is built compositionally from `Cslib.Circuits.Boolean.Modular.matMul`,
`Cslib.Circuits.Boolean.Modular.sumWords`, and `Cslib.Circuits.Circuit.stepChain`, with
logspace uniformity certified via `Circuit.LinearSpaceCode`.

## Main definitions

* `Cslib.Circuits.Boolean.IntMatPow.BaseBitGateWf`: well-formedness for depth-1 two-bit matrix
  entry specifications.
* `Cslib.Circuits.Boolean.IntMatPow.totalGates`, `gateCode`, `outWire`, `matPowCircuit`: closed-form
  gate count, gate lookup, output wire, and `Circuit signature n 1`.

## Main results

* `Cslib.Circuits.Boolean.IntMatPow.code_matPowCircuit`, `size_matPowCircuit`: exact code and gate
  count.
* `Cslib.Circuits.Boolean.IntMatPow.totalGates_le`: polynomial gate-count upper bound
  `totalGates V T ≤ 200 * V ^ 3 * (T + 1) ^ 3`.
* `Cslib.Circuits.Boolean.IntMatPow.depth_matPowCircuit_le`:
  depth `≤ (Nat.size T + 1) * (12 * Nat.size (V * (T + 1)) + 2 * Nat.size (T + 1) + 8) + 2`.
* `Cslib.Circuits.Boolean.IntMatPow.eval_matPowCircuit_eq_true_iff`: exact equivalence with
  `2 ^ (T - 1) ≤ ∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0`.
* `Cslib.Circuits.Boolean.IntMatPow.totalGates_inSpace`, `outWire_inSpace`, `gateCode_inSpace`:
  linear-workspace certificates for `L`-uniformity via
  `MatrixSquaring.computableInLogSpace_encCircuit`.

## References

* [A. Borodin, S. Cook, N. Pippenger, *Parallel Computation for Well-Endowed Rings and
  Space-Bounded Probabilistic Machines*][BorodinCookPippenger1983]
* [A. K. Chandra, L. Stockmeyer, U. Vishkin, *Constant depth reducibility*]
  [ChandraStockmeyerVishkin1984]
* [R. E. Ladner, M. J. Fischer, *Parallel Prefix Computation*][LadnerFischer1980]
-/

public section

namespace Cslib.Circuits.Boolean.IntMatPow

open Cslib.Circuits Cslib.Circuits.Circuit Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.MatrixSquaring
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- Well-formedness hypothesis for a depth-1 two-bit base matrix gate specification on `n` inputs
and `V` vertices (`b ∈ {0, 1}`). -/
@[expose] def BaseBitGateWf (n V : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ) : Prop :=
  ∀ u < V, ∀ v < V, ∀ b < 2,
    (baseBitGate u v b).2.length = signature.Arity (baseBitGate u v b).1 ∧
      ∀ w ∈ (baseBitGate u v b).2, w < n

/-! ### Typed powering core and linear-space certificates -/

private theorem powInitSel_mul_lt {V u v b : ℕ} (hu : u < V) (hv : v < V) (hb : b < 2) :
    (u * V + v) * 2 + b < 2 * V * V := by
  have h1 : u * V + v < V * V := by
    rw [Nat.mul_comm u V]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hu hv
  have h2 : (u * V + v) * 2 + b < V * V * 2 := by
    rw [Nat.mul_comm (u * V + v) 2]
    exact Nat.mul_add_lt_mul_of_lt_of_lt h1 hb
  have h3 : V * V * 2 = 2 * V * V := by ring
  omega

private def powInitSel (V W : ℕ) :
    Fin (2 + (V * V * W + V * V * W)) → Fin (2 + 2 * V * V) :=
  Fin.addCases (fun b => Fin.castAdd (2 * V * V) b)
    (Fin.addCases
      (fun idx => Fin.castAdd (2 * V * V) (Modular.idMatSel V W idx))
      (fun idx =>
        let uvl := finProdFinEquiv.symm idx
        let uv := finProdFinEquiv.symm uvl.1
        if hl : uvl.2.val < 2 then
          Fin.natAdd 2 ⟨(uv.1.val * V + uv.2.val) * 2 + uvl.2.val,
            powInitSel_mul_lt uv.1.isLt uv.2.isLt hl⟩
        else Fin.castAdd (2 * V * V) (0 : Fin 2)))

private def powChain (V T : ℕ) :
    Circuit signature (2 + 2 * V * V) (2 + (V * V * (T + 1) + V * V * (T + 1))) :=
  (Circuit.stepChain
      (Modular.binPowStep V (T + 1) (V * V * (T + 1)) (Modular.matMul V (T + 1)) T)
      (Nat.size T)).comp
    (Circuit.wiring signature (powInitSel V (T + 1)))

private def rowSelectSel (V T start : ℕ) (acceptRow : ℕ → Bool) :
    Fin (V * (T + 1)) → Fin (2 + (V * V * (T + 1) + V * V * (T + 1))) := fun idx =>
  let jl := finProdFinEquiv.symm idx
  if h : start < V ∧ acceptRow jl.1.val then
    Fin.natAdd 2 (Fin.castAdd (V * V * (T + 1))
      (finProdFinEquiv (finProdFinEquiv (⟨start, h.1⟩, jl.1), jl.2)))
  else Fin.castAdd (V * V * (T + 1) + V * V * (T + 1)) (0 : Fin 2)

private def matPowCore (V T start : ℕ) (acceptRow : ℕ → Bool) :
    Circuit signature (2 + 2 * V * V) 1 :=
  (Circuit.oneGate Op.or ![⟨T - 1, by omega⟩, ⟨T, by omega⟩]).comp
    (((Modular.sumWords V (T + 1)).comp
        (Circuit.wiring signature (rowSelectSel V T start acceptRow))).comp
      (powChain V T))

private theorem size_powChain (V T : ℕ) :
    (powChain V T).size = Nat.size T * (2 + 2 * (Modular.matMul V (T + 1)).size) := by
  rw [powChain, size_comp, size_wiring, Nat.zero_add,
    size_stepChain _ (fun s _ => Modular.size_binPowStep ..)]; ring

private theorem size_matPowCore (V T start : ℕ) (acceptRow : ℕ → Bool) :
    (matPowCore V T start acceptRow).size =
      (powChain V T).size + (Modular.sumWords V (T + 1)).size + 1 := by
  simp only [matPowCore, size_comp, size_oneGate, size_wiring]
  omega

/-- Total number of De Morgan gates in the integer matrix-powering circuit for `V` vertices and
horizon `T` (word width `T + 1`). -/
def totalGates (V T : ℕ) : ℕ :=
  2 + 2 * V * V + (powChain V T).size + (Modular.sumWords V (T + 1)).size + 1

/-- Output wire number of the integer matrix-powering circuit on `n` inputs. -/
def outWire (n V T : ℕ) : ℕ :=
  n + (totalGates V T - 1)

private def baseLayerGates (V : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ) :
    List (Op × List ℕ) :=
  (List.range (2 + 2 * V * V)).map fun i =>
    if i = 0 then (Op.const false, [])
    else if i = 1 then (Op.const true, [])
    else baseBitGate ((i - 2) / 2 / V) ((i - 2) / 2 % V) ((i - 2) % 2)

private theorem isCodeFrom_baseLayerGates {n V : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hbase : BaseBitGateWf n V baseBitGate) :
    Program.IsCodeFrom signature n 0 (baseLayerGates V baseBitGate) := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  simp only [baseLayerGates, List.length_map, List.length_range] at hi
  simp only [baseLayerGates, List.getElem_map, List.getElem_range]
  split_ifs with h0 h1
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun _ h => by cases h⟩
  · have hV : 0 < V := Nat.pos_of_ne_zero fun hv => by simp [hv] at hi; omega
    have h2 : 2 * V * V = V * V * 2 := by ring
    have hrem : (i - 2) / 2 < V * V := (Nat.div_lt_iff_lt_mul two_pos).mpr (by omega)
    exact hbase _ ((Nat.div_lt_iff_lt_mul hV).mpr hrem) _ (Nat.mod_lt _ hV) _ (Nat.mod_lt _ two_pos)
      |>.imp id (fun h w hw => (h w hw).trans_le (Nat.le_add_right n i))

private def baseLayerCircuit (n V : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (hbase : BaseBitGateWf n V baseBitGate) : Circuit signature n (2 + 2 * V * V) :=
  (Circuit.ofCode n (2 + 2 * V * V)
    (baseLayerGates V baseBitGate, List.ofFn fun i : Fin (2 + 2 * V * V) => n + i.val)).get <| by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_baseLayerGates hbase, by simp, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    simp [baseLayerGates]

private theorem code_baseLayerCircuit {n V : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hbase : BaseBitGateWf n V baseBitGate) :
    (baseLayerCircuit n V baseBitGate hbase).code =
      (baseLayerGates V baseBitGate, List.ofFn fun i : Fin (2 + 2 * V * V) => n + i.val) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- Closed-form gate lookup for `matPowCircuit` at gate index `i`. -/
def gateCode (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start i : ℕ) : Op × List ℕ :=
  if i = 0 then (Op.const false, [])
  else if i = 1 then (Op.const true, [])
  else if i < 2 + 2 * V * V then
    baseBitGate ((i - 2) / 2 / V) ((i - 2) / 2 % V) ((i - 2) % 2)
  else
    let g := (matPowCore V T start acceptRow).code.1.getD (i - (2 + 2 * V * V)) (Op.const false, [])
    (g.1, g.2.map (n + ·))

/-- **The integer matrix-powering De Morgan circuit** on `n` inputs, `V` vertices (`start < V`),
and horizon `T`. -/
def matPowCircuit (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (_hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) : Circuit signature n 1 :=
  (matPowCore V T start acceptRow).comp (baseLayerCircuit n V baseBitGate hbase)

/-- Exact serialized code of `matPowCircuit`. -/
theorem code_matPowCircuit (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).code =
      ((List.range (totalGates V T)).map (gateCode n V T baseBitGate acceptRow start),
        [outWire n V T]) := by
  have hcw (w : ℕ) : compCodeWire n (baseLayerCircuit n V baseBitGate hbase).code w = n + w := by
    rw [code_baseLayerCircuit]
    simp only [compCodeWire, List.length_ofFn, baseLayerGates, List.length_map, List.length_range,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hw : w < 2 + 2 * V * V
    · simp only [hw, ↓reduceIte, ↓reduceDIte, Option.getD_some]
    · simp only [hw, ↓reduceIte]
      omega
  have hout_core : (matPowCore V T start acceptRow).code.2 =
      [2 + 2 * V * V + (powChain V T).size + (Modular.sumWords V (T + 1)).size] := by
    have h : ∀ {a b : ℕ} (c : Circuit signature a b) (op : Op)
        (args : Fin (signature.Arity op) → Fin b),
        ((Circuit.oneGate op args).comp c).code.2 = [a + c.size] := by
      intro a b c op args
      have hlen : c.code.2.length = b := by simp [Circuit.code]
      simp only [code_comp, compCode, code_oneGate, List.map_singleton, compCodeWire, hlen,
        lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.add_zero]
      rw [Circuit.length_code_fst]
    rw [matPowCore, h, size_comp, size_comp, size_wiring]
    congr 1
    omega
  rw [matPowCircuit, code_comp, compCode, code_baseLayerCircuit]
  have hfst : baseLayerGates V baseBitGate ++
      (matPowCore V T start acceptRow).code.1.map
        (fun g => (g.1, g.2.map (compCodeWire n (baseLayerCircuit n V baseBitGate hbase).code))) =
      (List.range (totalGates V T)).map (gateCode n V T baseBitGate acceptRow start) := by
    have hmap : (matPowCore V T start acceptRow).code.1.map
        (fun g => (g.1, g.2.map (compCodeWire n (baseLayerCircuit n V baseBitGate hbase).code))) =
        (matPowCore V T start acceptRow).code.1.map (fun g => (g.1, g.2.map (n + ·))) :=
      List.map_congr_left fun g _ => Prod.ext rfl (List.map_congr_left fun w _ => hcw w)
    rw [hmap]
    have hlen_l : (baseLayerGates V baseBitGate).length = 2 + 2 * V * V := by simp [baseLayerGates]
    have hlen_r : (matPowCore V T start acceptRow).code.1.length =
        (powChain V T).size + (Modular.sumWords V (T + 1)).size + 1 := by
      rw [Circuit.length_code_fst, size_matPowCore]
    have hlen_tot : (baseLayerGates V baseBitGate ++
        (matPowCore V T start acceptRow).code.1.map (fun g => (g.1, g.2.map (n + ·)))).length =
        ((List.range (totalGates V T)).map (gateCode n V T baseBitGate acceptRow start)).length :=
      by
      simp only [List.length_append, List.length_map, List.length_range, hlen_l, hlen_r,
        totalGates]
      omega
    refine List.ext_getElem hlen_tot fun i hi _ => ?_
    simp only [List.length_append, List.length_map, hlen_l, hlen_r] at hi
    rw [List.getElem_map, List.getElem_range]
    by_cases hlt : i < 2 + 2 * V * V
    · rw [List.getElem_append_left (by omega)]
      simp only [baseLayerGates, List.getElem_map, List.getElem_range, gateCode]
      split_ifs <;> rfl
    · have hle : (baseLayerGates V baseBitGate).length ≤ i := by omega
      have hk_lt : i - (2 + 2 * V * V) < (matPowCore V T start acceptRow).code.1.length := by
        rw [hlen_r]
        omega
      rw [List.getElem_append_right hle]
      simp only [hlen_l, List.getElem_map, gateCode, show i ≠ 0 by omega, show i ≠ 1 by omega, hlt,
        ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
  refine Prod.ext (by simpa [code_baseLayerCircuit] using hfst) ?_
  rw [hout_core, List.map_singleton]
  have := hcw (2 + 2 * V * V + (powChain V T).size + (Modular.sumWords V (T + 1)).size)
  rw [code_baseLayerCircuit] at this
  simp only [this, outWire, totalGates, Nat.add_sub_cancel]

/-- Exact gate count of `matPowCircuit`. -/
theorem size_matPowCircuit (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).size = totalGates V T := by
  rw [← Circuit.length_code_fst, code_matPowCircuit, List.length_map, List.length_range]

/-! ### Depth, size, and exact evaluation semantics -/

private theorem depth_baseLayerCircuit_le {n V : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hbase : BaseBitGateWf n V baseBitGate) :
    (baseLayerCircuit n V baseBitGate hbase).depth ≤ 1 := by
  rw [← depthCode_code, code_baseLayerCircuit, depthCode]
  have hwf : Program.IsCodeFrom signature (List.replicate n 0).length 0
      (baseLayerGates V baseBitGate) := by
    simpa only [List.length_replicate] using isCodeFrom_baseLayerGates hbase
  have hstep_le : ∀ w ∈ List.ofFn (fun i : Fin (2 + 2 * V * V) => n + i.val),
      (wireDepthsCode n (baseLayerGates V baseBitGate)).getD w 0 ≤ 1 := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    change (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      (baseLayerGates V baseBitGate)).getD (n + i.val) 0 ≤ 1
    by_cases h01 : i.val < 2
    · have hget_gate : (baseLayerGates V baseBitGate)[i.val]? =
          some (Op.const (decide (i.val = 1)), []) := by
        rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
        · simp [baseLayerGates, h0]
        · have hlt1 : 1 < 2 + 2 * V * V :=
            Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _)
          simp [baseLayerGates, h1, hlt1]
      have hget := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
        hwf hget_gate
      rw [List.length_replicate] at hget
      rw [hget]
      simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
      exact Nat.add_le_add_right (Finset.sup_le fun a _ => Fin.elim0 a) 1
    · have hget := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
        hwf (show (baseLayerGates V baseBitGate)[i.val]? =
          some (baseBitGate ((i.val - 2) / 2 / V) ((i.val - 2) / 2 % V) ((i.val - 2) % 2)) by
            simp [baseLayerGates, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega])
      rw [List.length_replicate] at hget
      rw [hget]
      simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
      refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
      rcases ha : (baseBitGate ((i.val - 2) / 2 / V) ((i.val - 2) / 2 % V)
          ((i.val - 2) % 2)).2[a.val]? with _ | u
      · exact le_rfl
      · have hV : 0 < V := Nat.pos_of_ne_zero fun hv => by
          have := i.isLt
          simp [hv] at this
          omega
        have h2 : 2 * V * V = V * V * 2 := by ring
        have hrem : (i.val - 2) / 2 < V * V :=
          (Nat.div_lt_iff_lt_mul two_pos).mpr (by have := i.isLt; omega)
        have hlt := (hbase _ ((Nat.div_lt_iff_lt_mul hV).mpr hrem) _ (Nat.mod_lt _ hV) _
          (Nat.mod_lt _ two_pos)).2 u (List.mem_of_getElem? ha)
        dsimp only [Option.elim]
        rw [getD_evalCode_of_lt _ _ _ _ (by simpa only [List.length_replicate] using hlt)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt, ↓reduceIte,
          Option.getD_some, le_refl]
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ≤ 1 →
      (∀ w ∈ l, (wireDepthsCode n (baseLayerGates V baseBitGate)).getD w 0 ≤ 1) →
      l.foldl (fun d w =>
        max d ((wireDepthsCode n (baseLayerGates V baseBitGate)).getD w 0)) acc ≤ 1 := fun l => by
    induction l with
    | nil => exact fun _ h _ => h
    | cons a t ih =>
      exact fun _ h ha => ih _ (max_le h (ha a List.mem_cons_self))
        fun u hu => ha u (List.mem_cons_of_mem a hu)
  exact hfold _ 0 (Nat.zero_le 1) hstep_le

/-- **Quadratic-logarithmic depth bound**: `matPowCircuit` has depth at most
`(Nat.size T + 1) * (12 * Nat.size (V * (T + 1)) + 2 * Nat.size (T + 1) + 8) + 2`. -/
theorem depth_matPowCircuit_le (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).depth ≤
      (Nat.size T + 1) * (12 * Nat.size (V * (T + 1)) + 2 * Nat.size (T + 1) + 8) + 2 := by
  set W := T + 1
  set stepD := 12 * Nat.size (V * W) + 2 * Nat.size W + 8
  have hclog_VW := Cslib.ForMathlib.Nat.clog_two_le_size (V * W)
  have hclog_V : Nat.clog 2 V ≤ Nat.size (V * W) :=
    (Cslib.ForMathlib.Nat.clog_two_le_size V).trans
      (Nat.size_le_size (Nat.le_mul_of_pos_right V (Nat.succ_pos T)))
  have hmm : (Modular.matMul V W).depth ≤ stepD := (Modular.depth_matMul_le V W).trans (by omega)
  have hchain : (powChain V T).depth ≤ Nat.size T * stepD :=
    (depth_comp_le _ _).trans (by
      rw [depth_wiring, Nat.add_zero]
      exact depth_stepChain_le _ fun s _ => Modular.depth_binPowStep_le _ T s hmm hmm (by omega))
  have hrow : ((Modular.sumWords V W).comp
      (Circuit.wiring signature (rowSelectSel V T start acceptRow))).depth ≤ stepD :=
    (depth_comp_le _ _).trans (by
      rw [depth_wiring, Nat.add_zero]
      exact (Modular.depth_sumWords_le V W).trans (by omega))
  have hcore : (matPowCore V T start acceptRow).depth ≤ (Nat.size T + 1) * stepD + 1 := by
    change ((Circuit.oneGate Op.or ![⟨T - 1, by omega⟩, ⟨T, by omega⟩]).comp
      (((Modular.sumWords V W).comp
        (Circuit.wiring signature (rowSelectSel V T start acceptRow))).comp (powChain V T))).depth
      ≤ _
    have h1 := depth_comp_le (Circuit.oneGate Op.or ![⟨T - 1, by omega⟩, ⟨T, by omega⟩])
      (((Modular.sumWords V W).comp
        (Circuit.wiring signature (rowSelectSel V T start acceptRow))).comp (powChain V T))
    have h2 := depth_comp_le ((Modular.sumWords V W).comp
        (Circuit.wiring signature (rowSelectSel V T start acceptRow))) (powChain V T)
    rw [depth_oneGate] at h1
    have : (Nat.size T + 1) * stepD = Nat.size T * stepD + stepD := by ring
    omega
  have hbase_d := depth_baseLayerCircuit_le hbase
  exact (depth_comp_le _ _).trans (by omega)

/-- Coarse polynomial upper bound on `totalGates V T` for `1 ≤ V`. -/
theorem totalGates_le {V T : ℕ} (hV : 1 ≤ V) :
    totalGates V T ≤ 200 * V ^ 3 * (T + 1) ^ 3 := by
  have hlin : ∀ k, 2 ≤ k → 3 * (k + 1) ≤ 2 * (2 ^ k + 1) := fun k => by
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk
      by_cases hk2 : k < 2
      · interval_cases k <;> decide
      · have := ih (by omega)
        have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
        rw [pow_succ]
        omega
  have hszT : 3 * Nat.size T ≤ 2 * (T + 1) := by
    by_cases hT4 : T < 4
    · interval_cases T <;> decide
    · have hs3 : 3 ≤ Nat.size T := by
        by_contra hlt
        have := Nat.lt_size_self T
        have : 2 ^ Nat.size T ≤ 2 ^ 2 := Nat.pow_le_pow_right two_pos (by omega)
        omega
      have hpow : 2 ^ (Nat.size T - 1) ≤ T := by
        by_contra hgt
        have := Nat.size_le.mpr (show T < 2 ^ (Nat.size T - 1) by omega)
        omega
      have hlin' := hlin (Nat.size T - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hlin'
      omega
  set W := T + 1
  have hW : 1 ≤ W := Nat.succ_pos T
  have hdp := Modular.size_dotProduct_le hV hW
  have hmm : (Modular.matMul V W).size ≤ 72 * V ^ 3 * W ^ 2 := by
    rw [Modular.size_matMul]
    nlinarith
  have hsw := Modular.size_sumWords_le (k := V) hW
  have hV1 : 1 ≤ V ^ 3 := Nat.one_le_pow 3 V hV
  have hW1 : 1 ≤ W ^ 3 := Nat.one_le_pow 3 W hW
  have hstep : 2 + 2 * (Modular.matMul V W).size ≤ 146 * V ^ 3 * W ^ 2 := by
    have : 1 ≤ V ^ 3 * W ^ 2 := Nat.mul_pos hV1 (Nat.one_le_pow 2 W hW)
    nlinarith
  have hchain3 : 3 * (powChain V T).size ≤ 292 * (V ^ 3 * W ^ 3) := by
    rw [size_powChain]
    calc 3 * (Nat.size T * (2 + 2 * (Modular.matMul V W).size))
        = (3 * Nat.size T) * (2 + 2 * (Modular.matMul V W).size) := by ring
      _ ≤ (2 * W) * (146 * V ^ 3 * W ^ 2) := Nat.mul_le_mul hszT hstep
      _ = 292 * (V ^ 3 * W ^ 3) := by ring
  have h1VW : 1 ≤ V ^ 3 * W ^ 3 := Nat.mul_pos hV1 hW1
  have hVW : V * W ≤ V ^ 3 * W ^ 3 :=
    Nat.mul_le_mul (Nat.le_self_pow (by decide) V) (Nat.le_self_pow (by decide) W)
  have hW2 : W ^ 2 ≤ V ^ 3 * W ^ 3 :=
    (Nat.pow_le_pow_right hW (by decide)).trans (Nat.le_mul_of_pos_left _ hV1)
  have h2VV : 2 * V * V ≤ 2 * (V ^ 3 * W ^ 3) := by
    have : V * V = V ^ 2 := by ring
    nlinarith [Nat.mul_le_mul (Nat.pow_le_pow_right hV (by decide : 2 ≤ 3)) hW1]
  have h3 : 3 * totalGates V T ≤ 3 * (200 * V ^ 3 * W ^ 3) := by
    change 3 * (2 + 2 * V * V + (powChain V T).size + (Modular.sumWords V W).size + 1) ≤ _
    have : 41 * V * W = 41 * (V * W) := by ring
    have : 3 * (200 * V ^ 3 * W ^ 3) = 600 * (V ^ 3 * W ^ 3) := by ring
    omega
  omega

private def decodeNatMat (V W : ℕ) (x : BitString (V * V * W)) : Matrix (Fin V) (Fin V) ℕ :=
  Matrix.of fun r c => (BitString.equivFin W (BitString.block x (finProdFinEquiv (r, c))) : ℕ)

private theorem row_sum_pow_le {V : ℕ} {A : Matrix (Fin V) (Fin V) ℕ}
    (hrow : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2) :
    ∀ t (u : Fin V), ∑ v : Fin V, (A ^ t) u v ≤ 2 ^ t := fun t => by
  induction t with
  | zero =>
    intro u
    rw [pow_zero, Finset.sum_eq_single u]
    · simp
    · intro v _ hne
      simp [Matrix.one_apply_ne (Ne.symm hne)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    intro u
    calc ∑ v : Fin V, (A ^ (t + 1)) u v
        = ∑ v : Fin V, ∑ k : Fin V, (A ^ t) u k * A k v :=
            Finset.sum_congr rfl fun v _ => by rw [pow_succ, Matrix.mul_apply]
      _ = ∑ k : Fin V, (A ^ t) u k * ∑ v : Fin V, A k v := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ k : Fin V, (A ^ t) u k * 2 :=
            Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hrow k)
      _ = (∑ k : Fin V, (A ^ t) u k) * 2 := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ t * 2 := Nat.mul_le_mul_right 2 (ih u)
      _ = 2 ^ (t + 1) := (pow_succ 2 t).symm

private theorem entry_pow_lt_two_pow {V T : ℕ} {A : Matrix (Fin V) (Fin V) ℕ}
    (hrow : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2) {t : ℕ} (ht : t ≤ T) (u v : Fin V) :
    (A ^ t) u v < 2 ^ (T + 1) := by
  have h1 : (A ^ t) u v ≤ ∑ w : Fin V, (A ^ t) u w :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have h2 := row_sum_pow_le hrow t u
  nat_log

private theorem decodeNatMat_idMat {V W : ℕ} (hW : 1 ≤ W) :
    decodeNatMat V W (![false, true] ∘ Modular.idMatSel V W) = 1 :=
  Matrix.ext fun r c => by
    simp only [decodeNatMat, Matrix.of_apply, Modular.val_block_idMat hW, Matrix.one_apply]

private theorem decodeNatMat_matMul_of_lt {V W : ℕ} {X Y : BitString (V * V * W)}
    (hlt : ∀ u v : Fin V, (decodeNatMat V W X * decodeNatMat V W Y) u v < 2 ^ W) :
    decodeNatMat V W ((Modular.matMul V W).eval interpretation (Fin.append X Y)) =
      decodeNatMat V W X * decodeNatMat V W Y :=
  Matrix.ext fun u v => by
    simp only [decodeNatMat, Matrix.of_apply, Modular.val_block_eval_matMul]
    exact Nat.mod_eq_of_lt (by simpa [decodeNatMat, Matrix.mul_apply] using hlt u v)

private theorem powInit_spec {V T : ℕ} (hT : 1 ≤ T) {A : Matrix (Fin V) (Fin V) ℕ}
    (b0 : BitString (2 + 2 * V * V)) (hb0 : b0 0 = false ∧ b0 1 = true)
    (hA : ∀ (u v : Fin V),
      (b0 (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2,
          powInitSel_mul_lt u.isLt v.isLt two_pos⟩)).toNat +
        2 * (b0 (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2 + 1,
          powInitSel_mul_lt u.isLt v.isLt (by decide : 1 < 2)⟩)).toNat = A u v) :
    ∃ P₀, b0 ∘ powInitSel V (T + 1) =
        Fin.append ![false, true] (Fin.append (![false, true] ∘ Modular.idMatSel V (T + 1)) P₀) ∧
      decodeNatMat V (T + 1) P₀ = A := by
  let P₀ : BitString (V * V * (T + 1)) := fun idx =>
    let uvl := finProdFinEquiv.symm idx; let uv := finProdFinEquiv.symm uvl.1
    if hl : uvl.2.val < 2 then
      b0 (Fin.natAdd 2 ⟨(uv.1.val * V + uv.2.val) * 2 + uvl.2.val,
        powInitSel_mul_lt uv.1.isLt uv.2.isLt hl⟩)
    else false
  have h1eq : Fin.castAdd (2 * V * V) (1 : Fin 2) = (1 : Fin (2 + 2 * V * V)) :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _))).symm
  have hcast (b : Fin 2) : b0 (Fin.castAdd (2 * V * V) b) = ![false, true] b := by
    fin_cases b
    · exact hb0.1
    · change b0 (Fin.castAdd (2 * V * V) (1 : Fin 2)) = true; rw [h1eq]; exact hb0.2
  refine ⟨P₀, funext fun t => ?_, Matrix.ext fun u v => ?_⟩
  · refine Fin.addCases (fun b => by simp [powInitSel, hcast])
      (Fin.addCases (fun a => by simp [powInitSel, hcast]) (fun b => by
        simp only [Function.comp_apply, powInitSel, Fin.addCases_right, Fin.append_right, P₀]
        split_ifs
        · rfl
        · exact hb0.1)) t
  · dsimp only [decodeNatMat, Matrix.of_apply]
    have h2le : 2 ≤ T + 1 := by omega
    rw [BitString.val_equivFin_eq_sum,
      Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
        (fun i _ h01 => by
          have hge : ¬ i.val < 2 := by
            intro hl; rcases (by omega : i.val = 0 ∨ i.val = 1) with hv | hv
            · exact h01.1 (Fin.ext hv)
            · exact h01.2 (Fin.ext hv)
          simp only [BitString.block_apply, P₀, Equiv.symm_apply_apply, dite_eq_right hge,
            Bool.toNat_false, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [BitString.block_apply, P₀, Equiv.symm_apply_apply, show 0 < 2 by decide,
      show 1 < 2 by decide, ↓reduceDIte, Nat.add_zero, pow_zero, pow_one, mul_one]
    have := hA u v; omega

private theorem eval_powChain_eq {V T : ℕ} (hT : 1 ≤ T) {A : Matrix (Fin V) (Fin V) ℕ}
    (hrow : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2)
    (b0 : BitString (2 + 2 * V * V)) (hb0 : b0 0 = false ∧ b0 1 = true)
    (hA : ∀ (u v : Fin V),
      (b0 (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2,
          powInitSel_mul_lt u.isLt v.isLt two_pos⟩)).toNat +
        2 * (b0 (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2 + 1,
          powInitSel_mul_lt u.isLt v.isLt (by decide : 1 < 2)⟩)).toNat = A u v) :
    ∃ Q P,
      (powChain V T).eval interpretation b0 = Fin.append ![false, true] (Fin.append Q P) ∧
      decodeNatMat V (T + 1) Q = A ^ T := by
  set W := T + 1
  have hW : 1 ≤ W := Nat.succ_pos T
  obtain ⟨P₀, hinit, hP₀⟩ := powInit_spec hT b0 hb0 hA
  have hstep : ∀ s ≤ Nat.size T, ∃ Q P,
      (Circuit.stepChain (Modular.binPowStep V W (V * V * W) (Modular.matMul V W) T) s).eval
          interpretation
          (Fin.append ![false, true] (Fin.append (![false, true] ∘ Modular.idMatSel V W) P₀)) =
        Fin.append ![false, true] (Fin.append Q P) ∧
      decodeNatMat V W Q = A ^ (T % 2 ^ s) ∧
      (2 ^ s ≤ T → decodeNatMat V W P = A ^ (2 ^ s)) := fun s => by
    induction s with
    | zero =>
      exact fun _ => ⟨![false, true] ∘ Modular.idMatSel V W, P₀, by simp [stepChain],
        by simp [decodeNatMat_idMat hW, Nat.mod_one], fun _ => by simpa using hP₀⟩
    | succ s ih =>
      intro hs
      obtain ⟨Q, P, heq, hQ, hP⟩ := ih (by omega)
      have h2s_le : 2 ^ s ≤ T := by nat_log
      have hP_eq : decodeNatMat V W P = A ^ (2 ^ s) := hP h2s_le
      rw [eval_stepChain_succ, heq, Modular.eval_binPowStep]
      let Mbits : BitString (V * V * W) :=
        if T / 2 ^ s % 2 = 1 then P else ![false, true] ∘ Modular.idMatSel V W
      have hM : decodeNatMat V W Mbits = A ^ ((T / 2 ^ s % 2) * 2 ^ s) := by
        dsimp only [Mbits]; have hlt2 := Nat.mod_lt (T / 2 ^ s) two_pos
        by_cases h1 : T / 2 ^ s % 2 = 1
        · simp [h1, hP_eq]
        · simp [show T / 2 ^ s % 2 = 0 by omega, decodeNatMat_idMat hW]
      have hmod : T % 2 ^ s + T / 2 ^ s % 2 * 2 ^ s = T % 2 ^ (s + 1) := by
        rw [pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ s)]
      refine ⟨_, _, rfl, ?_, fun h2s1 => ?_⟩
      · rw [decodeNatMat_matMul_of_lt, hQ, hM, ← pow_add, hmod]
        intro u v
        rw [hQ, hM, ← pow_add, hmod]
        exact entry_pow_lt_two_pow hrow (Nat.mod_le T _) u v
      · have hsq : A ^ (2 ^ s) * A ^ (2 ^ s) = A ^ (2 ^ (s + 1)) := by
          rw [← pow_add, ← Nat.mul_two, ← pow_succ]
        rw [decodeNatMat_matMul_of_lt, hP_eq, hsq]
        intro u v; rw [hP_eq, hsq]
        exact entry_pow_lt_two_pow hrow h2s1 u v
  obtain ⟨Q, P, heq, hQ, _⟩ := hstep (Nat.size T) le_rfl
  rw [powChain, eval_comp, eval_wiring, hinit, heq]
  exact ⟨Q, P, rfl, by rwa [Nat.mod_eq_of_lt (Nat.lt_size_self T)] at hQ⟩

private theorem or_top_two_bits_iff {T : ℕ} (hT : 1 ≤ T) (v : BitString (T + 1)) :
    (v ⟨T - 1, by omega⟩ || v ⟨T, by omega⟩) = true ↔
      2 ^ (T - 1) ≤ (BitString.equivFin (T + 1) v : ℕ) := by
  rw [BitString.val_equivFin_eq_sum]
  have hsplit : ∑ i : Fin (T + 1), (v i).toNat * 2 ^ i.val =
      (∑ l ∈ Finset.range (T - 1), (if hl : l < T + 1 then (v ⟨l, hl⟩).toNat * 2 ^ l else 0)) +
      (v ⟨T - 1, by omega⟩).toNat * 2 ^ (T - 1) + (v ⟨T, by omega⟩).toNat * 2 ^ T := by
    have h1 : ∑ i : Fin (T + 1), (v i).toNat * 2 ^ i.val =
        ∑ l ∈ Finset.range (T + 1), if hl : l < T + 1 then (v ⟨l, hl⟩).toNat * 2 ^ l else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp only [i.isLt, ↓reduceDIte]
    have hrange : Finset.range (T + 1) = Finset.range ((T - 1) + 1 + 1) :=
      congrArg Finset.range (by omega)
    rw [h1, hrange, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [show T - 1 < T + 1 by omega, show T - 1 + 1 = T by omega,
      show T < T + 1 by omega, ↓reduceDIte]
  have hlow : (∑ l ∈ Finset.range (T - 1),
      if hl : l < T + 1 then (v ⟨l, hl⟩).toNat * 2 ^ l else 0) < 2 ^ (T - 1) := by
    have hle : ∀ m, ∑ l ∈ Finset.range m,
        (if hl : l < T + 1 then (v ⟨l, hl⟩).toNat * 2 ^ l else 0) < 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ']
        split_ifs with hlt
        · cases v ⟨m, hlt⟩ <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul,
            one_mul] <;> omega
        · omega
    exact hle (T - 1)
  have hpow : 2 ^ T = 2 * 2 ^ (T - 1) := by
    conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ']
  rw [hsplit, hpow]
  cases v ⟨T - 1, by omega⟩ <;> cases v ⟨T, by omega⟩ <;>
    simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, Bool.or_false,
      Bool.or_true, Bool.false_eq_true, false_iff, true_iff, not_le] <;> omega

private theorem eval_baseLayerCircuit {n V : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n) (i : Fin (2 + 2 * V * V)) :
    (baseLayerCircuit n V baseBitGate hbase).eval interpretation x i =
      if i.val = 0 then false
      else if i.val = 1 then true
      else baseGateEval x
        (baseBitGate ((i.val - 2) / 2 / V) ((i.val - 2) / 2 % V) ((i.val - 2) % 2)) := by
  rw [Circuit.eval_eq_getD _ interpretation false x i]
  have hout : ((baseLayerCircuit n V baseBitGate hbase).outputs i).toNat = n + i.val := by
    have hget := congrArg (fun L => L[i.val]?) (congrArg Prod.snd (code_baseLayerCircuit hbase))
    simp only [Circuit.code, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  rw [hout, congrArg Prod.fst (code_baseLayerCircuit hbase)]
  have hwf : Program.IsCodeFrom signature (List.ofFn x).length 0
      (baseLayerGates V baseBitGate) := by
    simpa only [List.length_ofFn] using isCodeFrom_baseLayerGates hbase
  by_cases h0 : i.val = 0
  · have hget_gate : (baseLayerGates V baseBitGate)[i.val]? = some (Op.const false, []) := by
      simp [baseLayerGates, h0]
    have hget := getD_evalCode interpretation false (List.ofFn x) hwf hget_gate
    rw [List.length_ofFn] at hget
    rw [hget]
    simp only [h0, ↓reduceIte, interpretation]
  · by_cases h1 : i.val = 1
    · have hget_gate : (baseLayerGates V baseBitGate)[i.val]? = some (Op.const true, []) := by
        have hlt1 : 1 < 2 + 2 * V * V :=
          Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _)
        simp [baseLayerGates, h1, hlt1]
      have hget := getD_evalCode interpretation false (List.ofFn x) hwf hget_gate
      rw [List.length_ofFn] at hget
      rw [hget]
      simp only [h1, one_ne_zero, ↓reduceIte, interpretation]
    · have hget_gate : (baseLayerGates V baseBitGate)[i.val]? =
          some (baseBitGate ((i.val - 2) / 2 / V) ((i.val - 2) / 2 % V) ((i.val - 2) % 2)) := by
        simp [baseLayerGates, h0, h1]
      have hget := getD_evalCode interpretation false (List.ofFn x) hwf hget_gate
      rw [List.length_ofFn] at hget
      rw [hget]
      simp only [h0, h1, ↓reduceIte, baseGateEval]
      congr 1
      funext j
      have hV : 0 < V := Nat.pos_of_ne_zero fun hv => by
        have := i.isLt; simp [hv] at this; omega
      have h2 : 2 * V * V = V * V * 2 := by ring
      have hrem : (i.val - 2) / 2 < V * V :=
        (Nat.div_lt_iff_lt_mul two_pos).mpr (by have := i.isLt; omega)
      obtain ⟨har, hlt⟩ := hbase _ ((Nat.div_lt_iff_lt_mul hV).mpr hrem) _ (Nat.mod_lt _ hV) _
        (Nat.mod_lt _ two_pos)
      have hj : j.val < (baseBitGate ((i.val - 2) / 2 / V) ((i.val - 2) / 2 % V)
          ((i.val - 2) % 2)).2.length := har ▸ j.isLt
      rw [List.getElem?_eq_getElem hj]
      simp only [Option.elim_some]
      exact getD_evalCode_of_lt interpretation false (List.ofFn x) (baseLayerGates V baseBitGate)
        (by simpa only [List.length_ofFn] using hlt _ (List.getElem_mem hj))

/-- **Exact integer matrix-powering semantics of `matPowCircuit`**: whenever the base matrix `A`
induced by `baseBitGate` on `x` has row sums at most `2` and `1 ≤ T`, the circuit outputs `true`
iff the `acceptRow`-filtered row sum of `A ^ T` from `start` is at least `2 ^ (T - 1)`. -/
theorem eval_matPowCircuit_eq_true_iff (n V T : ℕ) (baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ)
    (acceptRow : ℕ → Bool) (start : ℕ) (hT : 1 ≤ T) (hstart : start < V)
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n)
    (hrow : ∀ u : Fin V, ∑ v : Fin V,
      ((baseGateEval x (baseBitGate u.val v.val 0)).toNat +
        2 * (baseGateEval x (baseBitGate u.val v.val 1)).toNat) ≤ 2) :
    (matPowCircuit n V T baseBitGate acceptRow start hstart hbase).eval
        interpretation x 0 = true ↔
      2 ^ (T - 1) ≤ ∑ v : Fin V,
        if acceptRow v.val then
          ((Matrix.of fun u w : Fin V =>
              (baseGateEval x (baseBitGate u.val w.val 0)).toNat +
                2 * (baseGateEval x (baseBitGate u.val w.val 1)).toNat) ^ T) ⟨start, hstart⟩ v
        else 0 := by
  set A : Matrix (Fin V) (Fin V) ℕ := Matrix.of fun u w =>
    (baseGateEval x (baseBitGate u.val w.val 0)).toNat +
      2 * (baseGateEval x (baseBitGate u.val w.val 1)).toNat
  set b0 := (baseLayerCircuit n V baseBitGate hbase).eval interpretation x
  have hb0 : b0 0 = false ∧ b0 1 = true := by
    have h0 := eval_baseLayerCircuit hbase x (0 : Fin (2 + 2 * V * V))
    have h1 := eval_baseLayerCircuit hbase x (1 : Fin (2 + 2 * V * V))
    have h1v : (1 : Fin (2 + 2 * V * V)).val = 1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _))
    rw [h1v] at h1
    exact ⟨by simpa [b0] using h0, by simpa [b0] using h1⟩
  have hA : ∀ u v : Fin V,
      (b0 (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2,
          powInitSel_mul_lt u.isLt v.isLt two_pos⟩)).toNat +
        2 * (b0 (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2 + 1,
          powInitSel_mul_lt u.isLt v.isLt (by decide : 1 < 2)⟩)).toNat =
        A u v := by
    intro u v
    have h0 := eval_baseLayerCircuit hbase x (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2,
      powInitSel_mul_lt u.isLt v.isLt two_pos⟩)
    have h1 := eval_baseLayerCircuit hbase x (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2 + 1,
      powInitSel_mul_lt u.isLt v.isLt (by decide : 1 < 2)⟩)
    simp only [Fin.val_natAdd, show 2 + (u.val * V + v.val) * 2 ≠ 0 by omega,
      show 2 + (u.val * V + v.val) * 2 ≠ 1 by omega,
      show 2 + ((u.val * V + v.val) * 2 + 1) ≠ 0 by omega,
      show 2 + ((u.val * V + v.val) * 2 + 1) ≠ 1 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at h0 h1
    rw [show (u.val * V + v.val) * 2 / 2 = u.val * V + v.val by omega,
      show (u.val * V + v.val) * 2 % 2 = 0 by omega,
      Nat.mul_add_div_of_lt _ v.isLt, Nat.mul_add_mod_of_lt v.isLt] at h0
    rw [show ((u.val * V + v.val) * 2 + 1) / 2 = u.val * V + v.val by omega,
      show ((u.val * V + v.val) * 2 + 1) % 2 = 1 by omega,
      Nat.mul_add_div_of_lt _ v.isLt, Nat.mul_add_mod_of_lt v.isLt] at h1
    dsimp only [b0]
    rw [h0, h1]
    rfl
  obtain ⟨Q, P, hpow, hQ⟩ := eval_powChain_eq hT hrow b0 hb0 hA
  rw [matPowCircuit, eval_comp, matPowCore, eval_comp, eval_comp, eval_comp, eval_wiring, hpow,
    eval_oneGate]
  simp only [interpretation, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    or_top_two_bits_iff hT, Modular.val_eval_sumWords]
  have hsum_eq : ∑ v : Fin V, (BitString.equivFin (T + 1)
      (BitString.block (Fin.append ![false, true] (Fin.append Q P) ∘
        rowSelectSel V T start acceptRow) v) : ℕ) =
      ∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hacc : acceptRow v.val = true
    · rw [ite_eq_left hacc]
      have hblk : BitString.block (Fin.append ![false, true] (Fin.append Q P) ∘
          rowSelectSel V T start acceptRow) v =
          BitString.block Q (finProdFinEquiv (⟨start, hstart⟩, v)) := by
        funext l
        simp [BitString.block_apply, rowSelectSel, hstart, hacc, -Fin.natAdd_eq_addNat]
      rw [hblk]
      exact congrFun (congrFun hQ ⟨start, hstart⟩) v
    · rw [ite_eq_right hacc]
      have hblk : BitString.block (Fin.append ![false, true] (Fin.append Q P) ∘
          rowSelectSel V T start acceptRow) v = fun _ => false := by
        funext l
        simp [BitString.block_apply, rowSelectSel, hacc]
      rw [hblk, BitString.val_equivFin_false]
  rw [hsum_eq]
  have hsum_lt : (∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0) <
      2 ^ (T + 1) := by
    calc _ ≤ ∑ v : Fin V, (A ^ T) ⟨start, hstart⟩ v :=
          Finset.sum_le_sum fun v _ => by split_ifs <;> omega
      _ ≤ 2 ^ T := row_sum_pow_le hrow T ⟨start, hstart⟩
      _ < 2 ^ (T + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self T)
  rw [Nat.mod_eq_of_lt hsum_lt]

/-! ### Linear-workspace certificates -/

section Space

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem linearSpaceCode_powChain :
    LinearSpaceCode (fun p : ℕ × ℕ => powChain p.1 p.2) (encProd encNat encNat) encOp := by
  have hchain := Modular.linearSpaceCodeOn_binPowChain (P := fun _ : ℕ × ℕ => True)
    (enc := encProd encNat encNat)
    (m := fun p => p.1) (W := fun p => p.2 + 1) (L := fun p => p.1 * p.1 * (p.2 + 1))
    (exp := fun p => p.2) (steps := fun p => Nat.size p.2)
    (by space) (by space) (by space) (by space)
    (Modular.linearSpaceCode_matMul.comp_param (f := fun p : ℕ × ℕ => (p.1, p.2 + 1))
      (by space) (fun _ _ => trivial))
    (fun p _ => Modular.gateOutputs_matMul p.1 (p.2 + 1))
  have hinit := LinearSpaceCodeOn.wiring (σ := signature) (enc := encProd encNat encNat)
    (encOp := encOp) (P := fun _ => True) (fun p _ => powInitSel p.1 (p.2 + 1))
    (by space) (by space)
    (fun q =>
      let V := q.1.1
      let W := q.1.2 + 1
      if q.2 < 2 then q.2
      else if q.2 < 2 + V * V * W then
        let t := q.2 - 2
        let uv := t / W
        if uv / V = uv % V ∧ t % W = 0 then 1 else 0
      else
        let t := q.2 - 2 - V * V * W
        let uv := t / W
        let l := t % W
        if l < 2 then 2 + (uv / V * V + uv % V) * 2 + l else 0)
    (by space)
    (fun p _ idx => by
      refine Fin.addCases (fun b => by simp [powInitSel]; omega)
        (Fin.addCases (fun a => ?_) (fun b => ?_)) idx
      · simp only [powInitSel, Fin.addCases_right, Fin.addCases_left, Fin.val_natAdd,
          Fin.val_castAdd, Modular.idMatSel, Fin.ext_iff, finProdFinEquiv_symm_apply,
          Fin.coe_divNat, Fin.coe_modNat,
          ite_eq_right (show ¬ 2 + a.val < 2 by omega),
          ite_eq_left (show 2 + a.val < 2 + p.1 * p.1 * (p.2 + 1) by omega),
          Nat.add_sub_cancel_left]
        split_ifs <;> rfl
      · simp only [powInitSel, Fin.addCases_right, Fin.val_natAdd,
          ite_eq_right (show ¬ 2 + (p.1 * p.1 * (p.2 + 1) + b.val) < 2 by omega),
          ite_eq_right (show ¬ 2 + (p.1 * p.1 * (p.2 + 1) + b.val) < 2 + p.1 * p.1 * (p.2 + 1)
            by omega),
          show 2 + (p.1 * p.1 * (p.2 + 1) + b.val) - 2 - p.1 * p.1 * (p.2 + 1) = b.val by omega]
        by_cases hl : b.val % (p.2 + 1) < 2
        · rw [ite_eq_left hl, dite_eq_left (show (finProdFinEquiv.symm b).2.val < 2 from hl)]
          simp only [Fin.val_natAdd, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
          omega
        · rw [ite_eq_right hl, dite_eq_right (show ¬ (finProdFinEquiv.symm b).2.val < 2 from hl)]
          rfl)
  exact LinearSpaceCodeOn.comp arity_le_two hchain hinit

/-- Computing `totalGates (V x) (T x)` preserves a space budget. -/
theorem totalGates_inSpace {V T : α → ℕ}
    (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
      (hT : ComputableInSpaceWithOutput T encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => totalGates (V x) (T x)) encIn encNat Bs := by
  obtain ⟨sPow, hsPow, hsPowEq⟩ := linearSpaceCode_powChain.size_inSpace
  obtain ⟨sSum, hsSum, hsSumEq⟩ := Modular.linearSpaceCode_sumWords.size_inSpace
  have h1 := budget_comp_linear hsPow (budget_prod hV hT)
  have h2 := budget_comp_linear hsSum (budget_prod hV (budget_natAdd hT (budget_const 1)))
  refine (by space : ComputableInSpaceWithOutput
      (fun x => 2 + 2 * V x * V x + sPow (V x, T x) + sSum (V x, T x + 1) + 1)
      encIn encNat Bs).of_enc_eq fun x => by
    simp only [totalGates, hsPowEq (V x, T x) trivial, hsSumEq (V x, T x + 1) trivial]

/-- Computing `outWire (n x) (V x) (T x)` preserves a space budget. -/
theorem outWire_inSpace {n V T : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
      (hT : ComputableInSpaceWithOutput T encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => outWire (n x) (V x) (T x)) encIn encNat Bs := by
  have := totalGates_inSpace hV hT
  space [outWire]

private theorem code_fst_matPowCore_aux {V T start : ℕ} {acceptRow : ℕ → Bool}
    (cPow : Circuit signature (2 + 2 * V * V) (2 + (V * V * (T + 1) + V * V * (T + 1))))
    (cSum : Circuit signature (V * (T + 1)) (T + 1)) (hcSum : cSum.GateOutputs) :
    ((Circuit.oneGate Op.or ![⟨T - 1, by omega⟩, ⟨T, by omega⟩]).comp
        ((cSum.comp
          (Circuit.wiring signature (rowSelectSel V T start acceptRow))).comp cPow)).code.1 =
      cPow.code.1 ++
      ((cSum.code.1.map fun g =>
        (g.1, g.2.map fun w =>
          compCodeWire (2 + 2 * V * V) cPow.code
            (compCodeWire (2 + (V * V * (T + 1) + V * V * (T + 1)))
              (Circuit.wiring signature (rowSelectSel V T start acceptRow)).code w))) ++
      [(Op.or,
        [2 + 2 * V * V + cPow.size + (cSum.code.2.getD (T - 1) 0 - V * (T + 1)),
         2 + 2 * V * V + cPow.size + (cSum.code.2.getD T 0 - V * (T + 1))])]) := by
  set sel := Circuit.wiring signature (rowSelectSel V T start acceptRow)
  set mid := (cSum.comp sel).comp cPow
  have hmid_out (l : ℕ) (hl : l < T + 1) :
      mid.code.2.getD l 0 = 2 + 2 * V * V + cPow.size + (cSum.code.2.getD l 0 - V * (T + 1)) := by
    have hge := hcSum.getD_ge hl
    have hlen_sum : l < cSum.code.2.length := by simp [Circuit.code, hl]
    have hlen_pow : cPow.code.2.length =
        2 + (V * V * (T + 1) + V * V * (T + 1)) := by simp [Circuit.code]
    simp only [mid, sel, code_comp, compCode, code_wiring, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlen_sum, Option.map_some, Option.getD_some,
      compCodeWire, List.length_ofFn, List.length_nil, Nat.add_zero] at hge ⊢
    have hlt1 : ¬ cSum.code.2[l]'hlen_sum < V * (T + 1) := by omega
    have hlt2 : ¬ 2 + (V * V * (T + 1) + V * V * (T + 1)) +
        (cSum.code.2[l]'hlen_sum - V * (T + 1)) <
        2 + (V * V * (T + 1) + V * V * (T + 1)) := by omega
    simp only [hlt1, hlt2, hlen_pow, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [Circuit.length_code_fst]
  have hmid_fst : mid.code.1 = cPow.code.1 ++
      (cSum.code.1.map fun g =>
        (g.1, g.2.map fun w =>
          compCodeWire (2 + 2 * V * V) cPow.code
            (compCodeWire (2 + (V * V * (T + 1) + V * V * (T + 1))) sel.code w))) := by
    simp only [mid, code_comp, compCode, sel, code_wiring, List.nil_append, List.map_map,
      Function.comp_def]
  have hmid_len : mid.code.2.length = T + 1 := by simp [Circuit.code]
  have hargs : (List.ofFn fun a : Fin (signature.Arity Op.or) =>
      (![⟨T - 1, by omega⟩, ⟨T, by omega⟩] a : Fin (T + 1)).val) = [T - 1, T] := by
    simp [List.ofFn_succ]
  rw [code_comp, compCode, code_oneGate, hmid_fst, List.append_assoc]
  simp only [hargs, List.map_cons, List.map_nil, compCodeWire, hmid_len,
    show T - 1 < T + 1 by omega, show T < T + 1 by omega, ↓reduceIte,
    hmid_out (T - 1) (by omega), hmid_out T (by omega)]

private theorem getD_code_fst_matPowCore {n V T start k : ℕ} {acceptRow : ℕ → Bool}
    (cPow : Circuit signature (2 + 2 * V * V) (2 + (V * V * (T + 1) + V * V * (T + 1))))
    (cSum : Circuit signature (V * (T + 1)) (T + 1)) (hcSum : cSum.GateOutputs) :
    let g := ((Circuit.oneGate Op.or ![⟨T - 1, by omega⟩, ⟨T, by omega⟩]).comp
      ((cSum.comp
        (Circuit.wiring signature (rowSelectSel V T start acceptRow))).comp cPow)).code.1.getD
        k (Op.const false, [])
    (g.1, g.2.map (n + ·)) =
      if k < cPow.size then
        let g' := cPow.code.1[k]?.getD (Op.const false, [])
        (g'.1, mapTake 2 (fun w => n + w) g'.2)
      else if k < cPow.size + cSum.size then
        let g' := cSum.code.1[k - cPow.size]?.getD (Op.const false, [])
        (g'.1, mapTake 2 (fun w =>
          let W := T + 1
          if w < V * W then
            n + cPow.code.2.getD
              (if start < V ∧ acceptRow (w / W) then 2 + (start * V + w / W) * W + w % W else 0) 0
          else n + (2 + 2 * V * V) + cPow.size + (w - V * W)) g'.2)
      else if k = cPow.size + cSum.size then
        let base := n + (2 + 2 * V * V) + cPow.size
        (Op.or, [base + (cSum.code.2.getD (T - 1) 0 - V * (T + 1)),
          base + (cSum.code.2.getD T 0 - V * (T + 1))])
      else (Op.const false, []) := by
  have hlen_pow : cPow.code.1.length = cPow.size := Circuit.length_code_fst cPow
  have hlen_sum : cSum.code.1.length = cSum.size := Circuit.length_code_fst cSum
  dsimp only
  rw [code_fst_matPowCore_aux cPow cSum hcSum]
  by_cases hk1 : k < cPow.size
  · have hk_lt : k < cPow.code.1.length := by omega
    simp only [hk1, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hk_lt, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    exact Prod.ext rfl
      (mapTake_eq_map _ (gate_arity_le arity_le_two cPow (List.getElem?_eq_getElem hk_lt))).symm
  · by_cases hk2 : k < cPow.size + cSum.size
    · have hk_sub : k - cPow.size < cSum.code.1.length := by omega
      simp only [hk1, hk2, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen_pow,
        List.getElem?_append_left (by simp [hlen_sum]; omega), List.getElem?_map,
        List.getElem?_eq_getElem hk_sub]
      simp only [Option.map_some, Option.getD_some, List.map_map]
      refine Prod.ext rfl ?_
      dsimp only
      rw [mapTake_eq_map _ (gate_arity_le arity_le_two cSum (List.getElem?_eq_getElem hk_sub))]
      refine List.map_congr_left fun w _ => ?_
      symm
      simp only [Function.comp_apply, compCodeWire, code_wiring, List.length_ofFn,
        List.length_nil, Nat.add_zero, hlen_pow]
      have hlen_p2 : cPow.code.2.length =
          2 + (V * V * (T + 1) + V * V * (T + 1)) := by simp [Circuit.code]
      by_cases hw : w < V * (T + 1)
      · simp only [hw, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ↓reduceDIte,
          Option.getD_some, hlen_p2, Fin.isLt]
        congr 1
        congr 1
        dsimp only [rowSelectSel]
        by_cases hs : start < V ∧ acceptRow (w / (T + 1)) = true
        · rw [ite_eq_left hs, dite_eq_left (show start < V ∧
              acceptRow (finProdFinEquiv.symm (⟨w, hw⟩ : Fin (V * (T + 1)))).1.val = true
              from hs)]
          simp only [Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val,
            finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
          exact congrArg (cPow.code.2[·]?) (by ring)
        · rw [ite_eq_right hs, dite_eq_right (show ¬ (start < V ∧
              acceptRow (finProdFinEquiv.symm (⟨w, hw⟩ : Fin (V * (T + 1)))).1.val = true)
              from hs)]
          rfl
      · simp only [hw, ↓reduceIte, hlen_p2,
          show ¬ 2 + (V * V * (T + 1) + V * V * (T + 1)) + (w - V * (T + 1)) <
            2 + (V * V * (T + 1) + V * V * (T + 1)) by omega,
          Nat.add_sub_cancel_left]
        omega
    · by_cases hk3 : k = cPow.size + cSum.size
      · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hk3, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hlen_pow,
          List.getElem?_append_right (by simp [hlen_sum]; omega)]
        simp only [List.length_map, hlen_sum, hk3, Nat.add_sub_cancel_left, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil,
          Prod.mk.injEq, true_and, List.cons.injEq, and_true]
        constructor <;> omega
      · simp only [hk1, hk2, hk3, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp [hlen_pow, hlen_sum]; omega)]
        rfl

/-- **Linear-workspace certificate for `gateCode`**: whenever `n`, `V`, `T`, `start`, `i`, the base
matrix bit-gate generator, and the row-acceptance predicate are computable within budget `Bs`,
`gateCode` is computable within budget `Bs`. -/
theorem gateCode_inSpace {n V T start i : α → ℕ}
    {baseBitGate : ℕ → ℕ → ℕ → ℕ → Op × List ℕ} {acceptRow : ℕ → ℕ → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
      (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
    (hT : ComputableInSpaceWithOutput T encIn encNat Bs)
      (hstart : ComputableInSpaceWithOutput start encIn encNat Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs)
    (hbase : ComputableInSpaceWithOutput
      (fun x => baseBitGate (n x) ((i x - 2) / 2 / V x) ((i x - 2) / 2 % V x) ((i x - 2) % 2))
      encIn encGate Bs)
    (hacc : ∀ {j}, ComputableInSpaceWithOutput j encIn encNat Bs →
      ComputableInSpaceWithOutput (fun x => acceptRow (n x) (j x)) encIn encBool Bs) :
    ComputableInSpaceWithOutput
      (fun x => gateCode (n x) (V x) (T x) (baseBitGate (n x)) (acceptRow (n x)) (start x) (i x))
      encIn encGate Bs := by
  obtain ⟨_, _, ⟨sPow, hsPow, hsPowEq⟩, ⟨gPow, hgPow, hgPowEq⟩, ⟨oPow, hoPow, hoPowEq⟩⟩ :=
    linearSpaceCode_powChain
  obtain ⟨_, _, ⟨sSum, hsSum, hsSumEq⟩, ⟨gSum, hgSum, hgSumEq⟩, ⟨oSum, hoSum, hoSumEq⟩⟩ :=
    Modular.linearSpaceCode_sumWords
  have hVT := budget_prod hV hT
  have hVW := budget_prod hV (budget_natAdd hT (budget_const 1))
  have hsP := budget_comp_linear hsPow hVT
  have hsS := budget_comp_linear hsSum hVW
  have hbaseLen : ComputableInSpaceWithOutput (fun x => 2 + 2 * V x * V x) encIn encNat Bs :=
    by space
  have hidx := budget_natSub hi hbaseLen
  have hgetD (g : α → Option (Op × List ℕ))
      (hg : ComputableInSpaceWithOutput g encIn (encSilentOption encGate) Bs) :
      ComputableInSpaceWithOutput (fun x => (g x).getD (Op.const false, [])) encIn encGate Bs :=
    (budget_comp_linear (optionElim (Op.const false, []) (of_inO ComputableInDegree.id'.inO_one))
      hg).of_enc_eq fun x => by cases g x <;> rfl
  have hpowG := hgetD _ (budget_comp_linear hgPow (budget_prod hVT hidx))
  have hpowShift := budget_prod (fst' hpowG)
    (budget_mapTake 2 (fun hw => budget_natAdd hn hw) (snd' hpowG))
  have hsumG := hgetD _ (budget_comp_linear hgSum (budget_prod hVW (budget_natSub hidx hsP)))
  let rowWire (x : α) (w : ℕ) : ℕ :=
    if w < V x * (T x + 1) then
      n x + oPow ((V x, T x),
        if start x < V x ∧ acceptRow (n x) (w / (T x + 1)) then
          2 + (start x * V x + w / (T x + 1)) * (T x + 1) + w % (T x + 1)
        else 0)
    else n x + (2 + 2 * V x * V x) + sPow (V x, T x) + (w - V x * (T x + 1))
  have hrowWire : ∀ {w : α → ℕ}, ComputableInSpaceWithOutput w encIn encNat Bs →
      ComputableInSpaceWithOutput (fun x => rowWire x (w x)) encIn encNat Bs := fun {w} hw => by
    have hW : ComputableInSpaceWithOutput (fun x => T x + 1) encIn encNat Bs := by space
    have hsel_t : ComputableInSpaceWithOutput
        (fun x => 2 + (start x * V x + w x / (T x + 1)) * (T x + 1) + w x % (T x + 1))
        encIn encNat Bs := by space
    have hsel : ComputableInSpaceWithOutput
        (fun x => if start x < V x ∧ acceptRow (n x) (w x / (T x + 1)) then
          2 + (start x * V x + w x / (T x + 1)) * (T x + 1) + w x % (T x + 1) else 0)
        encIn encNat Bs :=
      (budget_ite (budget_boolAnd (budget_natLt hstart hV) (hacc (budget_natDiv hw hW)))
        hsel_t (budget_const 0)).of_enc_eq fun _ => by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hfb : ComputableInSpaceWithOutput
        (fun x => n x + (2 + 2 * V x * V x) + sPow (V x, T x) + (w x - V x * (T x + 1)))
        encIn encNat Bs := by space
    exact (budget_ite (budget_natLt hw (budget_natMul hV hW))
      (budget_natAdd hn (budget_comp_linear hoPow (budget_prod hVT hsel)))
      hfb).of_enc_eq fun _ => by simp only [rowWire, decide_eq_true_eq]
  have hsumShift := budget_prod (fst' hsumG) (budget_mapTake 2 hrowWire (snd' hsumG))
  have hthresh := by
    have ho0 := budget_comp_linear hoSum (budget_prod hVW (budget_natSub hT (budget_const 1)))
    have ho1 := budget_comp_linear hoSum (budget_prod hVW hT)
    exact budget_prod (budget_const (encB := encOp) Op.or)
      (budget_cons (by space : ComputableInSpaceWithOutput
        (fun x => n x + (2 + 2 * V x * V x) + sPow (V x, T x) +
          (oSum ((V x, T x + 1), T x - 1) - V x * (T x + 1))) encIn encNat Bs)
        (budget_cons (by space : ComputableInSpaceWithOutput
          (fun x => n x + (2 + 2 * V x * V x) + sPow (V x, T x) +
            (oSum ((V x, T x + 1), T x) - V x * (T x + 1))) encIn encNat Bs)
          (budget_const [])))
  have hcore := budget_ite (encB := encGate) (budget_natLt hidx hsP) hpowShift
    (budget_ite (encB := encGate) (budget_natLt hidx (budget_natAdd hsP hsS)) hsumShift
      (budget_ite (encB := encGate) (budget_natEq hidx (budget_natAdd hsP hsS)) hthresh
        (budget_const (encB := encGate) (Op.const false, []))))
  refine (budget_ite (budget_natEq hi (budget_const 0))
      (budget_const (encB := encGate) (Op.const false, []))
      (budget_ite (budget_natEq hi (budget_const 1))
        (budget_const (encB := encGate) (Op.const true, []))
        (budget_ite (budget_natLt hi hbaseLen) hbase hcore))).of_enc_eq fun x =>
    congrArg encGate ?_
  dsimp only [gateCode]
  simp only [decide_eq_true_eq]
  by_cases h0 : i x = 0
  · simp [h0]
  by_cases h1 : i x = 1
  · simp [h1]
  by_cases h2 : i x < 2 + 2 * V x * V x
  · simp [h0, h1, h2]
  simp only [h0, h1, h2, ↓reduceIte, matPowCore, hsPowEq (V x, T x) trivial,
    hsSumEq (V x, T x + 1) trivial, hgPowEq (V x, T x) trivial, hgSumEq (V x, T x + 1) trivial,
    hoPowEq (V x, T x) trivial, hoSumEq (V x, T x + 1) trivial, rowWire]
  exact getD_code_fst_matPowCore (powChain (V x) (T x)) (Modular.sumWords (V x) (T x + 1))
    (Modular.gateOutputs_sumWords (V x) (T x + 1))

end Space

end Cslib.Circuits.Boolean.IntMatPow
