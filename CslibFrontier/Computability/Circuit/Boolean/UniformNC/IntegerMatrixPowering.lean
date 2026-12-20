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
  nlinarith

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

private theorem baseLayerGates_wf {n V : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hbase : BaseBitGateWf n V baseBitGate)
    {i : ℕ} (hi : i < (baseLayerGates V baseBitGate).length) :
    (baseLayerGates V baseBitGate)[i].2.length =
      signature.Arity (baseLayerGates V baseBitGate)[i].1 ∧
      ∀ w ∈ (baseLayerGates V baseBitGate)[i].2, w < n := by
  simp only [baseLayerGates, List.length_map, List.length_range] at hi
  simp only [baseLayerGates, List.getElem_map, List.getElem_range]
  split_ifs
  · exact ⟨rfl, fun _ h => by cases h⟩
  · exact ⟨rfl, fun _ h => by cases h⟩
  · have hi2 : 2 ≤ i := by omega
    have hV : 0 < V := by nlinarith
    have hrem : (i - 2) / 2 < V * V :=
      (Nat.div_lt_iff_lt_mul two_pos).mpr (Nat.sub_lt_left_of_lt_add hi2 (by nlinarith))
    exact hbase _ ((Nat.div_lt_iff_lt_mul hV).mpr hrem) _ (Nat.mod_lt _ hV) _
      (Nat.mod_lt _ two_pos)

private theorem isCodeFrom_baseLayerGates {n V : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hbase : BaseBitGateWf n V baseBitGate) :
    Program.IsCodeFrom signature n 0 (baseLayerGates V baseBitGate) :=
  Program.isCodeFrom_of_getElem fun i hi =>
    (baseLayerGates_wf hbase hi).imp id fun h w hw => (h w hw).trans_le (Nat.le_add_right n i)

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
    simp only [code_baseLayerCircuit, compCodeWire, List.length_ofFn, baseLayerGates,
      List.length_map, List.length_range, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hw : w < 2 + 2 * V * V
    · simp only [hw, ↓reduceIte, ↓reduceDIte, Option.getD_some]
    · simp only [hw, ↓reduceIte]
      omega
  have hout_core : (matPowCore V T start acceptRow).code.2 = [totalGates V T - 1] := by
    rw [matPowCore, code_comp, compCode, code_oneGate]
    set mid := ((Modular.sumWords V (T + 1)).comp
      (Circuit.wiring signature (rowSelectSel V T start acceptRow))).comp (powChain V T)
    have hlen : mid.code.2.length = T + 1 := by simp [Circuit.code]
    simp only [List.map_singleton, compCodeWire, hlen, lt_irrefl, ↓reduceIte, Nat.sub_self,
      Nat.add_zero]
    rw [Circuit.length_code_fst]
    simp only [mid, size_comp, size_wiring, totalGates]
    congr 1
    omega
  rw [matPowCircuit, code_comp, compCode]
  refine Prod.ext ?_ (by simp only [hout_core, List.map_singleton, hcw, outWire])
  have hlen_l : (baseLayerGates V baseBitGate).length = 2 + 2 * V * V := by simp [baseLayerGates]
  have hlen_r : (matPowCore V T start acceptRow).code.1.length =
      (powChain V T).size + (Modular.sumWords V (T + 1)).size + 1 := by
    rw [Circuit.length_code_fst]
    simp only [matPowCore, size_comp, size_oneGate, size_wiring]
    omega
  rw [show (baseLayerCircuit n V baseBitGate hbase).code.1 = baseLayerGates V baseBitGate from
    congrArg Prod.fst (code_baseLayerCircuit hbase)]
  refine List.ext_getElem
    (by simp only [List.length_append, List.length_map, List.length_range, hlen_l, hlen_r,
      totalGates]; omega) fun i hi _ => ?_
  simp only [List.length_append, List.length_map, hlen_l, hlen_r] at hi
  rw [List.getElem_map, List.getElem_range]
  by_cases hlt : i < 2 + 2 * V * V
  · rw [List.getElem_append_left (by omega)]
    simp only [baseLayerGates, List.getElem_map, List.getElem_range, gateCode]
    split_ifs <;> rfl
  · have hk_lt : i - (2 + 2 * V * V) < (matPowCore V T start acceptRow).code.1.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp only [hlen_l, List.getElem_map, gateCode, show i ≠ 0 by omega, show i ≠ 1 by omega, hlt,
      ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    exact Prod.ext rfl (List.map_congr_left fun w _ => hcw w)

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
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro i
  rw [Program.wireDepthsWith_one, ← wireDepthsCode_getD_toNat,
    show ((baseLayerCircuit n V baseBitGate hbase).outputs i).toNat = n + i.val by
      have h := congrArg (·[i.val]?) (congrArg Prod.snd (code_baseLayerCircuit hbase))
      simpa [Circuit.code] using h,
    show (baseLayerCircuit n V baseBitGate hbase).program.code = baseLayerGates V baseBitGate from
      congrArg Prod.fst (code_baseLayerCircuit hbase),
    wireDepthsCode]
  have hlen : i.val < (baseLayerGates V baseBitGate).length := by simp [baseLayerGates]
  have hget := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
    (by simpa only [List.length_replicate] using isCodeFrom_baseLayerGates hbase)
    (List.getElem?_eq_getElem hlen)
  rw [List.length_replicate] at hget
  rw [hget]
  simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
  refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
  rcases ha : (baseLayerGates V baseBitGate)[i.val].2[a.val]? with _ | u
  · exact le_rfl
  · have hlt := (baseLayerGates_wf hbase hlen).2 u (List.mem_of_getElem? ha)
    dsimp only [Option.elim]
    rw [getD_evalCode_of_lt _ _ _ _ (by simpa only [List.length_replicate] using hlt)]
    simp [hlt]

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
  have hcore : (matPowCore V T start acceptRow).depth ≤ (Nat.size T + 1) * stepD + 1 :=
    (depth_comp_le _ _).trans (by
      rw [depth_oneGate]
      have := (depth_comp_le _ (powChain V T)).trans (Nat.add_le_add hrow hchain)
      linarith)
  exact (depth_comp_le _ _).trans (by have := depth_baseLayerCircuit_le hbase; omega)

/-- Coarse polynomial upper bound on `totalGates V T` for `1 ≤ V`. -/
theorem totalGates_le {V T : ℕ} (hV : 1 ≤ V) :
    totalGates V T ≤ 200 * V ^ 3 * (T + 1) ^ 3 := by
  have hszT : ∀ t, 3 * Nat.size t ≤ 2 * (t + 1) := fun t => by
    induction t using Nat.strong_induction_on with | ind t ih =>
    rcases t with _ | _ | _ | t <;> try decide
    have hstep : Nat.size (t + 3) ≤ Nat.size ((t + 3) / 2) + 1 :=
      Nat.size_le.mpr (by have := Nat.lt_size_self ((t + 3) / 2); rw [pow_succ]; omega)
    have := ih ((t + 3) / 2) (by omega)
    change 3 * Nat.size (t + 3) ≤ 2 * (t + 3 + 1)
    omega
  set W := T + 1
  have hW : 1 ≤ W := Nat.succ_pos T
  have hdp := Modular.size_dotProduct_le hV hW
  have hsw := Modular.size_sumWords_le (k := V) hW
  have hmm : (Modular.matMul V W).size ≤ 72 * V ^ 3 * W ^ 2 := by
    rw [Modular.size_matMul]
    nlinarith only [hdp]
  have hchain3 : 3 * (powChain V T).size ≤ 292 * (V ^ 3 * W ^ 3) := by
    rw [powChain, size_comp, size_wiring, Nat.zero_add,
      size_stepChain _ (fun s _ => Modular.size_binPowStep ..)]
    have hstep :
        2 + (Modular.matMul V W).size + (Modular.matMul V W).size ≤ 146 * V ^ 3 * W ^ 2 := by
      have : 1 ≤ V ^ 3 * W ^ 2 := Nat.mul_pos (Nat.one_le_pow 3 V hV) (Nat.one_le_pow 2 W hW)
      nlinarith only [hmm, this]
    nlinarith only [Nat.mul_le_mul (show 3 * Nat.size T ≤ 2 * W from hszT T) hstep]
  have h1VW : 1 ≤ V ^ 3 * W ^ 3 := Nat.mul_pos (Nat.one_le_pow 3 V hV) (Nat.one_le_pow 3 W hW)
  have hVW : V * W ≤ V ^ 3 * W ^ 3 :=
    Nat.mul_le_mul (Nat.le_self_pow (by decide) V) (Nat.le_self_pow (by decide) W)
  have hW2 : W ^ 2 ≤ V ^ 3 * W ^ 3 :=
    (Nat.pow_le_pow_right hW (by decide)).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow 3 V hV))
  have hVV : V * V ≤ V ^ 3 * W ^ 3 := by
    simpa only [sq, mul_one] using Nat.mul_le_mul (Nat.pow_le_pow_right hV (by decide : 2 ≤ 3))
      (Nat.one_le_pow 3 W hW)
  unfold totalGates
  nlinarith only [hchain3, hsw, h1VW, hVW, hW2, hVV]

private def decodeNatMat (V W : ℕ) (x : BitString (V * V * W)) : Matrix (Fin V) (Fin V) ℕ :=
  Matrix.of fun r c => (BitString.equivFin W (BitString.block x (finProdFinEquiv (r, c))) : ℕ)

private theorem row_sum_pow_le {V : ℕ} {A : Matrix (Fin V) (Fin V) ℕ}
    (hrow : ∀ u : Fin V, ∑ v : Fin V, A u v ≤ 2) :
    ∀ t (u : Fin V), ∑ v : Fin V, (A ^ t) u v ≤ 2 ^ t := fun t => by
  induction t with
  | zero => intro u; simp [Matrix.one_apply]
  | succ t ih =>
    intro u
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ k : Fin V, ∑ v : Fin V, (A ^ t) u k * A k v
        = ∑ k : Fin V, (A ^ t) u k * ∑ v : Fin V, A k v :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ ≤ (∑ k : Fin V, (A ^ t) u k) * 2 := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hrow k)
      _ ≤ 2 ^ (t + 1) := by
            rw [pow_succ]
            exact Nat.mul_le_mul_right 2 (ih u)

private theorem decodeNatMat_idMat {V W : ℕ} (hW : 1 ≤ W) :
    decodeNatMat V W (![false, true] ∘ Modular.idMatSel V W) = 1 :=
  Matrix.ext fun r c => by
    simp only [decodeNatMat, Matrix.of_apply, Modular.val_block_idMat hW, Matrix.one_apply]

private theorem decodeNatMat_matMul_of_lt {V W : ℕ} {X Y : BitString (V * V * W)}
    {M₁ M₂ : Matrix (Fin V) (Fin V) ℕ} (hX : decodeNatMat V W X = M₁) (hY : decodeNatMat V W Y = M₂)
    (hlt : ∀ u v : Fin V, (M₁ * M₂) u v < 2 ^ W) :
    decodeNatMat V W ((Modular.matMul V W).eval interpretation (Fin.append X Y)) = M₁ * M₂ :=
  Matrix.ext fun u v => by
    simp only [decodeNatMat, Matrix.of_apply, Modular.val_block_eval_matMul]
    have hmul :
        (∑ k : Fin V, (BitString.equivFin W (BitString.block X (finProdFinEquiv (u, k))) : ℕ) *
          (BitString.equivFin W (BitString.block Y (finProdFinEquiv (k, v))) : ℕ)) =
        (M₁ * M₂) u v := by
      rw [← hX, ← hY, Matrix.mul_apply]
      rfl
    rw [hmul, Nat.mod_eq_of_lt (hlt u v)]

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
  let P₀ : BitString (V * V * W) := fun idx =>
    let uvl := finProdFinEquiv.symm idx
    if hl : uvl.2.val < 2 then
      let uv := finProdFinEquiv.symm uvl.1
      b0 (Fin.natAdd 2 ⟨(uv.1.val * V + uv.2.val) * 2 + uvl.2.val,
        powInitSel_mul_lt uv.1.isLt uv.2.isLt hl⟩)
    else false
  have hcast : ∀ b : Fin 2, b0 (Fin.castAdd (2 * V * V) b) = ![false, true] b :=
    Fin.cases hb0.1 (Fin.cases ((congrArg b0 (Fin.ext (by
      simp [Nat.mod_eq_of_lt (show 1 < 2 + 2 * V * V by omega)]))).trans hb0.2) fun i => i.elim0)
  have hinit : b0 ∘ powInitSel V W =
      Fin.append ![false, true] (Fin.append (![false, true] ∘ Modular.idMatSel V W) P₀) :=
    funext <| Fin.addCases (fun _ => by simp [powInitSel, hcast])
      (Fin.addCases (fun _ => by simp [powInitSel, hcast]) (fun _ => by
        simp only [Function.comp_apply, powInitSel, Fin.addCases_right, Fin.append_right, P₀]
        split_ifs <;> [rfl; exact hb0.1]))
  have hP₀ : decodeNatMat V W P₀ = A := Matrix.ext fun u v => by
    dsimp only [decodeNatMat, Matrix.of_apply, W]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    rw [BitString.val_equivFin_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ => by
        simp only [BitString.block_apply, P₀, Equiv.symm_apply_apply, Fin.val_succ,
          show ¬ i.val + 1 + 1 < 2 by omega, ↓reduceDIte, Bool.toNat_false, zero_mul]]
    simp only [BitString.block_apply, P₀, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_succ,
      Nat.zero_add, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceDIte, pow_zero, pow_one,
      mul_one, add_zero]
    linarith [hA u v]
  have hentry {t : ℕ} (ht : t ≤ T) (u v : Fin V) : (A ^ t) u v < 2 ^ W := by
    have := (Finset.single_le_sum (f := fun w => (A ^ t) u w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)).trans (row_sum_pow_le hrow t u)
    nat_log
  have hstep : ∀ s ≤ Nat.size T, ∃ Q P,
      (Circuit.stepChain (Modular.binPowStep V W (V * V * W) (Modular.matMul V W) T) s).eval
        interpretation
          (Fin.append ![false, true] (Fin.append (![false, true] ∘ Modular.idMatSel V W) P₀)) =
          Fin.append ![false, true] (Fin.append Q P) ∧
      decodeNatMat V W Q = A ^ (T % 2 ^ s) ∧
      (2 ^ s ≤ T → decodeNatMat V W P = A ^ (2 ^ s)) := fun s => by
    induction s with
    | zero => exact fun _ => ⟨![false, true] ∘ Modular.idMatSel V W, P₀, by simp [stepChain],
        by simp [decodeNatMat_idMat hW, Nat.mod_one], fun _ => by simpa using hP₀⟩
    | succ s ih =>
      intro hs
      obtain ⟨Q, P, heq, hQ, hP⟩ := ih (by omega)
      have hP_eq : decodeNatMat V W P = A ^ (2 ^ s) := hP (by nat_log)
      rw [eval_stepChain_succ, heq, Modular.eval_binPowStep]
      have hM : decodeNatMat V W
          (if T / 2 ^ s % 2 = 1 then P else ![false, true] ∘ Modular.idMatSel V W) =
          A ^ ((T / 2 ^ s % 2) * 2 ^ s) := by
        rcases Nat.mod_two_eq_zero_or_one (T / 2 ^ s) with h | h <;>
          simp [h, hP_eq, decodeNatMat_idMat hW]
      have hmod : A ^ (T % 2 ^ s) * A ^ (T / 2 ^ s % 2 * 2 ^ s) = A ^ (T % 2 ^ (s + 1)) := by
        rw [← pow_add, pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ s)]
      have hsq : A ^ (2 ^ s) * A ^ (2 ^ s) = A ^ (2 ^ (s + 1)) := by
        rw [← pow_add, ← two_mul, ← pow_succ']
      exact ⟨_, _, rfl,
        (decodeNatMat_matMul_of_lt hQ hM fun u v => hmod ▸ hentry (Nat.mod_le T _) u v).trans hmod,
        fun h2s1 =>
          (decodeNatMat_matMul_of_lt hP_eq hP_eq fun u v => hsq ▸ hentry h2s1 u v).trans hsq⟩
  obtain ⟨Q, P, heq, hQ, _⟩ := hstep (Nat.size T) le_rfl
  rw [powChain, eval_comp, eval_wiring, hinit, heq]
  exact ⟨Q, P, rfl, by rwa [Nat.mod_eq_of_lt (Nat.lt_size_self T)] at hQ⟩

private theorem or_top_two_bits_iff {T : ℕ} (hT : 1 ≤ T) (v : BitString (T + 1)) :
    (v ⟨T - 1, by omega⟩ || v ⟨T, by omega⟩) = true ↔
      2 ^ (T - 1) ≤ (BitString.equivFin (T + 1) v : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [BitString.val_equivFin_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlow : ∑ i : Fin k, (v i.castSucc.castSucc).toNat * 2 ^ i.val < 2 ^ k := by
    rw [← BitString.val_equivFin_eq_sum (fun i : Fin k => v i.castSucc.castSucc)]
    exact (BitString.equivFin k _).isLt
  have h1 : (⟨k.succ - 1, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := Fin.ext rfl
  have h2 : (⟨k.succ, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
  rw [h1, h2]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_sub_one, pow_succ']
  cases v (Fin.last k).castSucc <;> cases v (Fin.last (k + 1)) <;>
    simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, Bool.or_false,
      Bool.or_true, Bool.false_eq_true, false_iff, true_iff, not_le] <;> omega

private theorem eval_baseLayerCircuit {n V : ℕ} {baseBitGate : ℕ → ℕ → ℕ → Op × List ℕ}
    (hbase : BaseBitGateWf n V baseBitGate) (x : BitString n) (i : Fin (2 + 2 * V * V)) :
    (baseLayerCircuit n V baseBitGate hbase).eval interpretation x i =
      if i.val = 0 then false
      else if i.val = 1 then true
      else baseGateEval x
        (baseBitGate ((i.val - 2) / 2 / V) ((i.val - 2) / 2 % V) ((i.val - 2) % 2)) := by
  rw [Circuit.eval_eq_getD _ interpretation false x i,
    show ((baseLayerCircuit n V baseBitGate hbase).outputs i).toNat = n + i.val by
      have h := congrArg (·[i.val]?) (congrArg Prod.snd (code_baseLayerCircuit hbase))
      simpa [Circuit.code] using h,
    congrArg Prod.fst (code_baseLayerCircuit hbase)]
  have hlen : i.val < (baseLayerGates V baseBitGate).length := by simp [baseLayerGates]
  have hget := getD_evalCode interpretation false (List.ofFn x)
    (by simpa only [List.length_ofFn] using isCodeFrom_baseLayerGates hbase)
    (List.getElem?_eq_getElem hlen)
  rw [List.length_ofFn] at hget
  obtain ⟨har, hlt⟩ := baseLayerGates_wf hbase hlen
  have hbe : (evalCode interpretation false (List.ofFn x) (baseLayerGates V baseBitGate)).getD
      (n + i.val) false = baseGateEval x (baseLayerGates V baseBitGate)[i.val] :=
    hget.trans <| congrArg (interpretation _) <| funext fun a => by
      have ha : a.val < (baseLayerGates V baseBitGate)[i.val].2.length :=
        har.symm.subst (motive := fun n => a.val < n) a.isLt
      rw [List.getElem?_eq_getElem ha]
      exact getD_evalCode_of_lt interpretation false (List.ofFn x) _
        (by simpa only [List.length_ofFn] using hlt _ (List.getElem_mem ha))
  rw [hbe]
  simp only [baseLayerGates, List.getElem_map, List.getElem_range]
  split_ifs <;> rfl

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
  have hbit (u v : Fin V) (b : ℕ) (hb : b < 2) :
      b0 (Fin.natAdd 2 ⟨(u.val * V + v.val) * 2 + b, powInitSel_mul_lt u.isLt v.isLt hb⟩) =
        baseGateEval x (baseBitGate u.val v.val b) := by
    simp only [b0, eval_baseLayerCircuit, Fin.val_natAdd,
      show 2 + ((u.val * V + v.val) * 2 + b) ≠ 0 by omega,
      show 2 + ((u.val * V + v.val) * 2 + b) ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      show ((u.val * V + v.val) * 2 + b) / 2 = u.val * V + v.val by omega,
      show ((u.val * V + v.val) * 2 + b) % 2 = b by omega,
      Nat.mul_add_div_of_lt _ v.isLt, Nat.mul_add_mod_of_lt v.isLt]
  obtain ⟨Q, P, hpow, hQ⟩ := eval_powChain_eq (A := A) hT hrow b0
    ⟨by simpa [b0] using eval_baseLayerCircuit hbase x 0,
     by simpa [b0, Nat.mod_eq_of_lt (show 1 < 2 + 2 * V * V by nlinarith)]
        using eval_baseLayerCircuit hbase x 1⟩
    fun u v => by
      simpa only [Nat.add_zero, A, Matrix.of_apply] using congrArg₂ (·.toNat + 2 * ·.toNat)
        (hbit u v 0 two_pos) (hbit u v 1 (by decide))
  rw [matPowCircuit, eval_comp, matPowCore, eval_comp, eval_comp, eval_comp, eval_wiring, hpow,
    eval_oneGate]
  simp only [interpretation, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    or_top_two_bits_iff hT, Modular.val_eval_sumWords]
  have hsum_eq : ∑ v : Fin V, (BitString.equivFin (T + 1)
      (BitString.block (Fin.append ![false, true] (Fin.append Q P) ∘
        rowSelectSel V T start acceptRow) v) : ℕ) =
      ∑ v : Fin V, if acceptRow v.val then (A ^ T) ⟨start, hstart⟩ v else 0 :=
    Finset.sum_congr rfl fun v _ => by
      split_ifs with hacc
      · rw [← congrFun (congrFun hQ ⟨start, hstart⟩) v]
        exact congrArg (fun b => (BitString.equivFin (T + 1) b : ℕ)) (funext fun _ => by
          simp [BitString.block_apply, rowSelectSel, hstart, hacc, -Fin.natAdd_eq_addNat])
      · rw [show BitString.block _ v = fun _ => false from funext fun _ => by
            simp [BitString.block_apply, rowSelectSel, hacc], BitString.val_equivFin_false]
  rw [hsum_eq, Nat.mod_eq_of_lt <|
    (Finset.sum_le_sum fun v _ => by split_ifs <;> omega).trans_lt <|
      (row_sum_pow_le (A := A) hrow T ⟨start, hstart⟩).trans_lt
        (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self T))]

/-! ### Linear-workspace certificates -/

section Space

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem linearSpaceCode_powChain :
    LinearSpaceCode (fun p : ℕ × ℕ => powChain p.1 p.2) (encProd encNat encNat) encOp :=
  LinearSpaceCodeOn.comp arity_le_two
    (Modular.linearSpaceCodeOn_binPowChain (P := fun _ : ℕ × ℕ => True)
      (enc := encProd encNat encNat) (m := fun p => p.1) (W := fun p => p.2 + 1)
      (L := fun p => p.1 * p.1 * (p.2 + 1)) (exp := fun p => p.2) (steps := fun p => Nat.size p.2)
      (by space) (by space) (by space) (by space)
      (Modular.linearSpaceCode_matMul.comp_param (f := fun p : ℕ × ℕ => (p.1, p.2 + 1))
        (by space) (fun _ _ => trivial))
      (fun p _ => Modular.gateOutputs_matMul p.1 (p.2 + 1)))
    (LinearSpaceCodeOn.wiring (σ := signature) (enc := encProd encNat encNat)
      (encOp := encOp) (P := fun _ => True) (fun p _ => powInitSel p.1 (p.2 + 1))
      (by space) (by space)
      (fun q =>
        let V := q.1.1; let W := q.1.2 + 1
        if q.2 < 2 then q.2
        else if q.2 < 2 + V * V * W then
          let t := q.2 - 2
          if t / W / V = t / W % V ∧ t % W = 0 then 1 else 0
        else
          let t := q.2 - 2 - V * V * W
          if t % W < 2 then 2 + (t / W / V * V + t / W % V) * 2 + t % W else 0)
      (by space)
      (fun p _ => Fin.addCases (fun b => by simp [powInitSel, b.isLt])
        (Fin.addCases
          (fun a => by
            simp only [powInitSel, Fin.addCases_right, Fin.addCases_left, Fin.val_natAdd,
              Fin.val_castAdd, Modular.idMatSel, Fin.ext_iff, finProdFinEquiv_symm_apply,
              Fin.coe_divNat, Fin.coe_modNat, ite_eq_right (show ¬ 2 + a.val < 2 by omega),
              ite_eq_left (show 2 + a.val < 2 + p.1 * p.1 * (p.2 + 1) by omega),
              Nat.add_sub_cancel_left]
            split_ifs <;> rfl)
          (fun b => by
            simp only [powInitSel, Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv_symm_apply,
              Fin.coe_divNat, Fin.coe_modNat,
              ite_eq_right (show ¬ 2 + (p.1 * p.1 * (p.2 + 1) + b.val) < 2 by omega),
              ite_eq_right (show ¬ 2 + (p.1 * p.1 * (p.2 + 1) + b.val) < 2 + p.1 * p.1 * (p.2 + 1)
                by omega),
              show 2 + (p.1 * p.1 * (p.2 + 1) + b.val) - 2 - p.1 * p.1 * (p.2 + 1) = b.val by omega]
            split_ifs
            · simp only [Fin.val_natAdd]
              omega
            · rfl))))

/-- Computing `totalGates (V x) (T x)` preserves a space budget. -/
theorem totalGates_inSpace {V T : α → ℕ}
    (hV : ComputableInSpaceWithOutput V encIn encNat Bs)
      (hT : ComputableInSpaceWithOutput T encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => totalGates (V x) (T x)) encIn encNat Bs := by
  obtain ⟨sPow, hsPow, hsPowEq⟩ := linearSpaceCode_powChain.size_inSpace
  obtain ⟨sSum, hsSum, hsSumEq⟩ := Modular.linearSpaceCode_sumWords.size_inSpace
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
  have hlen_p2 : cPow.code.2.length = 2 + (V * V * (T + 1) + V * V * (T + 1)) := by
    simp [Circuit.code]
  set sel := Circuit.wiring signature (rowSelectSel V T start acceptRow)
  set mid := (cSum.comp sel).comp cPow
  have hmid_out (l : ℕ) (hl : l < T + 1) :
      mid.code.2.getD l 0 = 2 + 2 * V * V + cPow.size + (cSum.code.2.getD l 0 - V * (T + 1)) := by
    have hge := hcSum.getD_ge hl
    have hlen_s2 : l < cSum.code.2.length := by simp [Circuit.code, hl]
    simp only [mid, sel, code_comp, compCode, code_wiring, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlen_s2, Option.map_some, Option.getD_some,
      compCodeWire, List.length_ofFn, List.length_nil, Nat.add_zero, hlen_p2, hlen_pow] at hge ⊢
    split_ifs <;> omega
  have hmid_fst : mid.code.1 = cPow.code.1 ++
      (cSum.code.1.map fun g => (g.1, g.2.map fun w =>
        compCodeWire (2 + 2 * V * V) cPow.code
          (compCodeWire (2 + (V * V * (T + 1) + V * V * (T + 1))) sel.code w))) := by
    simp only [mid, code_comp, compCode, sel, code_wiring, List.nil_append, List.map_map,
      Function.comp_def]
  dsimp only
  rw [code_comp, compCode, code_oneGate, hmid_fst, List.append_assoc]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons, List.map_nil, compCodeWire,
    show mid.code.2.length = T + 1 by simp [Circuit.code], show T - 1 < T + 1 by omega,
    show T < T + 1 by omega, ↓reduceIte, hmid_out (T - 1) (by omega), hmid_out T (by omega),
    List.getD_eq_getElem?_getD]
  split_ifs with hk1 hk2 hk3
  · have hk_lt : k < cPow.code.1.length := by omega
    simp only [List.getElem?_append_left hk_lt, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    exact Prod.ext rfl
      (mapTake_eq_map _ (gate_arity_le arity_le_two cPow (List.getElem?_eq_getElem hk_lt))).symm
  · have hk_sub : k - cPow.size < cSum.code.1.length := by omega
    rw [List.getElem?_append_right (by omega), hlen_pow,
      List.getElem?_append_left (by simp [hlen_sum]; omega), List.getElem?_map,
      List.getElem?_eq_getElem hk_sub]
    simp only [Option.map_some, Option.getD_some, List.map_map]
    refine Prod.ext rfl (Eq.symm ?_)
    rw [mapTake_eq_map _ (gate_arity_le arity_le_two cSum (List.getElem?_eq_getElem hk_sub))]
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_apply, sel, code_wiring, List.length_ofFn, List.length_nil,
      Nat.add_zero, hlen_p2]
    by_cases hw : w < V * (T + 1)
    · simp only [hw, ↓reduceIte, List.getElem?_ofFn, ↓reduceDIte, Option.getD_some, Fin.isLt,
        rowSelectSel, finProdFinEquiv_symm_apply, Fin.coe_divNat]
      congr 2
      split_ifs
      · simp only [Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val,
          Fin.coe_divNat, Fin.coe_modNat]
        exact congrArg (cPow.code.2[·]?) (by ring)
      · rfl
    · simp only [hw, ↓reduceIte]
      split_ifs <;> omega
  · rw [List.getElem?_append_right (by omega), hlen_pow,
      List.getElem?_append_right (by simp [hlen_sum]; omega)]
    simp only [List.length_map, hlen_sum, hk3, Nat.add_sub_cancel_left, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil,
      Prod.mk.injEq, true_and, List.cons.injEq, and_true]
    constructor <;> omega
  · rw [List.getElem?_eq_none (by simp [hlen_pow, hlen_sum]; omega)]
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
  have hgetD {g : α → Option (Op × List ℕ)}
      (hg : ComputableInSpaceWithOutput g encIn (encSilentOption encGate) Bs) :
      ComputableInSpaceWithOutput (fun x => (g x).getD (Op.const false, [])) encIn encGate Bs :=
    (budget_comp_linear (optionElim (Op.const false, []) (of_inO ComputableInDegree.id'.inO_one))
      hg).of_enc_eq fun x => by cases g x <;> rfl
  have hpowG : ComputableInSpaceWithOutput
      (fun x => (gPow ((V x, T x), i x - (2 + 2 * V x * V x))).getD (Op.const false, []))
      encIn encGate Bs := hgetD (by space)
  have hsumG : ComputableInSpaceWithOutput
      (fun x => (gSum ((V x, T x + 1), i x - (2 + 2 * V x * V x) - sPow (V x, T x))).getD
        (Op.const false, [])) encIn encGate Bs := hgetD (by space)
  let rowWire (x : α) (w : ℕ) : ℕ :=
    if w < V x * (T x + 1) then
      n x + oPow ((V x, T x),
        if start x < V x ∧ acceptRow (n x) (w / (T x + 1)) then
          2 + (start x * V x + w / (T x + 1)) * (T x + 1) + w % (T x + 1)
        else 0)
    else n x + (2 + 2 * V x * V x) + sPow (V x, T x) + (w - V x * (T x + 1))
  have hrowWire {w : α → ℕ} (hw : ComputableInSpaceWithOutput w encIn encNat Bs) :
      ComputableInSpaceWithOutput (fun x => rowWire x (w x)) encIn encNat Bs := by
    have := hacc (j := fun x => w x / (T x + 1)) (by space)
    space [rowWire]
  have := budget_mapTake 2 (budget_natAdd hn) (snd' hpowG)
  have := budget_mapTake 2 hrowWire (snd' hsumG)
  let core (x : α) : Op × List ℕ :=
    let k := i x - (2 + 2 * V x * V x)
    if k < sPow (V x, T x) then
      let g' := (gPow ((V x, T x), k)).getD (Op.const false, [])
      (g'.1, mapTake 2 (fun w => n x + w) g'.2)
    else if k < sPow (V x, T x) + sSum (V x, T x + 1) then
      let g' := (gSum ((V x, T x + 1), k - sPow (V x, T x))).getD (Op.const false, [])
      (g'.1, mapTake 2 (rowWire x) g'.2)
    else if k = sPow (V x, T x) + sSum (V x, T x + 1) then
      let base := n x + (2 + 2 * V x * V x) + sPow (V x, T x)
      (Op.or, [base + (oSum ((V x, T x + 1), T x - 1) - V x * (T x + 1)),
        base + (oSum ((V x, T x + 1), T x) - V x * (T x + 1))])
    else (Op.const false, [])
  refine (by space [core] : ComputableInSpaceWithOutput (fun x =>
      if i x = 0 then (Op.const false, [])
      else if i x = 1 then (Op.const true, [])
      else if i x < 2 + 2 * V x * V x then
        baseBitGate (n x) ((i x - 2) / 2 / V x) ((i x - 2) / 2 % V x) ((i x - 2) % 2)
      else core x) encIn encGate Bs).of_enc_eq fun x => congrArg encGate ?_
  dsimp only [gateCode]
  split_ifs <;> try rfl
  simp only [core, matPowCore, hsPowEq (V x, T x) trivial, hsSumEq (V x, T x + 1) trivial,
    hgPowEq (V x, T x) trivial, hgSumEq (V x, T x + 1) trivial,
    hoPowEq (V x, T x) trivial, hoSumEq (V x, T x + 1) trivial, rowWire]
  exact getD_code_fst_matPowCore (powChain (V x) (T x)) (Modular.sumWords (V x) (T x + 1))
    (Modular.gateOutputs_sumWords (V x) (T x + 1))

end Space

end Cslib.Circuits.Boolean.IntMatPow
