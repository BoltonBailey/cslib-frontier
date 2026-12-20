/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkIndex
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TruncatedPolyTime
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntryPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Tactic.PolyTime

/-!
# Computing the incidence network of one degree array

The input to a contraction in Lemma D.2 of [OpenAI2026ETH] (pp. 55–56) consists of the
precision, truncation order, number of rows and a described network. Building it requires
enumerating the incidences of each group pair, calculating the widths and offsets of wire
blocks, and writing the tests, variables, ports and padding into the row and column descriptors.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.ForMathlib.Nat (ceilQuarter)

variable {α : Type} {input : α ↪ List Bool}

attribute [local fun_prop] unary_ceilQuarter

@[local fun_prop]
private theorem unary_sum_pt {l : α → List ℕ}
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun x => (l x).sum) input encUnary :=
  unary_sum.comp hl

@[local fun_prop]
private theorem arrayOfIndex_pt {J K i : α → ℕ}
    (hJ : ComputableInPolyTime J input encUnary)
    (hK : ComputableInPolyTime K input encUnary)
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun x => arrayOfIndex (J x) (K x) (i x)) input (encList encUnary) :=
  arrayOfIndex_polyTime.comp (g := fun x => ((J x, K x), i x)) (by polytime)

@[local fun_prop]
private theorem residueClass_pt {J m g : α → ℕ}
    (hJ : ComputableInPolyTime J input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun x => List.residueClass (J x) (m x) (g x)) input
      (encList encUnary) := by
  polytime [List.residueClass]

private theorem residueClass_bin_pt {J m g : α → ℕ}
    (hJ : ComputableInPolyTime J input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun x => List.residueClass (J x) (m x) (g x)) input
      (encList encNat) := by
  simpa only [Function.comp_def, List.map_id_fun', id_eq] using
    (map unary_to_binary).comp (residueClass_pt hJ hm hg)

@[local fun_prop]
private theorem pairInc_pt {J g h : α → ℕ} {sys : α → List (List (List ℕ))}
    (hJ : ComputableInPolyTime J input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun x => pairInc (J x) (sys x) (g x) (h x)) input encIncidences := by
  have := computableInPolyTime_equationVars
  have hmod : ComputableInPolyTime
      (fun q : (α × ℕ × ℕ) × ℕ => decide (q.2 % J q.1.1 = h q.1.1))
      (encProd (encProd input (encProd encUnary encUnary)) encNat) encBool :=
    (binary_mod' (snd _ _) (unary_to_binary.comp (by polytime))).decide_eq'
      (unary_to_binary.comp (by polytime))
  polytime [pairInc, encIncidences]

@[local fun_prop]
private theorem blockWidth_pt {J b : α → ℕ} {sys : α → List (List (List ℕ))} {d : α → List ℕ}
    (hJ : ComputableInPolyTime J input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hd : ComputableInPolyTime d input (encList encUnary))
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => blockWidth (J x) (sys x) (d x) (b x)) input encUnary :=
  blockWires_polyTime.comp (by polytime : ComputableInPolyTime
    (fun x => Block.mk (pairInc (J x) (sys x) (b x / J x) (b x % J x))
      ((d x).getD ((b x / J x) * J x + b x % J x) 0)) input encBlock)

@[local fun_prop]
private theorem blockRange_pt {J b : α → ℕ} {sys : α → List (List (List ℕ))} {d : α → List ℕ}
    (hJ : ComputableInPolyTime J input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hd : ComputableInPolyTime d input (encList encUnary))
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => List.blockRange (blockWidth (J x) (sys x) (d x)) (b x))
      input (encList encNat) := by
  simp only [List.blockRange, List.range'_eq_map_range]
  polytime [List.blockStart]

private theorem padRow_pt {e : α → ℕ} (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun x => padRow (e x)) input (DescribedNetwork.encVertex encDesc) := by
  polytime [padRow]

private theorem padCol_pt {e : α → ℕ} (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun x => padCol (e x)) input (DescribedNetwork.encVertex encDesc) := by
  polytime [padCol]

/-- Construct the entire input to one truncated contraction in polynomial time, including
the wire lists, grouped equations, variable descriptors, and any required padding. The index
is binary and the degree cap and number of variables are unary. -/
theorem indexedNetwork_polyTime {K n i : α → ℕ} {sys : α → List (List (List ℕ))}
    (hK : ComputableInPolyTime K input encUnary) (hn : ComputableInPolyTime n input encUnary)
    (hsys : ComputableInPolyTime sys input encSparseSystem)
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun x => indexedNetwork (K x) (n x) (sys x) (i x))
      input (encTrunc encDesc) := by
  have := unary_clog_const 2
  have hmk : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ × Desc) => (⟨p.1, p.2⟩ : DescribedNetwork Desc))
      (encProd encUnary (encList (DescribedNetwork.encVertex encDesc)))
      (DescribedNetwork.encDescribed encDesc) := of_eq fun _ => rfl
  have hlive : ComputableInPolyTime (fun x => live (ceilQuarter (n x)) (K x)
      (arrayOfIndex (ceilQuarter (n x)) (K x) (i x))) input encBool := by polytime [live]
  have hmain : ComputableInPolyTime
      (fun x => mainWires (ceilQuarter (n x)) (K x) (sys x)
        (arrayOfIndex (ceilQuarter (n x)) (K x) (i x))) input encUnary := by
    polytime [mainWires, numWires, List.blockStart]
  have he := unary_add' (hmain.comp (fst input encUnary)) (snd input encUnary)
  have _ : ComputableInPolyTime
      (fun x => rows (n x + 1) (n x + 1) (ceilQuarter (n x)) (K x) (sizeParam (n x)) (sys x)
        (arrayOfIndex (ceilQuarter (n x)) (K x) (i x)))
      input (encList (DescribedNetwork.encVertex encDesc)) :=
    (hlive.ite' (mapWithInput (encA := encUnary) (by polytime)
      (by polytime [rowVertex, rowPorts, rowBlocks])) (const [deadRow])).listAppend'
      (mapWithInput (encA := encUnary) (by polytime [sizeParam]) (padRow_pt he))
  have _ : ComputableInPolyTime
      (fun x => cols (n x + 1) (ceilQuarter (n x)) (K x) (sizeParam (n x)) (n x) (sys x)
        (arrayOfIndex (ceilQuarter (n x)) (K x) (i x)))
      input (encList (DescribedNetwork.encVertex encDesc)) :=
    (hlive.ite' (mapWithInput (encA := encUnary) (by polytime) (by
      have _ := residueClass_bin_pt (input := encProd input encUnary)
        (J := fun p => ceilQuarter (n p.1)) (m := fun p => n p.1)
        (by polytime) (by polytime) (snd input encUnary)
      polytime [colVertex, colPorts, colBlocks])) (const [])).listAppend'
      (mapWithInput (encA := encUnary) (by polytime [sizeParam]) (padCol_pt he))
  have _ : ComputableInPolyTime
      (fun x => (lemmaNetwork (K x) (n x) (sys x)
        (arrayOfIndex (ceilQuarter (n x)) (K x) (i x))).2)
      input (DescribedNetwork.encDescribed encDesc) :=
    hmk.comp (g := fun x =>
      let nd := (lemmaNetwork (K x) (n x) (sys x)
        (arrayOfIndex (ceilQuarter (n x)) (K x) (i x))).2
      (nd.numEdges, nd.vertices)) (by polytime [lemmaNetwork, network, sizeParam])
  polytime [indexedNetwork, lemmaNetwork, network, encTrunc]

end Cslib.Circuits.Frontier.IncidenceNetwork
