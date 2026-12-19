/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1.Defs

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1.Eval
import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Tactic.Space

/-!
# Venkateswaran's theorem: `LogCFL = L`-uniform `SAC¹`

H. Venkateswaran ([Venkateswaran1991]) characterized `LogCFL` (defined in
`CslibFrontier.Computability.Complexity.Classes.LogCFL` via Sudborough's `AuxPDA(O(log n), poly)`
characterization [Sudborough1978], cf. [Vollmer1999]) as the class of languages decided
by `L`-uniform polynomial-size, `O(log n)`-depth semi-unbounded fan-in negation-normal Boolean
circuits (`LogspaceUniformSAC 1`), refining the `L`-uniform `LogCFL ⊆ LogspaceUniformAC 1` and
`LogCFL ⊆ LogspaceUniformNC 2` inclusions of
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL` into the exact chain
`NL ⊆ LogCFL = LogspaceUniformSAC 1 ⊆ LogspaceUniformAC 1 ⊆ LogspaceUniformNC 2`
[Vollmer1999].

## Mathematical faithfulness

In `Unbounded.signature`, allowing `.not` gates above unbounded `.or` gates would simulate
unbounded `.and` gates via De Morgan's law (`¬(⋁_i ¬x_i) = ⋀_i x_i`), collapsing
`LogspaceUniformSAC 1` to `LogspaceUniformAC 1`. Accordingly, `Circuit.IsSemiUnboundedNNF` enforces
BOTH:
1. every `.and m` gate has fan-in `m ≤ 2`, and
2. every `.not` gate reads an input wire `.input i` directly (negation-normal form with negations
   solely at the leaves).

## Main definitions

* `Cslib.Circuits.Circuit.IsSemiUnboundedNNF`: semi-unbounded negation-normal form for circuits
  over `Unbounded.signature` (defined in `VenkateswaranSAC1.Defs`).
* `Cslib.Circuits.Boolean.LogspaceUniformSAC`: `L`-uniform `SACⁱ`, `O((⌊log₂ n⌋ + 1) ^ i)`-depth
  semi-unbounded NNF circuits (`Unbounded.encCircuit 1`; polynomial size follows from logspace
  uniformity).

## Main results

* `Cslib.Circuits.Boolean.LogspaceUniformSAC_subset_LogspaceUniformAC`:
  `LogspaceUniformSAC i ⊆ LogspaceUniformAC i`.
* `Cslib.Circuits.Boolean.LogCFL_eq_LogspaceUniformSAC_one`:
  `LogCFL encBits = LogspaceUniformSAC 1`.
* `Cslib.Circuits.Boolean.NL_subset_LogspaceUniformSAC_one`:
  `NL encBits ⊆ LogspaceUniformSAC 1`.

## References

* [H. Venkateswaran, *Properties that characterize LOGCFL*, J. Comput. Syst. Sci. 43(2):380–404,
  1991][Venkateswaran1991]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free languages*,
  JACM 25(3):405–414, 1978][Sudborough1978]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Complexity VenkateswaranSAC1
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- **`L`-uniform `SACⁱ`**: `O((⌊log₂ n⌋ + 1) ^ i)`-depth semi-unbounded negation-normal
circuits whose binary circuit description `1^n ↦ ⟨n, C n⟩` is computable in deterministic
logarithmic space (`Circuit.IsLogspaceUniform Unbounded.encOp`, which automatically implies
polynomial size via `Circuit.IsLogspaceUniform.polynomiallyBounded_size`)
[Venkateswaran1991], [Vollmer1999]. -/
@[expose] public def LogspaceUniformSAC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.signature n 1),
    Circuit.IsLogspaceUniform Unbounded.encOp C ∧
    ∃ c, ∀ n, (C n).IsSemiUnboundedNNF ∧
      (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
      (C n).depth ≤ c * (Nat.log 2 n + 1) ^ i}

/-- **`L`-uniform `SACⁱ ⊆ ACⁱ`**: forgetting the semi-unbounded NNF restriction embeds
`LogspaceUniformSAC i` directly into `LogspaceUniformAC i`. -/
public theorem LogspaceUniformSAC_subset_LogspaceUniformAC (i : ℕ) :
    LogspaceUniformSAC i ⊆ LogspaceUniformAC i := by
  rintro L ⟨C, hgen, c, hC⟩
  exact ⟨C, hgen, c, fun n =>
    let ⟨_, hcomp, hdep⟩ := hC n
    ⟨hcomp, hdep⟩⟩

/-- **Venkateswaran (1991), upper bound (`LogCFL ⊆ L`-uniform `SAC¹`)**
([Venkateswaran1991], [Vollmer1999]): every language decided by
a logarithmic-space, polynomial-time `AuxPDA` is decided by an `L`-uniform family of
polynomial-size, `O(log n)`-depth semi-unbounded negation-normal circuits. -/
private theorem LogCFL_subset_LogspaceUniformSAC_one : LogCFL encBits ⊆ LogspaceUniformSAC 1 := by
  intro L hL
  obtain ⟨C, hgen, c, hC⟩ := BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL hL
  exact ⟨C, hgen, c, fun n =>
    let ⟨hnnf, hcomp, hdep⟩ := hC n
    ⟨hnnf, hcomp, by simpa only [pow_one] using hdep⟩⟩

/-- **`NL ⊆ L`-uniform `SAC¹`**: composing `NL ⊆ LogCFL` with `LogCFL ⊆ LogspaceUniformSAC 1`. -/
public theorem NL_subset_LogspaceUniformSAC_one : NL encBits ⊆ LogspaceUniformSAC 1 :=
  NL_subset_LogCFL.trans LogCFL_subset_LogspaceUniformSAC_one

/-- **Venkateswaran (1991), lower bound (`L`-uniform `SAC¹ ⊆ LogCFL`)**
([Venkateswaran1991], [Vollmer1999]): every language decided by
an `L`-uniform family of polynomial-size, `O(log n)`-depth semi-unbounded negation-normal circuits
is decided by a logarithmic-space, polynomial-time `AuxPDA` (hence lies in `LogCFL encBits`). -/
private theorem LogspaceUniformSAC_one_subset_LogCFL : LogspaceUniformSAC 1 ⊆ LogCFL encBits := by
  rintro L ⟨C, hgen, c, hC⟩
  let f : List Bool → List Bool × Σ n, Circuit Unbounded.signature n 1 :=
    fun x => (x, ⟨x.length, C x.length⟩)
  have hlenUnary : ComputableInLogSpace (fun x : List Bool => x.length) encBits encUnary :=
    (ComputableInLogSpace.bitsMap (fun _ => true)).congr fun x => by
      simp [encUnary_apply, encBits_apply]
  have hf : ComputableInLogSpace f encBits (encProd encBits (Unbounded.encCircuit 1)) :=
    ComputableInLogSpace.pair .id (hgen.comp hlenUnary)
  let D₀ (x : List Bool) : ℕ := c * (Nat.size x.length + 1)
  let B (x : List Bool) : ℕ := 4 * (sacInput x (C x.length)).length + 2 * D₀ x + 20
  obtain ⟨hdepth_le, hB_poly, h2pow_poly⟩ :=
    sacEval_poly_bounds (C := C) (c := c) hf.polyBounded_length
  have hspec (x : List Bool) :=
    let ⟨hnnf, _, hdep⟩ := hC x.length
    sacEval_full_spec (x := x) (C := C x.length) (c := c) hnnf
      (hdepth_le x (by simpa only [pow_one] using hdep))
  have hsize : ∃ cS, ∀ x s stk,
      sacEvalMachine.Reachable (encProd encBits (Unbounded.encCircuit 1) (f x))
        (sacEvalStart c x) s stk → (eSacEval s).length ≤ cS * (Nat.log2 x.length + 1) := by
    obtain ⟨CB, dB, hB_le⟩ := hB_poly.exists_le
    refine ⟨22 * (Nat.size (CB + 1) + dB) + 20, fun x s stk hreach => ?_⟩
    have hbd : SacBounded (B x) s := (hspec x).bounded s stk hreach.reachFrom
    have hlen_s := length_eSacEval_le hbd
    have hlen_B : (encNat (B x)).length ≤ (Nat.size (CB + 1) + dB) * (Nat.log2 x.length + 1) := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hpos : 0 < (x.length + 1) ^ dB := Nat.pow_pos (Nat.succ_pos _)
      have hn : (x.length + 1) ^ dB ≤ 2 ^ (dB * (Nat.log2 x.length + 1)) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_log2_self dB
      calc B x ≤ CB * (x.length + 1) ^ dB := hB_le x
        _ < (CB + 1) * (x.length + 1) ^ dB := by nlinarith
        _ < 2 ^ Nat.size (CB + 1) * 2 ^ (dB * (Nat.log2 x.length + 1)) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hn (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.size (CB + 1) + dB * (Nat.log2 x.length + 1)) := (pow_add ..).symm
        _ ≤ 2 ^ ((Nat.size (CB + 1) + dB) * (Nat.log2 x.length + 1)) :=
            Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.succ_pos (Nat.log2 x.length)])
    have hL : 1 ≤ Nat.log2 x.length + 1 := Nat.succ_pos _
    nlinarith
  have hdec (x : List Bool) :
      x ∈ L ↔ 0 < sacEvalMachine.countAccept (encProd encBits (Unbounded.encCircuit 1) (f x))
        ((2 ^ (D₀ x + 1) + 2) * B x) (sacEvalStart c x) [] := by
    refine Iff.trans ?_ (hspec x).accept_pos_iff.symm
    let bx : BitString x.length := fun i => x[i.val]
    have hof : List.ofFn bx = x := List.ofFn_getElem
    obtain ⟨_, hcomp0, _⟩ := hC x.length
    have hcomp := congrFun (hcomp0 bx) 0
    rw [Circuit.eval_eq_getD (C x.length) Unbounded.interpretation false bx 0, hof] at hcomp
    change sacWireVal (C x.length) x ((C x.length).outputs 0).toNat = L.slice x.length bx at hcomp
    rw [hcomp, Language.slice_eq_true_iff, hof]
  have hid : ComputableInSpaceWithOutput (fun s : SacEvalState => s) eSacEval eSacEval
      fun s => (eSacEval s).length := of_inO (ComputableInOWithOutput.of_eq fun _ => rfl)
  obtain ⟨k, State, hfinState, A, cA, tNat, hpolyNat, hcounts⟩ :=
    CountingStackMachine.exists_countingAuxPDA_logSpace_recompute sacEvalMachine
      sacEvalQuery_inSpace (by space [sacEvalMachine]) (by space [sacEvalMachine])
      (by space [sacEvalMachine]) (eSacEval_op_budget hid) sacEvalNext_inSpace hf
      (sacEvalStart c) (sacEvalStart_inSpace c) hsize (h2pow_poly.mul hB_poly)
      (fun x => (hspec x).haltsIn)
  exact ⟨k, BitStackSym, State, inferInstance, hfinState, A.toAuxPDA, cA, tNat, hpolyNat,
    hcounts.decidesInTimeAndSpace hdec⟩

/-- **Venkateswaran's theorem (`LogCFL = L`-uniform `SAC¹`)**
([Venkateswaran1991], [Vollmer1999]): a Boolean language is
decided by a logarithmic-space, polynomial-time `AuxPDA` (`LogCFL encBits`) if and only if it is
decided by an `L`-uniform family of polynomial-size, `O(log n)`-depth semi-unbounded
negation-normal circuits (`LogspaceUniformSAC 1`). -/
public theorem LogCFL_eq_LogspaceUniformSAC_one : LogCFL encBits = LogspaceUniformSAC 1 :=
  Set.Subset.antisymm LogCFL_subset_LogspaceUniformSAC_one LogspaceUniformSAC_one_subset_LogCFL

end Cslib.Circuits.Boolean
