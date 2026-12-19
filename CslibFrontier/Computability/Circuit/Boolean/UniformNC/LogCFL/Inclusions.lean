/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
public import CslibFrontier.Computability.Complexity.Classes.P

import CslibFrontier.Computability.Circuit.Boolean.UniformFanIn
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL.Contraction
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix
import CslibFrontier.Tactic.Space

/-!
# Logspace uniformity of balanced contraction and Venkateswaran–Ruzzo `LogCFL` inclusions

Establishes deterministic logarithmic-space uniformity for the balanced tree-contraction
circuit family `BalancedContraction.acCircuit` via
`Cslib.Circuits.Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`, instantiates it to
every logarithmic-space, polynomial-time auxiliary pushdown automaton (`Cslib.Complexity.LogCFL`
[Sudborough1978]), and derives the Venkateswaran–Ruzzo complexity inclusions.

## Main results

* `Cslib.Circuits.Boolean.BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL`:
  `L`-uniform `O(log n)`-depth semi-unbounded NNF circuit family for every language in
  `LogCFL encBits`.
* `Cslib.Circuits.Boolean.LogCFL_subset_LogspaceUniformAC_one`: **`LogCFL ⊆ L`-uniform `AC¹`**
  (after [Venkateswaran1991]).
* `Cslib.Circuits.Boolean.LogCFL_subset_AC_one`: **Non-uniform `LogCFL ⊆ AC¹`**
  (`AC 1` is non-uniform `AC¹/poly`; weakens [Venkateswaran1991]'s uniform `SAC¹` bound).
* `Cslib.Circuits.Boolean.LogCFL_subset_LUniformNC_two`: **`LogCFL ⊆ L`-uniform `NC²`**
  [Ruzzo1980], [Venkateswaran1991].
* `Cslib.Circuits.Boolean.LogCFL_subset_P_inter_PolyL`: **`LogCFL ⊆ P ∩ PolyL`**.
* `Cslib.Circuits.Boolean.LogCFL_ssubset_PolyL`: **`LogCFL ⊊ PolyL`**.
* `Cslib.Circuits.Boolean.LogCFL_ssubset_DSPACE_id`: **`LogCFL ⊊ DSPACE(n)`**.
* `Cslib.Circuits.Boolean.LogCFL_ssubset_PSPACE`: **`LogCFL ⊊ PSPACE`**.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [W. L. Ruzzo, *Tree-size bounded alternation*][Ruzzo1980]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free
  languages*][Sudborough1978]
* [H. Venkateswaran, *Properties that characterize LOGCFL*][Venkateswaran1991]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Boolean.BalancedContraction Cslib.Complexity
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
  _root_.Turing.AuxPDA.SurfaceRadix

/-! ### Linear-workspace certificates for `BalancedContraction.acCircuit` -/

section Uniformity

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

@[local fun_prop]
private theorem quadIdx_inSpace {S u v x y : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs)
    (hx : ComputableInSpaceWithOutput x encIn encNat Bs)
    (hy : ComputableInSpaceWithOutput y encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => quadIdx (S a) (u a) (v a) (x a) (y a))
      encIn encNat Bs := by space [quadIdx]

@[local fun_prop]
private theorem quadU_inSpace {S q : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hq : ComputableInSpaceWithOutput q encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => quadU (S a) (q a)) encIn encNat Bs := by space [quadU]

@[local fun_prop]
private theorem quadV_inSpace {S q : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hq : ComputableInSpaceWithOutput q encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => quadV (S a) (q a)) encIn encNat Bs := by space [quadV]

@[local fun_prop]
private theorem quadX_inSpace {S q : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hq : ComputableInSpaceWithOutput q encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => quadX (S a) (q a)) encIn encNat Bs := by space [quadX]

@[local fun_prop]
private theorem quadY_inSpace {S q : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hq : ComputableInSpaceWithOutput q encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => quadY (S a) (q a)) encIn encNat Bs := by space [quadY]

@[local fun_prop]
private theorem offOrP_inSpace {S : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => offOrP (S x)) encIn encNat Bs := by space [offOrP]

@[local fun_prop]
private theorem offQC_inSpace {S : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => offQC (S x)) encIn encNat Bs := by space [offQC]

@[local fun_prop]
private theorem offQL_inSpace {S : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => offQL (S x)) encIn encNat Bs := by space [offQL]

@[local fun_prop]
private theorem offQR_inSpace {S : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => offQR (S x)) encIn encNat Bs := by space [offQR]

@[local fun_prop]
private theorem offOrQ_inSpace {S : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => offOrQ (S x)) encIn encNat Bs := by space [offOrQ]

@[local fun_prop]
private theorem acRoundSize_inSpace {S : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => acRoundSize (S x)) encIn encNat Bs := by
  space [acRoundSize]

@[local fun_prop]
private theorem acOutOffset_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => acOutOffset (S x) (R x)) encIn encNat Bs := by
  space [acOutOffset, baseSize]

@[local fun_prop]
private theorem acPWire_inSpace {n S r u v : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => acPWire (n x) (S x) (r x) (u x) (v x))
      encIn encNat Bs := by space [acPWire, acPGateIdx, baseSize]

@[local fun_prop]
private theorem acQWire_inSpace {n S r u v x y : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs)
    (hx : ComputableInSpaceWithOutput x encIn encNat Bs)
    (hy : ComputableInSpaceWithOutput y encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => acQWire (n a) (S a) (r a) (u a) (v a) (x a) (y a))
      encIn encNat Bs := by space [acQWire, acQGateIdx, baseSize]

@[local fun_prop]
private theorem oneBitTagArity_inSpace {n q : α → ℕ} {f0 f1 : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hq : ComputableInSpaceWithOutput q encIn encNat Bs)
    (hf0 : ComputableInSpaceWithOutput f0 encIn encBool Bs)
    (hf1 : ComputableInSpaceWithOutput f1 encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => oneBitTagArity (n x) (q x) (f0 x) (f1 x))
      encIn (encProd encNat encNat) Bs := by space [oneBitTagArity]

@[local fun_prop]
private theorem twoBitTagArity_inSpace {n q1 q2 off : α → ℕ} {f00 f01 f10 f11 : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hq1 : ComputableInSpaceWithOutput q1 encIn encNat Bs)
    (hq2 : ComputableInSpaceWithOutput q2 encIn encNat Bs)
    (hf00 : ComputableInSpaceWithOutput f00 encIn encBool Bs)
    (hf01 : ComputableInSpaceWithOutput f01 encIn encBool Bs)
    (hf10 : ComputableInSpaceWithOutput f10 encIn encBool Bs)
    (hf11 : ComputableInSpaceWithOutput f11 encIn encBool Bs)
    (hoff : ComputableInSpaceWithOutput off encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => twoBitTagArity (n x) (q1 x) (q2 x) (f00 x) (f01 x) (f10 x) (f11 x) (off x))
      encIn (encProd encNat encNat) Bs := by space [twoBitTagArity]

@[local fun_prop]
private theorem twoBitWireAt_inSpace {n base q1 q2 off wIdx : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hbase : ComputableInSpaceWithOutput base encIn encNat Bs)
    (hq1 : ComputableInSpaceWithOutput q1 encIn encNat Bs)
    (hq2 : ComputableInSpaceWithOutput q2 encIn encNat Bs)
    (hoff : ComputableInSpaceWithOutput off encIn encNat Bs)
    (hw : ComputableInSpaceWithOutput wIdx encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => twoBitWireAt (n x) (base x) (q1 x) (q2 x) (off x) (wIdx x))
      encIn encNat Bs := by space [twoBitWireAt]

private structure SpecInSpace (sp : ℕ → Spec) (n : α → ℕ) (encIn : α ↪ List Bool) (Bs : α → ℕ) :
    Prop where
  start : ComputableInSpaceWithOutput (fun x => (sp (n x)).start) encIn encNat Bs
  accept : ∀ {v : α → ℕ}, ComputableInSpaceWithOutput v encIn encNat Bs →
    ComputableInSpaceWithOutput (fun x => (sp (n x)).accept (v x)) encIn encBool Bs
  pQuery : ∀ {u v : α → ℕ}, ComputableInSpaceWithOutput u encIn encNat Bs →
    ComputableInSpaceWithOutput v encIn encNat Bs →
    ComputableInSpaceWithOutput (fun x => (sp (n x)).pQuery (u x) (v x)) encIn encNat Bs
  pTruth : ∀ (b : Bool) {u v : α → ℕ}, ComputableInSpaceWithOutput u encIn encNat Bs →
    ComputableInSpaceWithOutput v encIn encNat Bs →
    ComputableInSpaceWithOutput (fun x => (sp (n x)).pTruth (u x) (v x) b) encIn encBool Bs
  qQuery1 : ∀ {u v a b : α → ℕ}, ComputableInSpaceWithOutput u encIn encNat Bs →
    ComputableInSpaceWithOutput v encIn encNat Bs →
    ComputableInSpaceWithOutput a encIn encNat Bs →
    ComputableInSpaceWithOutput b encIn encNat Bs →
    ComputableInSpaceWithOutput (fun x => (sp (n x)).qQuery1 (u x) (v x) (a x) (b x))
      encIn encNat Bs
  qQuery2 : ∀ {u v a b : α → ℕ}, ComputableInSpaceWithOutput u encIn encNat Bs →
    ComputableInSpaceWithOutput v encIn encNat Bs →
    ComputableInSpaceWithOutput a encIn encNat Bs →
    ComputableInSpaceWithOutput b encIn encNat Bs →
    ComputableInSpaceWithOutput (fun x => (sp (n x)).qQuery2 (u x) (v x) (a x) (b x))
      encIn encNat Bs
  qTruth : ∀ (b1 b2 : Bool) {u v a b : α → ℕ}, ComputableInSpaceWithOutput u encIn encNat Bs →
    ComputableInSpaceWithOutput v encIn encNat Bs →
    ComputableInSpaceWithOutput a encIn encNat Bs →
    ComputableInSpaceWithOutput b encIn encNat Bs →
    ComputableInSpaceWithOutput (fun x => (sp (n x)).qTruth (u x) (v x) (a x) (b x) b1 b2)
      encIn encBool Bs

private theorem baseQuad_inSpace {S i : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs) :
    let q (x : α) := (i x - S x * S x) / 6
    ComputableInSpaceWithOutput (fun x => quadU (S x) (q x)) encIn encNat Bs ∧
    ComputableInSpaceWithOutput (fun x => quadV (S x) (q x)) encIn encNat Bs ∧
    ComputableInSpaceWithOutput (fun x => quadX (S x) (q x)) encIn encNat Bs ∧
    ComputableInSpaceWithOutput (fun x => quadY (S x) (q x)) encIn encNat Bs :=
  ⟨by space, by space, by space, by space⟩

private theorem acOpTagArity_inSpace {n S R i : α → ℕ} {sp : ℕ → Spec}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs)
    (hsp : SpecInSpace sp n encIn Bs) :
    ComputableInSpaceWithOutput (fun x => acOpTagArity (n x) (S x) (R x) (sp (n x)) (i x))
      encIn (encProd encNat encNat) Bs := by
  have hu1 : ComputableInSpaceWithOutput (fun x => i x / S x) encIn encNat Bs := by space
  have hv1 : ComputableInSpaceWithOutput (fun x => i x % S x) encIn encNat Bs := by space
  have := hsp.pQuery hu1 hv1
  have := hsp.pTruth false hu1 hv1
  have := hsp.pTruth true hu1 hv1
  obtain ⟨hu2, hv2, hx2, hy2⟩ := baseQuad_inSpace hS hi
  have := hsp.qQuery1 hu2 hv2 hx2 hy2
  have := hsp.qQuery2 hu2 hv2 hx2 hy2
  have := hsp.qTruth false false hu2 hv2 hx2 hy2
  have := hsp.qTruth false true hu2 hv2 hx2 hy2
  have := hsp.qTruth true false hu2 hv2 hx2 hy2
  have := hsp.qTruth true true hu2 hv2 hx2 hy2
  have := hsp.accept (v := fun x => i x - acOutOffset (S x) (R x)) (by space)
  space [acOpTagArity, roundOpTagArity, baseSize]

private theorem acWireAt_inSpace {n S R i wIdx : α → ℕ} {sp : ℕ → Spec}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs)
    (hw : ComputableInSpaceWithOutput wIdx encIn encNat Bs)
    (hsp : SpecInSpace sp n encIn Bs) :
    ComputableInSpaceWithOutput (fun x => acWireAt (n x) (S x) (R x) (sp (n x)) (i x) (wIdx x))
      encIn encNat Bs := by
  have := hsp.start
  have := hsp.pQuery (u := fun x => i x / S x) (v := fun x => i x % S x) (by space) (by space)
  obtain ⟨hu2, hv2, hx2, hy2⟩ := baseQuad_inSpace hS hi
  have := hsp.qQuery1 hu2 hv2 hx2 hy2
  have := hsp.qQuery2 hu2 hv2 hx2 hy2
  space [acWireAt, roundWireAt, baseSize]

private theorem isLogspaceUniform_acCircuit (S R : ℕ → ℕ) (sp : ℕ → Spec)
    (hstart : ∀ n, (sp n).start < S n)
    (hS_poly : PolynomiallyBounded S) (hR_poly : PolynomiallyBounded R)
    (hS_sp : ∀ {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {nFn : α → ℕ},
      ComputableInSpaceWithOutput nFn encIn encNat Bs →
      ComputableInSpaceWithOutput (fun a => S (nFn a)) encIn encNat Bs)
    (hR_sp : ∀ {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {nFn : α → ℕ},
      ComputableInSpaceWithOutput nFn encIn encNat Bs →
      ComputableInSpaceWithOutput (fun a => R (nFn a)) encIn encNat Bs)
    (hsp_sp : ∀ {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {nFn : α → ℕ},
      ComputableInSpaceWithOutput nFn encIn encNat Bs → SpecInSpace sp nFn encIn Bs) :
    Circuit.IsLogspaceUniform Unbounded.encOp
      (fun n => acCircuit n (S n) (R n) (sp n) (hstart n)) := by
  have hS2 : PolynomiallyBounded fun n => S n * S n := hS_poly.mul hS_poly
  have h4 : PolynomiallyBounded fun n => offOrP (S n) := hS2.mul hS2
  have hOrQ : PolynomiallyBounded fun n => offOrQ (S n) :=
    (((h4.add hS2).add (h4.mul hS2)).add (h4.mul hS_poly)).add (h4.mul hS_poly)
  have hNumG_poly : PolynomiallyBounded fun n => acNumGates (S n) (R n) :=
    (((hS2.add ((PolynomiallyBounded.const 6).mul h4)).add (hR_poly.mul (hOrQ.add h4))).add
      hS_poly).add (PolynomiallyBounded.const 1)
  have hSlot_poly : PolynomiallyBounded fun n => acMaxSlot (S n) :=
    ((PolynomiallyBounded.const 3).mul (hS2.add ((PolynomiallyBounded.const 2).mul hS_poly))).add
      (PolynomiallyBounded.const 12)
  let b1 (n : ℕ) := (encNat n).length
  let b2 (p : ℕ × ℕ) := (encProd encNat encNat p).length
  let b3 (p : (ℕ × ℕ) × ℕ) := (encProd (encProd encNat encNat) encNat p).length
  have hn1 : ComputableInSpaceWithOutput (fun n : ℕ => n) encNat encNat b1 := by space
  have _ := hS_sp hn1
  have _ := hR_sp hn1
  have hn2 : ComputableInSpaceWithOutput (Prod.fst : ℕ × ℕ → ℕ) (encProd encNat encNat) encNat b2 :=
    by space
  have hi2 : ComputableInSpaceWithOutput (Prod.snd : ℕ × ℕ → ℕ) (encProd encNat encNat) encNat b2 :=
    by space
  have _ := acOpTagArity_inSpace hn2 (hS_sp hn2) (hR_sp hn2) hi2 (hsp_sp hn2)
  have hn3 : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encProd (encProd encNat encNat) encNat) encNat b3 := by space
  have hi3 : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encProd (encProd encNat encNat) encNat) encNat b3 := by space
  have hw3 : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encProd (encProd encNat encNat) encNat) encNat b3 := by space
  have hspec (n : ℕ) (g : Fin (acCircuit n (S n) (R n) (sp n) (hstart n)).size) :=
    acCircuit_line_spec n (S n) (R n) (sp n) (hstart n) g
  exact Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots
    (σ := Unbounded.signature) Unbounded.encOp _
    (fun n => acNumGates (S n) (R n)) (fun n => acMaxSlot (S n)) (fun n => acOutWire n (S n) (R n))
    (fun n i => opNumOfTag (acOpTagArity n (S n) (R n) (sp n) i).1
      (acOpTagArity n (S n) (R n) (sp n) i).2)
    (fun n i => (acOpTagArity n (S n) (R n) (sp n) i).2)
    (fun n i j => acWireAt n (S n) (R n) (sp n) i j)
    hNumG_poly hSlot_poly (fun n => size_acCircuit ..) (fun n => outputs_acCircuit ..)
    (fun n g => by
      change encUnary _ = _
      rw [(hspec n g).1, toNat_opOfTag])
    (fun n g => (hspec n g).2.1) (fun n g j => (hspec n g).2.2 j)
    (fun n i _ => acSlot_bound ..)
    (by space [acNumGates]) (by space [acMaxSlot]) (by space [acOutWire])
    (by space [opNumOfTag]) (by space)
    (acWireAt_inSpace hn3 (hS_sp hn3) (hR_sp hn3) hi3 hw3 (hsp_sp hn3))

end Uniformity

/-! ### `AuxPDA` instantiation and Venkateswaran–Ruzzo inclusions -/

section MainTheorems

/-- The `BalancedContraction.Spec` of an `AuxPDA` at input length `n` and window `s`. -/
private noncomputable def auxPDASpec {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (M : AuxPDA k Bool StackSym State') (n s : ℕ) : Spec where
  pQuery u _ := surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  pTruth u v b := decide (u = v) || staySurfBool M n s u v b
  qQuery1 u _ _ _ := surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  qQuery2 _ _ _ y := surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s y
  qTruth u v a b b1 b2 :=
    (decide (u = a) && decide (v = b)) || pushPopSurfBool M n s u a b v b1 b2
  start := startSurfID M n s
  accept v := acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') n s v

private theorem auxPDASpec_hP0 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M : AuxPDA k Bool StackSym State') (n s : ℕ) (x : BitString n)
    (u v : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s)) :
    (if (List.ofFn x).getD ((auxPDASpec M n s).pQuery u.val v.val) false
      then (auxPDASpec M n s).pTruth u.val v.val true
      else (auxPDASpec M n s).pTruth u.val v.val false) = true ↔
      u = v ∨ staySurfBool M n s u.val v.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          n s u.val) false) = true := by
  dsimp only [auxPDASpec]
  split_ifs <;> simp_all [Fin.ext_iff]

private theorem auxPDASpec_hQ0 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M : AuxPDA k Bool StackSym State') (n s : ℕ) (x : BitString n)
    (u v a b : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s)) :
    (if (List.ofFn x).getD ((auxPDASpec M n s).qQuery1 u.val v.val a.val b.val) false then
        (if (List.ofFn x).getD ((auxPDASpec M n s).qQuery2 u.val v.val a.val b.val) false
          then (auxPDASpec M n s).qTruth u.val v.val a.val b.val true true
          else (auxPDASpec M n s).qTruth u.val v.val a.val b.val true false)
      else
        (if (List.ofFn x).getD ((auxPDASpec M n s).qQuery2 u.val v.val a.val b.val) false
          then (auxPDASpec M n s).qTruth u.val v.val a.val b.val false true
          else (auxPDASpec M n s).qTruth u.val v.val a.val b.val false false)) = true ↔
      (u = a ∧ v = b) ∨ pushPopSurfBool M n s u.val a.val b.val v.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          n s u.val) false)
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          n s b.val) false) = true := by
  rcases Bool.eq_false_or_eq_true ((List.ofFn x).getD
      (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u.val) false)
    with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true ((List.ofFn x).getD
      (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s b.val) false)
    with h2 | h2 <;>
    simp only [auxPDASpec, h1, h2, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]

private theorem auxPDASpec_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (M : AuxPDA k Bool StackSym State') (cs : ℕ)
    {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {nFn : α → ℕ}
    (hn : ComputableInSpaceWithOutput nFn encIn encNat Bs) :
    SpecInSpace (fun n => auxPDASpec M n (cs * (Nat.log2 n + 1))) nFn encIn Bs where
  start := startSurfID_inSpace M cs hn
  accept hv := acceptSurfBool_inSpace (k := k) (StackSym := StackSym) (State' := State') cs hn hv
  pQuery hu _ := surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := State') cs hn hu
  pTruth b {_ _} hu hv := by
    have := staySurfBool_inSpace M cs b hn hu hv
    space [auxPDASpec]
  qQuery1 hu _ _ _ :=
    surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := State') cs hn hu
  qQuery2 _ _ _ hy :=
    surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := State') cs hn hy
  qTruth b1 b2 {_ _ _ _} hu hv ha hb := by
    have := pushPopSurfBool_inSpace M cs b1 b2 hn hu ha hb hv
    space [auxPDASpec]

/-- Logspace-uniform semi-unbounded balanced-contraction family for any language `L ∈ LogCFL`:
produces an `L`-uniform family of `O(log n)`-depth circuits over `Unbounded.signature` in
semi-unbounded negation-normal form (every `.and` gate has fan-in at most `2` and every `.not` gate
reads an input wire directly) deciding `L`. -/
theorem BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ LogCFL encBits) :
    ∃ (C : ∀ n, Circuit Unbounded.signature n 1),
      Circuit.IsLogspaceUniform Unbounded.encOp C ∧
      ∃ c, ∀ n,
        (∀ k : Fin (C n).size, match ((C n).program.lines k).op with
          | .and m => m ≤ 2
          | .not => ∀ a, ∃ i : Fin n, ((C n).program.lines k).wires a = .input i
          | .or _ => True) ∧
        (C n).Computes Unbounded.interpretation (single (L.slice n)) ∧
        (C n).depth ≤ c * (Nat.log 2 n + 1) := by
  classical
  obtain ⟨k, StackSym, State, hfinStack, hfinState, M, cs, t, hpolyT, hdec⟩ := hL
  let := Fintype.ofFinite StackSym
  let := Fintype.ofFinite State
  obtain ⟨At, Dt, htLe⟩ := hpolyT.exists_le
  let M' := M.withEmptyStackHalt
  let sFn (n : ℕ) := cs * (Nat.log2 n + 1)
  let tFn (n : ℕ) := At * (n + 1) ^ Dt
  let S (n : ℕ) := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (sFn n)
  let R (n : ℕ) := roundsForSize (4 * tFn n + 3)
  let sp (n : ℕ) := auxPDASpec M' n (sFn n)
  obtain ⟨Kr, hKr⟩ := rounds_le_mul_log At Dt
  have hstart (n : ℕ) : (sp n).start < S n := startSurfID_lt M' n (sFn n)
  have hR_poly : PolynomiallyBounded R :=
    (show PolynomiallyBounded fun n => Kr * (n + 1) by fun_prop).mono_of_le fun n =>
      (hKr n).trans (Nat.mul_le_mul_left Kr (Nat.succ_le_succ (Nat.log_le_self 2 n)))
  have hgen := isLogspaceUniform_acCircuit S R sp hstart
    (polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) cs)
    hR_poly
    (fun hn => surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) cs hn)
    (fun {α encIn Bs nFn} hn => by
      have := log2_add_one_inSpace
        (by space : ComputableInSpaceWithOutput (fun a => 4 * (At * (nFn a + 1) ^ Dt) + 3)
          encIn encNat Bs)
      space [R, tFn, roundsForSize])
    (fun hn => auxPDASpec_inSpace M' cs hn)
  refine ⟨fun n => acCircuit n (S n) (R n) (sp n) (hstart n), hgen, 2 * Kr + 5, fun n =>
    ⟨fun k => isSemiUnboundedNNF_acCircuit .., fun x => ?_, ?_⟩⟩
  · funext j
    rw [Fin.eq_zero j]
    obtain ⟨hs', ht', hacc⟩ := hdec (List.ofFn x)
    change (acCircuit n (S n) (R n) (sp n) (hstart n)).eval Unbounded.interpretation
      x 0 = L.slice n x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff,
      eval_acCircuit_eq_true_iff _ _ _ _ _ x _ _
        (auxPDASpec_hP0 M' n (sFn n) x) (auxPDASpec_hQ0 M' n (sFn n) x)]
    exact (auxPDA_balancedCircuit_iff M x
      (by simpa only [encBits_apply, List.length_ofFn, sFn] using hs')
      (ht'.mono (by simpa only [encBits_apply, List.length_ofFn, tFn] using htLe (List.ofFn x)))
      ).trans hacc.symm
  · have hd := depth_acCircuit_le n (S n) (R n) (sp n) (hstart n)
    have hr := hKr n
    nlinarith [Nat.succ_pos (Nat.log 2 n)]

/-- **`L`-uniform `LogCFL ⊆ AC¹`** (after [Venkateswaran][Venkateswaran1991]): every language
decided by a logarithmic-space, polynomial-time `AuxPDA` (`Cslib.Complexity.LogCFL`
[Sudborough1978]) is decided by an `L`-uniform family of polynomial-size, `O(log n)`-depth
unbounded fan-in Boolean circuits (`LogspaceUniformAC 1`). This forgets the semi-unbounded NNF
restriction of `BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL`; Venkateswaran's
exact `LogCFL = LogspaceUniformSAC 1` characterization is proved in
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1`. -/
theorem LogCFL_subset_LogspaceUniformAC_one : LogCFL encBits ⊆ LogspaceUniformAC 1 := by
  intro A hA
  obtain ⟨C, hgen, c, hC⟩ :=
    BalancedContraction.exists_logSpace_semiUnbounded_of_mem_LogCFL (L := A) hA
  exact ⟨C, hgen, c, fun n => ⟨(hC n).2.1, by simpa only [pow_one] using (hC n).2.2⟩⟩

/-- **Non-uniform `LogCFL ⊆ AC¹`** (after [Venkateswaran][Venkateswaran1991]): every language
decided by a logarithmic-space, polynomial-time `AuxPDA` (`Cslib.Complexity.LogCFL`
[Sudborough1978]) is decided by a non-uniform family of polynomial-size, `O(log n)`-depth unbounded
fan-in Boolean circuits (`Cslib.Circuits.Boolean.AC 1`; Venkateswaran's exact characterization uses
uniform semi-unbounded fan-in `SAC¹`). -/
theorem LogCFL_subset_AC_one : LogCFL encBits ⊆ AC 1 :=
  LogCFL_subset_LogspaceUniformAC_one.trans LogspaceUniformDepthClass.subset_depthClass

/-- **Venkateswaran–Ruzzo `L`-uniform simulation: `LogCFL ⊆ L`-uniform `NC²`**
([Ruzzo][Ruzzo1980], [Venkateswaran][Venkateswaran1991]): every language in `LogCFL` is decided by
an `L`-uniform family of polynomial-size, `O((⌊log₂ n⌋ + 1)²)`-depth fan-in-2 De Morgan circuits,
obtained by composing `LogCFL_subset_LogspaceUniformAC_one` with `logspaceUniformAC_subset_NC_succ`
(which in particular places `LogCFL` in `NC 2` via
`LogspaceUniformDepthClass.subset_depthClass`). -/
theorem LogCFL_subset_LUniformNC_two : LogCFL encBits ⊆ LogspaceUniformNC 2 :=
  LogCFL_subset_LogspaceUniformAC_one.trans (logspaceUniformAC_subset_NC_succ 1)

/-- **`LogCFL ⊆ P ∩ PolyL`**: composing `LogCFL ⊆ LogspaceUniformNC 2` with
`LogspaceUniformNCAll_subset_P` and `LogspaceUniformNCAll_subset_PolyL`. -/
theorem LogCFL_subset_P_inter_PolyL : LogCFL encBits ⊆ P encBits ∩ PolyL encBits :=
  (LogCFL_subset_LUniformNC_two.trans fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩).trans
    (Set.subset_inter LogspaceUniformNCAll_subset_P LogspaceUniformNCAll_subset_PolyL)

/-- **`LogCFL ⊊ PolyL`**: deterministic polylogarithmic space strictly contains `LogCFL` (via
`LogCFL ⊆ LogspaceUniformNC 2 ⊆ DSPACE(log₂² n) ⊊ DSPACE(log₂³ n) ⊆ PolyL`). -/
theorem LogCFL_ssubset_PolyL : LogCFL encBits ⊂ PolyL encBits :=
  (Set.ssubset_of_subset_of_ssubset
    (LogCFL_subset_LUniformNC_two.trans
      (LogspaceUniformNC_subset_DSPACE_log2_pow (by decide)))
    (DSPACE_log2_pow_ssubset_DSPACE_log2_pow_succ 1)).trans_subset
    (DSPACE_log2_pow_subset_PolyL 3)

/-- **`LogCFL ⊊ DSPACE(n)`**: deterministic linear space strictly contains `LogCFL` (via
`LogCFL ⊆ LogspaceUniformNC 2 ⊆ PolyL ⊊ DSPACE(n)`). -/
theorem LogCFL_ssubset_DSPACE_id : LogCFL encBits ⊂ DSPACE encBits id :=
  Set.ssubset_of_subset_of_ssubset
    (LogCFL_subset_LUniformNC_two.trans fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩)
    LogspaceUniformNCAll_ssubset_DSPACE_id

/-- **`LogCFL ⊊ PSPACE`**: deterministic polynomial space strictly contains `LogCFL` (via
`LogCFL ⊆ LogspaceUniformNC 2 ⊆ PolyL ⊊ PSPACE`). -/
theorem LogCFL_ssubset_PSPACE : LogCFL encBits ⊂ PSPACE encBits :=
  Set.ssubset_of_subset_of_ssubset
    (LogCFL_subset_LUniformNC_two.trans fun _ h => mem_LogspaceUniformNCAll.mpr ⟨2, h⟩)
    LogspaceUniformNCAll_ssubset_PSPACE

end MainTheorems

end Cslib.Circuits.Boolean
