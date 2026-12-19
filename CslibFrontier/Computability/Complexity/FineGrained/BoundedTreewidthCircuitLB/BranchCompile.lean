/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.CutCNF
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.PackedLayout
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile.PolyTime
import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile.Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-!
# Branching CNF compilation for cut-bounded witness circuits

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB`.
Compiles a `PackedSpec` instance and a cut-bounded `B₂` witness circuit into `poly(|x|)`
`(K_chk + 1)`-CNFs on at most `τ + 3 * |cut|` variables such that the packed formula is satisfied
by the witness circuit iff every branch CNF is unsatisfiable (`∉ KSAT (K_chk + 1)`), and
certifies polynomial-time computability of the compiler `allBranchCNFsOfSpec`.

Implementation submodules (privately imported):
* `BranchCompile.Core`: wire-substitution primitives, carry/range/switch unit-clause families,
  per-family branch CNF builders, `BoundedCNF` bounds, and branch-family lifting lemmas.
* `BranchCompile.Spec`: per-family soundness/completeness and `allBranchCNFsFromTemplates_spec`.
* `BranchCompile.PolyTime`: polynomial-time certificate for `allBranchCNFsFromTemplates`.
-/

public section

namespace Cslib.Complexity.BoundedTreewidthCircuitLB

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.Circuits
open Cslib.Complexity.CookLevin.Quasilinear BranchCompileInternal

/-! ### Big-endian `r`-bit encoding -/

/-- Big-endian `r`-bit encoding of `u : ℕ`, matching `BitString.binaryValue`. -/
def natToBitString (r u : ℕ) : BitString r :=
  fun i => u.testBit (r - 1 - i.val)

/-- Coordinate equation for `natToBitString`. -/
@[simp] theorem natToBitString_apply (r u : ℕ) (i : Fin r) :
    natToBitString r u i = u.testBit (r - 1 - i.val) := by
  rfl

private theorem ofFn_natToBitString {r u : ℕ} (hu : u < 2 ^ r) :
    List.ofFn (natToBitString r u) = BitString.binaryWord r u := by
  rw [show BitString.binaryWord r u = (BitString.lowBits r u).reverse by
    rw [← BitString.binaryWord_reverse_eq_lowBits hu, List.reverse_reverse]]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, natToBitString, List.getElem_reverse, BitString.lowBits,
    List.getElem_map, List.getElem_range, List.length_map, List.length_range]

/-- Evaluating `BitString.binaryValue` on `List.ofFn (natToBitString r u)` recovers `u`. -/
theorem binaryValue_ofFn_natToBitString {r u : ℕ} (hu : u < 2 ^ r) :
    BitString.binaryValue (List.ofFn (natToBitString r u)) = u := by
  rw [ofFn_natToBitString hu, BitString.binaryValue_binaryWord]

/-! ### Spec-level branch CNF compiler and certificates -/

/-- Compile all `poly(|x|)` branch CNFs for `(spec, x, code, cut)` using `circuitCutCNF`. -/
def allBranchCNFsOfSpec (K_dep K_chk : ℕ) (spec : PackedSpec) (x : List Bool)
    (code : FullCode) (cut : List ℕ) : List (CNF ℕ) :=
  let r := packedWidthR (spec.layout x) spec.D.pairs.length
  let cnfF := circuitCutCNF K_dep K_chk r code cut false
  let cnfT := circuitCutCNF K_dep K_chk r code cut true
  allBranchCNFsFromTemplates spec x cnfF cnfT cut.length

/-- Width, variable-count, and exact `KSAT (K_chk + 1)` equivalence for `allBranchCNFsOfSpec`. -/
theorem allBranchCNFsOfSpec_spec (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    (spec : PackedSpec) (x : List Bool)
    (W : Circuit (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
    (cut : List ℕ) (hcut_lt : ∀ c ∈ cut, c < W.size)
    (hok : (buildDepTable K_dep K_chk (packedWidthR (spec.layout x) spec.D.pairs.length)
      W.code.1 cut).1 = true) :
    let Λ := spec.layout x
    let R := spec.D.pairs.length
    let r := packedWidthR Λ R
    let cnfs := allBranchCNFsOfSpec K_dep K_chk spec x W.code cut
    (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cut.length) ∧
    ((packedFormula Λ spec.D (x[·]?)).eval
        (fun v => W.eval (fullInterpretation (k := 2)) (natToBitString r v) 0) = true ↔
      ∀ φ ∈ cnfs, φ ∉ KSAT (K_chk + 1)) := by
  intro Λ R r cnfs
  have hF := circuitCutCNF_width_and_vars K_dep K_chk r W.code cut false
  have hT := circuitCutCNF_width_and_vars K_dep K_chk r W.code cut true
  let T : CutTemplate r cut.length :=
    { cnfF := circuitCutCNF K_dep K_chk r W.code cut false
      cnfT := circuitCutCNF K_dep K_chk r W.code cut true
      evalW := fun y => W.eval (fullInterpretation (k := 2)) y 0
      varsF := hF.2
      varsT := hT.2
      eval_iff := fun y target => by
        cases target <;>
          simpa using
            eval_eq_iff_exists_eval_circuitCutCNF K_dep K_chk hK1 hK W cut hcut_lt hok y _ }
  obtain ⟨hbd, hequiv⟩ := allBranchCNFsFromTemplates_spec spec x T hF.1 hT.1
  exact ⟨hbd, hequiv.trans ⟨fun hunsat φ hφ hmem => hunsat φ hφ hmem.2,
    fun hnot φ hφ hsat => hnot φ hφ ⟨(hbd φ hφ).1, hsat⟩⟩⟩

/-- Polynomial-time certificate for `allBranchCNFsOfSpec`. -/
theorem computableInPolyTime_allBranchCNFsOfSpec {γ : Type} {encIn : γ ↪ List Bool}
    (K_dep K_chk : ℕ) (spec : PackedSpec)
    {x : γ → List Bool} {code : γ → FullCode} {cut : γ → List ℕ}
    (hx : ComputableInPolyTime x encIn encBits)
    (hcode : ComputableInPolyTime code encIn encFullCode)
    (hcut : ComputableInPolyTime cut encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => allBranchCNFsOfSpec K_dep K_chk spec (x a) (code a) (cut a))
      encIn (encList encCNF) := by
  have hr := (computableInPolyTime_packedWidthR spec).comp hx
  have hcnf (tgt : Bool) : ComputableInPolyTime
      (fun a => circuitCutCNF K_dep K_chk
        (packedWidthR (spec.layout (x a)) spec.D.pairs.length) (code a) (cut a) tgt)
      encIn encCNF :=
    computableInPolyTime_circuitCutCNF K_dep K_chk hr hcode hcut (ComputableInPolyTime.const tgt)
  exact computableInPolyTime_allBranchCNFsFromTemplates spec hx (hcnf false) (hcnf true)
    ((ComputableInPolyTime.length encNat).comp hcut)

end Cslib.Complexity.BoundedTreewidthCircuitLB
