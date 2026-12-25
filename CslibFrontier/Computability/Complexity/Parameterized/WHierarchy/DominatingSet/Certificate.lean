/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Brackets
import CslibFrontier.Tactic.PolyTime

/-!
# Certificates and refuters for circuits of weft two

The claims of `WeftOne.claimsGive` certify the value of a wire whose checks hold. When the wire has
weft at most two, the checks can be chosen of weft at most one, so a check is in turn refuted by
claims for the opposite value whose own checks have weft zero. This file lists both for a gate
list:

* `outerCerts`: the claims that make the output true and all of whose checks are *light*, of weft at
  most one and depth at most `d`;
* `refuters`: the claims that are valid (`WeftOne.claimsValidFor`) for the opposite of a check of
  given claims.

A satisfying input of a circuit of weft at most two and depth at most `d` has an outer certificate
all of whose refuters have a check that fails on the input (`exists_outerCert`), and any such pair
of an input and an outer certificate shows that the output is true
(`eval_of_forall_refuter`). Wire weft and depth are evaluated via `Circuit.rawDepthWithTable` and
`Circuit.rawDepthTable`, which are polynomial-time in unary.

## Main definitions

* `Cslib.Complexity.WCS.ToDominatingSet.lightWire`: whether a wire has weft at most one and depth
  at most `d`.
* `Cslib.Complexity.WCS.ToDominatingSet.outerCerts`,
  `Cslib.Complexity.WCS.ToDominatingSet.refuters`: the certificates of the two levels.

## Main results

* `Cslib.Complexity.WCS.ToDominatingSet.exists_outerCert`,
  `Cslib.Complexity.WCS.ToDominatingSet.eval_of_forall_refuter`: completeness and soundness.
* `Cslib.Complexity.WCS.ToDominatingSet.computableInPolyTime_outerCerts`,
  `Cslib.Complexity.WCS.ToDominatingSet.computableInPolyTime_refuters`: both lists are
  polynomial-time for a fixed depth.
-/

public section

namespace Cslib.Complexity.WCS.ToDominatingSet

open Circuits Circuits.Boolean Circuits.Boolean.Unbounded Turing.MultiTapeTM ToClique
open WeftOne (encClaimList)

/-! ### Light wires -/

/-- Whether wire `w` is a valid wire index (`w < n + gates.length`) of weft at most one and depth
at most `d`.

Intended for well-formed gate lists (`Program.IsCodeFrom Unbounded.signature n 0 gates`, see
`lightWire_iff`). On malformed wire references (such as self-references, forward references, or
out-of-range arguments inside a gate), `Circuit.rawDepthWithTable` and `Circuit.rawDepthTable`
default unavailable table lookups via `table.getD · 0` to `0` (unlike `WeftOne.smallDepths`, which
defaults unavailable wire lookups to `d + 1`), so e.g. `lightWire 1 0 [(.not, [0])] 0 = true`
because the self-reference reads the unavailable wire `0` at depth/weft `0`. Out-of-range queried
wires `w ≥ n + gates.length` are still rejected. -/
@[expose]
def lightWire (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (w : ℕ) : Bool :=
  decide (w < n + gates.length) &&
    decide ((Circuit.rawDepthWithTable (σ := Unbounded.signature)
      (largeGateCost Unbounded.signature) n gates).getD w 0 ≤ 1) &&
    decide ((Circuit.rawDepthTable (σ := Unbounded.signature) n gates).getD w 0 ≤ d)

/-- A wire is light exactly when it is a wire of weft at most one and depth at most `d`. -/
theorem lightWire_iff {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {w : ℕ} :
    lightWire d n gates w = true ↔ w < n + gates.length ∧
      (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
        (List.replicate n 0) gates).getD w 0 ≤ 1 ∧
      (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
        (List.replicate n 0) gates).getD w 0 ≤ d := by
  rw [lightWire, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, and_assoc,
    Circuit.rawDepthWithTable_eq_evalCode (σ := Unbounded.signature)
      (largeGateCost Unbounded.signature) n gates (length_eq_arity_of_isCodeFrom h),
    Circuit.rawDepthTable,
    Circuit.rawDepthWithTable_eq_evalCode (σ := Unbounded.signature)
      (fun _ => 1) n gates (length_eq_arity_of_isCodeFrom h)]
  rfl

/-! ### Certificates of the two levels -/

/-- The outer certificates for output `o`: at most `2 ^ d` claims that make it true and whose checks
are light. -/
@[expose]
def outerCerts (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) :
    List (List (ℕ × Bool)) :=
  (claimLists d n gates.length).filter fun cl =>
    WeftOne.claimsGive n gates (o, true) cl &&
      (cl.flatMap (WeftOne.claimChecks n gates)).all fun e => lightWire d n gates e.1

/-- The refuters of claims: at most `2 ^ d` claims that are valid for the opposite of one of their
checks. -/
@[expose]
def refuters (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (cl : List (ℕ × Bool)) :
    List (List (ℕ × Bool)) :=
  (claimLists d n gates.length).filter fun cl' =>
    (cl.flatMap (WeftOne.claimChecks n gates)).any fun e =>
      WeftOne.claimsValidFor d n gates (e.1, !e.2) cl'

/-- Membership in `refuters`. -/
theorem mem_refuters {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    {cl cl' : List (ℕ × Bool)} :
    cl' ∈ refuters d n gates cl ↔ (cl'.length ≤ 2 ^ d ∧ ∀ c ∈ cl', c.1 < n + gates.length) ∧
      ∃ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
        WeftOne.claimsValidFor d n gates (e.1, !e.2) cl' = true := by
  simp only [refuters, List.mem_filter, mem_claimLists, List.any_eq_true]

/-- The checks of a refuter are at small depth at most `d`. -/
theorem smallDepths_le_of_mem_refuters {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    {cl cl' : List (ℕ × Bool)} (h : cl' ∈ refuters d n gates cl) :
    ∀ e ∈ cl'.flatMap (WeftOne.claimChecks n gates),
      (WeftOne.smallDepths d n gates).getD e.1 (d + 1) ≤ d :=
  let ⟨_, _, hvalid⟩ := (mem_refuters.1 h).2
  WeftOne.smallDepths_le_of_claimsValidFor hvalid

/-- **Completeness.** An input accepted by a circuit of weft at most two and depth at most `d` has
an outer certificate such that every refuter has a check that fails on the input. -/
theorem exists_outerCert {d n : ℕ} (c : Circuit Unbounded.signature n 1) (hw : c.weft ≤ 2)
    (hd : c.depth ≤ d) (x : BitString n) (hx : c.eval Unbounded.interpretation x 0 = true) :
    ∃ cl ∈ outerCerts d n c.code.1 (c.outputs 0).toNat, ∀ cl' ∈ refuters d n c.code.1 cl,
      ¬∀ e ∈ cl'.flatMap (WeftOne.claimChecks n c.code.1),
        (evalCode Unbounded.interpretation false (List.ofFn x) c.code.1).getD e.1 false = e.2 := by
  have h := c.isCodeFrom_code
  rw [c.eval_eq_getD Unbounded.interpretation false] at hx
  obtain ⟨cl, hlen, hcorr, hgive, hchk⟩ := WeftOne.exists_claimsGive (t := 1) (d := d) h
    (List.length_ofFn (f := x)) (c.toNat_outputs_lt 0)
    (by simpa only [Circuit.getD_evalCode_depthInterpretation] using c.weft_le_iff.1 hw 0)
    (by simpa only [Circuit.getD_evalCode_depthInterpretation] using
      (c.wireDepthsWith_outputs_le_depthWith 1 0).trans (c.depthWith_one.trans_le hd))
  rw [hx] at hgive
  refine ⟨cl, List.mem_filter.2 ⟨mem_claimLists.2 ⟨hlen, fun e he => (hcorr e he).1⟩,
      Bool.and_eq_true_iff.2
        ⟨hgive, List.all_eq_true.2 fun e he => (lightWire_iff h).2 (hchk e he)⟩⟩,
    fun cl' hcl' hall => ?_⟩
  obtain ⟨-, e, he, hvalid⟩ := mem_refuters.1 hcl'
  have h₁ := WeftOne.eval_of_claimsGive h (Bool.and_eq_true_iff.1 hvalid).1 List.length_ofFn hall
  have h₂ := WeftOne.checks_correct h List.length_ofFn (fun c hc => (hcorr c hc).2) e he
  exact Bool.not_ne_self e.2 (h₁.symm.trans h₂)

/-- **Soundness.** If every refuter of an outer certificate has a check that fails on an input, the
circuit accepts the input. -/
theorem eval_of_forall_refuter {d n : ℕ} (c : Circuit Unbounded.signature n 1)
    {cl : List (ℕ × Bool)} (hcl : cl ∈ outerCerts d n c.code.1 (c.outputs 0).toNat)
    (x : BitString n) (hx : ∀ cl' ∈ refuters d n c.code.1 cl,
      ¬∀ e ∈ cl'.flatMap (WeftOne.claimChecks n c.code.1),
        (evalCode Unbounded.interpretation false (List.ofFn x) c.code.1).getD e.1 false = e.2) :
    c.eval Unbounded.interpretation x 0 = true := by
  have h := c.isCodeFrom_code
  obtain ⟨hgive, hlight⟩ := Bool.and_eq_true_iff.1 (List.mem_filter.1 hcl).2
  rw [c.eval_eq_getD Unbounded.interpretation false]
  refine WeftOne.eval_of_claimsGive h hgive List.length_ofFn fun e he => ?_
  by_contra hne
  obtain ⟨hlt, hw, hd⟩ := (lightWire_iff h).1 (List.all_eq_true.1 hlight e he)
  obtain ⟨cl', hlen, hcorr, hvalid⟩ :=
    WeftOne.exists_claimsValidFor h (List.length_ofFn (f := x)) hlt hw hd
  rw [Bool.eq_not_iff.2 hne] at hvalid
  exact hx cl' (mem_refuters.2 ⟨⟨hlen, fun c hc => (hcorr c hc).1⟩, e, he, hvalid⟩)
    (WeftOne.checks_correct h List.length_ofFn fun c hc => (hcorr c hc).2)

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool} {nf : γ → ℕ}
  {gf : γ → List (Unbounded.Op × List ℕ)}

private theorem largeGateCost_eq (op : Unbounded.Op) :
    largeGateCost Unbounded.signature op = if 6 < Unbounded.Op.toNat op then 1 else 0 := by
  cases op with
  | not => rfl
  | and m =>
    simp only [largeGateCost, Unbounded.Op.toNat, Unbounded.Op.arity]
    by_cases h₁ : 2 < m <;> by_cases h₂ : 6 < 2 * m + 1 <;> simp [h₁, h₂] <;> omega
  | or m =>
    simp only [largeGateCost, Unbounded.Op.toNat, Unbounded.Op.arity]
    by_cases h₁ : 2 < m <;> by_cases h₂ : 6 < 2 * m + 2 <;> simp [h₁, h₂] <;> omega

private theorem computableInPolyTime_largeGateCost :
    ComputableInPolyTime (largeGateCost Unbounded.signature) Unbounded.encOp encUnary := by
  have htoNat : ComputableInPolyTime Unbounded.Op.toNat Unbounded.encOp encUnary :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have _ := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 6) htoNat
  rw [show largeGateCost Unbounded.signature =
    fun op => if 6 < Unbounded.Op.toNat op then 1 else 0 from funext largeGateCost_eq]
  polytime

@[local fun_prop]
private theorem computableInPolyTime_lightWire (d : ℕ) {wf : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hw : ComputableInPolyTime wf encIn encNat) :
    ComputableInPolyTime (fun a => lightWire d (nf a) (gf a) (wf a)) encIn encBool := by
  have hweft := (Circuit.computableInPolyTime_rawDepthWithTable (σ := Unbounded.signature)
    Unbounded.encOp (largeGateCost Unbounded.signature) computableInPolyTime_largeGateCost).comp
    (hn.prod hg)
  have hdepth := (Circuit.computableInPolyTime_rawDepthTable (σ := Unbounded.signature)
    Unbounded.encOp).comp (hn.prod hg)
  have h1 := ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 0
    hweft hw
  have h2 := ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 0
    hdepth hw
  have hlen : ComputableInPolyTime (fun a => nf a + (gf a).length) encIn encUnary := by polytime
  have _ := ComputableInPolyTime.binary_lt.comp
    (hw.prod (ComputableInPolyTime.unary_to_binary.comp hlen))
  have _ := ComputableInPolyTime.unary_le' h1 (ComputableInPolyTime.const 1)
  have _ := ComputableInPolyTime.unary_le' h2 (ComputableInPolyTime.const d)
  polytime [lightWire]

/-- **Listing the outer certificates is polynomial-time**, for a fixed depth. -/
theorem computableInPolyTime_outerCerts (d : ℕ) {of : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (ho : ComputableInPolyTime of encIn encNat) :
    ComputableInPolyTime (fun a => outerCerts d (nf a) (gf a) (of a)) encIn
      (encList encClaimList) := by
  have _ := computableInPolyTime_claimLists d (Lf := fun a => (gf a).length) hn (by fun_prop)
  polytime [outerCerts]

/-- **Listing the refuters of claims is polynomial-time**, for a fixed depth. -/
theorem computableInPolyTime_refuters (d : ℕ) {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hc : ComputableInPolyTime cf encIn encClaimList) :
    ComputableInPolyTime (fun a => refuters d (nf a) (gf a) (cf a)) encIn
      (encList encClaimList) := by
  have _ := computableInPolyTime_claimLists d (Lf := fun a => (gf a).length) hn (by fun_prop)
  polytime [refuters]

end PolyTime

end Cslib.Complexity.WCS.ToDominatingSet
