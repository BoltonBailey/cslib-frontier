/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.CeqP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.SharpP

import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-hierarchy collapse from `C=P ⊆ coNP`

We prove that if every `C=P` language lies in `coNP` across all encodings, then the polynomial
hierarchy collapses to `Σ₂^P`, via Toda's theorem (`PH ⊆ BP·⊕P` and single-bit `#P` reduction).
As an immediate corollary, if equality of every pair of `#P` functions is witnessed by the zero
set of a `#P` function, then `C=P = coNP` and `PH = Σ₂^P`.

## Main results

* `Cslib.Complexity.PH_eq_SigmaP_two_of_CeqP_subset_coNP`: `C=P ⊆ coNP` implies `PH = Σ₂^P`.
* `Cslib.Complexity.CeqP_eq_coNP_and_PH_eq_SigmaP_two_of_sharpP_eq_zero_test`: `#P` zero-testing
  for equality of `#P` functions implies `C=P = coNP` and `PH = Σ₂^P`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

private theorem ofBits_ofFn_testBit (n m : ℕ) (hn : n < 2 ^ m) :
    ofBits (List.ofFn fun i : Fin m => n.testBit i.val) = n := by
  have heq : (fun i : Fin m => n.testBit i.val) = (Cslib.BitString.equivFin m).symm ⟨n, hn⟩ := by
    funext i
    exact (Cslib.BitString.equivFin_symm_apply ⟨n, hn⟩ i).symm
  rw [heq, ofBits_ofFn, Equiv.apply_symm_apply]

private theorem testBit_iff_exists_bits {n k M : ℕ} (hn : n < 2 ^ M) :
    n.testBit k = true ↔
      ∃ w : List Bool, w.length = M + k ∧
        n = ofBits (w.take M) * 2 ^ (k + 1) + 2 ^ k + ofBits (w.drop M) := by
  constructor
  · intro hbit
    have hodd : (n / 2 ^ k) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbit
      exact hbit
    let q := n / 2 ^ (k + 1)
    let rem := n % 2 ^ k
    have hq_lt : q < 2 ^ M := (Nat.div_le_self n _).trans_lt hn
    have hrem_lt : rem < 2 ^ k := Nat.mod_lt n (by positivity)
    let w₁ : List Bool := List.ofFn fun i : Fin M => q.testBit i.val
    let w₂ : List Bool := List.ofFn fun i : Fin k => rem.testBit i.val
    refine ⟨w₁ ++ w₂, by simp [w₁, w₂], ?_⟩
    have hw1 : (w₁ ++ w₂).take M = w₁ := by
      rw [List.take_left' (by simp [w₁])]
    have hw2 : (w₁ ++ w₂).drop M = w₂ := by
      rw [List.drop_left' (by simp [w₁])]
    rw [hw1, hw2, ofBits_ofFn_testBit q M hq_lt, ofBits_ofFn_testBit rem k hrem_lt]
    have h1 := Nat.div_add_mod n (2 ^ k)
    have h2 := Nat.div_add_mod (n / 2 ^ k) 2
    have hq_eq : n / 2 ^ k / 2 = q := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hq_eq, hodd] at h2
    have h3 : 2 ^ k * (2 * q + 1) + rem = n := by
      rw [h2]; exact h1
    have h4 : q * 2 ^ (k + 1) + 2 ^ k + rem = 2 ^ k * (2 * q + 1) + rem := by
      rw [pow_succ]; ring
    linarith
  · rintro ⟨w, hwlen, hEq⟩
    have hdrop_len : (w.drop M).length = k := by simp [hwlen]
    have hrem : ofBits (w.drop M) < 2 ^ k := by
      simpa [hdrop_len] using ofBits_lt_two_pow (w.drop M)
    have hdiv : n / 2 ^ k = 2 * ofBits (w.take M) + 1 := by
      have hpos : 0 < 2 ^ k := by positivity
      have hrewrite : n = ofBits (w.drop M) + 2 ^ k * (2 * ofBits (w.take M) + 1) := by
        rw [hEq, pow_succ]; ring
      rw [hrewrite, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hrem, Nat.zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, decide_eq_true_eq]
    omega

/-- Toda-based collapse from `C=P ⊆ coNP` to `PH = Σ₂^P`: if every `C=P` language lies in `coNP`
across all encodings, then the polynomial hierarchy collapses to `Σ₂^P`. -/
theorem PH_eq_SigmaP_two_of_CeqP_subset_coNP
    (hCeq : ∀ {β : Type} (encB : β ↪ List Bool), CeqP encB ⊆ coNP encB)
    {α : Type} (enc : α ↪ List Bool) :
    PH enc = SigmaP 2 enc := by
  refine Set.Subset.antisymm ?_ (fun _ hA => Set.mem_iUnion.mpr ⟨2, hA⟩)
  intro L hL
  have hBP : L ∈ BPOp enc (ParityP (encPair enc encBits)) := PH_subset_BPOp_ParityP hL
  obtain ⟨f, hf, p, hbit⟩ := exists_SharpP_testBit_of_mem_BPOp_ParityP hBP
  obtain ⟨r, hr⟩ := SharpP.exists_le_two_pow hf
  let R : α → ℕ := fun a => r.eval (enc a).length + 1
  let P : α → ℕ := fun a => p.eval (enc a).length
  let rhs : α × List Bool → ℕ := fun x =>
    ofBits (x.2.take (R x.1)) * 2 ^ (P x.1 + 1) + 2 ^ (P x.1) + ofBits (x.2.drop (R x.1))
  let B : Set (α × List Bool) := {x | f x.1 = rhs x}
  have hR_poly : ComputableInPolyTime (fun x : α × List Bool => R x.1)
      (encPair enc encBits) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((((ComputableInPolyTime.unary_eval r).comp
        (ComputableInPolyTime.encoding_length enc)).comp
          (ComputableInPolyTime.fst enc encBits)).prod (ComputableInPolyTime.const 1))
  have hP_poly : ComputableInPolyTime (fun x : α × List Bool => P x.1)
      (encPair enc encBits) encUnary :=
    ((ComputableInPolyTime.unary_eval p).comp
      (ComputableInPolyTime.encoding_length enc)).comp (ComputableInPolyTime.fst enc encBits)
  have hP1_poly : ComputableInPolyTime (fun x : α × List Bool => P x.1 + 1)
      (encPair enc encBits) encUnary :=
    ComputableInPolyTime.unary_add.comp (hP_poly.prod (ComputableInPolyTime.const 1))
  have hrhs_poly : ComputableInPolyTime rhs (encPair enc encBits) encNat := by
    have hq : ComputableInPolyTime (fun x : α × List Bool => ofBits (x.2.take (R x.1)))
        (encPair enc encBits) encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hR_poly)
    have hrem : ComputableInPolyTime (fun x : α × List Bool => ofBits (x.2.drop (R x.1)))
        (encPair enc encBits) encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd enc encBits) hR_poly)
    have hpow1 : ComputableInPolyTime (fun x : α × List Bool => 2 ^ (P x.1 + 1))
        (encPair enc encBits) encNat :=
      ComputableInPolyTime.binary_two_pow.comp hP1_poly
    have hpow0 : ComputableInPolyTime (fun x : α × List Bool => 2 ^ P x.1)
        (encPair enc encBits) encNat :=
      ComputableInPolyTime.binary_two_pow.comp hP_poly
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hq hpow1) hpow0) hrem
  have hB_CeqP : B ∈ CeqP (encPair enc encBits) := by
    refine mem_CeqP_iff_exists_SharpP.mpr ⟨fun x => f x.1,
      SharpP.comp_mem hf (ComputableInPolyTime.fst enc encBits),
      rhs, mem_SharpP_of_polyTime hrhs_poly, fun _ => Iff.rfl⟩
  have hB_Pi1 : B ∈ PiP 1 (encPair enc encBits) := by
    rw [PiP_one_eq_coNP]
    exact hCeq (encPair enc encBits) hB_CeqP
  refine mem_SigmaP_succ_iff.mpr ⟨r + 1 + p, B, hB_Pi1, ?_⟩
  ext a
  have hlt : f a < 2 ^ R a := by
    have h1 := hr a
    have h2 : 2 ^ r.eval (enc a).length < 2 ^ (r.eval (enc a).length + 1) :=
      Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    exact h1.trans_lt h2
  rw [hbit a, testBit_iff_exists_bits hlt]
  simp only [Set.mem_ofPred_eq, B, rhs, R, P, Polynomial.eval_add, Polynomial.eval_one]

/-- If equality of every pair of `#P` functions is characterized by the zero set of a `#P`
function across all encodings, then `C=P = coNP` and `PH = Σ₂^P`. -/
theorem CeqP_eq_coNP_and_PH_eq_SigmaP_two_of_sharpP_eq_zero_test
    (hsq : ∀ {β : Type} (encB : β ↪ List Bool) (f g : β → ℕ),
      f ∈ SharpP encB → g ∈ SharpP encB →
      ∃ h ∈ SharpP encB, ∀ b, h b = 0 ↔ f b = g b) :
    (∀ {β : Type} (encB : β ↪ List Bool), CeqP encB = coNP encB) ∧
    (∀ {α : Type} (enc : α ↪ List Bool), PH enc = SigmaP 2 enc) := by
  have hsub : ∀ {β : Type} (encB : β ↪ List Bool), CeqP encB ⊆ coNP encB := by
    intro β encB A hA
    obtain ⟨f, hf, g, hg, hfg⟩ := mem_CeqP_iff_exists_SharpP.mp hA
    obtain ⟨h, hh, hzero⟩ := hsq encB f g hf hg
    change Aᶜ ∈ NP encB
    refine mem_NP_iff_exists_SharpP.mpr ⟨h, hh, fun b => ?_⟩
    simp only [Set.mem_compl_iff, hfg b, ← hzero b]
    omega
  refine ⟨fun encB => Set.Subset.antisymm (hsub encB) coNP_subset_CeqP,
    fun enc => PH_eq_SigmaP_two_of_CeqP_subset_coNP hsub enc⟩

end Cslib.Complexity
