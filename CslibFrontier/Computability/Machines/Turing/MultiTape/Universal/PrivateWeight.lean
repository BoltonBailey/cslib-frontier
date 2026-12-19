/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch
public import Cslib.Foundations.Data.BitString
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ClockedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Private weights of job lists

`privateWeight_univ` and `privateWeight_ofFn` factor the weight of a job list over the
vertices or addresses that produced it. Equal job strings still contribute independent
factors. Neither enumeration needs the controller bound on the number of jobs.

A single job is counted by a polynomial-time verdict. The native guess-and-verify machine of
`Counting.ClockedVerifier`, encoded by `Turing.MultiTapeTM.Universal.Signed.descCounting`, is
one fixed private processor that counts the accepted guesses of a job. It halts within the
private clock once the clock has room for a polynomial in the job length, and extra clock steps
leave the count unchanged.

## Main results

* `Turing.SignedReplay.PrivateBatch.privateWeight_univ`: one job per vertex contributes the
  product of the singleton weights.
* `Turing.SignedReplay.PrivateBatch.privateWeight_ofFn`: the same product, indexed by addresses.
* `Turing.SignedReplay.PrivateBatch.exists_privateWeight_eq_card_of_polyTime`: a verdict
  computable in polynomial time on guesses of a polynomial-time length has one signed
  description whose private weight on each job with enough clock room is its number of accepted
  guesses.
-/

public section

namespace Turing.SignedReplay.PrivateBatch

/-- Private choices for different occurrences are independent, even for repeated jobs. -/
private theorem privateWeight_eq_prod_singleton (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (jobs : List (List Bool)) :
    privateWeight n d jobs = (jobs.map fun j => privateWeight n d [j]).prod := by
  simp [privateWeight]

/-- One private job per vertex contributes the product of the singleton counts. -/
theorem privateWeight_univ {V : Type*} [Fintype V] (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (job : V → List Bool) :
    privateWeight n d (Finset.univ.toList.map job) = ∏ v, privateWeight n d [job v] := by
  rw [privateWeight_eq_prod_singleton, List.map_map, Finset.prod_map_toList]
  rfl

/-- In address order the product is indexed by the addresses themselves. -/
theorem privateWeight_ofFn {k : ℕ} (n : ℕ) (d : MultiTapeTM.Universal.Desc)
    (job : Fin k → List Bool) :
    privateWeight n d (List.ofFn job) = ∏ i, privateWeight n d [job i] := by
  rw [privateWeight_eq_prod_singleton, List.map_ofFn, List.prod_ofFn]
  rfl

open Cslib Cslib.Encoding MultiTapeTM

/-- **A polynomial-time verdict is counted by one signed processor.** Let the number `len a` of
guessed bits for a job `a` be computable in polynomial time, in unary, and let the verdict `f` be
computable in polynomial time on pairs of a job and a guess of that length. Then one signed
description has, at every private clock `n` with room for a fixed polynomial in the job length,
private weight on the encoded job equal to the number of accepted guesses. A verdict computable in
polynomial time on all pairs gives `hf` by `hf.comp (ComputableInPolyTime.of_eq fun _ => rfl)`. -/
theorem exists_privateWeight_eq_card_of_polyTime {α : Type*} (enc : α ↪ List Bool) (len : α → ℕ)
    (hlen : ComputableInPolyTime len enc encUnary) (f : α × List Bool → Bool)
    (hf : ComputableInPolyTime (f ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : α × List Bool => p.2.length = len p.1).trans
        (encProd enc encBits)) encBool) :
    ∃ (c d : ℕ) (P : Universal.Desc), ∀ (a : α) (n : ℕ), c * ((enc a).length + 1) ^ d ≤ n ^ 20 →
      privateWeight n P [enc a] =
        (Nat.card {tape : BitString (len a) // f (a, List.ofFn tape)} : ℤ) := by
  obtain ⟨Tl, Sl, hTl, -, hlenO⟩ := hlen.exists_computableInO
  obtain ⟨TV, SV, hTV, -, hfO⟩ :=
    (hf.of_enc_eq (encD := encBits) (g := fun x => [f x.val]) fun _ => rfl).exists_computableInO
  obtain ⟨cv, dv, hv⟩ := hTV.exists_le
  let budget (a : α) := cv * (2 * (enc a).length + len a + 2) ^ dv
  obtain ⟨K, k, Q, _, M, clock, hM, -, hclock, hrun⟩ :=
    MultiTapeCTM.exists_verifier_machine_onLength_bigO enc len Tl Sl hlenO.computableInO
      (fun p => [f p]) TV SV hfO.computableInO budget fun x => (hv x).trans <| by
        simp only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype,
          length_encProd, MultiTapeTM.encBits_apply, x.property, budget]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hclockPoly : PolyBounded (fun a => (enc a).length)
      fun a => K * (Tl a + (enc a).length + len a + budget a + 1) := by
    growth_poly [hTl, hlen.polyBounded]
  obtain ⟨c, d, hcd⟩ := hclockPoly.exists_le
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  refine ⟨c, d, Universal.Signed.descCounting e M, fun a n room => ?_⟩
  obtain ⟨halts, outputs⟩ := hrun a
  have hcount := outputs.countP_eq (· == [true])
  simp only [List.countP_map, Function.comp_def, List.cons_beq_cons, beq_true, BEq.rfl,
    Bool.and_true] at hcount
  rw [privateWeight_singleton, Universal.Signed.count_accepting_descCounting e M hM,
    MultiTapeCTM.acceptCount, halts.branchCount_eq (((hclock a).trans (hcd a)).trans room),
    halts.branchCount_eq_countP, hcount, BitString.countP_enumList, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end Turing.SignedReplay.PrivateBatch
