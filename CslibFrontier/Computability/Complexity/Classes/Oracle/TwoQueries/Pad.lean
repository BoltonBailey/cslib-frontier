/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Tactic.PolyTime

/-!
# Padding the requests to the satisfiable formulas

A request is a binary string, and it is answered by membership in `encCNF '' SAT`. A string that
is not the encoding of a formula is not in this set, and padding such a string must not turn it
into one. Here a string is padded by padding the formula it encodes, or the unsatisfiable formula
`[[]]` if it encodes none, with the tautological clause of `Cslib.Complexity.SAT.pad`. The
padded request is as long as an arbitrary polynomial-time unary length asks, and is answered as
the original request was (`Cslib.Complexity.TwoQueries.exists_pad`).

This is the padding of the proof of [Fortnow2026, Theorem 19]: the gap decoder
`Cslib.Complexity.TwoQueries.gap_decoding` is correct on strings no longer than the request, so the
request must be longer than every formula of the search that it serves.

## Main results

* `Cslib.Complexity.TwoQueries.exists_pad`: a polynomial-time padding of requests to
  `encCNF '' SAT`, to a length that is any polynomial-time unary function of the context.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The formula that a string stands for: its decoding when the string is the encoding of its
decoding, and the unsatisfiable formula with one empty clause otherwise. -/
private def cnfOfStr (w : Str) : CNF ℕ :=
  if encCNF (cnfDecoder.decode w) = w then cnfDecoder.decode w else [[]]

private theorem cnfOfStr_polyTime : ComputableInPolyTime cnfOfStr encBits encCNF := by
  unfold cnfOfStr
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    .of_eq fun _ => rfl
  have h := cnfDecoder.computableInPolyTime
  have h2 := henc.comp h
  polytime

/-- The formula with an empty clause is unsatisfiable. -/
private theorem not_mem_SAT_emptyClause : ([[]] : CNF ℕ) ∉ SAT := by
  rintro ⟨σ, hσ⟩
  simp [CNF.eval, Clause.eval] at hσ

/-- A string is in the image of `SAT` exactly when the formula it stands for is satisfiable. -/
private theorem mem_image_SAT_iff_cnfOfStr (w : Str) :
    w ∈ encCNF '' SAT ↔ cnfOfStr w ∈ SAT := by
  by_cases hw : encCNF (cnfDecoder.decode w) = w
  · simp only [cnfOfStr, hw, ↓reduceIte]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      simpa [cnfDecoder.decode_enc] using hφ
    · intro h
      exact ⟨_, h, hw⟩
  · simp only [cnfOfStr, hw, ↓reduceIte]
    refine iff_of_false ?_ not_mem_SAT_emptyClause
    rintro ⟨φ, -, rfl⟩
    exact hw (by rw [cnfDecoder.decode_enc])

/-- The formula that a string stands for is that of the encoding of a formula. -/
private theorem cnfOfStr_encCNF (φ : CNF ℕ) : cnfOfStr (encCNF φ) = φ := by
  simp [cnfOfStr, cnfDecoder.decode_enc]

/-- Padding a string through the formula it stands for preserves membership in the image of
`SAT`. -/
private theorem pad_mem_image_SAT_iff (w y : Str) :
    encCNF (SAT.pad (cnfOfStr w) y) ∈ encCNF '' SAT ↔ w ∈ encCNF '' SAT := by
  rw [mem_image_SAT_iff_cnfOfStr, cnfOfStr_encCNF, mem_image_SAT_iff_cnfOfStr]
  exact SAT.satisfiable_pad _ _

/-- **Padding of requests.** For a polynomial-time length `m a` in unary, there is a polynomial-time
padding of the strings, depending on a context `a`, that keeps their membership in
`encCNF '' SAT` and makes them at least `m a` long. -/
theorem exists_pad {α : Type} {enc : α ↪ List Bool} {m : α → ℕ}
    (hm : ComputableInPolyTime m enc encUnary) :
    ∃ pd : α × Str → Str, ComputableInPolyTime pd (encProd enc encBits) encBits ∧
      (∀ a w, pd (a, w) ∈ encCNF '' SAT ↔ w ∈ encCNF '' SAT) ∧
      ∀ a w, m a ≤ (pd (a, w)).length := by
  obtain ⟨c, d, hcd⟩ := SAT.computableInPolyTime_unpad.polyBounded_length.exists_le
  let k : α → ℕ := fun a => c * m a ^ d + 1
  have hk : ComputableInPolyTime (fun a => List.replicate (k a) false) enc encBits := by
    have := hm
    polytime [k]
  have hpad := SAT.computableInPolyTime_pad
  have hcnf := cnfOfStr_polyTime
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    .of_eq fun _ => rfl
  refine ⟨fun p => encCNF (SAT.pad (cnfOfStr p.2) (List.replicate (k p.1) false)), ?_,
    fun a w => pad_mem_image_SAT_iff w _, fun a w => ?_⟩
  · have hin : ComputableInPolyTime
        (fun p : α × Str => (cnfOfStr p.2, List.replicate (k p.1) false))
        (encProd enc encBits) (encProd encCNF encBits) :=
      (hcnf.comp (snd enc encBits)).prod (hk.comp (fst enc encBits))
    exact henc.comp (hpad.comp hin)
  · change m a ≤ (encCNF (SAT.pad (cnfOfStr w) (List.replicate (k a) false))).length
    by_contra hlt
    have h1 := hcd (SAT.pad (cnfOfStr w) (List.replicate (k a) false))
    rw [SAT.unpad_pad, encBits_apply, List.length_replicate] at h1
    have h2 : (encCNF (SAT.pad (cnfOfStr w) (List.replicate (k a) false))).length + 1 ≤ m a := by
      omega
    have h3 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d)
    have hk' : k a = c * m a ^ d + 1 := rfl
    omega

end Cslib.Complexity.TwoQueries
