/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Checking the clauses of a decoded formula against a padded truth table

A table of `2 ^ m` bits is a function on `m` inputs, and a formula whose variables are `r`-bit
addresses, with `r ≤ m`, is evaluated at the function that pads each address with `m - r` trailing
`false` bits (`Cslib.Circuits.Boolean.SuccinctVerifier.restrictPad`). A clause of the formula,
decoded by a circuit from its number, is then checked against the table by reading the table at
three addresses (`Cslib.Circuits.Boolean.SuccinctVerifier.clauseSatPad`), and checking all clauses
below a logarithmic cap is polynomial time in the table.

## Main definitions

* `Cslib.Circuits.Boolean.SuccinctVerifier.padSubst`,
  `Cslib.Circuits.Boolean.SuccinctVerifier.restrictPad`: the padding of the inputs, and the
  restriction of a function to the padded inputs.
* `Cslib.Circuits.Boolean.SuccinctVerifier.clauseSatPad`: the check of one decoded clause.

## Main results

* `Cslib.Circuits.Boolean.SuccinctVerifier.clauseSatPad_ofFn_iff`: the check agrees with the
  evaluation of the clause at the restricted function.
* `Cslib.Circuits.Boolean.SuccinctVerifier.computableInPolyTime_all_clauseSatPad`: checking the
  clauses below the cap is polynomial time.

## References

* [R. Williams, *Natural Proofs versus Derandomization*][Williams2016]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.SuccinctVerifier

open MCSP Complexity
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime

/-- Coordinate substitution padding `r`-bit inputs to `m` bits with trailing `false` bits. -/
def padSubst (r m : ℕ) : Fin m → Fin r ⊕ Bool :=
  fun i => if hi : i.val < r then .inl ⟨i.val, hi⟩ else .inr false

/-- Restrict a Boolean function on `m` bits to `r` bits by padding trailing bits with `false`. -/
def restrictPad (r : ℕ) {m : ℕ} (f : BooleanFunction m) : BooleanFunction r :=
  fun y => f (substitute (padSubst r m) y)

/-- Evaluate a single 3-literal clause decoded by `code` at clause address `idx` against a truth
table `T` on `m ≥ r` bits, padding each `r`-bit variable address with `m - r` trailing `false` bits
so it matches `restrictPad`. -/
def clauseSatPad (code : CircuitCode) (r m : ℕ) (T idx : List Bool) : Bool :=
  let out := evalCircuitOutputs code idx
  let litSat (j : ℕ) : Bool :=
    let off := j * (r + 1)
    let addr := (out.drop off).take r ++ List.replicate (m - r) false
    let sign := out.getD (off + r) false
    MCSP.tableValue T addr == sign
  litSat 0 || litSat 1 || litSat 2

/-- The decoded clause check on the table of a truth table agrees with the clause evaluated at the
padded function. -/
theorem clauseSatPad_ofFn_iff {q r m : ℕ} (hrm : r ≤ m)
    (D : Circuit signature q (3 * (r + 1))) (T : List Bool) (idx : BitString q) :
    clauseSatPad D.code r m T (List.ofFn idx) = true ↔
      (SuccinctVerifier.clause D idx).eval (restrictPad r (MCSP.tableFunction m T)) = true := by
  set out := List.ofFn (D.eval interpretation idx)
  have hlit (j : Fin 3) :
      (MCSP.tableValue T ((out.drop (j.val * (r + 1))).take r ++ List.replicate (m - r) false) ==
        out.getD (j.val * (r + 1) + r) false) = true ↔
      restrictPad r (MCSP.tableFunction m T)
        (fun i => D.eval interpretation idx (SuccinctVerifier.addressWire r j i)) =
        D.eval interpretation idx (SuccinctVerifier.signWire r j) := by
    have hlt : j.val * (r + 1) + r < 3 * (r + 1) := (SuccinctVerifier.signWire r j).isLt
    rw [beq_iff_eq, show (out.drop (j.val * (r + 1))).take r ++ List.replicate (m - r) false =
      List.ofFn (substitute (padSubst r m) fun i =>
        D.eval interpretation idx (SuccinctVerifier.addressWire r j i)) from
      List.ext_getElem (by grind) fun k _ _ => by
        by_cases hk : k < r
        · rw [List.getElem_append_left (by grind)]
          simp only [out, List.getElem_take, List.getElem_drop, List.getElem_ofFn, substitute,
            padSubst, hk, ↓reduceDIte, Sum.elim_inl, SuccinctVerifier.addressWire]
        · rw [List.getElem_append_right (by grind)]
          simp only [List.getElem_replicate, List.getElem_ofFn, substitute, padSubst, hk,
            ↓reduceDIte, Sum.elim_inr, id_eq],
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]
    rfl
  rw [SuccinctVerifier.eval_clause_eq_true_iff, clauseSatPad, evalCircuitOutputs_code,
    Bool.or_eq_true, Bool.or_eq_true, hlit ⟨0, by decide⟩, hlit ⟨1, by decide⟩, hlit ⟨2, by decide⟩]
  simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  tauto

/-- Shared polynomial-time certificate for checking all clauses of a decoded succinct 3-CNF against
a padded truth table `p.2` when clause indices are capped at `Nat.log 2 p.2.length + 2`. -/
theorem computableInPolyTime_all_clauseSatPad
    {x : List Bool × List Bool → List Bool} {q r m : List Bool → ℕ}
    {D : ∀ u, Circuit signature (q u) (3 * (r u + 1))}
    (hx : ComputableInPolyTime x (encProd encBits encBits) encBits)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hm : ComputableInPolyTime m encBits encUnary)
    (hD : ComputableInPolyTime (fun u => (D u).code) encBits encCode) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (BitString.enumList (min (q (x p)) (Nat.log 2 p.2.length + 2))).all
          (clauseSatPad (D (x p)).code (r (x p)) (m (x p)) p.2))
      (encProd encBits encBits) encBool := by
  let encP := encProd encBits encBits
  refine allWithInput (bitsEnumList_of_polyBounded (by polytime)
    ⟨fun L => 4 * (L + 1), by fun_prop, fun p => ?_⟩) ?_
  · dsimp only
    have hTle : p.2.length ≤ (encProd encBits encBits p).length := by enc_len
    have hlog := (Nat.pow_le_pow_right two_pos (Nat.log_mono_right
      (Nat.le_succ p.2.length))).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
    have hmin := (Nat.pow_le_pow_right two_pos
      (min_le_right (q (x p)) (Nat.log 2 p.2.length + 2))).trans_eq (pow_add 2 _ 2)
    omega
  · have hD' : ComputableInPolyTime (fun q_in : (List Bool × List Bool) × List Bool =>
        (D (x q_in.1)).code) (encProd encP encBits) encCode := by polytime
    polytime [clauseSatPad]

end Cslib.Circuits.Boolean.SuccinctVerifier
