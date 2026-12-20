/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BinaryField
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.KWiseIndependent.Polynomial
public import Mathlib.Algebra.BigOperators.Expect
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Sampling

/-!
# Polynomial restrictions with small circuit completions

A polynomial over the binary field hashes each address of a truth table. A prefix of the hash
determines whether its entry remains free. The next bit supplies the value of a fixed entry.

## Main results

* `Cslib.MCSP.complexity_polynomialRestriction_fill_false_le`: assigning zero to the free bits
  gives a truth table of a circuit of size at most `m + d * (13 * m ^ 2 + 8 * m) + 2 * b + 3`,
  where `m` is the arity, `d` the number of coefficients, and `b` the prefix length.
* `Cslib.MCSP.complexity_polynomialRestrictions_fill_false_le` gives the corresponding bound
  for a list of rounds, linear in the number of rounds.
* `Cslib.MCSP.polynomialRestrictions_apply`, `Cslib.MCSP.fill_polynomialRestrictions_append`: how
  rounds compose.
* `Cslib.MCSP.dens_filter_polynomialRestrictions_eq_none`: the probability that independent
  rounds leave an address free.
-/

public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean BitString
open scoped BigOperators Finset

variable {m d : ℕ}

/-- Bits of the polynomial hash at a binary-field input point in power-basis coordinates. -/
noncomputable def polynomialHashWord (hm : m ≠ 0) (coeff : Fin d → BinaryField m)
    (x : BitString m) : BitString m :=
  BinaryField.equivBits hm (Probability.polynomialHash coeff ((BinaryField.equivBits hm).symm x))

/-- At up to `d` distinct addresses the polynomial hash words are independent and uniform. -/
theorem isKWiseIndependentHash_polynomialRestriction_words (hm : m ≠ 0) :
    Probability.IsKWiseIndependentHash d
      (fun (coeff : Fin d → BinaryField m) (i : Fin (2 ^ m)) =>
        polynomialHashWord hm coeff ((BitString.equivFin m).symm i)) :=
  Probability.IsKWiseIndependentHash.map_equiv
    ((Probability.isKWiseIndependentHash_polynomialHash d).comp
      ((BinaryField.equivBits hm).symm.injective.comp (BitString.equivFin m).symm.injective))
    (BinaryField.equivBits hm).toEquiv

private def keep (b : Fin m) (word : BitString m) : Bool :=
  decide (∀ i : Fin b.val, word (i.castLE (Nat.le_of_lt b.isLt)) = false)

/-- Decode a hash word. The first `b.val` bits must all be zero to leave the entry free.
Otherwise use the next bit as the fixed value. -/
def decodeRestrictionWord (b : Fin m) (word : BitString m) : Option Bool :=
  if keep b word then none else some (word b)

/-- A polynomial restriction uses the hash of each address in `MCSP.truthTable` order. -/
@[expose] noncomputable def polynomialRestriction (coeff : Fin d → BinaryField m)
    (b : Fin m) : PartialAssignment (Fin (2 ^ m)) := fun i =>
  decodeRestrictionWord b (polynomialHashWord b.pos.ne' coeff ((BitString.equivFin m).symm i))

private theorem complexity_keep_and_fixedValue_le
    (coeff : Fin d → BinaryField m) (b : Fin m) :
    complexity interpretation (single fun x => keep b (polynomialHashWord b.pos.ne' coeff x)) ≤
      m + d * (13 * m ^ 2 + 8 * m) + 2 * b.val + 1 ∧
    complexity interpretation (single fun x =>
      !keep b (polynomialHashWord b.pos.ne' coeff x) &&
        polynomialHashWord b.pos.ne' coeff x b) ≤
      m + d * (13 * m ^ 2 + 8 * m) + 2 * b.val + 3 := by
  let w := polynomialHashWord b.pos.ne' coeff
  let available := Set.range fun j x => w x j
  obtain ⟨q, hq, hsize⟩ := exists_binaryFieldPolynomial_circuit b.pos.ne' coeff
  have hpoly : Synthesis interpretation (inputs m) available
      (m + d * (13 * m ^ 2 + 8 * m)) :=
    (Synthesis.circuit (s := inputs m) q (fun i x => x i) (fun i => ⟨i, rfl⟩)).mono
      Set.Subset.rfl (fun _ ⟨j, hj⟩ => ⟨j, hj ▸ funext fun x => congrFun (hq x) j⟩) hsize
  have hkeep : Synthesis interpretation available {fun x => keep b (w x)} (2 * b.val + 1) :=
    ((Synthesis.forall_mem Finset.univ
        (fun (i : Fin b.val) x => decide (w x (i.castLE b.isLt.le) = false)) (fun _ => 1)
        fun i _ => Synthesis.literal (s := available) ⟨i.castLE b.isLt.le, rfl⟩ false).congr_iff
      fun x => by simp [keep]).mono Set.Subset.rfl Set.Subset.rfl (by simp [Nat.mul_comm])
  have derive {f : BooleanFunction m} {k : ℕ} (H : Synthesis interpretation available {f} k) :
      complexity interpretation (single f) ≤ (m + d * (13 * m ^ 2 + 8 * m)) + k :=
    ((hpoly.extend _ H).mono Set.Subset.rfl Set.subset_union_right le_rfl).complexity_le
  exact ⟨(derive hkeep).trans (by omega),
    (derive (hkeep.not.and (.of_mem ⟨b, rfl⟩))).trans (by omega)⟩

/-- Filling the free entries with zero gives a truth table with a small De Morgan circuit.
The polynomial evaluation is shared by the prefix test and the bit at index `b`. -/
theorem complexity_polynomialRestriction_fill_false_le
    (coeff : Fin d → BinaryField m) (b : Fin m) :
    complexity interpretation (single ((truthTable m).symm
      ((polynomialRestriction coeff b).fill (fun _ => false)))) ≤
        m + d * (13 * m ^ 2 + 8 * m) + 2 * b.val + 3 := by
  have hcompletion : (truthTable m).symm ((polynomialRestriction coeff b).fill (fun _ => false))
      = fun x => !keep b (polynomialHashWord b.pos.ne' coeff x) &&
        polynomialHashWord b.pos.ne' coeff x b :=
    funext fun x => by
      simp only [truthTable_symm_apply, PartialAssignment.fill, polynomialRestriction,
        Equiv.symm_apply_apply, decodeRestrictionWord]
      cases keep b (polynomialHashWord b.pos.ne' coeff x) <;> simp
  rw [hcompletion]
  exact (complexity_keep_and_fixedValue_le coeff b).2

/-- Apply the rounds in list order. A bit fixed by an earlier round stays fixed. -/
noncomputable def polynomialRestrictions (b : Fin m) :
    List (Fin d → BinaryField m) → PartialAssignment (Fin (2 ^ m))
  | [] => PartialAssignment.empty
  | c :: cs => fun i =>
    match polynomialRestriction c b i with
    | none => polynomialRestrictions b cs i
    | some v => some v

@[simp] theorem polynomialRestrictions_nil (b : Fin m) :
    polynomialRestrictions (d := d) b [] = PartialAssignment.empty := by
  rw [polynomialRestrictions]

/-- A list of rounds fixes a position as the first round that fixes it. -/
theorem polynomialRestrictions_apply (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (i : Fin (2 ^ m)) :
    polynomialRestrictions b cs i = cs.findSome? fun c => polynomialRestriction c b i := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [polynomialRestrictions, List.findSome?_cons, ← ih]
    cases polynomialRestriction c b i <;> rfl

/-- A single round is its polynomial restriction. -/
@[simp] theorem polynomialRestrictions_singleton (b : Fin m)
    (c : Fin d → BinaryField m) :
    polynomialRestrictions b [c] = polynomialRestriction c b := funext fun i => by
  rw [polynomialRestrictions_apply, List.findSome?_cons]
  cases polynomialRestriction c b i <;> rfl

/-- Later rounds only fix positions that the earlier rounds leave free. -/
theorem extends_polynomialRestrictions_append (b : Fin m)
    (cs cs' : List (Fin d → BinaryField m)) :
    (polynomialRestrictions b (cs ++ cs')).Extends (polynomialRestrictions b cs) :=
  fun i v h => by
    simp only [polynomialRestrictions_apply, List.findSome?_append] at h ⊢
    rw [h, Option.some_or]

/-- Completion of a composed restriction equals successive completion by its individual rounds,
with an earlier round taking precedence. -/
theorem fill_polynomialRestrictions (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (x : BitString (2 ^ m)) :
    (polynomialRestrictions b cs).fill x =
      cs.foldr (fun c z => (polynomialRestriction c b).fill z) x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldr_cons, ← ih]
    funext i
    simp only [PartialAssignment.fill, polynomialRestrictions]
    cases polynomialRestriction c b i <;> rfl

/-- Completion after concatenated rounds is completion by the later rounds and then by the earlier
ones. -/
theorem fill_polynomialRestrictions_append (b : Fin m)
    (cs cs' : List (Fin d → BinaryField m)) (x : BitString (2 ^ m)) :
    (polynomialRestrictions b (cs ++ cs')).fill x =
      (polynomialRestrictions b cs).fill ((polynomialRestrictions b cs').fill x) := by
  simp only [fill_polynomialRestrictions, List.foldr_append]

/-- A list of rounds has a zero completion with circuit size at most linear in the number of
rounds, with an explicit bound accounting for the field evaluations and Boolean selectors. -/
theorem complexity_polynomialRestrictions_fill_false_le (b : Fin m)
    (cs : List (Fin d → BinaryField m)) :
    complexity interpretation (single ((truthTable m).symm
      ((polynomialRestrictions b cs).fill (fun _ => false)))) ≤
        1 + cs.length * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) := by
  induction cs with
  | nil => exact (Synthesis.const (s := inputs m) false).complexity_le.trans (by simp)
  | cons c cs ih =>
    let w := polynomialHashWord b.pos.ne' c
    let tail := (truthTable m).symm ((polynomialRestrictions b cs).fill (fun _ => false))
    have hcomp : (truthTable m).symm ((polynomialRestrictions b (c :: cs)).fill
        (fun _ => false)) = fun x => (keep b (w x) && tail x) || (!keep b (w x) && w x b) :=
      funext fun x => by
        simp only [truthTable_symm_apply, PartialAssignment.fill, polynomialRestrictions,
          polynomialRestriction, Equiv.symm_apply_apply, decodeRestrictionWord, tail, w]
        cases keep b (w x) <;> simp
    rw [hcomp]
    obtain ⟨hKeep, hValue⟩ := complexity_keep_and_fixedValue_le c b
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (complexity_or_le _ _).trans <| (Nat.add_le_add_right (Nat.add_le_add
      ((complexity_and_le _ _).trans (Nat.add_le_add_right (Nat.add_le_add hKeep ih) 1))
      hValue) 1).trans (by omega)

/-- The probability that an independently uniform hash word leaves its position free. -/
theorem expect_decodeRestrictionWord_none (b : Fin m) :
    (𝔼 w : BitString m, if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0) =
      ((2 : ℚ≥0) ^ b.val)⁻¹ := by
  classical
  let T := Finset.univ.map (Fin.castLEEmb b.isLt.le)
  have hc : #T = b.val := by simp [T]
  rw [Fintype.expect_boole, show ({w : BitString m | decodeRestrictionWord b w = none} : Finset _) =
      Finset.univ.filter (fun w : BitString m => T.restrict w = fun _ : T => false) from
    Finset.ext fun w => by simp [decodeRestrictionWord, keep, funext_iff, T]]
  simpa [hc] using (Probability.isKWiseIndependentHash_id (X := Fin m) (Y := Bool)
    b.val).dens_filter_restrict_eq (T := T) hc.le (fun _ => false)

/-- Among fixed positions the two Boolean values have equal mass, by flipping the sign bit. -/
theorem expect_decodeRestrictionWord_some_eq (b : Fin m) (v : Bool) :
    (𝔼 w : BitString m, if decodeRestrictionWord b w = some v then (1 : ℚ≥0) else 0) =
      𝔼 w : BitString m, if decodeRestrictionWord b w = some false then (1 : ℚ≥0) else 0 := by
  cases v
  · rfl
  · let flip (w : BitString m) := Function.update w b (!(w b))
    have hinv : Function.Involutive flip := fun w => by
      simp [flip, Function.update_idem, Function.update_eq_self]
    have hkeep (w : BitString m) : keep b (flip w) = keep b w := by
      have hne (i : Fin b.val) : i.castLE b.isLt.le ≠ b := Fin.ne_of_lt i.isLt
      simp [keep, flip, Function.update_of_ne (hne _)]
    refine Fintype.expect_equiv hinv.toPerm _ _ fun w => ?_
    simp only [Function.Involutive.coe_toPerm, decodeRestrictionWord, hkeep, flip,
      Function.update_self]
    by_cases hk : keep b w <;> by_cases hw : w b <;> simp [hk, hw]

/-- With independently sampled seed vectors, `r` rounds all leave a given address free with
probability `2 ^ (-b.val r)`. -/
theorem dens_filter_polynomialRestrictions_eq_none (hd : 1 ≤ d) (b : Fin m)
    (r : ℕ) (i : Fin (2 ^ m)) :
    Finset.dens {cs : Fin r → Fin d → BinaryField m |
        polynomialRestrictions b (List.ofFn cs) i = none} =
      (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r := by
  classical
  have hone : Finset.dens {c : Fin d → BinaryField m |
        decodeRestrictionWord b (polynomialHashWord b.pos.ne' c ((BitString.equivFin m).symm i)) =
          none} =
      ((2 : ℚ≥0) ^ b.val)⁻¹ := by
    have h1 := (isKWiseIndependentHash_polynomialRestriction_words (d := d) b.pos.ne').expect_prod
      (T := {i}) (by simpa using hd)
      (fun _ w => if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0)
    simp only [Finset.prod_singleton, expect_decodeRestrictionWord_none] at h1
    rwa [Fintype.expect_boole, NNRat.cast_id] at h1
  rw [show ({cs : Fin r → Fin d → BinaryField m |
        polynomialRestrictions b (List.ofFn cs) i = none} : Finset _) =
      Fintype.piFinset fun _ : Fin r =>
        {c | decodeRestrictionWord b
          (polynomialHashWord b.pos.ne' c ((BitString.equivFin m).symm i)) = none} from
    Finset.ext fun cs => by
      simp [polynomialRestrictions_apply, List.findSome?_eq_none_iff, polynomialRestriction,
        List.mem_ofFn],
    Fintype.dens_piFinset_const, hone, Fintype.card_fin]

/-- With independently sampled seed vectors, each round keeps a given address with probability
`2 ^ (-b.val)`. Summing the survival probabilities over the addresses gives the mean free count. -/
theorem expect_card_free_polynomialRestrictions_eq (hd : 1 ≤ d)
    (b : Fin m) (r : ℕ) :
    (𝔼 cs : Fin r → Fin d → BinaryField m,
      (#(polynomialRestrictions b (List.ofFn cs)).free : ℚ≥0)) =
      (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r := by
  classical
  simp_rw [PartialAssignment.free, ← Finset.sum_boole]
  rw [Finset.expect_sum_comm]
  simp [Fintype.expect_boole, dens_filter_polynomialRestrictions_eq_none hd b r]

end Cslib.MCSP
