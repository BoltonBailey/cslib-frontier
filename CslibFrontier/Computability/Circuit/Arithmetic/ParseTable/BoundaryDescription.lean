/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryMatrix
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The public description's boundary-index field

Reserve one word for the shifted Laurent exponent, one for the scalar-basis index and one
per ordinary exponent. Coordinate range checks characterize exactly the encodings of valid
boundary indices. The bit-string equivalence gives one valid guess per matrix index.

This is a coordinatewise encoding of the guessed index in Section 19 of
[OpenAI2026HamiltonianPermanent]. It permits unused bit patterns and rejects them by
range checks. It does not require a minimal-length code for the whole index.

## Main results

* `indexWordEquiv` identifies legal word tuples with the actual boundary indices.
* `indexWords_rows_eq_iff` shows that two memory rows holding encoded indices agree exactly
  when the indices do.
* `indexBitsEquiv` identifies legal guesses with the same indices at any sufficient width.
* `indexBitsEquiv_apply` reads back one numeric coordinate without unfolding either map.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 19,
  proof of Theorem 12.2, border.tex, lines 35–46][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] {h b H : ℕ}
  (e : ι ≃ Fin h) (basisIndex : β ≃ Fin b)

/-- Range checks on the fixed-width words encoding one test matrix index. -/
@[expose] def ValidIndexWords (h b H : ℕ) (v : Fin (h + 2) → ℕ) : Prop :=
  v 0 ≤ 2 * H ∧ v (0 : Fin (h + 1)).succ < b ∧ ∀ i : Fin h, v i.succ.succ ≤ H

instance (v : Fin (h + 2) → ℕ) : Decidable (ValidIndexWords h b H v) := by
  unfold ValidIndexWords
  infer_instance

/-- Store the distinguished coordinate shifted by `H`, followed by the basis index and
the ordinary coordinates in their supplied finite enumeration order. -/
@[expose] def indexWords (I : Index ι β H) : Fin (h + 2) → ℕ :=
  Fin.cons ((I.1.val none + H).toNat)
    (Fin.cons (basisIndex I.2).val (fun i => (I.1.val (some (e.symm i))).toNat))

/-- The accepted coordinate tuples are in bijection with the actual boundary indices. -/
def indexWordEquiv : Index ι β H ≃ {v : Fin (h + 2) → ℕ // ValidIndexWords h b H v} where
  toFun I := ⟨indexWords e basisIndex I, by
    obtain ⟨hx, ht, hu⟩ := mem_testBox.mp I.1.property
    have := hu none
    refine ⟨?_, (basisIndex I.2).isLt, fun i => ?_⟩
    · change (I.1.val none + H).toNat ≤ 2 * H
      omega
    · change (I.1.val (some (e.symm i))).toNat ≤ H
      have := hu (some (e.symm i))
      omega⟩
  invFun v := (⟨(fun j => j.elim ((v.val 0 : ℤ) - H)
      (fun i => (v.val (e i).succ.succ : ℤ))), mem_testBox.mpr (by
    obtain ⟨ht, _, hx⟩ := v.property
    refine ⟨fun i => ?_, ?_, fun j => ?_⟩
    · simp
    · simp
    · cases j with
      | none => change (v.val 0 : ℤ) - H ≤ H; omega
      | some i =>
        change (v.val (e i).succ.succ : ℤ) ≤ H
        exact_mod_cast hx (e i))⟩, basisIndex.symm ⟨v.val (0 : Fin (h + 1)).succ, by
          obtain ⟨_, hs, _⟩ := v.property
          exact hs⟩)
  left_inv I := by
    obtain ⟨hx, ht, hu⟩ := mem_testBox.mp I.1.property
    apply Prod.ext
    · apply Subtype.ext
      funext j
      cases j with
      | none =>
        change (((I.1.val none + H).toNat : ℕ) : ℤ) - H = I.1.val none
        omega
      | some i =>
        simpa [indexWords] using hx i
    · simp [indexWords]
  right_inv v := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [indexWords]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [indexWords]
      · simp [indexWords]

/-- Two memory rows that store the word encodings of two boundary indices agree word by word
exactly when the indices are equal. -/
theorem indexWords_rows_eq_iff {I J : Index ι β H} {mem : ℕ → ℕ} {left right : ℕ}
    (hI : ∀ j : Fin (h + 2), mem (left + j) = indexWords e basisIndex I j)
    (hJ : ∀ j : Fin (h + 2), mem (right + j) = indexWords e basisIndex J j) :
    (∀ j < h + 2, mem (left + j) = mem (right + j)) ↔ I = J := by
  refine ⟨fun he => (indexWordEquiv e basisIndex).injective <| Subtype.ext <| funext fun j =>
    (hI j).symm.trans ((he j j.isLt).trans (hJ j)), ?_⟩
  rintro rfl j hj
  exact (hI ⟨j, hj⟩).trans (hJ ⟨j, hj⟩).symm

/-- Each of the `h + 2` occupied words fits in the common RAM width. -/
theorem indexWords_fits (I : Index ι β H) (w : ℕ) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) :
    ∀ j, Cslib.WordRAM.Fits w (indexWords e basisIndex I j) := by
  obtain ⟨ht, hs, hx⟩ := ((indexWordEquiv e basisIndex) I).property
  intro j
  refine Fin.cases (ht.trans_lt hH) (fun j => ?_) j
  refine Fin.cases (hs.trans_le hb) (fun i => ?_) j
  exact (hx i).trans_lt (by omega)

/-- The actual fixed-length binary guesses surviving the coordinate checks enumerate
each legal matrix index exactly once. -/
def indexBitsEquiv (w : ℕ) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) :
    Index ι β H ≃ {bits : Fin (h + 2) → Cslib.BitString w // ValidIndexWords h b H
      (fun j => (Cslib.BitString.equivFin w (bits j)).val)} :=
  let E := indexWordEquiv (H := H) e basisIndex
  let D := Cslib.BitString.equivFin w
  E.trans
    { toFun := fun v =>
        have hw (j) : v.val j < 2 ^ w := by
          have he := congrFun (congrArg Subtype.val (E.apply_symm_apply v)) j
          exact he ▸ indexWords_fits e basisIndex (E.symm v) w hH hb j
        ⟨fun j => D.symm ⟨v.val j, hw j⟩, by
          simpa only [D, Equiv.apply_symm_apply] using v.property⟩
      invFun := fun bs => ⟨fun j => (D (bs.val j)).val, bs.property⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => congrArg Fin.val (D.apply_symm_apply _))
      right_inv := fun _ => Subtype.ext (funext fun _ => D.symm_apply_apply _) }

/-- Decoding any word of a bit-string guess gives the corresponding index word. -/
theorem indexBitsEquiv_apply (w : ℕ) (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w)
    (I : Index ι β H) (j : Fin (h + 2)) :
    (Cslib.BitString.equivFin w ((indexBitsEquiv e basisIndex w hH hb I).val j)).val =
      indexWords e basisIndex I j := by
  simp only [indexBitsEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
    indexWordEquiv]

end Cslib.CartierRow
