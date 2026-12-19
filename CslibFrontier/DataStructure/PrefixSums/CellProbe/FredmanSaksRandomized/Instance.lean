/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PrefixSums.CellProbe.LowerBound
public import CslibFrontier.Foundations.Data.Nat.Radix.Reversal

/-!
# Amortized chronogram hard instance for dynamic prefix parity

Defines the bit-reversed `β ^ L`-step update sequence (`fsUpdates`), its prefixes (`fsPrefix`),
query indices (`fsQueryIdx`), full prefix-plus-query sequences (`fsFullSeq`), target parity
answers (`fsAnswer`), and pointwise chronogram correctness (`FSAnswersOn`) on `Op n`, together
with the exact answer identity `prefixParity_fsPrefix`.

## Main definitions

* `Cslib.DataStructure.PrefixSums.CellProbe.FSInput`: bit-assignment inputs for the `β ^ L`-step
  amortized chronogram sequence.
* `Cslib.DataStructure.PrefixSums.CellProbe.fsUpdates`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsPrefix`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsQueryIdx`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsFullSeq`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsAnswer`: the bit-reversed update sequence, prefixes,
  query indices, full sequences, and target parity answers.
* `Cslib.DataStructure.PrefixSums.CellProbe.FSAnswersOn`: pointwise correctness on a single
  `(t, X, q)` chronogram instance.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.prefixParity_fsPrefix`: prefix parity after
  `fsPrefix` equals `fsAnswer`.
* `Cslib.DataStructure.PrefixSums.CellProbe.AnswersQueries.fsAnswersOn`: global prefix-parity
  correctness implies pointwise chronogram correctness.

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
-/

public section

namespace Cslib.DataStructure.PrefixSums.CellProbe

open Finset Cslib.CellProbe Cslib.Radix

/-- Inputs for the `β ^ L`-step amortized Fredman–Saks sequence. -/
abbrev FSInput (β L : ℕ) : Type := Fin (β ^ L) → ZMod 2

section HardSeq

variable {β L n : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n)

/-- Full `β ^ L`-update sequence writing `X s` at `rev β L s`. -/
@[expose] def fsUpdates (X : FSInput β L) : List (Op n) :=
  List.ofFn fun s : Fin (β ^ L) =>
    Op.update ⟨rev β L s, (rev_lt hβ L s).trans_le hn⟩ (X s)

/-- Prefix of `fsUpdates` of length `t < β ^ L`. -/
@[expose] def fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) : List (Op n) :=
  (fsUpdates hβ hn X).take t.val

/-- Query index for `q < β ^ L`. -/
def fsQueryIdx (q : Fin (β ^ L)) : Fin n :=
  ⟨q.val, q.isLt.trans_le hn⟩

/-- Sequence of prefix updates followed by a single query at `q`. -/
@[expose] def fsFullSeq (X : FSInput β L) (t q : Fin (β ^ L)) : List (Op n) :=
  fsPrefix hβ hn X t ++ [.query (fsQueryIdx hn q)]

/-- Answer to query `q` after running the first `t` updates of `X`. -/
@[expose] def fsAnswer (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) : ZMod 2 :=
  ∑ s : Fin (β ^ L), if s.val < t.val ∧ rev β L s.val ≤ q.val then X s else 0

@[simp]
theorem length_fsUpdates (X : FSInput β L) : (fsUpdates hβ hn X).length = β ^ L := by
  simp [fsUpdates]

@[simp]
theorem length_fsPrefix (X : FSInput β L) (t : Fin (β ^ L)) :
    (fsPrefix hβ hn X t).length = t.val := by
  simp [fsPrefix, length_fsUpdates]

@[simp]
theorem length_fsFullSeq (X : FSInput β L) (t q : Fin (β ^ L)) :
    (fsFullSeq hβ hn X t q).length = t.val + 1 := by
  simp [fsFullSeq]

/-- Every operation in `fsUpdates` is an `.update`. -/
theorem mem_fsUpdates_isUpdate (X : FSInput β L) {o : Op n} (ho : o ∈ fsUpdates hβ hn X) :
    ∃ i b, o = .update i b := by
  obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ho
  exact ⟨_, _, rfl⟩

/-- Every operation in `fsPrefix` is an `.update`. -/
theorem mem_fsPrefix_isUpdate (X : FSInput β L) (t : Fin (β ^ L)) {o : Op n}
    (ho : o ∈ fsPrefix hβ hn X t) :
    ∃ i b, o = .update i b :=
  mem_fsUpdates_isUpdate hβ hn X (List.mem_of_mem_take ho)

/-- Running `fsFullSeq` appends the final query output to the prefix transcript. -/
theorem runSeq_fsFullSeq_fst {S w : ℕ} (D : IndexedScheme (Op n) Result S w)
    (X : FSInput β L) (t q : Fin (β ^ L)) :
    (D.runSeq (fsFullSeq hβ hn X t q)).1 =
      (D.runSeq (fsPrefix hβ hn X t)).1 ++
        [⟨.query (fsQueryIdx hn q),
          ((D.step t.val (.query (fsQueryIdx hn q))).run
            (D.runSeq (fsPrefix hβ hn X t)).2).1⟩] := by
  unfold IndexedScheme.runSeq fsFullSeq
  rw [D.runInterval_append, zero_add, length_fsPrefix]
  rfl

private theorem update_mem_fsPrefix_iff {X : FSInput β L} {t : Fin (β ^ L)} {i : Fin n}
    {b : ZMod 2} :
    Op.update i b ∈ fsPrefix hβ hn X t ↔
      ∃ s : Fin (β ^ L), s.val < t.val ∧ i.val = rev β L s.val ∧ b = X s := by
  unfold fsPrefix fsUpdates
  rw [List.mem_take_iff_getElem]
  simp only [List.length_ofFn, Nat.min_eq_left t.isLt.le, List.getElem_ofFn, Op.update.injEq,
    Fin.ext_iff]
  exact ⟨fun ⟨m, hm, hi, hb⟩ => ⟨⟨m, hm.trans t.isLt⟩, hm, hi.symm, hb.symm⟩,
    fun ⟨s, hs, hi, hb⟩ => ⟨s.val, hs, hi.symm, hb.symm⟩⟩

private theorem arrayOf_fsPrefix_apply (X : FSInput β L) (t : Fin (β ^ L)) (i : Fin n) :
    arrayOf (fsPrefix hβ hn X t) i =
      if i.val < β ^ L ∧ rev β L i.val < t.val then X ⟨rev β L i.val, rev_lt hβ L _⟩ else 0 := by
  by_cases hi : i.val < β ^ L ∧ rev β L i.val < t.val
  · set s : Fin (β ^ L) := ⟨rev β L i.val, rev_lt hβ L _⟩
    have hmem : Op.update i (X s) ∈ fsPrefix hβ hn X t :=
      (update_mem_fsPrefix_iff hβ hn).mpr ⟨s, hi.2, (rev_involutive hβ hi.1).symm, rfl⟩
    have huniq : ∀ b, Op.update i b ∈ fsPrefix hβ hn X t → b = X s := fun b hb => by
      obtain ⟨s', _, his', rfl⟩ := (update_mem_fsPrefix_iff hβ hn).mp hb
      exact congrArg X (Fin.ext (by
        simpa only [rev_involutive hβ s'.isLt, s] using (congrArg (rev β L) his').symm))
    rw [arrayOf, foldl_applyOp_apply _ _ _ (X s) huniq, ite_eq_left ⟨X s, hmem⟩, ite_eq_left hi]
  · have hno : ∀ b, Op.update i b ∉ fsPrefix hβ hn X t := fun b hb => by
      obtain ⟨s', hs', his', -⟩ := (update_mem_fsPrefix_iff hβ hn).mp hb
      exact hi ⟨his' ▸ rev_lt hβ L s'.val, by rwa [his', rev_involutive hβ s'.isLt]⟩
    rw [arrayOf, foldl_applyOp_apply _ _ _ 0 fun b hb => absurd hb (hno b)]
    simp [hno, hi]

/-- The prefix parity at `fsQueryIdx hn q` after running `fsPrefix hβ hn X t` equals
`fsAnswer t X q`. -/
theorem prefixParity_fsPrefix (X : FSInput β L) (t q : Fin (β ^ L)) :
    prefixParity (arrayOf (fsPrefix hβ hn X t)) (fsQueryIdx hn q) = fsAnswer t X q := by
  rw [prefixParity_eq_sum_range, fsAnswer]
  have h1 : (∑ k ∈ range (q.val + 1),
      if h : k < n then arrayOf (fsPrefix hβ hn X t) ⟨k, h⟩ else 0) =
      ∑ k ∈ range (q.val + 1),
        if rev β L k < t.val then X ⟨rev β L k, rev_lt hβ L k⟩ else 0 :=
    sum_congr rfl fun k hk => by
      have hk_lt : k < β ^ L := (mem_range.mp hk).trans_le q.isLt
      simp [hk_lt.trans_le hn, arrayOf_fsPrefix_apply, hk_lt]
  rw [show (fsQueryIdx hn q).val = q.val from rfl, h1]
  refine sum_bij_ne_zero (fun k _ _ => ⟨rev β L k, rev_lt hβ L k⟩)
    (fun _ _ _ => mem_univ _)
    (fun k₁ hk₁ _ k₂ hk₂ _ heq => rev_injOn hβ ((mem_range.mp hk₁).trans_le q.isLt)
      ((mem_range.mp hk₂).trans_le q.isLt) (congrArg Fin.val heq))
    (fun s _ hs => by
      simp only [ne_eq, ite_eq_right_iff, not_forall] at hs
      rcases hs with ⟨⟨hst, hsq⟩, hne⟩
      exact ⟨rev β L s.val, mem_range.mpr (Nat.lt_succ_of_le hsq),
        by simpa only [rev_involutive hβ s.isLt, hst, ↓reduceIte] using hne,
        Fin.ext (rev_involutive hβ s.isLt)⟩)
    (fun k hk _ => by
      have hk_lt : k < β ^ L := (mem_range.mp hk).trans_le q.isLt
      by_cases hrev : rev β L k < t.val <;>
        simp [hrev, rev_involutive hβ hk_lt, Nat.lt_succ_iff.mp (mem_range.mp hk)])

end HardSeq

section PointwiseCorrectness

variable {β L n S w : ℕ} (hβ : 0 < β) (hn : β ^ L ≤ n) (D : IndexedScheme (Op n) Result S w)

/-- Pointwise correctness on the `(t, X, q)` instance of the amortized chronogram. -/
@[expose] def FSAnswersOn (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) : Prop :=
  ((D.step t.val (.query (fsQueryIdx hn q))).run (D.runSeq (fsPrefix hβ hn X t)).2).1 =
    fsAnswer t X q

/-- Global prefix-parity correctness implies pointwise correctness on every chronogram instance. -/
theorem AnswersQueries.fsAnswersOn (hD : AnswersQueries D)
    (t : Fin (β ^ L)) (X : FSInput β L) (q : Fin (β ^ L)) :
    FSAnswersOn hβ hn D t X q := by
  have h := hD (fsPrefix hβ hn X t) (fsQueryIdx hn q)
  rwa [length_fsPrefix, prefixParity_fsPrefix] at h

end PointwiseCorrectness

end Cslib.DataStructure.PrefixSums.CellProbe
