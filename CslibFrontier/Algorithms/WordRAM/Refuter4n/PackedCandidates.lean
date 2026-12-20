/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedChoose
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.Evaluator
import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterAffineRep
import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterSearch
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Data.List.GetD

/-!
# Packed candidates of the `4n - 9d` refuter

The final search of the refuter `refute` (`Cslib.Circuits.Boolean.AffineDisperser4n`) tries the
points `candidates d S` of a terminal state `S`. This module gives that list on the packed state
`PackedState`, as words: the pure layer of the candidate search of issue `#4322` (Milestone 4).
No program and no running time is claimed here.

**The family as six words.** `candidateFamily d S` assigns to each list `A` of `d` bits the
values of the parameters. `pFamilyWords N E P` is its data as six words (`FamilyWords`): the mask
of the free parameters, whose first `d` names read the index, entry `j` reading bit `d - 1 - j`
(the order of `allAssignments d`, `getD_allAssignments`); the mask of the first members of pairs
whose bias is `true` (`pFstMasks`); and at most two pins, each the one-bit mask of its name and an
affine row (`affRow`, the row format of `rowEval`): the pivot of an affine output, the two
constants of the Case 5a gate, or the constant of the minimal gate. `FamilyWords.assign N d i` is
the word of the parameter values at index `i < 2 ^ d`, computed with shifts and bitwise operations
only: one scan of the names for the free parameters (`freeScan`), one parity per pin
(`parityWord`, `pinWord`).

**Terminal states only.** The statements assume `chooseStep? S = none`, which the run of the
refuter provides. On such a state the output gate decides the case: if `findAndOnPair` finds a
gate it is the output gate, and otherwise the output gate is the minimal gate. So `pFamilyWords`
reads the row of the output gate only and scans no gate: Case 5a is the row test `rowAndOnPair` of
the step choice (`PackedChoose`) on that row, with the mask of the paired names `pPairMasks`.

**Two masks of the pairs.** `pFstMasks` (first members, and those with bias `true`) and
`pPairMasks` of the step choice (all members, and first members sharing a child) are different
masks of the same records; the family needs the first pair for the free parameters and the bias,
and the first mask of the second for Case 5a.

**Points.** `pCandidateWord N P σ` evaluates the `n` rows of the parameter map at the word `σ`.
On a valid state the parameter map reads parameter values only (`State.Valid.phi_congr`), so a
candidate point needs no value of an auxiliary variable or of any other name
(`candidatePoint_eq_phi`), and `evaluateAux` is not run per candidate.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.fstStep`, `pFstMasks`: the first members of pairs.
* `Cslib.Algorithms.WordRAM.Refuter4n.affRow`, `freeStep`, `freeScan`, `parityWord`, `pinWord`:
  the words and the bitwise steps of the family.
* `Cslib.Algorithms.WordRAM.Refuter4n.FamilyWords`, `FamilyWords.base`, `FamilyWords.assign`,
  `pFamilyWords`: the family of a terminal state as six words, and its assignment words.
* `Cslib.Algorithms.WordRAM.Refuter4n.pCandidateWord`: the point word of a parameter-value word.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.candidateFamily_eq`: on a valid terminal represented
  state, `candidateFamily` is defined, and every bit of the assignment word of `pFamilyWords` at
  an index `i < 2 ^ d` is the parameter value of `candidateFamily` at the assignment of index `i`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.candidates_eq`: on a valid terminal represented state,
  the words of `candidates d S` are the `pCandidateWord`s of the `2 ^ d` assignment words of
  `pFamilyWords`, in order.
* `Cslib.Algorithms.WordRAM.Refuter4n.parityWord_row`: the value of an affine row at the bits of a
  word is a parity of the low `N + 1` bits of their conjunction.

Supporting lemmas, not results: `Rep.andOnPair_packed` (the Case 5a gate in packed form, also
used by the family code), `rowEval_affRow` (the value of an affine row on a mask),
`candidatePoint_eq_phi` and `Rep.pointWord_candidatePoint` (a candidate point depends on parameter
values only, and its word is `pCandidateWord`), `freeStep_snd_lt` and `parityWord_le` (the bounds
a program keeps).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Finset
open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.XORSATDense Cslib.BitString

variable {n : ℕ}

/-! ### First members of pairs and free parameters -/

/-- One step of the first-member fold on the pair record `c`: the first name goes into `m.1`, and
into `m.2` if its bias is `true`. -/
@[expose] def fstStep (m : ℕ × ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (m.1 ||| 2 ^ (c.1 / 2), if c.1 % 2 = 1 then m.2 ||| 2 ^ (c.1 / 2) else m.2)

/-- The mask of the first members of the pairs, and the mask of those with bias `true`. -/
@[expose] def pFstMasks (P : PackedState) : ℕ × ℕ :=
  P.pairs.foldl fstStep (0, 0)

/-- The free parameters in increasing order: the parameters that are not the first member of a
pair. -/
private def pFreeParams (N : ℕ) (P : PackedState) : List ℕ :=
  (List.range N).filter fun x => P.params.testBit x && !(pFstMasks P).1.testBit x

private theorem testBit_foldl_fstStep (l : List (ℕ × ℕ)) (m : ℕ × ℕ) (y : ℕ) :
    (l.foldl fstStep m).1.testBit y = (m.1.testBit y || l.any fun c => c.1 / 2 == y) ∧
      (l.foldl fstStep m).2.testBit y =
        (m.2.testBit y || l.any fun c => c.1 / 2 == y && c.1 % 2 == 1) := by
  induction l generalizing m with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h₁, h₂⟩ := ih (fstStep m c)
    rw [List.foldl_cons, h₁, h₂]
    refine ⟨by simp [fstStep, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc,
      Bool.beq_eq_decide_eq], ?_⟩
    by_cases hc : c.1 % 2 = 1 <;>
      simp [fstStep, hc, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc,
        Bool.beq_eq_decide_eq]

/-! ### The word of the parameter values -/

/-- The word of the free parameters `L` at index `i`, from position `j` on: the parameter at
position `j + k` is set iff bit `d - 1 - (j + k)` of `i` is (truncated subtraction: positions from
`d` on read bit `0`, so the list is meant to have at most `d - j` entries). -/
private def freeWord (d i : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: L, j => (if i.testBit (d - 1 - j) then 2 ^ x else 0) ||| freeWord d i L (j + 1)

/-- Bit `y` of `freeWord`: some position of `L` holds `y` and reads a set bit of the index. -/
private theorem testBit_freeWord (d i : ℕ) (L : List ℕ) (j y : ℕ) :
    (freeWord d i L j).testBit y = true ↔
      ∃ k, ∃ _ : k < L.length, L[k] = y ∧ i.testBit (d - 1 - (j + k)) = true := by
  induction L generalizing j with
  | nil => simp [freeWord]
  | cons x L ih =>
    rw [freeWord, Nat.testBit_or, Bool.or_eq_true, ih]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨k, hk, hy, hb⟩)
      · cases hb : i.testBit (d - 1 - j) <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Nat.testBit_two_pow,
            decide_eq_true_eq] at h
        exact ⟨0, Nat.zero_lt_succ _, h, by simpa using hb⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, hy,
          by simpa [show j + (k + 1) = j + 1 + k by omega] using hb⟩
    · rintro ⟨_ | k, hk, hy, hb⟩
      · exact .inl (by simpa [Nat.testBit_two_pow,
          show i.testBit (d - 1 - j) = true by simpa using hb] using hy)
      · exact .inr ⟨k, Nat.lt_of_succ_lt_succ hk, hy,
          by simpa [show j + 1 + k = j + (k + 1) by omega] using hb⟩

/-- The affine row with term mask `mask` and constant `b` at bit `N`. -/
@[expose] def affRow (N mask : ℕ) (b : Bool) : ℕ :=
  mask ||| (if b then 2 ^ N else 0)

/-- The value of `affRow` on the mask of a set of names below `N`. -/
theorem rowEval_affRow {N : ℕ} {T : Finset ℕ} (hT : ∀ j ∈ T, j < N) (b : Bool)
    (val : ℕ → Bool) : rowEval N (affRow N (maskOf T) b) val = b + ∑ j ∈ T, val j := by
  rw [affRow, maskOf_or_rhs hT, rowEval_rowWord hT]

/-- The point word of the parameter-value word `σ`: bit `i` is the value of row `i` of the
parameter map at the bits of `σ`. -/
@[expose] def pCandidateWord (N : ℕ) (P : PackedState) (σ : ℕ) : ℕ :=
  ∑ i ∈ range P.phiRows.length, (rowEval N (P.phiRows.getD i 0) σ.testBit).toNat * 2 ^ i

/-! ### Candidate points read parameter values only -/

private theorem pairCode_fst_mod (pr : ZeroPair) : ((pairCode pr).1 % 2 == 1) = pr.fstBias := by
  cases h : pr.fstBias <;> simp [pairCode, h, Nat.add_mod]

/-- On a valid state, the candidate point of `σ` is the parameter map at any assignment that
agrees with `σ` on the parameters: the values of the auxiliary variables are not read. -/
theorem candidatePoint_eq_phi {f : BooleanFunction n} {S : State n} (hS : S.Valid f)
    {σ val : ℕ → Bool} (hv : ∀ y ∈ S.params, val y = σ y) : candidatePoint S σ = S.phi val :=
  hS.phi_congr _ _ fun y hy => by simp [hy, hv y hy]

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- The word of a candidate point is `pCandidateWord` of any word whose bits at the parameters
are the parameter values. -/
theorem pointWord_candidatePoint (h : Rep N E P S) (hS : S.Valid f) {σ : ℕ → Bool} {w : ℕ}
    (hw : ∀ y ∈ S.params, w.testBit y = σ y) :
    pointWord (candidatePoint S σ) = pCandidateWord N P w := by
  rw [pointWord, candidatePoint_eq_phi hS hw, val_equivFin_eq_sum, pCandidateWord, h.phi.length,
    ← Fin.sum_univ_eq_sum_range
      (fun i => (rowEval N (P.phiRows.getD i 0) w.testBit).toNat * 2 ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [h.phi.eval]

/-- A test on the first words of the pair records holds for some record iff it holds for the
first word of the record of some pair of the state. -/
private theorem any_pairs_fst (h : Rep N E P S) (q : ℕ → Bool) :
    (P.pairs.any fun c => q c.1) = decide (∃ pr ∈ S.pairs, q (pairCode pr).1 = true) := by
  obtain ⟨l, -, hS, hP⟩ := h.pairs
  rw [hP, List.any_map, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨pr, hpr, hc⟩ => ⟨pr, hS ▸ List.mem_toFinset.2 hpr, hc⟩,
    fun ⟨pr, hpr, hc⟩ => ⟨pr, List.mem_toFinset.1 (hS ▸ hpr), hc⟩⟩

/-- The first mask of `pFstMasks`: the first members of the pairs. -/
private theorem testBit_pFstMasks_fst (h : Rep N E P S) (y : ℕ) :
    (pFstMasks P).1.testBit y = decide (∃ pr ∈ S.pairs, pr.fst = y) := by
  rw [pFstMasks, (testBit_foldl_fstStep P.pairs (0, 0) y).1, Nat.zero_testBit, Bool.false_or,
    h.any_pairs_fst fun c => c / 2 == y]
  simp

/-- The second mask of `pFstMasks`: the first members of the pairs with bias `true`. -/
private theorem testBit_pFstMasks_snd (h : Rep N E P S) (y : ℕ) :
    (pFstMasks P).2.testBit y = decide (∃ pr ∈ S.pairs, pr.fst = y ∧ pr.fstBias = true) := by
  rw [pFstMasks, (testBit_foldl_fstStep P.pairs (0, 0) y).2, Nat.zero_testBit, Bool.false_or,
    h.any_pairs_fst fun c => c / 2 == y && c % 2 == 1]
  simp [pairCode_fst_mod]

/-- The packed free parameters are the free parameters scanned by `candidateFamily`. -/
private theorem pFreeParams_eq (h : Rep N E P S) (hS : S.Valid f) :
    pFreeParams N P = freeParams S := by
  rw [freeParams, sort_eq_filter_range (N := N) fun _ => h.lt_of_mem_params,
    List.filter_filter, pFreeParams]
  refine List.filter_congr fun x _ => ?_
  have hfst : isFstOfAnyPair S x = decide (∃ pr ∈ S.pairs, pr.fst = x) := by
    rw [Bool.eq_iff_iff, isFstOfAnyPair_eq_true_iff hS, decide_eq_true_eq]
  rw [h.params, testBit_maskOf, h.testBit_pFstMasks_fst, hfst, Bool.and_comm]

end Rep

/-! ### The family as words

A search program keeps the family in six words (`FamilyWords`) and computes the assignment word of
an index with shifts and bitwise operations only: one scan of the names for the free parameters
(`freeScan`), one parity per pin (`parityWord`, `pinWord`). -/

/-- One step of the scan of the free parameters, at the name `x`: `s.1` is the word so far and
`s.2` holds the index bits not read yet, the next one at position `d - 1`. A free parameter takes
the next bit. -/
@[expose] def freeStep (d free : ℕ) (s : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  if free.testBit x then (s.1 ||| (if s.2.testBit (d - 1) then 2 ^ x else 0), 2 * s.2 % 2 ^ d)
  else s

/-- The word of the first `d` names below `N` of the mask `free`, in increasing order, at the
index `i`: for `i < 2 ^ d`, the `j`-th of them is set iff bit `d - 1 - j` of `i` is
(`freeScan_eq`). -/
@[expose] def freeScan (N d free i : ℕ) : ℕ :=
  ((List.range N).foldl (freeStep d free) (0, i)).1

private theorem foldl_freeStep (d free i : ℕ) (l : List ℕ) (wd j : ℕ) :
    (l.foldl (freeStep d free) (wd, i * 2 ^ j % 2 ^ d)).1 =
      wd ||| freeWord d i ((l.filter fun x => free.testBit x).take (d - j)) j := by
  induction l generalizing wd j with
  | nil => simp [freeWord]
  | cons x l ih =>
    rw [List.foldl_cons]
    by_cases hx : free.testBit x = true
    · rw [freeStep, ite_eq_left hx, Nat.mul_mod_mod, mul_comm 2, mul_assoc, ← pow_succ, ih,
        List.filter_cons_of_pos hx]
      by_cases hjd : j < d
      · have hbit : (i * 2 ^ j % 2 ^ d).testBit (d - 1) = i.testBit (d - 1 - j) := by
          simp [Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
            show d - 1 < d by omega, show j ≤ d - 1 by omega]
        rw [hbit, show d - j = d - (j + 1) + 1 by omega, List.take_succ_cons, freeWord,
          Nat.or_assoc]
      · have hz : i * 2 ^ j % 2 ^ d = 0 :=
          Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) i)
        simp [hz, show d - j = 0 by omega, show d - (j + 1) = 0 by omega, freeWord]
    · rw [freeStep, ite_eq_right hx, ih, List.filter_cons_of_neg hx]

/-- **The scan of the free parameters.** For an index `i < 2 ^ d`, `freeScan` is `freeWord` on the
first `d` names below `N` of the mask. -/
private theorem freeScan_eq {d i : ℕ} (hi : i < 2 ^ d) (N free : ℕ) :
    freeScan N d free i =
      freeWord d i (((List.range N).filter fun x => free.testBit x).take d) 0 := by
  have h := foldl_freeStep d free i (List.range N) 0 0
  rwa [pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hi, Nat.zero_or, Nat.sub_zero] at h

/-- Each step of the scan keeps the index bits below `2 ^ d`. -/
theorem freeStep_snd_lt {d free : ℕ} {s : ℕ × ℕ} (hs : s.2 < 2 ^ d) (x : ℕ) :
    (freeStep d free s x).2 < 2 ^ d := by
  by_cases hx : free.testBit x = true <;> simp [freeStep, hx, Nat.mod_lt _ (Nat.two_pow_pos d), hs]

/-- The parity of the low `K` bits of `x`, as `0` or `1`: bit `0` of the exclusive or of the
shifts `x >>> j` for `j < K`. -/
@[expose] def parityWord (K x : ℕ) : ℕ :=
  (List.range K).foldl (fun a j => a ^^^ (x >>> j)) 0 &&& 1

private theorem testBit_zero_foldl_xor (x K : ℕ) :
    ((List.range K).foldl (fun a j => a ^^^ (x >>> j)) 0).testBit 0 =
      ∑ j ∈ range K, x.testBit j := by
  induction K with
  | zero =>
    rw [List.range_zero, List.foldl_nil, Nat.zero_testBit, Finset.sum_range_zero]
    rfl
  | succ K ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.testBit_xor, ih,
      Finset.sum_range_succ, Nat.testBit_shiftRight, Nat.add_zero]
    rfl

/-- **Rows by parity.** The value of the affine row `r` at the bits of `σ` is the parity of the
low `N + 1` bits of `r &&& (σ ||| 2 ^ N)`. -/
theorem parityWord_row (N r σ : ℕ) :
    parityWord (N + 1) (r &&& (σ ||| 2 ^ N)) = (rowEval N r σ.testBit).toNat := by
  have hsum : ∑ j ∈ range N, (r &&& (σ ||| 2 ^ N)).testBit j =
      ∑ j ∈ (range N).filter fun j => r.testBit j, σ.testBit j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow,
      decide_eq_false (Finset.mem_range.1 hj).ne', Bool.or_false]
    cases r.testBit j <;> rfl
  have hbit (a : ℕ) : a &&& 1 = (a.testBit 0).toNat := by
    simpa using Nat.shiftRight_and_one a 0
  rw [parityWord, hbit, testBit_zero_foldl_xor, Finset.sum_range_succ, hsum, rowEval, add_comm]
  simp [Nat.testBit_and, Nat.testBit_or]

/-- A parity is `0` or `1`. -/
theorem parityWord_le (K x : ℕ) : parityWord K x ≤ 1 :=
  Nat.and_le_right

/-- Set the name of the one-bit mask `pin` in `w` to the value of the row `row` at the bits of
`base`; the mask `0` changes nothing. -/
@[expose] def pinWord (N base w pin row : ℕ) : ℕ :=
  andNot w pin ||| parityWord (N + 1) (row &&& (base ||| 2 ^ N)) * pin

/-- No pin. -/
private theorem pinWord_zero (N base w row : ℕ) : pinWord N base w 0 row = w := by
  simp [pinWord, andNot]

/-- Bit `z` of a pin of the name `y`: the value of the row at `base`, else the bit of `w`. -/
private theorem testBit_pinWord (N base w y row z : ℕ) :
    (pinWord N base w (2 ^ y) row).testBit z =
      if z = y then rowEval N row base.testBit else w.testBit z := by
  rw [pinWord, parityWord_row, Nat.testBit_or, testBit_andNot, Nat.testBit_two_pow]
  rcases eq_or_ne z y with rfl | hzy
  · cases rowEval N row base.testBit <;> simp
  · cases rowEval N row base.testBit <;> simp [hzy, hzy.symm]

/-- The packed family as six words: the mask of the names whose first `d`, in increasing order,
read the index; the bias mask; and two pins, each the one-bit mask of its name (`0` for no pin)
and its row. The first pin takes precedence. -/
structure FamilyWords where
  /-- The mask of the free parameters that read the index. -/
  free : ℕ
  /-- The mask of the first members of pairs with bias `true`. -/
  fixed : ℕ
  /-- The one-bit mask of the first pinned name, or `0`. -/
  pin₁ : ℕ
  /-- The row of the first pin. -/
  row₁ : ℕ
  /-- The one-bit mask of the second pinned name, or `0`. -/
  pin₂ : ℕ
  /-- The row of the second pin. -/
  row₂ : ℕ
  deriving DecidableEq, Repr

/-- The word of the free and the paired parameters at index `i`. -/
@[expose] def FamilyWords.base (W : FamilyWords) (N d i : ℕ) : ℕ :=
  W.fixed ||| freeScan N d W.free i

/-- The word of the parameter values at index `i`. -/
@[expose] def FamilyWords.assign (W : FamilyWords) (N d i : ℕ) : ℕ :=
  pinWord N (W.base N d i) (pinWord N (W.base N d i) (W.base N d i) W.pin₂ W.row₂) W.pin₁ W.row₁

/-- The family of a terminal state as words, in the cases of `candidateFamily` (a constant output;
a parameter, or an auxiliary variable over no gates; the Case 5a gate; the minimal gate), with the
free parameters as a mask and the pins as one-bit masks. It does not depend on `d`. Where
`candidateFamily` is `none` (no pair of the paired argument of the Case 5a gate, which does not
happen on a valid state) it has no pin. The gate cases read the row of the output gate. -/
@[expose] def pFamilyWords (N E : ℕ) (P : PackedState) : FamilyWords :=
  let free := andNot P.params (pFstMasks P).1
  let fixed := (pFstMasks P).2
  if P.out / 2 < 2 then ⟨free, fixed, 0, 0, 0, 0⟩
  else
    let u := P.out / 2 - 2
    if (P.params.testBit u || P.gates == 0) = true then
      let rep : Bool × ℕ := if P.params.testBit u = true then (false, 2 ^ u)
        else pFindAffineRep N E u P
      let pm := match lowBit? N (free &&& rep.2) with
        | some pivot => 2 ^ pivot
        | none => 0
      ⟨andNot free pm, fixed, pm, affRow N (andNot rep.2 pm) (rep.1 ^^ decide (P.out % 2 = 1)),
        0, 0⟩
    else
      let r := P.gateRows.getD u ⟨0, 0, 0⟩
      let paired := (pPairMasks N E P).1
      if (P.gates.testBit u && rowAndOnPair P paired r) = true then
        let p := if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2
        match pFindPair N p P with
        | some pr =>
          ⟨andNot free (2 ^ pr.snd), fixed, 2 ^ p, affRow N 0 (rowFixArg r p).1,
            2 ^ pr.partner p, affRow N 0 (pr.partnerBias p)⟩
        | none => ⟨free, fixed, 0, 0, 0, 0⟩
      else
        let t₁ := if 2 ≤ r.left then r.left - 2 else 0
        ⟨andNot free (2 ^ t₁), fixed, 2 ^ t₁,
          affRow N 0 (r.tt.testBit (idx true false) == r.tt.testBit (idx true true)), 0, 0⟩

private theorem pFreeParams_eq_filter (N : ℕ) (P : PackedState) :
    pFreeParams N P =
      (List.range N).filter fun x => (andNot P.params (pFstMasks P).1).testBit x :=
  List.filter_congr fun x _ => (testBit_andNot _ _ x).symm

private theorem filter_ne_pFreeParams (N : ℕ) (P : PackedState) (t : ℕ) :
    ((pFreeParams N P).filter fun x => decide (x ≠ t)) =
      (List.range N).filter fun x =>
        (andNot (andNot P.params (pFstMasks P).1) (2 ^ t)).testBit x := by
  rw [pFreeParams_eq_filter, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  rcases eq_or_ne x t with rfl | hx
  · simp [testBit_andNot]
  · simp [testBit_andNot, hx, hx.symm]

/-! ### The family on a terminal state -/

/-- On a valid represented state, `terminalVal` over a duplicate-free list of at most `d` free
parameters, at the assignment of index `i`, is a bit of the word of the bias mask and
`freeWord`. -/
private theorem terminalVal_eq_testBit {N E : ℕ} {P : PackedState} {S : State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) {L : List ℕ} (hL : L.Nodup)
    (hLF : ∀ x ∈ L, isFstOfAnyPair S x = false) {d i : ℕ} (hLd : L.length ≤ d) (hi : i < 2 ^ d)
    (x : ℕ) :
    terminalVal S L ((allAssignments d).getD i []) x =
      ((pFstMasks P).2 ||| freeWord d i L 0).testBit x := by
  rw [Nat.testBit_or, h.testBit_pFstMasks_snd]
  by_cases hx : isFstOfAnyPair S x = true
  · obtain ⟨pr, hpr, rfl⟩ := (isFstOfAnyPair_eq_true_iff hS).1 hx
    have hfree : (freeWord d i L 0).testBit pr.fst = false :=
      Bool.eq_false_iff.2 fun hw =>
        let ⟨k, hk, hk', _⟩ := (testBit_freeWord d i L 0 pr.fst).1 hw
        Bool.noConfusion ((hk' ▸ hLF _ (List.getElem_mem hk)).symm.trans hx)
    rw [terminalVal_fst hS _ _ hpr, hfree, Bool.or_false, Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun hb => ⟨pr, hpr, rfl, hb⟩, fun ⟨pr', hpr', hfst, hb⟩ =>
      (Classical.byContradiction fun hne =>
        (hS.pairs_disjoint pr' hpr' pr hpr hne).1 hfst : pr' = pr) ▸ hb⟩
  · have hx' : isFstOfAnyPair S x = false := Bool.eq_false_iff.2 hx
    rw [decide_eq_false fun ⟨pr, hpr, hfst, _⟩ =>
        hx ((isFstOfAnyPair_eq_true_iff hS).2 ⟨pr, hpr, hfst⟩), Bool.false_or]
    by_cases hxL : x ∈ L
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxL
      rw [terminalVal_of_getElem hL _ hj hx', getD_allAssignments hi j (by omega),
        Bool.eq_iff_iff, testBit_freeWord]
      exact ⟨fun hb => ⟨j, hj, rfl, by simpa using hb⟩, fun ⟨k, _, hkj, hb⟩ => by
        simpa [hL.getElem_inj_iff.1 hkj] using hb⟩
    · have hidx : L.findIdx? (· = x) = none :=
        List.findIdx?_eq_none_iff.2 fun y hy => by simpa using fun hyx : y = x => hxL (hyx ▸ hy)
      have h1 : terminalVal S L ((allAssignments d).getD i []) x = false := by
        rcases hfp : findPair S x with _ | pr <;>
          simp [terminalVal, hfp, hidx, show ∀ pr', findPair S x = some pr' → pr'.fst ≠ x from
            fun pr' h' => by simpa [isFstOfAnyPair, h'] using hx']
      rw [h1, eq_comm, ← Bool.not_eq_true, testBit_freeWord]
      exact fun ⟨k, hk, hkx, _⟩ => hxL (hkx ▸ List.getElem_mem hk)

/-- A constant affine row evaluates to its constant. -/
private theorem rowEval_affRow_zero (N : ℕ) (b : Bool) (val : ℕ → Bool) :
    rowEval N (affRow N 0 b) val = b := by
  have h0 : (0 : ℕ) = maskOf ∅ := by simp [maskOf]
  rw [h0, rowEval_affRow (by simp), Finset.sum_empty, add_zero]

/-- On a valid represented state, `terminalVal` over a sublist of the free parameters is a bit of
the base word. -/
private theorem terminalVal_eq_base {N E d : ℕ} {P : PackedState} {S : State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) {L : List ℕ}
    (hL : L.Sublist (pFreeParams N P)) (hLd : L.length ≤ d) (i : ℕ) (hi : i < 2 ^ d) (x : ℕ) :
    terminalVal S L ((allAssignments d).getD i []) x =
      ((pFstMasks P).2 ||| freeWord d i L 0).testBit x :=
  have hL' : L.Sublist (freeParams S) :=
    h.pFreeParams_eq hS ▸ hL
  terminalVal_eq_testBit h hS ((nodup_freeParams S).sublist hL')
    (fun _ hy => (mem_freeParams.1 (hL'.subset hy)).2) hLd hi x

/-- At an index `i < 2 ^ d`, the base word with every free parameter reading the index is
`terminalVal` over the first `d` of them. -/
private theorem testBit_base {N E d i : ℕ} {P : PackedState} {S : State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) (hi : i < 2 ^ d)
    (p₁ r₁ p₂ r₂ x : ℕ) :
    (FamilyWords.base ⟨andNot P.params (pFstMasks P).1, (pFstMasks P).2, p₁, r₁, p₂, r₂⟩ N d
      i).testBit x = terminalVal S ((pFreeParams N P).take d) ((allAssignments d).getD i []) x := by
  rw [FamilyWords.base, freeScan_eq hi, ← pFreeParams_eq_filter,
    terminalVal_eq_base h hS (List.take_sublist _ _) (List.length_take_le d _) i hi]

/-- At an index `i < 2 ^ d`, the base word with every free parameter but `t` reading the index is
`terminalVal` over the first `d` of them. -/
private theorem testBit_base_ne {N E d i : ℕ} {P : PackedState} {S : State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) (hi : i < 2 ^ d)
    (t p₁ r₁ p₂ r₂ x : ℕ) :
    (FamilyWords.base ⟨andNot (andNot P.params (pFstMasks P).1) (2 ^ t), (pFstMasks P).2, p₁, r₁,
      p₂, r₂⟩ N d i).testBit x =
      terminalVal S (((pFreeParams N P).filter fun x => decide (x ≠ t)).take d)
        ((allAssignments d).getD i []) x := by
  rw [FamilyWords.base, freeScan_eq hi, ← filter_ne_pFreeParams,
    terminalVal_eq_base h hS ((List.take_sublist _ _).trans List.filter_sublist)
      (List.length_take_le d _) i hi]

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- **The Case 5a gate in packed form.** On a valid represented state, if `findAndOnPair` finds
`(G, p)`, then `G` is a gate whose row passes the packed test `rowAndOnPair`, `p` is the argument
that the packed test picks from that row, and the pair of `p` exists. -/
theorem andOnPair_packed (h : Rep N E P S) (hS : S.Valid f) {G p : ℕ}
    (hAOP : findAndOnPair S = some (G, p)) :
    G ∈ S.gates ∧ rowAndOnPair P (pPairMasks N E P).1 (rowOf (S.gate G)) = true ∧
      (if (pPairMasks N E P).1.testBit ((rowOf (S.gate G)).left - 2) = true then
        (rowOf (S.gate G)).left - 2 else (rowOf (S.gate G)).right - 2) = p ∧
      (findPair S p).isSome := by
  obtain ⟨G', hG', hb⟩ := List.exists_of_findSome?_eq_some hAOP
  have hbody := (h.andOnPair_body G').symm.trans hb
  by_cases hrow : rowAndOnPair P (pPairMasks N E P).1 (rowOf (S.gate G')) = true
  · rw [ite_eq_left hrow] at hbody
    obtain ⟨rfl, hp'⟩ := Prod.mk.inj (Option.some.inj hbody)
    obtain ⟨-, -, ⟨pr₀, hpr₀, hc₀⟩, -⟩ := findAndOnPair_eq_some hAOP
    exact ⟨(Finset.mem_sort _).1 hG', hrow, hp', findPair_isSome hS hpr₀ hc₀⟩
  · rw [ite_eq_right hrow] at hbody
    cases hbody

/-- **The packed family.** On a valid terminal represented state, `candidateFamily` is defined,
and every bit of the assignment word of `pFamilyWords` at an index `i < 2 ^ d` is the parameter
value of `candidateFamily` at the assignment of index `i` of `allAssignments d`. -/
theorem candidateFamily_eq (h : Rep N E P S) (hS : S.Valid f) (hterm : chooseStep? S = none)
    (d : ℕ) :
    ∃ σ, candidateFamily d S = some σ ∧ ∀ i < 2 ^ d, ∀ y,
      ((pFamilyWords N E P).assign N d i).testBit y = σ ((allAssignments d).getD i []) y := by
  have hdiv : P.out / 2 = argCode S.out.arg := by rw [h.out, litCode_div_two]
  have hF : (S.params.sort (· ≤ ·)).filter (fun x => !(isFstOfAnyPair S x)) = pFreeParams N P :=
    (h.pFreeParams_eq hS).symm
  rcases harg : S.out.arg with b | u
  · have hc : P.out / 2 < 2 := hdiv ▸ harg ▸ b.toNat_lt
    unfold candidateFamily pFamilyWords
    simp only [hF, harg, hc, ↓reduceIte, FamilyWords.assign, pinWord_zero]
    exact ⟨_, rfl, fun i hi y => testBit_base h hS hi _ _ _ _ y⟩
  have hgz : (P.gates == 0) = (S.gates.card == 0) := by
    rw [h.gates, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Finset.card_eq_zero, maskOf_eq_zero_iff]
  have hc : ¬ P.out / 2 < 2 := by simp [hdiv, harg, argCode]
  have hu : P.out / 2 - 2 = u := by simp [hdiv, harg, argCode]
  unfold candidateFamily pFamilyWords
  simp only [hF, harg, hc, ↓reduceIte, hu, h.testBit_params, hgz, FamilyWords.assign]
  by_cases hgate : u ∉ S.params ∧ S.gates.Nonempty
  · obtain ⟨hup, hne⟩ := hgate
    have hcard : (S.gates.card == 0) = false := by simpa [Finset.card_eq_zero] using hne.ne_empty
    simp only [hup, decide_false, hcard, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      h.testBit_gates]
    rcases hAOP : findAndOnPair S with _ | ⟨G, p⟩
    · obtain ⟨-, -, -, huG⟩ := terminal_gate hterm harg hup hAOP hne
      have hG : u ∈ S.gates := huG ▸ Finset.min'_mem _ hne
      have hpa : rowAndOnPair P (pPairMasks N E P).1 (rowOf (S.gate u)) = false := by
        simpa using (h.andOnPair_body u).symm.trans
          (List.findSome?_eq_none_iff.1 hAOP u ((Finset.mem_sort _).2 hG))
      simp only [hG, decide_true, h.gateRow u hG, hpa, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hne, ↓reduceDIte, ← huG]
      have hl : (if 2 ≤ (rowOf (S.gate u)).left then (rowOf (S.gate u)).left - 2 else 0) =
          match (S.gate u).left with | .node x => x | _ => 0 := by
        rcases hgl : (S.gate u).left with (_ | _) | x <;> simp [rowOf, argCode, hgl]
      rw [hl]
      simp only [rowOf, testBit_ttOf, Bool.decide_eq_true, pinWord_zero]
      exact ⟨_, rfl, fun i hi y => by
        rw [testBit_pinWord, rowEval_affRow_zero, testBit_base_ne h hS hi]
        rcases (S.gate u).left with _ | _ <;> rfl⟩
    · obtain rfl : u = G := terminal_andOnPair hterm harg hup hAOP
      obtain ⟨hG, hrow, hp', hsome⟩ := h.andOnPair_packed hS hAOP
      obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 hsome
      simp only [hG, decide_true, h.gateRow _ hG, hrow, Bool.and_self, ↓reduceIte, hp',
        h.pFindPair_eq, hpr, rowFixArg_rowOf]
      exact ⟨_, rfl, fun i hi y => by
        rw [testBit_pinWord, testBit_pinWord, rowEval_affRow_zero, rowEval_affRow_zero,
          testBit_base_ne h hS hi]⟩
  have hB : (decide (u ∈ S.params) || S.gates.card == 0) = true := by
    by_cases hup : u ∈ S.params <;> simp_all [Finset.not_nonempty_iff_eq_empty]
  have hneg : decide (P.out % 2 = 1) = S.out.neg := by
    cases hn : S.out.neg <;> simp [h.out, hn, litCode_mod_two]
  simp only [hB, ↓reduceIte]
  obtain ⟨c, T, hT, hrepS, hrepP⟩ : ∃ (c : Bool) (T : Finset ℕ), (∀ j ∈ T, j ∈ S.params) ∧
      (if decide (u ∈ S.params) = true then (false, ({u} : Finset ℕ)) else findAffineRep S u) =
        (c, T) ∧
      (if decide (u ∈ S.params) = true then (false, 2 ^ u) else pFindAffineRep N E u P) =
        (c, maskOf T) := by
    by_cases hup : u ∈ S.params
    · exact ⟨false, {u}, by simpa using hup, by simp [hup], by simp [hup, maskOf]⟩
    · have hu_aux : u ∈ S.aux := by
        simpa [live, hup, show S.gates = ∅ by simpa [hup] using hB] using hS.wf.out_live u harg
      exact ⟨(findAffineRep S u).1, (findAffineRep S u).2, (findAffineRep_spec hS.wf hu_aux).1,
        by simp [hup], by simp [hup, h.pFindAffineRep_eq (h.bounded hS) hS.wf hu_aux]⟩
  have hfind : ((pFreeParams N P).find? fun v => decide (v ∈ T)) =
      lowBit? N (andNot P.params (pFstMasks P).1 &&& maskOf T) := by
    rw [pFreeParams_eq_filter, List.find?_filter, lowBit?]
    exact List.find?_congr rfl fun x _ => by simp [Nat.testBit_and]
  simp only [hrepS, hrepP, hfind]
  rcases lowBit? N (andNot P.params (pFstMasks P).1 &&& maskOf T) with _ | pivot
  · simp only [show ∀ m : ℕ, andNot m 0 = m from fun m => by simp [andNot], pinWord_zero]
    exact ⟨_, rfl, fun i hi y => testBit_base h hS hi _ _ _ _ y⟩
  · refine ⟨_, rfl, fun i hi y => ?_⟩
    rw [pinWord_zero, testBit_pinWord]
    split_ifs with hy
    · subst hy
      rw [hneg, show andNot (maskOf T) (2 ^ y) = maskOf (T.erase y) from (maskOf_erase T y).symm,
        rowEval_affRow fun j hj => h.lt_of_mem_params (hT j (Finset.mem_of_mem_erase hj)),
        foldl_xor_sort_eq_sum, Finset.filter_ne']
      simp only [testBit_base_ne h hS hi]
      rfl
    · exact testBit_base_ne h hS hi _ _ _ _ _ y

/-- **Packed candidates.** On a valid terminal represented state, the words of the candidate
points `candidates d S` are, in order, the point words of the `2 ^ d` assignment words of
`pFamilyWords`. -/
theorem candidates_eq (h : Rep N E P S) (hS : S.Valid f) (hterm : chooseStep? S = none) (d : ℕ) :
    (candidates d S).map pointWord =
      (List.range (2 ^ d)).map fun i => pCandidateWord N P ((pFamilyWords N E P).assign N d i) := by
  obtain ⟨σ, h₁, hF⟩ := h.candidateFamily_eq hS hterm d
  simp only [candidates, h₁, List.map_map]
  refine List.ext_getElem (by simp [length_allAssignments]) fun i _ h2 => ?_
  have hi : i < 2 ^ d := by simpa using h2
  simpa using h.pointWord_candidatePoint hS fun y _ => by
    rw [hF i hi y, List.getD_eq_getElem _ _ (by simpa [length_allAssignments] using hi)]

end Rep

end Cslib.Algorithms.WordRAM.Refuter4n
