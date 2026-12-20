/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time–space lower bounds for finding unique elements on `R`-way branching programs

This module proves unconditional quadratic time–space lower bounds `T · S = Ω(n²)` for the
multi-output **Unique Elements** problem on deterministic `R`-way multi-output branching programs
(`Cslib.BranchingPrograms.MultiOutputBranchingProgram`) and canonical multi-tape Turing machines
(`Turing.MultiTapeTM`), after [Beame1991] (journal version of [Beame1989]).

Given an input vector `x : Fin n → Fin R` with `2 ≤ n` and `n ≤ R`, a value `v : Fin R` is
*unique* (`IsUniqueVal x v`) when it occurs at exactly one coordinate `i : Fin n`. Unlike ordered
sorting ([BorodinCook1982], `BorodinCookSorting.lean`), the value-stream lower bounds below allow
the branching program or Turing machine to emit the unique values in **arbitrary order** and even
with repeated emissions (`∀ v, v ∈ out ↔ IsUniqueVal x v`), with no logarithmic factor loss.

## Scope and comparison with [Beame1991]

* This module formalizes the multi-output Unique Elements lower bound in three output conventions:
  1. **Arbitrary-order `Fin R` value stream** (`beame_uniqueElements_timeSpace_lower_bound`):
     `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3)` whenever `∀ x v, v ∈ P.eval x ↔ IsUniqueVal x v`.
  2. **Ordered `n`-bit uniqueness indicator** (`uniqueIndicator`,
     `beame_uniqueIndicator_timeSpace_lower_bound`):
     `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + Nat.clog 2 (n + 1) + 3)`.
  3. **Arbitrary-order `b`-bit aligned binary value stream** (`encodeValList`,
     `beame_bitStream_uniqueElements_timeSpace_lower_bound`):
     `n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 3)` for `R ≤ 2 ^ b`.
* Both bit-stream models lower directly from canonical `Turing.MultiTapeTM` via
  `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime` [BorodinCook1982] (including
  explicit linear-space-parameter forms via `storageBoundBase` and `storageBoundExp`).
* The proof uses the uniform input distribution on `{0, …, n - 1} ⊆ Fin R`, a reverse-Markov tail
  bound `n ^ n ≤ 7 * |{y | n ≤ 4 * |{i | IsUniqueVal y (y i)}|}|`, direct step-length induction on
  fixed query cylinders (reusing `MultiOutputBranchingProgram.emitFromState` and `iterState` from
  `BorodinCookSorting.lean`), and exponential elimination via `Real.add_one_le_exp`.
* Single-bit decision Element Distinctness and arbitrary-order sorting are not formalized here.

## Main definitions

* `Cslib.BranchingPrograms.IsUniqueVal`: predicate that value `v : Fin R` appears at exactly one
  coordinate of `x : Fin n → Fin R`.
* `Cslib.BranchingPrograms.uniqueIndicator`: `n`-bit list marking whether each coordinate is unique.
* `Cslib.BranchingPrograms.encodeValList`: flat little-endian `b`-bit encoding of a value list.

## Main results

* `Cslib.BranchingPrograms.beame_uniqueElements_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.beame_uniqueElements_sq_range_timeSpace_lower_bound`:
  arbitrary-order `R`-way branching-program lower bound `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3)`.
* `Cslib.BranchingPrograms.beame_uniqueIndicator_timeSpace_lower_bound`:
  `n`-bit indicator branching-program lower bound.
* `Cslib.BranchingPrograms.beame_bitStream_uniqueElements_timeSpace_lower_bound`:
  arbitrary-order `b`-bit value-stream branching-program lower bound.
* `Turing.MultiTapeTM.beame_uniqueIndicator_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueIndicator_linearSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueElements_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueElements_linearSpace_lower_bound`:
  native `Turing.MultiTapeTM` time–space lower bounds.

## References

* [P. Beame, *A general sequential time-space tradeoff for finding unique elements*,
  STOC 1989][Beame1989].
* [P. Beame, *A general sequential time-space tradeoff for finding unique elements*,
  *SIAM J. Comput.* 20(2):270–277][Beame1991].
* [A. Borodin and S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*, *SIAM J. Comput.* 11(2):287–297][BorodinCook1982].
-/

public section

namespace Cslib.BranchingPrograms

open Finset Function
open scoped BigOperators

/-! ### Part 1: Unique-elements specifications and little-endian value-list encoding -/

/-- Value `v` is *unique* in `x` when it appears at exactly one coordinate of `x`. -/
def IsUniqueVal {n R : ℕ} (x : Fin n → Fin R) (v : Fin R) : Prop :=
  (Finset.univ.filter fun i : Fin n => x i = v).card = 1

instance instDecidableIsUniqueVal {n R : ℕ} (x : Fin n → Fin R) (v : Fin R) :
    Decidable (IsUniqueVal x v) :=
  inferInstanceAs (Decidable ((Finset.univ.filter fun i : Fin n => x i = v).card = 1))

theorem isUniqueVal_iff_existsUnique {n R : ℕ} {x : Fin n → Fin R} {v : Fin R} :
    IsUniqueVal x v ↔ ∃! i : Fin n, x i = v := by
  simp [IsUniqueVal, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem, ExistsUnique]

/-- The finset of all values appearing exactly once in `x`. -/
private def uniqueVals {n R : ℕ} (x : Fin n → Fin R) : Finset (Fin R) :=
  Finset.univ.filter (IsUniqueVal x)

private theorem mem_uniqueVals {n R : ℕ} {x : Fin n → Fin R} {v : Fin R} :
    v ∈ uniqueVals x ↔ IsUniqueVal x v := by
  simp [uniqueVals]

/-- The finset of coordinates `i : Fin n` whose value `x i` appears uniquely in `x`. -/
private def uniqueIndices {n R : ℕ} (x : Fin n → Fin R) : Finset (Fin n) :=
  Finset.univ.filter fun i => IsUniqueVal x (x i)

private theorem mem_uniqueIndices {n R : ℕ} {x : Fin n → Fin R} {i : Fin n} :
    i ∈ uniqueIndices x ↔ ∀ j : Fin n, x j = x i → j = i := by
  simp only [uniqueIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    isUniqueVal_iff_existsUnique]
  exact ⟨fun ⟨k, hk, huniq⟩ j hj => (huniq j hj).trans (huniq i rfl).symm,
    fun h => ⟨i, rfl, h⟩⟩

private theorem card_uniqueVals_eq_card_uniqueIndices {n R : ℕ} (x : Fin n → Fin R) :
    (uniqueVals x).card = (uniqueIndices x).card := by
  have heq : uniqueVals x = (uniqueIndices x).image x := by
    ext v
    simp only [mem_uniqueVals, isUniqueVal_iff_existsUnique, Finset.mem_image, mem_uniqueIndices]
    exact ⟨fun ⟨i, hi, hu⟩ => ⟨i, fun j hj => hu j (hj.trans hi), hi⟩,
      fun ⟨i, hu, hi⟩ => ⟨i, hi, fun j hj => hu j (hj.trans hi.symm)⟩⟩
  rw [heq, Finset.card_image_of_injOn fun _ hi _ _ h => (mem_uniqueIndices.mp hi _ h.symm).symm]

/-- Ordered `n`-bit indicator vector: entry `i` is `true` iff `x i` occurs uniquely in `x`. -/
def uniqueIndicator {n R : ℕ} (x : Fin n → Fin R) : List Bool :=
  List.ofFn fun i : Fin n => decide (IsUniqueVal x (x i))

@[simp]
theorem length_uniqueIndicator {n R : ℕ} (x : Fin n → Fin R) :
    (uniqueIndicator x).length = n := by
  simp [uniqueIndicator]

@[simp]
theorem getElem_uniqueIndicator {n R : ℕ} (x : Fin n → Fin R) (i : ℕ) (hi : i < n) :
    (uniqueIndicator x)[i]'(by
        rw [length_uniqueIndicator]
        exact hi) =
      decide (IsUniqueVal x (x ⟨i, hi⟩)) := by
  simp [uniqueIndicator]

/-- Encode a list of values in `Fin R` as a flat little-endian `b`-bit-per-value bit stream. -/
def encodeValList {R : ℕ} (b : ℕ) (L : List (Fin R)) : List Bool :=
  L.flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val

@[simp]
theorem encodeValList_nil {R : ℕ} (b : ℕ) :
    encodeValList (R := R) b [] = [] := by
  unfold encodeValList
  rfl

@[simp]
theorem encodeValList_cons {R : ℕ} (b : ℕ) (a : Fin R) (L : List (Fin R)) :
    encodeValList b (a :: L) =
      (List.ofFn fun r : Fin b => a.val.testBit r.val) ++ encodeValList b L := by
  unfold encodeValList
  rfl

theorem length_encodeValList {R : ℕ} (b : ℕ) (L : List (Fin R)) :
    (encodeValList b L).length = L.length * b := by
  simp [encodeValList, List.length_flatMap]

/-! ### Part 2: Little-endian bit decoding and aligned complete words -/

private theorem foldr_bit_ofFn_testBit {m b : ℕ} (hm : m < 2 ^ b) :
    (List.ofFn fun r : Fin b => m.testBit r.val).foldr Nat.bit 0 = m := by
  rw [← Cslib.BitString.lowBits_eq_ofFn, Cslib.BitString.lowBits]
  exact Nat.foldr_bit_testBit (Nat.size_le.2 hm)

private theorem slice_encodeValList {R : ℕ} {b : ℕ} (L : List (Fin R)) (j : ℕ)
    (hj : j < L.length) :
    ((encodeValList b L).drop (j * b)).take b =
      List.ofFn fun r : Fin b => (L[j]'hj).val.testBit r.val := by
  induction L generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons a L ih =>
    cases j with
    | zero => simp [List.take_left']
    | succ j =>
      simp only [encodeValList_cons, List.getElem_cons_succ, Nat.succ_mul,
        Nat.add_comm (j * b) b, List.drop_append, List.length_ofFn, Nat.add_sub_cancel_left]
      rw [List.drop_eq_nil_of_le (by simp), List.nil_append]
      exact ih j (Nat.lt_of_succ_lt_succ hj)

/-- Extract all complete `b`-bit little-endian words aligned to offset `offMod` inside `bits`. -/
private def alignedChunks (b : ℕ) (hb : 1 ≤ b) (bits : List Bool) : List ℕ :=
  if _hlen : b ≤ bits.length then
    (bits.take b).foldr Nat.bit 0 :: alignedChunks b hb (bits.drop b)
  else []
termination_by bits.length
decreasing_by
  rw [List.length_drop]
  exact Nat.sub_lt (Nat.lt_of_lt_of_le hb ‹_›) hb

private theorem mem_alignedChunks_of_slice {b : ℕ} (hb : 1 ≤ b) (bits : List Bool) (m : ℕ)
    (hm : (m + 1) * b ≤ bits.length) :
    ((bits.drop (m * b)).take b).foldr Nat.bit 0 ∈ alignedChunks b hb bits := by
  induction m generalizing bits with
  | zero =>
    unfold alignedChunks
    rw [dite_eq_left (by simpa using hm)]
    simp
  | succ m ih =>
    unfold alignedChunks
    rw [dite_eq_left (Nat.le_trans (Nat.le_mul_of_pos_left b (by omega)) hm)]
    refine List.mem_cons_of_mem _ ?_
    have hdrop : (bits.drop b).drop (m * b) = bits.drop ((m + 1) * b) := by
      rw [List.drop_drop, show b + m * b = (m + 1) * b by ring]
    simpa only [hdrop] using ih (bits.drop b) (by
      rw [List.length_drop]
      have : (m + 1 + 1) * b = (m + 1) * b + b := by ring
      omega)

private def alignedWords (b : ℕ) (hb : 1 ≤ b) (offMod : Fin b) (bits : List Bool) : List ℕ :=
  alignedChunks b hb (bits.drop ((b - offMod.val) % b))

/-! ### Part 3: Query time lower bound helper -/

private theorem le_time_of_distinguishes_id_update {n R T : ℕ} {Out : Type*}
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (hT : P.RunsInTime T)
    (hdist : ∀ i₀ i₁ : Fin n, i₀ ≠ i₁ →
      P.eval (fun i => Fin.castLE hnR i) ≠
        P.eval (Function.update (fun i => Fin.castLE hnR i) i₀ (Fin.castLE hnR i₁))) :
    n ≤ T := by
  let x₀ : Fin n → Fin R := fun i => Fin.castLE hnR i
  by_contra hlt
  have hcard : (P.nodes.queriedCoords x₀ P.start).card < n :=
    (P.nodes.card_queriedCoords_le x₀ P.start).trans_lt ((hT x₀).trans_lt (Nat.lt_of_not_ge hlt))
  obtain ⟨i₀, hi₀⟩ : (Finset.univ \ P.nodes.queriedCoords x₀ P.start).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by
    rw [Fintype.card_fin]
    omega) i₀
  exact hdist i₀ i₁ hne.symm <|
    (P.nodes.eval_eq_of_eq_on_queriedCoords P.start fun j hj =>
      Function.update_of_ne (fun h => (Finset.mem_sdiff.mp hi₀).2 (by rwa [← h])) _ x₀).symm

/-! ### Part 4: Uniform input expectation, reverse Markov, and exponential elimination -/

private def embed {n R : ℕ} (hnR : n ≤ R) (y : Fin n → Fin n) : Fin n → Fin R :=
  fun i => Fin.castLE hnR (y i)

private theorem isUniqueVal_embed_iff {n R : ℕ} (hnR : n ≤ R) (y : Fin n → Fin n) (v : Fin n) :
    IsUniqueVal (embed hnR y) (Fin.castLE hnR v) ↔ IsUniqueVal y v :=
  iff_of_eq (congrArg (fun s : Finset (Fin n) => s.card = 1) (by
    ext i
    simp [embed, Fin.ext_iff]))

private theorem sum_card_uniqueIndices (n : ℕ) :
    (∑ y : Fin n → Fin n, (uniqueIndices y).card) = n ^ 2 * (n - 1) ^ (n - 1) := by
  classical
  have hswap : (∑ y : Fin n → Fin n, (uniqueIndices y).card) =
      ∑ i : Fin n, (Finset.univ.filter fun y : Fin n → Fin n => i ∈ uniqueIndices y).card :=
    calc (∑ y : Fin n → Fin n, (uniqueIndices y).card)
        = ∑ y : Fin n → Fin n, ∑ i : Fin n, if i ∈ uniqueIndices y then 1 else 0 := by simp
      _ = ∑ i : Fin n, ∑ y : Fin n → Fin n, if i ∈ uniqueIndices y then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, (Finset.univ.filter fun y : Fin n → Fin n => i ∈ uniqueIndices y).card := by
          simp only [Finset.sum_boole, Nat.cast_id]
  rw [hswap]
  have hsingle (i : Fin n) :
      (Finset.univ.filter fun y : Fin n → Fin n => i ∈ uniqueIndices y).card =
        n * (n - 1) ^ (n - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin n → Fin n => y i) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    have hcardF (v : Fin n) :
        ((Finset.univ.filter fun y : Fin n → Fin n => i ∈ uniqueIndices y).filter fun y =>
          y i = v).card = (n - 1) ^ (n - 1) := by
      let F := (Finset.univ.filter fun y : Fin n → Fin n => i ∈ uniqueIndices y).filter fun y =>
        y i = v
      let e : {y // y ∈ F} ≃ ({j : Fin n // j ≠ i} → {w : Fin n // w ≠ v}) :=
        { toFun := fun ⟨y, hy⟩ ⟨j, hj⟩ =>
            ⟨y j, fun h => hj (mem_uniqueIndices.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
              j (h.trans (Finset.mem_filter.mp hy).2.symm))⟩
          invFun := fun f => ⟨fun j => if hj : j = i then v else (f ⟨j, hj⟩).val,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_uniqueIndices.mpr fun j hj => by_contra fun hji =>
                (f ⟨j, hji⟩).property
                  (by simpa only [dite_true, dite_eq_right hji] using hj)⟩,
              dite_eq_left rfl⟩⟩
          left_inv := fun ⟨y, hy⟩ => Subtype.ext <| funext fun j => by
            by_cases hji : j = i
            · subst hji
              exact (dite_eq_left rfl).trans (Finset.mem_filter.mp hy).2.symm
            · exact dite_eq_right hji
          right_inv := fun f => funext fun ⟨j, hj⟩ => Subtype.ext (dite_eq_right hj) }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun,
        Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_eq, Fintype.card_fin]
    simp [hcardF]
  simp [hsingle, sq, mul_assoc]

private theorem four_mul_pow_le_eleven_mul_pow {n : ℕ} (hn2 : 2 ≤ n) :
    4 * n ^ (n - 1) ≤ 11 * (n - 1) ^ (n - 1) := by
  have hm : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have h1 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((n - 1 : ℕ) : ℝ)) := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega : n = n - 1 + 1),
      add_div, div_self hm.ne', add_comm]
    exact Real.add_one_le_exp _
  have hpow : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ (11 : ℝ) / 4 :=
    (pow_le_pow_left₀ (by positivity) h1 _).trans <| by
      rw [← Real.exp_natCast_mul, mul_one_div_cancel hm.ne']
      linarith [Real.exp_one_lt_d9]
  rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hpow
  exact_mod_cast (by linarith : (4 : ℝ) * (n : ℝ) ^ (n - 1) ≤ 11 * ((n - 1 : ℕ) : ℝ) ^ (n - 1))

private def goodInputs (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun y => n ≤ 4 * (uniqueIndices y).card

private theorem pow_le_seven_mul_card_goodInputs {n : ℕ} (hn2 : 2 ≤ n) :
    n ^ n ≤ 7 * (goodInputs n).card := by
  set G := goodInputs n
  have hpt (y : Fin n → Fin n) :
      4 * (uniqueIndices y).card ≤ n + if y ∈ G then 3 * n else 0 := by
    have hle : (uniqueIndices y).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    split_ifs with hy
    · omega
    · simp only [G, goodInputs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      omega
  have hsum : 4 * (n ^ 2 * (n - 1) ^ (n - 1)) ≤ n * n ^ n + 3 * n * G.card := by
    rw [← sum_card_uniqueIndices, Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => hpt y).trans_eq ?_
    simp [Finset.sum_add_distrib, Finset.sum_ite_mem, mul_comm]
  have h16 : 16 * (n * n ^ n) ≤ 11 * (4 * (n ^ 2 * (n - 1) ^ (n - 1))) := by
    rw [show n * n ^ n = n ^ 2 * n ^ (n - 1) by
      rw [← pow_succ', ← pow_add, show 2 + (n - 1) = n + 1 by omega]]
    nlinarith [four_mul_pow_le_eleven_mul_pow hn2]
  have h5' : 5 * n ^ n ≤ 33 * G.card :=
    Nat.le_of_mul_le_mul_left (by linarith : n * (5 * n ^ n) ≤ n * (33 * G.card)) (by omega)
  omega

/-- Pure `Real.add_one_le_exp` elimination: `n ^ d ≤ 2 ^ M * (n - k) ^ d` implies
`k * d ≤ n * M`. -/
private theorem mul_le_mul_of_pow_le_two_pow_mul_sub_pow {n k d M : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hcnt : n ^ d ≤ 2 ^ M * (n - k) ^ d) :
    k * d ≤ n * M := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep : ((n - k : ℕ) : ℝ) / n ≤ Real.exp (-(k : ℝ) / n) := by
    rw [Nat.cast_sub hk, sub_div, div_self hn_pos.ne', sub_eq_neg_add, neg_div]
    exact Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M * Real.exp (-(((k * d : ℕ) : ℝ) / n)) :=
    calc (1 : ℝ) ≤ (2 : ℝ) ^ M * (((n - k : ℕ) : ℝ) / n) ^ d := by
          rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hn_pos d), one_mul]
          exact_mod_cast hcnt
      _ ≤ (2 : ℝ) ^ M * (Real.exp (-(k : ℝ) / n)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep d) (by positivity)
      _ = (2 : ℝ) ^ M * Real.exp (-(((k * d : ℕ) : ℝ) / n)) := by
          rw [← Real.exp_natCast_mul]
          congr 2
          push_cast
          ring
  have hexp : Real.exp (((k * d : ℕ) : ℝ) / n) ≤ Real.exp (M : ℝ) :=
    (show Real.exp (((k * d : ℕ) : ℝ) / n) ≤ (2 : ℝ) ^ M by
      simpa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] using h1).trans <|
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
        M).trans_eq (by rw [← Real.exp_natCast_mul, mul_one])
  exact_mod_cast (by
    simpa only [Nat.cast_mul, mul_comm] using (div_le_iff₀ hn_pos).mp (Real.exp_le_exp.mp hexp) :
      ((k * d : ℕ) : ℝ) ≤ ((n * M : ℕ) : ℝ))

/-! ### Part 5: Cylinder counting lemmas (Models 1 & 2) -/

private def cylinder {n : ℕ} (S : Finset (Fin n)) (assign : Fin n → Fin n) :
    Finset (Fin n → Fin n) :=
  Finset.univ.filter fun y => ∀ i ∈ S, y i = assign i

private theorem card_cylinder_fiber_bound {n k d : ℕ} {B : Type*} [Fintype B]
    (S : Finset (Fin n)) (assign : Fin n → Fin n) (A : Finset (Fin n → Fin n))
    (hAS : A ⊆ cylinder S assign) (hBk : Fintype.card B ≤ k) (hd : d + k ≤ n - S.card)
    (key : (Fin n → Fin n) → (B → Fin n))
    (hfiber : ∀ g : B → Fin n, (A.filter fun y => key y = g).Nonempty →
      ∃ (K V : Finset (Fin n)), K ⊆ Finset.univ \ S ∧ K.card = Fintype.card B ∧ V.card = k ∧
        (∀ y₁ ∈ A, ∀ y₂ ∈ A, key y₁ = g → key y₂ = g → ∀ i ∈ K, y₁ i = y₂ i) ∧
        (∀ y ∈ A, key y = g → ∀ t ∈ (Finset.univ \ S) \ K, y t ∉ V)) :
    A.card * n ^ d ≤ n ^ (n - S.card) * (n - k) ^ d := by
  classical
  set T : Finset (Fin n) := Finset.univ \ S
  have hTm : T.card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hfib (g : B → Fin n) :
      (A.filter fun y => key y = g).card ≤ (n - k) ^ (n - S.card - Fintype.card B) := by
    rcases Finset.eq_empty_or_nonempty (A.filter fun y => key y = g) with hF | hF
    · simp [hF]
    · obtain ⟨K, V, hKT, hKB, hVk, hKeq, hVavoid⟩ := hfiber g hF
      let ψ (y : {y // y ∈ A.filter fun y => key y = g}) :
          {t // t ∈ T \ K} → {w : Fin n // w ∈ Finset.univ \ V} := fun t =>
        ⟨y.val t.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          hVavoid y.val (Finset.mem_filter.mp y.property).1
            (Finset.mem_filter.mp y.property).2 t.val t.property⟩⟩
      have hψ_inj : Function.Injective ψ := fun y₁ y₂ heq => Subtype.ext <| funext fun i => by
        obtain ⟨hy₁A, hy₁g⟩ := Finset.mem_filter.mp y₁.property
        obtain ⟨hy₂A, hy₂g⟩ := Finset.mem_filter.mp y₂.property
        by_cases hiS : i ∈ S
        · exact ((Finset.mem_filter.mp (hAS hy₁A)).2 i hiS).trans
            ((Finset.mem_filter.mp (hAS hy₂A)).2 i hiS).symm
        · by_cases hiK : i ∈ K
          · exact hKeq y₁.val hy₁A y₂.val hy₂A hy₁g hy₂g i hiK
          · exact congrArg Subtype.val (congrFun heq
              ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩, hiK⟩⟩)
      simpa only [Fintype.card_coe, Fintype.card_fun, Finset.card_sdiff_of_subset hKT,
        Finset.card_sdiff_of_subset (Finset.subset_univ V), Finset.card_univ, Fintype.card_fin,
        hTm, hKB, hVk] using Fintype.card_le_of_injective ψ hψ_inj
  have hstep : A.card ≤ n ^ Fintype.card B * (n - k) ^ (n - S.card - Fintype.card B) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    exact (Finset.sum_le_sum fun g _ => hfib g).trans_eq (by simp [Finset.sum_const])
  set e := n - S.card - Fintype.card B - d
  calc A.card * n ^ d
      ≤ n ^ Fintype.card B * (n - k) ^ (d + e) * n ^ d :=
        (show d + e = n - S.card - Fintype.card B by omega) ▸ Nat.mul_le_mul_right _ hstep
    _ = n ^ (Fintype.card B + d) * (n - k) ^ e * (n - k) ^ d := by
        rw [pow_add, pow_add]
        ring
    _ ≤ n ^ (Fintype.card B + d) * n ^ e * (n - k) ^ d :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le n k) e))
    _ = n ^ (n - S.card) * (n - k) ^ d := by
        rw [← pow_add, show Fintype.card B + d + e = n - S.card by omega]

private theorem card_cylinder_all_unique_vals_le {n k d : ℕ}
    (S : Finset (Fin n)) (assign : Fin n → Fin n) (U : Finset (Fin n))
    (hUk : U.card = k) (hd : d + k ≤ n - S.card) :
    ((cylinder S assign).filter fun y => ∀ u ∈ U, IsUniqueVal y u).card * n ^ d ≤
      n ^ (n - S.card) * (n - k) ^ d := by
  classical
  set U₁ : Finset (Fin n) := U.filter fun u => ∃ i ∈ S, assign i = u
  set U₀ : Finset (Fin n) := U \ U₁
  let key (y : Fin n → Fin n) (u : {u // u ∈ U₀}) : Fin n :=
    if h : ∃ i : Fin n, y i = u.val then Classical.choose h else u.val
  have hkey (y : Fin n → Fin n)
      (hy : y ∈ (cylinder S assign).filter fun y => ∀ u ∈ U, IsUniqueVal y u)
      (u : {u // u ∈ U₀}) : y (key y u) = u.val ∧ key y u ∉ S := by
    obtain ⟨hyC, hyU⟩ := Finset.mem_filter.mp hy
    obtain ⟨huU, hu1⟩ := Finset.mem_sdiff.mp u.property
    obtain ⟨i, hi, _⟩ := isUniqueVal_iff_existsUnique.mp (hyU u.val huU)
    have hval : y (key y u) = u.val := by
      simpa only [key, dite_eq_left (⟨i, hi⟩ : ∃ i, y i = u.val)] using
        Classical.choose_spec (⟨i, hi⟩ : ∃ i, y i = u.val)
    exact ⟨hval, fun hS => hu1 (Finset.mem_filter.mpr
      ⟨huU, key y u, hS, ((Finset.mem_filter.mp hyC).2 _ hS).symm.trans hval⟩)⟩
  refine card_cylinder_fiber_bound S assign _ (Finset.filter_subset _ _)
    ((Fintype.card_coe _).trans_le (hUk ▸ Finset.card_le_card Finset.sdiff_subset)) hd key
    fun _ ⟨y₀, hy₀⟩ => ?_
  obtain ⟨hy₀A, rfl⟩ := Finset.mem_filter.mp hy₀
  refine ⟨Finset.univ.image (key y₀), U,
    fun _ hi => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hkey y₀ hy₀A u).2⟩,
    (Finset.card_image_of_injective _ fun u₁ u₂ heq => Subtype.ext <|
      (hkey y₀ hy₀A u₁).1.symm.trans ((congrArg y₀ heq).trans (hkey y₀ hy₀A u₂).1)).trans
      (Finset.card_univ),
    hUk,
    fun y₁ hy₁ y₂ hy₂ h1 h2 _ hi => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      exact (congrFun h1 u ▸ (hkey y₁ hy₁ u).1).trans (congrFun h2 u ▸ (hkey y₂ hy₂ u).1).symm,
    fun y hy hg t ht hmem => ?_⟩
  obtain ⟨htT, htK⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨hyC, hyU⟩ := Finset.mem_filter.mp hy
  have huniq := mem_uniqueIndices.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hyU (y t) hmem⟩)
  by_cases h1 : y t ∈ U₁
  · obtain ⟨_, i, hiS, hia⟩ := Finset.mem_filter.mp h1
    exact (Finset.mem_sdiff.mp htT).2
      (huniq i (((Finset.mem_filter.mp hyC).2 i hiS).trans hia) ▸ hiS)
  · let u : {u // u ∈ U₀} := ⟨y t, Finset.mem_sdiff.mpr ⟨hmem, h1⟩⟩
    exact htK (Finset.mem_image.mpr ⟨u, Finset.mem_univ _,
      (congrFun hg u).symm.trans (huniq (key y u) (hkey y hy u).1)⟩)

private theorem card_biUnion_mul_le {α ι : Type*} [DecidableEq α] [Fintype ι]
    {G : Finset α} {F : ι → Finset α} {B C : ℕ}
    (hsub : G ⊆ Finset.univ.biUnion F) (hF : ∀ x : ι, (F x).card * B ≤ C) :
    G.card * B ≤ Fintype.card ι * C := by
  calc G.card * B
      ≤ (∑ x : ι, (F x).card) * B :=
        Nat.mul_le_mul_right B ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ x : ι, (F x).card * B := Finset.sum_mul _ _ _
    _ ≤ ∑ _x : ι, C := Finset.sum_le_sum fun x _ => hF x
    _ = Fintype.card ι * C := by simp

/-- Generic `rem`-step cylinder induction for any leaf predicate
`good : List Out → (Fin n → Fin n) → Prop`. -/
private theorem card_cylinder_phase_le {n R k d : ℕ} {Out : Type*}
    (hnR : n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (good : List Out → (Fin n → Fin n) → Prop) [∀ L, DecidablePred (good L)] (q : ℕ)
    (hleaf : ∀ (S : Finset (Fin n)) (assign : Fin n → Fin n) (acc : List Out),
      S.card ≤ q →
      ((cylinder S assign).filter (good acc)).card * n ^ d ≤ n ^ (n - S.card) * (n - k) ^ d) :
    ∀ (rem : ℕ) (S : Finset (Fin n)) (assign : Fin n → Fin n)
      (st : Fin P.size × Bool) (acc : List Out),
      S.card + rem ≤ q →
      ((cylinder S assign).filter fun y =>
        good (acc ++ P.emitFromState (embed hnR y) st rem) y).card * n ^ d ≤
        n ^ (n - S.card) * (n - k) ^ d
  | 0, S, assign, _, acc, hSq => by
    simpa only [MultiOutputBranchingProgram.emitFromState_zero, List.append_nil] using
      hleaf S assign acc (by omega)
  | rem + 1, S, assign, (v, true), acc, hSq => by
    simpa only [MultiOutputBranchingProgram.emitFromState_true, List.append_nil] using
      hleaf S assign acc (by omega)
  | rem + 1, S, assign, (v, false), acc, hSq => by
    cases hst : P.nodes.stepOf v with
    | sink out =>
      simpa only [P.emitFromState_sink _ _ hst, List.append_assoc] using
        hleaf S assign (acc ++ out) (by omega)
    | branch i em next =>
      by_cases hiS : i ∈ S
      · refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_)).trans
          (card_cylinder_phase_le hnR P good q hleaf rem S assign
            (next (Fin.castLE hnR (assign i)), false) (acc ++ em (Fin.castLE hnR (assign i)))
            (by omega))
        obtain ⟨hyC, hgood⟩ := Finset.mem_filter.mp hy
        have hyi : embed hnR y i = Fin.castLE hnR (assign i) := by
          simp [embed, (Finset.mem_filter.mp hyC).2 i hiS]
        exact Finset.mem_filter.mpr ⟨hyC, by
          simpa only [P.emitFromState_branch _ _ hst, hyi, List.append_assoc] using hgood⟩
      · have hS1 : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hiS
        have hSlt : S.card + 1 ≤ n :=
          hS1 ▸ (Finset.card_le_univ (insert i S)).trans_eq (Fintype.card_fin n)
        refine (card_biUnion_mul_le (F := fun a : Fin n =>
            (cylinder (insert i S) (Function.update assign i a)).filter fun y =>
              good ((acc ++ em (Fin.castLE hnR a)) ++
                P.emitFromState (embed hnR y) (next (Fin.castLE hnR a), false) rem) y)
          (fun y hy => by
            obtain ⟨hyC, hgood⟩ := Finset.mem_filter.mp hy
            refine Finset.mem_biUnion.mpr ⟨y i, Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun j hj => ?_⟩, by
                simpa only [P.emitFromState_branch _ _ hst, embed, List.append_assoc] using hgood⟩⟩
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · exact (Function.update_self j (y j) assign).symm
            · exact ((Finset.mem_filter.mp hyC).2 j hjS).trans
                (Function.update_of_ne (a' := i) (a := j)
                  (fun h => hiS (h ▸ hjS)) (y i) assign).symm)
          fun a => by
            have := card_cylinder_phase_le hnR P good q hleaf rem (insert i S)
              (Function.update assign i a) (next (Fin.castLE hnR a), false)
              (acc ++ em (Fin.castLE hnR a)) (by omega)
            rwa [hS1] at this).trans_eq ?_
        rw [Fintype.card_fin, ← mul_assoc, ← pow_succ',
          show n - (S.card + 1) + 1 = n - S.card by omega]

/-- Model 2 base-case leaf bound: for a fixed index set `I₀` of size `k`, completions where every
`i ∈ I₀` is unique satisfy the same `(n - k) ^ d / n ^ d` bound. -/
private theorem card_cylinder_all_unique_indices_le {n k d : ℕ}
    (S : Finset (Fin n)) (assign : Fin n → Fin n) (I₀ : Finset (Fin n))
    (hIk : I₀.card = k) (hd : d + k ≤ n - S.card) :
    ((cylinder S assign).filter fun y => ∀ i ∈ I₀, i ∈ uniqueIndices y).card * n ^ d ≤
      n ^ (n - S.card) * (n - k) ^ d := by
  classical
  refine card_cylinder_fiber_bound S assign _ (Finset.filter_subset _ _)
    ((Fintype.card_coe _).trans_le (hIk ▸ Finset.card_le_card Finset.sdiff_subset))
    hd (fun y (i : {i // i ∈ I₀ \ S}) => y i.val) fun _ ⟨y₀, hy₀⟩ => ?_
  obtain ⟨hy₀A, rfl⟩ := Finset.mem_filter.mp hy₀
  refine ⟨I₀ \ S, I₀.image y₀,
    fun _ hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩,
    (Fintype.card_coe _).symm,
    (Finset.card_image_of_injOn fun _ _ _ hi₂ h =>
      mem_uniqueIndices.mp ((Finset.mem_filter.mp hy₀A).2 _ hi₂) _ h).trans hIk,
    fun _ _ _ _ h1 h2 i hi => (congrFun h1 ⟨i, hi⟩).trans (congrFun h2 ⟨i, hi⟩).symm,
    fun y hy hg t ht hmem => ?_⟩
  obtain ⟨i, hiI₀, hiy₀⟩ := Finset.mem_image.mp hmem
  have hiy : y i = y₀ i := if hiS : i ∈ S then
    ((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 i hiS).trans
      ((Finset.mem_filter.mp (Finset.mem_filter.mp hy₀A).1).2 i hiS).symm
    else congrFun hg ⟨i, Finset.mem_sdiff.mpr ⟨hiI₀, hiS⟩⟩
  exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mpr
    ⟨(mem_uniqueIndices.mp ((Finset.mem_filter.mp hy).2 i hiI₀) t (hiy.trans hiy₀).symm) ▸ hiI₀,
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2⟩)

private def trueIndicesAt (n off : ℕ) (bits : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    ∃ h : off ≤ i.val ∧ i.val - off < bits.length, bits[i.val - off]'h.2 = true

private theorem beame_phase_count_bound {n R T k d q r : ℕ} {Out ι : Type*} [Fintype ι]
    (hn0 : 0 < n) (hnR : n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (hT : P.RunsInTime T) (hcover : T + 1 ≤ r * q)
    (ext : ι → List Out → Finset (Fin n)) (pred : (Fin n → Fin n) → Fin n → Prop)
    [∀ y, DecidablePred (pred y)]
    (hk1 : 1 ≤ k) (hd : d + k ≤ n - q)
    (hnil : ∀ m, ext m [] = ∅)
    (hbase : ∀ (S : Finset (Fin n)) (assign : Fin n → Fin n) (A : Finset (Fin n)),
      A.card = k → d + k ≤ n - S.card →
      ((cylinder S assign).filter fun y => ∀ a ∈ A, pred y a).card * n ^ d ≤
        n ^ (n - S.card) * (n - k) ^ d)
    (hgood : ∀ y ∈ goodInputs n,
      P.emitFromState (embed hnR y) (P.start, false) (r * q) = P.eval (embed hnR y) →
      ∃ (p : Fin r) (m : ι),
        let slice := P.emitFromState (embed hnR y)
          (P.iterState (embed hnR y) (p.val * q) (P.start, false)) q
        k ≤ (ext m slice).card ∧ ∀ a ∈ ext m slice, pred y a) :
    (goodInputs n).card * n ^ d ≤ (P.size * Fintype.card ι) * (n ^ n * (n - k) ^ d) := by
  classical
  have hsub : goodInputs n ⊆
      (Finset.univ : Finset (Fin P.size × ι)).biUnion fun vm =>
        (cylinder (∅ : Finset (Fin n)) (fun _ => ⟨0, hn0⟩)).filter fun y =>
          k ≤ (ext vm.2 (P.emitFromState (embed hnR y) (vm.1, false) q)).card ∧
          ∀ a ∈ ext vm.2 (P.emitFromState (embed hnR y) (vm.1, false) q), pred y a := by
    intro y hy
    obtain ⟨p, m, hcard, hpred⟩ := hgood y hy
      (P.emitFromState_eq_eval_of_evalTime_lt (embed hnR y) (r * q) P.start
        (Nat.lt_of_succ_le (Nat.add_le_add_right (hT _) 1 |>.trans hcover)))
    rcases hst : P.iterState (embed hnR y) (p.val * q) (P.start, false) with ⟨v, b⟩
    rw [hst] at hcard hpred
    cases b with
    | false =>
      exact Finset.mem_biUnion.mpr ⟨(v, m), Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun _ h => absurd h (Finset.notMem_empty _)⟩,
          hcard, hpred⟩⟩
    | true =>
      simp only [MultiOutputBranchingProgram.emitFromState_true, hnil, Finset.card_empty] at hcard
      omega
  simpa only [Fintype.card_prod, Fintype.card_fin] using card_biUnion_mul_le hsub fun vm => by
    have hleaf := card_cylinder_phase_le (k := k) (d := d) hnR P
      (fun L y => k ≤ (ext vm.2 L).card ∧ ∀ a ∈ ext vm.2 L, pred y a) q
      (fun S assign acc hSq => by
        by_cases hk : k ≤ (ext vm.2 acc).card
        · obtain ⟨A, hAsub, hAk⟩ := Finset.exists_subset_card_eq hk
          refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_)).trans
            (hbase S assign A hAk (by omega))
          obtain ⟨hyC, _, hall⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hyC, fun a ha => hall a (hAsub ha)⟩
        · rw [Finset.filter_eq_empty_iff.mpr fun _ _ h => hk h.1]
          simp)
      q ∅ (fun _ => ⟨0, hn0⟩) (vm.1, false) [] (by simp)
    simpa only [List.nil_append, Finset.card_empty, Nat.sub_zero] using hleaf

/-! ### Part 6: Parameter arithmetic helpers -/

private theorem phase_params_bound {n T : ℕ} (hn4 : 4 ≤ n) (hT : n ≤ T) :
    1 ≤ n / 2 ∧ T + 1 ≤ (T / (n / 2) + 1) * (n / 2) ∧
      3 ≤ T / (n / 2) + 1 ∧ n * (T / (n / 2) + 1) ≤ 4 * T := by
  set q := n / 2
  have hlt := Nat.lt_div_mul_add (a := T) (b := q) (by omega)
  have hle := Nat.div_mul_le_self T q
  have hdiv2 : 2 ≤ T / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2n5q : 2 * n ≤ 5 * q := by omega
  have h2q : 2 * q ≤ T := by omega
  refine ⟨by omega, ?_, by omega, ?_⟩ <;> nlinarith

private theorem phase_k_bounds {n r c : ℕ} (hn4 : 4 ≤ n) (hr3 : 3 ≤ r) (hc : 4 ≤ c) :
    1 ≤ (n + c * r - 1) / (c * r) ∧ n ≤ c * r * ((n + c * r - 1) / (c * r)) ∧
      4 * ((n + c * r - 1) / (c * r)) ≤ n ∧
      ((n + c * r - 1) / (c * r) - 1) * (c * r) < n := by
  set k := (n + c * r - 1) / (c * r)
  have hcr : 12 ≤ c * r := by nlinarith
  have hlt : n + c * r - 1 < k * (c * r) + c * r := Nat.lt_div_mul_add (by omega)
  have hdm : k * (c * r) ≤ n + c * r - 1 := Nat.div_mul_le_self _ _
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt' : (k - 1) * (c * r) < n := by
    have : (k - 1) * (c * r) + c * r = k * (c * r) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
    omega
  have hcomm : c * r * k = k * (c * r) := mul_comm _ _
  refine ⟨hk1, by omega, ?_, hlt'⟩
  by_cases h1 : k = 1
  · omega
  · have : 12 * (k - 1) ≤ (k - 1) * (c * r) := by nlinarith
    omega

private theorem pigeonhole_phase_card {α : Type*} [DecidableEq α] {r c k n : ℕ} {A : Finset α}
    {f : Fin r → Finset α} (hcov : A ⊆ Finset.univ.biUnion f) (hA : n ≤ c * A.card)
    (hlt : (k - 1) * (c * r) < n) : ∃ p : Fin r, k ≤ (f p).card := by
  by_contra hno
  push Not at hno
  have hle : A.card ≤ r * (k - 1) :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans <|
      (Finset.sum_le_sum fun p _ => Nat.le_sub_one_of_lt (hno p)).trans_eq (by simp)
  nlinarith

private theorem exists_phase_containing {r : ℕ} (offAt : ℕ → ℕ) (h0 : offAt 0 = 0)
    {target : ℕ} (hlt : target < offAt r) :
    ∃ p : Fin r, offAt p.val ≤ target ∧ target < offAt (p.val + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hle : offAt r ≤ target
    · exact ⟨⟨r, Nat.lt_succ_self r⟩, hle, hlt⟩
    · obtain ⟨p, hp1, hp2⟩ := ih (by omega)
      exact ⟨p.castSucc, hp1, hp2⟩

private theorem dvd_add_mod_complement {b : ℕ} (hb1 : 1 ≤ b) (off : ℕ) :
    b ∣ off + (b - off % b) % b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases h0 : off % b = 0
  · simp [h0]
  · have hlt : b - off % b < b := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (Nat.mod_lt _ hb1).le,
      Nat.mod_self]

private theorem beame_final_bound {n T r c k d S M : ℕ} (hn2 : 2 ≤ n) (hk_le_n : k ≤ n)
    (hn_le_4d : n ≤ 4 * d) (hnr : n * r ≤ 4 * T) (hn_le_crk : n ≤ c * r * k)
    (h1 : (goodInputs n).card * n ^ d ≤ S * (n ^ n * (n - k) ^ d)) (h7 : 7 * S ≤ 2 ^ M) :
    n ^ 2 ≤ 16 * c * T * M := by
  have hnd : n ^ d ≤ 2 ^ M * (n - k) ^ d :=
    (Nat.le_of_mul_le_mul_left
      (calc n ^ n * n ^ d ≤ 7 * (goodInputs n).card * n ^ d :=
              Nat.mul_le_mul_right _ (pow_le_seven_mul_card_goodInputs hn2)
        _ ≤ 7 * (S * (n ^ n * (n - k) ^ d)) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left 7 h1
        _ = n ^ n * (7 * S * (n - k) ^ d) := by ring)
      (Nat.pow_pos (by omega))).trans (Nat.mul_le_mul_right _ h7)
  have hkd : k * d ≤ n * M :=
    mul_le_mul_of_pow_le_two_pow_mul_sub_pow (by omega) hk_le_n hnd
  have hk_le : k ≤ 4 * M := Nat.le_of_mul_le_mul_left (by nlinarith) (by omega : 0 < n)
  calc n ^ 2 = n * n := by ring
    _ ≤ n * (c * r * k) := Nat.mul_le_mul_left n hn_le_crk
    _ = c * (n * r) * k := by ring
    _ ≤ c * (4 * T) * (4 * M) := Nat.mul_le_mul (Nat.mul_le_mul_left c hnr) hk_le
    _ = 16 * c * T * M := by ring

private theorem seven_mul_mul_le_two_pow (m a : ℕ) :
    7 * (m * a) ≤ 2 ^ (Nat.clog 2 m + Nat.clog 2 a + 3) := by
  have hm := Nat.le_pow_clog one_lt_two m
  have ha := Nat.le_pow_clog one_lt_two a
  rw [pow_add, pow_add]
  nlinarith [Nat.mul_le_mul hm ha]

/-! ### Part 7: Headline branching-program lower bounds -/

private theorem isUniqueVal_id_embed {n R : ℕ} (hnR : n ≤ R) (i₀ : Fin n) :
    IsUniqueVal (fun i : Fin n => Fin.castLE hnR i) (Fin.castLE hnR i₀) := by
  rw [isUniqueVal_iff_existsUnique]
  exact ⟨i₀, rfl, fun j hj => Fin.ext (by
    simpa only [Fin.val_castLE] using congrArg Fin.val hj)⟩

private theorem not_isUniqueVal_update_castLE {n R : ℕ} (hnR : n ≤ R)
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    ¬ IsUniqueVal
        (Function.update (fun i : Fin n => Fin.castLE hnR i) i₀ (Fin.castLE hnR i₁))
        (Fin.castLE hnR i₀) := by
  intro h
  obtain ⟨j, hj, _⟩ := isUniqueVal_iff_existsUnique.mp h
  by_cases hji : j = i₀
  · subst hji
    simp only [Function.update_self, Fin.ext_iff, Fin.val_castLE] at hj
    exact hne (Fin.ext hj.symm)
  · simp only [Function.update_of_ne hji, Fin.ext_iff, Fin.val_castLE] at hj
    exact hji (Fin.ext hj)

private theorem encodeValList_injective {R b : ℕ} (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b) :
    Function.Injective (encodeValList (R := R) b) := by
  intro L₀ L₁ hEeq
  have hlen : L₀.length = L₁.length :=
    Nat.eq_of_mul_eq_mul_right hb1 <| by
      simpa only [length_encodeValList] using congrArg List.length hEeq
  refine List.ext_getElem hlen fun j hj0 hj1 => Fin.ext ?_
  have hd := congrArg (fun l => ((l.drop (j * b)).take b).foldr Nat.bit 0) hEeq
  simpa only [slice_encodeValList L₀ j hj0, slice_encodeValList L₁ j hj1,
    foldr_bit_ofFn_testBit ((L₀[j]'hj0).isLt.trans_le hRb),
    foldr_bit_ofFn_testBit ((L₁[j]'hj1).isLt.trans_le hRb)] using hd

private theorem emitFromState_phase_split {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (st : Fin P.size × Bool)
    (q r : ℕ) (p : Fin r) :
    P.emitFromState x st (r * q) =
      P.emitFromState x st (p.val * q) ++
        P.emitFromState x (P.iterState x (p.val * q) st) q ++
        P.emitFromState x (P.iterState x (p.val * q + q) st) ((r - 1 - p.val) * q) := by
  have hsplit : r * q = (p.val * q + q) + (r - 1 - p.val) * q := by
    have := p.isLt
    rw [show p.val * q + q = (p.val + 1) * q by ring, ← Nat.add_mul,
      show p.val + 1 + (r - 1 - p.val) = r by omega]
  rw [hsplit, P.emitFromState_add, P.emitFromState_add]

private theorem emitFromState_phase_eq_drop_take {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (st : Fin P.size × Bool)
    (q r : ℕ) (p : Fin r) :
    P.emitFromState x (P.iterState x (p.val * q) st) q =
      ((P.emitFromState x st (r * q)).drop (P.emitFromState x st (p.val * q)).length).take
        (P.emitFromState x (P.iterState x (p.val * q) st) q).length := by
  rw [emitFromState_phase_split P x st q r p, List.append_assoc, List.drop_left' rfl,
    List.take_left' rfl]

private theorem emitFromState_phase_length_succ {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (st : Fin P.size × Bool) (q p : ℕ) :
    (P.emitFromState x st ((p + 1) * q)).length =
      (P.emitFromState x st (p * q)).length +
        (P.emitFromState x (P.iterState x (p * q) st) q).length := by
  rw [show (p + 1) * q = p * q + q by ring, P.emitFromState_add, List.length_append]

private theorem beame_phase4_timeSpace_lower_bound {n T S M : ℕ} (hn2 : 2 ≤ n) (hn_le_T : n ≤ T)
    (hM : 1 ≤ M) (h7 : 7 * S ≤ 2 ^ M)
    (hphase : ∀ (q r k d : ℕ), 4 ≤ n → q = n / 2 → T + 1 ≤ r * q → 1 ≤ k → 4 * k ≤ n →
      (k - 1) * (4 * r) < n → d = n - q - k →
      (goodInputs n).card * n ^ d ≤ S * (n ^ n * (n - k) ^ d)) :
    n ^ 2 ≤ 64 * T * M := by
  by_cases hn4 : 4 ≤ n
  · set q := n / 2
    set r := T / q + 1
    obtain ⟨_, hcover, hr3, hnr⟩ : 1 ≤ q ∧ T + 1 ≤ r * q ∧ 3 ≤ r ∧ n * r ≤ 4 * T :=
      phase_params_bound hn4 hn_le_T
    set k := (n + 4 * r - 1) / (4 * r)
    obtain ⟨hk1, hn_le_4rk, h4k_le, hlt_k⟩ :
        1 ≤ k ∧ n ≤ 4 * r * k ∧ 4 * k ≤ n ∧ (k - 1) * (4 * r) < n :=
      phase_k_bounds hn4 hr3 (le_refl 4)
    exact beame_final_bound hn2 (by omega) (by omega) hnr hn_le_4rk
      (hphase q r k (n - q - k) hn4 rfl hcover hk1 h4k_le hlt_k rfl) h7
  · nlinarith

/-- **Beame's `T · S = Ω(n²)` time–space lower bound for finding unique elements** on
arbitrary-order
`R`-way multi-output branching programs ([Beame1991]; [Beame1989]): every
`MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R)` (`2 ≤ n`, `n ≤ R`) running in time `T` that
emits exactly the set of unique values (`∀ x v, v ∈ P.eval x ↔ IsUniqueVal x v`, in any order and
with duplicate emissions permitted) satisfies `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3)`. -/
theorem beame_uniqueElements_timeSpace_lower_bound {n R T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R))
    (hT : P.RunsInTime T)
    (hcorr : ∀ (x : Fin n → Fin R) (v : Fin R), v ∈ P.eval x ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3) := by
  classical
  have hn_le_T : n ≤ T :=
    le_time_of_distinguishes_id_update hn2 hnR P hT fun i₀ i₁ hne heq =>
      not_isUniqueVal_update_castLE hnR hne <|
        (hcorr _ _).mp (heq ▸ (hcorr _ _).mpr (isUniqueVal_id_embed hnR i₀))
  refine beame_phase4_timeSpace_lower_bound hn2 hn_le_T (by omega)
    (by simpa [Nat.clog_one_right] using seven_mul_mul_le_two_pow P.size 1)
    fun q r k d hn4 hq hcover hk1 h4k hlt_k hd => ?_
  let extVal (_ : Unit) (L : List (Fin R)) : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n => Fin.castLE hnR u ∈ L
  simpa only [Fintype.card_unit, mul_one] using
    beame_phase_count_bound (ι := Unit) (k := k) (d := d) (q := q) (r := r) (by omega) hnR P hT
      hcover extVal IsUniqueVal hk1 (by omega) (fun _ => by simp [extVal])
      (fun S assign U hUk hdk => card_cylinder_all_unique_vals_le S assign U hUk hdk)
      fun y hy hfull => by
        have hmem_iff (v : Fin R) : v ∈ P.eval (embed hnR y) ↔
            ∃ p : Fin r, v ∈ P.emitFromState (embed hnR y)
              (P.iterState (embed hnR y) (p.val * q) (P.start, false)) q := by
          rw [← hfull, P.emitFromState_mul_eq_flatMap, List.mem_flatten]
          simp [Fin.exists_iff]
        have hcov : uniqueVals y ⊆ Finset.univ.biUnion fun p : Fin r =>
            extVal () (P.emitFromState (embed hnR y)
              (P.iterState (embed hnR y) (p.val * q) (P.start, false)) q) := fun u hu => by
          obtain ⟨p, hp⟩ := (hmem_iff _).mp
            ((hcorr _ _).mpr ((isUniqueVal_embed_iff hnR y u).mpr (mem_uniqueVals.mp hu)))
          exact Finset.mem_biUnion.mpr
            ⟨p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩⟩
        obtain ⟨p, hp⟩ := pigeonhole_phase_card hcov
          (card_uniqueVals_eq_card_uniqueIndices y ▸ (Finset.mem_filter.mp hy).2) hlt_k
        exact ⟨p, (), hp, fun u hu => (isUniqueVal_embed_iff hnR y u).mp <|
          (hcorr _ _).mp ((hmem_iff _).mpr ⟨p, (Finset.mem_filter.mp hu).2⟩)⟩

/-- Specialization of `beame_uniqueElements_timeSpace_lower_bound` to the canonical quadratic range
`R = n ^ 2` (`2 ≤ n`). -/
theorem beame_uniqueElements_sq_range_timeSpace_lower_bound {n T : ℕ}
    (hn2 : 2 ≤ n)
    (P : MultiOutputBranchingProgram (Fin n) (Fin (n ^ 2)) (Fin (n ^ 2)))
    (hT : P.RunsInTime T)
    (hcorr : ∀ (x : Fin n → Fin (n ^ 2)) (v : Fin (n ^ 2)), v ∈ P.eval x ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3) :=
  beame_uniqueElements_timeSpace_lower_bound hn2 (by nlinarith) P hT hcorr

private theorem le_time_of_uniqueIndicator {n R T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, P.eval x = uniqueIndicator x) :
    n ≤ T := by
  refine le_time_of_distinguishes_id_update hn2 hnR P hT fun i₀ i₁ hne heq => ?_
  have hbit := congrArg (·[i₀.val]?) ((hcorr _).symm.trans (heq.trans (hcorr _)))
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_uniqueIndicator _ _ i₀.isLt, getElem_uniqueIndicator _ _ i₀.isLt] at hbit
  simp only [Option.some.injEq, decide_eq_decide] at hbit
  obtain ⟨_, _, huniq⟩ := isUniqueVal_iff_existsUnique.mp (hbit.mp (isUniqueVal_id_embed hnR i₀))
  exact hne ((huniq i₀ rfl).trans (huniq i₁ (by simp [hne.symm])).symm)

/-- **Ordered `n`-bit uniqueness indicator lower bound** on `R`-way multi-output branching programs
(after [Beame1991]): emitting `uniqueIndicator x : List Bool` in time `T` (`2 ≤ n`, `n ≤ R`)
requires `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + Nat.clog 2 (n + 1) + 3)`. -/
theorem beame_uniqueIndicator_timeSpace_lower_bound {n R T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, P.eval x = uniqueIndicator x) :
    n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + Nat.clog 2 (n + 1) + 3) := by
  classical
  refine beame_phase4_timeSpace_lower_bound hn2 (le_time_of_uniqueIndicator hn2 hnR P hT hcorr)
    (by omega) (seven_mul_mul_le_two_pow P.size (n + 1))
    fun q r k d hn4 hq hcover hk1 h4k hlt_k hd => ?_
  simpa only [Fintype.card_fin] using
    beame_phase_count_bound (ι := Fin (n + 1)) (k := k) (d := d) (q := q) (r := r) (by omega)
      hnR P hT hcover (fun o => trueIndicesAt n o.val) (fun y i => i ∈ uniqueIndices y) hk1
      (by omega) (fun o => by simp [trueIndicesAt])
      (fun S assign I₀ hIk hdk => card_cylinder_all_unique_indices_le S assign I₀ hIk hdk)
      fun y hy hfull => by
        have hfull' := hfull.trans (hcorr _)
        let offAt (p : ℕ) := (P.emitFromState (embed hnR y) (P.start, false) (p * q)).length
        let sliceAt (p : Fin r) :=
          P.emitFromState (embed hnR y)
            (P.iterState (embed hnR y) (p.val * q) (P.start, false)) q
        have hlen (p : Fin r) : offAt p.val + (sliceAt p).length ≤ n := by
          have := congrArg List.length
            (hfull'.symm.trans (emitFromState_phase_split P (embed hnR y) (P.start, false) q r p))
          simp only [length_uniqueIndicator, List.length_append] at this
          dsimp only [offAt, sliceAt]
          omega
        have hget (p : Fin r) {j : ℕ} (hj : j < (sliceAt p).length) (hlt : offAt p.val + j < n) :
            (sliceAt p)[j]'hj = true ↔ (⟨offAt p.val + j, hlt⟩ : Fin n) ∈ uniqueIndices y := by
          have hd := congrArg (·[j]?)
            (hfull' ▸ emitFromState_phase_eq_drop_take P (embed hnR y) (P.start, false) q r p)
          rw [List.getElem?_eq_getElem hj, List.getElem?_take_of_lt hj, List.getElem?_drop,
            List.getElem?_eq_getElem ((length_uniqueIndicator _).symm ▸ hlt),
            getElem_uniqueIndicator] at hd
          exact iff_of_eq <| by
            simpa only [Option.some.injEq, decide_eq_true_eq, uniqueIndices, Finset.mem_filter,
              Finset.mem_univ, true_and, embed, isUniqueVal_embed_iff] using
              congrArg (· = some true) hd
        have hcov : uniqueIndices y ⊆
            Finset.univ.biUnion fun p : Fin r => trueIndicesAt n (offAt p.val) (sliceAt p) := by
          intro i hi
          obtain ⟨p, hlo, hhi⟩ := exists_phase_containing (r := r) offAt (by simp [offAt])
            (by simpa only [offAt, hfull', length_uniqueIndicator] using i.isLt)
          rw [show offAt (p.val + 1) = offAt p.val + (sliceAt p).length from
            emitFromState_phase_length_succ P (embed hnR y) (P.start, false) q p.val] at hhi
          have hlen_p := hlen p
          refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, ⟨hlo, by omega⟩, (hget p (by omega) (by omega)).mpr ?_⟩⟩
          simpa only [Fin.ext_iff, Nat.add_sub_cancel' hlo] using hi
        obtain ⟨p, hp⟩ := pigeonhole_phase_card hcov (Finset.mem_filter.mp hy).2 hlt_k
        have hlen_p := hlen p
        refine ⟨p, ⟨offAt p.val, by omega⟩, hp, fun i hi => ?_⟩
        obtain ⟨⟨hlo, hlt⟩, htrue⟩ := (Finset.mem_filter.mp hi).2
        dsimp only at hlo hlt htrue
        simpa only [Fin.ext_iff, Nat.add_sub_cancel' hlo] using (hget p hlt (by omega)).mp htrue

private theorem alignedChunks_sound {R b : ℕ} (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b) (L : List (Fin R)) :
    ∀ (bits : List Bool) (base : ℕ),
      bits = ((encodeValList b L).drop (base * b)).take bits.length →
      ∀ w ∈ alignedChunks b hb1 bits,
        ∃ j : ℕ, ∃ hj : j < L.length, (L[j]'hj).val = w := by
  intro bits
  induction hlen_b : bits.length using Nat.strong_induction_on generalizing bits with
  | _ len ih =>
    intro base hbits w hw
    unfold alignedChunks at hw
    split_ifs at hw with hblen
    · rcases List.mem_cons.mp hw with rfl | htail
      · have hbase_lt : base < L.length := by
          have := congrArg List.length hbits
          rw [List.length_take, List.length_drop, length_encodeValList] at this
          exact Nat.lt_of_mul_lt_mul_right (by omega : base * b < L.length * b)
        refine ⟨base, hbase_lt, ?_⟩
        rw [hlen_b] at hblen
        rw [show bits.take b = ((encodeValList b L).drop (base * b)).take b by
            rw [hbits, List.take_take, Nat.min_eq_left hblen],
          slice_encodeValList L base hbase_lt,
          foldr_bit_ofFn_testBit ((L[base]'hbase_lt).isLt.trans_le hRb)]
      · refine ih (bits.drop b).length (by
            rw [List.length_drop]
            omega)
          (bits.drop b) rfl (base + 1) ?_ w htail
        rw [List.length_drop, hlen_b]
        conv_lhs =>
          rw [hbits, List.drop_take, List.drop_drop, show base * b + b = (base + 1) * b by ring]
    · exact absurd hw List.not_mem_nil

private theorem alignedWords_sound {n R b : ℕ} (hnR : n ≤ R) (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (L : List (Fin R)) (off : ℕ) (slice : List Bool)
    (hslice : slice = ((encodeValList b L).drop off).take slice.length)
    {u : Fin n} (hu : u.val ∈ alignedWords b hb1 ⟨off % b, Nat.mod_lt _ hb1⟩ slice) :
    Fin.castLE hnR u ∈ L := by
  set skip := (b - off % b) % b
  obtain ⟨base, hbase⟩ := dvd_add_mod_complement hb1 off
  have hdrop_eq : slice.drop skip =
      ((encodeValList b L).drop (base * b)).take (slice.drop skip).length := by
    conv_lhs => rw [hslice]
    rw [List.drop_take, List.drop_drop, hbase.trans (mul_comm b base), List.length_drop]
  obtain ⟨j, hj, hjeq⟩ := alignedChunks_sound hb1 hRb L (slice.drop skip) base hdrop_eq u.val hu
  exact (Fin.ext hjeq : L[j]'hj = Fin.castLE hnR u) ▸ List.getElem_mem hj

private theorem mem_alignedWords_of_word_in_phase {R b : ℕ} (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (L : List (Fin R)) (off : ℕ) (slice : List Bool)
    (hslice : slice = ((encodeValList b L).drop off).take slice.length)
    {j : ℕ} (hjL : j < L.length) (hlo : off ≤ j * b) (hhi : (j + 1) * b ≤ off + slice.length) :
    (L[j]'hjL).val ∈ alignedWords b hb1 ⟨off % b, Nat.mod_lt _ hb1⟩ slice := by
  set skip := (b - off % b) % b
  obtain ⟨q₀, hq₀⟩ := dvd_add_mod_complement hb1 off
  have hq₀' : off + skip = q₀ * b := hq₀.trans (mul_comm b q₀)
  have hskip_lt : skip < b := Nat.mod_lt _ hb1
  have hjb : (j + 1) * b = j * b + b := Nat.add_one_mul j b
  have hq_le : q₀ ≤ j :=
    Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (by omega : q₀ * b < (j + 1) * b))
  set m := j - q₀
  have hm_eq : off + skip + m * b = j * b := by
    rw [hq₀', ← Nat.add_mul, Nat.add_sub_cancel' hq_le]
  have hm_len : (m + 1) * b ≤ (slice.drop skip).length := by
    rw [List.length_drop, Nat.add_one_mul]
    omega
  have hmem_w := mem_alignedChunks_of_slice hb1 (slice.drop skip) m hm_len
  have hbits_eq : ((slice.drop skip).drop (m * b)).take b =
      ((encodeValList b L).drop (j * b)).take b := by
    rw [List.drop_drop, hslice, List.drop_take, List.take_take, Nat.min_eq_left (by omega),
      List.drop_drop, ← Nat.add_assoc, hm_eq]
  rwa [hbits_eq, slice_encodeValList L j hjL,
    foldr_bit_ofFn_testBit ((L[j]'hjL).isLt.trans_le hRb)] at hmem_w

private theorem bitStream_unstraddled_cover {n R b q r : ℕ} (hnR : n ≤ R)
    (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (y : Fin n → Fin n) (L : List (Fin R))
    (hfull : P.emitFromState (embed hnR y) (P.start, false) (r * q) = encodeValList b L)
    (hML : ∀ v : Fin R, v ∈ L ↔ IsUniqueVal (embed hnR y) v) :
    ∃ straddle : Finset (Fin n), straddle.card ≤ r - 1 ∧
      uniqueVals y \ straddle ⊆ Finset.univ.biUnion fun p : Fin r =>
        Finset.univ.filter fun u : Fin n =>
          u.val ∈ alignedWords b hb1
            ⟨(P.emitFromState (embed hnR y) (P.start, false) (p.val * q)).length % b,
              Nat.mod_lt _ hb1⟩
            (P.emitFromState (embed hnR y)
              (P.iterState (embed hnR y) (p.val * q) (P.start, false)) q) := by
  let offAt (p : ℕ) : ℕ := (P.emitFromState (embed hnR y) (P.start, false) (p * q)).length
  let sliceAt (p : Fin r) : List Bool :=
    P.emitFromState (embed hnR y) (P.iterState (embed hnR y) (p.val * q) (P.start, false)) q
  let straddle : Finset (Fin n) :=
    (Finset.range (r - 1)).biUnion fun t =>
      let idx := offAt (t + 1) / b
      if hidx : idx < L.length then
        if hlt : (L[idx]'hidx).val < n then {⟨(L[idx]'hidx).val, hlt⟩} else ∅
      else ∅
  have hstrad_card : straddle.card ≤ r - 1 :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun t _ => show _ ≤ 1 by
        dsimp only
        split_ifs <;> simp).trans_eq (by simp)
  refine ⟨straddle, hstrad_card, fun u hu => ?_⟩
  obtain ⟨huU, huNS⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨j, hjL, hjEq⟩ := List.mem_iff_getElem.mp <|
    (hML _).mpr ((isUniqueVal_embed_iff hnR y u).mpr (mem_uniqueVals.mp huU))
  obtain ⟨p, hlo, hhi⟩ := exists_phase_containing (r := r) offAt (by simp [offAt])
    (by simpa only [offAt, hfull, length_encodeValList] using Nat.mul_lt_mul_of_pos_right hjL hb1)
  have hhi_full : (j + 1) * b ≤ offAt (p.val + 1) := by
    by_contra hcut
    have hp_int : p.val < r - 1 := Nat.lt_of_le_of_ne (by omega) fun heq =>
      hcut (by simpa only [show p.val + 1 = r by omega, offAt, hfull, length_encodeValList] using
        Nat.mul_le_mul_right b hjL)
    have hdiv_eq : offAt (p.val + 1) / b = j :=
      Nat.div_eq_of_lt_le (Nat.le_of_lt hhi) (Nat.lt_of_not_ge hcut)
    refine huNS (Finset.mem_biUnion.mpr ⟨p.val, Finset.mem_range.mpr hp_int, ?_⟩)
    simp only [hdiv_eq, hjL, ↓reduceDIte, hjEq, Fin.val_castLE, u.isLt, Finset.mem_singleton,
      Fin.eta]
  have hmem_w := mem_alignedWords_of_word_in_phase hb1 hRb L (offAt p.val) (sliceAt p)
    (hfull ▸ emitFromState_phase_eq_drop_take P (embed hnR y) (P.start, false) q r p)
    hjL hlo (emitFromState_phase_length_succ P (embed hnR y) (P.start, false) q p.val ▸ hhi_full)
  rw [hjEq, Fin.val_castLE] at hmem_w
  exact Finset.mem_biUnion.mpr
    ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem_w⟩⟩

/-- **Arbitrary-order `b`-bit aligned value-stream lower bound** on `R`-way multi-output branching
programs (after [Beame1991]): if `P` outputs `encodeValList b (L x)` where
`∀ v, v ∈ L x ↔ IsUniqueVal x v` (`2 ≤ n`, `n ≤ R`, `R ≤ 2 ^ b`), then
`n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 3)`. -/
theorem beame_bitStream_uniqueElements_timeSpace_lower_bound {n R b T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (hRb : R ≤ 2 ^ b)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, ∃ L : List (Fin R),
      P.eval x = encodeValList b L ∧ ∀ v : Fin R, v ∈ L ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 3) := by
  classical
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h => absurd (h ▸ hRb) (by omega)
  have hn_le_T : n ≤ T :=
    le_time_of_distinguishes_id_update hn2 hnR P hT fun i₀ i₁ hne heq => by
      obtain ⟨L₀, hE₀, hM₀⟩ := hcorr (fun i => Fin.castLE hnR i)
      obtain ⟨L₁, hE₁, hM₁⟩ := hcorr
        (Function.update (fun i => Fin.castLE hnR i) i₀ (Fin.castLE hnR i₁))
      exact not_isUniqueVal_update_castLE hnR hne <|
        (hM₁ _).mp ((encodeValList_injective hb1 hRb (hE₀.symm.trans (heq.trans hE₁))) ▸
          (hM₀ _).mpr (isUniqueVal_id_embed hnR i₀))
  by_cases hn4 : 4 ≤ n
  · set q := n / 2
    set r := T / q + 1
    obtain ⟨_, hcover, hr3, hnr⟩ : 1 ≤ q ∧ T + 1 ≤ r * q ∧ 3 ≤ r ∧ n * r ≤ 4 * T :=
      phase_params_bound hn4 hn_le_T
    by_cases hbig : n ≤ 8 * (r - 1)
    · have hr1q : (r - 1) * q ≤ T := by
        simpa only [r, Nat.add_sub_cancel] using Nat.div_mul_le_self T q
      nlinarith [show 2 * n ≤ 5 * q by omega]
    · set k := (n + 8 * r - 1) / (8 * r)
      obtain ⟨hk1, hn_le_8rk, h4k_le, hlt_k⟩ :
          1 ≤ k ∧ n ≤ 8 * r * k ∧ 4 * k ≤ n ∧ (k - 1) * (8 * r) < n :=
        phase_k_bounds hn4 hr3 (by omega : 4 ≤ 8)
      set d := n - q - k
      let extBits (offMod : Fin b) (bits : List Bool) : Finset (Fin n) :=
        Finset.univ.filter fun u : Fin n => u.val ∈ alignedWords b hb1 offMod bits
      refine beame_final_bound (d := d) hn2 (by omega) (by omega) hnr hn_le_8rk ?_
        (seven_mul_mul_le_two_pow P.size b)
      simpa only [Fintype.card_fin] using
        beame_phase_count_bound (ι := Fin b) (k := k) (d := d) (q := q) (r := r) (by omega)
          hnR P hT hcover extBits IsUniqueVal hk1 (by omega)
          (fun _ => Finset.filter_eq_empty_iff.mpr fun _ _ => by
            rw [alignedWords, List.drop_nil, alignedChunks.eq_def, List.length_nil,
              dite_eq_right (Nat.not_le_of_lt hb1)]
            exact List.not_mem_nil)
          (fun S assign U hUk hdk => card_cylinder_all_unique_vals_le S assign U hUk hdk)
          fun y hy hfull => by
            obtain ⟨L, hEL, hML⟩ := hcorr (embed hnR y)
            have hfull' := hfull.trans hEL
            obtain ⟨straddle, hstrad_card, hcov⟩ :=
              bitStream_unstraddled_cover hnR hb1 hRb P y L hfull' hML
            have hrem_ge : n ≤ 8 * (uniqueVals y \ straddle).card := by
              have hy_u : n ≤ 4 * (uniqueVals y).card :=
                card_uniqueVals_eq_card_uniqueIndices y ▸ (Finset.mem_filter.mp hy).2
              have := Finset.le_card_sdiff straddle (uniqueVals y)
              omega
            obtain ⟨p, hp⟩ := pigeonhole_phase_card hcov hrem_ge hlt_k
            refine ⟨p, ⟨_, Nat.mod_lt _ hb1⟩, hp, fun u hu => ?_⟩
            exact (isUniqueVal_embed_iff hnR y u).mp <| (hML _).mp <|
              alignedWords_sound hnR hb1 hRb L _ _
                (hfull' ▸ emitFromState_phase_eq_drop_take P (embed hnR y) (P.start, false) q r p)
                (Finset.mem_filter.mp hu).2
  · nlinarith

end Cslib.BranchingPrograms

/-! ### Part 8: Native `Turing.MultiTapeTM` Unique-Elements time–space lower bounds -/

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

/-- **Native `Turing.MultiTapeTM` lower bound for `uniqueIndicator`** (after [Beame1991]):
every `k`-tape `State`-state machine outputting `uniqueIndicator x` on `encodeWordVec b x` within
`T` steps and visited work-tape space `s` (`2 ≤ n`, `n ≤ R`) satisfies
`n ^ 2 ≤ 64 * T * (Nat.clog 2 ((T + 1) * (n * b + 2) * |BoundedStorage| * 3) +
Nat.clog 2 (n + 1) + 3)`. -/
theorem beame_uniqueIndicator_timeSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = uniqueIndicator x) :
    n ^ 2 ≤ 64 * T *
      (Nat.clog 2 ((T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) +
        Nat.clog 2 (n + 1) + 3) := by
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => by
    subst hb0
    let x₀ : Fin n → Fin R := fun i => Fin.castLE hnR i
    let x₁ : Fin n → Fin R := fun _ => ⟨0, by omega⟩
    have henc0 (y : Fin n → Fin R) : encodeWordVec 0 y = [] := by
      simp [encodeWordVec, List.flatMap_eq_nil_iff]
    have hbit := congrArg (·[0]?) ((hcorr x₀).symm.trans (by rw [henc0 x₀, ← henc0 x₁, hcorr x₁]))
    rw [List.getElem?_eq_getElem ((length_uniqueIndicator x₀).symm ▸ (by omega : 0 < n)),
      List.getElem?_eq_getElem ((length_uniqueIndicator x₁).symm ▸ (by omega : 0 < n)),
      getElem_uniqueIndicator _ _ (by omega), getElem_uniqueIndicator _ _ (by omega)] at hbit
    simp only [Option.some.injEq, decide_eq_decide] at hbit
    obtain ⟨_, _, huniq⟩ := isUniqueVal_iff_existsUnique.mp
      (hbit.mp (isUniqueVal_id_embed hnR ⟨0, by omega⟩))
    exact absurd (congrArg Fin.val ((huniq ⟨0, by omega⟩ rfl).trans (huniq ⟨1, by omega⟩ rfl).symm))
      (by simp)
  obtain ⟨P, hsize, hT, heval⟩ :=
    tm.exists_multiOutputBranchingProgram_runsInTime (R := R) (by omega : 0 < n) hb1 s T
  rw [← hsize]
  exact Cslib.BranchingPrograms.beame_uniqueIndicator_timeSpace_lower_bound hn2 hnR P hT
    fun x => (heval x (hspace x)).trans (hcorr x)

/-- Linear-space-parameter form of `beame_uniqueIndicator_timeSpace_lower_bound`. -/
theorem beame_uniqueIndicator_linearSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = uniqueIndicator x) :
    n ^ 2 ≤ 64 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + Nat.clog 2 (n + 1) + 5) :=
  (beame_uniqueIndicator_timeSpace_lower_bound tm hn2 hnR hspace hcorr).trans
    (Nat.mul_le_mul_left _ (by
      have := clog_boundedStorage_config_card_le (k := k) (m := n * b) (s := s) (T := T)
        (State := State)
      omega))

/-- **Native `Turing.MultiTapeTM` lower bound for arbitrary-order Unique Elements** ([Beame1991]):
every `k`-tape machine emitting `encodeValList b (L x)` where `∀ v, v ∈ L x ↔ IsUniqueVal x v`
within `T` steps and visited work-tape space `s` (`2 ≤ n`, `n ≤ R`, `R ≤ 2 ^ b`) satisfies
`n ^ 2 ≤ 128 * T * (Nat.clog 2 ((T + 1) * (n * b + 2) * |BoundedStorage| * 3) +
Nat.clog 2 b + 3)`. -/
theorem beame_uniqueElements_timeSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R, ∃ L : List (Fin R),
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeValList b L ∧
      ∀ v : Fin R, v ∈ L ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 128 * T *
      (Nat.clog 2 ((T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) +
        Nat.clog 2 b + 3) := by
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h => absurd (h ▸ hRb) (by omega)
  obtain ⟨P, hsize, hT, heval⟩ :=
    tm.exists_multiOutputBranchingProgram_runsInTime (R := R) (by omega : 0 < n) hb1 s T
  rw [← hsize]
  exact beame_bitStream_uniqueElements_timeSpace_lower_bound hn2 hnR hRb P hT fun x => by
    obtain ⟨L, hout, hmem⟩ := hcorr x
    exact ⟨L, (heval x (hspace x)).trans hout, hmem⟩

/-- Linear-space-parameter form of `beame_uniqueElements_timeSpace_lower_bound`. -/
theorem beame_uniqueElements_linearSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R, ∃ L : List (Fin R),
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeValList b L ∧
      ∀ v : Fin R, v ∈ L ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 128 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + Nat.clog 2 b + 5) :=
  (beame_uniqueElements_timeSpace_lower_bound tm hn2 hnR hRb hspace hcorr).trans
    (Nat.mul_le_mul_left _ (by
      have := clog_boundedStorage_config_card_le (k := k) (m := n * b) (s := s) (T := T)
        (State := State)
      omega))

end Turing.MultiTapeTM
