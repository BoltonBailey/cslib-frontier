/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Cole
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Fits
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Sorting a prefix with a CREW adaptation of Cole's schedule

A key and its original slot share one word. The slot breaks ties in input
order. Padding uses the inclusive upper bound on the keys. Its slots come
after all real slots, even those with the maximum key. This leaves the full
range of the key field available to callers.

## Main results

* `permutationProgram_spec` gives the stable permutation `Tuple.sort` on the
  first *n* slots, including duplicate keys and a partial final block.
* `permutationLimit_time` adds at most `19 + 3 * Nat.clog 2 n * 4338` steps to
  the key evaluation. With constant-cost keys, `permutationLimit` gives
  `O(log(n + 2))` span and `O((n + 1) log(n + 2))` work.
  `permutationWords_eq` bounds the shared scratch size exactly.
-/

public section

namespace Cslib.PRAM.Cole

open WordRAM (Fits)

variable {n M P w : ℕ}

/-- The least power of two at least the source length. -/
abbrev padded (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

/-- The sorting pool covers up to 14 fields per input row. -/
theorem fieldLanes {f : ℕ} (capacity : 7 * bankSize (Nat.clog 2 n) ≤ P)
    (fields : f ≤ 14) : f * n ≤ P := by
  have available := Nat.mul_le_mul fields (Nat.le_pow_clog Nat.one_lt_two n)
  rw [bankSize, Nat.pow_succ] at capacity
  omega

/-- The packed input and sorted output occupy parts of the merge banks.
Initialization and the final copy each read the previous snapshot. -/
@[expose] def permutationWords (n : ℕ) : ℕ :=
  scratchWords (Nat.clog 2 n)

theorem permutationWords_eq (n : ℕ) : permutationWords n = 16 * padded n := by
  rw [permutationWords, scratchWords, bankSize, Nat.pow_succ]
  change 8 * (padded n * 2) = _
  omega

/-- Use the key quotient for comparison and the remainder for the source slot. -/
@[expose] def packedKey (q key i : ℕ) : ℕ := key * q + i

/-- The packing multiplier and the divisor for recovering the slot fit in one word. -/
theorem padded_fits (scratch : Block (permutationWords n) M) (width : M ≤ 2 ^ w) :
    Fits w (padded n) := by
  have pos : 0 < padded n := Nat.two_pow_pos _
  have cap := scratch.length_le
  rw [permutationWords_eq] at cap
  exact lt_of_lt_of_le (by omega) width

/-- The sorted key array used to recover the permutation of the real prefix. -/
@[expose] def permutationOutput (scratch : Block (permutationWords n) M) : Block (padded n) M :=
  ⟨scratch.base + padded n, by
    have h := scratch.bounds
    change scratch.base + permutationWords n ≤ M at h
    have size := permutationWords_eq n
    omega⟩

private def Layout.ofPermutationScratch (scratch : Block (permutationWords n) M) :
    Layout (Nat.clog 2 n) M where
  input := ⟨scratch.base, by
    have h := scratch.bounds
    change scratch.base + permutationWords n ≤ M at h
    change scratch.base + padded n ≤ M
    have size := permutationWords_eq n
    omega⟩
  output := permutationOutput scratch
  scratch := scratch

private def pack (keyCode : Fin n → Expr) (maxKey : ℕ) (i : Fin (padded n)) : Expr :=
  if h : i.val < n then
    .bin .add (.bin .mul (keyCode ⟨i.val, h⟩) (.literal (padded n))) (.literal i.val)
  else .literal (packedKey (padded n) maxKey i.val)

private def packedValue (key : Fin n → ℕ) (maxKey : ℕ) (i : Fin (padded n)) : ℕ :=
  packedKey (padded n) (if h : i.val < n then key ⟨i.val, h⟩ else maxKey) i.val

private theorem restrict_permutation {key : Fin n → ℕ} {maxKey : ℕ}
    (bounded : ∀ i, key i ≤ maxKey) {p : Equiv.Perm (Fin (padded n))}
    (sorted : Monotone (fun i => packedValue key maxKey (p i))) :
    ∃ perm : Equiv.Perm (Fin n), ∀ i,
      packedValue key maxKey (p (i.castLE (Nat.le_pow_clog Nat.one_lt_two n))) =
        packedKey (padded n) (key (perm i)) (perm i).val := by
  classical
  have fits : n ≤ padded n := Nat.le_pow_clog Nat.one_lt_two n
  let lower : Fin n → Fin (padded n) := fun j => p.symm (j.castLE fits)
  have lowerInj : Function.Injective lower :=
    p.symm.injective.comp (Fin.castLE_injective fits)
  have isReal (i : Fin n) : (p (i.castLE fits)).val < n := by
    by_contra! isDummy
    let point := i.castLE fits
    have lowValue (j : Fin n) : packedValue key maxKey (p (lower j)) <
        maxKey * padded n + n := by
      simp only [lower, Equiv.apply_symm_apply, packedValue, Fin.val_castLE, dite_eq_left j.isLt]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (bounded j)) j.isLt
    have highValue : maxKey * padded n + n ≤ packedValue key maxKey (p point) := by
      have outside : ¬ (p point).val < n := Nat.not_lt_of_ge isDummy
      simp only [packedValue, dite_eq_right outside, packedKey]
      exact Nat.add_le_add_left isDummy _
    have earlier (j : Fin n) : (lower j).val < i.val := by
      change lower j < point
      exact lt_of_not_ge (fun le => (lowValue j).not_ge (highValue.trans (sorted le)))
    let embed (j : Fin n) : Fin i.val := ⟨(lower j).val, earlier j⟩
    have embedInj : Function.Injective embed := fun a b eq =>
      lowerInj (Fin.ext (congrArg (fun j : Fin i.val => j.val) eq))
    have le := Fintype.card_le_of_injective embed embedInj
    exact i.isLt.not_ge (by simpa only [Fintype.card_fin] using le)
  let narrow (i : Fin n) : Fin n := ⟨(p (i.castLE fits)).val, isReal i⟩
  have narrowInj : Function.Injective narrow := fun i j eq =>
    Fin.castLE_injective _ (p.injective (Fin.ext (congrArg (fun i : Fin n => i.val) eq)))
  let eqv := Equiv.ofBijective narrow ⟨narrowInj, Finite.surjective_of_injective narrowInj⟩
  exact ⟨eqv, fun i => by simp only [packedValue, dite_eq_left (isReal i)]; rfl⟩

/-- Load bounded keys into the padded array, then sort their tagged words. -/
def permutationProgram (scratch : Block (permutationWords n) M) (keyCode : Fin n → Expr)
    (maxKey : ℕ) : Program P :=
  let layout := Layout.ofPermutationScratch scratch
  (Program.stage (layout.input.write (pack keyCode maxKey))).seq layout.program

/-- Charge the packing pass and all CREW sorting rounds. -/
@[expose] def permutationLimit (n M keyTime keySpace : ℕ) : Usage :=
  (⟨keyTime + 7, 1 + padded n * (keyTime + 6), M + padded n * (keySpace + 3)⟩ : Usage).thenDo
    (limit (Nat.clog 2 n) M)

/-- Packing and sorting add logarithmic span to the key evaluation cost. -/
theorem permutationLimit_time (n M keyTime keySpace : ℕ) :
    (permutationLimit n M keyTime keySpace).time =
      keyTime + 19 + 3 * Nat.clog 2 n * 4338 := by
  simp [permutationLimit, limit, roundLimit_eq]
  omega

/-- Merge banks use linear space. Packing also uses linear space when key
evaluation uses a constant number of registers. -/
theorem permutationLimit_space (n M keyTime keySpace : ℕ) {extra : ℕ}
    (tags : padded n * (keySpace + 3) ≤ extra)
    (banks : 56 * bankSize (Nat.clog 2 n) ≤ extra) :
    (permutationLimit n M keyTime keySpace).liveWords ≤ M + extra := by
  simp [permutationLimit, limit, roundLimit_eq, max_le_iff, tags, banks]

private theorem pack_eval {memory : Memory M w} {key : Fin n → ℕ} {keyCode : Fin n → Expr}
    {maxKey keyTime keySpace : ℕ} (scale : Fits w (padded n))
    (width : maxKey * padded n + padded n ≤ 2 ^ w)
    (bounded : ∀ j, key j ≤ maxKey)
    (read : ∀ j, Evaluates memory (keyCode j) (key j) keyTime keySpace) (i : Fin (padded n)) :
    Evaluates memory (pack keyCode maxKey i) (packedValue key maxKey i)
      (keyTime + 4) (keySpace + 2) := by
  by_cases input : i.val < n
  · let j : Fin n := ⟨i.val, input⟩
    have sumFits : Fits w (key j * padded n + i.val) :=
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (bounded j)) i.isLt).trans_le width
    have index := scale.of_le i.isLt.le
    have mul := (read j).bin (op := .mul) (.literal _ scale)
      (show Fits w (key j * padded n) by fits)
    have add := mul.bin (op := .add) (.literal _ index) sumFits
    simp only [pack, packedValue, dite_eq_left input]
    exact add.mono le_rfl (by omega)
  · have fits : Fits w (packedKey (padded n) maxKey i.val) :=
      (Nat.add_lt_add_left i.isLt _).trans_le width
    simp only [pack, packedValue, dite_eq_right input]
    exact (Evaluates.literal memory fits).mono (by omega) (by omega)

-- Packing the original index after the key implements lexicographic order.
private theorem eq_sort_of_packed {key : Fin n → ℕ} {q : Equiv.Perm (Fin n)}
    (ordered : StrictMono fun i => packedKey (padded n) (key (q i)) (q i).val) :
    q = Tuple.sort key := by
  apply Tuple.eq_sort_iff'.mpr
  intro i j lt
  have cmp : packedKey (padded n) (key (q i)) (q i).val <
      packedKey (padded n) (key (q j)) (q j).val := ordered lt
  have keys := Nat.div_le_div_right (c := padded n) cmp.le
  have fits : n ≤ padded n := Nat.le_pow_clog Nat.one_lt_two n
  rw [packedKey, packedKey, Nat.mul_add_div_of_lt _ ((q i).isLt.trans_le fits),
    Nat.mul_add_div_of_lt _ ((q j).isLt.trans_le fits)] at keys
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases keys.lt_or_eq with h | h
  · exact .inl h
  · rw [packedKey, packedKey, h] at cmp
    exact .inr ⟨h, Nat.lt_of_add_lt_add_left cmp⟩

/-- The real prefix encodes the stable sorting permutation of the original slots.
Each output gives both the key and its original slot. Real keys may equal `maxKey`. -/
theorem permutationProgram_spec (scratch : Block (permutationWords n) M)
    (memory : Memory M w) (workers : 7 * bankSize (Nat.clog 2 n) ≤ P)
    (width : M ≤ 2 ^ w) {maxKey : ℕ}
    (packWidth : maxKey * padded n + padded n ≤ 2 ^ w)
    {keyCode : Fin n → Expr} {key : Fin n → ℕ} (bounded : ∀ i, key i ≤ maxKey)
    (keyTime keySpace : ℕ)
    (read : ∀ j, Evaluates memory (keyCode j) (key j) keyTime keySpace) :
    (permutationProgram scratch keyCode maxKey : Program P).FramedSpec .crew memory
      (Set.range scratch.cell) (permutationLimit n M keyTime keySpace)
      (fun m =>
        let p := Tuple.sort key
        let fits := Nat.le_pow_clog Nat.one_lt_two n
        ∀ i, (m ((permutationOutput scratch).cell (i.castLE fits))).val =
          packedKey (padded n) (key (p i)) (p i).val) := by
  classical
  let lanes := inputLanes workers
  let layout := Layout.ofPermutationScratch scratch
  obtain ⟨packed, preRun, preFrame, preCost, encoding⟩ :=
    layout.input.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
      (pack_eval (padded_fits scratch width) packWidth bounded read) .crew
  have distinct : Function.Injective (fun i => (packed.memory (layout.input.cell i)).val) := by
    intro i j eq
    have same := congrArg (· % padded n) ((encoding i).symm.trans (eq.trans (encoding j)))
    rw [packedValue, packedValue, packedKey, packedKey, Nat.mul_add_mod_of_lt i.isLt,
      Nat.mul_add_mod_of_lt j.isLt] at same
    exact Fin.ext same
  obtain ⟨out, ran, frame, charged, ⟨p, permutation⟩, ordered⟩ :=
    layout.program_spec packed.memory workers width distinct
  have retained (i : Fin (padded n)) :
      (out.memory (layout.output.cell i)).val = packedValue key maxKey (p i) :=
    (congrArg Subtype.val (permutation i)).trans (encoding (p i))
  have sorted : Monotone fun i => packedValue key maxKey (p i) := by
    intro i j le
    change packedValue key maxKey (p i) ≤ packedValue key maxKey (p j)
    exact (retained i).symm.le.trans ((ordered.monotone le).trans (retained j).le)
  obtain ⟨q, reordered⟩ := restrict_permutation bounded sorted
  have fits : n ≤ padded n := Nat.le_pow_clog Nat.one_lt_two n
  have final (i : Fin n) :
      (out.memory ((permutationOutput scratch).cell (i.castLE fits))).val =
        packedKey (padded n) (key (q i)) (q i).val := (retained _).trans (reordered i)
  have stable : q = Tuple.sort key := by
    apply eq_sort_of_packed
    intro i j lt
    dsimp only
    rw [← final, ← final]
    exact ordered (show i.castLE fits < j.castLE fits from lt)
  subst q
  have hIn : Set.range layout.input.cell ⊆ Set.range scratch.cell :=
    Block.cells_subset_of_bounds le_rfl (Nat.add_le_add_left (show padded n ≤ permutationWords n by
      rw [permutationWords_eq]; omega) _)
  have hOut : Set.range layout.output.cell ⊆ Set.range scratch.cell :=
    Block.cells_subset_of_bounds (Nat.le_add_right _ _) (by
      change scratch.base + padded n + padded n ≤ scratch.base + permutationWords n
      have := permutationWords_eq n
      omega)
  exact ⟨_, Program.run_seq preRun ran, (preFrame.mono hIn).trans
    (frame.mono (Set.union_subset hOut Set.Subset.rfl)), Usage.thenDo_mono preCost charged, final⟩

end Cslib.PRAM.Cole
