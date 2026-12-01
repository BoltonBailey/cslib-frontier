/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Hashing
public import CslibFrontier.Computability.WordRAM.Defs
public import Mathlib.Data.Finset.Card

import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

/-!
# Binary CSP Carrier, Raw Encoding, and Williams Split-and-List Reduction

Defines a dedicated fixed-arity-2 extensional WordRAM carrier (`BinaryConstraint`, `BinaryCSP`),
its raw word-list encoding (`BinaryCSP.encode`), the three-block base-`d` split (`blockB`,
`blockN1`, `blockN2`, `blockN3`, `blockM`, `williamsWeight`), and the exact `#2-CSP` modular-zero
triangle reduction (`countZeroMod_eq_solCount`).

`BinaryCSP` is a fixed-arity-2 extensional WordRAM carrier (each constraint gives two variable
indices in `Fin n` and an explicit `Finset (Fin d × Fin d)` of permitted pairs, serialized directly
as `[n, d, m]` followed by `[fst, snd]` and `d × d` indicator tables), distinct from the
arbitrary-arity relation-alphabet `Cslib.Logic.PL.CSP` and the tree-decomposition `TreeCSPInstance`
formulations.

`countZeroMod_eq_solCount` specializes the split-and-list reduction of [Williams2005] to exact
unweighted `#2-CSP` model counting via modular-zero triangle counting modulo `4` on three `{0, 1}`
block-pair matrices of side `M = d ^ ⌈n / 3⌉` (rather than weighted `MAX-2-CSP` optimization).

## Main definitions

* `Cslib.Algorithms.WordRAM.CSP.BinaryConstraint`, `Cslib.Algorithms.WordRAM.CSP.BinaryCSP`:
  fixed-arity-2 CSP instances, satisfaction (`BinaryConstraint.Satisfies`, `BinaryCSP.IsSolution`),
  satisfiability (`BinaryCSP.IsSatisfiable`, `BinaryCSPSAT`), and exact solution count
  (`BinaryCSP.solCount`).
* `Cslib.Algorithms.WordRAM.CSP.BinaryConstraint.encode`,
  `Cslib.Algorithms.WordRAM.CSP.BinaryCSP.encode`: raw row-major word-list encodings.
* `Cslib.Algorithms.WordRAM.CSP.blockB`, `Cslib.Algorithms.WordRAM.CSP.blockM`,
  `Cslib.Algorithms.WordRAM.CSP.williamsWeight`: three-block split parameters and `{0, 1}`
  block-pair matrix weights (together with block-indexing helpers `blockN1`–`blockN3`, `blockOf`,
  `blockOff`, `blockLim`, `constraintOk` used by `WilliamsTwoCSP`).

## Main results

* `Cslib.Algorithms.WordRAM.CSP.BinaryCSP.isSatisfiable_iff_solCount_pos`: satisfiability iff
  `0 < I.solCount`.
* `Cslib.Algorithms.WordRAM.CSP.BinaryConstraint.encode_length`,
  `Cslib.Algorithms.WordRAM.CSP.BinaryCSP.encode_length`,
  `Cslib.Algorithms.WordRAM.CSP.BinaryCSP.mem_encode_lt`: length and word-value bounds for
  `BinaryCSP.encode`.
* `Cslib.Algorithms.WordRAM.CSP.countZeroMod_eq_solCount`: exact `#2-CSP` reduction to mod-`4`
  modular-zero triangle counting on the three `{0, 1}` block-pair matrices.

## References

* [R. Williams, *A New Algorithm for Optimal 2-Constraint Satisfaction and Its
  Implications*][Williams2005]
-/

public section

namespace Cslib.Algorithms.WordRAM.CSP

open Cslib.WordRAM
open Cslib.Algorithms.ExactTriangle

/-! ### Binary CSP Carrier and Raw Input Encoding -/

/-- A binary constraint on `n` variables with domain size `d`: a pair of variable indices
`(fst, snd)` and a finite set of permitted value pairs in `Fin d × Fin d`. -/
@[ext]
structure BinaryConstraint (n d : ℕ) where
  /-- First variable in the constraint scope. -/
  fst : Fin n
  /-- Second variable in the constraint scope. -/
  snd : Fin n
  /-- Permitted pairs of domain values. -/
  permitted : Finset (Fin d × Fin d)
  deriving DecidableEq

/-- A binary constraint is satisfied by `σ` iff `(σ fst, σ snd) ∈ permitted`. -/
@[expose] def BinaryConstraint.Satisfies {n d : ℕ} (c : BinaryConstraint n d)
    (σ : Fin n → Fin d) : Prop :=
  (σ c.fst, σ c.snd) ∈ c.permitted

instance BinaryConstraint.instDecidableSatisfies {n d : ℕ} (c : BinaryConstraint n d)
    (σ : Fin n → Fin d) : Decidable (c.Satisfies σ) :=
  inferInstanceAs (Decidable ((σ c.fst, σ c.snd) ∈ c.permitted))

/-- A binary CSP instance with `n` variables, domain size `d`, and `m` binary constraints. -/
@[ext]
structure BinaryCSP where
  /-- Number of variables. -/
  n : ℕ
  /-- Domain size. -/
  d : ℕ
  /-- Number of constraints. -/
  m : ℕ
  /-- Indexed family of binary constraints. -/
  constraints : Fin m → BinaryConstraint n d

/-- An assignment `σ : Fin I.n → Fin I.d` is a solution iff it satisfies every constraint. -/
@[expose] def BinaryCSP.IsSolution (I : BinaryCSP) (σ : Fin I.n → Fin I.d) : Prop :=
  ∀ i : Fin I.m, (I.constraints i).Satisfies σ

instance BinaryCSP.instDecidableIsSolution (I : BinaryCSP) (σ : Fin I.n → Fin I.d) :
    Decidable (I.IsSolution σ) :=
  inferInstanceAs (Decidable (∀ i : Fin I.m, (I.constraints i).Satisfies σ))

/-- A binary CSP instance is satisfiable iff it admits a solution. -/
@[expose] def BinaryCSP.IsSatisfiable (I : BinaryCSP) : Prop :=
  ∃ σ : Fin I.n → Fin I.d, I.IsSolution σ

/-- The exact number of satisfying assignments of `I`. -/
@[expose] def BinaryCSP.solCount (I : BinaryCSP) : ℕ :=
  (Finset.univ.filter fun σ : Fin I.n → Fin I.d => I.IsSolution σ).card

/-- `I` is satisfiable iff `I.solCount > 0`. -/
theorem BinaryCSP.isSatisfiable_iff_solCount_pos (I : BinaryCSP) :
    I.IsSatisfiable ↔ 0 < I.solCount := by
  simp only [IsSatisfiable, solCount, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The binary CSP satisfiability decision language. -/
@[expose] def BinaryCSPSAT : Set BinaryCSP :=
  { I | I.IsSatisfiable }

/-- Raw row-major word encoding of a single binary constraint: `[fst, snd]` followed by the
`d × d` 0/1 indicator table of `permitted`. -/
@[expose] def BinaryConstraint.encode {n d : ℕ} (c : BinaryConstraint n d) : List ℕ :=
  [c.fst.val, c.snd.val] ++
    (List.finRange d).flatMap fun u =>
      (List.finRange d).map fun v => if (u, v) ∈ c.permitted then 1 else 0

/-- Raw word-list encoding of a binary CSP instance: `[n, d, m]` followed by the concatenation
of the `m` constraint encodings. -/
@[expose] def BinaryCSP.encode (I : BinaryCSP) : List ℕ :=
  [I.n, I.d, I.m] ++ (List.finRange I.m).flatMap fun i => (I.constraints i).encode

theorem BinaryConstraint.encode_length {n d : ℕ} (c : BinaryConstraint n d) :
    c.encode.length = 2 + d * d := by
  unfold BinaryConstraint.encode
  rw [List.length_append, List.length_flatMap_of_forall_length_eq (k := d) (fun _ _ => by simp)]
  simp

theorem BinaryCSP.encode_length (I : BinaryCSP) :
    I.encode.length = 3 + I.m * (2 + I.d * I.d) := by
  unfold BinaryCSP.encode
  rw [List.length_append,
    List.length_flatMap_of_forall_length_eq (k := 2 + I.d * I.d)
      (fun _ _ => BinaryConstraint.encode_length _)]
  simp

theorem BinaryCSP.encode_mem_n {r : ℕ} (I : BinaryCSP) :
    (Data.init I.encode : Data r).mem 1 = I.n := by
  simp [BinaryCSP.encode]

theorem BinaryCSP.encode_mem_d {r : ℕ} (I : BinaryCSP) :
    (Data.init I.encode : Data r).mem 2 = I.d := by
  simp [BinaryCSP.encode]

theorem BinaryCSP.encode_mem_m {r : ℕ} (I : BinaryCSP) :
    (Data.init I.encode : Data r).mem 3 = I.m := by
  simp [BinaryCSP.encode]

theorem BinaryCSP.encode_mem_fst {r : ℕ} (I : BinaryCSP) (i : Fin I.m) :
    (Data.init I.encode : Data r).mem (4 + i.val * (2 + I.d * I.d)) =
      (I.constraints i).fst.val := by
  rw [show 4 + i.val * (2 + I.d * I.d) = (3 + (i.val * (2 + I.d * I.d) + 0)) + 1 by omega,
    Data.init_mem_succ, BinaryCSP.encode, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_flatMap_mul_add _ _ (2 + I.d * I.d)
    (fun _ _ => BinaryConstraint.encode_length _) (by simp [i.isLt]) (by omega)]
  simp [BinaryConstraint.encode]

theorem BinaryCSP.encode_mem_snd {r : ℕ} (I : BinaryCSP) (i : Fin I.m) :
    (Data.init I.encode : Data r).mem (4 + i.val * (2 + I.d * I.d) + 1) =
      (I.constraints i).snd.val := by
  rw [show 4 + i.val * (2 + I.d * I.d) + 1 = (3 + (i.val * (2 + I.d * I.d) + 1)) + 1 by omega,
    Data.init_mem_succ, BinaryCSP.encode, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_flatMap_mul_add _ _ (2 + I.d * I.d)
    (fun _ _ => BinaryConstraint.encode_length _) (by simp [i.isLt]) (by omega)]
  simp [BinaryConstraint.encode]

theorem BinaryCSP.encode_mem_perm {r : ℕ} (I : BinaryCSP) (i : Fin I.m)
    (u v : Fin I.d) :
    (Data.init I.encode : Data r).mem
        (4 + i.val * (2 + I.d * I.d) + (u.val * I.d + v.val + 2)) =
      if (u, v) ∈ (I.constraints i).permitted then 1 else 0 := by
  have hlt : u.val * I.d + v.val + 2 < 2 + I.d * I.d := by
    have := List.mul_add_lt_sq u.isLt v.isLt; omega
  rw [show 4 + i.val * (2 + I.d * I.d) + (u.val * I.d + v.val + 2) =
      (3 + (i.val * (2 + I.d * I.d) + (u.val * I.d + v.val + 2))) + 1 by omega,
    Data.init_mem_succ, BinaryCSP.encode, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_flatMap_mul_add _ _ (2 + I.d * I.d)
    (fun _ _ => BinaryConstraint.encode_length _) (by simp [i.isLt]) hlt]
  simp only [List.getElem_finRange, BinaryConstraint.encode]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    show u.val * I.d + v.val + 2 - 2 = u.val * I.d + v.val by omega]
  rw [List.getElem?_flatMap_mul_add _ _ I.d (fun _ _ => by simp) (by simp [u.isLt]) v.isLt]
  simp [v.isLt]

/-- Every word in `I.encode` is bounded by `I.n + I.d + I.m + 1`. -/
theorem BinaryCSP.mem_encode_lt (I : BinaryCSP) {v : ℕ} (hv : v ∈ I.encode) :
    v < I.n + I.d + I.m + 2 := by
  unfold BinaryCSP.encode at hv
  rcases List.mem_append.mp hv with hv | hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hv
    unfold BinaryConstraint.encode at hi
    rcases List.mem_append.mp hi with hi | hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have := (I.constraints i).fst.isLt; omega
      · have := (I.constraints i).snd.isLt; omega
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hi
      obtain ⟨v', _, hv'⟩ := List.mem_map.mp hu
      subst hv'
      split_ifs <;> omega

/-! ### Three-Block Split, Base-`d` Encoding, and Exact `#2-CSP` Reduction -/

/-- Block length `b = ⌈n / 3⌉ = (n + 2) / 3`. -/
@[expose] def blockB (n : ℕ) : ℕ := (n + 2) / 3

/-- Size of block 0: `min n b`. -/
@[expose] def blockN1 (n : ℕ) : ℕ := min n (blockB n)

/-- Size of block 1: `min (n - n₁) b`. -/
@[expose] def blockN2 (n : ℕ) : ℕ := min (n - blockN1 n) (blockB n)

/-- Size of block 2: `n - (n₁ + n₂)`. -/
@[expose] def blockN3 (n : ℕ) : ℕ := n - (blockN1 n + blockN2 n)

/-- Matrix side length `M = d ^ b`. -/
@[expose] def blockM (n d : ℕ) : ℕ := d ^ blockB n

/-- Block index (`0`, `1`, or `2`) of variable `x < n`. -/
@[expose] def blockOf (n x : ℕ) : ℕ :=
  if x < blockN1 n then 0 else if x < blockN1 n + blockN2 n then 1 else 2

/-- Starting variable index of block `k ∈ {0, 1, 2}`. -/
@[expose] def blockOff (n k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then blockN1 n else blockN1 n + blockN2 n

/-- Number of valid base-`d` indices in block `k ∈ {0, 1, 2}`. -/
@[expose] def blockLim (n d k : ℕ) : ℕ :=
  if k = 0 then d ^ blockN1 n else if k = 1 then d ^ blockN2 n else d ^ blockN3 n

theorem block_sum (n : ℕ) : blockN1 n + blockN2 n + blockN3 n = n := by
  unfold blockN3 blockN2 blockN1 blockB; omega

theorem blockN1_le (n : ℕ) : blockN1 n ≤ blockB n := by
  unfold blockN1; omega

theorem blockN2_le (n : ℕ) : blockN2 n ≤ blockB n := by
  unfold blockN2; omega

theorem blockN3_le (n : ℕ) : blockN3 n ≤ blockB n := by
  unfold blockN3 blockN2 blockN1 blockB; omega

/-- Equivalence partitioning `Fin n` into the three contiguous variable blocks. -/
private def finSplitThreeEquiv (n : ℕ) :
    Fin n ≃ (Fin (blockN1 n) ⊕ Fin (blockN2 n)) ⊕ Fin (blockN3 n) :=
  (finCongr (block_sum n).symm).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))

/-- Equivalence encoding a full assignment `Fin n → Fin d` as three little-endian base-`d` block
indices via Mathlib's `finFunctionFinEquiv`. -/
private def blockTripleEquiv (n d : ℕ) :
    (Fin n → Fin d) ≃ Fin (d ^ blockN1 n) × Fin (d ^ blockN2 n) × Fin (d ^ blockN3 n) :=
  (((finSplitThreeEquiv n).arrowCongr (Equiv.refl (Fin d))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (((Equiv.sumArrowEquivProdArrow _ _ _).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans
        (finFunctionFinEquiv.prodCongr
          (finFunctionFinEquiv.prodCongr finFunctionFinEquiv))))

private theorem blockTripleEquiv_symm_apply_val {n d : ℕ}
    (a : Fin (d ^ blockN1 n)) (b' : Fin (d ^ blockN2 n)) (c : Fin (d ^ blockN3 n))
    (x : Fin n) :
    ((blockTripleEquiv n d).symm (a, b', c) x).val =
      if x.val < blockN1 n then (a.val / d ^ x.val) % d
      else if x.val < blockN1 n + blockN2 n then (b'.val / d ^ (x.val - blockN1 n)) % d
      else (c.val / d ^ (x.val - (blockN1 n + blockN2 n))) % d := by
  change (Sum.elim (Sum.elim (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b'))
    (finFunctionFinEquiv.symm c) (finSplitThreeEquiv n x)).val = _
  unfold finSplitThreeEquiv
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, finCongr_apply]
  by_cases h1 : x.val < blockN1 n
  · have hcast : Fin.cast (block_sum n).symm x =
        Fin.castAdd (blockN3 n) (Fin.castAdd (blockN2 n) ⟨x.val, h1⟩) := by
      apply Fin.ext; rfl
    rw [hcast, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl,
      finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Sum.elim_inl,
      finFunctionFinEquiv_symm_apply_val]
    simp only [h1, ↓reduceIte]
  · by_cases h2 : x.val < blockN1 n + blockN2 n
    · have hsub : x.val - blockN1 n < blockN2 n := by omega
      have hcast : Fin.cast (block_sum n).symm x =
          Fin.castAdd (blockN3 n) (Fin.natAdd (blockN1 n) ⟨x.val - blockN1 n, hsub⟩) := by
        apply Fin.ext; simp; omega
      rw [hcast, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr,
        finFunctionFinEquiv_symm_apply_val]
      simp only [h1, h2, ↓reduceIte]
    · have hsub : x.val - (blockN1 n + blockN2 n) < blockN3 n := by
        have := block_sum n; omega
      have hcast : Fin.cast (block_sum n).symm x =
          Fin.natAdd (blockN1 n + blockN2 n) ⟨x.val - (blockN1 n + blockN2 n), hsub⟩ := by
        apply Fin.ext; simp; omega
      rw [hcast, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, Equiv.refl_apply, Sum.elim_inr,
        finFunctionFinEquiv_symm_apply_val]
      simp only [h1, h2, ↓reduceIte]

/-- Whether a single constraint `c` is checked and satisfied by block pair `(rowBlock, colBlock)`
at indices `(rIdx, cIdx)`. -/
@[expose] def constraintOk (n d rowBlock colBlock rIdx cIdx : ℕ)
    (c : BinaryConstraint n d) : Prop :=
  let bx := blockOf n c.fst.val
  let by_ := blockOf n c.snd.val
  (bx = rowBlock ∨ bx = colBlock) → (by_ = rowBlock ∨ by_ = colBlock) →
    let vx := ((if bx = rowBlock then rIdx else cIdx) /
      d ^ (c.fst.val - if bx = rowBlock then blockOff n rowBlock else blockOff n colBlock)) % d
    let vy := ((if by_ = rowBlock then rIdx else cIdx) /
      d ^ (c.snd.val - if by_ = rowBlock then blockOff n rowBlock else blockOff n colBlock)) % d
    ∃ (hx : vx < d) (hy : vy < d), (⟨vx, hx⟩, ⟨vy, hy⟩) ∈ c.permitted

instance instDecidableConstraintOk (n d rowBlock colBlock rIdx cIdx : ℕ)
    (c : BinaryConstraint n d) :
    Decidable (constraintOk n d rowBlock colBlock rIdx cIdx c) :=
  let bx := blockOf n c.fst.val
  let by_ := blockOf n c.snd.val
  if h1 : bx = rowBlock ∨ bx = colBlock then
    if h2 : by_ = rowBlock ∨ by_ = colBlock then
      let vx := ((if bx = rowBlock then rIdx else cIdx) /
        d ^ (c.fst.val - if bx = rowBlock then blockOff n rowBlock else blockOff n colBlock)) % d
      let vy := ((if by_ = rowBlock then rIdx else cIdx) /
        d ^ (c.snd.val - if by_ = rowBlock then blockOff n rowBlock else blockOff n colBlock)) % d
      if hx : vx < d then
        if hy : vy < d then
          if hm : (⟨vx, hx⟩, ⟨vy, hy⟩) ∈ c.permitted then
            isTrue (fun _ _ => ⟨hx, hy, hm⟩)
          else isFalse (fun h => let ⟨_, _, hm'⟩ := h h1 h2; hm hm')
        else isFalse (fun h => let ⟨_, hy', _⟩ := h h1 h2; hy hy')
      else isFalse (fun h => let ⟨hx', _, _⟩ := h h1 h2; hx hx')
    else isTrue (fun _ h => absurd h h2)
  else isTrue (fun h _ => absurd h h1)

/-- Canonical `{0, 1}` weight for matrix cell `(rIdx, cIdx)` of block pair `(rowBlock, colBlock)`:
`0` iff `rIdx, cIdx` are within their block ranges and satisfy every constraint whose endpoints lie
in `{rowBlock, colBlock}`; `1` otherwise. -/
@[expose] def williamsWeight (I : BinaryCSP) (rowBlock colBlock rIdx cIdx : ℕ) : ℤ :=
  if rIdx < blockLim I.n I.d rowBlock ∧ cIdx < blockLim I.n I.d colBlock ∧
      ∀ i : Fin I.m, constraintOk I.n I.d rowBlock colBlock rIdx cIdx (I.constraints i)
  then 0 else 1

theorem williamsWeight_abs_le_one (I : BinaryCSP) (rb cb r c : ℕ) :
    (williamsWeight I rb cb r c).natAbs ≤ 1 := by
  unfold williamsWeight; split_ifs <;> decide

private theorem blockTripleEquiv_symm_eval {n d : ℕ}
    (a : Fin (d ^ blockN1 n)) (b' : Fin (d ^ blockN2 n)) (c : Fin (d ^ blockN3 n))
    (x : Fin n) (rowBlock colBlock rIdx cIdx : ℕ) (hne : rowBlock ≠ colBlock)
    (hr : rIdx = if rowBlock = 0 then a.val else if rowBlock = 1 then b'.val else c.val)
    (hc : cIdx = if colBlock = 0 then a.val else if colBlock = 1 then b'.val else c.val)
    (hx : blockOf n x.val = rowBlock ∨ blockOf n x.val = colBlock) :
    ((blockTripleEquiv n d).symm (a, b', c) x).val =
      ((if blockOf n x.val = rowBlock then rIdx else cIdx) /
        d ^ (x.val - if blockOf n x.val = rowBlock then blockOff n rowBlock
          else blockOff n colBlock)) % d := by
  subst hr; subst hc
  rw [blockTripleEquiv_symm_apply_val]
  have hcase (k : ℕ) (hbo : blockOf n x.val = k) :
      ((if blockOf n x.val = rowBlock then
          if rowBlock = 0 then a.val else if rowBlock = 1 then b'.val else c.val
        else if colBlock = 0 then a.val else if colBlock = 1 then b'.val else c.val) /
        d ^ (x.val - if blockOf n x.val = rowBlock then blockOff n rowBlock
          else blockOff n colBlock)) % d =
      ((if k = 0 then a.val else if k = 1 then b'.val else c.val) /
        d ^ (x.val - blockOff n k)) % d := by
    rw [hbo] at hx ⊢
    rcases hx with h0 | h0
    · rw [← h0]; simp
    · have hne' : k ≠ rowBlock := fun hk => hne (hk.symm.trans h0)
      simp [hne', ← h0]
  by_cases h1 : x.val < blockN1 n
  · rw [hcase 0 (by simp [blockOf, h1])]; simp [h1, blockOff]
  · by_cases h2 : x.val < blockN1 n + blockN2 n
    · rw [hcase 1 (by simp [blockOf, h1, h2])]; simp [h1, h2, blockOff]
    · rw [hcase 2 (by simp [blockOf, h1, h2])]; simp [h1, h2, blockOff]

/-- Exact `#2-CSP` split-and-list reduction (specialization of [Williams2005] to unweighted model
counting via mod-`4` triangle counting): for any binary CSP `I` with `0 < I.d`, counting
modular-zero triangles modulo `4` on the three `{0, 1}` block-pair matrices equals `I.solCount`. -/
theorem countZeroMod_eq_solCount (I : BinaryCSP) (hd : 0 < I.d) :
    countZeroMod
      (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 1 α.val β.val)
      (fun α β : Fin (blockM I.n I.d) => williamsWeight I 1 2 α.val β.val)
      (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 2 α.val β.val) 4 =
      I.solCount := by
  classical
  have hzero_iff (t : Triangle (blockM I.n I.d)) :
      (weightSum
        (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 1 α.val β.val)
        (fun α β : Fin (blockM I.n I.d) => williamsWeight I 1 2 α.val β.val)
        (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 2 α.val β.val)
        t.a t.b t.c ≡ 0 [ZMOD (4 : ℤ)]) ↔
        ∃ (ha : t.a.val < I.d ^ blockN1 I.n) (hb : t.b.val < I.d ^ blockN2 I.n)
          (hc : t.c.val < I.d ^ blockN3 I.n),
          I.IsSolution ((blockTripleEquiv I.n I.d).symm (⟨t.a.val, ha⟩, ⟨t.b.val, hb⟩,
            ⟨t.c.val, hc⟩)) := by
    have hw : ∀ rb cb r c, williamsWeight I rb cb r c = 0 ∨ williamsWeight I rb cb r c = 1 := by
      intro rb cb r c; unfold williamsWeight; split_ifs <;> simp
    have hsum_mod : (weightSum
        (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 1 α.val β.val)
        (fun α β : Fin (blockM I.n I.d) => williamsWeight I 1 2 α.val β.val)
        (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 2 α.val β.val)
        t.a t.b t.c ≡ 0 [ZMOD (4 : ℤ)]) ↔
        williamsWeight I 0 1 t.a.val t.b.val = 0 ∧
        williamsWeight I 1 2 t.b.val t.c.val = 0 ∧
        williamsWeight I 0 2 t.a.val t.c.val = 0 := by
      rcases hw 0 1 t.a.val t.b.val with h1 | h1 <;>
      rcases hw 1 2 t.b.val t.c.val with h2 | h2 <;>
      rcases hw 0 2 t.a.val t.c.val with h3 | h3 <;>
      simp [weightSum, h1, h2, h3, Int.ModEq]
    rw [hsum_mod]
    simp only [williamsWeight, blockLim, ite_eq_left_iff, one_ne_zero, imp_false, not_not,
      Nat.reduceEqDiff, ↓reduceIte]
    constructor
    · rintro ⟨⟨ha, hb, hAB⟩, ⟨_, hc, hBC⟩, ⟨_, _, hAC⟩⟩
      let a' : Fin (I.d ^ blockN1 I.n) := ⟨t.a.val, ha⟩
      let b' : Fin (I.d ^ blockN2 I.n) := ⟨t.b.val, hb⟩
      let c' : Fin (I.d ^ blockN3 I.n) := ⟨t.c.val, hc⟩
      refine ⟨ha, hb, hc, fun i => ?_⟩
      have hsat_of (rb cb rIdx cIdx : ℕ) (hne : rb ≠ cb)
          (hr : rIdx = if rb = 0 then a'.val else if rb = 1 then b'.val else c'.val)
          (hc' : cIdx = if cb = 0 then a'.val else if cb = 1 then b'.val else c'.val)
          (hco : constraintOk I.n I.d rb cb rIdx cIdx (I.constraints i))
          (hbx : blockOf I.n (I.constraints i).fst.val = rb ∨
            blockOf I.n (I.constraints i).fst.val = cb)
          (hby : blockOf I.n (I.constraints i).snd.val = rb ∨
            blockOf I.n (I.constraints i).snd.val = cb) :
          (I.constraints i).Satisfies ((blockTripleEquiv I.n I.d).symm (a', b', c')) := by
        obtain ⟨_, _, hm⟩ := hco hbx hby
        change (((blockTripleEquiv I.n I.d).symm (a', b', c') (I.constraints i).fst),
                ((blockTripleEquiv I.n I.d).symm (a', b', c') (I.constraints i).snd)) ∈
          (I.constraints i).permitted
        convert hm using 2 <;> apply Fin.ext
        · exact blockTripleEquiv_symm_eval a' b' c' _ rb cb rIdx cIdx hne hr hc' hbx
        · exact blockTripleEquiv_symm_eval a' b' c' _ rb cb rIdx cIdx hne hr hc' hby
      have hblk (x : Fin I.n) :
          blockOf I.n x.val = 0 ∨ blockOf I.n x.val = 1 ∨ blockOf I.n x.val = 2 := by
        unfold blockOf; split_ifs <;> simp
      have hpair_blk : ∀ u v : ℕ, (u = 0 ∨ u = 1 ∨ u = 2) → (v = 0 ∨ v = 1 ∨ v = 2) →
          ((u = 0 ∨ u = 1) ∧ (v = 0 ∨ v = 1)) ∨
          ((u = 1 ∨ u = 2) ∧ (v = 1 ∨ v = 2)) ∨
          ((u = 0 ∨ u = 2) ∧ (v = 0 ∨ v = 2)) := by omega
      rcases hpair_blk _ _ (hblk (I.constraints i).fst) (hblk (I.constraints i).snd) with
        ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hsat_of 0 1 a'.val b'.val (by omega) rfl rfl (hAB i) hx hy
      · exact hsat_of 1 2 b'.val c'.val (by omega) rfl rfl (hBC i) hx hy
      · exact hsat_of 0 2 a'.val c'.val (by omega) rfl rfl (hAC i) hx hy
    · rintro ⟨ha, hb, hc, hsol⟩
      let a' : Fin (I.d ^ blockN1 I.n) := ⟨t.a.val, ha⟩
      let b' : Fin (I.d ^ blockN2 I.n) := ⟨t.b.val, hb⟩
      let c' : Fin (I.d ^ blockN3 I.n) := ⟨t.c.val, hc⟩
      have hpair : ∀ (rb cb rIdx cIdx : ℕ), rb ≠ cb →
          rIdx = (if rb = 0 then a'.val else if rb = 1 then b'.val else c'.val) →
          cIdx = (if cb = 0 then a'.val else if cb = 1 then b'.val else c'.val) →
          ∀ i : Fin I.m, constraintOk I.n I.d rb cb rIdx cIdx (I.constraints i) := by
        intro rb cb rIdx cIdx hne hr hc' i hx hy
        refine ⟨Nat.mod_lt _ hd, Nat.mod_lt _ hd, ?_⟩
        have h1 := blockTripleEquiv_symm_eval a' b' c' (I.constraints i).fst
          rb cb rIdx cIdx hne hr hc' hx
        have h2 := blockTripleEquiv_symm_eval a' b' c' (I.constraints i).snd
          rb cb rIdx cIdx hne hr hc' hy
        have h1' : (⟨_, Nat.mod_lt _ hd⟩ : Fin I.d) =
            (blockTripleEquiv I.n I.d).symm (a', b', c') (I.constraints i).fst := Fin.ext h1.symm
        have h2' : (⟨_, Nat.mod_lt _ hd⟩ : Fin I.d) =
            (blockTripleEquiv I.n I.d).symm (a', b', c') (I.constraints i).snd := Fin.ext h2.symm
        rw [h1', h2']
        exact hsol i
      exact ⟨⟨ha, hb, hpair 0 1 a'.val b'.val (by omega) rfl rfl⟩,
             ⟨hb, hc, hpair 1 2 b'.val c'.val (by omega) rfl rfl⟩,
             ⟨ha, hc, hpair 0 2 a'.val c'.val (by omega) rfl rfl⟩⟩
  unfold countZeroMod BinaryCSP.solCount
  have hcard_triples :
      (Finset.univ.filter fun t : Triangle (blockM I.n I.d) =>
        weightSum
          (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 1 α.val β.val)
          (fun α β : Fin (blockM I.n I.d) => williamsWeight I 1 2 α.val β.val)
          (fun α β : Fin (blockM I.n I.d) => williamsWeight I 0 2 α.val β.val)
          t.a t.b t.c ≡ 0 [ZMOD ((4 : ℕ) : ℤ)]).card =
      (Finset.univ.filter fun p :
        Fin (I.d ^ blockN1 I.n) × Fin (I.d ^ blockN2 I.n) × Fin (I.d ^ blockN3 I.n) =>
          I.IsSolution ((blockTripleEquiv I.n I.d).symm p)).card := by
    symm
    refine Finset.card_nbij
      (fun p => ⟨Fin.castLE (Nat.pow_le_pow_right hd (blockN1_le I.n)) p.1,
                 Fin.castLE (Nat.pow_le_pow_right hd (blockN2_le I.n)) p.2.1,
                 Fin.castLE (Nat.pow_le_pow_right hd (blockN3_le I.n)) p.2.2⟩) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (hzero_iff _).mpr ⟨p.1.isLt, p.2.1.isLt, p.2.2.isLt, hp.2⟩⟩
    · intro p₁ _ p₂ _ h
      have ha := congrArg (fun t : Triangle (blockM I.n I.d) => t.a.val) h
      have hb := congrArg (fun t : Triangle (blockM I.n I.d) => t.b.val) h
      have hc := congrArg (fun t : Triangle (blockM I.n I.d) => t.c.val) h
      exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc))
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      obtain ⟨ha, hb, hc, hsol⟩ := (hzero_iff t).mp ht.2
      refine ⟨(⟨t.a.val, ha⟩, ⟨t.b.val, hb⟩, ⟨t.c.val, hc⟩), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hsol⟩
      · cases t; rfl
  refine hcard_triples.trans ?_
  refine Finset.card_equiv (blockTripleEquiv I.n I.d).symm ?_
  intro p
  simp

end Cslib.Algorithms.WordRAM.CSP
