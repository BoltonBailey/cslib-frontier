/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.DeBruijnUniversalCyclesAndMartinFord.Basic

import Mathlib.Tactic.Ring

/-!
# Internal Arc, Word, and Arithmetic Helpers for `DeBruijnUniversalCyclesAndMartinFord`

Shared internal Layer-A helpers for de Bruijn arc construction (`deBruijnAppendArc`,
`deBruijnPrependArc`), big-endian word-coordinate projections (`wordOf_tail`, `wordOf_head`,
`deBruijn_word_appendArc`, `deBruijn_word_prependArc`), degree equalities (`deBruijn_outDeg_eq`,
`deBruijn_inDeg_eq`), and power arithmetic (`deBruijn_n_le_pow`). Imported
privately by `Arborescence`, `UniversalCycles`, and `MartinFord` and never re-exported by the
public barrel.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.DeBruijnUniversalCycles.Internal

/-- Elementary exponential lower bound `n ≤ k ^ (n - 1)` for `2 ≤ k`. -/
theorem deBruijn_n_le_pow (k n : ℕ) (hk : 2 ≤ k) : n ≤ k ^ (n - 1) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m => exact Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left hk m)

/-- Coordinate projection of `(deBruijnDigraph k n).tail e` under `finWordBaseEquiv.symm`. -/
theorem wordOf_tail (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (e : Fin (k ^ n)) (j : Fin (n - 1)) :
    (finWordBaseEquiv k (n - 1) hk).symm ((deBruijnDigraph k n hk hn).tail e) j =
      (finWordBaseEquiv k n hk).symm e
        ⟨j.val, Nat.lt_of_lt_of_le j.is_lt (Nat.sub_le n 1)⟩ := by
  simp only [deBruijnDigraph, Equiv.symm_apply_apply]

/-- Coordinate projection of `(deBruijnDigraph k n).head e` under `finWordBaseEquiv.symm`. -/
theorem wordOf_head (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (e : Fin (k ^ n)) (j : Fin (n - 1)) :
    (finWordBaseEquiv k (n - 1) hk).symm ((deBruijnDigraph k n hk hn).head e) j =
      (finWordBaseEquiv k n hk).symm e
        ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.is_lt 1)
          (Nat.sub_add_cancel hn).le⟩ := by
  simp only [deBruijnDigraph, Equiv.symm_apply_apply]

/-- Outgoing arc obtained by appending letter `c` to the length-`(n - 1)` vertex word `v`. -/
@[expose] def deBruijnAppendArc (k n : ℕ) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) (c : Fin k) : Fin (k ^ n) :=
  ⟨v.val * k + c.val, by
    calc
      v.val * k + c.val < v.val * k + k := Nat.add_lt_add_left c.is_lt _
      _ = (v.val + 1) * k := by ring
      _ ≤ k ^ (n - 1) * k := Nat.mul_le_mul_right k v.is_lt
      _ = k ^ n := pow_sub_one_mul (Nat.ne_of_gt hn) k⟩

/-- Incoming arc obtained by prepending letter `c` to the length-`(n - 1)` vertex word `v`. -/
@[expose] def deBruijnPrependArc (k n : ℕ) (hn : 1 ≤ n)
    (c : Fin k) (v : Fin (k ^ (n - 1))) : Fin (k ^ n) :=
  ⟨c.val * k ^ (n - 1) + v.val, by
    calc
      c.val * k ^ (n - 1) + v.val < c.val * k ^ (n - 1) + k ^ (n - 1) :=
        Nat.add_lt_add_left v.is_lt _
      _ = (c.val + 1) * k ^ (n - 1) := by ring
      _ ≤ k * k ^ (n - 1) := Nat.mul_le_mul_right _ c.is_lt
      _ = k ^ n := mul_pow_sub_one (Nat.ne_of_gt hn) k⟩

/-- Big-endian word coordinates of `deBruijnAppendArc k n hn v c`. -/
theorem deBruijn_word_appendArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) (c : Fin k) (j : Fin n) :
    (finWordBaseEquiv k n hk).symm (deBruijnAppendArc k n hn v c) j =
      if hj : j.val < n - 1 then
        (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val, hj⟩
      else c := by
  apply Fin.ext
  simp only [finWordBaseEquiv, Equiv.coe_fn_symm_mk, deBruijnAppendArc]
  split_ifs with hj
  · rw [show n - 1 - j.val = (n - 1 - 1 - j.val) + 1 by omega, pow_succ',
      ← Nat.div_div_eq_div_mul, mul_comm v.val k, Nat.mul_add_div hk,
      Nat.div_eq_of_lt c.is_lt, add_zero]
  · have h0 : n - 1 - j.val = 0 := by omega
    rw [h0, pow_zero, Nat.div_one, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.is_lt]

/-- Big-endian word coordinates of `deBruijnPrependArc k n hn c v`. -/
theorem deBruijn_word_prependArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (c : Fin k) (v : Fin (k ^ (n - 1))) (j : Fin n) :
    (finWordBaseEquiv k n hk).symm (deBruijnPrependArc k n hn c v) j =
      if hj : j.val = 0 then c
      else (finWordBaseEquiv k (n - 1) hk).symm v ⟨j.val - 1, by omega⟩ := by
  apply Fin.ext
  simp only [finWordBaseEquiv, Equiv.coe_fn_symm_mk, deBruijnPrependArc]
  split_ifs with hj
  · rw [hj, Nat.sub_zero, mul_comm c.val _, Nat.mul_add_div (Nat.pow_pos hk),
      Nat.div_eq_of_lt v.is_lt, add_zero, Nat.mod_eq_of_lt c.is_lt]
  · have hsplit : k ^ (n - 1) = k ^ (n - 1 - j.val) * k ^ j.val := by
      rw [← pow_add, show n - 1 - j.val + j.val = n - 1 by omega]
    have hnum : c.val * k ^ (n - 1) + v.val = k ^ (n - 1 - j.val) * (c.val * k ^ j.val) + v.val :=
      congrArg (· + v.val) (by
        rw [hsplit]
        ring)
    rw [hnum, Nat.mul_add_div (Nat.pow_pos hk), ← pow_sub_one_mul hj k, ← mul_assoc,
      Nat.mul_add_mod_self_right, show n - 1 - j.val = n - 1 - 1 - (j.val - 1) by omega]

/-- The tail of `deBruijnAppendArc k n hn v c` is `v`. -/
theorem deBruijn_tail_appendArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) (c : Fin k) :
    (deBruijnDigraph k n hk hn).tail (deBruijnAppendArc k n hn v c) = v := by
  apply (finWordBaseEquiv k (n - 1) hk).symm.injective
  funext j
  rw [wordOf_tail, deBruijn_word_appendArc]
  simp only [j.is_lt, ↓reduceDIte]

/-- The head of `deBruijnPrependArc k n hn c v` is `v`. -/
theorem deBruijn_head_prependArc (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (c : Fin k) (v : Fin (k ^ (n - 1))) :
    (deBruijnDigraph k n hk hn).head (deBruijnPrependArc k n hn c v) = v := by
  apply (finWordBaseEquiv k (n - 1) hk).symm.injective
  funext j
  rw [wordOf_head, deBruijn_word_prependArc]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]

/-- Every arc `e` is reconstructed from its tail and last letter via `deBruijnAppendArc`. -/
theorem deBruijn_appendArc_eq_of_tail (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (e : Fin (k ^ n)) :
    deBruijnAppendArc k n hn ((deBruijnDigraph k n hk hn).tail e)
      ((finWordBaseEquiv k n hk).symm e ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) = e := by
  apply (finWordBaseEquiv k n hk).symm.injective
  funext j
  rw [deBruijn_word_appendArc]
  split_ifs with hj
  · rw [wordOf_tail]
  · exact congrArg ((finWordBaseEquiv k n hk).symm e) (Fin.ext (by dsimp only; omega))

private theorem deBruijn_prependArc_eq_of_head (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (e : Fin (k ^ n)) :
    deBruijnPrependArc k n hn ((finWordBaseEquiv k n hk).symm e ⟨0, hn⟩)
      ((deBruijnDigraph k n hk hn).head e) = e := by
  apply (finWordBaseEquiv k n hk).symm.injective
  funext j
  rw [deBruijn_word_prependArc]
  split_ifs with hj
  · exact congrArg ((finWordBaseEquiv k n hk).symm e) (Fin.ext hj.symm)
  · rw [wordOf_head]
    exact congrArg ((finWordBaseEquiv k n hk).symm e) (Fin.ext (by dsimp only; omega))

/-- Every vertex of `deBruijnDigraph k n` has out-degree `k`. -/
theorem deBruijn_outDeg_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    wordOutDeg (deBruijnDigraph k n hk hn) v = k := by
  unfold wordOutDeg
  have hset :
      ((Finset.univ : Finset (Fin (k ^ n))).filter
        fun e => (deBruijnDigraph k n hk hn).tail e = v) =
      (Finset.univ : Finset (Fin k)).image (deBruijnAppendArc k n hn v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ht => ⟨_, ht ▸ deBruijn_appendArc_eq_of_tail k n hk hn e⟩, ?_⟩
    rintro ⟨c, rfl⟩
    exact deBruijn_tail_appendArc k n hk hn v c
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    have hv := congrArg Fin.val h
    simp only [deBruijnAppendArc] at hv
    exact Fin.ext (by omega)

/-- Every vertex of `deBruijnDigraph k n` has in-degree `k`. -/
theorem deBruijn_inDeg_eq (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (v : Fin (k ^ (n - 1))) :
    wordInDeg (deBruijnDigraph k n hk hn) v = k := by
  unfold wordInDeg
  have hset :
      ((Finset.univ : Finset (Fin (k ^ n))).filter
        fun e => (deBruijnDigraph k n hk hn).head e = v) =
      (Finset.univ : Finset (Fin k)).image (fun c => deBruijnPrependArc k n hn c v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hh => ⟨_, hh ▸ deBruijn_prependArc_eq_of_head k n hk hn e⟩, ?_⟩
    rintro ⟨c, rfl⟩
    exact deBruijn_head_prependArc k n hk hn c v
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    have hv := congrArg Fin.val h
    simp only [deBruijnPrependArc] at hv
    have hpos : 0 < k ^ (n - 1) := Nat.pow_pos hk
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos (by omega))

end Cslib.Combinatorics.DeBruijnUniversalCycles.Internal
