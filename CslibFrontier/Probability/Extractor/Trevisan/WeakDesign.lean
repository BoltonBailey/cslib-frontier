/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Extractor.Trevisan.Design
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Tactic.Positivity

/-!
# Column-partitioned Raz–Reingold–Vadhan weak designs

This module constructs explicit, prime-free column-partitioned weak designs following Raz,
Reingold, and Vadhan ([RazReingoldVadhan2002], [Vadhan2012]) and packages them as
`Cslib.Crypto.PRG.NisanWigderson.Design` instances.

Given block size `n ≥ 1` and block count `m`, the universe `Fin (n * (2 * n))` is partitioned into
`n` columns of height `2 * n`. Each block `S_i` selects one row `c ∈ Fin (2 * n)` per column
`u ∈ Fin n` by minimizing the exact integer overlap-weight score
`∑_{j < i, S_j(u) = c} 2^{overlap_{< u}(i, j)}`. Telescoping the averaging inequality yields
`∑_{j < i} 2^{|S_i ∩ S_j|} ≤ 2 * i` (`rrvWeakDesign_sum_two_pow_overlap_le`), hence
`NisanWigderson.reconstructionBits (rrvWeakDesign n m hn) i ≤ 3 * m`
(`rrvWeakDesign_reconstructionBits_le`).

## Main definitions

* `Cslib.Probability.rrvColScore`, `Cslib.Probability.rrvBestCol`,
  `Cslib.Probability.rrvUpdateWeights`, `Cslib.Probability.rrvBuildRowAux`: greedy column-by-column
  method-of-conditional-expectations row builder.
* `Cslib.Probability.rrvDesignRows`: executable `List (List ℕ)` table of `m` column-partitioned
  weak-design rows.
* `Cslib.Probability.rrvWeakDesign`: the resulting `NisanWigderson.Design (n * (2 * n)) n n m`.

## Main results

* `Cslib.Probability.length_rrvDesignRows`: `rrvDesignRows n m` produces exactly `m` rows.
* `Cslib.Probability.rrvDesignRows_restrict_eq`: executable row-indexed seed restriction agrees
  with `(rrvWeakDesign n m hn).restrict`.
* `Cslib.Probability.rrvWeakDesign_sum_two_pow_overlap_le`: `∑ j < i, 2 ^ #(overlap i j) ≤ 2 * i`.
* `Cslib.Probability.rrvWeakDesign_reconstructionBits_le`: every Nisan–Wigderson reconstruction of
  `rrvWeakDesign n m hn` uses at most `3 * m` bits.

## Implementation notes

* The greedy loop invariants are captured as three private `Prop`-valued structures
  (`RRVBestColFoldInv`, `RRVBuildRowInv`, and `RRVDesignRowsInv`), keeping named fields instead of
  nested conjunction projections while leaving the executable `@[expose]` definitions unchanged.
* Indexing into `rrvDesignRows n m` is funneled through the private `rrvRow` accessor so proofs
  carry a single `hi : i < m` bound rather than repeating `length_rrvDesignRows` rewrites.

## References

* [R. Raz, O. Reingold, S. Vadhan, *Extracting All the Randomness and Reducing the Error in
  Trevisan's Extractors*][RazReingoldVadhan2002]
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012]
-/

public section

namespace Cslib.Probability

open Finset Fintype Cslib.Crypto.PRG
open scoped BigOperators

/-! ### Greedy column selection and overlap weights -/

section GreedyStep

variable (t : ℕ) (prev : List (List ℕ)) (ws : List ℕ) (u : ℕ)

/-- Exact overlap-weight score of placing column `u` at row `c`: the sum of current weights `ws[j]`
over earlier blocks `prev[j]` whose `u`-th entry equals `c`. -/
@[expose] def rrvColScore (c : ℕ) : ℕ :=
  ((prev.zip ws).map fun p => if p.1.getD u t = c then p.2 else 0).sum

/-- Choose `c < t` minimizing `rrvColScore t prev ws u c` (breaking ties by smaller `c`). -/
@[expose] def rrvBestCol : ℕ :=
  ((List.range t).foldl
    (fun acc c =>
      let sc := rrvColScore t prev ws u c
      if sc < acc.2 then (c, sc) else acc)
    (0, rrvColScore t prev ws u 0)).1

/-- Update overlap weights after placing column `u` at row `c`: double `w` whenever an earlier
block also chose `c` at column `u`. -/
@[expose] def rrvUpdateWeights (c : ℕ) : List ℕ :=
  (prev.zip ws).map fun p => if p.1.getD u t = c then 2 * p.2 else p.2

private def rrvBestColStep (acc : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  if rrvColScore t prev ws u c < acc.2 then (c, rrvColScore t prev ws u c) else acc

/-- Loop invariant maintained by the `List.foldl` inside `rrvBestCol`: `res` records a valid
candidate row `< t` together with its exact score, improving on the initial accumulator `acc` and
every candidate visited in `L`. -/
private structure RRVBestColFoldInv (L : List ℕ) (acc res : ℕ × ℕ) : Prop where
  idx_lt : res.1 < t
  score_eq : res.2 = rrvColScore t prev ws u res.1
  score_le_init : res.2 ≤ acc.2
  score_le_mem : ∀ c ∈ L, res.2 ≤ rrvColScore t prev ws u c

private theorem sum_range_ite_eq (a w : ℕ) :
    ∀ k : ℕ, ((List.range k).map fun c => if a = c then w else 0).sum = if a < k then w else 0
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite_eq a w k]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hlt : a < k
    · have hne : a ≠ k := by omega
      have hlt' : a < k + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : a = k
      · subst heq
        simp
      · have hlt' : ¬ a < k + 1 := by omega
        simp [hlt, heq, hlt']

private theorem sum_zip_snd_le :
    ∀ (rows : List (List ℕ)) (weights : List ℕ), ((rows.zip weights).map Prod.snd).sum ≤ weights.sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: rs, w :: ws' => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (sum_zip_snd_le rs ws') w

private theorem sum_rrvColScore_eq_zip_sum :
    ((List.range t).map fun c => rrvColScore t prev ws u c).sum =
      ((prev.zip ws).map fun p =>
        ((List.range t).map fun c => if p.1.getD u t = c then p.2 else 0).sum).sum := by
  simp only [rrvColScore]
  induction prev.zip ws with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction List.range t with
    | nil => simp
    | cons c cs ihc =>
      simp only [List.map_cons, List.sum_cons] at ihc ⊢
      omega

/-- Summing `rrvColScore` over all `t` rows cannot exceed the total current weight `ws.sum`. -/
private theorem sum_rrvColScore_le :
    ((List.range t).map fun c => rrvColScore t prev ws u c).sum ≤ ws.sum := by
  have hterm (p : List ℕ × ℕ) :
      ((List.range t).map fun c => if p.1.getD u t = c then p.2 else 0).sum ≤ p.2 := by
    rw [sum_range_ite_eq]
    split_ifs <;> omega
  rw [sum_rrvColScore_eq_zip_sum]
  calc ((prev.zip ws).map fun p =>
          ((List.range t).map fun c => if p.1.getD u t = c then p.2 else 0).sum).sum
      ≤ ((prev.zip ws).map Prod.snd).sum := by
        induction prev.zip ws with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hterm p) ih
    _ ≤ ws.sum := sum_zip_snd_le prev ws

private theorem rrvBestCol_foldl_inv (L : List ℕ) (acc : ℕ × ℕ)
    (h1 : acc.1 < t) (h2 : acc.2 = rrvColScore t prev ws u acc.1) (hall : ∀ c ∈ L, c < t) :
    RRVBestColFoldInv t prev ws u L acc (L.foldl (rrvBestColStep t prev ws u) acc) := by
  induction L generalizing acc with
  | nil =>
    exact ⟨h1, h2, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons a as ih =>
    have ha : a < t := hall a List.mem_cons_self
    have has : ∀ c ∈ as, c < t := fun c hc => hall c (List.mem_cons_of_mem a hc)
    dsimp only [List.foldl_cons]
    -- Branch on whether candidate `a` strictly improves the running minimum score.
    by_cases hlt : rrvColScore t prev ws u a < acc.2
    · have hf : rrvBestColStep t prev ws u acc a = (a, rrvColScore t prev ws u a) := by
        simp [rrvBestColStep, hlt]
      rw [hf]
      have hrec := ih (a, rrvColScore t prev ws u a) ha rfl has
      refine ⟨hrec.idx_lt, hrec.score_eq, hrec.score_le_init.trans hlt.le, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hrec.score_le_init
      · exact hrec.score_le_mem c hmem
    · have hf : rrvBestColStep t prev ws u acc a = acc := by
        simp [rrvBestColStep, hlt]
      rw [hf]
      have hrec := ih acc h1 h2 has
      refine ⟨hrec.idx_lt, hrec.score_eq, hrec.score_le_init, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hrec.score_le_init.trans (not_lt.mp hlt)
      · exact hrec.score_le_mem c hmem

private theorem rrvBestCol_eq_foldl :
    rrvBestCol t prev ws u =
      ((List.range t).foldl (rrvBestColStep t prev ws u) (0, rrvColScore t prev ws u 0)).1 :=
  rfl

private theorem rrvBestCol_lt {t : ℕ} (ht : 0 < t) (prev : List (List ℕ)) (ws : List ℕ) (u : ℕ) :
    rrvBestCol t prev ws u < t :=
  (rrvBestCol_foldl_inv t prev ws u (List.range t) (0, rrvColScore t prev ws u 0) ht rfl
    (fun _ hc => List.mem_range.mp hc)).idx_lt

private theorem rrvColScore_rrvBestCol_le {t : ℕ} (ht : 0 < t) (prev : List (List ℕ))
    (ws : List ℕ) (u : ℕ) {c : ℕ} (hc : c < t) :
    rrvColScore t prev ws u (rrvBestCol t prev ws u) ≤ rrvColScore t prev ws u c := by
  have hinv := rrvBestCol_foldl_inv t prev ws u (List.range t) (0, rrvColScore t prev ws u 0) ht rfl
    (fun _ h => List.mem_range.mp h)
  rw [rrvBestCol_eq_foldl, ← hinv.score_eq]
  exact hinv.score_le_mem c (List.mem_range.mpr hc)

private theorem sum_const_le_sum_map_rrvColScore {t : ℕ} (ht : 0 < t) (prev : List (List ℕ))
    (ws : List ℕ) (u : ℕ) :
    ∀ (L : List ℕ), (∀ c ∈ L, c < t) →
      (L.map fun _ => rrvColScore t prev ws u (rrvBestCol t prev ws u)).sum ≤
        (L.map fun c => rrvColScore t prev ws u c).sum
  | [], _ => by simp
  | a :: as, hL => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add
      (rrvColScore_rrvBestCol_le ht prev ws u (hL a List.mem_cons_self))
      (sum_const_le_sum_map_rrvColScore ht prev ws u as fun c hc =>
        hL c (List.mem_cons_of_mem a hc))

/-- Averaging inequality: the minimum column score is at most `ws.sum / t`. -/
private theorem mul_rrvColScore_rrvBestCol_le {t : ℕ} (ht : 0 < t)
    (prev : List (List ℕ)) (ws : List ℕ) (u : ℕ) :
    t * rrvColScore t prev ws u (rrvBestCol t prev ws u) ≤ ws.sum := by
  calc t * rrvColScore t prev ws u (rrvBestCol t prev ws u)
      = ((List.range t).map fun _ => rrvColScore t prev ws u (rrvBestCol t prev ws u)).sum := by
        simp [List.sum_replicate]
    _ ≤ ((List.range t).map fun c => rrvColScore t prev ws u c).sum :=
        sum_const_le_sum_map_rrvColScore ht prev ws u (List.range t)
          fun _ hc => List.mem_range.mp hc
    _ ≤ ws.sum := sum_rrvColScore_le t prev ws u

private theorem sum_rrvUpdateWeights_eq (hlen : prev.length = ws.length) (c : ℕ) :
    (rrvUpdateWeights t prev ws u c).sum = ws.sum + rrvColScore t prev ws u c := by
  simp only [rrvUpdateWeights, rrvColScore]
  induction prev generalizing ws with
  | nil =>
    cases ws with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih ws' hlen]
      split_ifs <;> omega

private theorem length_rrvUpdateWeights (hlen : prev.length = ws.length) (c : ℕ) :
    (rrvUpdateWeights t prev ws u c).length = prev.length := by
  simp [rrvUpdateWeights, hlen]

private theorem getD_rrvUpdateWeights (hlen : prev.length = ws.length) (c : ℕ)
    {j : ℕ} (hj : j < prev.length) :
    (rrvUpdateWeights t prev ws u c).getD j 0 =
      if prev[j].getD u t = c then 2 * ws.getD j 0 else ws.getD j 0 := by
  have hj_ws : j < ws.length := hlen ▸ hj
  have hj_upd : j < (rrvUpdateWeights t prev ws u c).length :=
    (length_rrvUpdateWeights t prev ws u hlen c).symm ▸ hj
  rw [← List.getElem_eq_getD (h := hj_upd) 0]
  simp only [rrvUpdateWeights, List.getElem_map, List.getElem_zip]
  rw [← List.getElem_eq_getD (h := hj_ws) 0]

end GreedyStep

/-! ### Row builder and exponential potential bound -/

section RowBuilder

/-- Build the next block (a list of `n` row indices `< 2 * n`) and its final overlap weights against
`prev`, column by column from `0` to `n - 1`. -/
@[expose] def rrvBuildRowAux (n : ℕ) (prev : List (List ℕ)) : ℕ → List ℕ × List ℕ
  | 0 => ([], List.replicate prev.length 1)
  | u + 1 =>
    let st := rrvBuildRowAux n prev u
    let c := rrvBestCol (2 * n) prev st.2 u
    (st.1 ++ [c], rrvUpdateWeights (2 * n) prev st.2 u c)

/-- Construct `m` blocks of a column-partitioned RRV weak design with block size `n` and column
height `2 * n`. -/
@[expose] def rrvDesignRows (n : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | m + 1 =>
    let prev := rrvDesignRows n m
    prev ++ [(rrvBuildRowAux n prev n).1]

/-- `rrvDesignRows n m` always produces exactly `m` rows. -/
theorem length_rrvDesignRows (n m : ℕ) : (rrvDesignRows n m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rrvDesignRows, ih]

variable (n : ℕ) (prev : List (List ℕ))

/-- Invariant maintained by `rrvBuildRowAux n prev u` after selecting the first `u` columns. -/
private structure RRVBuildRowInv (u : ℕ) (st : List ℕ × List ℕ) : Prop where
  row_length : st.1.length = u
  weights_length : st.2.length = prev.length
  mem_lt : ∀ c ∈ st.1, c < 2 * n
  weighted_sum_le : (2 * n) ^ u * st.2.sum ≤ (2 * n + 1) ^ u * prev.length
  weight_eq : ∀ (j : ℕ) (hj : j < prev.length),
    st.2.getD j 0 = 2 ^ ((List.range u).countP fun k =>
      prev[j].getD k (2 * n) = st.1.getD k (2 * n))

private theorem rrvBuildRowAux_succ_fst (u : ℕ) :
    (rrvBuildRowAux n prev (u + 1)).1 =
      (rrvBuildRowAux n prev u).1 ++ [rrvBestCol (2 * n) prev (rrvBuildRowAux n prev u).2 u] :=
  rfl

private theorem rrvBuildRowAux_succ_snd (u : ℕ) :
    (rrvBuildRowAux n prev (u + 1)).2 =
      rrvUpdateWeights (2 * n) prev (rrvBuildRowAux n prev u).2 u
        (rrvBestCol (2 * n) prev (rrvBuildRowAux n prev u).2 u) :=
  rfl

private theorem countP_range_succ_append (row cur : List ℕ) (d u c : ℕ) (hlen : cur.length = u) :
    (List.range (u + 1)).countP (fun k => row.getD k d = (cur ++ [c]).getD k d) =
      (List.range u).countP (fun k => row.getD k d = cur.getD k d) +
        (if row.getD u d = c then 1 else 0) := by
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  have hlen_app : (cur ++ [c]).length = u + 1 := by simp [hlen]
  have hleft :
      (List.range u).countP (fun k => row.getD k d = (cur ++ [c]).getD k d) =
        (List.range u).countP (fun k => row.getD k d = cur.getD k d) := by
    refine List.countP_congr fun k hk => ?_
    have hku : k < u := List.mem_range.mp hk
    have hku_cur : k < cur.length := hlen.symm ▸ hku
    rw [← List.getElem_eq_getD (l := cur ++ [c]) (h := by omega) d,
      List.getElem_append_left hku_cur,
      ← List.getElem_eq_getD (l := cur) (h := hku_cur) d]
  have hright : (cur ++ [c]).getD u d = c := by
    rw [← List.getElem_eq_getD (h := by omega) d, List.getElem_append_right hlen.le]
    simp [hlen]
  rw [hleft, hright]
  by_cases heq : row.getD u d = c <;> simp

private theorem rrvBuildRowAux_inv (hn : 1 ≤ n) :
    ∀ u : ℕ, RRVBuildRowInv n prev u (rrvBuildRowAux n prev u)
  | 0 => by
    refine ⟨rfl, by simp [rrvBuildRowAux], fun _ h => absurd h List.not_mem_nil,
      by simp [rrvBuildRowAux, List.sum_replicate], fun j hj => ?_⟩
    simp only [rrvBuildRowAux, List.range_zero, List.countP_nil, pow_zero]
    rw [← List.getElem_eq_getD (h := by simp [hj]) 0, List.getElem_replicate]
  | u + 1 => by
    have ih := rrvBuildRowAux_inv hn u
    set st := rrvBuildRowAux n prev u
    set c := rrvBestCol (2 * n) prev st.2 u
    have ht : 0 < 2 * n := by omega
    have hc_lt : c < 2 * n := rrvBestCol_lt ht prev st.2 u
    -- Step 1: one-column averaging bound `(2n) * W_{u+1} ≤ (2n + 1) * W_u`.
    have hstep_sum :
        (2 * n) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum ≤ (2 * n + 1) * st.2.sum := by
      rw [sum_rrvUpdateWeights_eq (2 * n) prev st.2 u ih.weights_length.symm c]
      nlinarith [mul_rrvColScore_rrvBestCol_le ht prev st.2 u]
    refine ⟨by simp [rrvBuildRowAux, st, ih.row_length],
      length_rrvUpdateWeights (2 * n) prev st.2 u ih.weights_length.symm c, ?_, ?_, ?_⟩
    · -- Step 2: every selected row index stays below `2 * n`.
      intro x hx
      simp only [rrvBuildRowAux, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (ih.mem_lt x) (fun h => h ▸ hc_lt)
    · -- Step 3: telescope the weighted-sum potential bound across column `u + 1`.
      change (2 * n) ^ (u + 1) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum ≤
        (2 * n + 1) ^ (u + 1) * prev.length
      calc (2 * n) ^ (u + 1) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum
          = (2 * n) ^ u * ((2 * n) * (rrvUpdateWeights (2 * n) prev st.2 u c).sum) := by
            rw [pow_succ]
            ring
        _ ≤ (2 * n) ^ u * ((2 * n + 1) * st.2.sum) := Nat.mul_le_mul_left _ hstep_sum
        _ = (2 * n + 1) * ((2 * n) ^ u * st.2.sum) := by ring
        _ ≤ (2 * n + 1) * ((2 * n + 1) ^ u * prev.length) :=
            Nat.mul_le_mul_left _ ih.weighted_sum_le
        _ = (2 * n + 1) ^ (u + 1) * prev.length := by
            rw [pow_succ]
            ring
    · -- Step 4: each individual weight doubles exactly when row `j` collides at column `u`.
      intro j hj
      rw [rrvBuildRowAux_succ_snd, rrvBuildRowAux_succ_fst]
      change (rrvUpdateWeights (2 * n) prev st.2 u c).getD j 0 =
        2 ^ ((List.range (u + 1)).countP fun k =>
          prev[j].getD k (2 * n) = (st.1 ++ [c]).getD k (2 * n))
      rw [getD_rrvUpdateWeights (2 * n) prev st.2 u ih.weights_length.symm c hj,
        ih.weight_eq j hj, countP_range_succ_append prev[j] st.1 (2 * n) u c ih.row_length]
      split_ifs <;> simp [pow_succ, mul_comm]

private theorem two_mul_add_one_pow_le {n : ℕ} (hn : 1 ≤ n) :
    (2 * n + 1) ^ n ≤ 2 * (2 * n) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio_le : ((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) ≤ Real.exp (1 / (2 * (n : ℝ))) :=
    calc ((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)
        = 1 / (2 * (n : ℝ)) + 1 := by
          push_cast
          field_simp
          ring
      _ ≤ Real.exp (1 / (2 * (n : ℝ))) := Real.add_one_le_exp _
  have hhalf : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2))⁻¹ :=
    (Real.exp_neg (1 / 2)).symm ▸ by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2) ≤ 2 :=
    (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp hhalf
  have hpow : (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) ^ n ≤ 2 :=
    calc (((2 * n + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) ^ n
        ≤ (Real.exp (1 / (2 * (n : ℝ)))) ^ n := pow_le_pow_left₀ (by positivity) hratio_le n
      _ = Real.exp ((n : ℝ) * (1 / (2 * (n : ℝ)))) := (Real.exp_natCast_mul n _).symm
      _ = Real.exp (1 / 2) := by
          congr 1
          field_simp [hn_pos.ne']
      _ ≤ 2 := hexp_half
  rw [div_pow, div_le_iff₀ (pow_pos (by positivity : (0 : ℝ) < ((2 * n : ℕ) : ℝ)) n)] at hpow
  exact_mod_cast hpow

/-- After all `n` columns are placed, the total overlap weight against `prev` is at most
`2 * prev.length`. -/
private theorem rrvBuildRowAux_weights_sum_le {n : ℕ} (hn : 1 ≤ n) (prev : List (List ℕ)) :
    (rrvBuildRowAux n prev n).2.sum ≤ 2 * prev.length := by
  have hmul :
      (2 * n) ^ n * (rrvBuildRowAux n prev n).2.sum ≤ (2 * n) ^ n * (2 * prev.length) :=
    calc (2 * n) ^ n * (rrvBuildRowAux n prev n).2.sum
        ≤ (2 * n + 1) ^ n * prev.length := (rrvBuildRowAux_inv n prev hn n).weighted_sum_le
      _ ≤ (2 * (2 * n) ^ n) * prev.length :=
          Nat.mul_le_mul_right _ (two_mul_add_one_pow_le hn)
      _ = (2 * n) ^ n * (2 * prev.length) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) n)

end RowBuilder

/-! ### Row table invariants and `NisanWigderson.Design` packaging -/

section DesignConstruction

/-- Row `i` of `rrvDesignRows n m` indexed directly via `hi : i < m`. -/
private def rrvRow (n m i : ℕ) (hi : i < m) : List ℕ :=
  (rrvDesignRows n m)[i]'(hi.trans_eq (length_rrvDesignRows n m).symm)

private theorem rrvRow_prefix (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (i : ℕ) (hi : i < m₁),
      rrvRow n m₂ i (lt_of_lt_of_le hi h) = rrvRow n m₁ i hi
  | m₁, m₂, h, i, hi => by
    induction h with
    | refl => rfl
    | @step k hk ih =>
      have hik : i < k := lt_of_lt_of_le hi hk
      simp only [rrvRow, rrvDesignRows]
      rw [List.getElem_append_left (hik.trans_eq (length_rrvDesignRows n k).symm)]
      exact ih

private theorem rrvRow_last (n m : ℕ) :
    rrvRow n (m + 1) m (Nat.lt_succ_self m) = (rrvBuildRowAux n (rrvDesignRows n m) n).1 := by
  simp only [rrvRow, rrvDesignRows]
  rw [List.getElem_append_right (length_rrvDesignRows n m).le]
  simp [length_rrvDesignRows]

private theorem sum_fin_getD_eq_sum {m : ℕ} (ws : List ℕ) (hlen : ws.length = m) :
    ∑ j : Fin m, ws.getD j.val 0 = ws.sum := by
  rw [Finset.sum_equiv (finCongr hlen.symm) (t := Finset.univ) (fun _ => by simp)
    (g := fun k : Fin ws.length => ws[k.val])]
  · exact Fin.sum_univ_getElem ws
  · intro j _
    simp only [finCongr_apply, Fin.val_cast]
    exact (List.getElem_eq_getD (h := j.isLt.trans_eq hlen.symm) 0).symm

/-- Row-length, range, and exponential overlap-sum invariants of `rrvDesignRows n m`. -/
private structure RRVDesignRowsInv (n m : ℕ) : Prop where
  row_length : ∀ (i : ℕ) (hi : i < m), (rrvRow n m i hi).length = n
  row_mem_lt : ∀ (i : ℕ) (hi : i < m), ∀ c ∈ rrvRow n m i hi, c < 2 * n
  overlap_sum_le : ∀ (i : ℕ) (hi : i < m),
    ∑ j : Fin i,
      2 ^ ((List.range n).countP fun k =>
        (rrvRow n m j.val (j.isLt.trans hi)).getD k (2 * n) =
          (rrvRow n m i hi).getD k (2 * n)) ≤
      2 * i

private theorem rrvDesignRows_inv (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ, RRVDesignRowsInv n m
  | 0 =>
    ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1 => by
    have ih := rrvDesignRows_inv n hn m
    set prev := rrvDesignRows n m
    have hprev_len : prev.length = m := length_rrvDesignRows n m
    have hbuild := rrvBuildRowAux_inv n prev hn n
    refine ⟨?_, ?_, ?_⟩
    · -- Row lengths are preserved on the prefix and equal `n` on the new row `m`.
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_m | rfl
      · simpa only [rrvRow_prefix n (Nat.le_succ m) i hlt_m] using ih.row_length i hlt_m
      · rw [rrvRow_last]
        exact hbuild.row_length
    · -- Row entries remain bounded by `2 * n`.
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_m | rfl
      · simpa only [rrvRow_prefix n (Nat.le_succ m) i hlt_m] using ih.row_mem_lt i hlt_m
      · rw [rrvRow_last]
        exact hbuild.mem_lt
    · -- Overlap sums are preserved on the prefix and bounded by `2 * m` on the new row `m`.
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_m | rfl
      · refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (ih.overlap_sum_le i hlt_m)
        rw [rrvRow_prefix n (Nat.le_succ m) j.val (j.isLt.trans hlt_m),
          rrvRow_prefix n (Nat.le_succ m) i hlt_m]
      · have hterm (j : Fin i) :
            2 ^ ((List.range n).countP fun k =>
              (rrvRow n (i + 1) j.val (j.isLt.trans hi)).getD k (2 * n) =
                (rrvRow n (i + 1) i hi).getD k (2 * n)) =
              (rrvBuildRowAux n prev n).2.getD j.val 0 := by
          rw [rrvRow_last, rrvRow_prefix n (Nat.le_succ i) j.val j.isLt]
          exact (hbuild.weight_eq j.val (j.isLt.trans_eq hprev_len.symm)).symm
        simp_rw [hterm]
        rw [sum_fin_getD_eq_sum _ (hbuild.weights_length.trans hprev_len)]
        simpa only [hprev_len] using rrvBuildRowAux_weights_sum_le hn prev

variable (n m : ℕ) (hn : 1 ≤ n)

/-- Entry `(i, u)` of `rrvDesignRows n m` as a coordinate in `Fin (n * (2 * n))`. -/
private def rrvBlockElem (i : Fin m) (u : Fin n) : Fin (n * (2 * n)) :=
  have hinv := rrvDesignRows_inv n hn m
  have hu : u.val < (rrvRow n m i.val i.isLt).length :=
    u.isLt.trans_eq (hinv.row_length i.val i.isLt).symm
  have hcu : (rrvRow n m i.val i.isLt)[u.val]'hu < 2 * n :=
    hinv.row_mem_lt i.val i.isLt _ (List.getElem_mem hu)
  ⟨u.val * (2 * n) + (rrvRow n m i.val i.isLt)[u.val]'hu, by
    have : (u.val + 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right (2 * n) u.isLt
    linarith⟩

private theorem rrvBlockElem_strictMono (i : Fin m) : StrictMono (rrvBlockElem n m hn i) := by
  intro u₁ u₂ hlt
  change (rrvBlockElem n m hn i u₁).val < (rrvBlockElem n m hn i u₂).val
  dsimp only [rrvBlockElem]
  have hinv := rrvDesignRows_inv n hn m
  have hu₁ : u₁.val < (rrvRow n m i.val i.isLt).length :=
    u₁.isLt.trans_eq (hinv.row_length i.val i.isLt).symm
  have hc₁ : (rrvRow n m i.val i.isLt)[u₁.val]'hu₁ < 2 * n :=
    hinv.row_mem_lt i.val i.isLt _ (List.getElem_mem hu₁)
  have hmul : (u₁.val + 1) * (2 * n) ≤ u₂.val * (2 * n) := Nat.mul_le_mul_right (2 * n) hlt
  linarith

/-- **Column-partitioned RRV weak design** ([RazReingoldVadhan2002], [Vadhan2012]) packaged as a
`NisanWigderson.Design (n * (2 * n)) n n m` whose pairwise overlaps satisfy
`∑ j < i, 2 ^ #(overlap i j) ≤ 2 * i`. -/
def rrvWeakDesign : NisanWigderson.Design (n * (2 * n)) n n m where
  block i := Finset.univ.image (rrvBlockElem n m hn i)
  card_block i := by
    rw [Finset.card_image_of_injective _ (rrvBlockElem_strictMono n m hn i).injective,
      Finset.card_univ, Fintype.card_fin]
  card_inter_le {i j} _ := by
    refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    rw [Finset.card_image_of_injective _ (rrvBlockElem_strictMono n m hn i).injective,
      Finset.card_univ, Fintype.card_fin]

/-- Exact column-match formula for `restrict` of `rrvWeakDesign`. -/
private theorem rrvWeakDesign_restrict_apply (i : Fin m) (z : Fin (n * (2 * n)) → Bool)
    (u : Fin n) :
    (rrvWeakDesign n m hn).restrict i z u = z (rrvBlockElem n m hn i u) := by
  rw [NisanWigderson.Design.restrict_apply]
  congr 1
  have hemb :
      OrderEmbedding.ofStrictMono (rrvBlockElem n m hn i) (rrvBlockElem_strictMono n m hn i) =
        ((rrvWeakDesign n m hn).block i).orderEmbOfFin ((rrvWeakDesign n m hn).card_block i) := by
    apply Finset.orderEmbOfFin_unique'
    intro k
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  exact (congrArg (fun f => f u) hemb).symm

/-- Sampling seed `y` at the column-partitioned coordinates of row `i` in `rrvDesignRows n m`
matches `(rrvWeakDesign n m hn).restrict i y` bit-for-bit. -/
theorem rrvDesignRows_restrict_eq (i : Fin m) (y : Fin (n * (2 * n)) → Bool) :
    ((List.range n).map fun u =>
      (List.ofFn y).getD
        (u * (2 * n) +
          ((rrvDesignRows n m)[i.val]'(i.isLt.trans_eq (length_rrvDesignRows n m).symm)).getD
            u (2 * n))
        false) =
      List.ofFn ((rrvWeakDesign n m hn).restrict i y) := by
  have hinv := rrvDesignRows_inv n hn m
  refine List.ext_getElem (by simp) fun u hu₁ hu₂ => ?_
  have hu : u < n := by simpa using hu₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, rrvWeakDesign_restrict_apply]
  have hu_row : u < (rrvRow n m i.val i.isLt).length :=
    hu.trans_eq (hinv.row_length i.val i.isLt).symm
  have hrow_u :
      (rrvRow n m i.val i.isLt).getD u (2 * n) = (rrvRow n m i.val i.isLt)[u]'hu_row :=
    (List.getElem_eq_getD (h := hu_row) (2 * n)).symm
  have hidx : u * (2 * n) + (rrvRow n m i.val i.isLt)[u]'hu_row < n * (2 * n) :=
    (rrvBlockElem n m hn i ⟨u, hu⟩).isLt
  change (List.ofFn y).getD (u * (2 * n) + (rrvRow n m i.val i.isLt).getD u (2 * n)) false = _
  rw [hrow_u, ← List.getElem_eq_getD (h := by simpa using hidx) false, List.getElem_ofFn]
  rfl

private theorem inter_rrvWeakDesign_block (i j : Fin m) :
    (rrvWeakDesign n m hn).block i ∩ (rrvWeakDesign n m hn).block j =
      (Finset.univ.filter fun u : Fin n =>
        (rrvRow n m j.val j.isLt).getD u.val (2 * n) =
          (rrvRow n m i.val i.isLt).getD u.val (2 * n)).image
        (rrvBlockElem n m hn i) := by
  have hinv := rrvDesignRows_inv n hn m
  ext x
  simp only [rrvWeakDesign, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_filter]
  constructor
  · -- Extract the shared column via `div`/`mod` decomposition of `u * (2n) + c`.
    rintro ⟨⟨u₁, rfl⟩, ⟨u₂, hu₂⟩⟩
    have hval := congrArg Fin.val hu₂
    dsimp only [rrvBlockElem] at hval
    have hu1_i := u₁.isLt.trans_eq (hinv.row_length i.val i.isLt).symm
    have hu1_j := u₁.isLt.trans_eq (hinv.row_length j.val j.isLt).symm
    have hu2_j := u₂.isLt.trans_eq (hinv.row_length j.val j.isLt).symm
    have hc1 := hinv.row_mem_lt i.val i.isLt _ (List.getElem_mem hu1_i)
    have hc2 := hinv.row_mem_lt j.val j.isLt _ (List.getElem_mem hu2_j)
    have h2n : 0 < 2 * n := by omega
    have hu_eq : u₂.val = u₁.val := by
      have hd := congrArg (· / (2 * n)) hval
      rw [Nat.mul_comm u₂.val (2 * n), Nat.mul_comm u₁.val (2 * n),
        Nat.mul_add_div h2n, Nat.mul_add_div h2n,
        Nat.div_eq_of_lt hc2, Nat.div_eq_of_lt hc1, add_zero, add_zero] at hd
      exact hd
    have hcol_eq :
        (rrvRow n m j.val j.isLt)[u₁.val]'hu1_j = (rrvRow n m i.val i.isLt)[u₁.val]'hu1_i := by
      have hm := congrArg (· % (2 * n)) hval
      rw [Nat.mul_comm u₂.val (2 * n), Nat.mul_comm u₁.val (2 * n),
        Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc2, Nat.mod_eq_of_lt hc1] at hm
      simpa [hu_eq] using hm
    refine ⟨u₁, ?_, rfl⟩
    rw [← List.getElem_eq_getD (h := hu1_j) (2 * n), ← List.getElem_eq_getD (h := hu1_i) (2 * n)]
    exact hcol_eq
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, rfl⟩, ⟨u, Fin.ext ?_⟩⟩
    dsimp only [rrvBlockElem]
    rw [← List.getElem_eq_getD (h := u.isLt.trans_eq (hinv.row_length j.val j.isLt).symm) (2 * n),
      ← List.getElem_eq_getD (h := u.isLt.trans_eq (hinv.row_length i.val i.isLt).symm) (2 * n)]
      at hu
    rw [hu]

/-- Overlap cardinality of two blocks of `rrvWeakDesign` equals the column-match count in
`rrvDesignRows`. -/
private theorem card_overlap_rrvWeakDesign (i j : Fin m) :
    #((rrvWeakDesign n m hn).overlap i j) =
      (List.range n).countP fun k =>
        (rrvRow n m j.val j.isLt).getD k (2 * n) =
          (rrvRow n m i.val i.isLt).getD k (2 * n) := by
  rw [NisanWigderson.Design.card_overlap, inter_rrvWeakDesign_block,
    Finset.card_image_of_injective _ (rrvBlockElem_strictMono n m hn i).injective,
    List.countP_range_eq_card_filter]
  simp only [decide_eq_true_eq]

/-- **RRV weak-design overlap sum bound** ([RazReingoldVadhan2002], [Vadhan2012]): for every block
`i`, `∑ j < i, 2 ^ #(overlap i j) ≤ 2 * i`. -/
theorem rrvWeakDesign_sum_two_pow_overlap_le (i : Fin m) :
    ∑ j : Fin i, 2 ^ #((rrvWeakDesign n m hn).overlap i (Fin.castLE i.isLt.le j)) ≤
      2 * (i : ℕ) := by
  have h := (rrvDesignRows_inv n hn m).overlap_sum_le i.val i.isLt
  refine (Finset.sum_congr rfl fun j _ => ?_).trans_le h
  rw [card_overlap_rrvWeakDesign]
  rfl

/-- **RRV weak-design reconstruction-bit bound**: every Nisan–Wigderson reconstruction of
`rrvWeakDesign n m hn` uses at most `3 * m` bits. -/
theorem rrvWeakDesign_reconstructionBits_le (i : Fin m) :
    NisanWigderson.reconstructionBits (rrvWeakDesign n m hn) i ≤ 3 * m := by
  unfold NisanWigderson.reconstructionBits
  have h := rrvWeakDesign_sum_two_pow_overlap_le n m hn i
  have hi : (i : ℕ) ≤ m := i.isLt.le
  omega

end DesignConstruction

end Cslib.Probability
