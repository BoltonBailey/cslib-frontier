/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Tests for Amortized and Las Vegas Randomized Fredman–Saks Cell-Probe Lower Bounds
-/

namespace CslibFrontierTests.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.PrefixSums.CellProbe
open scoped ENNReal

/-! ### Concrete direct-array `ZMod 2` scheme & certified implementations -/

/-- Read and sum the first `k ≤ n` 1-bit cells of `Mem n 1` in `ZMod 2` using `k` probes. -/
private def sumFirstCellsZ2 (n : ℕ) : (k : ℕ) → k ≤ n → ProbeTree n 1 (ZMod 2)
  | 0, _ => pure 0
  | k + 1, hk =>
    sumFirstCellsZ2 n k (Nat.le_of_succ_le hk) >>= fun acc =>
      (fun v : BitVec 1 => acc + (v.toNat : ZMod 2)) <$> ProbeTree.read ⟨k, hk⟩

private theorem run_sumFirstCellsZ2 {n : ℕ} (m : Mem n 1) {s : List (ZMod 2)}
    (hlen : s.length = n) (hrep : ∀ i : Fin n, s.getD i.val 0 = ((m i).toNat : ZMod 2)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (sumFirstCellsZ2 n k hk).run m = ((s.take k).sum, m) ∧
      (sumFirstCellsZ2 n k hk).probes m = k
  | 0, _ => by simp [sumFirstCellsZ2]
  | k + 1, hk => by
    obtain ⟨hrun, hpr⟩ := run_sumFirstCellsZ2 m hlen hrep k (Nat.le_of_succ_le hk)
    have htake : (s.take (k + 1)).sum = (s.take k).sum + s.getD k 0 := by
      have hkl : k < s.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some, List.sum_append,
        List.sum_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
        Option.getD_some]
    simp only [sumFirstCellsZ2, ProbeTree.run_bind, ProbeTree.probes_bind, hrun,
      ProbeTree.run_map, ProbeTree.probes_map, ProbeTree.run_read, ProbeTree.probes_read,
      hpr, htake, hrep ⟨k, hk⟩]
    exact ⟨trivial, trivial⟩

private theorem probes_sumFirstCellsZ2 {n : ℕ} (m : Mem n 1) :
    ∀ (k : ℕ) (hk : k ≤ n), (sumFirstCellsZ2 n k hk).probes m = k
  | 0, _ => by simp [sumFirstCellsZ2]
  | k + 1, hk => by
    simp only [sumFirstCellsZ2, ProbeTree.probes_bind, ProbeTree.probes_map, ProbeTree.probes_read]
    rw [probes_sumFirstCellsZ2 m k (Nat.le_of_succ_le hk)]

/-- Direct `n`-cell `1`-bit array scheme for `PrefixSums.spec (ZMod 2)`. -/
private def directArrayZ2Scheme (n : ℕ) :
    Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2)) (PrefixSums.Op.Result (ZMod 2)) n 1 where
  init := zeroMem n 1
  step
    | .add pos δ =>
      if h : pos < n then
        ProbeTree.read ⟨pos, h⟩ >>= fun cur =>
          let nextVal : ZMod 2 := (cur.toNat : ZMod 2) + δ
          (fun _ => ()) <$>
            ProbeTree.write ⟨pos, h⟩ (BitVec.ofNat 1 nextVal.val)
      else
        pure ()
    | .sum len => sumFirstCellsZ2 n (min len n) (Nat.min_le_right len n)

/-- Certified zero-potential `StateTransitionImpl` of `PrefixSums.spec (ZMod 2)` for
`directArrayZ2Scheme n` (`tu = 2`, `tq = n`). -/
private def directArrayZ2Impl (n : ℕ) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl
      (PrefixSums.spec (ZMod 2)) (directArrayZ2Scheme n) (List.replicate n 0) :=
  Cslib.DataStructure.CellProbe.StateTransitionImpl.ofFn
    (fun s m => s.length = n ∧ ∀ i : Fin n, s.getD i.val 0 = ((m i).toNat : ZMod 2))
    (fun _ o => match o with | .add _ _ => 2 | .sum _ => n)
    ⟨List.length_replicate, fun i => by
      simp [directArrayZ2Scheme, zeroMem, List.getD_eq_getElem?_getD, i.isLt]⟩
    (fun _ => 0) 0 le_rfl
    (fun s m o ⟨hlen, hrep⟩ _ => by
      cases o with
      | add pos δ =>
        dsimp only [directArrayZ2Scheme, PrefixSums.spec, StateTransitionSpec.stepFn,
          PrefixSums.step]
        split_ifs with hpos
        · simp only [ProbeTree.run_bind, ProbeTree.probes_bind, ProbeTree.run_read,
            ProbeTree.probes_read, ProbeTree.run_map, ProbeTree.probes_map,
            ProbeTree.run_write, ProbeTree.probes_write]
          refine ⟨trivial, ⟨by simp [hlen], fun i => ?_⟩, by omega⟩
          rw [PrefixSums.getD_addAt s δ (by omega) i.val]
          by_cases hi : i.val = pos
          · have hfin : i = ⟨pos, hpos⟩ := Fin.ext hi
            subst hfin
            simp only [↓reduceIte, Function.update_self, BitVec.toNat_ofNat, pow_one,
              Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val, hrep ⟨pos, hpos⟩]
          · have hfin : i ≠ ⟨pos, hpos⟩ := fun h => hi (congrArg Fin.val h)
            simp only [hi, ↓reduceIte, Function.update_of_ne hfin, hrep i]
        · simp only [ProbeTree.run_pure, ProbeTree.probes_pure]
          rw [PrefixSums.addAt_of_length_le δ (by omega)]
          exact ⟨trivial, ⟨hlen, hrep⟩, by omega⟩
      | sum len =>
        dsimp only [directArrayZ2Scheme, PrefixSums.spec, StateTransitionSpec.stepFn,
          PrefixSums.step]
        obtain ⟨hrun, hpr⟩ := run_sumFirstCellsZ2 m hlen hrep (min len n) (Nat.min_le_right len n)
        rw [hrun, hpr]
        have htake_eq : s.take (min len n) = s.take len := by
          by_cases hle : len ≤ n
          · rw [Nat.min_eq_left hle]
          · rw [Nat.min_eq_right (Nat.le_of_not_le hle), List.take_of_length_le (by omega),
              List.take_of_length_le (by omega)]
        exact ⟨congrArg List.sum htake_eq, ⟨hlen, hrep⟩, by omega⟩)

/-! ### Concrete packed-word `ZMod 2` schemes (`S * w` bits in `w`-bit words) -/

/-- Extract bit `r` of a natural number as an element of `ZMod 2`. -/
private def bitOf (v r : ℕ) : ZMod 2 :=
  if v.testBit r then 1 else 0

/-- Update bit `r < w` of a `w`-bit word `v` to `b : ZMod 2`. -/
private def setBitWord {w : ℕ} (v : BitVec w) (r : ℕ) (hr : r < w) (b : ZMod 2) :
    BitVec w :=
  BitVec.ofFin ⟨if bitOf v.toNat r = b then v.toNat else v.toNat ^^^ 2 ^ r, by
    split_ifs
    · exact v.isLt
    · exact Nat.xor_lt_two_pow v.isLt (Nat.pow_lt_pow_right (by norm_num) hr)⟩

private theorem div_lt_of_fin_mul {S w : ℕ} (i : Fin (S * w)) : i.val / w < S :=
  Nat.div_lt_of_lt_mul (mul_comm S w ▸ i.isLt)

private theorem bitOf_setBitWord {w : ℕ} (v : BitVec w) {r : ℕ} (hr : r < w)
    (b : ZMod 2) (r' : ℕ) :
    bitOf (setBitWord v r hr b).toNat r' = if r' = r then b else bitOf v.toNat r' := by
  simp only [setBitWord, BitVec.toNat_ofFin]
  by_cases heq : bitOf v.toNat r = b
  · rw [ite_eq_left heq]
    by_cases hrr' : r' = r
    · subst hrr'
      simp [heq]
    · simp [hrr']
  · rw [ite_eq_right heq]
    dsimp only [bitOf]
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hrr' : r' = r
    · subst hrr'
      simp only [↓reduceIte]
      have hb : b = 0 ∨ b = 1 := by
        have hlt : b.val < 2 := b.isLt
        match h : b.val with
        | 0 => exact Or.inl (Fin.ext h)
        | 1 => exact Or.inr (Fin.ext h)
        | _ + 2 => omega
      rcases hb with rfl | rfl <;> cases h : v.toNat.testBit r' <;>
        simp [bitOf, h] at heq ⊢
    · simp [hrr', Ne.symm hrr']

/-- Parity of all bits in cell `cell` whose flat index `cell * w + r` is at most `limit`. -/
private def wordPrefixParity (w cell : ℕ) (v : BitVec w) (limit : ℕ) : ZMod 2 :=
  ∑ r ∈ Finset.range w, if cell * w + r ≤ limit then bitOf v.toNat r else 0

/-- Read the first `k ≤ cells` packed `w`-bit words and XOR the bits at flat indices `≤ limit`. -/
private def sumPackedCellsZ2 (cells w limit : ℕ) :
    (k : ℕ) → k ≤ cells → ProbeTree cells w (ZMod 2)
  | 0, _ => pure 0
  | k + 1, hk =>
    sumPackedCellsZ2 cells w limit k (Nat.le_of_succ_le hk) >>= fun acc =>
      (fun v : BitVec w => acc + wordPrefixParity w k v limit) <$> ProbeTree.read ⟨k, hk⟩

/-- Packed-word representation invariant: the first `S ≤ cells` words of `m` store `A`. -/
private def PackedRep {cells : ℕ} (S w : ℕ) (hS : S ≤ cells)
    (A : Fin (S * w) → ZMod 2) (m : Mem cells w) : Prop :=
  ∀ i : Fin (S * w),
    bitOf (m ⟨i.val / w, (div_lt_of_fin_mul i).trans_le hS⟩).toNat (i.val % w) = A i

private theorem run_sumPackedCellsZ2 {cells S w : ℕ} (hS : S ≤ cells) (hw : 0 < w)
    (m : Mem cells w) (A : Fin (S * w) → ZMod 2) (hrep : PackedRep S w hS A m)
    (limit : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ S),
      (sumPackedCellsZ2 cells w limit k (hk.trans hS)).run m =
        (∑ j ∈ Finset.range (k * w),
          if hj : j < S * w ∧ j ≤ limit then A ⟨j, hj.1⟩ else 0, m) ∧
      (sumPackedCellsZ2 cells w limit k (hk.trans hS)).probes m = k
  | 0, _ => by simp [sumPackedCellsZ2]
  | k + 1, hk => by
    obtain ⟨hrun, hpr⟩ := run_sumPackedCellsZ2 hS hw m A hrep limit k (Nat.le_of_succ_le hk)
    simp only [sumPackedCellsZ2, ProbeTree.run_bind, ProbeTree.probes_bind, hrun,
      ProbeTree.run_map, ProbeTree.probes_map, ProbeTree.run_read, ProbeTree.probes_read, hpr]
    refine ⟨Prod.ext ?_ rfl, trivial⟩
    rw [Nat.succ_mul,
      Finset.sum_range_add
        (fun j => if hj : j < S * w ∧ j ≤ limit then A ⟨j, hj.1⟩ else (0 : ZMod 2))]
    refine congrArg (_ + ·) ?_
    dsimp only [wordPrefixParity]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrw : r < w := Finset.mem_range.mp hr
    have hlt : k * w + r < S * w := by
      have hk1 : (k + 1) * w ≤ S * w := Nat.mul_le_mul_right w hk
      rw [Nat.succ_mul] at hk1
      omega
    have hdiv : (k * w + r) / w = k := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hrw, add_zero]
    have hmod : (k * w + r) % w = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
    by_cases hlim : k * w + r ≤ limit
    · rw [dite_eq_left ⟨hlt, hlim⟩, ite_eq_left hlim, ← hrep ⟨k * w + r, hlt⟩]
      simp only [hdiv, hmod]
    · rw [dite_eq_right (fun h => hlim h.2), ite_eq_right hlim]

private theorem sumPackedCellsZ2_prefixParity {cells S w : ℕ} (hS : S ≤ cells) (hw : 0 < w)
    (m : Mem cells w) (A : Fin (S * w) → ZMod 2) (hrep : PackedRep S w hS A m)
    (i : Fin (S * w)) :
    (sumPackedCellsZ2 cells w i.val S hS).run m = (prefixParity A i, m) ∧
    (sumPackedCellsZ2 cells w i.val S hS).probes m = S := by
  obtain ⟨hrun, hpr⟩ := run_sumPackedCellsZ2 hS hw m A hrep i.val S le_rfl
  refine ⟨hrun.trans (Prod.ext ?_ rfl), hpr⟩
  calc (∑ j ∈ Finset.range (S * w),
          if hj : j < S * w ∧ j ≤ i.val then A ⟨j, hj.1⟩ else (0 : ZMod 2))
      = (∑ j ∈ Finset.range (i.val + 1),
          if hj : j < S * w ∧ j ≤ i.val then A ⟨j, hj.1⟩ else (0 : ZMod 2)) := by
        symm
        refine Finset.sum_subset (Finset.range_mono i.isLt) fun k _ hnot => ?_
        have hgt : ¬ k ≤ i.val := by
          rw [Finset.mem_range] at hnot
          omega
        exact dite_eq_right fun h => hgt h.2
    _ = (∑ k ∈ Finset.range (i.val + 1), if h : k < S * w then A ⟨k, h⟩ else (0 : ZMod 2)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k < i.val + 1 := Finset.mem_range.mp hk
        have hkn : k < S * w := hki.trans_le i.isLt
        rw [dite_eq_left ⟨hkn, by omega⟩, dite_eq_left hkn]
    _ = prefixParity A i := (prefixParity_eq_sum_range A i).symm

private theorem probes_sumPackedCellsZ2 {cells w limit : ℕ} (m : Mem cells w) :
    ∀ (k : ℕ) (hk : k ≤ cells), (sumPackedCellsZ2 cells w limit k hk).probes m = k
  | 0, _ => by simp [sumPackedCellsZ2]
  | k + 1, hk => by
    simp only [sumPackedCellsZ2, ProbeTree.probes_bind, ProbeTree.probes_map, ProbeTree.probes_read]
    rw [probes_sumPackedCellsZ2 m k (Nat.le_of_succ_le hk)]

/-- Update bit `i` in the first `S ≤ cells` packed `w`-bit words in `2` probes. -/
private def updatePackedCell {cells : ℕ} (S w : ℕ) (hS : S ≤ cells) (hw : 0 < w)
    (i : Fin (S * w)) (b : ZMod 2) : ProbeTree cells w PUnit :=
  let cell : Fin cells := ⟨i.val / w, (div_lt_of_fin_mul i).trans_le hS⟩
  ProbeTree.read cell >>= fun cur =>
    (fun _ => ()) <$> ProbeTree.write cell (setBitWord cur (i.val % w) (Nat.mod_lt _ hw) b)

private theorem run_updatePackedCell {cells S w : ℕ} (hS : S ≤ cells) (hw : 0 < w)
    (m : Mem cells w) (A : Fin (S * w) → ZMod 2) (hrep : PackedRep S w hS A m)
    (i : Fin (S * w)) (b : ZMod 2) :
    PackedRep S w hS (Function.update A i b)
      ((updatePackedCell S w hS hw i b).run m).2 ∧
    (updatePackedCell S w hS hw i b).probes m = 2 ∧
    ∀ c : Fin cells, S ≤ c.val →
      ((updatePackedCell S w hS hw i b).run m).2 c = m c := by
  let cell : Fin cells := ⟨i.val / w, (div_lt_of_fin_mul i).trans_le hS⟩
  have hcell_lt : cell.val < S := div_lt_of_fin_mul i
  have hrun :
      ((updatePackedCell S w hS hw i b).run m).2 =
        Function.update m cell (setBitWord (m cell) (i.val % w) (Nat.mod_lt _ hw) b) := by
    simp [updatePackedCell, cell]
  have hpr : (updatePackedCell S w hS hw i b).probes m = 2 := by
    simp [updatePackedCell]
  refine ⟨?_, hpr, ?_⟩
  · intro j
    rw [hrun]
    let cellj : Fin cells := ⟨j.val / w, (div_lt_of_fin_mul j).trans_le hS⟩
    by_cases hdiv : j.val / w = i.val / w
    · have hceq : cellj = cell := Fin.ext hdiv
      change bitOf (Function.update m cell _ cellj).toNat (j.val % w) = Function.update A i b j
      rw [hceq, Function.update_self, bitOf_setBitWord]
      by_cases hmod : j.val % w = i.val % w
      · have hji : j = i := by
          apply Fin.ext
          have hj := Nat.div_add_mod j.val w
          have hi := Nat.div_add_mod i.val w
          rw [hdiv, hmod] at hj
          omega
        subst hji
        simp
      · have hne : j ≠ i := fun h => hmod (by rw [h])
        rw [ite_eq_right hmod, Function.update_of_ne hne, ← hceq]
        exact hrep j
    · have hcne : cellj ≠ cell := fun h => hdiv (congrArg Fin.val h)
      have hne : j ≠ i := fun h => hdiv (by rw [h])
      change bitOf (Function.update m cell _ cellj).toNat (j.val % w) = Function.update A i b j
      rw [Function.update_of_ne hcne, Function.update_of_ne hne]
      exact hrep j
  · intro c hc
    rw [hrun]
    have hcne : c ≠ cell := fun h => by
      have : c.val = cell.val := congrArg Fin.val h
      omega
    exact Function.update_of_ne hcne _ _

/-- Deterministic packed-word `Op (S * w)` scheme storing `S * w` bits in `S` words of `w` bits
(`tu = 2`, `tq = S`). -/
private def directPackedZ2Scheme (S w : ℕ) (hw : 0 < w) :
    Cslib.CellProbe.Scheme (Op (S * w)) Result S w where
  init := zeroMem S w
  step
    | .update i b => updatePackedCell S w le_rfl hw i b
    | .query i => sumPackedCellsZ2 S w i.val S le_rfl

private theorem packedRep_directPackedZ2Scheme (S w : ℕ) (hw : 0 < w) (ops : List (Op (S * w))) :
    PackedRep S w le_rfl (arrayOf ops)
      ((directPackedZ2Scheme S w hw).toIndexed.runSeq ops).2 := by
  have hgen : ∀ (t : ℕ) (m : Mem S w) (A : Fin (S * w) → ZMod 2) (ops : List (Op (S * w))),
      PackedRep S w le_rfl A m →
      PackedRep S w le_rfl (ops.foldl applyOp A)
        (((directPackedZ2Scheme S w hw).toIndexed.runInterval t m ops).2) := by
    intro t m A ops
    induction ops generalizing t m A with
    | nil => intro h; exact h
    | cons o rest ih =>
      intro hrep
      cases o with
      | update i b =>
        simp only [IndexedScheme.runInterval_cons, List.foldl_cons, applyOp]
        exact ih (t + 1) _ _ (run_updatePackedCell le_rfl hw m A hrep i b).1
      | query i =>
        simp only [IndexedScheme.runInterval_cons, List.foldl_cons, applyOp]
        have hq := (sumPackedCellsZ2_prefixParity le_rfl hw m A hrep i).1
        have hm : (((directPackedZ2Scheme S w hw).toIndexed.step t (.query i)).run m).2 = m :=
          congrArg Prod.snd hq
        rw [hm]
        exact ih (t + 1) m A hrep
  exact hgen 0 (zeroMem S w) 0 ops (fun i => by simp [zeroMem, bitOf])

private theorem answersQueries_directPackedZ2Scheme (S w : ℕ) (hw : 0 < w) :
    AnswersQueries (directPackedZ2Scheme S w hw).toIndexed := by
  intro ops i
  have hrep := packedRep_directPackedZ2Scheme S w hw ops
  have hq := (sumPackedCellsZ2_prefixParity le_rfl hw _ _ hrep i).1
  exact congrArg Prod.fst hq

private theorem seqProbes_directPackedZ2Scheme_updates (S w : ℕ) (hw : 0 < w)
    (ops : List (Op (S * w))) (hops : ∀ o ∈ ops, ∃ i b, o = .update i b) :
    (directPackedZ2Scheme S w hw).toIndexed.seqProbes ops ≤ ops.length * 2 := by
  have hgen : ∀ (t : ℕ) (m : Mem S w) (ops : List (Op (S * w))),
      (∀ o ∈ ops, ∃ i b, o = .update i b) →
      (directPackedZ2Scheme S w hw).toIndexed.probesInterval t m ops ≤ ops.length * 2 := by
    intro t m ops
    induction ops generalizing t m with
    | nil => intro _; simp
    | cons o rest ih =>
      intro h
      obtain ⟨i, b, rfl⟩ := h o List.mem_cons_self
      have hpr : ((directPackedZ2Scheme S w hw).toIndexed.step t (.update i b)).probes m = 2 := by
        simp [directPackedZ2Scheme, updatePackedCell]
      simp only [IndexedScheme.probesInterval_cons, hpr, List.length_cons, Nat.succ_mul]
      have hrec :=
        ih (t + 1) (((directPackedZ2Scheme S w hw).toIndexed.step t (.update i b)).run m).2
          (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
      omega
  exact hgen 0 (zeroMem S w) ops hops

/-- Initial memory for the `IsCoinFree` seed-dependent randomized packed-word scheme: the first `S`
cells start at `0` and cell `Fin.last S` stores the coin `b` (`0` for `false`, `1` for `true`). -/
private def coinInitMem (S w : ℕ) (hw : 0 < w) (b : Bool) : Mem (S + 1) w :=
  Function.update (zeroMem (S + 1) w) (Fin.last S)
    (BitVec.ofFin ⟨if b then 1 else 0, by
      have h2 : 2 ≤ 2 ^ w := by
        simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw
      split_ifs <;> omega⟩)

/-- Deterministic step trees for the `IsCoinFree` randomized packed-word scheme (`S + 1` cells of
`w` bits). Queries read the random seed cell `Fin.last S` and perform `S + 1` probes on seed `0`
versus `S + 3` probes on seed `≠ 0` (`S + 2` in expectation over `P.init`). -/
private def coinFreePackedStep (S w : ℕ) (hw : 0 < w) :
    (o : Op (S * w)) → ProbeTree (S + 1) w (Result o)
  | .update i b => updatePackedCell S w (Nat.le_succ S) hw i b
  | .query i =>
    ProbeTree.read (Fin.last S) >>= fun coin =>
      if coin.toNat = 0 then
        sumPackedCellsZ2 (S + 1) w i.val S (Nat.le_succ S)
      else
        ProbeTree.read (Fin.last S) >>= fun _ =>
          ProbeTree.read (Fin.last S) >>= fun _ =>
            sumPackedCellsZ2 (S + 1) w i.val S (Nat.le_succ S)

/-- Las Vegas `IsCoinFree` randomized packed-word scheme on `S + 1` cells of `w` bits whose
randomness lives entirely in `init` (uniform coin in cell `Fin.last S`). -/
private noncomputable def coinFreePackedZ2Scheme (S w : ℕ) (hw : 0 < w) :
    Randomized.Scheme (Op (S * w)) Result (S + 1) w where
  init := (Cslib.Probability.PMF.uniformOfFintype Bool).map (coinInitMem S w hw)
  step o := RandProbeTree.ofProbeTree (coinFreePackedStep S w hw o)

private theorem packedRep_coinInitMem (S w : ℕ) (hw : 0 < w) (b : Bool) :
    PackedRep S w (Nat.le_succ S) 0 (coinInitMem S w hw b) := by
  intro i
  have hne : (⟨i.val / w, (div_lt_of_fin_mul i).trans_le (Nat.le_succ S)⟩ : Fin (S + 1)) ≠
      Fin.last S := by
    intro h
    have hlt : i.val / w < S := div_lt_of_fin_mul i
    have heq : i.val / w = S := congrArg Fin.val h
    omega
  simp [coinInitMem, Function.update_of_ne hne, zeroMem, bitOf]

private theorem run_coinFreePackedQuery (S w : ℕ) (hw : 0 < w) (m : Mem (S + 1) w)
    (A : Fin (S * w) → ZMod 2) (hrep : PackedRep S w (Nat.le_succ S) A m)
    (i : Fin (S * w)) :
    (coinFreePackedStep S w hw (.query i)).run m = (prefixParity A i, m) ∧
    (coinFreePackedStep S w hw (.query i)).probes m =
      if (m (Fin.last S)).toNat = 0 then S + 1 else S + 3 := by
  obtain ⟨hrun, hpr⟩ := sumPackedCellsZ2_prefixParity (Nat.le_succ S) hw m A hrep i
  dsimp only [coinFreePackedStep]
  rw [ProbeTree.run_bind, ProbeTree.probes_bind, ProbeTree.run_read, ProbeTree.probes_read]
  dsimp only
  split_ifs with h0
  · exact ⟨hrun, by rw [hpr]; omega⟩
  · rw [ProbeTree.run_bind, ProbeTree.probes_bind, ProbeTree.run_read, ProbeTree.probes_read,
      ProbeTree.run_bind, ProbeTree.probes_bind, ProbeTree.run_read, ProbeTree.probes_read]
    dsimp only
    exact ⟨hrun, by rw [hpr]; omega⟩

private theorem runFrom_coinFreePackedZ2Scheme_aux (S w : ℕ) (hw : 0 < w) (b : Bool)
    (m : Mem (S + 1) w) (A : Fin (S * w) → ZMod 2) (ops : List (Op (S * w)))
    (hrep : PackedRep S w (Nat.le_succ S) A m)
    (hcoin : (m (Fin.last S)).toNat = (if b then 1 else 0)) :
    ∃ (tr : List (Sigma (Result (n := S * w)))) (m' : Mem (S + 1) w) (p : ℕ),
      (coinFreePackedZ2Scheme S w hw).runFrom m ops = PMF.pure ((tr, m'), p) ∧
      PackedRep S w (Nat.le_succ S) (ops.foldl applyOp A) m' ∧
      (m' (Fin.last S)).toNat = (if b then 1 else 0) ∧
      ((∀ o ∈ ops, ∃ i v, o = .update i v) → p ≤ ops.length * 2) := by
  induction ops generalizing m A with
  | nil => exact ⟨[], m, 0, rfl, hrep, hcoin, fun _ => Nat.zero_le _⟩
  | cons o rest ih =>
    cases o with
    | update i v =>
      obtain ⟨hrep1, hpr1, hlast1⟩ := run_updatePackedCell (Nat.le_succ S) hw m A hrep i v
      have hcoin1 : (((updatePackedCell S w (Nat.le_succ S) hw i v).run m).2 (Fin.last S)).toNat =
          (if b then 1 else 0) := by rw [hlast1 (Fin.last S) le_rfl, hcoin]
      obtain ⟨tr, m', p, hrf, hrep', hcoin', hp'⟩ := ih _ _ hrep1 hcoin1
      refine ⟨⟨.update i v, ()⟩ :: tr, m', 2 + p, ?_, hrep', hcoin', ?_⟩
      · rw [Randomized.Scheme.runFrom_cons]
        have hstep : ((coinFreePackedZ2Scheme S w hw).step (.update i v)).run m =
            PMF.pure (((updatePackedCell S w (Nat.le_succ S) hw i v).run m), 2) := by
          dsimp only [coinFreePackedZ2Scheme, coinFreePackedStep]
          rw [RandProbeTree.run_ofProbeTree, hpr1]
        rw [hstep, PMF.pure_bind]
        dsimp only
        rw [hrf, PMF.pure_map]
      · intro hops
        have hrest := hp' fun o' ho' => hops o' (List.mem_cons_of_mem _ ho')
        simp only [List.length_cons, Nat.succ_mul]
        omega
    | query i =>
      obtain ⟨hrun1, hpr1⟩ := run_coinFreePackedQuery S w hw m A hrep i
      obtain ⟨tr, m', p, hrf, hrep', hcoin', _⟩ := ih m A hrep hcoin
      refine ⟨⟨.query i, prefixParity A i⟩ :: tr, m',
        (if (m (Fin.last S)).toNat = 0 then S + 1 else S + 3) + p, ?_, hrep', hcoin', ?_⟩
      · rw [Randomized.Scheme.runFrom_cons]
        have hstep : ((coinFreePackedZ2Scheme S w hw).step (.query i)).run m =
            PMF.pure ((prefixParity A i, m),
              if (m (Fin.last S)).toNat = 0 then S + 1 else S + 3) := by
          dsimp only [coinFreePackedZ2Scheme]
          rw [RandProbeTree.run_ofProbeTree, hrun1, hpr1]
        rw [hstep, PMF.pure_bind]
        dsimp only
        rw [hrf, PMF.pure_map]
      · intro hops
        obtain ⟨_, _, hbad⟩ := hops (.query i) List.mem_cons_self
        cases hbad

private theorem runFrom_coinFreePackedZ2Scheme (S w : ℕ) (hw : 0 < w) (b : Bool)
    (ops : List (Op (S * w))) :
    ∃ (tr : List (Sigma (Result (n := S * w)))) (m' : Mem (S + 1) w) (p : ℕ),
      (coinFreePackedZ2Scheme S w hw).runFrom (coinInitMem S w hw b) ops =
        PMF.pure ((tr, m'), p) ∧
      PackedRep S w (Nat.le_succ S) (arrayOf ops) m' ∧
      (m' (Fin.last S)).toNat = (if b then 1 else 0) ∧
      ((∀ o ∈ ops, ∃ i v, o = .update i v) → p ≤ ops.length * 2) :=
  runFrom_coinFreePackedZ2Scheme_aux S w hw b (coinInitMem S w hw b) 0 ops
    (packedRep_coinInitMem S w hw b) (by simp [coinInitMem])

private theorem answersQueriesRandomized_coinFreePackedZ2Scheme (S w : ℕ) (hw : 0 < w) :
    AnswersQueriesRandomized (coinFreePackedZ2Scheme S w hw) := by
  intro ops i tr htr
  rw [Randomized.Scheme.runSeq] at htr
  have hinit : (coinFreePackedZ2Scheme S w hw).init =
      (Cslib.Probability.PMF.uniformOfFintype Bool).map (coinInitMem S w hw) := rfl
  rw [hinit, PMF.bind_map, PMF.map_bind, PMF.mem_support_bind_iff] at htr
  obtain ⟨b, _, htrb⟩ := htr
  dsimp only [Function.comp_def] at htrb
  obtain ⟨tr₁, m₁, p₁, hrf₁, hrep₁, _, _⟩ := runFrom_coinFreePackedZ2Scheme S w hw b ops
  obtain ⟨hrunq, _⟩ := run_coinFreePackedQuery S w hw m₁ (arrayOf ops) hrep₁ i
  have hmap_eq :
      (((coinFreePackedZ2Scheme S w hw).runFrom (coinInitMem S w hw b) (ops ++ [.query i])).map
          (fun x => (x.1.1, x.2))).map Prod.fst =
        (((coinFreePackedZ2Scheme S w hw).runFrom (coinInitMem S w hw b) (ops ++ [.query i])).map
          Prod.fst).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [hmap_eq, Randomized.Scheme.runFrom_append_fst, hrf₁, PMF.pure_map, PMF.pure_bind] at htrb
  dsimp only at htrb
  rw [Randomized.Scheme.runFrom_cons_fst] at htrb
  simp only [coinFreePackedZ2Scheme, RandProbeTree.run_ofProbeTree, hrunq,
    Randomized.Scheme.runFrom_nil, PMF.pure_map, PMF.pure_bind, PMF.mem_support_pure_iff] at htrb
  subst htrb
  simp

private theorem expectedStepProbes_coinFreePackedZ2Scheme (S w : ℕ) (hw : 0 < w)
    (ops : List (Op (S * w))) (i : Fin (S * w)) :
    (coinFreePackedZ2Scheme S w hw).expectedStepProbes ops (.query i) =
      ((S + 2 : ℕ) : ℝ≥0∞) := by
  unfold Randomized.Scheme.expectedStepProbes
  have hinit : (coinFreePackedZ2Scheme S w hw).init =
      (Cslib.Probability.PMF.uniformOfFintype Bool).map (coinInitMem S w hw) := rfl
  rw [hinit, PMF.bind_map, Cslib.Probability.PMF.tsum_bind_mul]
  have hterm : ∀ b : Bool,
      (∑' tm, ((coinFreePackedZ2Scheme S w hw).runFrom (coinInitMem S w hw b) ops).map Prod.fst tm *
        ((coinFreePackedZ2Scheme S w hw).step (.query i)).expectedProbes tm.2) =
      if b then ((S + 3 : ℕ) : ℝ≥0∞) else ((S + 1 : ℕ) : ℝ≥0∞) := by
    intro b
    obtain ⟨tr, m', p, hrf, hrep, hcoin, _⟩ := runFrom_coinFreePackedZ2Scheme S w hw b ops
    rw [hrf, PMF.pure_map, tsum_eq_single (tr, m') (fun x hx => by simp [PMF.pure_apply, hx])]
    simp only [PMF.pure_apply_self, one_mul, coinFreePackedZ2Scheme,
      RandProbeTree.expectedProbes_ofProbeTree]
    obtain ⟨_, hpr⟩ := run_coinFreePackedQuery S w hw m' (arrayOf ops) hrep i
    rw [hpr, hcoin]
    cases b <;> simp
  simp only [Function.comp_def, hterm, tsum_fintype, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  rw [← mul_add, ← Nat.cast_add, show (S + 3) + (S + 1) = 2 * (S + 2) by omega, Nat.cast_mul,
    Nat.cast_ofNat, ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]

/-! ### Concrete witnesses -/

example :
    fsAnswer (β := 4) (L := 2) (⟨5, by decide⟩ : Fin (4 ^ 2))
      (fun i : Fin (4 ^ 2) => if i.val % 3 = 0 then (1 : ZMod 2) else 0)
      ⟨15, by decide⟩ = 0 := by
  decide

/-- Unconditional hypothesis-free witness discharging all premises of `log_le_of_amortized_word`
for `w = 16`, `S = 2 ^ 12 ≤ 2 ^ 16`, `n = 2 ^ 16`, `tu = 2`, `tq = 2 ^ 12` via
`directPackedZ2Scheme (2 ^ 12) 16`. -/
public theorem witness_log_le_of_amortized_word :
    ∃ (D : IndexedScheme (Op (2 ^ 12 * 16)) Result (2 ^ 12) 16),
      AnswersQueries D ∧ 1 ≤ 1024 * 2 ^ 12 := by
  let D := (directPackedZ2Scheme (2 ^ 12) 16 (by norm_num)).toIndexed
  refine ⟨D, answersQueries_directPackedZ2Scheme (2 ^ 12) 16 (by norm_num), ?_⟩
  have h := log_le_of_amortized_word (tu := 2) (tq := 2 ^ 12) D
    (answersQueries_directPackedZ2Scheme (2 ^ 12) 16 (by norm_num))
    (by norm_num)
    (seqProbes_directPackedZ2Scheme_updates (2 ^ 12) 16 (by norm_num))
    (fun ops _ i => by
      dsimp only [D, directPackedZ2Scheme, Scheme.toIndexed]
      rw [probes_sumPackedCellsZ2])
  have hlog : 1 ≤ Nat.log (max 32 (32 * 2 * (2 * 16 + 1))) (2 ^ 12 * 16) :=
    Nat.log_pos (by norm_num) (by norm_num)
  exact hlog.trans h

/-- Unconditional hypothesis-free witness discharging all premises of `log_le_of_randomized_word`
on the `IsCoinFree` randomized packed-word scheme `coinFreePackedZ2Scheme (2 ^ 12) 16`
(`w = 16`, `S = 2 ^ 12 + 1 ≤ 2 ^ 16`, `n = 2 ^ 16`, `tu = 2`, `tq = 2 ^ 12 + 2`).
Simultaneously verifies that a bad-seed memory takes `2 ^ 12 + 3` query probes (`> tq`),
exercising the seed-averaged `expectedStepProbes` hypothesis. -/
public theorem witness_log_le_of_randomized_word :
    ∃ (P : Randomized.Scheme (Op (2 ^ 12 * 16)) Result (2 ^ 12 + 1) 16)
      (mBad : Mem (2 ^ 12 + 1) 16),
      AnswersQueriesRandomized P ∧
      ((P.step (.query ⟨0, by norm_num⟩)).expectedProbes mBad = ((2 ^ 12 + 3 : ℕ) : ℝ≥0∞)) ∧
      1 ≤ 2048 * (2 ^ 12 + 2) := by
  let P := coinFreePackedZ2Scheme (2 ^ 12) 16 (by norm_num)
  have hP := answersQueriesRandomized_coinFreePackedZ2Scheme (2 ^ 12) 16 (by norm_num)
  have hbad :
      (P.step (.query ⟨0, by norm_num⟩)).expectedProbes
        (coinInitMem (2 ^ 12) 16 (by norm_num) true) = ((2 ^ 12 + 3 : ℕ) : ℝ≥0∞) := by
    dsimp only [P, coinFreePackedZ2Scheme]
    rw [RandProbeTree.expectedProbes_ofProbeTree]
    obtain ⟨_, hpr⟩ := run_coinFreePackedQuery (2 ^ 12) 16 (by norm_num) _ 0
      (packedRep_coinInitMem (2 ^ 12) 16 (by norm_num) true) ⟨0, by norm_num⟩
    rw [hpr]
    simp [coinInitMem]
  refine ⟨P, coinInitMem (2 ^ 12) 16 (by norm_num) true, hP, hbad, ?_⟩
  have htu : ∀ ops : List (Op (2 ^ 12 * 16)), (∀ o ∈ ops, ∃ i b, o = .update i b) →
      P.expectedSeqProbes ops ≤ ((ops.length * 2 : ℕ) : ℝ≥0∞) := by
    intro ops hops
    rw [Randomized.Scheme.expectedSeqProbes_eq_init_tsum]
    have hinit : P.init =
        (Cslib.Probability.PMF.uniformOfFintype Bool).map
          (coinInitMem (2 ^ 12) 16 (by norm_num)) :=
      rfl
    rw [hinit, Cslib.Probability.PMF.tsum_map_mul]
    refine Cslib.Probability.PMF.tsum_mul_le_of_support _ fun b _ => ?_
    obtain ⟨tr, m', p, hrf, _, _, hp⟩ :=
      runFrom_coinFreePackedZ2Scheme (2 ^ 12) 16 (by norm_num) b ops
    unfold Randomized.Scheme.expectedProbesFrom
    rw [hrf, tsum_eq_single ((tr, m'), p) (fun x hx => by simp [PMF.pure_apply, hx])]
    simp only [PMF.pure_apply_self, one_mul]
    exact Nat.cast_le.mpr (hp hops)
  have h := log_le_of_randomized_word (tu := 2) (tq := 2 ^ 12 + 2) P hP (by norm_num) htu
    (fun ops _ i => (expectedStepProbes_coinFreePackedZ2Scheme (2 ^ 12) 16 (by norm_num) ops i).le)
  have hlog : 1 ≤ Nat.log (max 32 (64 * 2 * (2 * 16 + 1))) (2 ^ 12 * 16) :=
    Nat.log_pos (by norm_num) (by norm_num)
  exact hlog.trans h

/-- Unconditional hypothesis-free witness discharging all premises of
`log_le_of_prefixSums_det_stateTransitionImpl` on `directArrayZ2Impl (2 ^ 16)`. -/
public theorem witness_log_le_of_prefixSums_det_stateTransitionImpl :
    ∃ (P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2))
        (PrefixSums.Op.Result (ZMod 2)) (2 ^ 16) 1)
      (C : Cslib.DataStructure.CellProbe.StateTransitionImpl
        (PrefixSums.spec (ZMod 2)) P (List.replicate (2 ^ 16) 0)),
      C.initPotential = 0 ∧ 1 ≤ 1024 * 2 ^ 16 := by
  refine ⟨directArrayZ2Scheme (2 ^ 16), directArrayZ2Impl (2 ^ 16), rfl, ?_⟩
  have h := log_le_of_prefixSums_det_stateTransitionImpl (n := 2 ^ 16) (c := 16) (tu := 2)
    (tq := 2 ^ 16) (by norm_num) (directArrayZ2Impl (2 ^ 16))
    (fun _ _ _ _ => le_rfl) (fun ops _ len _ _ => by
      dsimp only [directArrayZ2Scheme]
      rw [probes_sumFirstCellsZ2]
      exact Nat.min_le_right _ _)
  have hlog : 1 ≤ Nat.log (max 32 (32 * (0 + 2) * ((16 + 1) * 1 + 1))) (2 ^ 16) :=
    Nat.log_pos (by norm_num) (by norm_num)
  have hinit : (directArrayZ2Impl (2 ^ 16)).initPotential = 0 := rfl
  rw [hinit] at h
  exact hlog.trans h

private theorem expectedStepProbes_directArrayZ2Scheme_le (n : ℕ)
    (ops : List (PrefixSums.Op (ZMod 2))) (len : ℕ) :
    (Cslib.CellProbe.Randomized.Scheme.ofDeterministic (directArrayZ2Scheme n)).expectedStepProbes
      ops (.sum len) ≤ (n : ℝ≥0∞) :=
  Cslib.CellProbe.Randomized.Scheme.expectedStepProbes_le_of_forall _ ops (.sum len) fun m => by
    dsimp only [directArrayZ2Scheme, Cslib.CellProbe.Randomized.Scheme.ofDeterministic]
    rw [RandProbeTree.expectedProbes_ofProbeTree, probes_sumFirstCellsZ2 m]
    exact Nat.cast_le.mpr (Nat.min_le_right _ _)

/-- Unconditional hypothesis-free witness discharging all premises of
`log_le_of_prefixSums_rand_stateTransitionImpl` via `(directArrayZ2Impl (2 ^ 16)).toRandomized`. -/
public theorem witness_log_le_of_prefixSums_rand_stateTransitionImpl :
    ∃ (P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
        (PrefixSums.Op.Result (ZMod 2)) (2 ^ 16) 1)
      (C : Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl
        (PrefixSums.spec (ZMod 2)) P (List.replicate (2 ^ 16) 0)),
      C.initPotential = 0 ∧ 1 ≤ 2048 * 2 ^ 16 := by
  refine ⟨_, (directArrayZ2Impl (2 ^ 16)).toRandomized, rfl, ?_⟩
  have h := log_le_of_prefixSums_rand_stateTransitionImpl (n := 2 ^ 16) (c := 16) (tu := 2)
    (tq := 2 ^ 16) (by norm_num) (directArrayZ2Impl (2 ^ 16)).toRandomized
    (fun _ _ _ _ => le_rfl)
    (fun ops _ len _ _ => expectedStepProbes_directArrayZ2Scheme_le (2 ^ 16) ops len)
  have hlog : 1 ≤ Nat.log (max 32 (64 * (0 + 2) * ((16 + 1) * 1 + 1))) (2 ^ 16) :=
    Nat.log_pos (by norm_num) (by norm_num)
  have hinit : (directArrayZ2Impl (2 ^ 16)).toRandomized.initPotential = 0 := rfl
  rw [hinit] at h
  exact hlog.trans h

/-- Unconditional hypothesis-free witness discharging all premises of
`log_le_of_prefixSums_obliviousSequenceImpl` via
`(directArrayZ2Impl (2 ^ 16)).toObliviousSequenceImpl`. -/
public theorem witness_log_le_of_prefixSums_obliviousSequenceImpl :
    ∃ (P : Cslib.CellProbe.Randomized.Scheme (PrefixSums.Op (ZMod 2))
        (PrefixSums.Op.Result (ZMod 2)) (2 ^ 16) 1)
      (C : Cslib.DataStructure.CellProbe.Randomized.ObliviousSequenceImpl
        ((PrefixSums.spec (ZMod 2)).toObliviousSequenceSpec (List.replicate (2 ^ 16) 0)) P),
      C.initPotential = 0 ∧ 1 ≤ 2048 * 2 ^ 16 := by
  let opCh : PrefixSums.Op (ZMod 2) → ℕ
    | .add _ _ => 2
    | .sum _ => 2 ^ 16
  let C := (directArrayZ2Impl (2 ^ 16)).toObliviousSequenceImpl opCh (fun _ o _ => by
    cases o <;> exact le_rfl)
  refine ⟨_, C, rfl, ?_⟩
  have h := log_le_of_prefixSums_obliviousSequenceImpl (n := 2 ^ 16) (c := 16) (tu := 2)
    (tq := 2 ^ 16) (by norm_num) C
    (fun _ _ _ => le_rfl)
    (fun ops _ len _ _ => expectedStepProbes_directArrayZ2Scheme_le (2 ^ 16) ops len)
  have hlog : 1 ≤ Nat.log (max 32 (64 * (0 + 2) * ((16 + 1) * 1 + 1))) (2 ^ 16) :=
    Nat.log_pos (by norm_num) (by norm_num)
  have hinit : C.initPotential = 0 := rfl
  rw [hinit] at h
  exact hlog.trans h

/-! ### Negative / scope witness: buffered `StateTransitionImpl` (`n = 4`) -/

/-- Buffered `n = 4` cell-probe scheme (`9` cells of `1` bit): cells `0..3` store the `ZMod 2`
array, cells `4..7` cache the `4` prefix sums, and cell `8` is a dirty flag. Updates mark cell `8`
dirty (`3` probes); queries read cell `8` and either return the cached prefix sum (`≤ 2` probes) or
flush all `4` cached prefix sums and clear cell `8` (`10` probes, paid by saved potential `8`). -/
private def bufferedPrefix4Scheme :
    Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2)) (PrefixSums.Op.Result (ZMod 2)) 9 1 where
  init := zeroMem 9 1
  step
    | .add pos δ =>
      if h : pos < 4 then
        ProbeTree.read ⟨pos, by omega⟩ >>= fun cur =>
          ProbeTree.write ⟨pos, by omega⟩ (BitVec.ofNat 1 ((cur.toNat : ZMod 2) + δ).val) >>=
            fun _ => (fun _ => ()) <$> ProbeTree.write (8 : Fin 9) 1
      else pure ()
    | .sum len =>
      ProbeTree.read (8 : Fin 9) >>= fun dirty =>
        if dirty = 0 then
          match len with
          | 0 => pure 0
          | 1 => (fun v : BitVec 1 => (v.toNat : ZMod 2)) <$> ProbeTree.read (4 : Fin 9)
          | 2 => (fun v : BitVec 1 => (v.toNat : ZMod 2)) <$> ProbeTree.read (5 : Fin 9)
          | 3 => (fun v : BitVec 1 => (v.toNat : ZMod 2)) <$> ProbeTree.read (6 : Fin 9)
          | _ => (fun v : BitVec 1 => (v.toNat : ZMod 2)) <$> ProbeTree.read (7 : Fin 9)
        else
          ProbeTree.read (0 : Fin 9) >>= fun a0 =>
          ProbeTree.read (1 : Fin 9) >>= fun a1 =>
          ProbeTree.read (2 : Fin 9) >>= fun a2 =>
          ProbeTree.read (3 : Fin 9) >>= fun a3 =>
          let p1 : ZMod 2 := (a0.toNat : ZMod 2)
          let p2 : ZMod 2 := p1 + (a1.toNat : ZMod 2)
          let p3 : ZMod 2 := p2 + (a2.toNat : ZMod 2)
          let p4 : ZMod 2 := p3 + (a3.toNat : ZMod 2)
          ProbeTree.write (4 : Fin 9) (BitVec.ofNat 1 p1.val) >>= fun _ =>
          ProbeTree.write (5 : Fin 9) (BitVec.ofNat 1 p2.val) >>= fun _ =>
          ProbeTree.write (6 : Fin 9) (BitVec.ofNat 1 p3.val) >>= fun _ =>
          ProbeTree.write (7 : Fin 9) (BitVec.ofNat 1 p4.val) >>= fun _ =>
          ProbeTree.write (8 : Fin 9) 0 >>= fun _ =>
          pure (match len with | 0 => 0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4)

private def bufferedPrefix4Rep (s : List (ZMod 2)) (m : Mem 9 1) : Prop :=
  s.length = 4 ∧
  (∀ i : Fin 4, s.getD i.val 0 = ((m ⟨i.val, by omega⟩).toNat : ZMod 2)) ∧
  (m (8 : Fin 9) = 0 →
    ∀ i : Fin 4, (s.take (i.val + 1)).sum = ((m ⟨4 + i.val, by omega⟩).toNat : ZMod 2))

private def bufferedPrefix4Charge : List (ZMod 2) → PrefixSums.Op (ZMod 2) → ℕ
  | _, .add _ _ => 11
  | _, .sum _ => 2

private theorem bufferedPrefix4_step_exec (s : List (ZMod 2)) (m : Mem 9 1)
    (o : PrefixSums.Op (ZMod 2)) (hrep : bufferedPrefix4Rep s m)
    (_ : (PrefixSums.spec (ZMod 2)).valid s o) :
    ((bufferedPrefix4Scheme.step o).run m).1 = ((PrefixSums.spec (ZMod 2)).stepFn s o).2 ∧
    bufferedPrefix4Rep ((PrefixSums.spec (ZMod 2)).stepFn s o).1
      ((bufferedPrefix4Scheme.step o).run m).2 ∧
    (bufferedPrefix4Scheme.step o).probes m +
        (if ((bufferedPrefix4Scheme.step o).run m).2 (8 : Fin 9) = 0 then 0 else 8) ≤
      bufferedPrefix4Charge s o +
        (if m (8 : Fin 9) = 0 then 0 else 8) := by
  obtain ⟨hlen, harr, hcache⟩ := hrep
  cases o with
  | add pos δ =>
    dsimp only [bufferedPrefix4Scheme, bufferedPrefix4Charge, PrefixSums.spec,
      StateTransitionSpec.stepFn, PrefixSums.step]
    by_cases hpos : pos < 4
    · simp only [hpos, ↓reduceDIte, ProbeTree.run_bind, ProbeTree.probes_bind, ProbeTree.run_read,
        ProbeTree.probes_read, ProbeTree.run_write, ProbeTree.probes_write, ProbeTree.run_map,
        ProbeTree.probes_map, bufferedPrefix4Rep, Function.update_self]
      refine ⟨trivial, ⟨by simp [hlen], fun i => ?_, fun h8 => by cases h8⟩, by
        split_ifs <;> omega⟩
      have hne8 : (⟨i.val, by omega⟩ : Fin 9) ≠ 8 := fun h => by
        have hv := congrArg Fin.val h
        simp at hv
        omega
      rw [PrefixSums.getD_addAt s δ (by omega) i.val, Function.update_of_ne hne8]
      by_cases hi : i.val = pos
      · rw [show (⟨i.val, by omega⟩ : Fin 9) = ⟨pos, by omega⟩ from Fin.ext hi,
          Function.update_self]
        simp only [hi, ↓reduceIte, BitVec.toNat_ofNat, pow_one,
          Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val, harr ⟨pos, hpos⟩]
      · simp only [hi, ↓reduceIte, Function.update_of_ne (show (⟨i.val, by omega⟩ : Fin 9) ≠
          ⟨pos, by omega⟩ from fun h => hi (congrArg Fin.val h)), harr i]
    · simp only [hpos, ↓reduceDIte, ProbeTree.run_pure, ProbeTree.probes_pure]
      rw [PrefixSums.addAt_of_length_le δ (by omega)]
      exact ⟨trivial, ⟨hlen, harr, hcache⟩, by omega⟩
  | sum len =>
    simp only [bufferedPrefix4Scheme, bufferedPrefix4Charge, PrefixSums.spec,
      StateTransitionSpec.stepFn, PrefixSums.step, ProbeTree.run_bind, ProbeTree.probes_bind,
      ProbeTree.run_read, ProbeTree.probes_read]
    by_cases hclean : m (8 : Fin 9) = 0
    · simp only [hclean, ↓reduceIte]
      rcases len with _ | _ | _ | _ | len'
      · simp only [ProbeTree.run_pure, ProbeTree.probes_pure, List.take_zero, List.sum_nil,
          hclean, ↓reduceIte]
        exact ⟨trivial, ⟨hlen, harr, hcache⟩, by omega⟩
      · exact ⟨by simpa using (hcache hclean 0).symm, ⟨hlen, harr, hcache⟩, by simp [hclean]⟩
      · exact ⟨by simpa using (hcache hclean 1).symm, ⟨hlen, harr, hcache⟩, by simp [hclean]⟩
      · exact ⟨by simpa using (hcache hclean 2).symm, ⟨hlen, harr, hcache⟩, by simp [hclean]⟩
      · have htake4 : s.take (len' + 4) = s.take 4 := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        exact ⟨by simpa [htake4] using (hcache hclean 3).symm,
          ⟨hlen, harr, hcache⟩, by simp [hclean]⟩
    · rcases s with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
      have h0 : ((m (0 : Fin 9)).toNat : ZMod 2) = x0 := (harr ⟨0, by omega⟩).symm
      have h1 : ((m (1 : Fin 9)).toNat : ZMod 2) = x1 := (harr ⟨1, by omega⟩).symm
      have h2 : ((m (2 : Fin 9)).toNat : ZMod 2) = x2 := (harr ⟨2, by omega⟩).symm
      have h3 : ((m (3 : Fin 9)).toNat : ZMod 2) = x3 := (harr ⟨3, by omega⟩).symm
      simp only [hclean, ↓reduceIte, ProbeTree.run_bind, ProbeTree.probes_bind,
        ProbeTree.run_read, ProbeTree.probes_read, ProbeTree.run_write, ProbeTree.probes_write,
        ProbeTree.run_pure, ProbeTree.probes_pure, bufferedPrefix4Rep, Function.update_self,
        h0, h1, h2, h3]
      refine ⟨by rcases len with _ | _ | _ | _ | len' <;> simp [add_assoc],
        ⟨rfl, fun i => by fin_cases i <;> simp [h0, h1, h2, h3], fun _ i => by
          fin_cases i <;>
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt _), add_assoc]⟩,
        by omega⟩

private def bufferedPrefix4Impl :
    Cslib.DataStructure.CellProbe.StateTransitionImpl
      (PrefixSums.spec (ZMod 2)) bufferedPrefix4Scheme (List.replicate 4 0) :=
  Cslib.DataStructure.CellProbe.StateTransitionImpl.ofFn
    bufferedPrefix4Rep
    bufferedPrefix4Charge
    ⟨rfl, fun i => by fin_cases i <;> decide, fun _ i => by fin_cases i <;> decide⟩
    (fun m => if m (8 : Fin 9) = 0 then 0 else 8) 0 (by simp [bufferedPrefix4Scheme, zeroMem])
    bufferedPrefix4_step_exec

/-- Scope witness separating amortized `.sum` charge from unamortized post-update single-query
probe counts: on `n = 4`, `bufferedPrefix4Impl` has zero initial potential, `.add` charge `11`,
and `.sum` charge `2`, yet after the single in-bounds update `[.add 0 1]` its `.sum 4` query
performs `10` probes (`2 < 10`), so the `htq` hypothesis of
`log_le_of_prefixSums_det_stateTransitionImpl` fails at `tq = C.charge _ (.sum _) = 2`. -/
public theorem witness_buffered_sum_charge_lt_postUpdate_probes :
    ∃ (P : Cslib.CellProbe.Scheme (PrefixSums.Op (ZMod 2))
        (PrefixSums.Op.Result (ZMod 2)) 9 1)
      (C : Cslib.DataStructure.CellProbe.StateTransitionImpl
        (PrefixSums.spec (ZMod 2)) P (List.replicate 4 0))
      (ops : List (PrefixSums.Op (ZMod 2))),
      C.initPotential = 0 ∧
      (∀ s pos δ, pos < 4 → C.charge s (.add pos δ) ≤ 11) ∧
      (∀ s len, C.charge s (.sum len) = 2) ∧
      (∀ o ∈ ops, ∃ pos δ, pos < 4 ∧ o = .add pos δ) ∧
      C.charge ((PrefixSums.spec (ZMod 2)).run (List.replicate 4 0) ops).1 (.sum 4) <
        (P.step (.sum 4)).probes (P.runSeq ops).2 ∧
      ¬ (∀ len, 1 ≤ len → len ≤ 4 → (P.step (.sum len)).probes (P.runSeq ops).2 ≤ 2) := by
  refine ⟨bufferedPrefix4Scheme, bufferedPrefix4Impl, [.add 0 1], rfl,
    fun _ _ _ _ => le_rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro o ho
    simp only [List.mem_singleton] at ho
    exact ⟨0, 1, by omega, ho⟩
  · change 2 < (bufferedPrefix4Scheme.step (.sum 4)).probes
      (bufferedPrefix4Scheme.runSeq [.add 0 1]).2
    decide
  · intro hle
    have h10 : (bufferedPrefix4Scheme.step (.sum 4)).probes
        (bufferedPrefix4Scheme.runSeq [.add 0 1]).2 = 10 := by decide
    have h4 := hle 4 (by omega) le_rfl
    omega

end CslibFrontierTests.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized
