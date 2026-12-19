/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import Mathlib.Data.Nat.BitIndices
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree
import Mathlib.Tactic.FinCases

/-!
# Concrete Four-Russians BitOp Witnesses and Non-Vacuity Separations

Provides concrete bit operations (`popcountBitOp`, `countZerosBitOp`), positive compatibility and
1-round parallel reducibility certificates (`popcountBitOp_lookupTableCompatible`,
`popcountBitOp_nonAdaptiveFriendly`, `countZerosBitOp_lookupTableCompatible`), and a
super-exponential non-compatible separation (`superexp_not_lookupTableCompatible`). Here
`popcountBitOp` matches `Cslib.DataStructure.Dictionary.KickTree.FourRussians.popcount`
(`CslibFrontier/DataStructure/Dictionary/KickTree/Metadata.lean`), while keeping
`Computability/WordRAM/FourRussians/` free of `DataStructure.Dictionary` imports to avoid layer
inversion.

## Main definitions

* `Cslib.WordRAM.FourRussians.popcountBitOp`: number of `1`-bits in the low `k` bits of `x`.
* `Cslib.WordRAM.FourRussians.countZerosBitOp`: number of `0`-bits in the low `k` bits of `x`.

## Main results

* `Cslib.WordRAM.FourRussians.popcountBitOp_le`,
  `Cslib.WordRAM.FourRussians.popcount_mod_add`,
  `Cslib.WordRAM.FourRussians.popcount_split`: range bound and radix-split identities for
  `popcountBitOp`.
* `Cslib.WordRAM.FourRussians.popcountBitOp_lookupTableCompatible`,
  `Cslib.WordRAM.FourRussians.popcountBitOp_nonAdaptiveFriendly`: positive compatibility and
  1-round parallel reducibility certificates for `popcountBitOp`.
* `Cslib.WordRAM.FourRussians.countZerosBitOp_lookupTableCompatible`: compatibility certificate
  for `countZerosBitOp`.
* `Cslib.WordRAM.FourRussians.superexp_not_lookupTableCompatible`: non-vacuity separation proving
  `fun k _ => 2 ^ (k * k)` is not `LookupTableCompatible`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

/-! ## Pure `BitOp` definitions and arithmetic decompositions -/

/-- Number of `1`-bits among the low `k` bits of `x : Fin (2 ^ k)`. -/
@[expose] def popcountBitOp : BitOp :=
  fun _ x => x.val.bitIndices.length

/-- Number of `0`-bits among the low `k` bits of `x : Fin (2 ^ k)`. -/
@[expose] def countZerosBitOp : BitOp :=
  fun k x => k - x.val.bitIndices.length

private theorem popcount_mod_eq_sum (k x : ℕ) :
    (x % 2 ^ k).bitIndices.length = (Finset.range k).sum fun j => (x.testBit j).toNat := by
  rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.mod_lt x (Nat.two_pow_pos k))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp hj), Bool.true_and]

private theorem popcount_mod_le (k x : ℕ) : (x % 2 ^ k).bitIndices.length ≤ k := by
  rw [popcount_mod_eq_sum]
  calc (Finset.range k).sum (fun j => (x.testBit j).toNat)
      ≤ (Finset.range k).sum (fun _ => 1) :=
        Finset.sum_le_sum fun j _ => by cases x.testBit j <;> decide
    _ = k := by simp

/-- The `k`-bit popcount of any `x : Fin (2 ^ k)` is at most `k`. -/
theorem popcountBitOp_le (k : ℕ) (x : Fin (2 ^ k)) : popcountBitOp k x ≤ k := by
  rw [popcountBitOp, ← Nat.mod_eq_of_lt x.isLt]
  exact popcount_mod_le k x.val

private theorem popcount_mod_succ (k x : ℕ) :
    (x % 2 ^ (k + 1)).bitIndices.length =
      (x &&& 1) + ((x >>> 1) % 2 ^ k).bitIndices.length := by
  rw [popcount_mod_eq_sum, popcount_mod_eq_sum, Finset.sum_range_succ']
  have h0 : (x.testBit 0).toNat = x &&& 1 := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    cases Nat.mod_two_eq_zero_or_one x with
    | inl h => simp [h]
    | inr h => simp [h]
  have htail : (Finset.range k).sum (fun j => (x.testBit (j + 1)).toNat) =
      (Finset.range k).sum (fun j => ((x >>> 1).testBit j).toNat) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.testBit_shiftRight, Nat.add_comm 1 j]
  rw [h0, htail, Nat.add_comm]

/-- Additive split of `(x % 2 ^ (a + b)).bitIndices.length` across `a` and `b` bits. -/
theorem popcount_mod_add (a b x : ℕ) :
    (x % 2 ^ (a + b)).bitIndices.length =
      (x % 2 ^ a).bitIndices.length + ((x / 2 ^ a) % 2 ^ b).bitIndices.length := by
  rw [popcount_mod_eq_sum, popcount_mod_eq_sum, popcount_mod_eq_sum, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-! ## `LookupTableCompatible` certificates for `popcountBitOp` and `countZerosBitOp` -/

private def popcountBodyCode : Code .exact 7 :=
  .seq (.op (Op.exactBin .and 3 1 4))
    (.seq (.op (Op.exactBin .add 2 2 3))
      (.seq (.op (Op.exactBin .shiftRight 1 1 4))
        (.op (Op.exactBin .sub 0 0 4))))

private def popcountCode : Code .exact 7 :=
  .seq (.op (.const 4 1))
    (.seq (.op (.load 0 4))
      (.seq (.op (.const 3 2))
        (.seq (.op (.load 1 3))
          (.seq (.op (.copy 6 0))
            (.seq (.op (.const 2 0))
              (.seq (.op (.const 5 0))
                (.loop (.lt 5 0) popcountBodyCode)))))))

private theorem popcountCode_not_readsWidth : ¬popcountCode.ReadsWidth := by
  simp [popcountCode, popcountBodyCode, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin]

private theorem popcountLoop_exec {w : ℕ} (hw : 4 ≤ w) :
    ∀ k x acc (d : Data 7), d.regs 0 = k → d.regs 1 = x → d.regs 2 = acc →
      d.regs 4 = 1 → d.regs 5 = 0 →
      x < 2 ^ w → acc + (x % 2 ^ k).bitIndices.length < 2 ^ w → k < 2 ^ w →
      ∃ y, ExecWithin w (.loop (.lt 5 0) popcountBodyCode) d y (6 * k + 2) ∧
        y.regs 2 = acc + (x % 2 ^ k).bitIndices.length ∧ y.regs 6 = d.regs 6 := by
  intro k
  induction k with
  | zero =>
    intro x acc d h0 _ h2 _ h5 _ _ _
    have hn : ¬Cond.Holds (.lt 5 0) d := by simp [Cond.Holds, h0, h5]
    refine ⟨d, ExecWithin.loop_exit hn, ?_, rfl⟩
    simp [h2, Nat.mod_one]
  | succ m ih =>
    intro x acc d h0 h1 h2 h4 h5 hx hacc hk
    have hc : Cond.Holds (.lt 5 0) d := by simp [Cond.Holds, h0, h5]
    have hbit_fit : Fits w (x &&& 1) :=
      (show (x &&& 1) < 2 ^ 4 by
        rw [Nat.and_one_is_mod]
        omega).trans_le (Nat.pow_le_pow_right two_pos hw)
    have hsucc := popcount_mod_succ m x
    have hacc1_lt : acc + (x &&& 1) < 2 ^ w := by
      rw [hsucc] at hacc
      omega
    have hshr_fit : Fits w (x >>> 1) := (Nat.div_le_self x 2).trans_lt
      (by simpa [Nat.shiftRight_eq_div_pow] using hx)
    have hm_fit : Fits w m := Nat.lt_of_succ_lt hk
    refine WP.exists_execWithin (WP.loop_iter hc ?_)
    wram_exec [popcountBodyCode, h0, h1, h2, h4]
    · refine Exists.elim
        (ih (x >>> 1) (acc + (x &&& 1)) _ ?_ ?_ ?_ ?_ ?_ hshr_fit (by omega) hm_fit)
        fun y ⟨hy, hy2, hy6⟩ =>
          WP.of_execWithin hy ⟨by omega, by
            rw [hy2, hsucc]
            omega, by simpa [Data.set] using hy6⟩
      all_goals first | rfl | exact h4 | exact h5

private theorem popcountCode_exec (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ y, ExecWithin (4 * (k + 1)) popcountCode (.init [k, x.val]) y (6 * k + 9) ∧
      y.regs 2 = popcountBitOp k x ∧ y.regs 6 = k := by
  let w := 4 * (k + 1)
  have hw4 : 4 ≤ w := by omega
  have h1_fit : Fits w 1 := (by decide : 1 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos hw4)
  have h2_fit : Fits w 2 := (by decide : 2 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos hw4)
  have h0_fit : Fits w 0 := Nat.two_pow_pos _
  have hk_lt : k < 2 ^ w := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hx_lt : x.val < 2 ^ w := x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hm1 : (Data.init (r := 7) [k, x.val]).mem 1 = k := by simp [Data.init_mem_succ]
  have hm2 : (Data.init (r := 7) [k, x.val]).mem 2 = x.val := by simp [Data.init_mem_succ]
  have hsum_lt : 0 + (x.val % 2 ^ k).bitIndices.length < 2 ^ w :=
    (Nat.zero_add _).symm ▸ (popcount_mod_le k x.val).trans_lt hk_lt
  refine WP.exists_execWithin ?_
  wram_exec [popcountCode, hm1, hm2]
  · refine Exists.elim
      (popcountLoop_exec hw4 k x.val 0 _ rfl rfl rfl rfl rfl hx_lt hsum_lt hk_lt)
      fun y ⟨hy, hy2, hy6⟩ => WP.of_execWithin hy
        ⟨by omega, by simpa [popcountBitOp, Nat.mod_eq_of_lt x.isLt] using hy2,
          by simpa [Data.set] using hy6⟩

private theorem six_mul_add_ten_le_pow (k : ℕ) :
    6 * k + 10 ≤ 2 ^ (4 * (k + 1)) := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by omega, pow_add]
    omega

/-- `popcountBitOp` is lookup-table compatible. -/
theorem popcountBitOp_lookupTableCompatible : LookupTableCompatible popcountBitOp := by
  refine LookupTableCompatible.of_exact (c := 4) popcountCode 2 popcountCode_not_readsWidth ?_
  intro k x
  obtain ⟨y, hy, hy2, _⟩ := popcountCode_exec k x
  exact ⟨y, hy.mono (le_trans (by omega) (six_mul_add_ten_le_pow k)), hy2⟩

/-- `countZerosBitOp` is lookup-table compatible. -/
theorem countZerosBitOp_lookupTableCompatible : LookupTableCompatible countZerosBitOp := by
  let code : Code .exact 7 := .seq popcountCode (.op (Op.exactBin .sub 2 6 2))
  have hnw : ¬code.ReadsWidth := fun h => h.elim popcountCode_not_readsWidth fun h => by
    simp [Code.ReadsWidth, Op.ReadsWidth, Op.exactBin] at h
  refine LookupTableCompatible.of_exact (c := 4) code 2 hnw ?_
  intro k x
  have hle : popcountBitOp k x ≤ k := popcountBitOp_le k x
  have hsub : k - popcountBitOp k x < 2 ^ (4 * (k + 1)) := by
    have hk_lt : k < 2 ^ (4 * (k + 1)) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    omega
  obtain ⟨y, hy, hy2, hy6⟩ := popcountCode_exec k x
  refine WP.exists_execWithin ?_
  wram_exec
  refine WP.of_execWithin hy ?_
  wram_exec [hy6, hy2]
  exact ⟨le_trans (by omega) (six_mul_add_ten_le_pow k), by simp [countZerosBitOp, popcountBitOp]⟩

/-! ## `NonAdaptiveFriendly` for `popcountBitOp` -/

private def pcChunkLoop (r : ℕ) : (t : ℕ) → t ≤ r → Code .standard (7 + 3 * r)
  | 0, _ => .skip
  | t + 1, ht =>
    let qK : Fin (7 + 3 * r) := ⟨7 + t, by omega⟩
    let qX : Fin (7 + 3 * r) := ⟨7 + r + t, by omega⟩
    .seq (pcChunkLoop r t (Nat.le_of_lt ht))
      (.seq (.op (.copy qK ⟨3, by omega⟩))
        (.seq (.op (Op.bin .and qX ⟨4, by omega⟩ ⟨5, by omega⟩))
          (.op (Op.bin .shiftRight ⟨4, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩))))

private def pcSplitCode (r : ℕ) : Code .standard (7 + 3 * r) :=
  .seq (.op (.const ⟨2, by omega⟩ r))
    (.seq (.op (Op.bin .div ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩))
      (.seq (.op (.const ⟨6, by omega⟩ 1))
        (.seq (.op (Op.bin .add ⟨3, by omega⟩ ⟨3, by omega⟩ ⟨6, by omega⟩))
          (.seq (.op (.copy ⟨4, by omega⟩ ⟨1, by omega⟩))
            (.seq (.op (Op.bin .shiftLeft ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨3, by omega⟩))
              (.seq (.op (Op.bin .sub ⟨5, by omega⟩ ⟨5, by omega⟩ ⟨6, by omega⟩))
                (pcChunkLoop r r le_rfl)))))))

private def pcCombineAux (r : ℕ) : (t : ℕ) → t ≤ r → Code .standard (7 + 3 * r)
  | 0, _ => .op (.const ⟨2, by omega⟩ 0)
  | t + 1, ht =>
    .seq (pcCombineAux r t (Nat.le_of_lt ht))
      (.op (Op.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨7 + 2 * r + t, by omega⟩))

private theorem pcChunkLoop_reg_nw (r : ℕ) :
    ∀ t (ht : t ≤ r), IsRegOnlyCode (pcChunkLoop r t ht) ∧ ¬(pcChunkLoop r t ht).ReadsWidth
  | 0, _ => ⟨trivial, id⟩
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := pcChunkLoop_reg_nw r t (Nat.le_of_lt ht)
    refine ⟨⟨h1, trivial, trivial, trivial⟩, fun h => by
      simp [pcChunkLoop, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h2] at h⟩

private theorem pcSplitCode_reg_nw (r : ℕ) :
    IsRegOnlyCode (pcSplitCode r) ∧ ¬(pcSplitCode r).ReadsWidth := by
  obtain ⟨h1, h2⟩ := pcChunkLoop_reg_nw r r le_rfl
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, h1⟩, fun h => by
    simp [pcSplitCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h2] at h⟩

private theorem pcCombineAux_reg_nw (r : ℕ) :
    ∀ t (ht : t ≤ r), IsRegOnlyCode (pcCombineAux r t ht) ∧ ¬(pcCombineAux r t ht).ReadsWidth
  | 0, _ => ⟨trivial, id⟩
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := pcCombineAux_reg_nw r t (Nat.le_of_lt ht)
    refine ⟨⟨h1, trivial⟩, fun h => by
      simp [pcCombineAux, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h2] at h⟩

private theorem chunk_width_lt {r L w : ℕ} (hw : max (2 * L) (max r 3) ≤ w) :
    L / r + 1 < w := by
  have hdiv : L / r ≤ L := Nat.div_le_self L r
  omega

private theorem pcChunkLoop_exec {r L w : ℕ} {x : Fin (2 ^ L)}
    (hw : max (2 * L) (max r 3) ≤ w) :
    ∀ t (ht : t ≤ r) (d : Data (7 + 3 * r)),
      d.regs ⟨3, by omega⟩ = L / r + 1 →
      d.regs ⟨4, by omega⟩ = x.val →
      d.regs ⟨5, by omega⟩ = 2 ^ (L / r + 1) - 1 →
      ∃ y, ExecWithin w (pcChunkLoop r t ht) d y (3 * t) ∧
        y.regs ⟨3, by omega⟩ = L / r + 1 ∧
        y.regs ⟨4, by omega⟩ = x.val / 2 ^ (t * (L / r + 1)) ∧
        y.regs ⟨5, by omega⟩ = 2 ^ (L / r + 1) - 1 ∧
        ∀ (j : Fin r), j.val < t →
          y.regs ⟨7 + j.val, by omega⟩ = L / r + 1 ∧
          y.regs ⟨7 + r + j.val, by omega⟩ =
            (x.val / 2 ^ (j.val * (L / r + 1))) % 2 ^ (L / r + 1)
  | 0, _, d, hQ, hCur, hMask => ⟨d, ⟨0, Nat.zero_le _, Cslib.Program.Exec.skip⟩,
      hQ, by simpa using hCur, hMask, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | m + 1, ht, d, hQ, hCur, hMask => by
    obtain ⟨y₁, hex₁, hQ₁, hCur₁, hMask₁, hchunks₁⟩ :=
      pcChunkLoop_exec hw m (Nat.le_of_lt ht) d hQ hCur hMask
    have hpow_fit := Nat.pow_lt_pow_right one_lt_two (chunk_width_lt hw)
    have hmod_fit : Fits w ((x.val / 2 ^ (m * (L / r + 1))) % 2 ^ (L / r + 1)) :=
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans hpow_fit
    have hshr_fit : Fits w (x.val / 2 ^ ((m + 1) * (L / r + 1))) :=
      (Nat.div_le_self _ _).trans_lt (x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    have hdiv_eq : (x.val / 2 ^ (m * (L / r + 1))) >>> (L / r + 1) =
        x.val / 2 ^ ((m + 1) * (L / r + 1)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show m * (L / r + 1) + (L / r + 1) = (m + 1) * (L / r + 1) by ring]
    refine WP.exists_execWithin ?_
    dsimp only [pcChunkLoop]
    wram_call hex₁
    wram_exec [hQ₁, hCur₁, hMask₁, Nat.and_two_pow_sub_one_eq_mod, hdiv_eq]
    refine ⟨by wram_simp [hQ₁], by wram_simp, by wram_simp [hMask₁], fun j hj => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
    · exact ⟨by wram_simp [Fin.ext_iff, heq, hQ₁], by wram_simp [Fin.ext_iff, heq]⟩
    · obtain ⟨hc1, hc2⟩ := hchunks₁ j hlt
      exact ⟨by wram_simp [Fin.ext_iff, show 7 + j.val ≠ 7 + m by omega,
          show 7 + j.val ≠ 7 + r + m by omega, hc1],
        by wram_simp [Fin.ext_iff, show 7 + r + j.val ≠ 7 + m by omega,
          show 7 + r + j.val ≠ 7 + r + m by omega, hc2]⟩

private theorem pcSplitCode_exec {r L w : ℕ} {x : Fin (2 ^ L)}
    (hw : max (2 * L) (max r 3) ≤ w) {d : Data (7 + 3 * r)}
    (hd0 : d.regs ⟨0, by omega⟩ = L) (hd1 : d.regs ⟨1, by omega⟩ = x.val) :
    ∃ y, ExecWithin w (pcSplitCode r) d y (3 * r + 7) ∧
      (∀ (j : Fin r), y.regs ⟨7 + j.val, by omega⟩ = L / r + 1) ∧
      (∀ (j : Fin r), y.regs ⟨7 + r + j.val, by omega⟩ =
        (x.val / 2 ^ (j.val * (L / r + 1))) % 2 ^ (L / r + 1)) := by
  have hr_fit : Fits w r := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have h1_fit : Fits w 1 :=
    (by decide : 1 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hQ_fit : Fits w (L / r) := (Nat.div_le_self L r).trans_lt
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  have hQ1_fit : Fits w (L / r + 1) := (chunk_width_lt hw).trans Nat.lt_two_pow_self
  have hx_fit : Fits w x.val := x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hpow_fit := Nat.pow_lt_pow_right one_lt_two (chunk_width_lt hw)
  have hmask_fit : Fits w (2 ^ (L / r + 1) - 1) := (Nat.sub_le _ 1).trans_lt hpow_fit
  refine WP.exists_execWithin ?_
  wram_exec [pcSplitCode, hd0, hd1, Nat.one_shiftLeft]
  refine WP.name fun d₇ hd₇ => ?_
  obtain ⟨y, hy, _, _, _, hyChunks⟩ := pcChunkLoop_exec (x := x) hw r le_rfl d₇
    (by simp [hd₇, Data.set, Fin.ext_iff]) (by simp [hd₇, Data.set, Fin.ext_iff])
    (by simp [hd₇, Data.set])
  exact WP.of_execWithin hy ⟨by omega, fun j => (hyChunks j j.isLt).1,
    fun j => (hyChunks j j.isLt).2⟩

/-- Additive split of `x.bitIndices.length` into its low `k` bits and remaining high bits. -/
theorem popcount_split (k x : ℕ) :
    (x % 2 ^ k).bitIndices.length + (x / 2 ^ k).bitIndices.length = x.bitIndices.length := by
  have hx : x < 2 ^ x := Nat.lt_two_pow_self
  have hkx : x < 2 ^ (k + x) := hx.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left x k))
  have hdiv : x / 2 ^ k < 2 ^ x := (Nat.div_le_self x _).trans_lt hx
  simpa [Nat.mod_eq_of_lt hkx, Nat.mod_eq_of_lt hdiv] using (popcount_mod_add k x x).symm

private theorem popcount_chunks_eq {r k L : ℕ} (x : Fin (2 ^ L)) (hLk : L ≤ r * k) :
    (Finset.range r).sum (fun j => ((x.val / 2 ^ (j * k)) % 2 ^ k).bitIndices.length) =
      popcountBitOp L x := by
  have hprefix : ∀ t,
      (Finset.range t).sum (fun j => ((x.val / 2 ^ (j * k)) % 2 ^ k).bitIndices.length) +
        (x.val / 2 ^ (t * k)).bitIndices.length = x.val.bitIndices.length := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
      have hdiv : (x.val / 2 ^ (m * k)) / 2 ^ k = x.val / 2 ^ ((m + 1) * k) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show m * k + k = (m + 1) * k by ring]
      rw [Finset.sum_range_succ, Nat.add_assoc, ← hdiv, popcount_split, ih]
  have hzero : x.val / 2 ^ (r * k) = 0 :=
    Nat.div_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right two_pos hLk))
  simpa [popcountBitOp, hzero] using hprefix r

private theorem pcCombineAux_exec {r L w : ℕ} (hw : max (2 * L) (max r 3) ≤ w) (f : ℕ → ℕ)
    (d : Data (7 + 3 * r))
    (hans : ∀ j : Fin r, d.regs ⟨7 + 2 * r + j.val, by omega⟩ = f j.val) :
    ∀ t (ht : t ≤ r), (Finset.range t).sum f ≤ L →
      ∃ y, ExecWithin w (pcCombineAux r t ht) d y (t + 1) ∧
        y.regs ⟨2, by omega⟩ = (Finset.range t).sum f ∧
        ∀ j : Fin r, y.regs ⟨7 + 2 * r + j.val, by omega⟩ = f j.val
  | 0, _, _ => by
    have h0 : Fits w 0 := Nat.two_pow_pos _
    refine WP.exists_execWithin ?_
    wram_exec [pcCombineAux]
    exact ⟨by simp, fun j => by
      wram_simp [Fin.ext_iff, show 7 + 2 * r + j.val ≠ 2 by omega, hans j]⟩
  | m + 1, ht, hsum_le => by
    have hprev_le : (Finset.range m).sum f ≤ L :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono m.le_succ)).trans hsum_le
    obtain ⟨y₁, hy₁, hy2, hyans⟩ := pcCombineAux_exec hw f d hans m (Nat.le_of_lt ht) hprev_le
    have hfit : Fits w ((Finset.range m).sum f + f m) :=
      (Finset.sum_range_succ f m ▸ hsum_le).trans_lt
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    have hy_ans : y₁.regs ⟨7 + 2 * r + m, by omega⟩ = f m := hyans ⟨m, ht⟩
    dsimp only [pcCombineAux]
    refine WP.exists_execWithin ?_
    wram_call hy₁
    wram_exec [hy2, hy_ans]
    exact ⟨(Finset.sum_range_succ f m).symm,
      fun j => by wram_simp [Fin.ext_iff, show 7 + 2 * r + j.val ≠ 2 by omega, hyans j]⟩

/-- `popcountBitOp` is 1-round `NonAdaptiveFriendly`. -/
theorem popcountBitOp_nonAdaptiveFriendly : NonAdaptiveFriendly popcountBitOp := by
  unfold NonAdaptiveFriendly
  refine ⟨2, 1, ![popcountBitOp], by decide, fun i => by
    fin_cases i
    exact popcountBitOp_lookupTableCompatible, fun r hr => ?_⟩
  let qK : Fin r → Fin (7 + 3 * r) := fun j => ⟨7 + j.val, by omega⟩
  let qX : Fin r → Fin (7 + 3 * r) := fun j => ⟨7 + r + j.val, by omega⟩
  let qAns : Fin r → Fin (7 + 3 * r) := fun j => ⟨7 + 2 * r + j.val, by omega⟩
  refine ⟨r, 1, 3 * r + 7, r + 1, max r 3, 7 + 3 * r, fun _ => 0,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, qK, qX, qAns,
    pcSplitCode r, pcCombineAux r r le_rfl, Fin.ne_of_val_ne Nat.zero_ne_one,
    fun j₁ j₂ h => Fin.ext (by simpa [qAns, Fin.ext_iff] using h),
    fun j₁ j₂ => ⟨Fin.ne_of_val_ne (by grind), Fin.ne_of_val_ne (by grind)⟩,
    (pcSplitCode_reg_nw r).1, (pcSplitCode_reg_nw r).2,
    (pcCombineAux_reg_nw r r le_rfl).1, (pcCombineAux_reg_nw r r le_rfl).2,
    fun L w x d hw _ hL hX => ?_⟩
  obtain ⟨y₁, hy₁, hyK, hyX⟩ := pcSplitCode_exec hw hL hX
  have hqueries : ∀ j : Fin r, ∃ _ : y₁.regs (qK j) ≤ L / r + 1,
      ∃ hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j),
        Fits w (popcountBitOp (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩) := fun j =>
    have hlt : y₁.regs (qX j) < 2 ^ y₁.regs (qK j) :=
      (hyK j).symm ▸ (hyX j).symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    ⟨by rw [hyK j], hlt, ((popcountBitOp_le _ ⟨y₁.regs (qX j), hlt⟩).trans_eq (hyK j)).trans_lt
      ((chunk_width_lt hw).trans Nat.lt_two_pow_self)⟩
  refine ⟨y₁, hy₁, hqueries, fun d₂ _ _ hd2 => ?_⟩
  have hsum_eq := popcount_chunks_eq x (Nat.lt_mul_div_succ L hr).le
  have hd2_ans : ∀ j : Fin r, d₂.regs (qAns j) =
      ((x.val / 2 ^ (j.val * (L / r + 1))) % 2 ^ (L / r + 1)).bitIndices.length := fun j => by
    obtain ⟨_, hx, _⟩ := hqueries j
    simpa [popcountBitOp, qX, hyX j] using hd2 j hx
  obtain ⟨y₂, hy₂, hy2_dst, _⟩ :=
    pcCombineAux_exec hw _ d₂ hd2_ans r le_rfl (hsum_eq ▸ popcountBitOp_le L x)
  exact ⟨y₂, hy₂, hy2_dst.trans hsum_eq⟩

/-! ## Non-vacuity separation -/

/-- Super-exponential operations violate the polynomial-in-`2 ^ (c * (k + 1))` output envelope and
cannot be `LookupTableCompatible`. -/
theorem superexp_not_lookupTableCompatible :
    ¬LookupTableCompatible (fun k _ => 2 ^ (k * k)) := by
  intro h
  obtain ⟨c, hc⟩ := h
  have hbad := hc.output_lt (2 * c + 1) ⟨0, Nat.two_pow_pos _⟩
  have hpow : (2 * c + 1) * (2 * c + 1) < c * (2 * c + 1 + 1) :=
    (Nat.pow_lt_pow_iff_right one_lt_two).mp hbad
  nlinarith

end Cslib.WordRAM.FourRussians

end

