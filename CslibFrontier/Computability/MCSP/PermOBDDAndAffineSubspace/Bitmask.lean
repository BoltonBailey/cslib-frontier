/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Tactic.FinsetCard

/-!
# Word-RAM Input Layout, Decider Combinators, and Bitmask Arithmetic

Shared low-level arithmetic, Word-RAM input-layout, and decider-combinator lemmas supporting the
OBDD, affine-subspace, and linear-junta deciders:

* Initial memory readouts for `WordRAM.Data.init (encodeMCSPWords x)`, word-width fit bounds
  (`fits_of_lt_two_pow_add`, `fits_of_le_mul_two_pow_add`, `setup_fits_common`), and memory-frame
  readout helpers (`mem_table_of_frame`, `mem_zero_of_frame`).
* Shared Word-RAM decider hub: protected base-register invariant `MCSPBase`, register-window
  preservation (`regs_eq_range_set`, `regs_eq_range_of_preserves`, `MCSPBase.of_regs_eq`,
  `MCSPBase.st`, `MCSPBase.wr`), `10`-instruction parameter/array-base setup (`mcspSetupCode`,
  `exec_mcspSetupCode`), `3`-instruction threshold-comparison epilogue (`thresholdDecisionCode`,
  `exec_thresholdDecisionCode`), and the early-break bounded counting-loop rule
  (`loop_count_or_break`).
* Bijection between `n`-bit natural-number bitmasks and subsets `Finset (Fin n)` (`maskToFinset`,
  `finsetToMask`), lowest-set-bit clearing (`clear_lowest_bit`), and exact submask enumeration
  (`submaskSet`, `submask_step_spec`).
* Exact `3 ^ n` and `n * 3 ^ n` combinatorial sum identities used to charge the OBDD canonicalizer
  and reduced-node subset-DP loops (`sum_two_pow_sub_card`, `sum_level_submasks_mul_three`).

## Implementation notes

All helper definitions in this module live in `Cslib.MCSP.PermOBDDAndAffineSubspace` and are
imported by the decider and characterization submodules. Bitmask subsets are represented
canonically as `maskToFinset m = univ.filter (m.testBit ·.val)` with inverse
`finsetToMask S = ∑ i ∈ S, 2 ^ i.val`, avoiding repeated `Nat.testBit` case-splitting in Word-RAM
loop invariants.
-/

public section

namespace Cslib.MCSP.PermOBDDAndAffineSubspace

open Cslib.BitString Cslib.WordRAM

/-! ### Word-RAM input layout -/

section InputLayout

variable {r : ℕ}

theorem encodeMCSPWords_length (x : MCSP.Instance) :
    (encodeMCSPWords x).length = 2 ^ x.arity + 2 := by
  simp [encodeMCSPWords]

theorem init_mem_one (x : MCSP.Instance) :
    (Data.init (encodeMCSPWords x) : Data r).mem 1 = x.arity := by
  simp [Data.init, encodeMCSPWords]

theorem init_mem_two (x : MCSP.Instance) :
    (Data.init (encodeMCSPWords x) : Data r).mem 2 = x.threshold := by
  simp [Data.init, encodeMCSPWords]

theorem init_mem_table (x : MCSP.Instance) {j : ℕ} (hj : j < 2 ^ x.arity) :
    (Data.init (encodeMCSPWords x) : Data r).mem (3 + j) = (x.table ⟨j, hj⟩).toNat := by
  have hsub : 3 + j - 1 = j + 2 := by omega
  simp [Data.init, hsub, encodeMCSPWords, hj]

theorem init_mem_of_ge (x : MCSP.Instance) {a : ℕ} (ha : 2 ^ x.arity + 3 ≤ a) :
    (Data.init (encodeMCSPWords x) : Data r).mem a = 0 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have ha0 : a ≠ 0 := by omega
  have hlen : (encodeMCSPWords x).length ≤ a - 1 := encodeMCSPWords_length x ▸ (by omega)
  simp only [Data.init, ha0, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hlen, Option.getD_none]

/-- Any value strictly below `2 ^ k * 2 ^ m` fits in word width `w ≥ m + k`. -/
theorem fits_of_lt_two_pow_add {m k w v : ℕ} (hw : m + k ≤ w) (hv : v < 2 ^ k * 2 ^ m) :
    Fits w v := by
  have hpow : 2 ^ k * 2 ^ m = 2 ^ (m + k) := by rw [pow_add, mul_comm]
  exact fits_iff.mpr (lt_of_lt_of_le (hpow ▸ hv) (Nat.pow_le_pow_right Nat.two_pos hw))

/-- Any value bounded by `c * 2 ^ n + d` with `c + d < 2 ^ k` fits in word width `w ≥ n + k`. -/
theorem fits_of_le_mul_two_pow_add {n k w c d v : ℕ} (hw : n + k ≤ w)
    (hcd : c + d < 2 ^ k) (hv : v ≤ c * 2 ^ n + d) : Fits w v := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact fits_of_lt_two_pow_add hw (by nlinarith)

/-- Read truth-table entry `3 + j` from memory agreeing with `Data.init (encodeMCSPWords x)`
outside a scratch interval `[base, base + k)` starting at or above `2 ^ x.arity + 3`. -/
theorem mem_table_of_frame (x : MCSP.Instance) {mem : ℕ → ℕ} {base k j : ℕ}
    (hbase : 2 ^ x.arity + 3 ≤ base) (hj : j < 2 ^ x.arity)
    (hframe : ∀ a, ¬(base ≤ a ∧ a < base + k) →
      mem a = (Data.init (encodeMCSPWords x) : Data r).mem a) :
    mem (3 + j) = (x.table ⟨j, hj⟩).toNat := by
  rw [hframe (3 + j) (by omega)]
  exact init_mem_table x hj

/-- Read `0` at any address `a ≥ 2 ^ x.arity + 3` outside the written scratch interval
`[base, base + k)` when memory otherwise agrees with `Data.init (encodeMCSPWords x)`. -/
theorem mem_zero_of_frame (x : MCSP.Instance) {mem : ℕ → ℕ} {base k a : ℕ}
    (ha_ge : 2 ^ x.arity + 3 ≤ a) (ha_out : ¬(base ≤ a ∧ a < base + k))
    (hframe : ∀ b, ¬(base ≤ b ∧ b < base + k) →
      mem b = (Data.init (encodeMCSPWords x) : Data r).mem b) :
    mem a = 0 := by
  rw [hframe a ha_out]
  exact init_mem_of_ge x ha_ge

theorem setup_fits_common {n w : ℕ} (hw : n + 4 ≤ w) :
    Fits w 0 ∧ Fits w 1 ∧ Fits w 2 ∧ Fits w 3 ∧ Fits w 4 ∧
      Fits w (2 ^ n) ∧ Fits w (2 ^ n + 4) ∧ Fits w (2 ^ n + 4 + 2 ^ n) :=
  ⟨fits_of_le_mul_two_pow_add (c := 0) (d := 0) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 1) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 2) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 3) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 0) (d := 4) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 1) (d := 0) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 1) (d := 4) hw (by decide) (by omega),
   fits_of_le_mul_two_pow_add (c := 2) (d := 4) hw (by decide) (by omega)⟩

end InputLayout

/-! ### Shared Word-RAM base-register invariant, setup, decision, and search-loop hub -/

section WordRAMDeciderHub

/-- Writing register `j` outside the protected base window `1..k` preserves registers `1..k`. -/
theorem regs_eq_range_set {r k : ℕ} {d : Data r} {j : Fin r} (hj : j.val = 0 ∨ k < j.val)
    (v : ℕ) : ∀ i : Fin r, 1 ≤ i.val → i.val ≤ k → (d.set j v).regs i = d.regs i := by
  intro i h1 h2
  have hne : i ≠ j := fun h => absurd (congrArg Fin.val h) (by omega)
  wram_simp [hne]

/-- Any structured program preserving registers `1..k` agrees on registers `1..k`. -/
theorem regs_eq_range_of_preserves {B : Basis} {r w T k : ℕ} {c : Code B r} {d y : Data r}
    (he : ExecWithin w c d y T) (hpres : ∀ i : Fin r, 1 ≤ i.val → i.val ≤ k → c.Preserves i) :
    ∀ i : Fin r, 1 ≤ i.val → i.val ≤ k → y.regs i = d.regs i :=
  fun i h1 h2 => he.regs_eq (hpres i h1 h2)

/-- Protected MCSP base-register invariant holding constants (`0, 1, 3`), input parameters
(`arity`, `threshold`, `2 ^ arity`), and two contiguous `2 ^ arity`-word scratch-array base
pointers (`2 ^ arity + 4`, `2 * 2 ^ arity + 4`) in registers `1..8`. -/
structure MCSPBase {r : ℕ} (hr : 8 < r) (x : MCSP.Instance) (d : Data r) : Prop where
  /-- Register `1` holds `0`. -/
  zero : d.regs ⟨1, by omega⟩ = 0
  /-- Register `2` holds `1`. -/
  one : d.regs ⟨2, by omega⟩ = 1
  /-- Register `3` holds `3`. -/
  three : d.regs ⟨3, by omega⟩ = 3
  /-- Register `4` holds `x.arity`. -/
  n : d.regs ⟨4, by omega⟩ = x.arity
  /-- Register `5` holds `x.threshold`. -/
  thr : d.regs ⟨5, by omega⟩ = x.threshold
  /-- Register `6` holds `2 ^ x.arity`. -/
  twoN : d.regs ⟨6, by omega⟩ = 2 ^ x.arity
  /-- Register `7` holds the first scratch-array base `2 ^ x.arity + 4`. -/
  base1 : d.regs ⟨7, by omega⟩ = 2 ^ x.arity + 4
  /-- Register `8` holds the second scratch-array base `2 * 2 ^ x.arity + 4`. -/
  base2 : d.regs ⟨8, by omega⟩ = 2 * 2 ^ x.arity + 4

/-- Transport `MCSPBase` across any state agreeing on base registers `1..8`. -/
theorem MCSPBase.of_regs_eq {r : ℕ} {hr : 8 < r} {x : MCSP.Instance} {d y : Data r}
    (hb : MCSPBase hr x d)
    (h : ∀ i : Fin r, 1 ≤ i.val → i.val ≤ 8 → y.regs i = d.regs i) : MCSPBase hr x y where
  zero := (h ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.zero
  one := (h ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.one
  three := (h ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.three
  n := (h ⟨4, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.n
  thr := (h ⟨5, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.thr
  twoN := (h ⟨6, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.twoN
  base1 := (h ⟨7, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.base1
  base2 := (h ⟨8, by omega⟩ (by dsimp; omega) (by dsimp; omega)).trans hb.base2

/-- Updating any register outside `1..8` preserves `MCSPBase`. -/
theorem MCSPBase.st {r : ℕ} {hr : 8 < r} {x : MCSP.Instance} {d : Data r}
    (hb : MCSPBase hr x d) {j : Fin r} (hj : j.val = 0 ∨ 8 < j.val) (v : ℕ) :
    MCSPBase hr x (d.set j v) :=
  hb.of_regs_eq (regs_eq_range_set hj v)

/-- Memory writes preserve `MCSPBase`. -/
theorem MCSPBase.wr {r : ℕ} {hr : 8 < r} {x : MCSP.Instance} {d : Data r}
    (hb : MCSPBase hr x d) (a v : ℕ) : MCSPBase hr x (d.write a v) :=
  hb.of_regs_eq fun _ _ _ => rfl

/-- Shared `10`-instruction Word-RAM setup loading MCSP constants (`0, 1, 3`), parameters
(`arity`, `threshold`, `2 ^ arity`), and two contiguous `2 ^ arity`-word scratch-array bases
(`2 ^ arity + 4`, `2 * 2 ^ arity + 4`) into registers `1..8`, using scratch register `rTmp`. -/
@[expose] def mcspSetupCode {r : ℕ} (hr : 8 < r) (rTmp : Fin r) : Code .standard r :=
  let rZero : Fin r := ⟨1, by omega⟩
  let rOne : Fin r := ⟨2, by omega⟩
  let rThree : Fin r := ⟨3, by omega⟩
  let rN : Fin r := ⟨4, by omega⟩
  let rThr : Fin r := ⟨5, by omega⟩
  let rTwoN : Fin r := ⟨6, by omega⟩
  let rBase1 : Fin r := ⟨7, by omega⟩
  let rBase2 : Fin r := ⟨8, by omega⟩
  ram[
    rZero ← #0;
    rOne ← #1;
    rThree ← #3;
    rN ← *rOne;
    rTmp ← #2;
    rThr ← *rTmp;
    rTwoN ← rOne <<< rN;
    rTmp ← #4;
    rBase1 ← rTwoN + rTmp;
    rBase2 ← rBase1 + rTwoN ]

/-- Execute `mcspSetupCode` on `Data.init (encodeMCSPWords x)` in `10` instructions at any word
width `w ≥ x.arity + 4`, establishing `MCSPBase` and leaving memory unchanged. -/
theorem exec_mcspSetupCode {r w : ℕ} (hr : 8 < r) {rTmp : Fin r} (htmp : 8 < rTmp.val)
    (x : MCSP.Instance) (hw : x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w (mcspSetupCode hr rTmp) (.init (encodeMCSPWords x)) y 10 ∧
      MCSPBase hr x y ∧ y.mem = (Data.init (encodeMCSPWords x) : Data r).mem := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf2n, hfb1, hfb2⟩ := setup_fits_common hw
  wram_exec [mcspSetupCode, init_mem_one x, init_mem_two x, Nat.shiftLeft_eq, one_mul]
  exact ⟨{
    zero := by wram_simp
    one := by wram_simp
    three := by wram_simp
    n := by wram_simp
    thr := by wram_simp
    twoN := by wram_simp
    base1 := by wram_simp
    base2 := by
      wram_simp
      omega }, rfl⟩

/-- Shared `3`-instruction threshold-comparison epilogue setting `rOut` to `1` if `rVal ≤ rThr`
and `0` otherwise. -/
@[expose] def thresholdDecisionCode {r : ℕ} (rOut rZero rOne rThr rVal : Fin r) :
    Code .standard r := ram[
  if rThr < rVal then [ rOut ← rZero ] else [ rOut ← rOne ] ]

/-- Execute `thresholdDecisionCode` in `3` instructions, outputting `1` iff `val ≤ thr`. -/
theorem exec_thresholdDecisionCode {r w thr val : ℕ} {rOut rZero rOne rThr rVal : Fin r}
    {d : Data r} (h0 : d.regs rZero = 0) (h1 : d.regs rOne = 1)
    (hthr : d.regs rThr = thr) (hval : d.regs rVal = val) :
    ∃ y, ExecWithin w (thresholdDecisionCode rOut rZero rOne rThr rVal) d y 3 ∧
      y.regs rOut ≤ 1 ∧ (y.regs rOut = 1 ↔ val ≤ thr) := by
  wram_exec [thresholdDecisionCode, h0, h1, hthr, hval]
  · refine ⟨by wram_simp, ?_⟩
    have hlt : thr < val := ‹_›
    wram_simp
    exact ⟨False.elim, fun h => by omega⟩
  · refine ⟨by wram_simp, ?_⟩
    have hge : ¬thr < val := ‹_›
    wram_simp
    exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- Execute a bounded counting loop `while index < limit do [ body ]` that either completes all
`N - k₀` iterations (charging `Tstep` per body step) or breaks early at some step `k < N`
(charging `Tbreak` for the breaking step, establishing `Break k y` and falsifying the guard). -/
theorem loop_count_or_break {B : Basis} {r w N Tstep Tbreak : ℕ} {index limit : Fin r}
    {body : Code B r} (Inv : ℕ → Data r → Prop) (Break : ℕ → Data r → Prop)
    (hidx : ∀ k d, Inv k d → d.regs index = k)
    (hlim : ∀ k d, Inv k d → d.regs limit = N)
    (hstep : ∀ k d, k < N → Inv k d →
      (∃ y, ExecWithin w body d y Tstep ∧ Inv (k + 1) y) ∨
      (∃ y, ExecWithin w body d y Tbreak ∧ Break k y ∧ ¬Cond.Holds (.lt index limit) y))
    {k₀ : ℕ} {d₀ : Data r} (hk₀ : k₀ ≤ N) (h₀ : Inv k₀ d₀) :
    ∃ y t, ExecWithin w (.loop (.lt index limit) body) d₀ y t ∧
      ((Inv N y ∧ t ≤ (N - k₀) * (Tstep + 2) + 2) ∨
       (∃ k, k₀ ≤ k ∧ k < N ∧ Break k y ∧
         t ≤ (k - k₀) * (Tstep + 2) + (Tbreak + 4))) := by
  obtain ⟨rem, hrem⟩ : ∃ rem, k₀ + rem = N := ⟨N - k₀, by omega⟩
  induction rem generalizing k₀ d₀ with
  | zero =>
    obtain rfl : k₀ = N := by omega
    have hexit : ¬Cond.Holds (.lt index limit) d₀ := by
      simp only [Cond.holds_lt, hidx _ _ h₀, hlim _ _ h₀]
      omega
    exact ⟨d₀, 2, ExecWithin.loop_exit hexit, Or.inl ⟨h₀, by simp⟩⟩
  | succ rem ih =>
    have hklt : k₀ < N := by omega
    have hcond : Cond.Holds (.lt index limit) d₀ := by
      simp only [Cond.holds_lt, hidx _ _ h₀, hlim _ _ h₀]
      exact hklt
    rcases hstep k₀ d₀ hklt h₀ with ⟨y, he, hy⟩ | ⟨y, he, hbr, hexit⟩
    · obtain ⟨z, t, hz, hpost⟩ := ih (by omega) hy (by omega)
      refine ⟨z, Tstep + t + 2, ExecWithin.loop_iter hcond he hz, ?_⟩
      rcases hpost with ⟨hN, ht⟩ | ⟨k, hk1, hk2, hbr, ht⟩
      · left
        have hsub : N - k₀ = (N - (k₀ + 1)) + 1 := by omega
        rw [hsub, Nat.succ_mul]
        exact ⟨hN, by omega⟩
      · right
        refine ⟨k, by omega, hk2, hbr, ?_⟩
        have hsub : k - k₀ = (k - (k₀ + 1)) + 1 := by omega
        rw [hsub, Nat.succ_mul]
        omega
    · exact ⟨y, Tbreak + 4, ExecWithin.loop_once hcond he hexit,
        Or.inr ⟨k₀, le_rfl, hklt, hbr, by simp⟩⟩

end WordRAMDeciderHub

/-! ### Bit-level arithmetic and bitmask–`Finset` correspondence -/

/-- Adding `2 ^ j` to a number whose `j`-th bit is `false` flips only bit `j`. -/
theorem testBit_add_two_pow_of_false {m j : ℕ} (h : m.testBit j = false) (k : ℕ) :
    (m + 2 ^ j).testBit k = if k = j then true else m.testBit k := by
  -- Express `m` and `m + 2 ^ j` in base `2 ^ j` using the even quotient `(m / 2 ^ j) = 2 * q`.
  have heven : (m / 2 ^ j) % 2 = 0 := by
    have hbit := Nat.testBit_eq_decide_div_mod_eq (x := m) (i := j)
    rw [h] at hbit
    have hlt2 : (m / 2 ^ j) % 2 < 2 := Nat.mod_lt _ Nat.two_pos
    have hne : (m / 2 ^ j) % 2 ≠ 1 := of_decide_eq_false hbit.symm
    omega
  set q := m / 2 ^ j / 2
  have hm_eq : m = 2 ^ j * (2 * q) + m % 2 ^ j := by
    have h2 := Nat.div_add_mod (m / 2 ^ j) 2
    rw [heven, add_zero] at h2
    calc m = 2 ^ j * (m / 2 ^ j) + m % 2 ^ j := (Nat.div_add_mod m (2 ^ j)).symm
      _ = 2 ^ j * (2 * q) + m % 2 ^ j := by rw [← h2]
  have hm_add : m + 2 ^ j = 2 ^ j * (2 * q + 1) + m % 2 ^ j := by
    calc m + 2 ^ j = 2 ^ j * (2 * q) + m % 2 ^ j + 2 ^ j := by
          conv_lhs => rw [hm_eq]
      _ = 2 ^ j * (2 * q + 1) + m % 2 ^ j := by ring
  have hlt := Nat.mod_lt m (Nat.two_pow_pos j)
  -- Compare bit `k` in the three regimes `k < j`, `k = j`, and `k > j`.
  rw [hm_add, Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hkj : k < j
  · have hne : k ≠ j := by omega
    rw [ite_eq_left hkj, ite_eq_right hne, Nat.testBit_mod_two_pow]
    simp [hkj]
  · by_cases heq : k = j
    · subst heq
      rw [ite_eq_right (lt_irrefl k), ite_eq_left rfl, Nat.sub_self,
        Nat.testBit_eq_decide_div_mod_eq]
      simp
    · have hnot : ¬k < j := hkj
      rw [ite_eq_right hnot, ite_eq_right heq, hm_eq, Nat.testBit_two_pow_mul_add _ hlt,
        ite_eq_right hnot]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
      rw [hd, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv1 : (2 * q + 1) / 2 = q := by omega
      have hdiv2 : (2 * q) / 2 = q := by omega
      rw [hdiv1, hdiv2]

section Bitmask

variable {n : ℕ}

/-- Interpret the lowest `n` bits of a natural number as a subset of `Fin n`. -/
@[expose] def maskToFinset (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => m.testBit i.val

/-- Encode a subset `S : Finset (Fin n)` as its `n`-bit integer bitmask. -/
@[expose] def finsetToMask (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

theorem finsetToMask_lt (S : Finset (Fin n)) :
    finsetToMask S < 2 ^ n := by
  have hle : finsetToMask S ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [Nat.sum_fin_two_pow] at hle
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private theorem finsetToMask_eq_val_equivFin (S : Finset (Fin n)) :
    finsetToMask S = (BitString.equivFin n (fun i => decide (i ∈ S)) : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, finsetToMask]
  have hterm : ∀ i : Fin n,
      (decide (i ∈ S)).toNat * 2 ^ i.val = if i ∈ S then 2 ^ i.val else 0 := fun i => by
    by_cases hi : i ∈ S <;> simp [hi]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]

theorem testBit_finsetToMask (S : Finset (Fin n)) (i : Fin n) :
    (finsetToMask S).testBit i.val = decide (i ∈ S) := by
  rw [finsetToMask_eq_val_equivFin, BitString.testBit_equivFin]

theorem maskToFinset_finsetToMask (S : Finset (Fin n)) :
    maskToFinset (finsetToMask S) = S := by
  ext i
  simp [maskToFinset, testBit_finsetToMask]

theorem finsetToMask_maskToFinset {m : ℕ} (hm : m < 2 ^ n) :
    finsetToMask (maskToFinset (n := n) m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · rw [testBit_finsetToMask _ ⟨k, hk⟩]
    simp [maskToFinset]
  · rw [Nat.testBit_lt_two_pow ((finsetToMask_lt _).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (by omega))),
      Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]

theorem maskToFinset_zero (n : ℕ) : maskToFinset (n := n) 0 = ∅ := by
  ext i
  simp [maskToFinset, Nat.zero_testBit]

theorem maskToFinset_all (n : ℕ) : maskToFinset (n := n) (2 ^ n - 1) = Finset.univ := by
  ext i
  simp [maskToFinset]

theorem maskToFinset_nonempty_of_pos {S : ℕ} (hS_pos : 1 ≤ S) (hS_lt : S < 2 ^ n) :
    (maskToFinset (n := n) S).Nonempty := by
  by_contra h0
  have hmask := finsetToMask_maskToFinset hS_lt
  rw [Finset.not_nonempty_iff_eq_empty.mp h0, finsetToMask, Finset.sum_empty] at hmask
  omega

theorem maskToFinset_compl {m : ℕ} (hm : m < 2 ^ n) :
    maskToFinset (n := n) (2 ^ n - 1 - m) = (maskToFinset (n := n) m)ᶜ := by
  have hsum : finsetToMask (maskToFinset (n := n) m) +
      finsetToMask (maskToFinset (n := n) m)ᶜ = 2 ^ n - 1 := by
    unfold finsetToMask
    rw [Finset.sum_add_sum_compl, Nat.sum_fin_two_pow]
  rw [finsetToMask_maskToFinset hm] at hsum
  have heq : 2 ^ n - 1 - m = finsetToMask (maskToFinset (n := n) m)ᶜ := by omega
  rw [heq, maskToFinset_finsetToMask]

theorem maskToFinset_sub_two_pow {S : ℕ} {fi : Fin n} (hS : S < 2 ^ n)
    (hfi : fi ∈ maskToFinset (n := n) S) :
    S - 2 ^ fi.val = finsetToMask ((maskToFinset (n := n) S).erase fi) ∧
    maskToFinset (n := n) (S - 2 ^ fi.val) = (maskToFinset (n := n) S).erase fi := by
  have hsum := Finset.add_sum_erase (maskToFinset (n := n) S) (fun v : Fin n => 2 ^ v.val) hfi
  change 2 ^ fi.val + finsetToMask ((maskToFinset (n := n) S).erase fi) =
    finsetToMask (maskToFinset (n := n) S) at hsum
  rw [finsetToMask_maskToFinset hS] at hsum
  have heq : S - 2 ^ fi.val = finsetToMask ((maskToFinset (n := n) S).erase fi) := by omega
  exact ⟨heq, by rw [heq, maskToFinset_finsetToMask]⟩

theorem finsetFilter_lt_succ_of_notMem {i : ℕ} {A : Finset (Fin n)} (hi : i < n)
    (hnot : (⟨i, hi⟩ : Fin n) ∉ A) :
    (A.filter fun v : Fin n => v.val < i + 1) = A.filter fun v : Fin n => v.val < i := by
  ext v
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hv, hlt⟩ => ⟨hv, ?_⟩, fun ⟨hv, hlt⟩ => ⟨hv, by omega⟩⟩
  by_cases hvi : v.val = i
  · exact absurd ((Fin.ext hvi : v = ⟨i, hi⟩) ▸ hv) hnot
  · omega

theorem finsetFilter_lt_succ_of_mem {i : ℕ} {A : Finset (Fin n)} (hi : i < n)
    (hmem : (⟨i, hi⟩ : Fin n) ∈ A) :
    (A.filter fun v : Fin n => v.val < i + 1) =
      insert ⟨i, hi⟩ (A.filter fun v : Fin n => v.val < i) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hv, hlt⟩
    exact if hvi : v.val = i then Or.inl (Fin.ext hvi) else Or.inr ⟨hv, by omega⟩
  · rintro (rfl | ⟨hv, hlt⟩)
    · exact ⟨hmem, Nat.lt_succ_self i⟩
    · exact ⟨hv, by omega⟩

theorem inf'_insert_dite {α : Type*} [DecidableEq α] (a : α) (A : Finset α)
    (F : α → ℕ) (B : ℕ) (hB : F a ≤ B) :
    (if h : (insert a A).Nonempty then (insert a A).inf' h F else B) =
      min (F a) (if h : A.Nonempty then A.inf' h F else B) := by
  by_cases hA : A.Nonempty
  · rw [dite_eq_left (Finset.insert_nonempty _ _), dite_eq_left hA, Finset.inf'_insert]
  · rw [dite_eq_left (Finset.insert_nonempty _ _), dite_eq_right hA]
    have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hsing : (insert a A).inf' (Finset.insert_nonempty _ _) F = F a := by
      simp [hempty]
    rw [hsing, min_eq_left hB]

end Bitmask

/-! ### Lowest-bit clearing and submask enumeration -/

private theorem eq_two_pow_add_mul_of_min_bit {m j : ℕ} (hj : m.testBit j = true)
    (hmod : m % 2 ^ j = 0) : m = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ j := by
  have hodd : (m / 2 ^ j) % 2 = 1 :=
    of_decide_eq_true (hj ▸ Nat.testBit_eq_decide_div_mod_eq (x := m) (i := j)).symm
  have h1 := Nat.div_add_mod m (2 ^ j)
  have h2 := Nat.div_add_mod (m / 2 ^ j) 2
  rw [hmod, add_zero] at h1
  rw [hodd, Nat.div_div_eq_div_mul, ← pow_succ] at h2
  calc m = 2 ^ j * (m / 2 ^ j) := h1.symm
    _ = 2 ^ j * (2 * (m / 2 ^ (j + 1)) + 1) := by rw [← h2]
    _ = 2 ^ (j + 1) * (m / 2 ^ (j + 1)) + 2 ^ j := by
          rw [pow_succ]
          ring

private theorem mod_two_pow_eq_zero_of_testBit_false {m j : ℕ}
    (hmin : ∀ k < j, m.testBit k = false) : m % 2 ^ j = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases ht : t < j
  · simp [ht, hmin t ht]
  · simp [ht]

private theorem testBit_sub_one_of_min {m j : ℕ} (hj : m.testBit j = true)
    (hmin : ∀ k < j, m.testBit k = false) (k : ℕ) :
    (m - 1).testBit k = if k < j then true else if k = j then false else m.testBit k := by
  set q := m / 2 ^ (j + 1)
  have hm_eq : m = 2 ^ (j + 1) * q + 2 ^ j :=
    eq_two_pow_add_mul_of_min_bit hj (mod_two_pow_eq_zero_of_testBit_false hmin)
  have h1le : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hm1_eq : m - 1 = 2 ^ (j + 1) * q + (2 ^ j - 1) := by omega
  have hlt0 : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self j)
  rw [hm1_eq, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ j - 1 < 2 ^ (j + 1))]
  by_cases hkj : k < j
  · simp [hkj, show k < j + 1 by omega, Nat.testBit_two_pow_sub_one]
  · by_cases heq : k = j
    · subst heq
      simp [Nat.testBit_lt_two_pow (by omega : 2 ^ k - 1 < 2 ^ k)]
    · have hnot : ¬k < j + 1 := by omega
      rw [ite_eq_right hnot, ite_eq_right hkj, ite_eq_right heq, hm_eq,
        Nat.testBit_two_pow_mul_add _ hlt0, ite_eq_right hnot]

private theorem maskToFinset_min'_spec {n m : ℕ} (hm : 0 < m) (hlt : m < 2 ^ n) :
    ∃ jf : Fin n,
      jf ∈ maskToFinset (n := n) m ∧
      m.testBit jf.val = true ∧
      ∀ k < jf.val, m.testBit k = false := by
  let jf : Fin n := (maskToFinset (n := n) m).min' (maskToFinset_nonempty_of_pos hm hlt)
  have hmem : jf ∈ maskToFinset (n := n) m := Finset.min'_mem _ _
  refine ⟨jf, hmem, (Finset.mem_filter.mp hmem).2, fun k hk => ?_⟩
  by_contra hne
  have hkmem : (⟨k, hk.trans jf.isLt⟩ : Fin n) ∈ maskToFinset (n := n) m := by
    simp [maskToFinset, Bool.eq_true_of_not_eq_false hne]
  exact absurd (Finset.min'_le _ _ hkmem) (Nat.not_le.mpr hk)

theorem clear_lowest_bit {n U : ℕ} (hUpos : 0 < U) (hUlt : U < 2 ^ n) :
    ∃ j : Fin n,
      j ∈ maskToFinset (n := n) U ∧
      (U &&& (U - 1)) = U - 2 ^ j.val ∧
      U - (U &&& (U - 1)) = 2 ^ j.val ∧
      maskToFinset (n := n) (U &&& (U - 1)) = (maskToFinset (n := n) U).erase j := by
  -- Locate the minimum set bit `jf` of `U` and relate `U - 2 ^ jf` to erasing `jf`.
  obtain ⟨jf, hmem, hj, hmin⟩ := maskToFinset_min'_spec hUpos hUlt
  set j : ℕ := jf.val
  have hsum := Finset.add_sum_erase (maskToFinset (n := n) U) (fun i : Fin n => 2 ^ i.val) hmem
  change 2 ^ j + finsetToMask ((maskToFinset (n := n) U).erase jf) =
    finsetToMask (maskToFinset (n := n) U) at hsum
  rw [finsetToMask_maskToFinset hUlt] at hsum
  have hsub_mask : finsetToMask ((maskToFinset (n := n) U).erase jf) = U - 2 ^ j := by omega
  -- Verify bitwise equality `U &&& (U - 1) = U - 2 ^ j`.
  have hand_eq : (U &&& (U - 1)) = U - 2 ^ j := by
    rw [← hsub_mask]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_sub_one_of_min hj hmin]
    by_cases hkn : k < n
    · rw [testBit_finsetToMask _ ⟨k, hkn⟩]
      by_cases hkj : k < j
      · simp [hkj, hmin k hkj, maskToFinset]
      · by_cases heq : k = j
        · simp [heq, j]
        · have hne : (⟨k, hkn⟩ : Fin n) ≠ jf := fun h => heq (congrArg Fin.val h)
          simp [hkj, heq, hne, maskToFinset]
    · rw [Nat.testBit_lt_two_pow ((finsetToMask_lt _).trans_le
          (Nat.pow_le_pow_right Nat.two_pos (by omega))),
        Nat.testBit_lt_two_pow (hUlt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
      simp
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdiff_eq : U - (U &&& (U - 1)) = 2 ^ jf.val := by
    change U - (U &&& (U - 1)) = 2 ^ j
    omega
  refine ⟨jf, hmem, hand_eq, hdiff_eq, ?_⟩
  rw [hand_eq, ← hsub_mask, maskToFinset_finsetToMask]

/-- The set of all bitmasks `t` that are submasks of `S` (`t &&& S = t`). -/
@[expose] def submaskSet (S : ℕ) : Finset ℕ :=
  (Finset.range (S + 1)).filter fun t => t &&& S = t

theorem mem_submaskSet_iff {S t : ℕ} :
    t ∈ submaskSet S ↔ t &&& S = t := by
  simp only [submaskSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have hle : t ≤ S := h ▸ Nat.and_le_right
  omega

theorem mem_submaskSet_iff_subset {n S t : ℕ} (hS : S < 2 ^ n) :
    t ∈ submaskSet S ↔ t < 2 ^ n ∧ maskToFinset (n := n) t ⊆ maskToFinset (n := n) S := by
  rw [mem_submaskSet_iff]
  constructor
  · intro h
    have hle : t ≤ S := h ▸ Nat.and_le_right
    refine ⟨lt_of_le_of_lt hle hS, fun i hi => ?_⟩
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := congrArg (fun x => x.testBit i.val) h
    rw [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · rintro ⟨ht, hsub⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < n
    · cases htk : t.testBit k
      · simp
      · have hi : (⟨k, hk⟩ : Fin n) ∈ maskToFinset (n := n) t := by simp [maskToFinset, htk]
        have hSi := hsub hi
        simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hSi
        simp [hSi]
    · rw [Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega)))]
      simp

theorem card_submaskSet {n S : ℕ} (hS : S < 2 ^ n) :
    (submaskSet S).card = 2 ^ (maskToFinset (n := n) S).card := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun t _ => maskToFinset (n := n) t) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powerset]
    exact ((mem_submaskSet_iff_subset hS).mp ht).2
  · intro t₁ ht₁ t₂ ht₂ h
    have h1 := ((mem_submaskSet_iff_subset hS).mp ht₁).1
    have h2 := ((mem_submaskSet_iff_subset hS).mp ht₂).1
    rw [← finsetToMask_maskToFinset h1, ← finsetToMask_maskToFinset h2, h]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨finsetToMask T, ?_, maskToFinset_finsetToMask T⟩
    rw [mem_submaskSet_iff_subset hS, maskToFinset_finsetToMask]
    exact ⟨finsetToMask_lt T, hT⟩

/-- Exact descending submask step: `(sub - 1) &&& S` is the largest submask of `S` strictly below
a positive submask `sub`. -/
theorem submask_step_spec {S sub : ℕ} (hsub : sub ∈ submaskSet S) (hpos : 0 < sub) :
    ((sub - 1) &&& S) ∈ submaskSet S ∧
    ((sub - 1) &&& S) < sub ∧
    ∀ t ∈ submaskSet S, t < sub → t ≤ ((sub - 1) &&& S) := by
  have hsub_and : sub &&& S = sub := mem_submaskSet_iff.mp hsub
  have hmem : ((sub - 1) &&& S) ∈ submaskSet S := by
    rw [mem_submaskSet_iff, Nat.and_assoc, Nat.and_self]
  have hlt : ((sub - 1) &&& S) < sub := by
    have : ((sub - 1) &&& S) ≤ sub - 1 := Nat.and_le_left
    omega
  refine ⟨hmem, hlt, fun t ht htsub => ?_⟩
  -- Decompose `sub` at its lowest set bit `j` and express `(sub - 1) &&& S` explicitly.
  have ht_and : t &&& S = t := mem_submaskSet_iff.mp ht
  obtain ⟨jf, _, hj, hmin⟩ := maskToFinset_min'_spec hpos (Nat.lt_two_pow_self (n := sub))
  set j : ℕ := jf.val
  set q := sub / 2 ^ (j + 1)
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hsub_rep : sub = 2 ^ (j + 1) * q + 2 ^ j :=
    eq_two_pow_add_mul_of_min_bit hj (mod_two_pow_eq_zero_of_testBit_false hmin)
  have hsub2_rep : sub - 2 ^ j = 2 ^ (j + 1) * q := by omega
  have hsub2_mul : sub - 2 ^ j = 2 ^ j * (2 * q) := by
    rw [hsub2_rep, pow_succ]
    ring
  have hnext_val : ((sub - 1) &&& S) = (sub - 2 ^ j) + (S % 2 ^ j) := by
    rw [hsub2_mul]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_sub_one_of_min hj hmin,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt S h2j_pos)]
    by_cases hkj : k < j
    · simp [hkj, Nat.testBit_mod_two_pow]
    · by_cases hkeq : k = j
      · subst hkeq
        simp
      · have hgt : ¬k < j + 1 := by omega
        have hSk := congrArg (fun x => x.testBit k) hsub_and
        rw [Nat.testBit_and] at hSk
        rw [ite_eq_right hkj, ite_eq_right hkj, ite_eq_right hkeq, hSk, hsub_rep,
          Nat.testBit_two_pow_mul_add _
            (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self j)),
          ite_eq_right hgt]
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
        have hd' : k - (j + 1) = d := by omega
        rw [hd, hd', Nat.testBit_succ]
        have hdiv : (2 * q) / 2 = q := by omega
        rw [hdiv]
  -- Bound `t` against `(sub - 2 ^ j) + (S % 2 ^ j)` using its quotient and remainder mod `2 ^ j`.
  by_cases htlo : t < sub - 2 ^ j
  · omega
  · have htd : t / 2 ^ j = 2 * q := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [mul_comm, ← hsub2_mul]
        omega
      · rw [show 2 * q + 1 = 2 * q + 1 from rfl]
        have : (2 * q + 1) * 2 ^ j = sub := by
          rw [hsub_rep, pow_succ]
          ring
        omega
    have hrm_and : (t % 2 ^ j) &&& (S % 2 ^ j) = t % 2 ^ j := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hk : k < j
      · simp only [hk, decide_true, Bool.true_and]
        have := congrArg (fun x => x.testBit k) ht_and
        rwa [Nat.testBit_and] at this
      · simp [hk]
    have hrm_le : t % 2 ^ j ≤ S % 2 ^ j := hrm_and ▸ Nat.and_le_right
    have h2 := Nat.div_add_mod t (2 ^ j)
    rw [htd, ← hsub2_mul] at h2
    omega

theorem submask_filter_step_zero {S : ℕ} (h0 : 0 ∈ submaskSet S) :
    submaskSet S = insert 0 ((submaskSet S).filter (0 < ·)) := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_filter]
  constructor
  · intro ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr ⟨ht, hpos⟩
  · rintro (rfl | ⟨ht, _⟩)
    · exact h0
    · exact ht

theorem submask_filter_step_pos {S sub : ℕ} (hsub : sub ∈ submaskSet S) (hpos : 0 < sub) :
    (submaskSet S).filter (((sub - 1) &&& S) < ·) =
      insert sub ((submaskSet S).filter (sub < ·)) := by
  obtain ⟨_, hstep_lt, hstep_max⟩ := submask_step_spec hsub hpos
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hgt⟩
    by_cases htsub : t = sub
    · exact Or.inl htsub
    · refine Or.inr ⟨ht, ?_⟩
      by_contra hle
      have := hstep_max t ht (by omega)
      omega
  · rintro (rfl | ⟨ht, hgt⟩)
    · exact ⟨hsub, hstep_lt⟩
    · exact ⟨ht, lt_trans hstep_lt hgt⟩

/-! ### `3 ^ n` subcube sum identities and iteration helpers -/

private theorem sum_range_two_pow_maskToFinset {n : ℕ} (g : Finset (Fin n) → ℕ) :
    ∑ U ∈ Finset.range (2 ^ n), g (maskToFinset (n := n) U) = ∑ S : Finset (Fin n), g S := by
  refine Finset.sum_bij (fun U _ => maskToFinset (n := n) U)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro U₁ h₁ U₂ h₂ h
    rw [← finsetToMask_maskToFinset (Finset.mem_range.mp h₁),
      ← finsetToMask_maskToFinset (Finset.mem_range.mp h₂), h]
  · intro S _
    exact ⟨finsetToMask S, Finset.mem_range.mpr (finsetToMask_lt _), maskToFinset_finsetToMask S⟩

private theorem sum_powerset_two_pow_card {α : Type*} (A : Finset α) :
    ∑ T ∈ A.powerset, 2 ^ T.card = 3 ^ A.card := by
  classical
  have h := Finset.prod_add (fun _ : α => (2 : ℕ)) (fun _ => 1) A
  simpa [Finset.prod_const, show (2 : ℕ) + 1 = 3 by decide] using h.symm

theorem sum_two_pow_sub_card (n : ℕ) :
    ∑ U ∈ Finset.range (2 ^ n), 2 ^ (n - (maskToFinset (n := n) U).card) = 3 ^ n := by
  rw [sum_range_two_pow_maskToFinset (fun S => 2 ^ (n - S.card))]
  have hcompl : ∑ S : Finset (Fin n), 2 ^ (n - S.card) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ^ S.card :=
    Finset.sum_bij (fun S _ => Sᶜ) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun _ _ _ _ h => compl_injective h) (fun S _ => ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩)
      (fun S _ => by rw [Finset.card_compl, Fintype.card_fin])
  rw [hcompl, sum_powerset_two_pow_card, Finset.card_univ, Fintype.card_fin]

theorem sum_level_submasks_mul_three (n : ℕ) :
    3 * ∑ S ∈ Finset.range (2 ^ n),
      ∑ _i ∈ maskToFinset (n := n) S, 2 ^ ((maskToFinset (n := n) S).card - 1) =
    n * 3 ^ n := by
  -- Swap the double sum to count subsets containing each coordinate `i : Fin n`.
  rw [sum_range_two_pow_maskToFinset (fun S => ∑ _i ∈ S, 2 ^ (S.card - 1))]
  have hswap : ∑ S : Finset (Fin n), ∑ _i ∈ S, 2 ^ (S.card - 1) =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (i ∈ ·),
        2 ^ (S.card - 1) := by
    trans ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then 2 ^ (S.card - 1) else 0
    · exact Finset.sum_congr rfl fun S _ => by simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  rw [hswap]
  cases n with
  | zero => simp
  | succ m =>
    -- Biject subsets containing `i` with `powerset (univ.erase i)` to evaluate each inner sum.
    have hinner (i : Fin (m + 1)) :
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (i ∈ ·), 2 ^ (S.card - 1) =
          3 ^ m := by
      have hbi : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (i ∈ ·),
          2 ^ (S.card - 1) =
          ∑ T ∈ (Finset.univ.erase i).powerset, 2 ^ T.card := by
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro S _
          rw [Finset.mem_powerset]
          exact Finset.erase_subset_erase i (Finset.subset_univ S)
        · intro S₁ h₁ S₂ h₂ h
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h]
        · intro T hT
          have hiT : i ∉ T := fun h =>
            (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
          exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
            Finset.erase_insert hiT⟩
        · intro S hS
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2]
      have hcard : (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := by finset_card
      rw [hbi, sum_powerset_two_pow_card, hcard]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [pow_succ]
    ring

theorem iterationSum_add_one (f : ℕ → ℕ) (k a : ℕ) :
    iterationSum (· + 1) f k a = ∑ i ∈ Finset.range k, f (a + i) := by
  induction k generalizing a with
  | zero => simp [iterationSum]
  | succ k ih =>
    rw [iterationSum, ih (a + 1), Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => congrArg f (by omega)

end Cslib.MCSP.PermOBDDAndAffineSubspace
