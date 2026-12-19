/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Exact.DivNorm

/-!
# Runtime-width exact multiword division and remainder

Effective-divisor-length dispatch (`divDispatchCode`) and top-level `divModCode m n` computing
exact multiword quotient and remainder for arbitrary limb counts `(m, n)` and any nonzero divisor.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.divDispatchCode`: effective-length dispatch handling `k = 1`,
  `k > m`, and normalized multi-limb division.
* `Cslib.WordRAM.Multiword.Exact.divModCode`: uniform runtime-width multiword division and
  remainder over `Code .exact`.

## Main results

* `divModCode_isRegOnlyCode`, `divModCode_exec`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace
open scoped Schoolbook

section DivMod

/-- Runtime effective-divisor-length dispatch stripping leading zero limbs. -/
@[expose] def divDispatchCode (m n : ℕ) : (k : ℕ) → k ≤ n → Code .exact (divModRegs m n)
  | 0, _ => .skip
  | 1, h1 =>
    let v0 := (divModDivisor m n)[0]'(by simp; omega)
    let r0 := (divModRem m n)[0]'(by simp; omega)
    .seq (.op (.copy zero v0))
      (.seq (divScalarDigits (divModDividend m n) (divModQuot m n))
        (.seq (clearCode (divModRem m n)) (.op (.copy r0 carry))))
  | k + 2, hkn =>
    let vTop := (divModDivisor m n)[k + 1]'(by simp; omega)
    let body :=
      if k + 2 ≤ m then
        divNormCode m n (k + 2) (by omega) hkn
      else
        .seq (clearCode (divModQuot m n)) (copyPadCode (divModDividend m n) (divModRem m n))
    .seq (.op (.const zero 0))
      (.branch (.eq vTop zero) (divDispatchCode m n (k + 1) (by omega)) body)

private theorem isRegOnly_divDispatchCode (m n k : ℕ) (hk : k ≤ n) :
    IsRegOnlyCode (divDispatchCode m n k hk) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => exact ⟨trivial, isRegOnly_divScalarDigits _ _, isRegOnly_clearCode _, trivial⟩
    | succ k =>
      refine ⟨trivial, ih (by omega), ?_⟩
      split_ifs
      · exact isRegOnly_divNormCode m n (k + 2) (by omega) hk
      · exact ⟨isRegOnly_clearCode _, isRegOnly_copyPadCode _ _⟩


private theorem exec_divByOne {w m n : ℕ} (h1 : 1 ≤ n) (x : Data (divModRegs m n))
    (hbase : x.regs base = radix w) (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take 1) =
      value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecWithin w (divDispatchCode m n 1 h1) x y
        (3 + (m + 2) * (32 * n + 35) + 6 * m + n + 9) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  have hv_pos_len : 0 < (divModDivisor m n).length := by simp; omega
  set v0 := (divModDivisor m n)[0]'hv_pos_len
  have hr_pos_len : 0 < (divModRem m n).length := by simp; omega
  set r0 := (divModRem m n)[0]'hr_pos_len
  have hv0_eq : value (radix w) x (divModDivisor m n) = x.regs v0 := by
    have ht1 : (divModDivisor m n).take 1 = [v0] := by
      simpa only [List.take_zero, List.nil_append] using List.take_succ_eq_append_getElem hv_pos_len
    rw [← hv_eq, ht1, value_singleton]
  have hv0_pos : 0 < x.regs v0 := hv0_eq ▸ hv_pos
  have hv0_lt : x.regs v0 < radix w := hv v0 (List.getElem_mem _)
  obtain ⟨z, hz, hzq, hzc, hzeq, hzf⟩ := exec_divScalarDigits (w := w) (divModDividend m n)
    (divModQuot m n) (by simp) (fun _ _ => by grind) (fun _ _ => by grind) (by simp)
    (List.disjoint_left.mpr fun _ _ _ => by grind) (x.set zero (x.regs v0)) (by grind)
    hv0_pos hv0_lt.le (fun i hi => (show (x.set zero (x.regs v0)).regs i = x.regs i by grind) ▸
      hu i hi)
  obtain ⟨u, hu_c, hu0, hmu, huf⟩ := exec_clearCode (w := w) (divModRem m n) z
  let y := u.set r0 (u.regs carry)
  have huc : u.regs carry = z.regs carry := huf carry (by grind)
  have hr_split : r0 :: (divModRem m n).tail = divModRem m n := by
    simpa [r0, List.head_eq_getElem_zero] using
      List.cons_head_tail (List.ne_nil_of_length_pos hr_pos_len)
  have hnd_rem : (r0 :: (divModRem m n).tail).Nodup :=
    hr_split ▸ (by simp : (divModRem m n).Nodup)
  have hy_rem_val : value (radix w) y (divModRem m n) = z.regs carry := by
    rw [← hr_split, value_cons]
    have htail : ∀ i ∈ (divModRem m n).tail, y.regs i = 0 := fun i hi => by
      have : i ≠ r0 := fun h => (List.nodup_cons.mp hnd_rem).1 (h ▸ hi)
      have := hu0 i (List.mem_of_mem_tail hi)
      grind
    rw [value_eq_zero_of_forall htail, mul_zero, add_zero, show y.regs r0 = z.regs carry by grind]
  have hy_q : ∀ i ∈ divModQuot m n, y.regs i = z.regs i := fun i _ =>
    (show y.regs i = u.regs i by grind).trans (huf i (by grind))
  have hxzz : (x.set zero (x.regs v0)).regs zero = x.regs v0 := by grind
  rw [hxzz] at hzc hzeq
  rw [value_congr (x := x.set zero (x.regs v0)) (y := x) fun _ _ => by grind] at hzeq
  have hrem_lt' : value (radix w) y (divModRem m n) < value (radix w) x (divModDivisor m n) :=
    hy_rem_val ▸ hv0_eq ▸ hzc
  have ⟨hq_res, hrem_res⟩ :
      value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) =
        value (radix w) y (divModQuot m n) ∧
      value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) =
        value (radix w) y (divModRem m n) :=
    (Nat.div_mod_unique (Nat.zero_lt_of_lt hrem_lt')).mpr
      ⟨by
        rw [hy_rem_val, value_congr hy_q, hv0_eq, Nat.mul_comm (x.regs v0), add_comm]
        exact hzeq,
        hrem_lt'⟩
  refine ⟨y, (ExecWithin.copy.seq (hz.seq (hu_c.seq ExecWithin.copy))).mono
      (by simp; nlinarith),
    fun i hi => hy_q i hi ▸ hzq i hi, fun i hi => by
      have := hu0 i hi
      grind,
    hq_res.symm, hrem_res.symm, by grind, fun i hi =>
      (show y.regs i = u.regs i by grind).trans ((huf i (by grind)).trans (by grind))⟩

private theorem exec_divSmall {w m n k : ℕ} (hk : k + 2 ≤ n) (hkm : ¬ k + 2 ≤ m)
    (x₀ : Data (divModRegs m n)) (hu : Bounded (radix w) x₀ (divModDividend m n))
    (hv_eq : value (radix w) x₀ ((divModDivisor m n).take (k + 2)) =
      value (radix w) x₀ (divModDivisor m n))
    (h0 : x₀.regs ((divModDivisor m n)[k + 1]'(by simp; omega)) ≠ 0) :
    ∃ y, ExecWithin w (.seq (clearCode (divModQuot m n))
          (copyPadCode (divModDividend m n) (divModRem m n))) x₀ y (m + n) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x₀ (divModDividend m n) / value (radix w) x₀ (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x₀ (divModDividend m n) % value (radix w) x₀ (divModDivisor m n) ∧
      y.mem = x₀.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x₀.regs i := by
  obtain ⟨z, hz, hz0, hmz, hzf⟩ := exec_clearCode (w := w) (divModQuot m n) x₀
  have hzu : ∀ i ∈ divModDividend m n, z.regs i = x₀.regs i := fun i _ => hzf i (by grind)
  obtain ⟨y, hy, hyr, hyrv, hmy, hyf⟩ := exec_copyPadCode (w := w) (divModDividend m n)
    (divModRem m n) (by simp; omega) (by simp)
    (List.disjoint_left.mpr fun _ _ _ => by grind) z (fun i hi => hzu i hi ▸ hu i hi)
  have hult : value (radix w) x₀ (divModDividend m n) < value (radix w) x₀ (divModDivisor m n) := by
    have hu_b := divModDividend_lt_pow hu
    have hge : radix w ^ (k + 1) ≤ value (radix w) x₀ (divModDivisor m n) :=
      divModDivisor_ge_pow (by omega : 1 ≤ k + 2) hk hv_eq h0
    have hpow_le : radix w ^ m ≤ radix w ^ (k + 1) :=
      Nat.pow_le_pow_right (radix_pos w) (by omega)
    omega
  have hyq0 : ∀ i ∈ divModQuot m n, y.regs i = 0 := fun i hi => (hyf i (by grind)).trans (hz0 i hi)
  exact ⟨y, (hz.seq hy).mono (by simp), bounded_zero_of_forall (radix_pos w) hyq0, hyr,
    (value_eq_zero_of_forall hyq0).trans (Nat.div_eq_of_lt hult).symm,
    by rw [hyrv, value_congr hzu, Nat.mod_eq_of_lt hult], hmy.trans hmz,
    fun i _ => (hyf i (by grind)).trans (hzf i (by grind))⟩

private theorem exec_divDispatch {w m n k : ℕ} (hw : 2 ≤ w) (hk : k ≤ n)
    (x : Data (divModRegs m n)) (hbase : x.regs base = radix w) (hone : x.regs (dmOne m n) = 1)
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n))
    (hv_eq : value (radix w) x ((divModDivisor m n).take k) =
      value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecWithin w (divDispatchCode m n k hk) x y
        (3 * k + (m + 2) * (32 * n + 35) + 6 * m + n + 9) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  induction k generalizing x with
  | zero =>
    rw [List.take_zero] at hv_eq
    simp only [value, List.map_nil, Nat.ofDigits_nil] at hv_eq
    change 0 < Nat.ofDigits (radix w) (List.map x.regs (divModDivisor m n)) at hv_pos
    rw [← hv_eq] at hv_pos
    exact absurd hv_pos (Nat.not_lt_zero 0)
  | succ k ih =>
    cases k with
    | zero => exact exec_divByOne hk x hbase hu hv hv_pos hv_eq
    | succ k =>
      set vTop := (divModDivisor m n)[k + 1]'(by simp; omega)
      let x₀ := x.set zero 0
      have hx₀_top : x₀.regs vTop = x.regs vTop := by grind
      have hx₀_u : ∀ i ∈ divModDividend m n, x₀.regs i = x.regs i := fun _ _ => by grind
      have hx₀_v : ∀ i ∈ divModDivisor m n, x₀.regs i = x.regs i := fun _ _ => by grind
      by_cases h0 : x.regs vTop = 0
      · have htake_eq : value (radix w) x ((divModDivisor m n).take (k + 1)) =
            value (radix w) x (divModDivisor m n) := by
          have := value_take_eq_of_getLast_zero (β := radix w) (x := x)
            (ds := (divModDivisor m n).take (k + 2)) (k := k + 1) (by simp [hk])
            (by simpa [vTop] using h0)
          simpa [List.take_take, hv_eq] using this
        obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ := ih (by omega) x₀ (by grind) (by grind)
          (fun i hi => hx₀_u i hi ▸ hu i hi) (fun i hi => hx₀_v i hi ▸ hv i hi)
          (by rwa [value_congr hx₀_v])
          (by rw [value_congr fun i hi => hx₀_v i (by grind), value_congr hx₀_v, htake_eq])
        rw [value_congr hx₀_u, value_congr hx₀_v] at hqv hrv
        refine ⟨y, ((ExecWithin.const (fits_zero w)).seq
            (ExecWithin.branch_pos (by simp only [Cond.holds_eq]; grind) hy)).mono (by omega),
          hyq, hyr, hqv, hrv, hym, fun i hi => (hyf i hi).trans (by grind)⟩
      · have hu₀ : Bounded (radix w) x₀ (divModDividend m n) :=
          fun i hi => hx₀_u i hi ▸ hu i hi
        have hv₀ : Bounded (radix w) x₀ (divModDivisor m n) :=
          fun i hi => hx₀_v i hi ▸ hv i hi
        have hv₀_eq : value (radix w) x₀ ((divModDivisor m n).take (k + 2)) =
            value (radix w) x₀ (divModDivisor m n) := by
          rw [value_congr fun i hi => hx₀_v i (by grind), value_congr hx₀_v, hv_eq]
        have hbody : ∃ y, ExecWithin w
              (if k + 2 ≤ m then divNormCode m n (k + 2) (by omega) hk
                else .seq (clearCode (divModQuot m n))
                  (copyPadCode (divModDividend m n) (divModRem m n)))
              x₀ y ((m + 2) * (32 * n + 35) + 6 * m + n + 9) ∧
            Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
            value (radix w) y (divModQuot m n) =
              value (radix w) x₀ (divModDividend m n) / value (radix w) x₀ (divModDivisor m n) ∧
            value (radix w) y (divModRem m n) =
              value (radix w) x₀ (divModDividend m n) % value (radix w) x₀ (divModDivisor m n) ∧
            y.mem = x₀.mem ∧
            ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x₀.regs i := by
          by_cases hkm : k + 2 ≤ m
          · simp only [hkm, ↓reduceIte]
            exact exec_divNormCode hw (by omega) hk hkm x₀ (by grind) (by grind)
              hu₀ hv₀ hv₀_eq (hx₀_top ▸ h0)
          · simp only [hkm, ↓reduceIte]
            obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ :=
              exec_divSmall hk hkm x₀ hu₀ hv₀_eq (hx₀_top ▸ h0)
            exact ⟨y, hy.mono (by nlinarith), hyq, hyr, hqv, hrv, hym, hyf⟩
        obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ := hbody
        rw [value_congr hx₀_u, value_congr hx₀_v] at hqv hrv
        refine ⟨y, ?_, hyq, hyr, hqv, hrv, hym, fun i hi => (hyf i hi).trans (by grind)⟩
        dsimp only [divDispatchCode]
        exact ((ExecWithin.const (fits_zero w)).seq
          (ExecWithin.branch_neg (by simp only [Cond.holds_eq]; grind) hy)).mono (by omega)


/-! ### Normalized multiword division and remainder -/

/-- Uniform runtime-width `(m, n)`-limb unsigned division and remainder over `Basis.exact`. -/
@[expose] def divModCode (m n : ℕ) : Code .exact (divModRegs m n) :=
  .seq setupCode (.seq (.op (.copy (dmOne m n) carry)) (divDispatchCode m n n le_rfl))

/-- `divModCode m n` uses only register instructions. -/
theorem divModCode_isRegOnlyCode (m n : ℕ) : IsRegOnlyCode (divModCode m n) :=
  ⟨isRegOnly_setupCode, trivial, isRegOnly_divDispatchCode m n n le_rfl⟩

/-- Execute `divModCode m n` in at most `divModSteps m n` exact instructions for any `2 ≤ w` and
any nonzero bounded `n`-limb divisor, preserving memory and both operand slices. -/
theorem divModCode_exec {w : ℕ} (hw : 2 ≤ w) (m n : ℕ) (x : Data (divModRegs m n))
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecWithin w (divModCode m n) x y (divModSteps m n) ∧
      Bounded (radix w) y (divModQuot m n) ∧ Bounded (radix w) y (divModRem m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ divModDividend m n ++ divModDivisor m n, y.regs i = x.regs i := by
  obtain ⟨u, hu_e, hub, _, huc, hum, huf⟩ := exec_setupCode hw x
  let z := u.set (dmOne m n) (u.regs carry)
  have hzd : ∀ i ∈ divModDividend m n ++ divModDivisor m n, z.regs i = x.regs i := fun i _ =>
    (show z.regs i = u.regs i by grind).trans (huf i (by grind))
  have hzu : ∀ i ∈ divModDividend m n, z.regs i = x.regs i := fun i _ => hzd i (by grind)
  have hzv : ∀ i ∈ divModDivisor m n, z.regs i = x.regs i := fun i _ => hzd i (by grind)
  obtain ⟨y, hy, hyq, hyr, hqv, hrv, hym, hyf⟩ := exec_divDispatch hw le_rfl z
    (by grind) (by grind) (fun i hi => hzu i hi ▸ hu i hi) (fun i hi => hzv i hi ▸ hv i hi)
    (by rwa [value_congr hzv]) (by rw [List.take_of_length_le (by simp)])
  rw [value_congr hzu, value_congr hzv] at hqv hrv
  exact ⟨y, (hu_e.seq (ExecWithin.copy.seq hy)).mono (by dsimp only [divModSteps]; omega),
    hyq, hyr, hqv, hrv, hym.trans hum, fun i hi => (hyf i hi).trans (hzd i hi)⟩


end DivMod

end Cslib.WordRAM.Multiword.Exact
