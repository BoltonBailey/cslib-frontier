/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.IteratedArithmetic.Multiplication
public import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.BitVec
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.Tactic.Ring

/-!
# Fixed-modulus Barrett reduction and subset products in fixed-depth `TC⁰`

Constructs two fixed-depth modular-arithmetic circuits over `Threshold.signature`:

1. `modConstCircuit B M`: depth-`≤ 48`, polynomial-size, polynomial-wire Barrett reduction
   computing `P % M` (in `Nat.size M` bits; vacuous on `Fin (Nat.size 0)` when `M = 0`) from a
   `B`-bit unsigned input `P` [BeameCookHoover1986; ReifTate1992].
2. `modSubsetProdCircuit n M α₀ α`: depth-`≤ 97`, polynomial-size, polynomial-wire fixed-modulus
   subset product `x ↦ (α₀ * ∏_{i, x i} α_i) % M` via input multiplexing, `iteratedMulCircuit`,
   and `modConstCircuit` [NaorReingold2004].

## References

* [P. W. Beame, S. A. Cook, H. J. Hoover, *Log depth circuits for division and related problems*]
  [BeameCookHoover1986]
* [J. H. Reif, S. R. Tate, *On threshold circuits and polynomial computation*][ReifTate1992]
* [M. Naor, O. Reingold, *Number-theoretic constructions of efficient pseudo-random functions*]
  [NaorReingold2004]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Finset BitString IteratedArithmetic
open scoped IteratedArithmetic

/-! ### Constant multiplication and 2-to-1 multiplexer -/

private def muxGate {n : ℕ} (sel a b : Circuit signature n 1) : Circuit signature n 1 :=
  orGate ![and2Gate sel a, and2Gate (notGate sel) b]

private theorem eval_muxGate {n : ℕ} (sel a b : Circuit signature n 1)
    (x : BitString n) (o : Fin 1) :
    (muxGate sel a b).eval interpretation x o =
      if sel.eval interpretation x 0 then a.eval interpretation x 0
      else b.eval interpretation x 0 := by
  simp only [muxGate, eval_orGate, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_and2Gate, eval_notGate]
  cases sel.eval interpretation x 0 <;> cases a.eval interpretation x 0 <;>
    cases b.eval interpretation x 0 <;> decide

private def constMulPartials (inW C outW : ℕ) : Circuit signature inW (inW * outW) :=
  packWords fun a r =>
    if ((C * 2 ^ a.val) % 2 ^ outW).testBit r.val then bitWire a else constGate inW false

private def constMulCircuit (inW C outW : ℕ) : Circuit signature inW outW :=
  (iteratedAddCircuit inW outW outW).comp (constMulPartials inW C outW)

private theorem eval_constMulCircuit (inW C outW : ℕ) (x : BitString inW) (k : Fin outW) :
    (constMulCircuit inW C outW).eval interpretation x k =
      ((BitString.equivFin inW x : ℕ) * C).testBit k.val := by
  dsimp only [constMulCircuit]
  rw [Circuit.eval_comp, eval_iteratedAddCircuit]
  set y := (constMulPartials inW C outW).eval interpretation x
  have hval : iteratedAddVal inW outW y =
      ∑ a : Fin inW, (x a).toNat * ((C * 2 ^ a.val) % 2 ^ outW) := by
    rw [show y = (constMulPartials inW C outW).eval interpretation x from rfl, constMulPartials,
      iteratedAddVal_eval_packWords]
    refine sum_congr rfl fun a _ => ?_
    have hlt : (x a).toNat * ((C * 2 ^ a.val) % 2 ^ outW) < 2 ^ outW := by
      cases x a
      · simp
      · simpa using Nat.mod_lt (C * 2 ^ a.val) (Nat.two_pow_pos outW)
    rw [← BitString.val_equivFin_testBit hlt]
    refine congrArg (fun f => (BitString.equivFin outW f : ℕ)) (funext fun r => ?_)
    cases hx : x a <;> cases hb : ((C * 2 ^ a.val) % 2 ^ outW).testBit r.val <;> simp [hx, hb]
  have hmod : iteratedAddVal inW outW y % 2 ^ outW =
      ((BitString.equivFin inW x : ℕ) * C) % 2 ^ outW := by
    rw [hval, BitString.val_equivFin_eq_sum, sum_mul, Finset.sum_nat_mod,
      Finset.sum_nat_mod (f := fun a : Fin inW => (x a).toNat * 2 ^ a.val * C)]
    refine congrArg (· % 2 ^ outW) (sum_congr rfl fun a _ => ?_)
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact congrArg (· % 2 ^ outW) (by ring)
  have h1 := Nat.testBit_mod_two_pow (iteratedAddVal inW outW y) outW k.val
  have h2 := Nat.testBit_mod_two_pow ((BitString.equivFin inW x : ℕ) * C) outW k.val
  rw [decide_eq_true k.isLt, Bool.true_and] at h1 h2
  rw [← h1, hmod, h2]

/-! ### Barrett quotient arithmetic and four-stage circuit -/

private theorem barrett_quotient_spec {B M P : ℕ} (hM : 1 ≤ M) (hP : P < 2 ^ B) :
    let I := (2 ^ B + M - 1) / M
    let Q' := (P * I) / 2 ^ B
    P * I < 2 ^ (2 * B) ∧ Q' < 2 ^ B ∧ Q' * M < P + M ∧
      (Q' * M ≤ P → P - Q' * M = P % M) ∧
      (P < Q' * M → P + M - Q' * M = P % M) := by
  dsimp only
  set I := (2 ^ B + M - 1) / M with hIdef
  set Q' := (P * I) / 2 ^ B with hQdef
  have h2Bpos : 0 < 2 ^ B := Nat.two_pow_pos B
  have hIM_ge : 2 ^ B ≤ I * M := by
    have hdm := Nat.div_add_mod (2 ^ B + M - 1) M
    have := Nat.mod_lt (2 ^ B + M - 1) hM
    rw [Nat.mul_comm, ← hIdef] at hdm
    omega
  have hIM_lt : I * M < 2 ^ B + M := by
    have := Nat.div_mul_le_self (2 ^ B + M - 1) M
    rw [← hIdef] at this
    omega
  have hI_le : I ≤ 2 ^ B := by
    have : 2 ^ B ≤ M * 2 ^ B := Nat.le_mul_of_pos_left _ hM
    refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    rw [Nat.mul_succ]
    omega
  have hPI_lt : P * I < 2 ^ (2 * B) := by
    have : 2 ^ (2 * B) = 2 ^ B * 2 ^ B := by rw [two_mul, pow_add]
    have := Nat.mul_le_mul (Nat.le_pred_of_lt hP) hI_le
    nlinarith
  have hQ'_lt : Q' < 2 ^ B := Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← two_mul])
  have hQ'M_lt : Q' * M < P + M := by
    rcases Nat.eq_zero_or_pos P with rfl | hPpos
    · simp only [Q', zero_mul, Nat.zero_div, zero_add]
      omega
    · have hdm := Nat.mul_le_mul_right M (Nat.div_mul_le_self (P * I) (2 ^ B))
      rw [← hQdef] at hdm
      exact Nat.lt_of_mul_lt_mul_right (by nlinarith : Q' * M * 2 ^ B < (P + M) * 2 ^ B)
  have hP_lt_succ : P < (Q' + 1) * M := by
    have hlt1 := Nat.lt_div_mul_add (a := P * I) (b := 2 ^ B) h2Bpos
    rw [← hQdef] at hlt1
    exact Nat.lt_of_mul_lt_mul_right (by nlinarith : P * 2 ^ B < (Q' + 1) * M * 2 ^ B)
  have hdm := Nat.div_add_mod P M
  refine ⟨hPI_lt, hQ'_lt, hQ'M_lt, fun hle => ?_, fun hlt => ?_⟩
  · have hq : P / M = Q' := Nat.div_eq_of_lt_le hle hP_lt_succ
    rw [hq, Nat.mul_comm] at hdm
    omega
  · have hQpos : 1 ≤ Q' := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hlt
      exact Nat.not_lt_zero P hlt
    have : (Q' - 1) * M + M = Q' * M := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hQpos]
    have hq : P / M = Q' - 1 := Nat.div_eq_of_lt_le (by omega) (by rwa [Nat.sub_add_cancel hQpos])
    rw [hq, Nat.mul_comm] at hdm
    omega

private def modConstWorkBits (B M : ℕ) : ℕ := max B (Nat.size M) + 2

private def modConstStep1 (B M : ℕ) : Circuit signature B (B + B) :=
  let I := (2 ^ B + M - 1) / M
  (Circuit.id signature B).append
    ((Circuit.wiring signature fun j : Fin B => ⟨B + j.val, by omega⟩).comp
      (constMulCircuit B I (2 * B)))

private def modConstStep2 (B M : ℕ) : Circuit signature (B + B) (B + modConstWorkBits B M) :=
  (Circuit.wiring signature (Fin.castAdd B)).append
    ((constMulCircuit B M (modConstWorkBits B M)).comp
      (Circuit.wiring signature (Fin.natAdd B)))

private def padLoWord (B W : ℕ) (k : Fin W) : Circuit signature (B + W) 1 :=
  if h : k.val < B then bitWire (Fin.castAdd W ⟨k.val, h⟩) else constGate (B + W) false

private def notHiWord (B W : ℕ) (k : Fin W) : Circuit signature (B + W) 1 :=
  notGate (bitWire (Fin.natAdd B k))

private def constWord (inW W C : ℕ) (k : Fin W) : Circuit signature inW 1 :=
  constGate inW (C.testBit k.val)

private def modConstFeed1 (B M : ℕ) :
    Circuit signature (B + modConstWorkBits B M) (3 * modConstWorkBits B M) :=
  let W := modConstWorkBits B M
  packWords ![padLoWord B W, notHiWord B W, constWord (B + W) W 1]

private def modConstFeed2 (B M : ℕ) :
    Circuit signature (B + modConstWorkBits B M) (4 * modConstWorkBits B M) :=
  let W := modConstWorkBits B M
  packWords ![padLoWord B W, constWord (B + W) W M, notHiWord B W, constWord (B + W) W 1]

private def modConstStep3 (B M : ℕ) :
    Circuit signature (B + modConstWorkBits B M)
      ((modConstWorkBits B M + 1) + (modConstWorkBits B M + 1)) :=
  let W := modConstWorkBits B M
  ((iteratedAddCircuit 3 W (W + 1)).comp (modConstFeed1 B M)).append
    ((iteratedAddCircuit 4 W (W + 1)).comp (modConstFeed2 B M))

private def modConstStep4 (B M : ℕ) :
    Circuit signature ((modConstWorkBits B M + 1) + (modConstWorkBits B M + 1)) (Nat.size M) :=
  let W := modConstWorkBits B M
  Circuit.pi fun j : Fin (Nat.size M) =>
    have hj : j.val < W + 1 := by
      have : j.val < Nat.size M := j.isLt
      have : Nat.size M ≤ max B (Nat.size M) := le_max_right _ _
      dsimp only [W, modConstWorkBits]
      omega
    muxGate
      (bitWire (Fin.castAdd (W + 1) (Fin.last W)))
      (bitWire (Fin.castAdd (W + 1) ⟨j.val, hj⟩))
      (bitWire (Fin.natAdd (W + 1) ⟨j.val, hj⟩))

/-- **Fixed-modulus Barrett reduction in fixed-depth `TC⁰`** [BeameCookHoover1986; ReifTate1992]:
computes `P % M` (in `Nat.size M` bits) from a `B`-bit unsigned input `P` in depth `≤ 48`. -/
def modConstCircuit (B M : ℕ) : Circuit signature B (Nat.size M) :=
  (modConstStep4 B M).comp ((modConstStep3 B M).comp ((modConstStep2 B M).comp (modConstStep1 B M)))

private theorem modConstWorkBits_bound {B M P : ℕ} (hP : P < 2 ^ B) :
    P + M < 2 ^ modConstWorkBits B M := by
  have hM_lt : M < 2 ^ Nat.size M := Nat.lt_size_self M
  have h1 : 2 ^ B ≤ 2 ^ max B (Nat.size M) := Nat.pow_le_pow_right two_pos (le_max_left _ _)
  have h2 : 2 ^ Nat.size M ≤ 2 ^ max B (Nat.size M) :=
    Nat.pow_le_pow_right two_pos (le_max_right _ _)
  have hpos := Nat.two_pow_pos (max B (Nat.size M))
  dsimp only [modConstWorkBits]
  rw [pow_add]
  omega

private theorem eval_modConstStep1_2 {B M : ℕ} (hM : 1 ≤ M) (x : BitString B) :
    let P := (BitString.equivFin B x : ℕ)
    let Q' := (P * ((2 ^ B + M - 1) / M)) / 2 ^ B
    let y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x
    (∀ k : Fin B, y2 (Fin.castAdd (modConstWorkBits B M) k) = x k) ∧
    (BitString.equivFin (modConstWorkBits B M) (fun k => y2 (Fin.natAdd B k)) : ℕ) = Q' * M := by
  set P : ℕ := (BitString.equivFin B x : ℕ)
  have hP : P < 2 ^ B := (BitString.equivFin B x).isLt
  have ⟨_, hQ'_lt, hQ'M_lt, _, _⟩ := barrett_quotient_spec hM hP
  set I := (2 ^ B + M - 1) / M
  set Q' := (P * I) / 2 ^ B
  have hQM_lt : Q' * M < 2 ^ modConstWorkBits B M := hQ'M_lt.trans (modConstWorkBits_bound hP)
  set y1 := (modConstStep1 B M).eval interpretation x
  have hy1_R : (BitString.equivFin B (fun k => y1 (Fin.natAdd B k)) : ℕ) = Q' := by
    rw [BitString.val_equivFin_eq_div_mod_of_testBit (s := B) (N := P * I),
      Nat.mod_eq_of_lt hQ'_lt]
    intro k
    simp only [y1, modConstStep1, circuit_simps, eval_constMulCircuit, P, I]
  refine ⟨fun k => by simp only [Circuit.eval_comp, modConstStep2, modConstStep1, circuit_simps,
      Circuit.id, id_eq], val_equivFin_eq_of_testBit hQM_lt fun k => ?_⟩
  simp only [Circuit.eval_comp, modConstStep2, circuit_simps, eval_constMulCircuit]
  change ((BitString.equivFin B (fun r => y1 (Fin.natAdd B r)) : ℕ) * M).testBit k.val = _
  rw [hy1_R]

private theorem eval_modConstFeeds {B M : ℕ} (hM : 1 ≤ M) (x : BitString B) :
    let P := (BitString.equivFin B x : ℕ)
    let Q' := (P * ((2 ^ B + M - 1) / M)) / 2 ^ B
    let y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x
    iteratedAddVal 3 (modConstWorkBits B M) ((modConstFeed1 B M).eval interpretation y2) =
      P + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1 ∧
    iteratedAddVal 4 (modConstWorkBits B M) ((modConstFeed2 B M).eval interpretation y2) =
      P + M + (2 ^ modConstWorkBits B M - 1 - Q' * M) + 1 := by
  set P : ℕ := (BitString.equivFin B x : ℕ)
  let W := modConstWorkBits B M
  have hP : P < 2 ^ B := (BitString.equivFin B x).isLt
  have hPM_lt : P + M < 2 ^ W := modConstWorkBits_bound hP
  have h1_lt : 1 < 2 ^ W :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right two_pos (Nat.le_add_left 2 _))
  set y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x with hy2_def
  obtain ⟨hy2_L, hy2_R⟩ := eval_modConstStep1_2 hM x
  have hpad :
      (BitString.equivFin W fun k => (padLoWord B W k).eval interpretation y2 0 : ℕ) = P := by
    refine val_equivFin_eq_of_testBit (lt_of_le_of_lt (Nat.le_add_right P M) hPM_lt) fun k => ?_
    dsimp only [padLoWord]
    split_ifs with hk
    · rw [eval_bitWire, hy2_def, hy2_L]
      exact (BitString.testBit_equivFin x ⟨k.val, hk⟩).symm
    · rw [eval_constGate]
      exact (Nat.testBit_lt_two_pow
        (hP.trans_le (Nat.pow_le_pow_right two_pos (by omega)))).symm
  have hnot : (BitString.equivFin W fun k => (notHiWord B W k).eval interpretation y2 0 : ℕ) =
      2 ^ W - 1 - ((P * ((2 ^ B + M - 1) / M)) / 2 ^ B) * M := by
    have hfn : (fun k => (notHiWord B W k).eval interpretation y2 0) =
        fun k => !y2 (Fin.natAdd B k) :=
      funext fun _ => by simp only [notHiWord, eval_notGate, eval_bitWire]
    rw [hfn, BitString.val_equivFin_not, hy2_def, hy2_R]
  have hconst (C : ℕ) (hC : C < 2 ^ W) :
      (BitString.equivFin W fun k =>
        (constWord (B + W) W C k).eval interpretation y2 0 : ℕ) = C := by
    simpa [constWord] using BitString.val_equivFin_testBit hC
  refine ⟨?_, ?_⟩
  · simp only [modConstFeed1, iteratedAddVal_eval_packWords, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hpad hnot) (hconst 1 h1_lt)
  · simp only [modConstFeed2, iteratedAddVal_eval_packWords, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hM' := hconst M (lt_of_le_of_lt (Nat.le_add_left M P) hPM_lt)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hpad hM') hnot) (hconst 1 h1_lt)

/-- `modConstCircuit B M` computes the `Nat.size M` bits of `(BitString.equivFin B x : ℕ) % M`. -/
theorem eval_modConstCircuit {B M : ℕ} (x : BitString B) (j : Fin (Nat.size M)) :
    (modConstCircuit B M).eval interpretation x j =
      ((BitString.equivFin B x : ℕ) % M).testBit j.val := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr fun h0 => Fin.elim0 (Nat.size_zero ▸ (h0 ▸ j))
  set P : ℕ := (BitString.equivFin B x : ℕ)
  let W := modConstWorkBits B M
  have hP : P < 2 ^ B := (BitString.equivFin B x).isLt
  have ⟨_, _, hQ'M_lt, hcase_le, hcase_lt⟩ := barrett_quotient_spec hM hP
  set Q' := (P * ((2 ^ B + M - 1) / M)) / 2 ^ B
  have hPM_lt : P + M < 2 ^ W := modConstWorkBits_bound hP
  have hQM_lt : Q' * M < 2 ^ W := hQ'M_lt.trans hPM_lt
  have hPM_ltW : P % M < 2 ^ W :=
    (Nat.mod_lt P hM).trans (lt_of_le_of_lt (Nat.le_add_left M P) hPM_lt)
  have hjW : j.val < W :=
    j.isLt.trans_le ((le_max_right B (Nat.size M)).trans (Nat.le_add_right _ 2))
  set y2 := ((modConstStep2 B M).comp (modConstStep1 B M)).eval interpretation x
  obtain ⟨hS1, hS2⟩ := eval_modConstFeeds hM x
  change iteratedAddVal 3 (modConstWorkBits B M) ((modConstFeed1 B M).eval interpretation y2) =
      P + (2 ^ W - 1 - Q' * M) + 1 at hS1
  change iteratedAddVal 4 (modConstWorkBits B M) ((modConstFeed2 B M).eval interpretation y2) =
      P + M + (2 ^ W - 1 - Q' * M) + 1 at hS2
  have htb_mod : ((P % M) + 2 ^ W).testBit j.val = (P % M).testBit j.val := by
    have htb := Nat.testBit_mod_two_pow (P % M + 2 ^ W) W j.val
    simpa [Nat.add_mod_right, Nat.mod_eq_of_lt hPM_ltW, hjW] using htb.symm
  rw [modConstCircuit, Circuit.eval_comp, Circuit.eval_comp]
  change (modConstStep4 B M).eval interpretation ((modConstStep3 B M).eval interpretation y2) j = _
  simp only [modConstStep4, modConstStep3, Circuit.eval_pi, Circuit.eval_append, Circuit.eval_comp,
    eval_muxGate, eval_bitWire, Fin.append_left, Fin.append_right, eval_iteratedAddCircuit,
    Fin.val_last]
  rw [hS1, hS2]
  have hlt2 : P + (2 ^ W - 1 - Q' * M) + 1 < 2 ^ (W + 1) := by
    rw [pow_succ]
    omega
  rw [Nat.testBit_eq_decide_le hlt2]
  by_cases hle : Q' * M ≤ P
  · have hS1_eq : P + (2 ^ W - 1 - Q' * M) + 1 = P % M + 2 ^ W := by
      rw [← hcase_le hle]
      omega
    rw [hS1_eq, decide_eq_true (by omega), ite_eq_left rfl, htb_mod]
  · have hS2_eq : P + M + (2 ^ W - 1 - Q' * M) + 1 = P % M + 2 ^ W := by
      rw [← hcase_lt (by omega)]
      omega
    rw [decide_eq_false (by omega), ite_eq_right Bool.false_ne_true, hS2_eq, htb_mod]

/-! ### Budget for `modConstCircuit` -/

/-- Coarse polynomial bound `poly(B, ℓ)` covering both gate count and wire count of
`modConstCircuit B M` (`ℓ = Nat.size M`). -/
@[expose] def modConstWireBound (B ℓ : ℕ) : ℕ :=
  200000 * (B + ℓ + 2) ^ 5 + 20000

private theorem modConstCircuit_budget (B M : ℕ) :
    HasBudget (modConstCircuit B M) 48
      (modConstWireBound B (Nat.size M)) (modConstWireBound B (Nat.size M)) := by
  set U := B + Nat.size M + 2
  set W := modConstWorkBits B M
  have hU2 : 2 ≤ U := by omega
  have hBU : B + 1 ≤ U := by omega
  have hLU : Nat.size M ≤ U := by omega
  have hW : W ≤ U := by
    have := max_le (show B ≤ B + Nat.size M by omega) (show Nat.size M ≤ B + Nat.size M by omega)
    dsimp only [W, modConstWorkBits, U]
    omega
  have hU05 : 32 ≤ U ^ 5 := by simpa using two_pow_mul_pow_le (a := 0) (b := 5) hU2 (by decide)
  have hU15 : 16 * U ≤ U ^ 5 := by simpa using two_pow_mul_pow_le (a := 1) (b := 5) hU2 (by decide)
  have hU25 : 8 * U ^ 2 ≤ U ^ 5 := two_pow_mul_pow_le (a := 2) (b := 5) hU2 (by decide)
  have hU35 : 4 * U ^ 3 ≤ U ^ 5 := two_pow_mul_pow_le (a := 3) (b := 5) hU2 (by decide)
  have hcm (C outW : ℕ) (ho : outW ≤ 2 * U) :
      HasBudget (constMulCircuit B C outW) 15 (2000 * U ^ 5 + 20) (2000 * U ^ 5 + 20) := by
    have hadd := iteratedAddCircuit_budget_uniform (m := B) (w := outW) (outW := outW)
      hBU (by omega : outW + 2 ≤ 3 * U) (by omega)
    have hpart : HasBudget (constMulPartials B C outW) 1 (B * outW) 0 := by
      refine (HasBudget.packWords (d := 1) (s := 1) (w := 0) fun a _ => ?_).mono
        le_rfl (by omega) (by omega)
      split_ifs
      · exact (HasBudget.bitWire a).mono (by omega) (by omega) le_rfl
      · exact HasBudget.constGate B false
    have hBout : B * outW ≤ 2 * U ^ 2 := by nlinarith
    exact (hadd.comp hpart).mono (by omega) (by nlinarith) (by nlinarith)
  have hstep1 : HasBudget (modConstStep1 B M) 15 (2000 * U ^ 5 + 20) (2000 * U ^ 5 + 20) :=
    ((HasBudget.id B).append ((HasBudget.wiring _).comp (hcm _ (2 * B) (by omega)))).mono
      (by omega) (by omega) (by omega)
  have hstep2 : HasBudget (modConstStep2 B M) 15 (2000 * U ^ 5 + 20) (2000 * U ^ 5 + 20) :=
    ((HasBudget.wiring _).append ((hcm M W (by omega)).comp (HasBudget.wiring _))).mono
      (by omega) (by omega) (by omega)
  have hfeed {k : ℕ} (w : Fin k → Fin W → Circuit signature (B + W) 1)
      (hw : ∀ i j, HasBudget (w i j) 1 1 1) : HasBudget (packWords w) 1 (k * U) (k * U) :=
    (HasBudget.packWords hw).mono le_rfl (by nlinarith) (by nlinarith)
  have hpadB (k : Fin W) : HasBudget (padLoWord B W k) 1 1 1 := by
    dsimp only [padLoWord]
    split_ifs
    · exact (HasBudget.bitWire _).mono (by omega) (by omega) (by omega)
    · exact (HasBudget.constGate _ false).mono le_rfl le_rfl (by omega)
  have hconstB (C : ℕ) (k : Fin W) : HasBudget (constWord (B + W) W C k) 1 1 1 :=
    (HasBudget.constGate _ _).mono le_rfl le_rfl (by omega)
  have hf1 : HasBudget (modConstFeed1 B M) 1 (3 * U) (3 * U) :=
    hfeed _ fun i k => by
      fin_cases i
      · exact hpadB k
      · exact (HasBudget.bitWire _).notGate
      · exact hconstB 1 k
  have hf2 : HasBudget (modConstFeed2 B M) 1 (4 * U) (4 * U) :=
    hfeed _ fun i k => by
      fin_cases i
      · exact hpadB k
      · exact hconstB M k
      · exact (HasBudget.bitWire _).notGate
      · exact hconstB 1 k
  have ha3 := iteratedAddCircuit_budget_uniform (m := 3) (w := W) (outW := W + 1)
    (M := 4) (W := 2 * U) le_rfl (by omega) (by omega)
  have ha4 := iteratedAddCircuit_budget_uniform (m := 4) (w := W) (outW := W + 1)
    (M := 5) (W := 2 * U) le_rfl (by omega) (by omega)
  have hstep3 : HasBudget (modConstStep3 B M) 15 (130000 * U ^ 5 + 400) (130000 * U ^ 5 + 400) :=
    ((ha3.comp hf1).append (ha4.comp hf2)).mono (by omega) (by nlinarith) (by nlinarith)
  have hstep4 : HasBudget (modConstStep4 B M) 3 (5 * U) (8 * U) := by
    refine (HasBudget.pi (d := 3) (s := 5) (w := 8) fun _ => ?_).mono
      le_rfl (by nlinarith) (by nlinarith)
    refine (HasBudget.orGate (d := 2) (s := 2) (w := 3) fun i => ?_).mono
      le_rfl (by omega) (by omega)
    fin_cases i
    · exact ((HasBudget.bitWire _).and2Gate (HasBudget.bitWire _)).mono
        (by omega) (by omega) (by omega)
    · exact ((HasBudget.bitWire _).notGate.and2Gate (HasBudget.bitWire _)).mono
        (by omega) (by omega) (by omega)
  have hbound : 200000 * U ^ 5 + 20000 = modConstWireBound B (Nat.size M) := rfl
  refine (hstep4.comp (hstep3.comp (hstep2.comp hstep1))).mono (by omega) ?_ ?_
  · rw [← hbound]
    nlinarith
  · rw [← hbound]
    nlinarith

/-- `modConstCircuit B M` has fixed depth at most `48`. -/
theorem depth_modConstCircuit_le (B M : ℕ) : (modConstCircuit B M).depth ≤ 48 :=
  (modConstCircuit_budget B M).depth_le

/-- Polynomial gate-count and wire-count bounds for `modConstCircuit B M`. -/
theorem size_and_totalFanIn_modConstCircuit_le (B M : ℕ) :
    (modConstCircuit B M).size ≤ modConstWireBound B (Nat.size M) ∧
    (modConstCircuit B M).totalFanIn ≤ modConstWireBound B (Nat.size M) :=
  (modConstCircuit_budget B M).size_and_totalFanIn

/-- **Fixed-modulus Barrett reduction in fixed-depth `TC⁰`** [BeameCookHoover1986; ReifTate1992]:
for any `M : ℕ` and bit-width `B`, computing `P % M` (in `Nat.size M` bits; vacuous when
`M = 0`, where `Nat.size 0 = 0`) from a `B`-bit input `P` has a threshold circuit of fixed depth
`≤ 48` and gate/wire count at most `modConstWireBound B (Nat.size M) = poly(B, Nat.size M)`. -/
theorem exists_modConst_circuit {B M : ℕ} :
    ∃ C : Circuit signature B (Nat.size M),
      (∀ x j, C.eval interpretation x j = ((BitString.equivFin B x : ℕ) % M).testBit j.val) ∧
      C.depth ≤ 48 ∧
      C.size ≤ modConstWireBound B (Nat.size M) ∧
      C.totalFanIn ≤ modConstWireBound B (Nat.size M) :=
  ⟨modConstCircuit B M, eval_modConstCircuit,
    (modConstCircuit_budget B M).depth_le,
    (modConstCircuit_budget B M).size_le,
    (modConstCircuit_budget B M).totalFanIn_le⟩

/-! ### Fixed-modulus subset products -/

/-- Exact fixed-modulus subset product `(α₀ * ∏_{i, x i} α_i) % M`. -/
@[expose] def modSubsetProdVal (M : ℕ) {n : ℕ} (α₀ : ℕ) (α : Fin n → ℕ) (x : BitString n) : ℕ :=
  (α₀ * ∏ i : Fin n, if x i then α i else 1) % M

private def subsetProdInputs (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    Circuit signature n ((n + 1) * Nat.size M) :=
  packWords fun a k =>
    if h0 : a.val = 0 then
      constGate n ((α₀ % M).testBit k.val)
    else
      let i : Fin n := ⟨a.val - 1, by omega⟩
      let aBit := (α i % M).testBit k.val
      let oneBit := (1 % M).testBit k.val
      if aBit = oneBit then constGate n aBit
      else if aBit then bitWire i
      else notGate (bitWire i)

/-- **Fixed-modulus subset product in fixed-depth `TC⁰`** [NaorReingold2004]:
computes `x ↦ (α₀ * ∏_{i, x i} α_i) % M` (in `Nat.size M` bits) in depth `≤ 97`. -/
noncomputable def modSubsetProdCircuit (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    Circuit signature n (Nat.size M) :=
  let ℓ := Nat.size M
  (modConstCircuit ((n + 1) * ℓ) M).comp
    ((iteratedMulCircuit (n + 1) ℓ ((n + 1) * ℓ)).comp (subsetProdInputs n M α₀ α))

/-- Coarse polynomial bound `poly(n, ℓ)` covering both gate count and wire count of
`modSubsetProdCircuit n M α₀ α` (`ℓ = Nat.size M`). -/
@[expose] def modSubsetProdWireBound (n ℓ : ℕ) : ℕ :=
  (n + 1) * ℓ + iteratedMulWireBound (n + 1) ℓ ((n + 1) * ℓ) +
    modConstWireBound ((n + 1) * ℓ) ℓ

/-- `modSubsetProdCircuit n M α₀ α` computes the `Nat.size M` bits of
`modSubsetProdVal M α₀ α x`. -/
theorem eval_modSubsetProdCircuit {n M : ℕ} (α₀ : ℕ) (α : Fin n → ℕ)
    (x : BitString n) (j : Fin (Nat.size M)) :
    (modSubsetProdCircuit n M α₀ α).eval interpretation x j =
      (modSubsetProdVal M α₀ α x).testBit j.val := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr fun h0 => Fin.elim0 (Nat.size_zero ▸ (h0 ▸ j))
  have hMlt : M < 2 ^ Nat.size M := Nat.lt_size_self M
  set y1 := (subsetProdInputs n M α₀ α).eval interpretation x
  have hprod : iteratedMulVal (n + 1) (Nat.size M) y1 =
      (α₀ % M) * ∏ i : Fin n, if x i then α i % M else 1 % M := by
    rw [show y1 = (subsetProdInputs n M α₀ α).eval interpretation x from rfl, subsetProdInputs,
      iteratedMulVal_eval_packWords, Fin.prod_univ_succ]
    congr 1
    · simpa using BitString.val_equivFin_testBit ((Nat.mod_lt α₀ hM).trans hMlt)
    · refine prod_congr rfl fun i _ => ?_
      have hlt : (if x i then α i % M else 1 % M) < 2 ^ Nat.size M := by
        split_ifs <;> exact (Nat.mod_lt _ hM).trans hMlt
      rw [← BitString.val_equivFin_testBit hlt]
      refine congrArg (fun f => (BitString.equivFin (Nat.size M) f : ℕ)) (funext fun k => ?_)
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta]
      cases ha : (α i % M).testBit k.val <;> cases ho : (1 % M).testBit k.val <;>
        cases hxi : x i <;> simp [ha, ho, hxi]
  have hprod_lt : iteratedMulVal (n + 1) (Nat.size M) y1 < 2 ^ ((n + 1) * Nat.size M) := by
    unfold iteratedMulVal
    refine lt_of_le_of_lt (prod_le_prod fun a _ =>
      Nat.le_sub_one_of_lt (BitString.equivFin (Nat.size M) (BitString.block y1 a)).isLt) ?_
    simpa only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm] using
      Nat.pow_lt_pow_left (Nat.sub_one_lt (Nat.two_pow_pos _).ne') (Nat.succ_ne_zero n)
  have hprod_mod : iteratedMulVal (n + 1) (Nat.size M) y1 % M = modSubsetProdVal M α₀ α x := by
    rw [hprod, modSubsetProdVal, Nat.mul_mod, Nat.mul_mod α₀, Nat.mod_mod]
    congr 2
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (f := fun i : Fin n => if x i then α i else 1)]
    congr 1
    exact prod_congr rfl fun i _ => by cases x i <;> simp
  dsimp only [modSubsetProdCircuit]
  rw [Circuit.eval_comp, Circuit.eval_comp, eval_modConstCircuit,
    val_equivFin_eq_of_testBit hprod_lt
      (fun k => eval_iteratedMulCircuit (n + 1) (Nat.size M) ((n + 1) * Nat.size M) y1 k),
    hprod_mod]

private theorem modSubsetProdCircuit_budget (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    HasBudget (modSubsetProdCircuit n M α₀ α) 97
      (modSubsetProdWireBound n (Nat.size M)) (modSubsetProdWireBound n (Nat.size M)) := by
  have hin :
      HasBudget (subsetProdInputs n M α₀ α) 1 ((n + 1) * Nat.size M) ((n + 1) * Nat.size M) := by
    refine (HasBudget.packWords (d := 1) (s := 1) (w := 1) fun a k => ?_).mono
      le_rfl (by omega) (by omega)
    split_ifs with h0
    · exact (HasBudget.constGate n _).mono le_rfl le_rfl (by omega)
    · dsimp only
      split_ifs
      · exact (HasBudget.constGate n _).mono le_rfl le_rfl (by omega)
      · exact (HasBudget.bitWire _).mono (by omega) (by omega) (by omega)
      · exact (HasBudget.bitWire _).notGate
  dsimp only [modSubsetProdWireBound]
  exact ((modConstCircuit_budget ((n + 1) * Nat.size M) M).comp
    ((iteratedMulCircuit_budget (n + 1) (Nat.size M) ((n + 1) * Nat.size M)).comp hin)).mono
    (by omega) (by omega) (by omega)

/-- `modSubsetProdCircuit n M α₀ α` has fixed depth at most `97`. -/
theorem depth_modSubsetProdCircuit_le (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    (modSubsetProdCircuit n M α₀ α).depth ≤ 97 :=
  (modSubsetProdCircuit_budget n M α₀ α).depth_le

/-- Polynomial gate-count and wire-count bounds for `modSubsetProdCircuit n M α₀ α`. -/
theorem size_and_totalFanIn_modSubsetProdCircuit_le (n M : ℕ) (α₀ : ℕ) (α : Fin n → ℕ) :
    (modSubsetProdCircuit n M α₀ α).size ≤ modSubsetProdWireBound n (Nat.size M) ∧
    (modSubsetProdCircuit n M α₀ α).totalFanIn ≤ modSubsetProdWireBound n (Nat.size M) :=
  (modSubsetProdCircuit_budget n M α₀ α).size_and_totalFanIn

/-- **Fixed-modulus subset products in fixed-depth `TC⁰`** [NaorReingold2004]:
for any modulus `M : ℕ`, `x ↦ (α₀ * ∏_{i, x i} α_i) % M` (in `Nat.size M` bits; vacuous on
`Fin (Nat.size 0)` when `M = 0`, where `Nat.size 0 = 0`) has a threshold circuit of fixed depth
`≤ 97` (independent of `n`, `M`, `α₀`, `α`) and gate and wire counts bounded by
`modSubsetProdWireBound n (Nat.size M) = poly(n, Nat.size M)`. -/
theorem exists_modSubsetProd_circuit {n M : ℕ} (α₀ : ℕ) (α : Fin n → ℕ) :
    ∃ C : Circuit signature n (Nat.size M),
      (∀ x j, C.eval interpretation x j = (modSubsetProdVal M α₀ α x).testBit j.val) ∧
      C.depth ≤ 97 ∧
      C.size ≤ modSubsetProdWireBound n (Nat.size M) ∧
      C.totalFanIn ≤ modSubsetProdWireBound n (Nat.size M) :=
  ⟨modSubsetProdCircuit n M α₀ α, eval_modSubsetProdCircuit α₀ α,
    (modSubsetProdCircuit_budget n M α₀ α).depth_le,
    (modSubsetProdCircuit_budget n M α₀ α).size_le,
    (modSubsetProdCircuit_budget n M α₀ α).totalFanIn_le⟩

end Cslib.Circuits.Boolean.Threshold
