/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FixedPointExp.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.Complex.Exponential

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Logic.Function.Iterate
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial-time fixed-point approximations of `π` and `exp(-z)`

Deterministic pure-`ℕ` fixed-point arithmetic certified under multi-tape Turing machine polynomial
time (`Turing.MultiTapeTM.ComputableInPolyTime`) in unary precision `qBits` (with binary numerator
`zFp` for `expNegSeries`, and additionally unary exponent `K` for `expNegPow`):

1. `Cslib.FixedPointExp.piApprox` (defined with its error bound in
   `CslibFrontier.Computability.PolyTime.FixedPointExp.Pi`): Machin-formula fixed-point
   approximation of `π` to `qBits` fractional bits, certified polynomial-time here.
2. `Cslib.FixedPointExp.expNegSeries` and `Cslib.FixedPointExp.expNegPow`: alternating Taylor
   series for `exp(-z)` on `[0, 1]` (certified via `Real.exp_bound` and
   `Nat.factorial_mul_pow_le_factorial`) and `K`-fold range-reduced powering for `exp(-K * z)`.

## Main definitions

* `Cslib.FixedPointExp.piApprox`: `qBits`-bit fixed-point approximation of `π` (re-exported from
  `CslibFrontier.Computability.PolyTime.FixedPointExp.Pi`).
* `Cslib.FixedPointExp.expNegSeries`: `qBits`-bit fixed-point approximation to
  `2 ^ qBits * exp(-min zFp (2 ^ qBits) / 2 ^ qBits)` (clamping `zFp` to `2 ^ qBits`).
* `Cslib.FixedPointExp.expNegPow`: `K`-fold range-reduced fixed-point approximation to
  `2 ^ qBits * exp(-K * min zFp (2 ^ qBits) / 2 ^ qBits)` (clamping `zFp` to `2 ^ qBits`).

## Main results

* `Cslib.FixedPointExp.abs_piApprox_div_sub_pi_le`,
  `Cslib.FixedPointExp.computableInPolyTime_piApprox`: error and polynomial-time certificates for
  `piApprox` (unary `qBits`).
* `Cslib.FixedPointExp.abs_expNegSeries_div_sub_exp_le`,
  `Cslib.FixedPointExp.computableInPolyTime_expNegSeries`: error bound (for `zFp ≤ 2 ^ qBits`) and
  polynomial-time certificate for `expNegSeries` (unary `qBits`, binary `zFp`).
* `Cslib.FixedPointExp.abs_expNegPow_div_sub_exp_le`,
  `Cslib.FixedPointExp.computableInPolyTime_expNegPow`: error bound (for `zFp ≤ 2 ^ qBits`) and
  polynomial-time certificate for `expNegPow` (unary `qBits` and exponent `K`, binary `zFp`;
  i.e., `poly(qBits, log zFp, K)` via `K`-fold repeated multiplication rather than `poly(log K)`).
-/

public section

namespace Cslib.FixedPointExp

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] binary_div' binary_min'

/-! ### 1. Polynomial-time certificate for `piApprox` -/

/-- Binary encoding of `ArctanState` in field order `(idx, powTerm, acc)` via
`encProd encNat (encProd encNat encNat)`. -/
private enc_structure encArctanState : ArctanState where
  idx : encNat, powTerm : encNat, acc : encNat

private theorem computableInPolyTime_arctanInvApprox (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => arctanInvApprox d p.1 p.2)
      (encProd encUnary encUnary) encNat := by
  have hstep : ComputableInPolyTime (arctanStep (d * d)) encArctanState encArctanState := by
    have hcond : ComputableInPolyTime (fun st : ArctanState => decide (st.idx % 2 = 0))
        encArctanState encBool :=
      (binary_mod' (encArctanState_idx_polyTime .id') (const 2)).decide_eq' (const 0)
    polytime [arctanStep]
  have := binary_two_pow
  have hiter := iterate (encIn := encProd encUnary encUnary) (encState := encArctanState)
    (count := fun p : ℕ × ℕ => 2 * p.2)
    (init := fun p : ℕ × ℕ => (⟨0, 2 ^ p.1 / d, 0⟩ : ArctanState))
    (by polytime) (by polytime) hstep
    (bound := fun p => 12 * (encProd encUnary encUnary p).length + 20) (by growth_poly)
    (fun p i hi => by
      have hinv := arctanStep_inv d p.1 i
      have hidx : ((arctanStep (d * d))^[i] ⟨0, 2 ^ p.1 / d, 0⟩).idx = i := by
        simpa using arctanStep_idx (d * d) ⟨0, 2 ^ p.1 / d, 0⟩ i
      dsimp only at hinv
      have hacc_le : ((arctanStep (d * d))^[i] ⟨0, 2 ^ p.1 / d, 0⟩).acc ≤ 2 ^ p.1 := by
        split_ifs at hinv
        exacts [(Nat.le_add_right _ _).trans hinv.2, hinv.2.2]
      have hl1 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi Nat.lt_two_pow_self)
      have hl2 :=
        length_encNat_le_of_lt_two_pow (hinv.1.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
      have hl3 :=
        length_encNat_le_of_lt_two_pow (hacc_le.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
      simp only [encArctanState_apply, length_encProd, encUnary_apply, List.length_replicate,
        hidx] at hl1 hl2 hl3 ⊢
      omega)
  exact encArctanState_acc_polyTime hiter

@[local fun_prop]
private theorem computableInPolyTime_piGuard : ComputableInPolyTime piGuard encUnary encUnary := by
  have := binary_clog_two
  polytime [piGuard]

/-- `piApprox` is computable in polynomial time in unary precision `qBits`. -/
@[fun_prop]
theorem computableInPolyTime_piApprox : ComputableInPolyTime piApprox encUnary encNat := by
  have hargs : ComputableInPolyTime (fun q => (q + piGuard q, q + 4))
      encUnary (encProd encUnary encUnary) := by polytime
  have ha5 := (computableInPolyTime_arctanInvApprox 5).comp' hargs
  have ha239 := (computableInPolyTime_arctanInvApprox 239).comp' hargs
  have hhalf : ComputableInPolyTime (fun q => 2 ^ (piGuard q - 1)) encUnary encNat :=
    binary_two_pow.comp' (g := fun q => piGuard q - 1) (by polytime)
  have hraw : ComputableInPolyTime (fun q => 16 * arctanInvApprox 5 (q + piGuard q) (q + 4) -
      4 * arctanInvApprox 239 (q + piGuard q) (q + 4)) encUnary encNat := by polytime
  unfold piApprox
  exact binary_div' (binary_add' hraw hhalf) (binary_two_pow.comp computableInPolyTime_piGuard)

/-! ### 2. Pure-`ℕ` fixed-point `exp(-z)` and range-reduced powering -/

/-- Fixed-point parameters `(scale, zFp)` for the alternating Taylor loop of `exp(-z)`. -/
private structure ExpNegParam where
  /-- Fixed-point scale `2 ^ qBits`. -/
  scale : ℕ
  /-- Clamped fixed-point numerator `min zFp scale`. -/
  zFp : ℕ

/-- Binary encoding of `ExpNegParam` in field order `(scale, zFp)` via `encProd encNat encNat`. -/
private enc_structure encExpNegParam : ExpNegParam where
  scale : encNat, zFp : encNat

/-- State of the fixed-point `exp(-z)` Taylor loop: term index `idx`, current term `term`, and
running alternating partial sum `acc`. -/
private structure ExpNegState where
  /-- Current series index `j`. -/
  idx : ℕ
  /-- Current fixed-point Taylor term `⌊scale * z^j / j!⌋`. -/
  term : ℕ
  /-- Current alternating partial sum accumulator. -/
  acc : ℕ

/-- Binary encoding of `ExpNegState` in field order `(idx, term, acc)` via
`encProd encNat (encProd encNat encNat)`. -/
private enc_structure encExpNegState : ExpNegState where
  idx : encNat, term : encNat, acc : encNat

private def expNegStep (par : ExpNegParam) (st : ExpNegState) : ExpNegState :=
  let acc' := if st.idx % 2 = 0 then st.acc + st.term else st.acc - st.term
  let term' := (st.term * par.zFp) / ((st.idx + 1) * par.scale)
  ⟨st.idx + 1, term', acc'⟩

/-- Fixed-point approximation to `2 ^ qBits * exp(-min zFp (2 ^ qBits) / 2 ^ qBits)` using
`2 * (qBits + 2)` terms. Inputs with `zFp > 2 ^ qBits` are clamped to `min zFp (2 ^ qBits)`
(matching `expNegSeries qBits (2 ^ qBits)`). -/
def expNegSeries (qBits zFp : ℕ) : ℕ :=
  let S := 2 ^ qBits
  let zC := min zFp S
  ((expNegStep ⟨S, zC⟩)^[2 * (qBits + 2)] ⟨0, S, 0⟩).acc

/-- Range-reduced fixed-point approximation to
`2 ^ qBits * exp(-K * min zFp (2 ^ qBits) / 2 ^ qBits)` via `K`-fold fixed-point multiplication
`(P_r * base) / 2 ^ qBits` starting from `2 ^ qBits`. Because `base := expNegSeries qBits zFp`
clamps `zFp` to `min zFp (2 ^ qBits)`, inputs with `zFp > 2 ^ qBits` evaluate identically to
`zFp = 2 ^ qBits`. -/
def expNegPow (qBits zFp K : ℕ) : ℕ :=
  let S := 2 ^ qBits
  let b := expNegSeries qBits zFp
  (fun p => (p * b) / S)^[K] S

private theorem expNegStep_idx (par : ExpNegParam) (st : ExpNegState) (i : ℕ) :
    ((expNegStep par)^[i] st).idx = st.idx + i :=
  Function.Semiconj.iterate_right_add_one (g := ExpNegState.idx) (f := expNegStep par)
    (fun _ => rfl) i st

private theorem expNegStep_inv (S zC : ℕ) (hz : zC ≤ S) (i : ℕ) :
    let st := (expNegStep ⟨S, zC⟩)^[i] ⟨0, S, 0⟩
    st.term ≤ S ∧ (if i % 2 = 0 then st.acc + st.term ≤ S else st.term ≤ st.acc ∧ st.acc ≤ S) := by
  induction i with
  | zero => simp
  | succ i ih =>
    set st := (expNegStep ⟨S, zC⟩)^[i] ⟨0, S, 0⟩ with hst_def
    have hidx : st.idx = i := by simpa [hst_def] using expNegStep_idx ⟨S, zC⟩ ⟨0, S, 0⟩ i
    have hterm_le : (st.term * zC) / ((i + 1) * S) ≤ st.term := Nat.div_le_of_le_mul <| by
      nlinarith [Nat.mul_le_mul_left st.term hz, Nat.zero_le (i * S * st.term)]
    rw [Function.iterate_succ_apply']
    dsimp only [expNegStep] at ih ⊢
    rw [← hst_def, hidx]
    split_ifs at ih ⊢ <;> omega

/-- `expNegSeries qBits zFp` stays in `[0, 2 ^ qBits]`. -/
theorem expNegSeries_le (qBits zFp : ℕ) : expNegSeries qBits zFp ≤ 2 ^ qBits := by
  have hinv := expNegStep_inv (2 ^ qBits) (min zFp (2 ^ qBits)) (min_le_right _ _) (2 * (qBits + 2))
  have hev : (2 * (qBits + 2)) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte] at hinv
  change ((expNegStep ⟨2 ^ qBits, min zFp (2 ^ qBits)⟩)^[2 * (qBits + 2)] ⟨0, 2 ^ qBits, 0⟩).acc ≤ _
  omega

private theorem expNegPow_step_le (S b : ℕ) (hb : b ≤ S) (p : ℕ) (hp : p ≤ S) :
    (p * b) / S ≤ S :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul hp hb)

/-- `expNegPow qBits zFp K` stays in `[0, 2 ^ qBits]`. -/
theorem expNegPow_le (qBits zFp K : ℕ) : expNegPow qBits zFp K ≤ 2 ^ qBits := by
  unfold expNegPow
  have hb := expNegSeries_le qBits zFp
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    exact expNegPow_step_le _ _ hb _ ih

/-- `expNegSeries` is computable in polynomial time with `qBits` in unary and `zFp` in binary. -/
@[fun_prop]
theorem computableInPolyTime_expNegSeries :
    ComputableInPolyTime (fun p : ℕ × ℕ => expNegSeries p.1 p.2)
      (encProd encUnary encNat) encNat := by
  have := binary_two_pow
  have hstep : ComputableInPolyTime (fun q : ExpNegParam × ExpNegState => expNegStep q.1 q.2)
      (encProd encExpNegParam encExpNegState) encExpNegState := by
    have hcond : ComputableInPolyTime
        (fun q : ExpNegParam × ExpNegState => decide (q.2.idx % 2 = 0))
        (encProd encExpNegParam encExpNegState) encBool :=
      (binary_mod' (encExpNegState_idx_polyTime (snd encExpNegParam encExpNegState))
        (const 2)).decide_eq' (const 0)
    polytime [expNegStep]
  have hiter := iterateWith (encIn := encProd encUnary encNat) (encPar := encExpNegParam)
    (encState := encExpNegState)
    (par := fun p : ℕ × ℕ => (⟨2 ^ p.1, min p.2 (2 ^ p.1)⟩ : ExpNegParam))
    (count := fun p : ℕ × ℕ => 2 * (p.1 + 2))
    (init := fun p : ℕ × ℕ => (⟨0, 2 ^ p.1, 0⟩ : ExpNegState))
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun p => 12 * (encProd encUnary encNat p).length + 30) (by growth_poly)
    (fun p i hi => by
      have hinv := expNegStep_inv (2 ^ p.1) (min p.2 (2 ^ p.1)) (min_le_right _ _) i
      have hidx : ((expNegStep ⟨2 ^ p.1, min p.2 (2 ^ p.1)⟩)^[i] ⟨0, 2 ^ p.1, 0⟩).idx = i := by
        simpa using expNegStep_idx ⟨2 ^ p.1, min p.2 (2 ^ p.1)⟩ ⟨0, 2 ^ p.1, 0⟩ i
      dsimp only at hinv
      have ha_le : ((expNegStep ⟨2 ^ p.1, min p.2 (2 ^ p.1)⟩)^[i] ⟨0, 2 ^ p.1, 0⟩).acc ≤
          2 ^ p.1 := by
        split_ifs at hinv <;> omega
      have hl1 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi Nat.lt_two_pow_self)
      have hl2 :=
        length_encNat_le_of_lt_two_pow (hinv.1.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
      have hl3 :=
        length_encNat_le_of_lt_two_pow (ha_le.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
      simp only [encExpNegState_apply, length_encProd, encUnary_apply, List.length_replicate,
        hidx] at hl1 hl2 hl3 ⊢
      omega)
  exact encExpNegState_acc_polyTime hiter

/-- `expNegPow` is computable in polynomial time with `qBits` and `K` in unary and `zFp` in binary.

Because `expNegPow` performs `K`-fold repeated fixed-point multiplication, this certifies
`poly(qBits, log zFp, K)` (`encProd (encProd encUnary encNat) encUnary`) rather than
`poly(qBits, log zFp, log K)`. -/
@[fun_prop]
theorem computableInPolyTime_expNegPow :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => expNegPow p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encUnary) encNat := by
  have := binary_two_pow
  exact iterateWith (encPar := encProd encNat encNat) (encState := encNat)
    (par := fun p : (ℕ × ℕ) × ℕ => (2 ^ p.1.1, expNegSeries p.1.1 p.1.2))
    (count := fun p : (ℕ × ℕ) × ℕ => p.2) (init := fun p : (ℕ × ℕ) × ℕ => 2 ^ p.1.1)
    (step := fun (par : ℕ × ℕ) (x : ℕ) => (x * par.2) / par.1)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (bound := fun p => (encProd (encProd encUnary encNat) encUnary p).length + 2) (by growth_poly)
    (fun p i _ => by
      have hle : (fun x => (x * expNegSeries p.1.1 p.1.2) / 2 ^ p.1.1)^[i] (2 ^ p.1.1) ≤
          2 ^ p.1.1 :=
        expNegPow_le p.1.1 p.1.2 i
      have hlt : (fun x => (x * expNegSeries p.1.1 p.1.2) / 2 ^ p.1.1)^[i] (2 ^ p.1.1) <
          2 ^ (p.1.1 + 1) :=
        lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by omega) (by omega))
      have hl := length_encNat_le_of_lt_two_pow hlt
      simp only [length_encProd, encUnary_apply, List.length_replicate] at hl ⊢
      omega)

/-! ### 3. Fixed-point error bounds for `expNegSeries` and `expNegPow` -/

/-- `exp(-·)` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hge : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have h1 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have h2 : 1 - Real.exp (-(b - a)) ≤ b - a := by
    linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [h1]
  have hnn : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  exact (mul_le_of_le_one_left hnn h3).trans h2

/-- A fixed-point numerator `zFp ≤ 2 ^ qBits` represents a real ratio in `[0, 1]`. -/
private theorem fixedPoint_ratio_mem_unit (qBits zFp : ℕ) (hz : zFp ≤ 2 ^ qBits) :
    0 ≤ (zFp : ℝ) / ((2 ^ qBits : ℕ) : ℝ) ∧ (zFp : ℝ) / ((2 ^ qBits : ℕ) : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hz)⟩

private theorem expNegStep_term_error (qBits zFp : ℕ) (hz : zFp ≤ 2 ^ qBits) (j : ℕ) :
    let S : ℕ := 2 ^ qBits
    let z : ℝ := (zFp : ℝ) / (S : ℝ)
    let term := ((expNegStep ⟨S, zFp⟩)^[j] ⟨0, S, 0⟩).term
    (term : ℝ) ≤ (S : ℝ) * z ^ j / (Nat.factorial j : ℝ) ∧
      (S : ℝ) * z ^ j / (Nat.factorial j : ℝ) - (term : ℝ) ≤ if j = 0 then 0 else 2 := by
  obtain ⟨hz0, hz1⟩ := fixedPoint_ratio_mem_unit qBits zFp hz
  set S : ℕ := 2 ^ qBits
  set z : ℝ := (zFp : ℝ) / (S : ℝ)
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  induction j with
  | zero =>
    simp [S]
  | succ j ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    dsimp only [expNegStep]
    set st := (expNegStep ⟨S, zFp⟩)^[j] ⟨0, S, 0⟩
    have hidx : st.idx = j := by simpa [st] using expNegStep_idx ⟨S, zFp⟩ ⟨0, S, 0⟩ j
    rw [hidx]
    set term := st.term
    have h := cast_div_bounds (term * zFp) ((j + 1) * S)
    have hterm_eq : ((term * zFp : ℕ) : ℝ) / (((j + 1) * S : ℕ) : ℝ) =
        (term : ℝ) * z / (j + 1 : ℝ) := by
      simp only [z]
      push_cast
      field_simp [hSpos.ne']
    rw [hterm_eq] at h
    have hpow_step : (S : ℝ) * z ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) =
        ((S : ℝ) * z ^ j / (Nat.factorial j : ℝ)) * z / (j + 1 : ℝ) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [Nat.factorial_ne_zero j]
    rw [hpow_step, ite_eq_right (Nat.succ_ne_zero j)]
    refine ⟨h.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ih.1 hz0) (by positivity)), ?_⟩
    have herr_mul : ((S : ℝ) * z ^ j / (Nat.factorial j : ℝ) - (term : ℝ)) *
        (z / (j + 1 : ℝ)) ≤ 1 := by
      calc _ ≤ (if j = 0 then 0 else 2) * (1 / (j + 1 : ℝ)) :=
            mul_le_mul ih.2 (div_le_div_of_nonneg_right hz1 (by positivity))
              (div_nonneg hz0 (by positivity)) (by split_ifs <;> norm_num)
        _ ≤ 1 := by
          split_ifs with hj
          · norm_num
          · rw [mul_one_div, div_le_one (by positivity)]
            cast_linarith [Nat.one_le_iff_ne_zero.mpr hj]
    have hsplit :
        ((S : ℝ) * z ^ j / (Nat.factorial j : ℝ)) * z / (j + 1 : ℝ) -
            (((term * zFp) / ((j + 1) * S) : ℕ) : ℝ) =
          ((S : ℝ) * z ^ j / (Nat.factorial j : ℝ) - (term : ℝ)) * (z / (j + 1 : ℝ)) +
            ((term : ℝ) * z / (j + 1 : ℝ) - (((term * zFp) / ((j + 1) * S) : ℕ) : ℝ)) := by
      ring
    linarith [h.2]

/-- Fixed-point error bound for `expNegSeries`. -/
theorem abs_expNegSeries_div_sub_exp_le (qBits zFp : ℕ) (hz : zFp ≤ 2 ^ qBits) :
    |(expNegSeries qBits zFp : ℝ) / (2 : ℝ) ^ qBits -
        Real.exp (-((zFp : ℝ) / (2 : ℝ) ^ qBits))| ≤
      (4 * ((qBits : ℝ) + 2) + 1) / (2 : ℝ) ^ qBits := by
  obtain ⟨hz0, hz1⟩ := fixedPoint_ratio_mem_unit qBits zFp hz
  set S : ℕ := 2 ^ qBits
  set z : ℝ := (zFp : ℝ) / (S : ℝ)
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hgen : ∀ n : ℕ,
      |(((expNegStep ⟨S, zFp⟩)^[n] ⟨0, S, 0⟩).acc : ℝ) -
          (S : ℝ) * ∑ k ∈ Finset.range n, (-z) ^ k / (Nat.factorial k : ℝ)| ≤
        2 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hinv := expNegStep_inv S zFp hz n
      have ht := expNegStep_term_error qBits zFp hz n
      set st := (expNegStep ⟨S, zFp⟩)^[n] ⟨0, S, 0⟩
      have hidx : st.idx = n := by simpa [st] using expNegStep_idx ⟨S, zFp⟩ ⟨0, S, 0⟩ n
      dsimp only at hinv ht
      have ht_err : |(st.term : ℝ) - (S : ℝ) * (z ^ n / (Nat.factorial n : ℝ))| ≤ 2 := by
        have h2 : (S : ℝ) * z ^ n / (Nat.factorial n : ℝ) - (st.term : ℝ) ≤ 2 := by
          split_ifs at ht <;> linarith [ht.2]
        rw [← mul_div_assoc, abs_le]
        constructor <;> linarith [ht.1]
      have hle : n % 2 = 1 → st.term ≤ st.acc := fun h =>
        (ite_eq_right (show n % 2 ≠ 0 by omega) ▸ hinv.2).1
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      dsimp only [expNegStep]
      rw [hidx]
      exact (abs_altStep_sub_le (by rw [neg_pow]; ring) hle ih ht_err).trans_eq
        (by push_cast; ring)
  set N : ℕ := 2 * (qBits + 2)
  have hsum_err :
      |(expNegSeries qBits zFp : ℝ) / (S : ℝ) -
          ∑ k ∈ Finset.range N, (-z) ^ k / (Nat.factorial k : ℝ)| ≤
        4 * ((qBits : ℝ) + 2) / (S : ℝ) := by
    rw [show expNegSeries qBits zFp = ((expNegStep ⟨S, zFp⟩)^[N] ⟨0, S, 0⟩).acc by
      simp only [expNegSeries, S, N, min_eq_left hz]]
    refine abs_div_sub_le_of_abs_sub_mul_le hSpos ((hgen N).trans_eq ?_)
    simp only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have htail :
      |Real.exp (-z) - ∑ k ∈ Finset.range N, (-z) ^ k / (Nat.factorial k : ℝ)| ≤
        1 / (S : ℝ) := by
    have h1 := Real.exp_bound (x := -z) (n := N) (by rwa [abs_neg, abs_of_nonneg hz0])
      (Nat.mul_pos (by norm_num) (Nat.succ_pos _))
    have hpow1 : |-z| ^ N ≤ 1 := by
      rw [abs_neg, abs_of_nonneg hz0]
      exact pow_le_one₀ hz0 hz1
    have hfac : 2 * 2 ^ qBits ≤ Nat.factorial N := calc
      2 * 2 ^ qBits = 2 ^ (qBits + 1) := (pow_succ' 2 qBits).symm
      _ ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = Nat.factorial 1 * 2 ^ (N - 1) := by simp
      _ ≤ Nat.factorial (1 + (N - 1)) := Nat.factorial_mul_pow_le_factorial
      _ = Nat.factorial N := congrArg Nat.factorial (by omega)
    have hfac' : 2 * (S : ℝ) ≤ (Nat.factorial N : ℝ) := by exact_mod_cast hfac
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hratio :
        ((N.succ : ℝ) / ((Nat.factorial N : ℝ) * (N : ℝ))) ≤ 2 / (Nat.factorial N : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity), Nat.cast_succ]
      nlinarith [show (0 : ℝ) < (Nat.factorial N : ℝ) by positivity]
    calc
      |Real.exp (-z) - ∑ k ∈ Finset.range N, (-z) ^ k / (Nat.factorial k : ℝ)|
          ≤ |-z| ^ N * ((N.succ : ℝ) / ((Nat.factorial N : ℝ) * (N : ℝ))) := h1
      _ ≤ 1 * (2 / (Nat.factorial N : ℝ)) :=
          mul_le_mul hpow1 hratio (by positivity) zero_le_one
      _ = 2 / (Nat.factorial N : ℝ) := one_mul _
      _ ≤ 2 / (2 * (S : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac'
      _ = 1 / (S : ℝ) := by field_simp [hSpos.ne']
  have hadd : |(expNegSeries qBits zFp : ℝ) / (S : ℝ) - Real.exp (-z)| ≤
      (4 * ((qBits : ℝ) + 2) + 1) / (S : ℝ) := by
    rw [add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add hsum_err (by rw [abs_sub_comm]; exact htail))
  simpa only [z, show (S : ℝ) = (2 : ℝ) ^ qBits by simp [S]] using hadd

/-- Fixed-point error bound for range-reduced `expNegPow`. -/
theorem abs_expNegPow_div_sub_exp_le (qBits zFp K : ℕ) (hz : zFp ≤ 2 ^ qBits)
    {zReal : ℝ} (hzReal : 0 ≤ zReal)
    (hzErr : |zReal - (zFp : ℝ) / (2 : ℝ) ^ qBits| ≤ 2 / (2 : ℝ) ^ qBits) :
    |(expNegPow qBits zFp K : ℝ) / (2 : ℝ) ^ qBits - Real.exp (-(K : ℝ) * zReal)| ≤
      (K : ℝ) * (4 * ((qBits : ℝ) + 2) + 4) / (2 : ℝ) ^ qBits := by
  set S : ℕ := 2 ^ qBits
  set b : ℕ := expNegSeries qBits zFp
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ qBits := by simp [S]
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hb_err : |(b : ℝ) / (S : ℝ) - Real.exp (-zReal)| ≤
      (4 * ((qBits : ℝ) + 2) + 3) / (S : ℝ) := by
    have h1 : |(b : ℝ) / (S : ℝ) - Real.exp (-((zFp : ℝ) / (S : ℝ)))| ≤
        (4 * ((qBits : ℝ) + 2) + 1) / (S : ℝ) := by
      simpa only [b, hS_cast] using abs_expNegSeries_div_sub_exp_le qBits zFp hz
    have h2 : |Real.exp (-((zFp : ℝ) / (S : ℝ))) - Real.exp (-zReal)| ≤ 2 / (S : ℝ) := by
      rw [abs_sub_comm]
      exact (abs_exp_neg_sub_exp_neg_le hzReal (by positivity)).trans
        (by simpa only [hS_cast] using hzErr)
    exact ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  rw [← hS_cast]
  induction K with
  | zero =>
    dsimp only [expNegPow]
    rw [Function.iterate_zero, id_eq, hS_cast]
    simp
  | succ K ih =>
    unfold expNegPow at ih ⊢
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set p : ℕ := (fun x => (x * b) / S)^[K] S
    have hp_le : (p : ℝ) ≤ (S : ℝ) := by exact_mod_cast expNegPow_le qBits zFp K
    have hdiv_err :
        |(((p * b) / S : ℕ) : ℝ) / (S : ℝ) - ((p : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ))| ≤
        1 / (S : ℝ) := by
      have h := cast_div_bounds (p * b) S
      refine abs_div_sub_le_of_abs_sub_mul_le hSpos ?_
      rw [show (S : ℝ) * (((p : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ))) =
          ((p * b : ℕ) : ℝ) / (S : ℝ) by
        rw [Nat.cast_mul, ← mul_assoc, mul_div_cancel₀ _ hSpos.ne', mul_div_assoc], abs_le]
      constructor <;> linarith [h.1, h.2]
    have hexp_step : Real.exp (-((K + 1 : ℕ) : ℝ) * zReal) =
        Real.exp (-(K : ℝ) * zReal) * Real.exp (-zReal) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, add_mul, Real.exp_add, neg_mul, neg_mul, one_mul]
    have hsplit :
        (((p * b) / S : ℕ) : ℝ) / (S : ℝ) - Real.exp (-((K + 1 : ℕ) : ℝ) * zReal) =
          ((((p * b) / S : ℕ) : ℝ) / (S : ℝ) - ((p : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ))) +
          ((p : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ) - Real.exp (-zReal)) +
          ((p : ℝ) / (S : ℝ) - Real.exp (-(K : ℝ) * zReal)) * Real.exp (-zReal) := by
      rw [hexp_step]
      ring
    change |(((p * b) / S : ℕ) : ℝ) / (S : ℝ) - Real.exp (-((K + 1 : ℕ) : ℝ) * zReal)| ≤ _
    rw [hsplit]
    have hm1 : |((p : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ) - Real.exp (-zReal))| ≤
        (4 * ((qBits : ℝ) + 2) + 3) / (S : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hSpos).mpr hp_le)).trans hb_err
    have hm2 : |((p : ℝ) / (S : ℝ) - Real.exp (-(K : ℝ) * zReal)) * Real.exp (-zReal)| ≤
        (K : ℝ) * (4 * ((qBits : ℝ) + 2) + 4) / (S : ℝ) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith))).trans ih
    calc
      _ ≤ 1 / (S : ℝ) + (4 * ((qBits : ℝ) + 2) + 3) / (S : ℝ) +
          (K : ℝ) * (4 * ((qBits : ℝ) + 2) + 4) / (S : ℝ) :=
        (abs_add_three _ _ _).trans (add_le_add_three hdiv_err hm1 hm2)
      _ = ((K + 1 : ℕ) : ℝ) * (4 * ((qBits : ℝ) + 2) + 4) / (S : ℝ) := by
        push_cast
        ring

end Cslib.FixedPointExp
