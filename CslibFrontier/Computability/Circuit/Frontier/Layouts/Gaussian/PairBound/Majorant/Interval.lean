/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Analytic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fixed-point interval semantics and combinator soundness

This module interprets the integer fixed-point interval arithmetic of `CertChecker.lean` at scale
`10 ^ 8` (`valI`, `MemI`) and proves soundness of every primitive interval combinator (`ivAdd`,
`ivSub`, `ivNeg`, `ivAbs`, `ivMax`, `ivScaleInt`, `ivDivInt`, `ivMul`, `ivSq`, `ivDivPos`,
`ivQeval`, `ivQslope`), midpoint/radius enclosures (`boxMid`, `ival_mid_rad`), table lookups
(`match_quad6`), and the one-dimensional quadratic maximizer (`bound1dIv_sound`).

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.valI`: fixed-point interpretation
  `n ↦ (n : ℝ) / 10 ^ 8`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.MemI`: real interval membership structure
  `valI v.lo ≤ x` and `x ≤ valI v.hi`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.boxMid`: real midpoint `valI (lo + hi) / 2`.
* `memI_auto`: scoped tactic discharging structural `MemI` enclosure goals from hypotheses in
  context.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.memI_mul`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.memI_sq`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.memI_divPos`: soundness of outward-rounded
  multiplication, squaring, and positive division.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.bound1dIv_sound`: soundness of the
  one-dimensional quadratic bound `s * δ - A * δ ^ 2 ≤ valI (Cert.bound1dIv sl curv dmaxHi)`.

## Implementation notes

`CertChecker.lean` implements integer arithmetic using case splits on `Int.ofNat` and `Int.negSucc`
for fast kernel reduction. This module bridges those kernel combinators back to standard `Int`
operations (`intAdd_eq`, `intSub_eq`, `ible_iff`, `iblt_iff`, `imax_eq`, `imin_eq`) before
transferring rounding inequalities through `valI`. The `memI_auto`
tactic is declared `scoped` inside this internal namespace so downstream clients of `Majorant.lean`
never inherit custom tactic syntax.
-/

public section

open Real

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant

/-! ### Fixed-point interpretation and interval membership -/

/-- Fixed-point interpretation of a scaled integer `n` at scale `10 ^ 8`. -/
@[expose] noncomputable def valI (n : Int) : ℝ := (n : ℝ) / 100000000

/-- Membership of a real number `x` in the closed fixed-point interval `[valI v.lo, valI v.hi]`. -/
structure MemI (x : ℝ) (v : Cert.Ival) : Prop where
  /-- Lower endpoint bound `valI v.lo ≤ x`. -/
  lo_le : valI v.lo ≤ x
  /-- Upper endpoint bound `x ≤ valI v.hi`. -/
  le_hi : x ≤ valI v.hi

/-! ### Kernel reduction and integer combinator equations -/

theorem bindInt_eq {α : Type} (x : Int) (k : Int → α) :
    Cert.bindInt x k = k x := rfl

theorem bindIval_eq {α : Type} (v : Cert.Ival) (k : Cert.Ival → α) :
    Cert.bindIval v k = k v := rfl

theorem evalBox_eq (b : Cert.BoxI) : Cert.evalBox b = some b := by
  cases b
  simp only [Cert.evalBox, forceInt_eq]

private theorem negNat_eq (n : Nat) : Cert.negNat n = -(n : Int) := by
  cases n <;> rfl

private theorem bool_casesOn_ble {α : Type*} (x y : Nat) (f t : α) :
    Bool.casesOn (Nat.ble x y) f t = if x ≤ y then t else f := by
  cases h : Nat.ble x y <;> simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] at h <;>
    simp only [h, ↓reduceIte]

theorem intAdd_eq (a b : Int) : Cert.intAdd a b = a + b := by
  cases a <;> cases b <;>
    simp only [Cert.intAdd, Cert.intAddPosNeg, Cert.intAddNeg, bool_casesOn_ble,
      Nat.add_eq, Nat.sub_eq, Int.ofNat_eq_natCast] <;>
    (try split_ifs) <;>
    omega

theorem intSub_eq (a b : Int) : Cert.intSub a b = a - b := by
  cases a <;> cases b <;>
    simp only [Cert.intSub, Cert.intSubNeg, bool_casesOn_ble,
      Nat.add_eq, Nat.sub_eq, Int.ofNat_eq_natCast] <;>
    (try split_ifs) <;>
    omega

private theorem intNeg_eq (a : Int) : Cert.intNeg a = -a := by
  cases a with
  | ofNat m => exact negNat_eq m
  | negSucc k => rfl

theorem ible_iff (a b : Int) : Cert.ible a b = true ↔ a ≤ b := by
  cases a <;> cases b <;>
    simp only [Cert.ible, Nat.ble_eq, Bool.false_eq_true, true_iff, false_iff,
      Int.ofNat_eq_natCast] <;>
    omega

theorem ible_false_iff (a b : Int) : Cert.ible a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, ible_iff]
  omega

theorem iblt_iff (a b : Int) : Cert.iblt a b = true ↔ a < b := by
  cases a <;> cases b <;>
    simp only [Cert.iblt, Nat.ble_eq, Bool.false_eq_true, true_iff, false_iff, Nat.add_eq,
      Int.ofNat_eq_natCast] <;>
    omega

theorem iblt_false_iff (a b : Int) : Cert.iblt a b = false ↔ b ≤ a := by
  rw [Bool.eq_false_iff, ne_eq, iblt_iff]
  omega

theorem imax_eq (a b : Int) : Cert.imax a b = max a b := by
  cases a <;> cases b <;>
    simp only [Cert.imax, bool_casesOn_ble, Int.ofNat_eq_natCast] <;>
    (try split_ifs) <;>
    omega

theorem imin_eq (a b : Int) : Cert.imin a b = min a b := by
  cases a <;> cases b <;>
    simp only [Cert.imin, bool_casesOn_ble, Int.ofNat_eq_natCast] <;>
    (try split_ifs) <;>
    omega

private theorem intEq_iff (a b : Int) : Cert.intEq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [Cert.intEq]

theorem boxEq_iff (a b : Cert.BoxI) : Cert.boxEq a b = true ↔ a = b := by
  cases a
  cases b
  simp only [Cert.boxEq, Bool.and_eq_true, intEq_iff, Cert.BoxI.mk.injEq]
  tauto

/-! ### Order and algebraic properties of `valI` -/

private theorem valI_strictMono : StrictMono valI :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

theorem valI_mono {a b : Int} (h : a ≤ b) : valI a ≤ valI b :=
  valI_strictMono.monotone h

theorem valI_lt {a b : Int} (h : a < b) : valI a < valI b :=
  valI_strictMono h

theorem MemI.lo_le_hi {x : ℝ} {v : Cert.Ival} (h : MemI x v) : v.lo ≤ v.hi :=
  valI_strictMono.le_iff_le.mp (h.lo_le.trans h.le_hi)

theorem valI_zero : valI 0 = 0 := by simp [valI]

theorem valI_pos {b : Int} (h : 0 < b) : 0 < valI b :=
  valI_zero ▸ valI_lt h

theorem valI_nonneg {b : Int} (h : 0 ≤ b) : 0 ≤ valI b :=
  valI_zero ▸ valI_mono h

theorem valI_neg {a : Int} (h : a < 0) : valI a < 0 :=
  valI_zero ▸ valI_lt h

theorem valI_neg_int (a : Int) : valI (-a) = -valI a := by
  simp only [valI, Int.cast_neg, neg_div]

theorem valI_add (a b : Int) : valI (a + b) = valI a + valI b := by
  simp [valI, add_div]

theorem valI_sub (a b : Int) : valI (a - b) = valI a - valI b := by
  simp [valI, sub_div]

theorem valI_int_mul (k a : Int) : valI (k * a) = k * valI a := by
  simp [valI, mul_div_assoc]

theorem valI_max (a b : Int) : valI (max a b) = max (valI a) (valI b) :=
  valI_strictMono.monotone.map_max

theorem valI_min (a b : Int) : valI (min a b) = min (valI a) (valI b) :=
  valI_strictMono.monotone.map_min

theorem valI_imax (a b : Int) : valI (Cert.imax a b) = max (valI a) (valI b) := by
  rw [imax_eq, valI_max]

theorem valI_ite (cond : Bool) (x : Int) :
    valI (if cond then x else 0) = if cond then valI x else 0 := by
  cases cond <;> simp [valI_zero]

theorem valI_certScale : valI Cert.certScale = 1 := by norm_num [valI, Cert.certScale]

theorem valI_cminI : valI Cert.cminI = 79998000 / 100000000 := by norm_num [valI, Cert.cminI]

theorem valI_sminI : valI Cert.sminI = 94280000 / 100000000 := by norm_num [valI, Cert.sminI]

theorem valI_maxoI : valI Cert.maxoI = 10001000 / 100000000 := by norm_num [valI, Cert.maxoI]

theorem valI_c2I : valI Cert.c2I = 1322905 / 1000000 := by norm_num [valI, Cert.c2I]

theorem valI_targetI : valI Cert.targetI = 27735 / 100000 := by norm_num [valI, Cert.targetI]

theorem imin4_le (a b c d : Int) :
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ a ∧
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ b ∧
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ c ∧
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ d := by
  simp only [imin_eq]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-! ### Outward integer rounding bounds -/

private theorem ediv_real_le (a b : Int) (hb : 0 < b) :
    (Int.ediv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem fdivNeg_eq (m d : Nat) (hd : 0 < d) :
    Cert.fdivNeg m d = Int.ediv (-(m : Int)) (d : Int) := by
  match d, m with
  | 0, _ => omega
  | _ + 1, 0 => exact (Int.zero_ediv _).symm
  | _ + 1, _ + 1 => rfl

private theorem cdivNat_eq (m d : Nat) (hd : 0 < d) :
    (Cert.cdivNat m d : Int) = -Int.ediv (-(m : Int)) (d : Int) := by
  match d, m with
  | 0, _ => omega
  | d' + 1, 0 =>
    change (((0 + d') / (d' + 1) : Nat) : Int) = -((0 : Int) / ((d' + 1 : Nat) : Int))
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega), Int.zero_ediv, Nat.cast_zero, neg_zero]
  | d' + 1, k + 1 =>
    change (((k + 1 + (d' + 1 - 1)) / (d' + 1) : Nat) : Int) = -Int.negSucc (k / (d' + 1))
    rw [show k + 1 + (d' + 1 - 1) = k + (d' + 1) by omega, Nat.add_div_right k (by omega),
      Int.negSucc_eq]
    omega

private theorem cdivNeg_eq (m d : Nat) :
    Cert.cdivNeg m d = -Int.ediv (m : Int) (d : Int) :=
  negNat_eq _

private theorem cdiv_eq_neg_ediv (a b : Int) (hb : 0 < b) :
    Cert.cdiv a b = -Int.ediv (-a) b := by
  match b, a with
  | .negSucc _, _ => omega
  | .ofNat d, .ofNat m => exact cdivNat_eq m d (Int.natCast_pos.mp hb)
  | .ofNat d, .negSucc k =>
    dsimp only [Cert.cdiv]
    rw [cdivNeg_eq]
    congr 2

private theorem le_cdiv_real (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (Cert.cdiv a b : ℝ) := by
  rw [cdiv_eq_neg_ediv a b hb]
  simpa only [Int.cast_neg, neg_div, neg_neg] using neg_le_neg (ediv_real_le (-a) b hb)

-- Transfer the integer rounding inequalities to the fixed-point interpretation.
private theorem valI_ediv_le (a b : Int) (hb : 0 < b) :
    valI (a / b) ≤ valI a / (b : ℝ) :=
  (div_right_comm (a : ℝ) (100000000 : ℝ) (b : ℝ)).symm ▸
    div_le_div_of_nonneg_right (ediv_real_le a b hb) (by norm_num)

theorem valI_le_cdiv (a b : Int) (hb : 0 < b) :
    valI a / (b : ℝ) ≤ valI (Cert.cdiv a b) :=
  (div_right_comm (a : ℝ) (100000000 : ℝ) (b : ℝ)).symm ▸
    div_le_div_of_nonneg_right (le_cdiv_real a b hb) (by norm_num)

private theorem valI_mul_scale (a b : Int) :
    valI (Int.mul a b) / (Cert.certScale : ℝ) = valI a * valI b := by
  simp only [valI, Cert.certScale, Int.mul_def, Int.cast_mul, Int.cast_ofNat]
  ring

private theorem valI_div_scale (a b : Int) :
    valI (Int.mul a Cert.certScale) / (b : ℝ) = valI a / valI b := by
  simp only [valI, Cert.certScale, Int.mul_def, Int.cast_mul, Int.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by norm_num), div_div_div_cancel_right₀ (by norm_num)]

/-! ### Soundness of basic interval operations -/

theorem memI_const (n : Int) : MemI (valI n) (Cert.ivConst n) :=
  ⟨le_rfl, le_rfl⟩

theorem memI_pi : MemI π Cert.ivPi :=
  ⟨(show valI Cert.ivPi.lo ≤ 3.14159265358979323846 by norm_num [valI, Cert.ivPi, Cert.piLoI]).trans
    pi_gt_d20.le, pi_lt_d20.le.trans (by norm_num [valI, Cert.ivPi, Cert.piHiI])⟩

theorem memI_add {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x + y) (Cert.ivAdd a b) :=
  ⟨(congrArg valI (intAdd_eq a.lo b.lo)).trans_le
      ((valI_add a.lo b.lo).symm ▸ add_le_add ha.lo_le hb.lo_le),
    ((valI_add a.hi b.hi).symm ▸ add_le_add ha.le_hi hb.le_hi).trans_eq
      (congrArg valI (intAdd_eq ..)).symm⟩

theorem memI_sub {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x - y) (Cert.ivSub a b) :=
  ⟨(congrArg valI (intSub_eq a.lo b.hi)).trans_le
      ((valI_sub a.lo b.hi).symm ▸ sub_le_sub ha.lo_le hb.le_hi),
    ((valI_sub a.hi b.lo).symm ▸ sub_le_sub ha.le_hi hb.lo_le).trans_eq
      (congrArg valI (intSub_eq ..)).symm⟩

theorem memI_neg {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (-x) (Cert.ivNeg a) :=
  ⟨(congrArg valI (intNeg_eq a.hi)).trans_le ((valI_neg_int a.hi).symm ▸ neg_le_neg ha.le_hi),
    ((valI_neg_int a.lo).symm ▸ neg_le_neg ha.lo_le).trans_eq (congrArg valI (intNeg_eq ..)).symm⟩

theorem memI_max {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (max x y) (Cert.ivMax a b) :=
  ⟨(valI_imax a.lo b.lo).symm ▸ max_le_max ha.lo_le hb.lo_le,
    (valI_imax a.hi b.hi).symm ▸ max_le_max ha.le_hi hb.le_hi⟩

private theorem abs_le_valI_max {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) :
    |x| ≤ valI (max (Int.neg lo) hi) := by
  rw [valI_max, show valI (Int.neg lo) = -valI lo from valI_neg_int lo, abs_le]
  exact ⟨by linarith [le_max_left (-valI lo) (valI hi), h.lo_le],
    h.le_hi.trans (le_max_right _ _)⟩

private theorem abs_le_valI_ble_max {x : ℝ} {a0m a1 : Nat}
    (ha : MemI x ⟨.negSucc a0m, .ofNat a1⟩) :
    |x| ≤ valI (.ofNat (Bool.casesOn (Nat.ble (Nat.add a0m 1) a1) (Nat.add a0m 1) a1)) := by
  rw [bool_casesOn_ble]
  split_ifs with h
  · exact (abs_le_valI_max ha).trans (valI_mono (max_le (Int.ofNat_le.mpr h) le_rfl))
  · exact (abs_le_valI_max ha).trans (valI_mono (max_le le_rfl (Int.ofNat_le.mpr (le_of_not_ge h))))

theorem memI_abs {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI |x| (Cert.ivAbs a) := by
  match a with
  | ⟨.ofNat a0, _⟩ =>
    simpa only [Cert.ivAbs,
      abs_of_nonneg ((valI_nonneg (Int.natCast_nonneg a0)).trans ha.lo_le)] using ha
  | ⟨.negSucc _, .ofNat _⟩ => exact ⟨valI_zero ▸ abs_nonneg x, abs_le_valI_ble_max ha⟩
  | ⟨.negSucc _, .negSucc a1m⟩ =>
    rw [abs_of_nonpos (ha.le_hi.trans (valI_neg (Int.negSucc_lt_zero a1m)).le)]
    simpa only [Cert.ivAbs, Cert.ivAbsNeg, Cert.ivNeg, Cert.intNeg] using memI_neg ha

private theorem scaleInt_pos_eq (m : Nat) (z : Int) :
    Int.rec (motive := fun _ => Int) (fun z0 => Int.ofNat (Nat.mul m z0))
      (fun z0m => Cert.negNat (Nat.mul m (Nat.add z0m 1))) z = (m : Int) * z := by
  cases z with
  | ofNat _ => rfl
  | negSucc _ =>
    simp [negNat_eq, Int.negSucc_eq]
    ring

private theorem scaleInt_neg_eq (m : Nat) (z : Int) :
    Int.casesOn z (fun z0 => Cert.negNat (Nat.mul m z0))
      (fun z0m => Int.ofNat (Nat.mul m (Nat.add z0m 1))) = -(m : Int) * z := by
  cases z with
  | ofNat _ => simp [negNat_eq]
  | negSucc _ =>
    simp [Int.negSucc_eq]
    ring

theorem memI_scaleInt (k : Int) {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI ((k : ℝ) * x) (Cert.ivScaleInt k a) := by
  rcases a with ⟨alo, ahi⟩
  cases k with
  | ofNat m =>
    refine ⟨?_, ?_⟩ <;>
      simp only [Cert.ivScaleInt, scaleInt_pos_eq, valI_int_mul] <;>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    · exact mul_le_mul_of_nonneg_left ha.lo_le (Nat.cast_nonneg m)
    · exact mul_le_mul_of_nonneg_left ha.le_hi (Nat.cast_nonneg m)
  | negSucc km =>
    have hk_eq : (Int.negSucc km : Int) = -((Nat.add km 1 : Nat) : Int) := by
      simp only [Nat.add_eq, Int.negSucc_eq]
      omega
    have hkr : ((Int.negSucc km : Int) : ℝ) ≤ 0 := by exact_mod_cast (Int.negSucc_lt_zero km).le
    refine ⟨?_, ?_⟩ <;>
      simp only [Cert.ivScaleInt, Cert.ivScaleIntNeg, scaleInt_neg_eq, ← hk_eq, valI_int_mul]
    · exact mul_le_mul_of_nonpos_left ha.le_hi hkr
    · exact mul_le_mul_of_nonpos_left ha.lo_le hkr

theorem memI_divInt {k : Int} (hk : 0 < k) {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x / (k : ℝ)) (Cert.ivDivInt a k) := by
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.le
  match k with
  | .negSucc _ | .ofNat 0 =>
    simp only [Int.negSucc_eq, Int.ofNat_eq_natCast] at hk
    omega
  | .ofNat (d' + 1) =>
    rcases a with ⟨lo, hi⟩
    exact ⟨(by cases lo <;> rfl :
          (Cert.ivDivInt ⟨lo, hi⟩ (.ofNat (d' + 1))).lo = lo / (d' + 1 : Nat)) ▸
        (valI_ediv_le lo _ hk).trans (div_le_div_of_nonneg_right ha.lo_le hk'),
      (by cases hi <;> rfl :
          (Cert.ivDivInt ⟨lo, hi⟩ (.ofNat (d' + 1))).hi = Cert.cdiv hi (d' + 1 : Nat)) ▸
        (div_le_div_of_nonneg_right ha.le_hi hk').trans (valI_le_cdiv hi _ hk)⟩

theorem memI_ofNat_mul (n : ℕ) [n.AtLeastTwo] {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (OfNat.ofNat n * x) (Cert.ivScaleInt (OfNat.ofNat n) a) := by
  simpa only [Int.cast_ofNat] using memI_scaleInt (OfNat.ofNat n) ha

theorem memI_div_ofNat (n : ℕ) [n.AtLeastTwo] {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x / OfNat.ofNat n) (Cert.ivDivInt a (OfNat.ofNat n)) := by
  simpa only [Int.cast_ofNat] using memI_divInt (k := OfNat.ofNat n)
    (Int.natCast_pos.mpr (lt_of_lt_of_le (by decide) (Nat.AtLeastTwo.prop (n := n)))) ha

theorem memI_zero : MemI 0 (Cert.ivConst 0) := by
  simpa only [valI_zero] using memI_const 0

theorem memI_one : MemI 1 (Cert.ivConst Cert.certScale) := by
  simpa only [valI_certScale] using memI_const Cert.certScale

theorem memI_ofNat_const (n : ℕ) [n.AtLeastTwo] :
    MemI (OfNat.ofNat n) (Cert.ivConst (OfNat.ofNat n * Cert.certScale)) := by
  simpa only [valI_int_mul, valI_certScale, mul_one, Int.cast_ofNat] using
    memI_const (OfNat.ofNat n * Cert.certScale)

theorem pi_lo_pos : 0 < Cert.ivPi.lo := by decide

theorem two_pi_lo_pos : 0 < Cert.ivTwoPi.lo := by decide

theorem three_pi_lo_pos : 0 < (Cert.ivScaleInt 3 Cert.ivPi).lo := by decide

theorem four_pi_lo_pos : 0 < Cert.ivFourPi.lo := by decide

private theorem ival_eq_of_lo_hi :
    ∀ {a b : Cert.Ival}, a.lo = b.lo → a.hi = b.hi → a = b
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

theorem memI_twoPi : MemI (2 * π) Cert.ivTwoPi :=
  (ival_eq_of_lo_hi (a := Cert.ivTwoPi) (b := Cert.ivScaleInt 2 Cert.ivPi)
    (by decide +kernel) (by decide +kernel)) ▸ memI_ofNat_mul 2 memI_pi

theorem memI_fourPi : MemI (4 * π) Cert.ivFourPi :=
  (ival_eq_of_lo_hi (a := Cert.ivFourPi) (b := Cert.ivScaleInt 4 Cert.ivPi)
    (by decide +kernel) (by decide +kernel)) ▸ memI_ofNat_mul 4 memI_pi

theorem memI_imax_zero_of_nonneg {x : ℝ} {v : Cert.Ival} (hx : 0 ≤ x) (hm : MemI x v) :
    MemI x ⟨Cert.imax 0 v.lo, v.hi⟩ :=
  ⟨(valI_imax 0 v.lo).symm ▸ valI_zero ▸ max_le hx hm.lo_le, hm.le_hi⟩

theorem memI_ivMax_zero_of_nonneg {x : ℝ} {v : Cert.Ival} (hx : 0 ≤ x) (hm : MemI x v) :
    MemI x (Cert.ivMax (Cert.ivConst 0) v) :=
  max_eq_right hx ▸ memI_max memI_zero hm

/-! ### Outward-rounded multiplication, squaring, and positive division -/

private theorem certScale_pos : 0 < Cert.certScale := by decide

private theorem nat_div_scale_eq (m : Nat) :
    Int.ofNat (Nat.div m 100000000) = (m : Int) / Cert.certScale := rfl

private theorem nat_cdiv_scale_eq (m : Nat) :
    Int.ofNat (Nat.div (Nat.add 99999999 m) 100000000) = Cert.cdiv (m : Int) Cert.certScale := by
  rw [Nat.add_eq, Nat.add_comm]
  rfl

private theorem fdivNeg_scale_eq (m : Nat) :
    Cert.fdivNeg m 100000000 = (-(m : Int)) / Cert.certScale :=
  fdivNeg_eq m 100000000 (by decide)

private theorem cdivNeg_scale_eq (m : Nat) :
    Cert.cdivNeg m 100000000 = Cert.cdiv (-(m : Int)) Cert.certScale := by
  rw [cdivNeg_eq, cdiv_eq_neg_ediv _ _ certScale_pos, neg_neg]
  rfl

private theorem valI_neg_mul_scale (u v : Nat) :
    valI (-((Nat.mul u v : Nat) : Int)) / (Cert.certScale : ℝ) =
      -(valI (.ofNat u) * valI (.ofNat v)) := by
  simp only [valI, Cert.certScale, Nat.mul_eq, Int.ofNat_eq_natCast]
  push_cast
  ring

private theorem valI_nat_div_scale_le (u v : Nat) :
    valI (.ofNat (Nat.div (Nat.mul u v) 100000000)) ≤ valI (.ofNat u) * valI (.ofNat v) :=
  nat_div_scale_eq _ ▸
    (valI_ediv_le _ _ certScale_pos).trans_eq (valI_mul_scale (.ofNat u) (.ofNat v))

private theorem valI_fdivNeg_scale_le (u v : Nat) :
    valI (Cert.fdivNeg (Nat.mul u v) 100000000) ≤ -(valI (.ofNat u) * valI (.ofNat v)) :=
  fdivNeg_scale_eq _ ▸ (valI_ediv_le _ _ certScale_pos).trans_eq (valI_neg_mul_scale u v)

private theorem valI_le_nat_cdiv_scale (u v : Nat) :
    valI (.ofNat u) * valI (.ofNat v) ≤
      valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul u v)) 100000000)) :=
  nat_cdiv_scale_eq _ ▸
    (valI_mul_scale (.ofNat u) (.ofNat v)).symm.trans_le (valI_le_cdiv _ _ certScale_pos)

private theorem valI_le_cdivNeg_scale (u v : Nat) :
    -(valI (.ofNat u) * valI (.ofNat v)) ≤ valI (Cert.cdivNeg (Nat.mul u v) 100000000) :=
  cdivNeg_scale_eq _ ▸ (valI_neg_mul_scale u v).symm.trans_le (valI_le_cdiv _ _ certScale_pos)

private theorem valI_negSucc_eq (k : Nat) : valI (.negSucc k) = -valI (.ofNat (Nat.add k 1)) := by
  rw [← valI_neg_int]
  congr 1

private theorem valI_mul_nat_mono {u1 v1 u2 v2 : Nat} (h : u1 * v1 ≤ u2 * v2) :
    valI (.ofNat u1) * valI (.ofNat v1) ≤ valI (.ofNat u2) * valI (.ofNat v2) := by
  rw [← valI_mul_scale, ← valI_mul_scale]
  exact div_le_div_of_nonneg_right
    (valI_mono (show ((u1 * v1 : Nat) : Int) ≤ ((u2 * v2 : Nat) : Int) by exact_mod_cast h))
    (by exact_mod_cast certScale_pos.le)

private theorem valI_ble_max_mul_le (u1 v1 u2 v2 : Nat) :
    max (valI (.ofNat u1) * valI (.ofNat v1)) (valI (.ofNat u2) * valI (.ofNat v2)) ≤
      valI (.ofNat (Nat.div (Nat.add 99999999
        (Bool.casesOn (Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2)) (Nat.mul u1 v1) (Nat.mul u2 v2)))
        100000000)) := by
  cases h : Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2) <;>
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.not_le, Nat.mul_eq] at h
  · exact (max_le le_rfl (valI_mul_nat_mono h.le)).trans (valI_le_nat_cdiv_scale u1 v1)
  · exact (max_le (valI_mul_nat_mono h) le_rfl).trans (valI_le_nat_cdiv_scale u2 v2)

private theorem valI_fdivNeg_ble_max_le (u1 v1 u2 v2 : Nat) :
    valI (Cert.fdivNeg
        (Bool.casesOn (Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2)) (Nat.mul u1 v1) (Nat.mul u2 v2))
        100000000) ≤
      min (-(valI (.ofNat u1) * valI (.ofNat v1))) (-(valI (.ofNat u2) * valI (.ofNat v2))) := by
  cases h : Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2) <;>
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.not_le, Nat.mul_eq] at h
  · exact (valI_fdivNeg_scale_le u1 v1).trans (le_min le_rfl (neg_le_neg (valI_mul_nat_mono h.le)))
  · exact (valI_fdivNeg_scale_le u2 v2).trans (le_min (neg_le_neg (valI_mul_nat_mono h)) le_rfl)

theorem memI_mul {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x * y) (Cert.ivMul a b) := by
  rcases a with ⟨alo, ahi⟩
  rcases b with ⟨blo, bhi⟩
  have hnn (n : Nat) : 0 ≤ valI (.ofNat n) := valI_nonneg (Int.natCast_nonneg n)
  have hn (n : Nat) := hnn (Nat.add n 1)
  have ns := valI_negSucc_eq
  match alo, ahi, blo, bhi with
  | .ofNat _, .negSucc _, _, _ | _, _, .ofNat _, .negSucc _ =>
    have h1 := ha.lo_le_hi
    have h2 := hb.lo_le_hi
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h1 h2
    omega
  | .ofNat a0, .ofNat _, .ofNat b0, .ofNat _ =>
    refine ⟨(valI_nat_div_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩ <;>
      nlinarith [ha.lo_le, ha.le_hi, hb.lo_le, hb.le_hi, hnn a0, hnn b0]
  | .ofNat a0, .ofNat _, .negSucc b0m, .ofNat b1 =>
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩ <;>
      nlinarith [ha.lo_le, ha.le_hi, ns b0m ▸ hb.lo_le, hb.le_hi, hnn a0, hn b0m, hnn b1]
  | .ofNat a0, .ofNat _, .negSucc b0m, .negSucc b1m =>
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_cdivNeg_scale _ _)⟩ <;>
      nlinarith [ha.lo_le, ha.le_hi, ns b0m ▸ hb.lo_le, ns b1m ▸ hb.le_hi, hnn a0, hn b1m]
  | .negSucc a0m, .ofNat a1, .ofNat b0, .ofNat _ =>
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩ <;>
      nlinarith [ns a0m ▸ ha.lo_le, ha.le_hi, hb.lo_le, hb.le_hi, hnn b0, hnn a1, hn a0m]
  | .negSucc a0m, .negSucc a1m, .ofNat b0, .ofNat _ =>
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_cdivNeg_scale _ _)⟩ <;>
      nlinarith [ns a0m ▸ ha.lo_le, ns a1m ▸ ha.le_hi, hb.lo_le, hb.le_hi, hnn b0, hn a1m]
  | .negSucc a0m, .ofNat a1, .negSucc b0m, .ofNat b1 =>
    refine ⟨(valI_fdivNeg_ble_max_le ..).trans (min_le_iff.mpr ?_),
      (le_max_iff.mpr ?_).trans (valI_ble_max_mul_le ..)⟩
    · exact (le_or_gt 0 y).elim
        (fun _ => .inl (by nlinarith [ns a0m ▸ ha.lo_le, hb.le_hi, hn a0m, hnn b1])) fun _ =>
        (le_or_gt 0 x).elim (fun _ => .inr (by nlinarith [ha.le_hi, ns b0m ▸ hb.lo_le]))
          fun _ => .inl (by nlinarith [hn a0m, hnn b1])
    · exact (le_or_gt 0 y).elim (fun _ => (le_or_gt 0 x).elim
        (fun _ => .inr (by nlinarith [ha.le_hi, hb.le_hi]))
        fun _ => .inl (by nlinarith [hn a0m, hn b0m]))
        fun _ => .inl (by nlinarith [ns a0m ▸ ha.lo_le, ns b0m ▸ hb.lo_le, hn a0m, hn b0m])
  | .negSucc a0m, .ofNat a1, .negSucc b0m, .negSucc b1m =>
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩ <;>
      nlinarith [ns a0m ▸ ha.lo_le, ha.le_hi, ns b0m ▸ hb.lo_le, ns b1m ▸ hb.le_hi, hn a0m,
        hnn a1, hn b1m]
  | .negSucc a0m, .negSucc a1m, .negSucc b0m, .ofNat b1 =>
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩ <;>
      nlinarith [ns a0m ▸ ha.lo_le, ns a1m ▸ ha.le_hi, ns b0m ▸ hb.lo_le, hb.le_hi, hn a1m,
        hn b0m, hnn b1]
  | .negSucc a0m, .negSucc a1m, .negSucc b0m, .negSucc b1m =>
    refine ⟨(valI_nat_div_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩ <;>
      nlinarith [ns a0m ▸ ha.lo_le, ns a1m ▸ ha.le_hi, ns b0m ▸ hb.lo_le, ns b1m ▸ hb.le_hi,
        hn a1m, hn b1m]

theorem memI_sq {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x ^ 2) (Cert.ivSq a) := by
  rcases a with ⟨lo, hi⟩
  have hle := ha.lo_le_hi
  have hnn (n : Nat) : 0 ≤ valI (.ofNat n) := valI_nonneg (Int.natCast_nonneg n)
  match lo, hi with
  | .ofNat a0, .ofNat a1 =>
    refine ⟨(valI_nat_div_scale_le a0 a0).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale a1 a1)⟩ <;>
      nlinarith [ha.lo_le, ha.le_hi, hnn a0]
  | .ofNat _, .negSucc _ =>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hle
    omega
  | .negSucc a0m, .ofNat a1 =>
    dsimp only [Cert.ivSq, Cert.ivSqNeg]
    have habs := abs_le_valI_ble_max ha
    cases h : Nat.ble (Nat.add a0m 1) a1 <;> rw [h] at habs <;>
      exact ⟨valI_zero ▸ sq_nonneg x, (sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
        ((sq (valI _)).symm ▸ valI_le_nat_cdiv_scale _ _)⟩
  | .negSucc a0m, .negSucc a1m =>
    dsimp only [Cert.ivSq, Cert.ivSqNeg]
    refine ⟨(valI_nat_div_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩ <;>
      nlinarith [valI_negSucc_eq a0m ▸ ha.lo_le, valI_negSucc_eq a1m ▸ ha.le_hi,
        hnn (Nat.add a0m 1), hnn (Nat.add a1m 1)]

theorem ivSq_lo_nonneg (a : Cert.Ival) : 0 ≤ (Cert.ivSq a).lo := by
  rcases a with ⟨alo, ahi⟩
  cases alo <;> cases ahi <;> simp only [Cert.ivSq, Cert.ivSqNeg, bool_casesOn_ble] <;>
    (try split_ifs) <;> exact Int.natCast_nonneg _

private theorem negSucc_mul_certScale (m : Nat) :
    -((Nat.mul 100000000 (Nat.add m 1) : Nat) : Int) = Int.mul (.negSucc m) Cert.certScale := by
  simp only [Nat.mul_eq, Nat.add_eq, Int.negSucc_eq, Cert.certScale, Int.mul_def]
  push_cast
  ring

private theorem divPos_lo_le {a0 : Int} {b0 b1 : Nat} (hb0 : 0 < b0) (hb1 : 0 < b1)
    {x y : ℝ} (hlo : valI a0 ≤ x) (hb : MemI y ⟨.ofNat b0, .ofNat b1⟩) :
    valI (Int.casesOn a0 (fun m => .ofNat (Nat.div (Nat.mul 100000000 m) b1))
      (fun m => Cert.fdivNeg (Nat.mul 100000000 (Nat.add m 1)) b0)) ≤ x / y := by
  have hb0_i : (0 : Int) < .ofNat b0 := Int.natCast_pos.mpr hb0
  have hy : 0 < y := (valI_pos hb0_i).trans_le hb.lo_le
  refine le_trans ?_ (div_le_div_of_nonneg_right hlo hy.le)
  cases a0 with
  | ofNat m =>
    dsimp only
    exact ((show Int.ofNat (Nat.div (Nat.mul 100000000 m) b1) =
        Int.mul (Int.ofNat m) Cert.certScale / (Int.ofNat b1) from
          congrArg (fun k => Int.ofNat (Nat.div k b1)) (Nat.mul_comm 100000000 m)) ▸
      (valI_ediv_le _ _ (Int.natCast_pos.mpr hb1)).trans_eq (valI_div_scale _ _)).trans
      (div_le_div_of_nonneg_left (valI_nonneg (Int.natCast_nonneg m)) hy hb.le_hi)
  | negSucc m =>
    dsimp only
    exact ((show Cert.fdivNeg (Nat.mul 100000000 (Nat.add m 1)) b0 =
        Int.mul (Int.negSucc m) Cert.certScale / (Int.ofNat b0) from by
          rw [fdivNeg_eq _ _ hb0, negSucc_mul_certScale]
          rfl) ▸ (valI_ediv_le _ _ hb0_i).trans_eq (valI_div_scale _ _)).trans (by
      simpa only [neg_div, neg_le_neg_iff] using div_le_div_of_nonneg_left
        (neg_nonneg.mpr (valI_neg (Int.negSucc_lt_zero m)).le) (valI_pos hb0_i) hb.lo_le)

private theorem divPos_hi_ge {a1 : Int} {b0 b1 : Nat} (hb0 : 0 < b0) (hb1 : 0 < b1)
    {x y : ℝ} (hhi : x ≤ valI a1) (hb : MemI y ⟨.ofNat b0, .ofNat b1⟩) :
    x / y ≤ valI (Int.casesOn a1 (fun m => .ofNat (Cert.cdivNat (Nat.mul 100000000 m) b0))
      (fun m => Cert.cdivNeg (Nat.mul 100000000 (Nat.add m 1)) b1)) := by
  have hb0_i : (0 : Int) < .ofNat b0 := Int.natCast_pos.mpr hb0
  have hb1_i : (0 : Int) < .ofNat b1 := Int.natCast_pos.mpr hb1
  have hy : 0 < y := (valI_pos hb0_i).trans_le hb.lo_le
  refine (div_le_div_of_nonneg_right hhi hy.le).trans ?_
  cases a1 with
  | ofNat m =>
    dsimp only
    exact (div_le_div_of_nonneg_left (valI_nonneg (Int.natCast_nonneg m)) (valI_pos hb0_i)
      hb.lo_le).trans ((valI_div_scale _ _).symm.trans_le ((show Int.ofNat (Cert.cdivNat (Nat.mul
        100000000 m) b0) = Cert.cdiv (Int.mul (Int.ofNat m) Cert.certScale) (Int.ofNat b0) by
        rw [Nat.mul_eq, Nat.mul_comm 100000000 m, Int.ofNat_eq_natCast, cdivNat_eq _ _ hb0,
          cdiv_eq_neg_ediv _ _ hb0_i]
        rfl) ▸ valI_le_cdiv _ _ hb0_i))
  | negSucc m =>
    dsimp only
    exact le_trans (by
        simpa only [neg_div, neg_le_neg_iff] using div_le_div_of_nonneg_left
          (neg_nonneg.mpr (valI_neg (Int.negSucc_lt_zero m)).le) hy hb.le_hi)
      ((valI_div_scale _ _).symm.trans_le ((show Cert.cdivNeg (Nat.mul 100000000 (Nat.add m 1)) b1 =
        Cert.cdiv (Int.mul (Int.negSucc m) Cert.certScale) (Int.ofNat b1) by
        rw [cdivNeg_eq, cdiv_eq_neg_ediv _ _ hb1_i, ← negSucc_mul_certScale, neg_neg]
        rfl) ▸ valI_le_cdiv _ _ hb1_i))

theorem memI_divPos {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) (hblo : 0 < b.lo) :
    MemI (x / y) (Cert.ivDivPos a b) := by
  have hbhi : 0 < b.hi := hblo.trans_le hb.lo_le_hi
  match a, b with
  | ⟨_, _⟩, ⟨.negSucc _, _⟩ | ⟨_, _⟩, ⟨.ofNat _, .negSucc _⟩ =>
    simp only [Int.negSucc_eq] at hblo hbhi
    omega
  | ⟨_, _⟩, ⟨.ofNat _, .ofNat _⟩ =>
    exact ⟨divPos_lo_le (Int.natCast_pos.mp hblo) (Int.natCast_pos.mp hbhi) ha.lo_le hb,
      divPos_hi_ge (Int.natCast_pos.mp hblo) (Int.natCast_pos.mp hbhi) ha.le_hi hb⟩

private theorem divPos_one_lo_le {y : ℝ} {b : Cert.Ival} (hy : 0 < y) (hb : MemI y b) :
    valI (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo ≤ 1 / y := by
  have hbhi_pos : 0 < b.hi := valI_strictMono.lt_iff_lt.mp (valI_zero.symm ▸ hy.trans_le hb.le_hi)
  match b with
  | ⟨.negSucc _, _⟩ => exact (valI_zero : valI 0 = 0).trans_le (by positivity)
  | ⟨.ofNat _, .negSucc _⟩ =>
    simp only [Int.negSucc_eq] at hbhi_pos
    omega
  | ⟨.ofNat _, .ofNat b1⟩ =>
    exact ((valI_ediv_le (Int.mul Cert.certScale Cert.certScale) (.ofNat b1) hbhi_pos).trans_eq
      (by rw [valI_div_scale, valI_certScale])).trans (one_div_le_one_div_of_le hy hb.le_hi)

theorem valI_imax_zero_divPos_one_le {y : ℝ} {b : Cert.Ival} (hy : 0 < y) (hb : MemI y b) :
    0 ≤ valI (Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo) ∧
    valI (Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo) ≤ 1 / y := by
  rw [valI_imax, valI_zero]
  exact ⟨le_max_left _ _, max_le (by positivity) (divPos_one_lo_le hy hb)⟩

theorem four_pi_mul_const_lo_pos {k : Int} (hk : 0 < k) :
    0 < (Cert.ivMul Cert.ivFourPi (Cert.ivConst k)).lo := by
  match k with
  | .negSucc _ =>
    simp only [Int.negSucc_eq] at hk
    omega
  | .ofNat m =>
    have := Int.natCast_pos.mp hk
    change 0 < ((1256636800 * m / 100000000 : ℕ) : Int)
    omega

/-! ### Constant intervals, quadratic polynomial intervals, and `memI_auto` -/

theorem memI_twoOverPiSq : MemI ((2 / π) ^ 2) Cert.ivTwoOverPiSq :=
  (ival_eq_of_lo_hi (a := Cert.ivTwoOverPiSq)
    (b := Cert.ivSq (Cert.ivDivPos (Cert.ivConst (2 * Cert.certScale)) Cert.ivPi))
    (by decide +kernel) (by decide +kernel)) ▸
    memI_sq (memI_divPos (memI_ofNat_const 2) memI_pi pi_lo_pos)

theorem memI_eightOverThreePi : MemI (8 / (3 * π)) Cert.ivEightOverThreePi :=
  (ival_eq_of_lo_hi (a := Cert.ivEightOverThreePi)
    (b := Cert.ivDivPos (Cert.ivConst (8 * Cert.certScale)) (Cert.ivScaleInt 3 Cert.ivPi))
    (by decide +kernel) (by decide +kernel)) ▸
    memI_divPos (memI_ofNat_const 8) (memI_ofNat_mul 3 memI_pi) three_pi_lo_pos

theorem memI_qeval (q : Cert.QuadI) {r : ℝ} {rv : Cert.Ival} (hr : MemI r rv) :
    MemI (quadEval q r) (Cert.ivQeval q rv) := by
  have hd := memI_sub hr (memI_const q.r0)
  exact memI_sub (memI_sub (memI_const q.c0) (memI_mul (memI_const q.c1) hd))
    (memI_mul (memI_const q.c2) (memI_sq hd))

theorem memI_qslope (q : Cert.QuadI) {r : ℝ} {rv : Cert.Ival} (hr : MemI r rv) :
    MemI (quadSlope q r) (Cert.ivQslope q rv) :=
  memI_add (memI_const q.c1)
    (memI_ofNat_mul 2 (memI_mul (memI_const q.c2) (memI_sub hr (memI_const q.r0))))

theorem ivConst_lo_pos {x : Int} (h : 0 < x) : 0 < (Cert.ivConst x).lo := h

/-- Discharge positivity side goals for interval division denominators inside `memI_auto`. -/
scoped macro "memIPos" : tactic =>
  `(tactic| with_reducible first
    | exact four_pi_lo_pos
    | exact two_pi_lo_pos
    | exact pi_lo_pos
    | (apply ivConst_lo_pos
       assumption)
    | assumption)

/-- Single structural interval-enclosure step for `memI_auto`. -/
scoped macro "memIStep" : tactic =>
  `(tactic| with_reducible first
    | assumption
    | exact memI_const _
    | exact memI_pi
    | exact memI_twoPi
    | exact memI_fourPi
    | exact memI_twoOverPiSq
    | exact memI_eightOverThreePi
    | exact memI_zero
    | exact memI_one
    | refine memI_add ?_ ?_
    | refine memI_sub ?_ ?_
    | refine memI_mul ?_ ?_
    | refine memI_divPos ?_ ?_ (by memIPos)
    | refine memI_neg ?_
    | refine memI_sq ?_
    | refine memI_abs ?_
    | refine memI_max ?_ ?_
    | refine memI_qeval _ ?_
    | refine memI_div_ofNat _ ?_
    | refine memI_ofNat_mul _ ?_
    | refine memI_scaleInt _ ?_
    | exact memI_ofNat_const _)

/-- Automatically discharge `MemI` interval-enclosure goals from hypotheses in context. -/
scoped syntax "memI_auto" (" [" term,* "]")? : tactic
scoped macro_rules
  | `(tactic| memI_auto) => `(tactic| repeat memIStep)
  | `(tactic| memI_auto [$t]) =>
    `(tactic| (
        have := $t
        memI_auto))
  | `(tactic| memI_auto [$t, $ts,*]) =>
    `(tactic| (
        have := $t
        memI_auto [$ts,*]))

/-! ### Midpoints, radii, and table lookups -/

/-- Exact real midpoint of a fixed-point interval `[valI lo, valI hi]`. -/
@[expose] noncomputable def boxMid (lo hi : Int) : ℝ := valI (lo + hi) / 2

/-- Determinant `D` evaluated at the midpoint of box `b`. -/
noncomputable abbrev boxMidD (b : Cert.BoxI) : ℝ :=
  (1 + boxMid b.a0 b.a1) / 2 * ((1 + boxMid b.b0 b.b1) / 2) - (boxMid b.r0 b.r1) ^ 2

theorem boxMid_mem_and_rad {lo hi : Int} {x : ℝ} (h : MemI x ⟨lo, hi⟩) :
    MemI (boxMid lo hi) (Cert.ivDivInt (Cert.ivConst (lo + hi)) 2) ∧
    |x - boxMid lo hi| ≤ valI (Cert.cdiv (hi - lo) 2) ∧
    0 ≤ Cert.cdiv (hi - lo) 2 := by
  have hrad : |x - boxMid lo hi| ≤ valI (Cert.cdiv (hi - lo) 2) :=
    (show |x - boxMid lo hi| ≤ valI (hi - lo) / (2 : Int) by
      rw [abs_le, boxMid, valI_add, valI_sub]
      norm_cast
      exact ⟨by linarith [h.lo_le], by linarith [h.le_hi]⟩).trans (valI_le_cdiv _ 2 (by norm_num))
  exact ⟨memI_div_ofNat 2 (memI_const (lo + hi)), hrad,
    valI_strictMono.le_iff_le.mp (valI_zero.symm ▸ (abs_nonneg _).trans hrad)⟩

theorem ival_mid_rad {x : ℝ} {v : Cert.Ival} (h : MemI x v) :
    |x - valI ((v.lo + v.hi) / 2)| ≤ valI (Cert.cdiv (v.hi - v.lo) 2) ∧
    0 ≤ Cert.cdiv (v.hi - v.lo) 2 := by
  have hle_i := h.lo_le_hi
  have hr : Cert.cdiv (v.hi - v.lo) 2 = -((-(v.hi - v.lo)) / 2) := cdiv_eq_neg_ediv _ 2 (by decide)
  exact ⟨abs_le.mpr ⟨by
      linarith [valI_sub _ _ ▸ (valI_mono (show (v.lo + v.hi) / 2 - Cert.cdiv (v.hi - v.lo) 2 ≤ v.lo
        by omega)).trans h.lo_le],
    by linarith [valI_add _ _ ▸ h.le_hi.trans (valI_mono (show v.hi ≤ (v.lo + v.hi) / 2 +
        Cert.cdiv (v.hi - v.lo) 2 by omega))]⟩, by omega⟩

theorem half_one_add_boxMid_nonneg {lo hi : Int} (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
    0 ≤ (1 + boxMid lo hi) / 2 :=
  div_nonneg (add_nonneg zero_le_one (div_nonneg (valI_nonneg (by omega)) zero_le_two)) zero_le_two

theorem match_quad6 {β : Type*} {fail res : β} (hne : res ≠ fail)
    (ia ib ic0 ic1 ic2 ic3 : Nat)
    (f : Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → β)
    (h : (match Cert.starQI ia, Cert.starQI ib, Cert.crossQI ic0,
            Cert.crossQI ic1, Cert.crossQI ic2, Cert.crossQI ic3 with
          | some qa, some qb, some qc0, some qc1, some qc2, some qc3 =>
            f qa qb qc0 qc1 qc2 qc3
          | _, _, _, _, _, _ => fail) = res) :
    ∃ qa qb qc0 qc1 qc2 qc3,
      Cert.starQI ia = some qa ∧ Cert.starQI ib = some qb ∧
      Cert.crossQI ic0 = some qc0 ∧ Cert.crossQI ic1 = some qc1 ∧
      Cert.crossQI ic2 = some qc2 ∧ Cert.crossQI ic3 = some qc3 ∧
      f qa qb qc0 qc1 qc2 qc3 = res := by
  cases hqa : Cert.starQI ia <;> cases hqb : Cert.starQI ib <;> cases hqc0 : Cert.crossQI ic0 <;>
    cases hqc1 : Cert.crossQI ic1 <;> cases hqc2 : Cert.crossQI ic2 <;>
    cases hqc3 : Cert.crossQI ic3 <;> simp only [hqa, hqb, hqc0, hqc1, hqc2, hqc3] at h
  all_goals first
    | exact absurd h hne.symm
    | exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

/-! ### One-dimensional quadratic maximizer soundness -/

private theorem ble_min_nat (u v : Nat) :
    Int.ofNat (Bool.casesOn (Nat.ble u v) v u) = min (.ofNat u) (.ofNat v) := by
  simp only [bool_casesOn_ble, Int.ofNat_eq_natCast]
  split_ifs <;> omega

private theorem bound1dPt_mono_natAbs {sl1 sl2 curvLo : Int} {d : Nat}
    (h : Int.natAbs sl1 ≤ Int.natAbs sl2) :
    Cert.bound1dPt sl1 curvLo (.ofNat d) ≤ Cert.bound1dPt sl2 curvLo (.ofNat d) := by
  have hlin : Nat.div (Nat.add 99999999 (Nat.mul sl1.natAbs d)) 100000000 ≤
      Nat.div (Nat.add 99999999 (Nat.mul sl2.natAbs d)) 100000000 :=
    Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right d h) _)
  match curvLo with
  | .ofNat 0 => exact Int.ofNat_le.mpr hlin
  | .ofNat (_ + 1) =>
    dsimp only [Cert.bound1dPt, Cert.bound1dNat, Cert.cdivNat]
    rw [ble_min_nat, ble_min_nat]
    exact min_le_min (Int.ofNat_le.mpr hlin) (Int.ofNat_le.mpr
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul h h) _))) _)))
  | .negSucc _ => exact Int.ofNat_le.mpr (Nat.add_le_add_right hlin _)

private theorem valI_ofNat_add (u v : Nat) :
    valI (.ofNat (Nat.add u v)) = valI (.ofNat u) + valI (.ofNat v) :=
  valI_add (.ofNat u) (.ofNat v)

private theorem bound1dPt_sound {sl curvLo dmaxHi : Int} {δ A : ℝ}
    (hδ : |δ| ≤ valI dmaxHi) (hdmax : 0 ≤ dmaxHi) (hA : valI curvLo ≤ A) :
    valI sl * δ - A * δ ^ 2 ≤ valI (Cert.bound1dPt sl curvLo dmaxHi) := by
  match dmaxHi with
  | .negSucc _ => omega
  | .ofNat d =>
  dsimp only [Cert.bound1dPt]
  set a := Int.natAbs sl
  have habs_sl : |valI sl| = valI (.ofNat a) := by
    simp only [valI, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000000), ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.ofNat_eq_natCast, a]
  have hlin_real : valI sl * δ ≤ valI (.ofNat a) * |δ| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, habs_sl])
  have hlin_hi :=
    (mul_le_mul_of_nonneg_left hδ (habs_sl ▸ abs_nonneg _)).trans (valI_le_nat_cdiv_scale a d)
  match curvLo with
  | .ofNat 0 =>
    change _ ≤ valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul a d)) 100000000))
    nlinarith only [sq_nonneg δ, hlin_real, hlin_hi, valI_zero ▸ hA]
  | .ofNat (c' + 1) =>
    dsimp only [Cert.bound1dNat]
    rw [ble_min_nat, valI_min]
    have hA_pos : 0 < A := (valI_pos (Int.natCast_pos.mpr c'.succ_pos)).trans_le hA
    have hc4_pos : 0 < Nat.mul 4 (c' + 1) := Nat.mul_pos (by decide) c'.succ_pos
    have h4eq : valI (.ofNat (Nat.mul 4 (c' + 1))) = 4 * valI (.ofNat (c' + 1)) := by
      simpa [Int.cast_ofNat] using valI_int_mul 4 (.ofNat (c' + 1))
    refine le_min (by nlinarith only [sq_nonneg δ, hlin_real, hlin_hi, hA_pos])
      (((by rw [le_div_iff₀ (by positivity), ← sq_abs δ]
            nlinarith only [hlin_real, sq_nonneg (2 * A * |δ| - valI (.ofNat a)), hA_pos] :
          valI sl * δ - A * δ ^ 2 ≤ (valI (.ofNat a)) ^ 2 / (4 * A)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos four_pos (valI_pos (Int.natCast_pos.mpr c'.succ_pos)))
          (mul_le_mul_of_nonneg_left hA four_pos.le))).trans
        (divPos_hi_ge (a1 := .ofNat (Nat.div (Nat.add 99999999 (Nat.mul a a)) 100000000))
          hc4_pos hc4_pos ((sq (valI (.ofNat a))).symm ▸ valI_le_nat_cdiv_scale a a)
          ⟨h4eq.le, h4eq.symm.le⟩))
  | .negSucc ck =>
    dsimp only [Cert.bound1dNat]
    rw [valI_ofNat_add]
    linarith only [hlin_real, hlin_hi, (mul_le_mul (by linarith only [valI_negSucc_eq ck ▸ hA] :
      -A ≤ valI (.ofNat (Nat.add ck 1))) ((sq_abs δ ▸ pow_le_pow_left₀ (abs_nonneg δ) hδ 2).trans
        ((sq (valI (.ofNat d))).symm ▸ valI_le_nat_cdiv_scale d d)) (sq_nonneg δ)
      (valI_nonneg (Int.natCast_nonneg _))).trans (valI_le_nat_cdiv_scale _ _)]

theorem bound1dIv_sound {sl curv : Cert.Ival} {dmaxHi : Int} {s A δ : ℝ}
    (hs : MemI s sl) (hA : MemI A curv) (hδ : |δ| ≤ valI dmaxHi) (hdmax : 0 ≤ dmaxHi) :
    s * δ - A * δ ^ 2 ≤ valI (Cert.bound1dIv sl curv dmaxHi) := by
  match dmaxHi with
  | .negSucc _ => omega
  | .ofNat d =>
  rw [show Cert.bound1dIv sl curv (.ofNat d) =
      max (Cert.bound1dPt sl.lo curv.lo (.ofNat d)) (Cert.bound1dPt sl.hi curv.lo (.ofNat d)) by
    dsimp only [Cert.bound1dIv]
    cases h : Nat.ble (Int.natAbs sl.lo) (Int.natAbs sl.hi) <;>
      simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.not_le] at h
    · exact (max_eq_left (bound1dPt_mono_natAbs h.le)).symm
    · exact (max_eq_right (bound1dPt_mono_natAbs h)).symm, valI_max]
  rcases le_or_gt 0 δ with h0 | h0
  · exact le_trans (by nlinarith [hs.le_hi])
      ((bound1dPt_sound hδ hdmax hA.lo_le (sl := sl.hi)).trans (le_max_right _ _))
  · exact le_trans (by nlinarith [hs.lo_le])
      ((bound1dPt_sound hδ hdmax hA.lo_le (sl := sl.lo)).trans (le_max_left _ _))

end Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant
