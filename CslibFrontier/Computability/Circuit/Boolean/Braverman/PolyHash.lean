/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Braverman.Fooling
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Point
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.Fooling
import Mathlib.Data.List.GetD

/-!
# Explicit Polynomial-Hash Generator for Braverman's `AC⁰` Fooling Theorem

This module provides a shared, polynomial-time computable bit-level implementation of the
`k`-wise independent polynomial hash generator over `BinaryField w` ([Vadhan2012], Section 3.5.5;
[WegmanCarter1981]) instantiated with Braverman's polylogarithmic independence parameters for
`AC⁰` circuits [Braverman2010] (tracked under
[#895](https://github.com/cslib-community/cslib-frontier/issues/895), M3):

* `hornerPolyBits`: Horner evaluation of a polynomial over `BinaryField w` using an explicit
  multiplication table `tab`.
* `ac0ParamQ`, `ac0Independence`, `ac0FieldWidth`, `seedLen`: Braverman's polylogarithmic
  independence, binary-field width, and total seed length `k * w` for size-`≤ (m + 1) ^ d`,
  depth-`≤ Δ` unbounded-fan-in `AC⁰` circuits on `m` inputs.
* `seedCoeffs`, `polyHashBits`, `polyHashPRG`: seed slicing into `k` width-`w` coefficient words
  and the closed bit-level PRG producing `m` pseudorandom bits (`length_polyHashPRG`), together with
  native `MultiTapeTM` `ComputableInPolyTime` certificates.
* `seedLen_le`, `eventually_seedLen_lt`: explicit polylogarithmic seed-length upper bound and
  eventual nontrivial stretch (`seedLen d Δ m < m`).
* `polyHashPRG_fools` and `one_div_two_pow_ac0ParamQ_le`: soundness showing that
  `polyHashPRG d Δ m` over uniform `seedLen d Δ m`-bit seeds fools every unbounded-fan-in `AC⁰`
  circuit of size at most `(m + 1) ^ d` and depth at most `Δ` (with no explicit fan-in bound) to
  additive error at most `1 / 2 ^ ac0ParamQ d m ≤ min (1 / 16) (1 / (2 * (m + 1) ^ d))`.

## Main definitions

* `Cslib.Circuits.Boolean.Braverman.hornerPolyBits`
* `Cslib.Circuits.Boolean.Braverman.ac0ParamQ`,
  `Cslib.Circuits.Boolean.Braverman.ac0Independence`,
  `Cslib.Circuits.Boolean.Braverman.ac0FieldWidth`,
  `Cslib.Circuits.Boolean.Braverman.seedLen`
* `Cslib.Circuits.Boolean.Braverman.seedCoeffs`,
  `Cslib.Circuits.Boolean.Braverman.polyHashBits`,
  `Cslib.Circuits.Boolean.Braverman.polyHashPRG`

## Main results

* `Cslib.Circuits.Boolean.Braverman.length_polyHashPRG`: exact `m`-bit output length of
  `polyHashPRG d Δ m`.
* `Cslib.Circuits.Boolean.Braverman.seedLen_le`,
  `Cslib.Circuits.Boolean.Braverman.eventually_seedLen_lt`: explicit polylogarithmic bound on
  `seedLen d Δ m` and eventual nontrivial stretch `seedLen d Δ m < m`.
* `Cslib.Circuits.Boolean.Braverman.computableInPolyTime_polyHashPRG`: end-to-end native
  polynomial-time computability of `polyHashPRG d Δ` from unary output length and seed bits.
* `Cslib.Circuits.Boolean.Braverman.isKWiseIndependentHash_polyHashPRG`: `ac0Independence d Δ m`-
  wise independence of the closed bit-level generator `polyHashPRG d Δ m`.
* `Cslib.Circuits.Boolean.Braverman.polyHashPRG_fools`,
  `Cslib.Circuits.Boolean.Braverman.one_div_two_pow_ac0ParamQ_le`: inverse-polynomial
  `1 / 2 ^ ac0ParamQ d m`-fooling of unbounded-fan-in `AC⁰` circuits by `polyHashPRG` over uniform
  `seedLen d Δ m`-bit seeds.

## References

* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5.5][Vadhan2012]
* [M. N. Wegman, J. L. Carter, *New hash functions and their use in authentication and set
  equality*][WegmanCarter1981]
-/

public section

namespace Cslib.Circuits.Boolean.Braverman

open _root_.Turing.MultiTapeTM Finset
open Cslib Cslib.BitString Cslib.BinaryField Cslib.Probability

/-- Horner evaluation of a polynomial with ascending coefficient words `coeffs` at `x` over the
explicit binary field of width `w` using multiplication table `tab`. -/
@[expose] def hornerPolyBits (tab : List (List (List Bool))) (w : ℕ)
    (coeffs : List (List Bool)) (x : List Bool) : List Bool :=
  coeffs.reverse.foldl (fun acc ci => BitString.listXor w [ci, fieldMul tab acc x]) []

/-- Error/size parameter `q = max (d · (⌊log₂(m + 1)⌋ + 1) + 1) 4` for `AC⁰` circuits of size at
most `(m + 1) ^ d`. -/
@[expose] def ac0ParamQ (d m : ℕ) : ℕ :=
  max (d * (Nat.log 2 (m + 1) + 1) + 1) 4

/-- Braverman independence `k = independence Δ (ac0ParamQ d m)` for depth-`Δ` `AC⁰` circuits of size
at most `(m + 1) ^ d`. -/
@[expose] def ac0Independence (d Δ m : ℕ) : ℕ :=
  independence Δ (ac0ParamQ d m)

/-- Binary-field bit width `w = max ⌈log₂(m + 1)⌉ 2` supporting `m` distinct evaluation points. -/
@[expose] def ac0FieldWidth (m : ℕ) : ℕ :=
  max (Nat.clog 2 (m + 1)) 2

/-- Total seed length `ac0Independence d Δ m * ac0FieldWidth m` (in bits) of `polyHashPRG d Δ m`. -/
@[expose] def seedLen (d Δ m : ℕ) : ℕ :=
  ac0Independence d Δ m * ac0FieldWidth m

/-- Slice a seed bitstring into `k` consecutive width-`w` coefficient words. -/
@[expose] def seedCoeffs (k w : ℕ) (seed : List Bool) : List (List Bool) :=
  (List.range k).map fun j => (seed.drop (j * w)).take w

/-- Evaluate the `m` pseudorandom bits produced by `hornerPolyBits` on coefficient list `coeffs`. -/
@[expose] def polyHashBits (tab : List (List (List Bool))) (m w : ℕ)
    (coeffs : List (List Bool)) : List Bool :=
  (List.range m).map fun i => (hornerPolyBits tab w coeffs i.bits).getD 0 false

/-- Closed bit-level Braverman polynomial-hash `AC⁰` pseudorandom generator mapping a seed
bitstring to `m` pseudorandom bits via Horner evaluation of a degree-`< ac0Independence d Δ m`
polynomial over `BinaryField (ac0FieldWidth m)` ([Braverman2010]; [Vadhan2012], Section 3.5.5;
[WegmanCarter1981]). -/
@[expose] def polyHashPRG (d Δ m : ℕ) (seed : List Bool) : List Bool :=
  let w := ac0FieldWidth m
  polyHashBits (fieldTable w) m w (seedCoeffs (ac0Independence d Δ m) w seed)

/-- `polyHashBits` always outputs exactly `m` bits. -/
@[simp] theorem length_polyHashBits (tab : List (List (List Bool))) (m w : ℕ)
    (coeffs : List (List Bool)) :
    (polyHashBits tab m w coeffs).length = m := by
  simp [polyHashBits]

/-- `polyHashPRG d Δ m seed` always outputs exactly `m` bits, so `BitString.ofList m` neither pads
nor truncates its output. -/
@[simp] theorem length_polyHashPRG (d Δ m : ℕ) (seed : List Bool) :
    (polyHashPRG d Δ m seed).length = m :=
  length_polyHashBits ..

private theorem fieldOfBits_hornerPolyBits {w : ℕ} (hw : w ≠ 0) (coeffs : List (List Bool))
    (x : List Bool) :
    fieldOfBits (BinaryField.basis hw) (hornerPolyBits (fieldTable w) w coeffs x) =
      ∑ j : Fin coeffs.length,
        fieldOfBits (BinaryField.basis hw) coeffs[j.val] *
          (fieldOfBits (BinaryField.basis hw) x) ^ (j : ℕ) := by
  have htab := isMulTable_fieldTable hw
  induction coeffs with
  | nil => simp [hornerPolyBits]
  | cons c₀ cs ih =>
    simp only [hornerPolyBits, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [fieldOfBits_listXor, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_cons, List.sum_nil, add_zero, fieldOfBits_fieldMul htab, ih]
    change _ = ∑ j : Fin (cs.length + 1),
      fieldOfBits (BinaryField.basis hw) (c₀ :: cs)[j.val] *
        (fieldOfBits (BinaryField.basis hw) x) ^ (j : ℕ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Finset.sum_mul, mul_assoc, pow_succ]

private theorem fieldOfBits_natBits {w i : ℕ} (hw : w ≠ 0) (hi : i < 2 ^ w) :
    fieldOfBits (BinaryField.basis hw) i.bits = (BinaryField.equivFin hw).symm ⟨i, hi⟩ := by
  rw [fieldOfBits_basis, BinaryField.equivFin_symm_eq_mk_polyOfCode]
  apply (BinaryField.equivBits hw).injective
  rw [AddEquiv.apply_symm_apply]
  funext j
  rw [BinaryField.equivBits_mk hw (degree_polyOfCode_lt hi) j, coeff_polyOfCode,
    RingEquiv.apply_symm_apply, Turing.MultiTapeTM.BinarySub.bits_getD]

/-- Native polynomial-time computability of `ac0Independence d Δ` in unary. -/
theorem computableInPolyTime_ac0Independence (d Δ : ℕ) :
    ComputableInPolyTime (fun m : ℕ => ac0Independence d Δ m) encUnary encUnary := by
  polytime [ac0Independence, independence, level, ac0ParamQ]

/-- Native polynomial-time computability of `ac0FieldWidth` in unary. -/
theorem computableInPolyTime_ac0FieldWidth :
    ComputableInPolyTime ac0FieldWidth encUnary encUnary := by
  polytime [ac0FieldWidth]

/-- Native polynomial-time computability of the total seed length `seedLen d Δ` in unary. -/
theorem computableInPolyTime_seedLen (d Δ : ℕ) :
    ComputableInPolyTime (seedLen d Δ) encUnary encUnary := by
  have _ := computableInPolyTime_ac0Independence d Δ
  have _ := computableInPolyTime_ac0FieldWidth
  polytime [seedLen]

@[local fun_prop]
private theorem computableInPolyTime_hornerPolyBits' {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {w : α → ℕ} {cs : α → List (List Bool)}
    {x : α → List Bool}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList encBits))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => hornerPolyBits (tab a) (w a) (cs a) (x a)) encIn encBits := by
  open ComputableInPolyTime in
  let encPar := encProd (encProd encTable encUnary) encBits
  have hfold := foldlWith_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (encP := encPar) (par := fun a => ((tab a, w a), x a)) (list := fun a => (cs a).reverse)
    (init := fun _ => [])
    (step := fun par acc ci => BitString.listXor par.1.2 [ci, fieldMul par.1.1 acc par.2])
    (by polytime) (by polytime) (const []) (by polytime) (growth := w) (by growth_poly)
    fun _ _ _ _ => by simp [BitString.length_listXor]
  exact hfold.of_enc_eq fun _ => rfl

/-- Combinator form of `ComputableInPolyTime` for `seedCoeffs`. -/
theorem computableInPolyTime_seedCoeffs' {α : Type} {encIn : α ↪ List Bool}
    {k w : α → ℕ} {s : α → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hs : ComputableInPolyTime s encIn encBits) :
    ComputableInPolyTime (fun a => seedCoeffs (k a) (w a) (s a)) encIn (encList encBits) := by
  polytime [seedCoeffs]

/-- Combinator form of `ComputableInPolyTime` for `polyHashBits`. -/
theorem computableInPolyTime_polyHashBits' {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {m w : α → ℕ} {cs : α → List (List Bool)}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList encBits)) :
    ComputableInPolyTime (fun a => polyHashBits (tab a) (m a) (w a) (cs a)) encIn encBits := by
  have _ := computableInPolyTime_bits_unary
  polytime [polyHashBits]

private theorem pow_ac0FieldWidth_le (m : ℕ) : 2 ^ ac0FieldWidth m ≤ 2 * m + 4 := by
  rcases le_total (Nat.clog 2 (m + 1)) 2 with h | h
  · rw [ac0FieldWidth, max_eq_right h]
    omega
  · rw [ac0FieldWidth, max_eq_left h]
    exact (Nat.two_pow_clog_two_le (m + 1)).trans (by omega)

/-- Native polynomial-time computability of `fieldTable (ac0FieldWidth m)` from unary `m`. -/
theorem computableInPolyTime_ac0FieldTable :
    ComputableInPolyTime (fun m : ℕ => fieldTable (ac0FieldWidth m)) encUnary encTable :=
  computableInPolyTime_fieldTable computableInPolyTime_ac0FieldWidth
    (by growth_poly [pow_ac0FieldWidth_le])

/-- End-to-end native polynomial-time computability of `polyHashPRG d Δ` from unary output length
`p.1` and seed bits `p.2`, closing the `fieldTable` table parameter. -/
theorem computableInPolyTime_polyHashPRG (d Δ : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => polyHashPRG d Δ p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ := computableInPolyTime_ac0FieldTable
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => ac0FieldWidth p.1)
      (encProd encUnary encBits) encUnary := by
    have _ := computableInPolyTime_ac0FieldWidth
    polytime
  have _ := computableInPolyTime_ac0Independence d Δ
  exact computableInPolyTime_polyHashBits' (by polytime) (by polytime) hw
    (computableInPolyTime_seedCoeffs' (by polytime) hw (by polytime))

/-- Upper bound on the PRG independence parameter `ac0Independence d Δ m`: at most
`(64 * ac0ParamQ d m) ^ ((2 * Δ + 3) * (Δ + 7) + 1)`, polynomial in `log₂ m` for fixed
`(d, Δ)`. -/
theorem ac0Independence_le (d Δ m : ℕ) :
    ac0Independence d Δ m ≤ (64 * ac0ParamQ d m) ^ ((2 * Δ + 3) * (Δ + 7) + 1) :=
  independence_le (le_trans (by decide) (le_max_right _ _)) Δ

/-- `ac0Independence d Δ m` is always at least `4` (and in particular positive). -/
theorem four_le_ac0Independence (d Δ m : ℕ) : 4 ≤ ac0Independence d Δ m := by
  set σ := level Δ (ac0ParamQ d m)
  have : 5 ≤ σ := Nat.le_add_left _ _
  have := Nat.le_mul_of_pos_right (4 * σ)
    (Nat.one_le_pow (Δ + 6) (16 * σ + 1) (Nat.succ_pos _))
  change 4 ≤ 2 * ((ac0ParamQ d m * (8 * ac0ParamQ d m + 16)) ^ Δ +
    4 * σ * (16 * σ + 1) ^ (Δ + 6))
  omega

/-- Explicit polylogarithmic upper bound on the PRG seed length `seedLen d Δ m`: for fixed
`(d, Δ)`, `seedLen d Δ m` grows as `O((log₂(m + 1) + 1) ^ ((2 * Δ + 3) * (Δ + 7) + 2))`. -/
theorem seedLen_le (d Δ m : ℕ) :
    seedLen d Δ m ≤
      2 * (64 * (d + 4)) ^ ((2 * Δ + 3) * (Δ + 7) + 1) *
        (Nat.log 2 (m + 1) + 1) ^ ((2 * Δ + 3) * (Δ + 7) + 2) := by
  set E := (2 * Δ + 3) * (Δ + 7) + 1
  set L := Nat.log 2 (m + 1) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hq : ac0ParamQ d m ≤ (d + 4) * L :=
    max_le (show d * L + 1 ≤ (d + 4) * L by nlinarith) (by nlinarith)
  have hk : ac0Independence d Δ m ≤ (64 * (d + 4)) ^ E * L ^ E := by
    calc ac0Independence d Δ m
        ≤ (64 * ac0ParamQ d m) ^ E := ac0Independence_le d Δ m
      _ ≤ (64 * ((d + 4) * L)) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul_left 64 hq) E
      _ = (64 * (d + 4)) ^ E * L ^ E := by rw [← mul_assoc, mul_pow]
  have hw : ac0FieldWidth m ≤ 2 * L := by
    have hcl : Nat.clog 2 (m + 1) ≤ L :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).2
        (Nat.lt_pow_succ_log_self Nat.one_lt_two (m + 1)).le
    exact max_le (by omega) (by omega)
  calc seedLen d Δ m
      ≤ ((64 * (d + 4)) ^ E * L ^ E) * (2 * L) := Nat.mul_le_mul hk hw
    _ = 2 * (64 * (d + 4)) ^ E * L ^ (E + 1) := by rw [pow_succ]; ring

/-- Eventual nontrivial stretch of `polyHashPRG`: for every fixed `(d, Δ)`, the seed length
`seedLen d Δ m` is strictly less than the output length `m` for all sufficiently large `m`. -/
theorem eventually_seedLen_lt (d Δ : ℕ) :
    ∀ᶠ m in Filter.atTop, seedLen d Δ m < m := by
  set E := (2 * Δ + 3) * (Δ + 7) + 1
  set C := 2 * (64 * (d + 4)) ^ E
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 1 (E + 1)
    (K := (C + 1 : ℝ)) (by positivity) (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hlog] with m hm
  have hbase : (1 : ℝ) ≤ ((Nat.log 2 (m + 1) : ℝ) + 1) ^ (E + 1) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (m + 1))])
  have hseed : (seedLen d Δ m : ℝ) ≤ (C : ℝ) * ((Nat.log 2 (m + 1) : ℝ) + 1) ^ (E + 1) := by
    exact_mod_cast seedLen_le d Δ m
  simp only [Nat.cast_one, Real.rpow_one, add_mul, one_mul] at hm
  exact Nat.cast_lt (α := ℝ).mp (by linarith)

private theorem two_mul_succ_pow_le_two_pow_ac0ParamQ (d m : ℕ) :
    2 * (m + 1) ^ d ≤ 2 ^ ac0ParamQ d m := by
  have h1 : (m + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 (m + 1) + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (m + 1)).le d
  calc 2 * (m + 1) ^ d
      ≤ 2 * 2 ^ (d * (Nat.log 2 (m + 1) + 1)) := Nat.mul_le_mul_left 2 h1
    _ = 2 ^ (d * (Nat.log 2 (m + 1) + 1) + 1) := by rw [pow_succ']
    _ ≤ 2 ^ ac0ParamQ d m := Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)

/-- The Braverman fooling error `1 / 2 ^ ac0ParamQ d m` is at most `1 / 16` and decays
inverse-polynomially as at most `1 / (2 * (m + 1) ^ d)`. -/
theorem one_div_two_pow_ac0ParamQ_le (d m : ℕ) :
    1 / (2 : ℝ) ^ ac0ParamQ d m ≤ min (1 / 16) (1 / (2 * ((m + 1 : ℝ) ^ d))) := by
  refine le_min ?_ ?_
  · exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (le_trans (by decide : 16 ≤ 2 ^ 4)
        (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))))
  · exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast two_mul_succ_pow_le_two_pow_ac0ParamQ d m)

private theorem ofList_polyHashBits_eq_polynomialHash {m k w : ℕ} (hw0 : w ≠ 0)
    (hm_lt_2w : m < 2 ^ w) (seed : BitString (k * w)) :
    let ptMap : Fin m → BinaryField w := fun i =>
      (BinaryField.equivFin hw0).symm ⟨i.val, i.isLt.trans hm_lt_2w⟩
    let π0 : BinaryField w →+ ZMod 2 :=
      { toFun := fun a => (BinaryField.basis hw0).repr a ⟨0, Nat.pos_of_ne_zero hw0⟩
        map_zero' := by simp
        map_add' := fun a b => by simp }
    let seedEquiv : BitString (k * w) ≃ (Fin k → BinaryField w) :=
      (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
    BitString.ofList m
        (polyHashBits (fieldTable w) m w (seedCoeffs k w (List.ofFn seed))) =
      fun i => bitEquiv (π0 (polynomialHash (seedEquiv seed) (ptMap i))) := by
  intro ptMap π0 seedEquiv
  funext i
  set coeffs := seedCoeffs k w (List.ofFn seed)
  have hlt_map : i.val < (polyHashBits (fieldTable w) m w coeffs).length := by
    rw [length_polyHashBits]; exact i.isLt
  rw [BitString.ofList, List.getD_eq_getElem _ _ hlt_map]
  simp only [polyHashBits, List.getElem_map, List.getElem_range]
  have hclen : coeffs.length = k := by simp [coeffs, seedCoeffs]
  have hbit0 : (hornerPolyBits (fieldTable w) w coeffs i.val.bits).getD 0 false =
      BinaryField.equivBits hw0
        (fieldOfBits (BinaryField.basis hw0) (hornerPolyBits (fieldTable w) w coeffs i.val.bits))
        ⟨0, Nat.pos_of_ne_zero hw0⟩ :=
    (equivBits_fieldOfBits hw0 _ ⟨0, Nat.pos_of_ne_zero hw0⟩).symm
  rw [hbit0, fieldOfBits_hornerPolyBits hw0, fieldOfBits_natBits hw0 (i.isLt.trans hm_lt_2w)]
  simp only [π0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, BinaryField.equivBits_apply, polynomialHash]
  have hsum_eq :
      ∑ j : Fin coeffs.length,
        fieldOfBits (BinaryField.basis hw0) coeffs[j.val] * (ptMap i) ^ j.val =
      ∑ j : Fin k, seedEquiv seed j * (ptMap i) ^ j.val := by
    refine Finset.sum_bij (fun (j : Fin coeffs.length) _ => Fin.cast hclen j)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨Fin.cast hclen.symm j, Finset.mem_univ _, by simp⟩) fun j _ => ?_
    simp only [Fin.val_cast]
    congr 1
    have hget : coeffs[j.val] = ((List.ofFn seed).drop (j.val * w)).take w := by
      simp [coeffs, seedCoeffs]
    rw [hget, fieldOfBits_basis]
    simp only [seedEquiv, BitString.pointEquiv_symm_apply]
    apply congrArg (BinaryField.equivBits hw0).symm
    funext l
    rw [BitString.block_apply, List.getD_take_drop _ (j.val * w) l.isLt false,
      List.getD_ofFn_of_lt seed (by
        have hj : j.val < k := hclen ▸ j.isLt
        have hl := l.isLt
        have : j.val * w + w ≤ k * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hj
        omega) false]
    congr 1; ext; simp only [finProdFinEquiv_apply_val, Fin.val_cast]; ring
  exact congrArg (fun a => bitEquiv ((BinaryField.basis hw0).repr a ⟨0, Nat.pos_of_ne_zero hw0⟩))
    hsum_eq

/-- The closed bit-level generator `polyHashPRG d Δ m`, read as a map
`BitString (seedLen d Δ m) → BitString m`, is an `ac0Independence d Δ m`-wise independent hash
family ([Vadhan2012], Section 3.5.5; [WegmanCarter1981]). -/
theorem isKWiseIndependentHash_polyHashPRG (d Δ m : ℕ) :
    IsKWiseIndependentHash (ac0Independence d Δ m)
      (fun z : BitString (seedLen d Δ m) =>
        BitString.ofList m (polyHashPRG d Δ m (List.ofFn z))) := by
  set k := ac0Independence d Δ m
  set w := ac0FieldWidth m
  have hw2 : 2 ≤ w := le_max_right _ _
  have hw0 : w ≠ 0 := by omega
  have hm_lt_2w : m < 2 ^ w :=
    (Nat.lt_succ_self m).trans_le ((Nat.le_pow_clog Nat.one_lt_two _).trans
      (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)))
  let ptMap : Fin m → BinaryField w := fun i =>
    (BinaryField.equivFin hw0).symm ⟨i.val, i.isLt.trans hm_lt_2w⟩
  let π0 : BinaryField w →+ ZMod 2 :=
    { toFun := fun a => (BinaryField.basis hw0).repr a ⟨0, Nat.pos_of_ne_zero hw0⟩
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hπ0_surj : Function.Surjective π0 := fun z =>
    ⟨z • BinaryField.basis hw0 ⟨0, Nat.pos_of_ne_zero hw0⟩, by simp [π0]⟩
  let seedEquiv : BitString (k * w) ≃ (Fin k → BinaryField w) :=
    (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
  let hBits : BitString (k * w) → BitString m := fun seed i =>
    bitEquiv (π0 (polynomialHash (seedEquiv seed) (ptMap i)))
  have hHash : IsKWiseIndependentHash k hBits :=
    ((((isKWiseIndependentHash_polynomialHash (F := BinaryField w) k).comp
      (fun i j hij => Fin.ext (by simpa only [Fin.mk.injEq] using
        (BinaryField.equivFin hw0).symm.injective hij))).comp_surjective_addMonoidHom
      π0 hπ0_surj).map_equiv bitEquiv.toEquiv).comp_seedEquiv seedEquiv
  have hfun : (fun z : BitString (seedLen d Δ m) =>
      BitString.ofList m (polyHashPRG d Δ m (List.ofFn z))) = hBits :=
    funext fun z => ofList_polyHashBits_eq_polynomialHash hw0 hm_lt_2w z
  exact hfun ▸ hHash

private theorem fools_of_size_le_one {m k : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    {h : ι → BitString m} (hh : IsKWiseIndependentHash k h) (hk4 : 4 ≤ k)
    (c : Circuit Unbounded.signature m 1) (hsize : c.size ≤ 1) :
    BitString.Fools ((PMF.uniformOfFintype ι).map h) (1 / (2 : ℝ) ^ 4)
      fun x => bitVal ℝ (c.eval Unbounded.interpretation x 0) := by
  have h0_le : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 4 := by positivity
  rcases c with ⟨prog, outs⟩
  cases h_out : outs 0 with
  | input i =>
    exact (hh.fools_zero_of_eq_restrict (T := {i}) (card_singleton i ▸ (by omega : 1 ≤ k))
      (F := fun y => bitVal ℝ (y ⟨i, mem_singleton_self i⟩)) fun x => by
        simp [Circuit.eval, h_out, Program.trace, Finset.restrict]).mono h0_le
  | gate g =>
    rcases prog with _ | ⟨_ | ⟨_, _⟩, ⟨op, wires⟩⟩
    · exact g.elim0
    · obtain rfl : g = Fin.last 0 := Fin.ext (by omega)
      let inp : Fin (Unbounded.signature.Arity op) → Fin m := fun a =>
        match wires a with | .input i => i | .gate j => j.elim0
      have heval (x : BitString m) :
          (Circuit.mk (Program.empty.gate ⟨op, wires⟩) outs).eval Unbounded.interpretation x 0 =
            Unbounded.interpretation op (fun a => x (inp a)) := by
        simp only [Circuit.eval, Function.comp_apply, h_out, Program.trace, Wire.elim_gate,
          Program.eval_gate_last, Line.eval]
        exact congrArg _ (funext fun a => by
          cases hwa : wires a with | input _ => simp [inp, hwa] | gate j => exact j.elim0)
      cases op with
      | not =>
        exact (hh.fools_zero_of_eq_restrict (T := {inp 0}) (card_singleton _ ▸ (by omega : 1 ≤ k))
          (F := fun y => bitVal ℝ (!y ⟨inp 0, mem_singleton_self _⟩))
          fun x => congrArg (bitVal ℝ) (heval x)).mono h0_le
      | and a =>
        convert hh.fools_bitVal_forall_eq hk4 inp true using 2 with x
        exact congrArg (bitVal ℝ)
          (((heval x).trans (Unbounded.interpretation_and a _)).trans (decide_eq_decide.2 Iff.rfl))
      | or a =>
        refine (fools_bitVal_not_iff _).mp ?_
        convert hh.fools_bitVal_forall_eq hk4 inp false using 2 with x
        exact congrArg (bitVal ℝ) (by
          rw [heval, Unbounded.interpretation_or, ← decide_not]
          exact decide_eq_decide.2 (by simp))
    · exact absurd hsize (by simp)

/-- **Braverman inverse-polynomial fooling bound for `polyHashPRG`** ([Braverman2010];
[Vadhan2012], Section 3.5.5; [WegmanCarter1981]): over uniform `seedLen d Δ m`-bit seeds,
`polyHashPRG d Δ m` fools every `m`-input unbounded-fan-in `AC⁰` circuit of size at most
`(m + 1) ^ d` and depth at most `Δ` (with no explicit fan-in hypothesis) to additive error at most
`1 / 2 ^ ac0ParamQ d m ≤ min (1 / 16) (1 / (2 * (m + 1) ^ d))`. -/
theorem polyHashPRG_fools {d Δ m : ℕ} (c : Circuit Unbounded.signature m 1)
    (hsize : c.size ≤ (m + 1) ^ d) (hdepth : c.depth ≤ Δ) :
    |(#{z : BitString (seedLen d Δ m) |
        c.eval Unbounded.interpretation
          (BitString.ofList m (polyHashPRG d Δ m (List.ofFn z))) 0 = true} : ℝ) /
        (2 : ℝ) ^ seedLen d Δ m -
      (c.satCount Unbounded.interpretation : ℝ) / (2 : ℝ) ^ m| ≤
      1 / (2 : ℝ) ^ ac0ParamQ d m := by
  let g : BitString (seedLen d Δ m) → BitString m :=
    fun z => BitString.ofList m (polyHashPRG d Δ m (List.ofFn z))
  have hHash := isKWiseIndependentHash_polyHashPRG d Δ m
  have hFool : BitString.Fools ((PMF.uniformOfFintype (BitString (seedLen d Δ m))).map g)
      (1 / (2 : ℝ) ^ ac0ParamQ d m) fun x => bitVal ℝ (c.eval Unbounded.interpretation x 0) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa only [show ac0ParamQ 0 m = 4 by simp [ac0ParamQ]] using
        fools_of_size_le_one hHash (four_le_ac0Independence 0 Δ m) c
          (by simpa only [pow_zero] using hsize)
    · have hm_le := Nat.le_self_pow hd.ne' (m + 1)
      have h2q := two_mul_succ_pow_le_two_pow_ac0ParamQ d m
      simpa only [Unbounded.eval_dedup] using fools_of_independence_le
        (le_trans (by decide) (le_max_right _ _) : 1 ≤ ac0ParamQ d m) (Unbounded.dedup c)
        ((Unbounded.fanInAtMost_dedup c).mono (Nat.le_sub_one_of_lt (by omega)))
        (by rw [Unbounded.size_dedup]; omega) ((Unbounded.depth_dedup_le c).trans hdepth)
        le_rfl hHash.isKWiseIndependent_map
  have hsum_bitVal : ∀ {β : Type} [Fintype β] (f : β → Bool),
      ∑ x : β, bitVal ℝ (f x) = (#{x : β | f x = true} : ℝ) := fun f => by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun x _ => by cases f x <;> simp [bitVal]
  simpa only [Fools, Cslib.Probability.PMF.sum_uniformOfFintype_map_mul,
    Fintype.expect_eq_sum_div_card, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    Circuit.satCount, hsum_bitVal] using hFool

end Cslib.Circuits.Boolean.Braverman
