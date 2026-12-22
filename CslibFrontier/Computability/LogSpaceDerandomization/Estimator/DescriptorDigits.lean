/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits

/-!
# The increment digits of a row

The contribution of a descriptor to the increment of its group at an endpoint `y` is the product
of its coefficient with its value operand, if the descriptor ends at `y`, and zero otherwise. Its
digits are computed from the stored descriptor and earlier answers, in the clamp unit of the
group. The digits of the increment are the digits of the sum of the contributions of the
numbered descriptors of the group.

## Main definitions

* `Desc.contributionDigits`: the digits of the contribution of a descriptor.
* `DescriptorRead.incrementDigits`: the digits of the increment of a group.

## Main results

* `descriptorDigits_increment`: the increment digits represent the row increment in the clamp
  unit of its group.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

/-! ### Contributions -/

/-- The magnitude `num / den` of a coefficient times the value leaf, negated if `negative`. -/
@[expose] def termExpr (negative : Bool) (num den : ℕ) : NumExpr Unit :=
  if negative then .neg (.mul (.const num den) (.leaf ())) else .mul (.const num den) (.leaf ())

namespace Desc

variable {m : ℕ}

/-- Whether the contribution of a descriptor is negative: its sign bit differs from the sign of
its line. -/
@[expose] def negativeTerm (D : Desc m) (a d : ℕ) : Bool :=
  D.sign == (D.line a d == some .neg)

/-- The numerator of the magnitude of the coefficient of a descriptor of a row of exponent `a`. -/
@[expose] def scaleNum (D : Desc m) (P a d : ℕ) : ℕ :=
  if (D.line a d).isNone then 1
  else sideData P a ^ 4 * 2 ^ (4 * (a - D.exponent a d))

/-- The denominator of the magnitude of the coefficient of a descriptor of a row of exponent
`a`, including the averaging factor of its walk and the clamp unit of its group with port unit
`2 ^ c` and clamp exponent `c + 4 + margin`. -/
@[expose] def scaleDen (D : Desc m) (ζBits margin P a walk M d : ℕ) : ℕ :=
  let u := 4 + margin + 3 * d + 8 * D.steps walk a M d
  if (D.line a d).isNone then 2 ^ (u + ζBits)
  else sideData P (max a (D.exponent a d)) ^ 4 * 2 ^ (u + 4 * (D.exponent a d - a))

/-- The digits of the contribution of a descriptor at the endpoint `y` and the signal `ν`, in the
clamp unit of its group: the coefficient times the value operand if the descriptor ends at `y` with
the signal `ν`, and zero otherwise. -/
@[expose] noncomputable def contributionDigits (D : Desc m) (read : DescriptorRead m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2) : ℕ → Dig :=
  if D.encodedEndpoint read.basePort p τ rounds N M d P σ read.position x = some y ∧
      ν = D.kind.signal then
    (termExpr (D.negativeTerm τ.frame.a d) (D.scaleNum P τ.frame.a d)
      (D.scaleDen ζBits margin P τ.frame.a p.walk M d)).digits
      fun _ => D.portDigits read c p τ rounds N M d P σ x
  else fun _ => zeroDig

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

private theorem rate_div_ratio (a k : ℕ) :
    rate k / rate a = (2 : ℝ) ^ (4 * (a - k)) / 2 ^ (4 * (k - a)) := by
  simp only [rate, inv_pow, ← pow_mul, Nat.mul_comm _ 4]
  have h : 4 * a + 4 * (k - a) = 4 * k + 4 * (a - k) := by omega
  field_simp
  rw [← pow_add, ← pow_add, h]

private theorem lineScale_ratio (a k : ℕ) :
    lineScale P a k =
      ((sideData P a : ℝ) ^ 4 * 2 ^ (4 * (a - k))) /
        ((sideData P (max a k) : ℝ) ^ 4 * 2 ^ (4 * (k - a))) := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hmax : (0 : ℝ) < side P (max a k) := by
    exact_mod_cast side_pos P (max a k) (Fact.out : P.Prime).pos
  rw [lineScale, rate_div_ratio, gridMass, gridMass, sideData_eq_side, sideData_eq_side]
  field_simp

/-- The magnitude of the coefficient of an admissible descriptor is `|termCoef|` divided by the
averaging factor of its walk and the clamp unit of its group, and at most one. -/
theorem scaleNum_div_scaleDen (τ : RowTask P HP) (p : EstimatorParams) (ζBits margin : ℕ)
    (D : Desc HP.m) {M d : ℕ} (hD : D.Admissible p τ M d) (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) :
    let r := (D.scaleNum P τ.frame.a d : ℝ) / D.scaleDen ζBits margin P τ.frame.a p.walk M d
    r = |termCoef p.ζ τ (D.exponent τ.frame.a d) (D.line τ.frame.a d)| /
      (2 : ℝ) ^ (4 + margin + 3 * d + 8 * D.steps p.walk τ.frame.a M d) ∧
      D.scaleNum P τ.frame.a d ≤ D.scaleDen ζBits margin P τ.frame.a p.walk M d ∧
      0 < D.scaleDen ζBits margin P τ.frame.a p.walk M d := by
  intro r
  let u := 4 + margin + 3 * d + 8 * D.steps p.walk τ.frame.a M d
  let k := D.exponent τ.frame.a d
  have hpos : 0 < D.scaleDen ζBits margin P τ.frame.a p.walk M d := by
    unfold scaleDen
    split
    · positivity
    · have hs : 0 < sideData P (max τ.frame.a k) := by
        rw [sideData_eq_side]
        exact side_pos _ _ (Fact.out : P.Prime).pos
      positivity
  have hratio : r = |termCoef p.ζ τ k (D.line τ.frame.a d)| / (2 : ℝ) ^ u := by
    cases hL : D.line τ.frame.a d with
    | none =>
      simp only [r, scaleNum, scaleDen, hL, Option.isNone_none, ↓reduceIte]
      push_cast
      rw [termCoef, hζ, abs_of_nonneg (by positivity), ← one_div, div_div, ← pow_add,
        add_comm ζBits]
    | some ix =>
      have hs : |lineSign ix| = 1 := by cases ix <;> norm_num [lineSign]
      simp only [r, scaleNum, scaleDen, hL, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      push_cast
      rw [termCoef, abs_mul, hs, one_mul, abs_of_nonneg (lineScale_nonneg _ _), lineScale_ratio,
        div_div, pow_add]
      congr 1
      ring
  have hζ0 : 0 ≤ p.ζ := by
    rw [hζ]
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcoeff := abs_termCoef_le τ (D.line τ.frame.a d) hD.lineOffset_lt.le hζ0 hζ1
  have hu : (2 : ℝ) ^ d ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) (by dsimp only [u]; omega)
  have hp : (0 : ℝ) < D.scaleDen ζBits margin P τ.frame.a p.walk M d := by exact_mod_cast hpos
  have hnum : (D.scaleNum P τ.frame.a d : ℝ) ≤ D.scaleDen ζBits margin P τ.frame.a p.walk M d := by
    have h1 : |termCoef p.ζ τ k (D.line τ.frame.a d)| / (2 : ℝ) ^ u ≤ 1 :=
      (div_le_one (by positivity)).2 (hcoeff.trans hu)
    rw [← hratio] at h1
    exact (div_le_one hp).1 h1
  exact ⟨hratio, by exact_mod_cast hnum, hpos⟩

private theorem negativeTerm_abs_coef (τ : RowTask P HP) {ζ : ℝ} (hζ : 0 ≤ ζ) (sign : Bool)
    (k : ℕ) (line : Option (LineIx (Fin (HP.m + 1)))) :
    (if (sign == (line == some .neg)) = true then (-1 : ℝ) else 1) * |termCoef ζ τ k line| =
      (if sign then 1 else -1) * termCoef ζ τ k line := by
  cases line with
  | none => cases sign <;> simp [termCoef, abs_of_nonneg hζ]
  | some ix =>
    cases ix <;> cases sign <;>
      simp [termCoef, lineSign, abs_of_nonneg (lineScale_nonneg _ _)]

variable {N : ℕ} [NeZero N] {B : HierarchyBase concreteParams}
  {E : ℕ → Estimates P concreteParams}

open Classical in
/-- **The digits of the contribution of a descriptor** represent its term at the endpoint `y`, in
the clamp unit of its group with clamp exponent `c + 4 + margin`, and are normalized. -/
theorem contributionDigits_value (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) (D : Desc concreteParams.m) {M j c ζBits margin : ℕ}
    (σ : Environment P 3) (x y : ZMod P) (ν : Fin 2) (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹)
    (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M (dyadicSlack (groups M) j))).Shaped)
    {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M (dyadicSlack (groups M) j)) :
    let d := dyadicSlack (groups M) j
    let v := streamVal fun t => (D.contributionDigits read p (.ofTask τ) concreteParams.k N M d P
      ζBits c margin (ofEnv σ) x.val y.val ν t).val
    clampRange (c + 4 + margin) M j * v =
        (if D.pos Q p τ M d σ x = some y then D.val Q E p τ M d σ x ν else 0) ∧ |v| ≤ 1 := by
  intro d v
  have heq : D.encodedEndpoint read.basePort p (.ofTask τ) concreteParams.k N M d P (ofEnv σ)
      read.position x.val = some y.val ↔ D.pos Q p τ M d σ x = some y := by
    rw [D.encodedEndpoint_eq_pos Q hread.basePort p τ hread.position σ x]
    exact (Option.map_injective (ZMod.val_injective P)).eq_iff' rfl
  by_cases he : D.pos Q p τ M d σ x = some y ∧ ν = D.kind.signal
  swap
  · have hv : v = 0 := by
      simp only [v, contributionDigits, heq, he, ↓reduceIte, streamVal, zeroDig, Int.cast_zero,
        zero_div, tsum_zero]
    rw [hv, mul_zero, abs_zero, eq_comm, ite_eq_right_iff]
    exact ⟨fun hpos => ite_eq_right fun h => he ⟨hpos, h⟩, zero_le_one⟩
  obtain ⟨hpos, hsignal⟩ := he
  have hD : D.Admissible p τ M d := by
    unfold Desc.pos at hpos
    split_ifs at hpos with h
    exact h.1
  obtain ⟨hratio, hle, hden⟩ := scaleNum_div_scaleDen (P := P) τ p ζBits margin D hD hζ
  let a : Unit → ℝ := fun _ => streamVal fun t => (D.portDigits read c p (.ofTask τ)
    concreteParams.k N M d P (ofEnv σ) x.val t).val
  have hU : (0 : ℝ) < 2 ^ c := by positivity
  have ha : a () = _ / 2 ^ c :=
    eq_div_of_mul_eq hU.ne' ((mul_comm _ _).trans (D.portDigits_value Q τ hread hcap p σ hE hpos))
  have hvalid : (termExpr (D.negativeTerm τ.frame.a d) (D.scaleNum P τ.frame.a d)
      (D.scaleDen ζBits margin P τ.frame.a p.walk M d)).Valid a := by
    obtain ⟨h0, h1⟩ := Q.termVal_mem τ hE (D.line τ.frame.a d) (D.move τ p.walk M d σ) x
      (D.ports N)
    have ha1 : |a ()| ≤ 1 := by
      rw [ha, abs_div, abs_of_nonneg h0, abs_of_pos hU, div_le_one hU]
      exact h1.trans hcap
    unfold termExpr
    split <;> exact ⟨⟨hle, hden⟩, ha1⟩
  have hev : v = (termExpr (D.negativeTerm τ.frame.a d) (D.scaleNum P τ.frame.a d)
      (D.scaleDen ζBits margin P τ.frame.a p.walk M d)).eval a := by
    simp only [v, contributionDigits, heq, hpos, hsignal, and_self, ↓reduceIte]
    exact NumExpr.streamVal_digits _ hvalid
  refine ⟨?_, hev ▸ NumExpr.abs_eval_le_one hvalid⟩
  have hsgn := negativeTerm_abs_coef τ (hζ ▸ by positivity : 0 ≤ p.ζ) D.sign
    (D.exponent τ.frame.a d) (D.line τ.frame.a d)
  rw [hev, ite_eq_left hpos, Desc.val, ite_eq_left hsignal, clampRange,
    ← mul_assoc (if D.sign = true then (1 : ℝ) else -1), ← hsgn]
  unfold negativeTerm
  cases D.sign == (D.line τ.frame.a d == some .neg) <;>
    simp only [termExpr, NumExpr.eval, hratio, ha, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp <;> ring

end Desc

/-! ### Increments -/

/-- The digits of the increment of the group `j` of a row at the endpoint `y` and the signal `ν`,
in the clamp unit of the group: the digits of the sum of the contributions of the numbered
descriptors of the group, by a halving tree of depth `Nat.log2` of their count. -/
@[expose] noncomputable def DescriptorRead.incrementDigits {m : ℕ} (read : DescriptorRead m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M P ζBits c margin : ℕ) (σ : EnvData 3)
    (x j y : ℕ) (ν : Fin 2) : ℕ → Dig :=
  let d := dyadicSlack (groups M) j
  let count := descCount m p.walk N d
  sumDigits count count.log2 fun i =>
    (Desc.ofNat m N d i).contributionDigits read p τ rounds N M d P ζBits c margin σ x y ν

variable {P N : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase concreteParams}
  {E : ℕ → Estimates P concreteParams}

open Classical in
/-- **The increment digits represent the row increment** in the clamp unit of the group, with
clamp exponent `c + 4 + margin`, when the earlier answers agree below the group's slack. -/
theorem descriptorDigits_increment (Q : PortSystem P B N) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M j ζBits c margin : ℕ} (σ : Environment P 3) (x y : ZMod P)
    (ν : Fin 2) (hcover : ∀ {m}, m < M → Q.CoversRowsAt E m) (hj : j < groups M)
    (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 2 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hE : ∀ m, (E m).Shaped)
    {read : DescriptorRead concreteParams.m}
    (hread : read.Agrees Q E c M (dyadicSlack (groups M) j)) :
    clampRange (c + 4 + margin) M j * streamVal (fun t =>
      (read.incrementDigits p (.ofTask τ) concreteParams.k N M P ζBits c margin (ofEnv σ) x.val j
        y.val ν t).val) =
      rowIncrement τ.frame (copyBase P concreteParams) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν := by
  let d := dyadicSlack (groups M) j
  let count := descCount concreteParams.m p.walk N d
  let U := clampRange (c + 4 + margin) M j
  let term (i : ℕ) := streamVal fun t => ((Desc.ofNat concreteParams.m N d i).contributionDigits
    read p (.ofTask τ) concreteParams.k N M d P ζBits c margin (ofEnv σ) x.val y.val ν t).val
  have hterm (i : ℕ) := (Desc.ofNat concreteParams.m N d i).contributionDigits_value Q p τ σ x y ν
    (margin := margin) hζ hcap (hE _) hread
  have hsum : U * ∑ i ∈ range count, term i =
      rowIncrement τ.frame (copyBase P concreteParams) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν := by
    have hs := sparse_rowIncrement Q p τ σ x hcover hj ν y
    dsimp only at hs
    rw [hs, Fin.sum_univ_eq_sum_range (fun i =>
        if descPos Q p τ M σ x j i = some y then descVal Q E p τ M σ x j i ν else 0) count,
      mul_sum]
    exact sum_congr rfl fun i _ => (hterm i).1
  have hζ0 : 0 ≤ p.ζ := by
    rw [hζ]
    positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hbound := abs_taskRowIncrement_le_clampRange (B := B) hb hζ0 hζ1 hE τ σ x y hj ν
  have hU : 0 < U := by
    unfold U clampRange
    positivity
  have hnorm : |∑ i ∈ range count, term i| ≤ 1 := by
    rw [← hsum, abs_mul, abs_of_pos hU] at hbound
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [mul_one] using hbound)
  have hcount : count ≤ 2 ^ (count.log2 + 1) := Nat.lt_log2_self.le
  rw [← hsum]
  unfold DescriptorRead.incrementDigits
  exact congrArg (U * ·) (streamVal_sumDigits _ hcount (fun i _ => (hterm i).2) hnorm)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
