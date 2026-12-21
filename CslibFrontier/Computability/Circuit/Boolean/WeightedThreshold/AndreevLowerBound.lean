/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ThresholdCounting
public import CslibFrontier.Foundations.Combinatorics.Hoeffding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Depth-two threshold gate and wire lower bounds for Andreev's function

For `m > 0`, a depth-two arbitrary-real-weight circuit on `n = 2 ^ b + b * m` bits has
agreement at most the fixed-weight counting/Hoeffding bound proved below. Under each block
restriction the bottom weight vectors are fixed; only their thresholds depend on the assigned
inputs. Counting these shifts saves one logarithmic factor compared with counting arbitrary LTFs.
A simultaneous bound at all survivor counts and Cauchy–Schwarz averaging give quadratic dependence
on the agreement advantage `ε`.

For `m ≤ 2 ^ b` and `3 (b + 2) / √(2 ^ b) ≤ ε ≤ 1`, the explicit inequalities are
`m · 2^b · ε² ≤ 144 (b + 2) · c.size · √n` and
`m · √m · 2^b · ε² ≤ 144 (b + 2) · c.wireCount`. In the balanced regime these express
`Ω(ε² n^(3/2) / log² n)` gates and `Ω(ε² n^(5/2) / log^(5/2) n)` active wires.
The exact case follows at `ε = 1/2`.

These are original improvements. The restriction estimates are the repaired Kane–Williams
lemmas ([KaneWilliams2016], `arXiv:1511.07860v1`, Lemmas 1.1 and 3.1); the stronger counting and
averaging arguments are not claims attributed to that paper. All endpoints below are explicit
finite inequalities, rather than formal asymptotic-limit statements.
-/
@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold
open BitString Finset Cslib.Combinatorics.LittlewoodOfford

/-! ### Live block variables and subcube evaluation of Andreev's function -/

/-- `andreevBlockVar b m` is jointly injective across blocks `j : Fin b` and slots `t : Fin m`. -/
theorem andreevBlockVar_joint_injective (b m : ℕ) (j₁ : Fin b) (t₁ : Fin m)
    (j₂ : Fin b) (t₂ : Fin m) (h : andreevBlockVar b m j₁ t₁ = andreevBlockVar b m j₂ t₂) :
    j₁ = j₂ ∧ t₁ = t₂ :=
  Prod.ext_iff.mp (finProdFinEquiv.injective (Fin.natAdd_injective (b * m) (2 ^ b) h))

/-- The live coordinate `andreevBlockVar b m j (σ j)` in block `j` chosen by `σ : Fin b → Fin m`. -/
def andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m) (j : Fin b) : Fin (2 ^ b + b * m) :=
  andreevBlockVar b m j (σ j)

/-- For any block selection `σ : Fin b → Fin m`, `andreevLiveVar b m σ` is injective. -/
theorem andreevLiveVar_injective (b m : ℕ) (σ : Fin b → Fin m) :
    Function.Injective (andreevLiveVar b m σ) :=
  fun j₁ j₂ h => (andreevBlockVar_joint_injective b m j₁ (σ j₁) j₂ (σ j₂) h).1

/-- The image of `andreevLiveVar b m σ` is `blockLiveSet (andreevBlockVar b m) σ`. -/
theorem univ_image_andreevLiveVar_eq_blockLiveSet (b m : ℕ) (σ : Fin b → Fin m) :
    univ.image (andreevLiveVar b m σ) = blockLiveSet (andreevBlockVar b m) σ := rfl

/-- Every truth-table coordinate is distinct from every block coordinate. -/
theorem andreevTableIndex_ne_andreevBlockVar (b m : ℕ) (idx : Fin (2 ^ b))
    (j : Fin b) (t : Fin m) : andreevTableIndex b m idx ≠ andreevBlockVar b m j t := by
  fin_index [andreevTableIndex, andreevBlockVar]

/-- No truth-table coordinate belongs to `univ.image (andreevLiveVar b m σ)`. -/
theorem andreevTableIndex_notMem_image_andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m)
    (idx : Fin (2 ^ b)) : andreevTableIndex b m idx ∉ univ.image (andreevLiveVar b m σ) := by
  simp only [mem_image, mem_univ, true_and, not_exists]
  exact fun j hj => andreevTableIndex_ne_andreevBlockVar b m idx j (σ j) hj.symm

/-- The `b`-bit vector of residual block parities of `w` outside the live slots `σ j`. -/
def andreevResidualParities (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) : BitString b :=
  fun j => parityOn (univ.erase (σ j)) fun t => w (andreevBlockVar b m j t)

/-- Updating `andreevLiveVar b m σ` of `w` with `u` shifts the block parities by `u`. -/
theorem andreevParities_embedUpdate_andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) (u : BitString b) :
    andreevParities b m (embedUpdate (andreevLiveVar b m σ) w u) =
      u + andreevResidualParities b m σ w := by
  funext j
  rw [andreevParities, parity, parityOn_eq_xor_erase (mem_univ (σ j))]
  refine congrArg₂ (· ^^ ·) (embedUpdate_emb (andreevLiveVar_injective b m σ) w u j)
    (parityOn_congr fun t ht => embedUpdate_of_notMem w u fun hmem => ?_)
  obtain ⟨j', -, hj'⟩ := mem_image.mp hmem
  obtain ⟨rfl, h2⟩ := andreevBlockVar_joint_injective b m j' (σ j') j t hj'
  exact (mem_erase.mp ht).1 h2.symm

/-- Along `u ↦ embedUpdate (andreevLiveVar b m σ) w u`, `andreev b m` reads the shifted table. -/
theorem andreev_embedUpdate_andreevLiveVar (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) (u : BitString b) :
    andreev b m (embedUpdate (andreevLiveVar b m σ) w u) =
      andreevTable b m w (u + andreevResidualParities b m σ w) := by
  rw [andreev_eq_table_parities, andreevParities_embedUpdate_andreevLiveVar]
  exact embedUpdate_of_notMem w u (andreevTableIndex_notMem_image_andreevLiveVar b m σ _)

/-! ### Measure-preserving truth-table involutions and Hoeffding tail bound -/

/-- The `2 ^ b` truth-table coordinates in `Fin (2 ^ b + b * m)`. -/
def andreevTableCoords (b m : ℕ) : Finset (Fin (2 ^ b + b * m)) :=
  univ.image (andreevTableIndex b m)

/-- `andreevTableCoords b m` has cardinality `2 ^ b`. -/
@[simp] theorem card_andreevTableCoords (b m : ℕ) : #(andreevTableCoords b m) = 2 ^ b := by
  simp [andreevTableCoords, card_image_of_injective _ (andreevTableIndex_injective b m)]

/-- Involution translating the truth-table coordinates by `andreevResidualParities b m σ w`. -/
def andreevShiftResidual (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) : BitString (2 ^ b + b * m) :=
  andreevTranslateTableFun b m (andreevResidualParities b m σ w) false w

@[simp] theorem andreevResidualParities_andreevShiftResidual (b m : ℕ) (σ : Fin b → Fin m)
    (w : BitString (2 ^ b + b * m)) :
    andreevResidualParities b m σ (andreevShiftResidual b m σ w) =
      andreevResidualParities b m σ w := by
  funext j
  simp only [andreevResidualParities, andreevShiftResidual, andreevTranslateTableFun_blockVar]

/-- `andreevShiftResidual b m σ` is an involution. -/
theorem andreevShiftResidual_involutive (b m : ℕ) (σ : Fin b → Fin m) :
    Function.Involutive (andreevShiftResidual b m σ) := fun w => funext <|
  Fin.addCases (fun idx => by
    have h := andreevResidualParities_andreevShiftResidual b m σ w
    rw [andreevShiftResidual] at h
    simp only [andreevShiftResidual, andreevTranslateTableFun_castAdd, Bool.xor_false, h,
      Equiv.symm_apply_apply, Cslib.BitString.add_cancel_right, Equiv.apply_symm_apply,
      andreevTableIndex])
    fun v => by simp only [andreevShiftResidual, andreevTranslateTableFun_natAdd]

/-- Involution XNORing each table coordinate `idx` with `h ((BitString.equivFin b).symm idx)`. -/
def andreevAlignTable (b m : ℕ) (h : BitString b → Bool)
    (w : BitString (2 ^ b + b * m)) : BitString (2 ^ b + b * m) :=
  Fin.addCases (fun idx => !(w (andreevTableIndex b m idx) ^^ h ((BitString.equivFin b).symm idx)))
    (fun v => w (Fin.natAdd (2 ^ b) v))

/-- `andreevAlignTable b m h` is an involution. -/
theorem andreevAlignTable_involutive (b m : ℕ) (h : BitString b → Bool) :
    Function.Involutive (andreevAlignTable b m h) := fun w => funext <|
  Fin.addCases (fun idx => by
    simp only [andreevAlignTable, andreevTableIndex, Fin.addCases_left]
    cases w (Fin.castAdd (b * m) idx) <;> cases h ((BitString.equivFin b).symm idx) <;> rfl)
    fun v => by simp only [andreevAlignTable, Fin.addCases_right]

/-- Composite permutation on `BitString (2 ^ b + b * m)`. -/
def andreevSubcubePerm (b m : ℕ) (σ : Fin b → Fin m) (h : BitString b → Bool) :
    Equiv.Perm (BitString (2 ^ b + b * m)) :=
  (andreevShiftResidual_involutive b m σ).toPerm.trans (andreevAlignTable_involutive b m h).toPerm

/-- Subcube agreement with `h` equals the number of `true` table coordinates under
`andreevSubcubePerm b m σ h`. -/
theorem card_subcube_agree_andreev_eq_card_tableCoords_true (b m : ℕ) (σ : Fin b → Fin m)
    (h : BitString b → Bool) (w : BitString (2 ^ b + b * m)) :
    #{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} =
      #{i ∈ andreevTableCoords b m | andreevSubcubePerm b m σ h w i = true} := by
  rw [andreevTableCoords, filter_image, card_image_of_injective _ (andreevTableIndex_injective b m),
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ((BitString.equivFin b).subtypeEquiv fun u => ?_)
  simp only [andreevSubcubePerm, Equiv.trans_apply, Function.Involutive.coe_toPerm,
    andreevAlignTable, andreevShiftResidual, andreevTranslateTableFun_castAdd, Bool.xor_false,
    andreevTableIndex, Fin.addCases_left, Equiv.symm_apply_apply,
    andreev_embedUpdate_andreevLiveVar, andreevTable]
  cases h u <;> cases w _ <;> decide

/-- **Subcube Hoeffding Tail Bound** for a fixed function `h : BitString b → Bool`. -/
theorem card_subcube_agree_andreev_le (b m : ℕ) (σ : Fin b → Fin m) (h : BitString b → Bool)
    {t : ℝ} (ht : 0 ≤ t) :
    (#{w : BitString (2 ^ b + b * m) |
      t ≤ (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
        (2 : ℝ) ^ b / 2} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * Real.exp (-(2 * t ^ 2 / (2 : ℝ) ^ b)) := by
  refine (le_of_eq ?_).trans (by
    simpa only [card_andreevTableCoords, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      Cslib.BitString.card_filter_le_card_filter_sub_half_le (andreevTableCoords b m)
        (card_pos.mp (by rw [card_andreevTableCoords]; positivity)) true ht)
  simp_rw [card_subcube_agree_andreev_eq_card_tableCoords_true, ← Fintype.card_subtype]
  exact congrArg Nat.cast (Fintype.card_congr
    ((andreevSubcubePerm b m σ h).subtypeEquiv fun _ => Iff.rfl))

/-- **Union Bound over a Finite Family of Subcube Functions**. -/
theorem card_exists_mem_agree_andreev_le (b m : ℕ) (σ : Fin b → Fin m)
    (H : Finset (BitString b → Bool)) {t : ℝ} (ht : 0 ≤ t) :
    (#{w : BitString (2 ^ b + b * m) | ∃ h ∈ H,
      t ≤ (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
        (2 : ℝ) ^ b / 2} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * (#H : ℝ) * Real.exp (-(2 * t ^ 2 / (2 : ℝ) ^ b)) := by
  classical
  refine ((Nat.cast_le (α := ℝ)).mpr ((card_le_card (t := H.biUnion fun h => univ.filter fun w =>
      t ≤ (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
        (2 : ℝ) ^ b / 2) fun w hw => by simpa using hw).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum fun h _ => card_subcube_agree_andreev_le b m σ h ht).trans_eq
    (by simp [mul_assoc, mul_left_comm])

/-! ### Simultaneous union bound over all surviving gate counts `q < 2 ^ b` -/

/-- Bound `((2 ^ b + 1) * M) ^ q * (2 ^ b + 1) ^ (q + b + 1)` on the number of subcube functions in
`IsDepthTwoOverWeights W q` whenever `min (#W + 1) ((2 ^ b + 1) ^ b) ≤ M`
(`card_isDepthTwoOverWeights_le`). -/
def andreevWeightCount (b M q : ℕ) : ℕ := ((2 ^ b + 1) * M) ^ q * (2 ^ b + 1) ^ (q + b + 1)

/-- Simultaneous union-bound tail over all surviving gate counts `q < 2 ^ b` at deviation
`t_q = α * √q + β`, for subcube functions with `q` bottom gates over at most `M - 1` fixed
weight vectors. -/
noncomputable def andreevWeightTail (b M : ℕ) (α β : ℝ) : ℝ :=
  ∑ q ∈ range (2 ^ b), (andreevWeightCount b M q : ℝ) *
    Real.exp (-(2 * (α * Real.sqrt q + β) ^ 2 / (2 : ℝ) ^ b))

theorem andreevWeightTail_nonneg (b M : ℕ) (α β : ℝ) : 0 ≤ andreevWeightTail b M α β :=
  sum_nonneg fun _ _ => by positivity

/-- **Simultaneous Union Bound over all `q < 2 ^ b`** for subcube functions with bottom weight
vectors drawn from `W`. -/
theorem card_exists_lt_two_pow_isDepthTwoOverWeights_agree_andreev_le (b m : ℕ)
    (σ : Fin b → Fin m) (W : Finset (Fin b → ℝ)) {M : ℕ}
    (hM : min (#W + 1) ((2 ^ b + 1) ^ b) ≤ M) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (#{w : BitString (2 ^ b + b * m) | ∃ q < 2 ^ b, ∃ h : BitString b → Bool,
      IsDepthTwoOverWeights W q h ∧ α * Real.sqrt q + β ≤
        (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
          (2 : ℝ) ^ b / 2} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * andreevWeightTail b M α β := by
  classical
  refine ((Nat.cast_le (α := ℝ)).mpr ((card_le_card (t := (range (2 ^ b)).biUnion fun q =>
      univ.filter fun w => ∃ h : BitString b → Bool, IsDepthTwoOverWeights W q h ∧
        α * Real.sqrt q + β ≤
          (#{u : BitString b | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) -
            (2 : ℝ) ^ b / 2) fun w hw => by simpa using hw).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, andreevWeightTail, mul_sum]
  refine sum_le_sum fun q _ => ?_
  have hfam := card_exists_mem_agree_andreev_le b m σ (univ.filter (IsDepthTwoOverWeights W q))
    (t := α * Real.sqrt q + β) (by positivity)
  simp only [mem_filter, mem_univ, true_and] at hfam
  refine hfam.trans ?_
  rw [mul_assoc]
  gcongr
  exact_mod_cast (Fintype.card_fin b ▸ card_isDepthTwoOverWeights_le (κ := Fin b) W q).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hM) q))

/-! ### Simultaneous subcube averaging via Cauchy–Schwarz -/

/-- Simultaneous-in-`q` correlation bound for `f` against `andreev b m`, given for every block
selection `σ` a finite set `W σ` of bottom weight vectors and an unforced-gate count `U σ w` with
average at most `B ≥ 0`. -/
theorem card_eval_eq_andreev_le_of_unforced_mean_le {b m : ℕ} (hm : 0 < m)
    {α β B : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β) (hB0 : 0 ≤ B)
    (f : BitString (2 ^ b + b * m) → Bool) (W : (Fin b → Fin m) → Finset (Fin b → ℝ)) {M : ℕ}
    (hM : ∀ σ, min (#(W σ) + 1) ((2 ^ b + 1) ^ b) ≤ M)
    (U : (Fin b → Fin m) → BitString (2 ^ b + b * m) → ℕ)
    (hU : ∀ (σ : Fin b → Fin m) (w : BitString (2 ^ b + b * m)),
      IsDepthTwoOverWeights (W σ) (U σ w) (fun u => f (embedUpdate (andreevLiveVar b m σ) w u)))
    (hmean : (∑ σ : Fin b → Fin m, ∑ w : BitString (2 ^ b + b * m), (U σ w : ℝ)) ≤
      (Fintype.card (Fin b → Fin m) : ℝ) * (2 : ℝ) ^ (2 ^ b + b * m) * B) :
    (#{w : BitString (2 ^ b + b * m) | f w = andreev b m w} : ℝ) ≤ (2 : ℝ) ^ (2 ^ b + b * m) *
      (1 / 2 + (α * Real.sqrt B + β) / (2 : ℝ) ^ b + andreevWeightTail b M α β) := by
  classical
  have hα0 : 0 ≤ α := (by positivity : (0 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ b) / 2).trans hα
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  set T := andreevWeightTail b M α β
  set N : ℝ := (2 : ℝ) ^ (2 ^ b + b * m)
  set A : ℝ := (#{w : BitString (2 ^ b + b * m) | f w = andreev b m w} : ℝ)
  set C : ℝ := (Fintype.card (Fin b → Fin m) : ℝ)
  have hcardW : (Fintype.card (BitString (2 ^ b + b * m)) : ℝ) = N := by simp [N]
  let agree σ w : ℝ := (#{u : BitString b | f (embedUpdate (andreevLiveVar b m σ) w u) =
    andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ)
  have hsum_σ : (∑ _σ : Fin b → Fin m, (2 : ℝ) ^ b * A) ≤
      ∑ σ : Fin b → Fin m, (N * ((2 : ℝ) ^ b / 2 + β) +
        α * (∑ w : BitString (2 ^ b + b * m), Real.sqrt (U σ w : ℝ)) + N * T * (2 : ℝ) ^ b) :=
    sum_le_sum fun σ _ => by
      let Bad := univ.filter fun w : BitString (2 ^ b + b * m) => ∃ q < 2 ^ b, ∃ h,
        IsDepthTwoOverWeights (W σ) q h ∧ α * Real.sqrt q + β ≤
          (#{u | h u = andreev b m (embedUpdate (andreevLiveVar b m σ) w u)} : ℝ) - 2 ^ b / 2
      have hsum_le := sum_le_sum (s := (univ : Finset (BitString (2 ^ b + b * m)))) fun w _ =>
        show agree σ w ≤ (2 : ℝ) ^ b / 2 + β + α * Real.sqrt (U σ w : ℝ) +
            if w ∈ Bad then (2 : ℝ) ^ b else 0 by
          have hle_2b : agree σ w ≤ (2 : ℝ) ^ b := by
            simpa using (Nat.cast_le (α := ℝ)).mpr (card_filter_le (univ : Finset (BitString b)) _)
          split_ifs with hbad
          · linarith only [hle_2b, mul_nonneg hα0 (Real.sqrt_nonneg (U σ w : ℝ)), hβ, h2b_pos]
          · by_cases hlt : U σ w < 2 ^ b
            · linarith only [not_le.mp fun hge =>
                hbad (mem_filter.mpr ⟨mem_univ w, U σ w, hlt, _, hU σ w, hge⟩)]
            · linarith only [hle_2b, hβ, show (2 : ℝ) ^ b / 2 ≤ α * Real.sqrt (U σ w : ℝ) by
                real_log [hα, show (2 : ℝ) ^ b ≤ (U σ w : ℝ) by exact_mod_cast not_lt.mp hlt]]
      simp only [show (∑ w, agree σ w) = (2 : ℝ) ^ b * A by
          simpa [agree, A] using congrArg (Nat.cast (R := ℝ))
            (sum_card_filter_embedUpdate (andreevLiveVar_injective b m σ)
              (fun w' => f w' = andreev b m w')),
        sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcardW, ← mul_sum,
        sum_ite_mem, univ_inter] at hsum_le
      linarith only [hsum_le, mul_le_mul_of_nonneg_right
        (card_exists_lt_two_pow_isDepthTwoOverWeights_agree_andreev_le b m σ (W σ) (hM σ) hα0 hβ)
        h2b_pos.le]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hsum_σ
  have hcs : (∑ σ : Fin b → Fin m, ∑ w : BitString (2 ^ b + b * m), Real.sqrt (U σ w : ℝ)) ≤
      C * N * Real.sqrt B := by
    simpa [C, hcardW, Fintype.sum_prod_type] using sum_sqrt_le_card_mul_sqrt
      (univ : Finset ((Fin b → Fin m) × BitString (2 ^ b + b * m)))
      (F := fun p => (U p.1 p.2 : ℝ)) (fun _ _ => by positivity) hB0
      (by simpa [C, hcardW, Fintype.sum_prod_type] using hmean)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_
    (by simpa [C] using pow_pos (Nat.cast_pos.mpr hm) b : 0 < C)) h2b_pos
  linear_combination hsum_σ + mul_le_mul_of_nonneg_left hcs hα0 -
    C * N * mul_div_cancel₀ (α * Real.sqrt B + β) h2b_pos.ne'

/-- Squaring step: a correlation bound with excess `2 ^ b * (ε - T) - β ≥ 0` over the deviation
offset gives `(2 ^ b * (ε - T) - β) ^ 2 ≤ α ^ 2 * B`. -/
theorem sq_le_of_corr_le {b n : ℕ} {α β ε T B : ℝ} (hB0 : 0 ≤ B)
    (hpos : 0 ≤ (2 : ℝ) ^ b * (ε - T) - β)
    (hbound : (2 : ℝ) ^ n * (1 / 2 + ε) ≤
      (2 : ℝ) ^ n * (1 / 2 + (α * Real.sqrt B + β) / (2 : ℝ) ^ b + T)) :
    ((2 : ℝ) ^ b * (ε - T) - β) ^ 2 ≤ α ^ 2 * B := by
  have h1 := le_of_mul_le_mul_left hbound (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  have h2 : (2 : ℝ) ^ b * (ε - T) - β ≤ α * Real.sqrt B := by
    linarith only [(le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)).mp
      (by linarith only [h1] : ε - T ≤ (α * Real.sqrt B + β) / (2 : ℝ) ^ b)]
  simpa only [mul_pow, Real.sq_sqrt hB0] using pow_le_pow_left₀ hpos h2 2

/-! ### Explicit deviation scales -/

/-- Canonical slope `α = √(2 ^ b * (b + 2 + log M))` of the deviation `t_q = α * √q + β`. -/
noncomputable def andreevWeightScale (b M : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log M))

theorem andreevWeightScale_sq (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    andreevWeightScale b M ^ 2 = (2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log M) :=
  Real.sq_sqrt (by have := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M); positivity)

theorem sqrt_two_pow_div_two_le_andreevWeightScale (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ andreevWeightScale b M := by
  have hlog := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)
  real_log [andreevWeightScale, hlog, show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]

/-- At slope `α = andreevWeightScale b M` and offset `β = (b + 2) * √(2 ^ b)`, the simultaneous
tail is at most `(1 / 2) ^ (b + 6)`. -/
theorem andreevWeightTail_scale_le (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    andreevWeightTail b M (andreevWeightScale b M) (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b)) ≤
      (1 / 2 : ℝ) ^ (b + 6) := by
  set x : ℝ := (2 : ℝ) ^ b
  have hx_pos : 0 < x := by positivity
  have hx1' : x + 1 ≤ 2 * x := by linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := b)]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  set A : ℝ := (b : ℝ) + 2 + Real.log M
  set α := andreevWeightScale b M
  set β := ((b : ℝ) + 2) * Real.sqrt x
  set K : ℝ := Real.exp (-(2 * ((b : ℝ) + 2) ^ 2))
  set r : ℝ := (x + 1) ^ 2 * M * Real.exp (-(2 * A))
  have hterm (q : ℕ) : (andreevWeightCount b M q : ℝ) *
      Real.exp (-(2 * (α * Real.sqrt q + β) ^ 2 / x)) ≤ (x + 1) ^ (b + 1) * K * r ^ q := by
    have harg : x * (A * q + ((b : ℝ) + 2) ^ 2) ≤ (α * Real.sqrt q + β) ^ 2 := by
      rw [add_sq (α * Real.sqrt q) β, mul_pow α, Real.sq_sqrt (Nat.cast_nonneg q),
        andreevWeightScale_sq b hM, mul_pow ((b : ℝ) + 2), Real.sq_sqrt hx_pos.le]
      dsimp only [A, x]
      linarith only [show 0 ≤ α * Real.sqrt q * β from
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)]
    real_log [andreevWeightCount, r, K, x,
      show -(2 * (α * Real.sqrt q + β) ^ 2 / x) ≤ -(2 * A) * q + -(2 * ((b : ℝ) + 2) ^ 2) by
        rw [mul_div_assoc]
        linarith only [(le_div_iff₀' hx_pos).mpr harg]]
  have hr_le : r ≤ 1 / 4 := by
    real_log [r, A, x, hx1', h2e, hlogM, show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]
  have hgeom : (∑ q ∈ range (2 ^ b), r ^ q) ≤ 4 / 3 :=
    (range_eq_Ico _ ▸ geom_sum_Ico_le_of_lt_one (by positivity) (by linarith only [hr_le])).trans <|
      (div_le_iff₀ (by linarith only [hr_le])).mpr
        ((pow_zero r).symm ▸ (by linarith only [hr_le] : (1 : ℝ) ≤ 4 / 3 * (1 - r)))
  refine ((sum_le_sum fun q _ => hterm q).trans <| (mul_sum ..).symm.trans_le <|
    mul_le_mul_of_nonneg_left hgeom (by positivity)).trans ?_
  real_log [K, x, hx1', h2e, show (4 / 3 : ℝ) ≤ 2 by norm_num,
    show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]

/-- With `ε ≥ 3 (b + 2) / √(2 ^ b)`, the canonical offset and tail consume at most
`2 ε / 3`, leaving a nonnegative excess of at least `2 ^ b * ε / 3`. -/
theorem excess_ge_of_three_mul_div_sqrt_le {b M : ℕ} (hM : 1 ≤ M) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) :
    (2 : ℝ) ^ b * ε / 3 ≤ (2 : ℝ) ^ b * (ε -
      andreevWeightTail b M (andreevWeightScale b M)
        (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b))) -
      ((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b) := by
  have hx : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ b) := by positivity
  have ht : andreevWeightTail b M (andreevWeightScale b M)
      (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b)) ≤ ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) :=
    (andreevWeightTail_scale_le b hM).trans <| by
      real_log [show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b,
        show (1 : ℝ) ≤ (b : ℝ) + 2 by cast_linarith only]
  have h1 : 3 * ((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b) ≤ ε * (2 : ℝ) ^ b := by
    simpa only [mul_assoc, Real.mul_self_sqrt hx.le] using
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mp hε) hs.le
  nlinarith [h1, mul_le_mul_of_nonneg_left
    (by linarith only [ht, mul_div_assoc (3 : ℝ) _ _ ▸ hε] :
      3 * andreevWeightTail b M (andreevWeightScale b M)
        (((b : ℝ) + 2) * Real.sqrt ((2 : ℝ) ^ b)) ≤ ε) hx.le]

/-! ### Depth-two gate and wire correlation and lower bounds -/

/-- Gate correlation bound counting only threshold shifts of the circuit's fixed bottom weights. -/
theorem card_eval_eq_andreev_le_of_depth_le_two_size {b m : ℕ} (hm : 0 < m)
    {α β : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1) :
    (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 +
        (α * Real.sqrt (4 * (1 / (m : ℝ)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ))
          + β) / (2 : ℝ) ^ b + andreevWeightTail b (c.size + 1) α β) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact card_eval_eq_andreev_le_of_unforced_mean_le hm hα hβ (by positivity) _ _
    (fun _ => (min_le_left _ _).trans (Nat.succ_le_succ (card_circuitLiveWeights_le_size c o _))) _
    (fun σ => isDepthTwoOverWeights_eval_embedUpdate_const c hd o (andreevLiveVar_injective b m σ))
    (by simpa only [Fintype.card_fin, univ_image_andreevLiveVar_eq_blockLiveSet] using
      sum_circuitUnforcedConstCount_blockLiveSet_le c o _ (andreevBlockVar_joint_injective b m))

/-- Explicit gate lower bound with separate slope and offset. -/
theorem size_ge_of_card_eval_eq_andreev_ge {b m : ℕ} (hm : 0 < m)
    {α β ε : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hpos : 0 ≤ (2 : ℝ) ^ b * (ε - andreevWeightTail b (c.size + 1) α β) - β)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    ((2 : ℝ) ^ b * (ε - andreevWeightTail b (c.size + 1) α β) - β) ^ 2 ≤
      α ^ 2 * (4 * (1 / (m : ℝ)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ)) :=
  sq_le_of_corr_le (by positivity) hpos (hcorr.trans
    (card_eval_eq_andreev_le_of_depth_le_two_size hm hα hβ c hd o))

private theorem scale_bound_of_sq_le {b r : ℕ} {ε A B D : ℝ} (hA : 0 ≤ A)
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (hAB : A * B = 4 * (r : ℝ) * D)
    (hsq : ∀ {α β : ℝ}, Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α → 0 ≤ β →
      0 ≤ (2 : ℝ) ^ b * (ε - andreevWeightTail b (r + 1) α β) - β →
      ((2 : ℝ) ^ b * (ε - andreevWeightTail b (r + 1) α β) - β) ^ 2 ≤ α ^ 2 * B) :
    A * (2 : ℝ) ^ b * ε ^ 2 ≤ 36 * ((b : ℝ) + 2 + Real.log (r + 1)) * (r : ℝ) * D := by
  have hε0 : 0 ≤ ε := (by positivity : 0 ≤ 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b)).trans hε
  have hex := excess_ge_of_three_mul_div_sqrt_le (b := b) (M := r + 1) (by omega) hε
  have h := (pow_le_pow_left₀ (by positivity) hex 2).trans
    (hsq (sqrt_two_pow_div_two_le_andreevWeightScale b (by omega)) (by positivity)
      ((by positivity : 0 ≤ (2 : ℝ) ^ b * ε / 3).trans hex))
  rw [andreevWeightScale_sq b (by omega), Nat.cast_add, Nat.cast_one] at h
  refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ b) ?_ (by positivity)
  linear_combination 9 * mul_le_mul_of_nonneg_left h hA +
    9 * (2 : ℝ) ^ b * ((b : ℝ) + 2 + Real.log (r + 1)) * hAB

/-- Canonical gate bound: the counting loss is `b + 2 + log (c.size + 1)`.
For polynomial resources this is linear in `b`, saving one logarithm over unrestricted LTF
  counting. -/
theorem size_ge_of_card_eval_eq_andreev_ge_of_le_eps {b m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.size + 1)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m :
        ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact scale_bound_of_sq_le hm0.le hε (by field_simp)
    fun hα hβ hp => size_ge_of_card_eval_eq_andreev_ge hm hα hβ c hd o hp hcorr

/-- Wire correlation bound counting only threshold shifts of the circuit's fixed bottom weights. -/
theorem card_eval_eq_andreev_le_of_depth_le_two_wireCount {b m : ℕ} (hm : 0 < m)
    {α β : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1) :
    (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ) ≤
      (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 +
        (α * Real.sqrt (4 * (c.wireCount : ℝ) * (1 / (m : ℝ)) * Real.sqrt (1 / (m : ℝ))) + β) /
          (2 : ℝ) ^ b + andreevWeightTail b (c.wireCount + 1) α β) := by
  classical
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact card_eval_eq_andreev_le_of_unforced_mean_le hm hα hβ (by positivity) _ _ (fun _ =>
    (min_le_left _ _).trans (Nat.succ_le_succ (card_circuitLiveWeights_le_wireCount c o _))) _
    (fun σ => isDepthTwoOverWeights_eval_embedUpdate c hd o (andreevLiveVar_injective b m σ))
    (by simpa only [Fintype.card_fin, univ_image_andreevLiveVar_eq_blockLiveSet] using
      sum_circuitUnforcedAtMostOneCount_blockLiveSet_le c o _ (andreevBlockVar_joint_injective b m))

/-- Explicit wire lower bound with separate slope and offset. -/
theorem wireCount_ge_of_card_eval_eq_andreev_ge {b m : ℕ} (hm : 0 < m)
    {α β ε : ℝ} (hα : Real.sqrt ((2 : ℝ) ^ b) / 2 ≤ α) (hβ : 0 ≤ β)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hpos : 0 ≤ (2 : ℝ) ^ b * (ε - andreevWeightTail b (c.wireCount + 1) α β) - β)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    ((2 : ℝ) ^ b * (ε - andreevWeightTail b (c.wireCount + 1) α β) - β) ^ 2 ≤
      α ^ 2 * (4 * (c.wireCount : ℝ) * (1 / (m : ℝ)) * Real.sqrt (1 / (m : ℝ))) :=
  sq_le_of_corr_le (by positivity) hpos (hcorr.trans
    (card_eval_eq_andreev_le_of_depth_le_two_wireCount hm hα hβ c hd o))

/-- Canonical wire bound: the counting loss is `b + 2 + log (c.wireCount + 1)`.
For polynomial resources this is linear in `b`, saving one logarithm over unrestricted LTF
  counting. -/
theorem wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps {b m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.wireCount + 1)) * (c.wireCount : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simpa only [mul_one] using scale_bound_of_sq_le (A := (m : ℝ) * Real.sqrt m) (D := 1)
    (by positivity) hε (by
      rw [Real.sqrt_div' _ hm0.le, Real.sqrt_one]
      field_simp)
    fun hα hβ hp => wireCount_ge_of_card_eval_eq_andreev_ge hm hα hβ c hd o hp hcorr

private theorem card_eval_eq_andreev_of_computes {b m : ℕ}
    (c : Circuit signature (2 ^ b + b * m) 1)
    (hcomp : c.Computes interpretation (single (andreev b m))) :
    (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + 1 / 2) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w 0 = andreev b m w} : ℝ) := by
  rw [filter_true_of_mem (p := fun w => c.eval interpretation w 0 = andreev b m w)
      fun w _ => congrFun (hcomp w) 0, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  cast_linarith

/-- Exact computation specializes the improved average-case bound at `ε = 1 / 2`. -/
theorem size_ge_of_computes_andreev {b m : ℕ} (hm : 0 < m)
    (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / 2)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2)
    (hcomp : c.Computes interpretation (single (andreev b m))) :
    (m : ℝ) * (2 : ℝ) ^ b * (1 / 2) ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.size + 1)) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m :
        ℕ) : ℝ) :=
  size_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hb c hd 0
    (card_eval_eq_andreev_of_computes c hcomp)

/-- Exact computation specializes the improved average-case bound at `ε = 1 / 2`. -/
theorem wireCount_ge_of_computes_andreev {b m : ℕ} (hm : 0 < m)
    (hb : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ 1 / 2)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2)
    (hcomp : c.Computes interpretation (single (andreev b m))) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * (1 / 2) ^ 2 ≤
      36 * ((b : ℝ) + 2 + Real.log (c.wireCount + 1)) * (c.wireCount : ℝ) :=
  wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hb c hd 0
    (card_eval_eq_andreev_of_computes c hcomp)

/-- Remove the logarithm of the resource by splitting at `2 ^ (3 * b)`. -/
private theorem resource_bound_of_log_bound (b r : ℕ) {A ε D : ℝ} (_ : 0 ≤ A) (hD : 0 ≤ D)
    (hA : A ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ b * D)
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : A * (2 : ℝ) ^ b * ε ^ 2 ≤ 36 * ((b : ℝ) + 2 + Real.log (r + 1)) * r * D) :
    A * (2 : ℝ) ^ b * ε ^ 2 ≤ 144 * ((b : ℝ) + 2) * r * D := by
  by_cases hr : r < 2 ^ (3 * b)
  · have hlog : Real.log ((r : ℝ) + 1) ≤ 3 * (b : ℝ) := by
      real_log [show (r : ℝ) + 1 ≤ (2 : ℝ) ^ (3 * b) by cast_linarith, Real.two_pow_le_exp (3 * b)]
    have hcoeff : 36 * ((b : ℝ) + 2 + Real.log (r + 1)) ≤ 144 * ((b : ℝ) + 2) := by
      linarith only [hlog]
    exact hsmall.trans (by gcongr)
  · have hεsq : ε ^ 2 ≤ 1 := pow_le_one₀
      ((by positivity : 0 ≤ 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b)).trans hε) hε1
    have hle : A * (2 : ℝ) ^ b * ε ^ 2 ≤ (2 : ℝ) ^ (3 * b) * D := by
      refine (by gcongr :
        A * (2 : ℝ) ^ b * ε ^ 2 ≤ ((2 : ℝ) ^ b * (2 : ℝ) ^ b * D) * (2 : ℝ) ^ b * 1).trans_eq ?_
      rw [Nat.mul_comm 3 b, pow_mul]
      ring
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((show (2 : ℝ) ^ (3 * b) ≤ r by exact_mod_cast not_lt.mp hr).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg r) (by cast_linarith only))) hD)

/-- Explicit gate bound with a linear counting loss in `b`, valid when `m ≤ 2 ^ b`.
At `b * m = 2 ^ b` this gives `Ω(ε² n^(3/2) / log² n)`. -/
theorem size_ge_of_card_eval_eq_andreev_ge_of_le_two_pow {b m : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) (hε1 : ε ≤ 1)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      144 * ((b : ℝ) + 2) * (c.size : ℝ) * Real.sqrt ((2 ^ b + b * m : ℕ) : ℝ) :=
  resource_bound_of_log_bound b c.size (Nat.cast_nonneg m) (by positivity)
    (by real_log [show (m : ℝ) ≤ (2 : ℝ) ^ b by exact_mod_cast hmN,
      show (1 : ℝ) ≤ (2 : ℝ) ^ b from one_le_pow₀ (by norm_num),
      (show (1 : ℝ) ≤ ((2 ^ b + b * m : ℕ) : ℝ) by
        exact_mod_cast (Nat.one_le_two_pow (n := b)).trans (Nat.le_add_right _ _))])
    hε hε1 (size_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hε c hd o hcorr)

/-- Explicit active-wire bound with linear counting loss in `b`.
At `b * m = 2 ^ b` this gives `Ω(ε² n^(5/2) / log^(5/2) n)`. -/
theorem wireCount_ge_of_card_eval_eq_andreev_ge_of_le_two_pow {b m : ℕ} (hm : 0 < m)
    (hmN : m ≤ 2 ^ b) {ε : ℝ}
    (hε : 3 * ((b : ℝ) + 2) / Real.sqrt ((2 : ℝ) ^ b) ≤ ε) (hε1 : ε ≤ 1)
    (c : Circuit signature (2 ^ b + b * m) 1) (hd : c.depth ≤ 2) (o : Fin 1)
    (hcorr : (2 : ℝ) ^ (2 ^ b + b * m) * (1 / 2 + ε) ≤
      (#{w : BitString (2 ^ b + b * m) | c.eval interpretation w o = andreev b m w} : ℝ)) :
    (m : ℝ) * Real.sqrt (m : ℝ) * (2 : ℝ) ^ b * ε ^ 2 ≤
      144 * ((b : ℝ) + 2) * (c.wireCount : ℝ) := by
  simpa only [mul_one] using resource_bound_of_log_bound b c.wireCount (D := 1)
    (by positivity) zero_le_one
    (by real_log [show (m : ℝ) ≤ (2 : ℝ) ^ b by exact_mod_cast hmN,
      show (1 : ℝ) ≤ (2 : ℝ) ^ b from one_le_pow₀ (by norm_num)]) hε hε1
    (by simpa only [mul_one] using
      wireCount_ge_of_card_eval_eq_andreev_ge_of_le_eps hm hε c hd o hcorr)

end Cslib.Circuits.Boolean.WeightedThreshold
