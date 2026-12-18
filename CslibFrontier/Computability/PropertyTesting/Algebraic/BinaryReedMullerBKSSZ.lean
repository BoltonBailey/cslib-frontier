/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest.Repetition
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Binary Reed–Muller Distance, AKKLR Characterization, and Optimal BKSSZ `O(1 / ε + 2 ^ d)` Testing

1. **Exact binary Reed–Muller minimum distance `2 ^ (n - d)` & `(2 ^ (d + 1) - 1)`-wise
   uniformity** (`minDist_and_kwise_reedMuller_zmod2`) [Reed1954] [Muller1954], closing the
   binary `d ≥ q` case of `CslibFrontier.Foundations.Data.Code.ReedMuller`.
2. **AKKLR `(d + 1)`-flat characterization & BKSSZ universal-constant soundness**
   (`mem_reedMuller_zmod2_iff_forall_flatSum`, `bkssz_hyperplane_sewing_bound`,
   `bkssz_rmFlatTest_complete_and_sound`) [AlonKaufmanKrivelevichLitsynRon2005]
   [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]: single-flat rejection
   `≥ min(2 ^ d · δ, 1 / 64)` with constant `1 / 64` independent of both `n` and `d`, giving
   `O(1 / ε + 2 ^ d)` query complexity.

## Main definitions

* `Cslib.PropertyTesting.ReedMuller.ofBoolTable`: Boolean-to-`ZMod 2` oracle table conversion.
* `Cslib.PropertyTesting.ReedMuller.IsFlatFrame`, `FlatFrame`: `𝔽₂`-linearly independent frames.
* `Cslib.PropertyTesting.ReedMuller.flatSum`: parity sum over an affine flat `x₀ + span v`.
* `Cslib.PropertyTesting.ReedMuller.relDistRM`: relative Hamming distance to `RM(n, d)`.
* `Cslib.PropertyTesting.ReedMuller.rmFlatTest`: `2 ^ (d + 1)`-query AKKLR–BKSSZ `PCP.LocalTest`.

## Main results

* `Cslib.PropertyTesting.ReedMuller.minDist_and_kwise_reedMuller_zmod2`: exact minimum distance
  `2 ^ (n - d)` and `(2 ^ (d + 1) - 1)`-wise uniformity of binary Reed–Muller codes.
* `Cslib.PropertyTesting.ReedMuller.mem_reedMuller_zmod2_iff_forall_flatSum`: AKKLR `(d + 1)`-flat
  characterization of binary Reed–Muller codes.
* `Cslib.PropertyTesting.ReedMuller.bkssz_hyperplane_sewing_bound`: BKSSZ hyperplane-sewing bound
  on the number of hyperplanes where a far function is close to degree `d`.
* `Cslib.PropertyTesting.ReedMuller.bkssz_rmFlatTest_complete_and_sound`: completeness, universal-
  constant `min(2 ^ d · δ, 1 / 64)` single-trial soundness, and `O(1 / ε + 2 ^ d)` amplification.

## References

* [N. Alon, T. Kaufman, M. Krivelevich, S. Litsyn, D. Ron, *Testing Reed–Muller
  Codes*][AlonKaufmanKrivelevichLitsynRon2005]
* [A. Bhattacharyya, S. Kopparty, G. Schoenebeck, M. Sudan, D. Zuckerman, *Optimal Testing of
  Reed–Muller Codes*][BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]
* [D. E. Muller, *Application of Boolean algebra to switching circuit design and to error
  detection*][Muller1954]
* [I. S. Reed, *A class of multiple-error-correcting codes and the decoding scheme*][Reed1954]
-/

public section

namespace Cslib.PropertyTesting.ReedMuller

open Finset Function
open scoped BigOperators

/-- Boolean-to-`ZMod 2` oracle table conversion matching `Code.reedMuller (ZMod 2) n d`. -/
@[expose] def ofBoolTable {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → ZMod 2) : ZMod 2 :=
  if g (fun i => decide (x i = 1)) then 1 else 0

/-- Computable `𝔽₂`-linear-independence predicate for `k`-frames in `Fin n → ZMod 2`. -/
@[expose] def IsFlatFrame {n k : ℕ} (v : Fin k → Fin n → ZMod 2) : Prop :=
  ∀ c : Fin k → ZMod 2, (∑ j : Fin k, c j • v j) = 0 → c = 0

/-- Computable `Decidable` instance on `IsFlatFrame v` for `Fintype (FlatFrame n k)`. -/
instance instDecidableIsFlatFrame {n k : ℕ} (v : Fin k → Fin n → ZMod 2) :
    Decidable (IsFlatFrame v) :=
  inferInstanceAs (Decidable (∀ c : Fin k → ZMod 2, (∑ j : Fin k, c j • v j) = 0 → c = 0))

/-- Subtype alias of `k`-dimensional `𝔽₂`-linearly independent frames in `Fin n → ZMod 2`. -/
abbrev FlatFrame (n k : ℕ) : Type :=
  {v : Fin k → Fin n → ZMod 2 // IsFlatFrame v}

/-- Parity sum of `f : (Fin n → ZMod 2) → ZMod 2` over the `2 ^ k`-point flat `x₀ + span v`. -/
@[expose] def flatSum {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x₀ : Fin n → ZMod 2)
    (v : Fin k → Fin n → ZMod 2) : ZMod 2 :=
  ∑ c : Fin k → ZMod 2, f (x₀ + ∑ j : Fin k, c j • v j)

open scoped Classical in
/-- Relative Hamming distance from `f` to `Code.reedMuller (ZMod 2) n d`. -/
@[expose] noncomputable def relDistRM (n d : ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  (sInf ((fun g => hammingDist f g) '' (Code.reedMuller (ZMod 2) n d : Set _)) : ℝ) / 2 ^ n

/-- The **AKKLR–BKSSZ `(d + 1)`-flat `PCP.LocalTest`** (`2 ^ (d + 1)` queries per trial)
[AlonKaufmanKrivelevichLitsynRon2005] [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
@[expose] def rmFlatTest (n d : ℕ) :
    PCP.LocalTest (Fin n → Bool) ((Fin n → ZMod 2) × FlatFrame n (d + 1))
      (Fin (d + 1) → ZMod 2) Bool where
  query := fun (x₀, v) c i => decide (x₀ i + ∑ j : Fin (d + 1), c j * v.val j i = 1)
  Accepts _ ans := (∑ c : Fin (d + 1) → ZMod 2, if ans c then (1 : ZMod 2) else 0) = 0

instance instDecidableAcceptsRmFlatTest (n d : ℕ)
    (seed : (Fin n → ZMod 2) × FlatFrame n (d + 1))
    (ans : (Fin (d + 1) → ZMod 2) → Bool) :
    Decidable ((rmFlatTest n d).Accepts seed ans) :=
  inferInstanceAs
    (Decidable ((∑ c : Fin (d + 1) → ZMod 2, if ans c then (1 : ZMod 2) else 0) = 0))

/-! ### Private helpers: `ZMod 2` / `Bool` bridge and Möbius characterization -/

private def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

private def boolToZMod2 (b : Bool) : ZMod 2 := BitString.bitVal (ZMod 2) b

private theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

private def vecToBool {n : ℕ} (x : Fin n → ZMod 2) : Fin n → Bool :=
  fun i => zmod2ToBool (x i)

private def vecOfBool {n : ℕ} (b : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => boolToZMod2 (b i)

private theorem vecOfBool_vecToBool {n : ℕ} (x : Fin n → ZMod 2) : vecOfBool (vecToBool x) = x :=
  funext fun i => boolToZMod2_zmod2ToBool (x i)

private theorem vecToBool_vecOfBool {n : ℕ} (b : Fin n → Bool) : vecToBool (vecOfBool b) = b :=
  funext fun i => zmod2ToBool_boolToZMod2 (b i)

private theorem zmod2_vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (v i)

private theorem zmod2_vec_eq_of_add_eq_zero {n : ℕ} {u v : Fin n → ZMod 2} (h : u + v = 0) :
    u = v :=
  funext fun i => CharTwo.add_eq_zero.mp (congrFun h i)

private theorem exists_coord_eq_one {n : ℕ} {a : Fin n → ZMod 2} (ha : a ≠ 0) :
    ∃ i : Fin n, a i = 1 := by
  by_contra h
  push Not at h
  apply ha
  ext i
  rcases ZMod.eq_zero_or_one (a i) with h0 | h1
  · exact h0
  · exact absurd h1 (h i)

private theorem zmod2_neg_one_pow_zsmul (k : ℕ) (a : ZMod 2) : (-1 : ℤ) ^ k • a = a := by
  have h : (-1 : ZMod 2) = 1 := rfl
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, h, one_pow, one_mul]

private theorem subsetMobius_zmod2 {ι : Type*} (g : Finset ι → ZMod 2) (S : Finset ι) :
    BitString.subsetMobius g S = ∑ T ∈ S.powerset, g T :=
  sum_congr rfl fun T _ => zmod2_neg_one_pow_zsmul (#S - #T) (g T)

private theorem totalDegree_sum_le {ι R κ : Type*} [CommSemiring R] (s : Finset κ)
    (f : κ → MvPolynomial ι R) (d : ℕ) (hf : ∀ k ∈ s, (f k).totalDegree ≤ d) :
    (∑ k ∈ s, f k).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (mem_insert_self a s)) (ih fun k hk => hf k (mem_insert_of_mem hk)))

private theorem aeval_bitVal_eq_eval {n : ℕ} (P : MvPolynomial (Fin n) (ZMod 2))
    (b : Fin n → Bool) :
    MvPolynomial.aeval (fun i (y : Fin n → Bool) => BitString.bitVal (ZMod 2) (y i)) P b =
      MvPolynomial.eval (vecOfBool b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Pi.mul_apply, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
    rfl

private theorem mem_reedMuller_zmod2_iff_lowDegree {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      (fun b => f (vecOfBool b)) ∈ BitString.lowDegree (ZMod 2) (Fin n) d := by
  rw [Code.mem_reedMuller, BitString.lowDegree_eq_map_restrictTotalDegree]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hP, funext (aeval_bitVal_eq_eval P)⟩
  · rintro ⟨P, hP, hPe⟩
    refine ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hP, funext fun x => ?_⟩
    have hx := congrFun hPe (vecToBool x)
    rw [vecOfBool_vecToBool] at hx
    rw [← hx]
    change MvPolynomial.eval x P =
      MvPolynomial.aeval (fun i (y : Fin n → Bool) => BitString.bitVal (ZMod 2) (y i))
        P (vecToBool x)
    simpa only [vecOfBool_vecToBool] using (aeval_bitVal_eq_eval P (vecToBool x)).symm

private theorem mem_reedMuller_zmod2_iff_subsetMobius {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      ∀ S : Finset (Fin n), d < #S →
        (∑ T ∈ S.powerset, f fun i => if i ∈ T then 1 else 0) = 0 := by
  rw [mem_reedMuller_zmod2_iff_lowDegree, BitString.mem_lowDegree_iff_subsetMobius_eq_zero]
  refine forall_congr' fun S => imp_congr_right fun _ => ?_
  rw [subsetMobius_zmod2]
  refine Eq.congr_left (sum_congr rfl fun T _ => congrArg f (funext fun i => ?_))
  by_cases hi : i ∈ T <;> simp [vecOfBool, boolToZMod2, BitString.bitVal, hi]

private def consZeroLin (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun y := Fin.cons (0 : ZMod 2) y
  map_add' _ _ := by ext i; refine Fin.cases (by simp) (fun _ => by simp) i
  map_smul' _ _ := by ext i; refine Fin.cases (by simp) (fun _ => by simp) i

private theorem comp_affine_mem_reedMuller {n m d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : f ∈ Code.reedMuller (ZMod 2) n d)
    (x₀ : Fin n → ZMod 2) (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (fun y => f (x₀ + A y)) ∈ Code.reedMuller (ZMod 2) m d := by
  obtain ⟨P, hP, rfl⟩ := Code.mem_reedMuller.1 hf
  let L : Fin n → MvPolynomial (Fin m) (ZMod 2) :=
    fun i => MvPolynomial.C (x₀ i) + ∑ j : Fin m, MvPolynomial.C (A (Pi.single j 1) i) *
      MvPolynomial.X j
  have hLdeg : ∀ i, (L i).totalDegree ≤ 1 := fun i =>
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_C])
      (totalDegree_sum_le _ _ 1 fun j _ => (MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X j).le))
  refine Code.mem_reedMuller.2 ⟨MvPolynomial.aeval L P, ?_, funext fun y => ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine totalDegree_sum_le _ _ d fun s hs => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin n, (L i ^ s i).totalDegree
        ≤ ∑ i : Fin n, s i * (L i).totalDegree :=
          sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i : Fin n, s i * 1 := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hLdeg i)
      _ = s.sum fun _ e => e := by
          simp only [mul_one, Finsupp.sum]
          exact (sum_subset (subset_univ _) fun i _ hi => by
            simpa only [Finsupp.mem_support_iff, not_not] using hi).symm
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
      _ ≤ d := hP
  · have hLy : ∀ i, MvPolynomial.eval y (L i) = x₀ i + A y i := fun i => by
      simp only [L, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X]
      congr 1
      have hy : y = ∑ j : Fin m, y j • Pi.single j (1 : ZMod 2) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hcomp : ∀ Q : MvPolynomial (Fin n) (ZMod 2),
        MvPolynomial.eval y (MvPolynomial.aeval L Q) = MvPolynomial.eval (x₀ + A y) Q := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp, hLy]; rfl
    exact hcomp P

private theorem mem_reedMuller_of_ge {n d : ℕ} (hd : n ≤ d)
    (f : (Fin n → ZMod 2) → ZMod 2) : f ∈ Code.reedMuller (ZMod 2) n d := by
  rw [mem_reedMuller_zmod2_iff_lowDegree]
  exact BitString.lowDegree_mono (by simpa using hd) (BitString.mem_lowDegree_self _)

private theorem restrict_zero_mem_reedMuller {n d : ℕ}
    {f : (Fin (n + 1) → ZMod 2) → ZMod 2} (hf : f ∈ Code.reedMuller (ZMod 2) (n + 1) d) :
    (fun y : Fin n → ZMod 2 => f (Fin.cons (0 : ZMod 2) y)) ∈ Code.reedMuller (ZMod 2) n d := by
  convert comp_affine_mem_reedMuller hf 0 (consZeroLin n) using 1
  ext y
  simp [consZeroLin]

private theorem sum_powerset_map_succEmb {n : ℕ} (f : (Fin (n + 1) → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) (b : ZMod 2)
    (hfn : ∀ T : Finset (Fin n),
      (if b = 0 then f (fun i => if i ∈ T.map (Fin.succEmb n) then 1 else 0)
       else f (fun i => if i ∈ insert 0 (T.map (Fin.succEmb n)) then 1 else 0)) =
      f (Fin.cons b fun j => if j ∈ T then 1 else 0)) :
    (∑ U ∈ (S.map (Fin.succEmb n)).powerset,
      if b = 0 then f (fun i => if i ∈ U then 1 else 0)
      else f (fun i => if i ∈ insert 0 U then 1 else 0)) =
    ∑ T ∈ S.powerset, f (Fin.cons b fun j => if j ∈ T then 1 else 0) := by
  have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
  refine (sum_nbij (fun T => T.map (Fin.succEmb n))
    (fun _ hT => mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hT)))
    (fun _ _ _ _ h => map_injective _ h) ?_ fun T _ => (hfn T).symm).symm
  intro U hU
  have hUsub : U ⊆ S.map (Fin.succEmb n) := mem_powerset.1 hU
  refine ⟨U.preimage Fin.succ (Fin.succ_injective n).injOn, mem_powerset.2 fun j hj => ?_, ?_⟩
  · simpa [mem_map] using hUsub (mem_preimage.1 hj)
  · ext i
    refine Fin.cases ?_ (fun _ => by simp [mem_map, mem_preimage]) i
    constructor
    · intro hi; rcases mem_map.1 hi with ⟨j, _, hj⟩; exact absurd hj (Fin.succ_ne_zero j)
    · intro h0; exact absurd (hUsub h0) h0not

private theorem diff_zero_eq_zero_of_deg_zero {n : ℕ} {f : (Fin (n + 1) → ZMod 2) → ZMod 2}
    (hf : f ∈ Code.reedMuller (ZMod 2) (n + 1) 0) (y : Fin n → ZMod 2) :
    f (Fin.cons (0 : ZMod 2) y) + f (Fin.cons (1 : ZMod 2) y) = 0 := by
  obtain ⟨P, hP, rfl⟩ := Code.mem_reedMuller.1 hf
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)]
  simp only [MvPolynomial.eval_C, CharTwo.add_self_eq_zero]

private theorem diff_zero_mem_reedMuller {n d : ℕ}
    {f : (Fin (n + 1) → ZMod 2) → ZMod 2} (hf : f ∈ Code.reedMuller (ZMod 2) (n + 1) d) :
    (fun y : Fin n → ZMod 2 => f (Fin.cons (0 : ZMod 2) y) + f (Fin.cons (1 : ZMod 2) y)) ∈
      Code.reedMuller (ZMod 2) n (d - 1) := by
  rw [mem_reedMuller_zmod2_iff_subsetMobius] at hf ⊢
  intro S hS
  by_cases hd0 : d = 0
  · subst hd0
    have hcons := diff_zero_eq_zero_of_deg_zero (mem_reedMuller_zmod2_iff_subsetMobius.2 hf)
    simp only [hcons, sum_const_zero]
  · set S' : Finset (Fin (n + 1)) := insert 0 (S.map (Fin.succEmb n))
    have h0not : (0 : Fin (n + 1)) ∉ S.map (Fin.succEmb n) := by simp [Fin.succ_ne_zero]
    have hcard : #S' = #S + 1 := by rw [card_insert_of_notMem h0not, card_map]
    have hzero := hf S' (by omega)
    rw [sum_powerset_insert h0not] at hzero
    have h1 : (∑ U ∈ (S.map (Fin.succEmb n)).powerset, f fun i => if i ∈ U then 1 else 0) =
        ∑ T ∈ S.powerset, f (Fin.cons (0 : ZMod 2) fun j => if j ∈ T then 1 else 0) := by
      simpa using sum_powerset_map_succEmb f S 0 fun T => by
        simp only [↓reduceIte]
        congr 1; ext i; refine Fin.cases (by simp [mem_map, Fin.succ_ne_zero]) (fun _ => by
          simp [mem_map]) i
    have h2 : (∑ U ∈ (S.map (Fin.succEmb n)).powerset,
          f fun i => if i ∈ insert 0 U then 1 else 0) =
        ∑ T ∈ S.powerset, f (Fin.cons (1 : ZMod 2) fun j => if j ∈ T then 1 else 0) := by
      simpa using sum_powerset_map_succEmb f S 1 fun T => by
        simp only [one_ne_zero, ↓reduceIte]
        congr 1; ext i; refine Fin.cases (by simp) (fun _ => by
          simp [mem_map, Fin.succ_ne_zero]) i
    rw [sum_add_distrib, ← h1, ← h2]
    exact hzero

private theorem hammingNorm_cons_split {n : ℕ} (f : (Fin (n + 1) → ZMod 2) → ZMod 2) :
    hammingNorm f =
      #{y : Fin n → ZMod 2 | f (Fin.cons (0 : ZMod 2) y) ≠ 0} +
        #{y : Fin n → ZMod 2 | f (Fin.cons (1 : ZMod 2) y) ≠ 0} := by
  let emb0 : (Fin n → ZMod 2) ↪ (Fin (n + 1) → ZMod 2) :=
    ⟨fun y => Fin.cons (0 : ZMod 2) y, fun _ _ heq => by simpa using congrArg Fin.tail heq⟩
  let emb1 : (Fin n → ZMod 2) ↪ (Fin (n + 1) → ZMod 2) :=
    ⟨fun y => Fin.cons (1 : ZMod 2) y, fun _ _ heq => by simpa using congrArg Fin.tail heq⟩
  have heq : (univ.filter fun x : Fin (n + 1) → ZMod 2 => f x ≠ 0) =
      (univ.filter fun y : Fin n → ZMod 2 => f (Fin.cons (0 : ZMod 2) y) ≠ 0).map emb0 ∪
      (univ.filter fun y : Fin n → ZMod 2 => f (Fin.cons (1 : ZMod 2) y) ≠ 0).map emb1 := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
    constructor
    · intro hx
      rcases ZMod.eq_zero_or_one (x 0) with h0 | h0
      · left; exact ⟨Fin.tail x, by simpa [← h0, Fin.cons_self_tail] using hx, by
          change Fin.cons (0 : ZMod 2) (Fin.tail x) = x; rw [← h0, Fin.cons_self_tail]⟩
      · right; exact ⟨Fin.tail x, by simpa [← h0, Fin.cons_self_tail] using hx, by
          change Fin.cons (1 : ZMod 2) (Fin.tail x) = x; rw [← h0, Fin.cons_self_tail]⟩
    · rintro (⟨_, hy, rfl⟩ | ⟨_, hy, rfl⟩) <;> exact hy
  rw [hammingNorm, heq, card_union_of_disjoint]
  · simp only [card_map]
  · rw [disjoint_left]
    rintro _ h1 h2
    rcases mem_map.1 h1 with ⟨_, _, rfl⟩
    rcases mem_map.1 h2 with ⟨_, _, h12⟩
    exact one_ne_zero (congrFun h12 0)

private theorem pow_sub_le_hammingNorm_reedMuller {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : f ∈ Code.reedMuller (ZMod 2) n d) (hf0 : f ≠ 0) :
    2 ^ (n - d) ≤ hammingNorm f := by
  induction n generalizing d with
  | zero =>
    rw [Nat.zero_sub, pow_zero]
    exact Nat.one_le_iff_ne_zero.2 (hammingNorm_ne_zero_iff.2 hf0)
  | succ n ih =>
    let g : (Fin n → ZMod 2) → ZMod 2 := fun y => f (Fin.cons (0 : ZMod 2) y)
    let h : (Fin n → ZMod 2) → ZMod 2 :=
      fun y => f (Fin.cons (0 : ZMod 2) y) + f (Fin.cons (1 : ZMod 2) y)
    have hg : g ∈ Code.reedMuller (ZMod 2) n d := restrict_zero_mem_reedMuller hf
    have hh : h ∈ Code.reedMuller (ZMod 2) n (d - 1) := diff_zero_mem_reedMuller hf
    have hsplit := hammingNorm_cons_split f
    by_cases hh0 : h = 0
    · have hsame (y : Fin n → ZMod 2) :
          f (Fin.cons (1 : ZMod 2) y) = f (Fin.cons (0 : ZMod 2) y) :=
        (CharTwo.add_eq_zero.mp (congrFun hh0 y)).symm
      have hg0 : g ≠ 0 := fun hg0 => hf0 <| funext fun x => by
        rw [← Fin.cons_self_tail x]
        rcases ZMod.eq_zero_or_one (x 0) with h0 | h0
        · rw [h0]
          exact congrFun hg0 (Fin.tail x)
        · rw [h0, hsame]
          exact congrFun hg0 (Fin.tail x)
      have hdouble : hammingNorm f = 2 * hammingNorm g := by
        rw [hsplit]
        have heq1 : #{y : Fin n → ZMod 2 | f (Fin.cons (1 : ZMod 2) y) ≠ 0} =
            #{y : Fin n → ZMod 2 | f (Fin.cons (0 : ZMod 2) y) ≠ 0} := by
          congr 1
          ext y
          simp only [mem_filter, mem_univ, true_and, hsame y]
        rw [heq1, ← two_mul]
        rfl
      by_cases hdn : d ≤ n
      · rw [hdouble, show n + 1 - d = (n - d) + 1 by omega, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left 2 (ih hg hg0)
      · rw [show n + 1 - d = 0 by omega, pow_zero]
        exact Nat.one_le_iff_ne_zero.2 (hammingNorm_ne_zero_iff.2 hf0)
    · have hdpos : 1 ≤ d := by
        by_contra hd0
        have hd0' : d = 0 := by omega
        subst hd0'
        exact hh0 (funext (diff_zero_eq_zero_of_deg_zero hf))
      have hge : hammingNorm h ≤ hammingNorm f := by
        rw [hsplit]
        refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
        simp only [mem_filter, mem_univ, true_and, mem_union, h] at hy ⊢
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2, add_zero] at hy
        exact hy rfl
      rw [show n + 1 - d = n - (d - 1) by omega]
      exact (ih hh hh0).trans hge

private theorem indicator_filter_eq_one {n : ℕ} (x : Fin n → ZMod 2) :
    (fun i : Fin n => if i ∈ univ.filter (fun k => x k = 1) then (1 : ZMod 2) else 0) = x := by
  ext i; simp only [mem_filter, mem_univ, true_and]
  rcases ZMod.eq_zero_or_one (x i) with h0 | h0
  · rw [h0]; exact ite_eq_right zero_ne_one
  · rw [h0]; exact ite_eq_left rfl

private theorem support_zmod2_injective {n : ℕ} :
    Injective (fun c : Fin n → ZMod 2 => univ.filter fun i => c i = 1) := by
  intro c₁ c₂ hEq
  ext i
  have hi := Finset.ext_iff.1 hEq i
  simp only [mem_filter, mem_univ, true_and] at hi
  rcases ZMod.eq_zero_or_one (c₁ i) with h1 | h1 <;>
    rcases ZMod.eq_zero_or_one (c₂ i) with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at hi; exact absurd (hi.2 rfl) zero_ne_one
  · rw [h1, h2] at hi; exact absurd (hi.1 rfl) zero_ne_one
  · rw [h1, h2]

private theorem card_filter_prefix_eq {n k : ℕ} (hkn : k ≤ n) (val : ZMod 2) :
    #{y : Fin n → ZMod 2 | ∀ j : Fin k, y (Fin.castLE hkn j) = val} = 2 ^ (n - k) := by
  let P : Finset (Fin n) := (univ : Finset (Fin k)).map (Fin.castLEEmb hkn)
  have hfilt : (univ.filter fun y : Fin n → ZMod 2 => ∀ j : Fin k, y (Fin.castLE hkn j) = val) =
      univ.filter fun y : Fin n → ZMod 2 => ∀ i ∈ P, y i = val := by
    ext y
    simp only [mem_filter, mem_univ, true_and, P, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h _ ⟨j, hj⟩ => hj ▸ h j, fun h j => h _ ⟨j, rfl⟩⟩
  rw [hfilt, Fintype.card_filter_forall_mem_eq P (fun _ => val), ZMod.card, card_compl,
    Fintype.card_fin]
  simp only [P, card_map, card_univ, Fintype.card_fin]

private theorem hammingNorm_prod_X {n d : ℕ} (hdn : d ≤ n) :
    let P : MvPolynomial (Fin n) (ZMod 2) := ∏ i : Fin d, MvPolynomial.X (Fin.castLE hdn i)
    P.totalDegree ≤ d ∧ hammingNorm (fun x => MvPolynomial.eval x P) = 2 ^ (n - d) := by
  intro P
  constructor
  · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin d,
          (MvPolynomial.X (Fin.castLE hdn i) : MvPolynomial (Fin n) (ZMod 2)).totalDegree
        ≤ ∑ _i : Fin d, 1 := sum_le_sum fun i _ => (MvPolynomial.totalDegree_X _).le
      _ = d := by simp
  · have hne : (univ.filter fun x : Fin n → ZMod 2 => MvPolynomial.eval x P ≠ 0) =
        univ.filter fun x : Fin n → ZMod 2 => ∀ j : Fin d, x (Fin.castLE hdn j) = 1 := by
      ext x
      simp only [mem_filter, mem_univ, true_and, P, map_prod, MvPolynomial.eval_X, prod_ne_zero_iff]
      constructor
      · intro hx j
        rcases ZMod.eq_zero_or_one (x (Fin.castLE hdn j)) with h0 | h1
        · exact absurd h0 (hx j trivial)
        · exact h1
      · intro hx j _; rw [hx j]; exact one_ne_zero
    rw [hammingNorm, hne]
    exact card_filter_prefix_eq hdn 1

private theorem indicator_powerset_mem_reedMuller {n d : ℕ} (S : Finset (Fin n)) (hS : #Sᶜ ≤ d) :
    (fun x : Fin n → ZMod 2 => ∏ i ∈ Sᶜ, (1 + x i)) ∈ Code.reedMuller (ZMod 2) n d := by
  let p : Fin n → MvPolynomial (Fin n) (ZMod 2) := fun i => 1 + MvPolynomial.X i
  refine Code.mem_reedMuller.2 ⟨∏ i ∈ Sᶜ, p i, ?_, funext fun x => by simp [p, map_prod]⟩
  refine (MvPolynomial.totalDegree_finsetProd Sᶜ p).trans ?_
  have hterm : ∀ i ∈ Sᶜ, (p i).totalDegree ≤ 1 := fun i _ =>
    (MvPolynomial.totalDegree_add (1 : MvPolynomial (Fin n) (ZMod 2)) (MvPolynomial.X i)).trans
      (max_le (by simp) (MvPolynomial.totalDegree_X i).le)
  exact (sum_le_sum hterm).trans (by simpa using hS)

private theorem sum_mul_indicator_eq_sum_powerset {n : ℕ} (h : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin n)) :
    (∑ x : Fin n → ZMod 2, h x * ∏ i ∈ Sᶜ, (1 + x i)) =
      ∑ T ∈ S.powerset, h fun i => if i ∈ T then 1 else 0 := by
  have hgval : ∀ x : Fin n → ZMod 2,
      (∏ i ∈ Sᶜ, (1 + x i)) = if (∀ i, x i = 1 → i ∈ S) then 1 else 0 := fun x => by
    by_cases hx : ∀ i, x i = 1 → i ∈ S
    · rw [ite_eq_left hx]
      refine prod_eq_one fun i hi => ?_
      rcases ZMod.eq_zero_or_one (x i) with h0 | h0
      · simp [h0]
      · exact absurd (hx i h0) (mem_compl.1 hi)
    · rw [ite_eq_right hx]; push Not at hx
      obtain ⟨i, hxi, hiS⟩ := hx
      exact prod_eq_zero (mem_compl.2 hiS) (by rw [hxi]; exact CharTwo.add_self_eq_zero 1)
  simp only [hgval, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine (sum_nbij (fun T => fun i => if i ∈ T then (1 : ZMod 2) else 0) ?_ ?_ ?_
    fun _ _ => rfl).symm
  · intro T hT
    simp only [mem_filter, mem_univ, true_and]
    intro i hi; by_cases hiT : i ∈ T
    · exact mem_powerset.1 hT hiT
    · simp [hiT] at hi
  · intro T₁ _ T₂ _ hEq
    ext i; have hi := congrFun hEq i
    by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2] at hi ⊢
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    refine ⟨univ.filter fun i => x i = 1, mem_powerset.2 fun i hi => hx i (mem_filter.1 hi).2,
      indicator_filter_eq_one x⟩

private theorem dual_reedMuller_zmod2 {n d : ℕ} (hdn : d < n)
    {h : (Fin n → ZMod 2) → ZMod 2}
    (horth : ∀ g ∈ Code.reedMuller (ZMod 2) n d, ∑ x : Fin n → ZMod 2, h x * g x = 0) :
    h ∈ Code.reedMuller (ZMod 2) n (n - d - 1) := by
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro S hS
  have hSc : #Sᶜ ≤ d := by rw [card_compl, Fintype.card_fin]; omega
  rw [← sum_mul_indicator_eq_sum_powerset]
  exact horth _ (indicator_powerset_mem_reedMuller S hSc)

private theorem minDist_reedMuller_zmod2 {n d : ℕ} (hdn : d ≤ n) :
    Code.minDist (Code.reedMuller (ZMod 2) n d : Set ((Fin n → ZMod 2) → ZMod 2)) =
      ((2 ^ (n - d) : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ((Code.le_minDist_iff_hammingNorm _).2 fun f hf hf0 =>
    Nat.cast_le.2 (pow_sub_le_hammingNorm_reedMuller hf hf0))
  obtain ⟨hdeg, hnorm⟩ := hammingNorm_prod_X hdn
  let f : (Fin n → ZMod 2) → ZMod 2 :=
    fun x => MvPolynomial.eval x (∏ i : Fin d, MvPolynomial.X (Fin.castLE hdn i))
  have hf0 : f ≠ 0 := hammingNorm_pos_iff.1 (hnorm ▸ pow_pos (by norm_num) _)
  calc Code.minDist (Code.reedMuller (ZMod 2) n d : Set _)
      ≤ hammingDist f 0 := Code.minDist_le_hammingDist (Code.eval_mem_reedMuller hdeg)
        (Submodule.zero_mem _) hf0
    _ = ((2 ^ (n - d) : ℕ) : ℕ∞) := by rw [hammingDist_zero_right, hnorm]

private theorem linearForm_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α]
    (φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) (y : α → ZMod 2) :
    φ y = ∑ x : α, φ (Pi.single x 1) * y x := by
  have hy : y = ∑ x : α, y x • Pi.single x (1 : ZMod 2) := by
    ext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem kwise_surjective_reedMuller_zmod2 {n d : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : #S < 2 ^ (d + 1)) :
    Surjective (fun (g : Code.reedMuller (ZMod 2) n d) (x : S) => g.val x.val) := by
  by_cases hdlt : d < n
  · let res : Code.reedMuller (ZMod 2) n d →ₗ[ZMod 2] (S → ZMod 2) :=
      { toFun := fun g x => g.val x.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change Surjective res
    by_contra hnsurj
    have hneTop : LinearMap.range res ≠ ⊤ := fun htop => hnsurj (LinearMap.range_eq_top.1 htop)
    obtain ⟨φ, hφ0, hφker⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range res) (lt_top_iff_ne_top.2 hneTop)
    let h : (Fin n → ZMod 2) → ZMod 2 := fun x => if hx : x ∈ S then φ (Pi.single ⟨x, hx⟩ 1) else 0
    have hh0 : h ≠ 0 := fun hh0 => hφ0 <| LinearMap.ext fun y => by
      rw [linearForm_eq_sum_single φ y, LinearMap.zero_apply]
      refine sum_eq_zero fun x _ => ?_
      have hx := congrFun hh0 x.val
      simp only [h, x.property, ↓reduceDIte, Pi.zero_apply] at hx
      rw [hx, zero_mul]
    have horth : ∀ g ∈ Code.reedMuller (ZMod 2) n d, ∑ x : Fin n → ZMod 2, h x * g x = 0 := by
      intro g hg
      have hmem : res ⟨g, hg⟩ ∈ LinearMap.ker φ := hφker ⟨⟨g, hg⟩, rfl⟩
      rw [LinearMap.mem_ker, linearForm_eq_sum_single] at hmem
      have hsum : (∑ x : Fin n → ZMod 2, h x * g x) = ∑ x : S, φ (Pi.single x 1) * g x.val := by
        rw [← sum_subset (subset_univ S) (fun x _ hxS => by simp [h, hxS]), ← Finset.sum_attach S]
        exact sum_congr rfl fun x _ => by simp [h, x.property]
      rw [hsum]; exact hmem
    have hdist := pow_sub_le_hammingNorm_reedMuller (dual_reedMuller_zmod2 hdlt horth) hh0
    have hsupp : hammingNorm h ≤ #S := card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and, h] at hx
      by_contra hxS; simp [hxS] at hx
    rw [show n - (n - d - 1) = d + 1 by omega] at hdist
    omega
  · intro y
    refine ⟨⟨fun x => if hx : x ∈ S then y ⟨x, hx⟩ else 0, mem_reedMuller_of_ge (by omega) _⟩, ?_⟩
    ext x; simp [x.property]

open scoped Classical in
private theorem kwise_uniform_reedMuller_zmod2 {n d : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : #S < 2 ^ (d + 1)) (y : S → ZMod 2) :
    #{g : Code.reedMuller (ZMod 2) n d | (fun x : S => g.val x.val) = y} * 2 ^ #S =
      Fintype.card (Code.reedMuller (ZMod 2) n d) := by
  have hsurj := kwise_surjective_reedMuller_zmod2 S hS
  let res : Code.reedMuller (ZMod 2) n d → S → ZMod 2 := fun g x => g.val x.val
  let F : (S → ZMod 2) → Finset (Code.reedMuller (ZMod 2) n d) := fun y' =>
    univ.filter fun g => res g = y'
  have hcard_eq : ∀ y' : S → ZMod 2, #(F y') = #(F y) := fun y' => by
    obtain ⟨g₀, hg₀⟩ := hsurj (y - y')
    refine Finset.card_bij (fun g _ => g + g₀) (fun g hg => ?_)
      (fun _ _ _ _ h => add_right_cancel h)
      fun g hg => ⟨g - g₀, ?_, sub_add_cancel g g₀⟩
    · simp only [F, mem_filter, mem_univ, true_and] at hg ⊢
      ext x
      have h1 := congrFun hg x
      have h2 := congrFun hg₀ x
      dsimp only [res] at h1 h2 ⊢
      rw [Submodule.coe_add, Pi.add_apply, h1, h2, Pi.sub_apply, add_sub_cancel]
    · simp only [F, mem_filter, mem_univ, true_and] at hg ⊢
      ext x
      have h1 := congrFun hg x
      have h2 := congrFun hg₀ x
      dsimp only [res] at h1 h2 ⊢
      rw [Submodule.coe_sub, Pi.sub_apply, h1, h2, Pi.sub_apply, sub_sub_cancel]
  have hsum : Fintype.card (Code.reedMuller (ZMod 2) n d) =
      ∑ y' : S → ZMod 2, #(F y') := by
    simpa [F, card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := res) (s := univ) (t := univ)
        fun _ _ => mem_univ _)
  rw [hsum]
  simp_rw [hcard_eq]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card, smul_eq_mul, mul_comm]

open scoped Classical in
/-- **Exact minimum distance `2 ^ (n - d)`, `(2 ^ (d + 1) - 1)`-wise coordinate surjectivity, and
`(2 ^ (d + 1) - 1)`-wise uniformity** (`d ≤ n`) [Reed1954] [Muller1954]. -/
theorem minDist_and_kwise_reedMuller_zmod2 {n d : ℕ} (hdn : d ≤ n) :
    Code.minDist (Code.reedMuller (ZMod 2) n d : Set ((Fin n → ZMod 2) → ZMod 2)) =
      ((2 ^ (n - d) : ℕ) : ℕ∞) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      Surjective (fun (g : Code.reedMuller (ZMod 2) n d) (x : S) => g.val x.val)) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      ∀ y : S → ZMod 2,
        #{g : Code.reedMuller (ZMod 2) n d | (fun x : S => g.val x.val) = y} * 2 ^ #S =
          Fintype.card (Code.reedMuller (ZMod 2) n d)) :=
  ⟨minDist_reedMuller_zmod2 hdn, kwise_surjective_reedMuller_zmod2,
    kwise_uniform_reedMuller_zmod2⟩

private theorem flatSum_eq_zero_of_mem_reedMuller {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : f ∈ Code.reedMuller (ZMod 2) n d) (x₀ : Fin n → ZMod 2) (v : FlatFrame n (d + 1)) :
    flatSum f x₀ v.val = 0 := by
  let A : (Fin (d + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun c => ∑ j : Fin (d + 1), c j • v.val j
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← smul_sum] }
  have hmob := (mem_reedMuller_zmod2_iff_subsetMobius.1
    (comp_affine_mem_reedMuller hf x₀ A)) univ (by simp)
  rw [powerset_univ] at hmob
  have heq : flatSum f x₀ v.val = ∑ T : Finset (Fin (d + 1)),
      f (x₀ + A (fun i => if i ∈ T then 1 else 0)) := by
    refine sum_nbij (fun c : Fin (d + 1) → ZMod 2 => univ.filter fun i => c i = 1)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => support_zmod2_injective h)
      (fun T _ => ⟨fun i => if i ∈ T then 1 else 0, mem_univ _, by
        ext i; by_cases hi : i ∈ T <;> simp [hi]⟩) fun c _ => ?_
    change f (x₀ + A c) = f (x₀ + A (fun j =>
      if j ∈ univ.filter (fun k => c k = 1) then (1 : ZMod 2) else 0))
    rw [indicator_filter_eq_one c]
  rw [heq]; exact hmob

private theorem isFlatFrame_single_equiv {n k : ℕ} {S₀ : Finset (Fin n)} (e : Fin k ≃ S₀) :
    IsFlatFrame (fun j : Fin k => Pi.single (e j).val (1 : ZMod 2)) := by
  intro c hc
  ext j
  have hj := congrFun hc (e j).val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hj
  rw [sum_eq_single j] at hj
  · simpa only [↓reduceIte, mul_one, Pi.zero_apply] using hj
  · intro l _ hlj
    have hne : (e j).val ≠ (e l).val := fun h => hlj (e.injective (Subtype.ext h.symm))
    simp [hne]
  · simp

private theorem sum_powerset_split_subset {n : ℕ} {S S₀ : Finset (Fin n)} (hS₀sub : S₀ ⊆ S)
    (F : Finset (Fin n) → ZMod 2) :
    (∑ T ∈ S.powerset, F T) = ∑ R ∈ (S \ S₀).powerset, ∑ U ∈ S₀.powerset, F (R ∪ U) := by
  have hpow : S.powerset = ((S \ S₀).powerset ×ˢ S₀.powerset).image fun p => p.1 ∪ p.2 := by
    ext T; simp only [mem_powerset, mem_image, mem_product]
    exact ⟨fun hTS => ⟨(T \ S₀, T ∩ S₀), ⟨sdiff_subset_sdiff hTS subset_rfl, inter_subset_right⟩,
      sdiff_union_inter T S₀⟩, fun ⟨⟨_, _⟩, ⟨hR, hU⟩, hEq⟩ =>
        hEq ▸ union_subset (hR.trans sdiff_subset) (hU.trans hS₀sub)⟩
  rw [hpow, sum_image, sum_product]
  rintro ⟨R₁, U₁⟩ h1 ⟨R₂, U₂⟩ h2 hEq
  simp only [mem_coe, mem_product, mem_powerset] at h1 h2
  have hd1 : Disjoint R₁ S₀ := disjoint_of_subset_left h1.1 sdiff_disjoint
  have hd2 : Disjoint R₂ S₀ := disjoint_of_subset_left h2.1 sdiff_disjoint
  ext1
  · calc R₁ = (R₁ ∪ U₁) \ S₀ := by
          rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 h1.2, union_empty, hd1.sdiff_eq_left]
      _ = (R₂ ∪ U₂) \ S₀ := congrArg (· \ S₀) hEq
      _ = R₂ := by
          rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 h2.2, union_empty, hd2.sdiff_eq_left]
  · calc U₁ = (R₁ ∪ U₁) ∩ S₀ := by
          rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hd1,
            empty_union, inter_eq_left.2 h1.2]
      _ = (R₂ ∪ U₂) ∩ S₀ := congrArg (· ∩ S₀) hEq
      _ = U₂ := by
          rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hd2,
            empty_union, inter_eq_left.2 h2.2]

private theorem sum_powerset_eq_flatSum {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    {R S₀ : Finset (Fin n)} (hdisj : Disjoint R S₀) (e : Fin k ≃ S₀) :
    (∑ U ∈ S₀.powerset, f fun i => if i ∈ R ∪ U then 1 else 0) =
      flatSum f (fun i => if i ∈ R then 1 else 0) (fun j => Pi.single (e j).val 1) := by
  refine sum_nbij (fun U => fun j : Fin k => if (e j).val ∈ U then 1 else 0)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro U₁ hU₁ U₂ hU₂ hEq
    ext i
    by_cases hi : i ∈ S₀
    · have hj := congrFun hEq (e.symm ⟨i, hi⟩)
      simp only [Equiv.apply_symm_apply] at hj
      by_cases h1 : i ∈ U₁ <;> by_cases h2 : i ∈ U₂ <;> simp [h1, h2] at hj ⊢
    · exact ⟨fun h => absurd (mem_powerset.1 hU₁ h) hi, fun h => absurd (mem_powerset.1 hU₂ h) hi⟩
  · intro c _
    refine ⟨(univ.filter fun j : Fin k => c j = 1).image fun j => (e j).val,
      mem_powerset.2 fun _ hi => by
        rcases mem_image.1 hi with ⟨j, _, rfl⟩; exact (e j).property, ?_⟩
    ext j
    rcases ZMod.eq_zero_or_one (c j) with h1 | h1
    · rw [h1, ite_eq_right_iff]
      intro hmem; rcases mem_image.1 hmem with ⟨l, hl, hlj⟩
      obtain rfl : l = j := e.injective (Subtype.ext hlj)
      exact absurd (h1.symm.trans (mem_filter.1 hl).2) zero_ne_one
    · rw [h1, ite_eq_left_iff]
      exact fun hnot => absurd (mem_image.2 ⟨j, by simp [h1], rfl⟩) hnot
  · intro U hU
    congr 1; ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mem_union]
    by_cases hiS₀ : i ∈ S₀
    · have hiR : i ∉ R := fun h => disjoint_left.1 hdisj h hiS₀
      simp only [hiR, ↓reduceIte, zero_add, false_or]
      rw [sum_eq_single (e.symm ⟨i, hiS₀⟩)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
      · intro l _ hl
        have hne : i ≠ (e l).val := fun h => hl (e.symm_apply_eq.2 (Subtype.ext h)).symm
        simp [hne]
      · simp
    · have hiU : i ∉ U := fun h => hiS₀ (mem_powerset.1 hU h)
      have hsum0 : (∑ j : Fin k, (if (e j).val ∈ U then (1 : ZMod 2) else 0) *
          if i = (e j).val then 1 else 0) = 0 := sum_eq_zero fun j _ => by
        have hne : i ≠ (e j).val := fun h => hiS₀ (h ▸ (e j).property)
        simp [hne]
      rw [hsum0, add_zero]; simp [hiU]

/-- **AKKLR `(d + 1)`-flat exact characterization** [AlonKaufmanKrivelevichLitsynRon2005]. -/
theorem mem_reedMuller_zmod2_iff_forall_flatSum {n d : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      ∀ (x₀ : Fin n → ZMod 2) (v : FlatFrame n (d + 1)), flatSum f x₀ v.val = 0 := by
  refine ⟨flatSum_eq_zero_of_mem_reedMuller, fun hall => ?_⟩
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro S hS
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hS)
  have hS₀equiv : Fin (d + 1) ≃ S₀ := (Fintype.equivFinOfCardEq (by simpa using hS₀card)).symm
  rw [sum_powerset_split_subset hS₀sub]
  refine sum_eq_zero fun R hR => ?_
  have hdisj : Disjoint R S₀ := disjoint_of_subset_left (mem_powerset.1 hR) sdiff_disjoint
  rw [sum_powerset_eq_flatSum f hdisj hS₀equiv]
  exact hall _ ⟨_, isFlatFrame_single_equiv hS₀equiv⟩

/-! ### Stage 2: Relative distance, linear frames, ANF sewing, and Parseval bound -/

private theorem relDistRM_le_hammingDist {n d : ℕ} {f P : (Fin n → ZMod 2) → ZMod 2}
    (hP : P ∈ Code.reedMuller (ZMod 2) n d) :
    relDistRM n d f ≤ (hammingDist f P : ℝ) / 2 ^ n := by
  classical
  unfold relDistRM
  gcongr
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨g, _, rfl⟩
  exact Nat.cast_nonneg _

private theorem exists_closest_reedMuller {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ P ∈ Code.reedMuller (ZMod 2) n d, relDistRM n d f = (hammingDist f P : ℝ) / 2 ^ n := by
  classical
  let S : Set ℕ := (fun g => hammingDist f g) '' (Code.reedMuller (ZMod 2) n d : Set _)
  obtain ⟨P, hP, hdist⟩ :=
    Nat.sInf_mem (⟨hammingDist f 0, 0, Submodule.zero_mem _, rfl⟩ : S.Nonempty)
  refine ⟨P, hP, ?_⟩
  unfold relDistRM
  congr 1
  refine IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hle : hammingDist f P ≤ hammingDist f g := by
    change (fun g => hammingDist f g) P ≤ _
    rw [hdist]
    exact Nat.sInf_le ⟨g, hg, rfl⟩
  exact Nat.cast_le.2 hle

private theorem relDistRM_nonneg {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    0 ≤ relDistRM n d f := by
  classical
  unfold relDistRM
  refine div_nonneg (Real.sInf_nonneg ?_) (by positivity)
  rintro _ ⟨g, _, rfl⟩
  exact Nat.cast_nonneg _

private theorem relDistRM_eq_zero_iff {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    relDistRM n d f = 0 ↔ f ∈ Code.reedMuller (ZMod 2) n d := by
  constructor
  · intro h0
    obtain ⟨P, hP, hdist⟩ := exists_closest_reedMuller (n := n) (d := d) f
    rw [h0] at hdist
    have hnum : (hammingDist f P : ℝ) = 0 :=
      (div_eq_zero_iff.1 hdist.symm).resolve_right (by positivity)
    rw [hammingDist_eq_zero.1 (Nat.cast_eq_zero.1 hnum)]
    exact hP
  · intro hf
    have hle := relDistRM_le_hammingDist (f := f) hf
    rw [hammingDist_self, Nat.cast_zero, zero_div] at hle
    exact le_antisymm hle (relDistRM_nonneg f)

private theorem isFlatFrame_snoc {n m : ℕ} {a : Fin m → Fin n → ZMod 2}
    (ha : IsFlatFrame a) {u : Fin n → ZMod 2}
    (hu : ∀ c : Fin m → ZMod 2, (∑ j : Fin m, c j • a j) ≠ u) :
    IsFlatFrame (Fin.snoc (α := fun _ => Fin n → ZMod 2) a u) := by
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hclast : c (Fin.last m) = 0 := by
    rcases ZMod.eq_zero_or_one (c (Fin.last m)) with h0 | h1
    · exact h0
    · rw [h1, one_smul] at hc
      exact absurd (zmod2_vec_eq_of_add_eq_zero hc) (hu _)
  rw [hclast, zero_smul, add_zero] at hc
  have hcinit := ha _ hc
  ext j
  exact Fin.lastCases hclast (fun i => congrFun hcinit i) j

private theorem exists_flatFrame_of_card_ge_pow {n k : ℕ} {S : Finset (Fin n → ZMod 2)}
    (h0 : (0 : Fin n → ZMod 2) ∉ S) (hcard : 2 ^ k ≤ #S) :
    ∃ a : Fin (k + 1) → Fin n → ZMod 2, (∀ j, a j ∈ S) ∧ IsFlatFrame a := by
  have haux : ∀ m : ℕ, m ≤ k + 1 →
      ∃ a : Fin m → Fin n → ZMod 2, (∀ j, a j ∈ S) ∧ IsFlatFrame a := fun m hm => by
    induction m with
    | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun _ _ => funext fun j => j.elim0⟩
    | succ m ih =>
      obtain ⟨a, haS, ha⟩ := ih (by omega)
      let img : Finset (Fin n → ZMod 2) :=
        (univ : Finset (Fin m → ZMod 2)).image fun c => ∑ j : Fin m, c j • a j
      have h0img : (0 : Fin n → ZMod 2) ∈ img := mem_image.2 ⟨0, mem_univ _, by simp⟩
      have himgCard : #img ≤ 2 ^ m :=
        card_image_le.trans (by rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card])
      have hsub : S ∩ img ⊆ img.erase 0 := fun x hx =>
        mem_erase.2 ⟨fun h => h0 (h ▸ (mem_inter.1 hx).1), (mem_inter.1 hx).2⟩
      have hinter : #(S ∩ img) < #S := by
        have h1 := card_erase_of_mem h0img
        have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : m ≤ k)
        have h3 := Nat.one_le_pow m 2 (by norm_num)
        have h4 := card_le_card hsub
        omega
      have hsdiff : (S \ img).Nonempty := by
        rw [← ne_empty_iff_nonempty]
        intro hemp
        rw [inter_eq_left.2 (sdiff_eq_empty_iff_subset.1 hemp)] at hinter
        exact lt_irrefl _ hinter
      obtain ⟨u, hu⟩ := hsdiff
      rw [mem_sdiff] at hu
      refine ⟨Fin.snoc (α := fun _ => Fin n → ZMod 2) a u,
        fun j => Fin.lastCases (by simpa only [Fin.snoc_last] using hu.1)
          (fun i => by simpa only [Fin.snoc_castSucc] using haS i) j,
        isFlatFrame_snoc ha fun c hc => hu.2 (mem_image.2 ⟨c, mem_univ _, hc⟩)⟩
  exact haux (k + 1) le_rfl

private theorem exists_extend_flatFrame_add {n r : ℕ} {a : Fin r → Fin n → ZMod 2}
    (ha : IsFlatFrame a) : ∀ t : ℕ, r + t ≤ n →
      ∃ b : Fin (r + t) → Fin n → ZMod 2,
        IsFlatFrame b ∧ ∀ j : Fin r, b (Fin.castLE (Nat.le_add_right r t) j) = a j
  | 0, _ => ⟨a, ha, fun _ => rfl⟩
  | t + 1, ht => by
    obtain ⟨b, hb, hba⟩ := exists_extend_flatFrame_add ha t (by omega)
    let img : Finset (Fin n → ZMod 2) :=
      (univ : Finset (Fin (r + t) → ZMod 2)).image fun c => ∑ j : Fin (r + t), c j • b j
    have himgCard : #img < #(univ : Finset (Fin n → ZMod 2)) := by
      have h1 : #img ≤ 2 ^ (r + t) :=
        card_image_le.trans (by rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card])
      have h2 : #(univ : Finset (Fin n → ZMod 2)) = 2 ^ n := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have h3 : 2 ^ (r + t) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hsdiff : ((univ : Finset (Fin n → ZMod 2)) \ img).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have := card_le_card (sdiff_eq_empty_iff_subset.1 hemp)
      omega
    obtain ⟨u, hu⟩ := hsdiff
    rw [mem_sdiff] at hu
    refine ⟨Fin.snoc (α := fun _ => Fin n → ZMod 2) b u,
      isFlatFrame_snoc hb fun c hc => hu.2 (mem_image.2 ⟨c, mem_univ _, hc⟩), fun j => ?_⟩
    change Fin.snoc (α := fun _ => Fin n → ZMod 2) b u
      (Fin.castSucc (Fin.castLE (Nat.le_add_right r t) j)) = a j
    rw [Fin.snoc_castSucc, hba j]

private theorem exists_extend_flatFrame {n r : ℕ} (hrn : r ≤ n)
    {a : Fin r → Fin n → ZMod 2} (ha : IsFlatFrame a) :
    ∃ b : Fin n → Fin n → ZMod 2, IsFlatFrame b ∧ ∀ j : Fin r, b (Fin.castLE hrn j) = a j := by
  obtain ⟨b, hb, hba⟩ := exists_extend_flatFrame_add ha (n - r) (by omega)
  let eqv : Fin n ≃ Fin (r + (n - r)) := finCongr (by omega)
  refine ⟨fun k => b (eqv k), fun c hc => ?_, fun j => ?_⟩
  · have hc' : (∑ k : Fin (r + (n - r)), c (eqv.symm k) • b k) = 0 := by
      rw [← hc]
      exact (Fintype.sum_equiv eqv _ _ fun k => by rw [Equiv.symm_apply_apply]).symm
    have h0 := hb _ hc'
    ext k
    simpa only [Equiv.symm_apply_apply, Pi.zero_apply] using congrFun h0 (eqv k)
  · have hidx : eqv (Fin.castLE hrn j) = Fin.castLE (Nat.le_add_right r (n - r)) j := by
      ext; simp [eqv]
    dsimp only; rw [hidx]; exact hba j

private theorem exists_linearEquiv_dot_eq {n r : ℕ} (hrn : r ≤ n)
    {a : Fin r → Fin n → ZMod 2} (ha : IsFlatFrame a) :
    ∃ E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2),
      ∀ (j : Fin r) (x : Fin n → ZMod 2), (E x) (Fin.castLE hrn j) = ∑ i, a j i * x i := by
  obtain ⟨b, hb, hba⟩ := exists_extend_flatFrame hrn ha
  let linComb : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun c => ∑ k : Fin n, c k • b k
  have hlinInj : Injective linComb := fun c₁ c₂ hEq => by
    have hzero : linComb (c₁ + c₂) = 0 := by
      change (∑ k : Fin n, (c₁ k + c₂ k) • b k) = 0
      simp only [add_smul, sum_add_distrib]
      change linComb c₁ + linComb c₂ = 0
      rw [hEq, zmod2_vec_add_self]
    exact zmod2_vec_eq_of_add_eq_zero (hb (c₁ + c₂) hzero)
  have hlinSurj : Surjective linComb := Finite.injective_iff_surjective.1 hlinInj
  let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x k => ∑ i : Fin n, b k i * x i
      map_add' := fun _ _ => by ext k; simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun _ _ => by
        ext k
        sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hMinj : Injective M := (injective_iff_map_eq_zero M).2 fun x hx => funext fun i₀ => by
    obtain ⟨c, hc⟩ := hlinSurj (Pi.single i₀ (1 : ZMod 2))
    calc x i₀ = ∑ i : Fin n, (Pi.single i₀ (1 : ZMod 2) : Fin n → ZMod 2) i * x i := by
          rw [sum_eq_single i₀ (fun _ _ hb => by simp [hb]) (by simp)]; simp
      _ = ∑ i : Fin n, (linComb c) i * x i := by rw [hc]
      _ = ∑ k : Fin n, c k * (M x k) := by
          sum_ring [linComb, M, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
      _ = 0 := by simp [hx]
  refine ⟨LinearEquiv.ofBijective M (Finite.injective_iff_bijective.1 hMinj), fun j x => ?_⟩
  change ∑ i : Fin n, b (Fin.castLE hrn j) i * x i = ∑ i : Fin n, a j i * x i
  rw [hba j]

private theorem isFlatFrame_pair_of_ne {n : ℕ} {a₁ a₂ : Fin n → ZMod 2}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hne : a₁ ≠ a₂) : IsFlatFrame ![a₁, a₂] := by
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have h0 : c 0 = 0 ∧ c 1 = 0 := by
    rcases ZMod.eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases ZMod.eq_zero_or_one (c 1) with h1 | h1
    · exact ⟨h0, h1⟩
    · rw [h0, h1, zero_smul, one_smul, zero_add] at hc; exact absurd hc ha₂
    · rw [h0, h1, one_smul, zero_smul, add_zero] at hc; exact absurd hc ha₁
    · rw [h0, h1, one_smul, one_smul] at hc; exact absurd (zmod2_vec_eq_of_add_eq_zero hc) hne
  ext j; fin_cases j <;> [exact h0.1; exact h0.2]

private theorem eq_on_affine_of_hammingNorm_lt {n m d : ℕ}
    {P Q : (Fin n → ZMod 2) → ZMod 2}
    (hP : P ∈ Code.reedMuller (ZMod 2) n d) (hQ : Q ∈ Code.reedMuller (ZMod 2) n d)
    (emb : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (x₀ : Fin n → ZMod 2) (A : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (hemb_eq : ∀ y, emb y = x₀ + A y)
    (hnorm : hammingNorm (fun y => (P + Q) (emb y)) < 2 ^ (m - d)) :
    ∀ y : Fin m → ZMod 2, P (emb y) = Q (emb y) := by
  let D : (Fin m → ZMod 2) → ZMod 2 := fun y => (P + Q) (emb y)
  have hDmem : D ∈ Code.reedMuller (ZMod 2) m d := by
    convert comp_affine_mem_reedMuller (Submodule.add_mem _ hP hQ) x₀ A using 1
    ext y; change (P + Q) (emb y) = (P + Q) (x₀ + A y); rw [hemb_eq y]
  have hD0 : D = 0 := by
    by_contra hne
    exact absurd (pow_sub_le_hammingNorm_reedMuller hDmem hne) (not_le.2 hnorm)
  exact fun y => CharTwo.add_eq_zero.mp (congrFun hD0 y)

private theorem eq_on_hyperplane_of_card_lt {n d : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ZMod 2} (ha : a ≠ 0) (b : ZMod 2)
    {P Q : (Fin n → ZMod 2) → ZMod 2}
    (hP : P ∈ Code.reedMuller (ZMod 2) n d) (hQ : Q ∈ Code.reedMuller (ZMod 2) n d)
    (hcard : #{x : Fin n → ZMod 2 | (∑ i, a i * x i) = b ∧ P x ≠ Q x} < 2 ^ (n - 1 - d)) :
    ∀ x : Fin n → ZMod 2, (∑ i, a i * x i) = b → P x = Q x := by
  have ha1 : IsFlatFrame (fun _ : Fin 1 => a) := fun c hc => by
    rw [Fin.sum_univ_one] at hc
    ext j; fin_cases j
    rcases ZMod.eq_zero_or_one (c 0) with h0 | h0
    · exact h0
    · rw [h0, one_smul] at hc; exact absurd hc ha
  obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq hn ha1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let emb : (Fin m → ZMod 2) → (Fin (m + 1) → ZMod 2) := fun y => E.symm (Fin.cons b y)
  have hemb_dot (y : Fin m → ZMod 2) : (∑ i, a i * emb y i) = b := by
    have h0 := hE 0 (emb y)
    simp only [emb, LinearEquiv.apply_symm_apply] at h0
    rw [show Fin.castLE hn (0 : Fin 1) = (0 : Fin (m + 1)) from Fin.ext rfl, Fin.cons_zero] at h0
    exact h0.symm
  have hemb_inj : Injective emb := fun _ _ h => by
    simpa using congrArg Fin.tail (E.symm.injective h)
  have hemb_eq (y : Fin m → ZMod 2) :
      emb y = E.symm (Fin.cons b 0) + (E.symm.toLinearMap.comp (consZeroLin m)) y := by
    change E.symm (Fin.cons b y) = E.symm (Fin.cons b 0) + E.symm (Fin.cons (0 : ZMod 2) y)
    rw [← map_add]; congr 1; ext i; refine Fin.cases (by simp) (fun _ => by simp) i
  have hDnorm : hammingNorm (fun y => (P + Q) (emb y)) < 2 ^ (m - d) := by
    have hle : hammingNorm (fun y => (P + Q) (emb y)) ≤
        #{x : Fin (m + 1) → ZMod 2 | (∑ i, a i * x i) = b ∧ P x ≠ Q x} :=
      card_le_card_of_injOn emb (fun y hy => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Pi.add_apply] at hy ⊢
        exact ⟨hemb_dot y, fun hEq => hy (by rw [hEq, CharTwo.add_self_eq_zero])⟩)
          fun _ _ _ _ h => hemb_inj h
    rw [show m + 1 - 1 - d = m - d by omega] at hcard
    exact hle.trans_lt hcard
  have hEq_emb := eq_on_affine_of_hammingNorm_lt hP hQ emb _ _ hemb_eq hDnorm
  intro x hx
  have hE0 : (E x) 0 = b := by
    have h0 := hE 0 x
    rw [show Fin.castLE hn (0 : Fin 1) = (0 : Fin (m + 1)) from Fin.ext rfl] at h0
    rw [h0, hx]
  have hxemb : emb (Fin.tail (E x)) = x := by
    simp only [emb, ← hE0, Fin.cons_self_tail, LinearEquiv.symm_apply_apply]
  simpa only [hxemb] using hEq_emb (Fin.tail (E x))

private theorem eq_on_inter_hyperplanes_of_card_lt {n d : ℕ} (hn : 2 ≤ n)
    {a₁ a₂ : Fin n → ZMod 2} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hne : a₁ ≠ a₂) (b : ZMod 2)
    {P Q : (Fin n → ZMod 2) → ZMod 2}
    (hP : P ∈ Code.reedMuller (ZMod 2) n d) (hQ : Q ∈ Code.reedMuller (ZMod 2) n d)
    (hcard : #{x : Fin n → ZMod 2 | (∑ i, a₁ i * x i) = b ∧ (∑ i, a₂ i * x i) = b ∧ P x ≠ Q x} <
      2 ^ (n - 2 - d)) :
    ∀ x : Fin n → ZMod 2, (∑ i, a₁ i * x i) = b → (∑ i, a₂ i * x i) = b → P x = Q x := by
  obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq hn (isFlatFrame_pair_of_ne ha₁ ha₂ hne)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let emb : (Fin m → ZMod 2) → (Fin (m + 2) → ZMod 2) :=
    fun y => E.symm (Fin.cons b (Fin.cons b y))
  have hemb_dot₁ (y : Fin m → ZMod 2) : (∑ i, a₁ i * emb y i) = b := by
    have h0 := hE 0 (emb y)
    simp only [emb, LinearEquiv.apply_symm_apply, Matrix.cons_val_zero] at h0
    rw [show Fin.castLE hn (0 : Fin 2) = (0 : Fin (m + 2)) from Fin.ext rfl] at h0
    exact h0.symm
  have hemb_dot₂ (y : Fin m → ZMod 2) : (∑ i, a₂ i * emb y i) = b := by
    have h1 := hE 1 (emb y)
    simp only [emb, LinearEquiv.apply_symm_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1
    rw [show Fin.castLE hn (1 : Fin 2) = (1 : Fin (m + 2)) from Fin.ext rfl] at h1
    exact h1.symm
  have hemb_inj : Injective emb := fun y₁ y₂ h => by
    have h2 : (Fin.cons b y₁ : Fin (m + 1) → ZMod 2) = Fin.cons b y₂ := by
      simpa using congrArg Fin.tail (E.symm.injective h)
    simpa using congrArg Fin.tail h2
  let A := E.symm.toLinearMap.comp ((consZeroLin (m + 1)).comp (consZeroLin m))
  have hemb_eq (y : Fin m → ZMod 2) : emb y = E.symm (Fin.cons b (Fin.cons b 0)) + A y := by
    change E.symm (Fin.cons b (Fin.cons b y)) =
      E.symm (Fin.cons b (Fin.cons b 0)) + E.symm (Fin.cons (0 : ZMod 2) (Fin.cons (0 : ZMod 2) y))
    rw [← map_add]; congr 1; ext i
    refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun _ => by simp) j) i
  have hDnorm : hammingNorm (fun y => (P + Q) (emb y)) < 2 ^ (m - d) := by
    have hle : hammingNorm (fun y => (P + Q) (emb y)) ≤
        #{x : Fin (m + 2) → ZMod 2 | (∑ i, a₁ i * x i) = b ∧ (∑ i, a₂ i * x i) = b ∧ P x ≠ Q x} :=
      card_le_card_of_injOn emb (fun y hy => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Pi.add_apply] at hy ⊢
        exact ⟨hemb_dot₁ y, hemb_dot₂ y, fun hEq => hy (by rw [hEq, CharTwo.add_self_eq_zero])⟩)
        fun _ _ _ _ h => hemb_inj h
    rw [show m + 2 - 2 - d = m - d by omega] at hcard
    exact hle.trans_lt hcard
  have hEq_emb := eq_on_affine_of_hammingNorm_lt hP hQ emb _ A hemb_eq hDnorm
  intro x hx₁ hx₂
  have hE0 : (E x) 0 = b := by
    have h0 := hE 0 x
    rw [show Fin.castLE hn (0 : Fin 2) = (0 : Fin (m + 2)) from Fin.ext rfl,
      Matrix.cons_val_zero] at h0
    rw [h0, hx₁]
  have hE1 : (E x) 1 = b := by
    have h1 := hE 1 x
    rw [show Fin.castLE hn (1 : Fin 2) = (1 : Fin (m + 2)) from Fin.ext rfl,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    rw [h1, hx₂]
  have hxemb : emb (Fin.tail (Fin.tail (E x))) = x := by
    have htail : Fin.cons b (Fin.cons b (Fin.tail (Fin.tail (E x)))) = E x := by
      ext i; exact Fin.cases hE0.symm (fun j => Fin.cases hE1.symm (fun _ => rfl) j) i
    simp only [emb, htail, LinearEquiv.symm_apply_apply]
  simpa only [hxemb] using hEq_emb (Fin.tail (Fin.tail (E x)))

private theorem anf_eval_eq_sum {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    f x = ∑ S : Finset (Fin n),
      (∑ T ∈ S.powerset, f fun i => if i ∈ T then 1 else 0) *
        if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  have h := congrFun (BitString.eq_sum_subsetMobius_smul_monomial (fun b => f (vecOfBool b)))
    (vecToBool x)
  rw [vecOfBool_vecToBool] at h
  rw [h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subsetMobius_zmod2,
    BitString.monomial_apply]
  refine sum_congr rfl fun S _ => congrArg₂ (· * ·)
    (sum_congr rfl fun T _ => congrArg f (funext fun i => by
      by_cases hi : i ∈ T <;> simp [vecOfBool, boolToZMod2, BitString.bitVal, hi])) ?_
  by_cases hS : ∀ i ∈ S, x i = 1
  · have hS' : ∀ i ∈ S, vecToBool x i = true := fun i hi => by
      simp [vecToBool, zmod2ToBool, hS i hi]
    rw [ite_eq_left hS', ite_eq_left hS]
  · have hS' : ¬ ∀ i ∈ S, vecToBool x i = true := fun h =>
      hS fun i hi => by simpa [vecToBool, zmod2ToBool] using h i hi
    rw [ite_eq_right hS', ite_eq_right hS]

private abbrev setInd {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ T then 1 else 0

private def anfSliceCoeff {n k : ℕ} (hkn : k ≤ n) (P : Fin k → (Fin n → ZMod 2) → ZMod 2)
    (j : Fin k) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ T ∈ S.powerset, P j (setInd (insert (Fin.castLE hkn j) T))

private theorem anfSliceCoeff_eq_add {n k : ℕ} (hkn : k ≤ n)
    (P : Fin k → (Fin n → ZMod 2) → ZMod 2) (j : Fin k) {S : Finset (Fin n)}
    (hjS : Fin.castLE hkn j ∉ S) :
    anfSliceCoeff hkn P j S =
      (∑ T ∈ S.powerset, P j (setInd T)) +
        (∑ T ∈ (insert (Fin.castLE hkn j) S).powerset, P j (setInd T)) := by
  simp only [anfSliceCoeff, sum_powerset_insert hjS, ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add]

private theorem anfSliceCoeff_compat {n k : ℕ} (hkn : k ≤ n)
    (P : Fin k → (Fin n → ZMod 2) → ZMod 2)
    (hPagree : ∀ i j : Fin k, i ≠ j → ∀ y : Fin n → ZMod 2,
      y (Fin.castLE hkn i) = 1 → y (Fin.castLE hkn j) = 1 → P i y = P j y)
    {i j : Fin k} (hij : i ≠ j) {S : Finset (Fin n)}
    (hiS : Fin.castLE hkn i ∉ S) (hjS : Fin.castLE hkn j ∉ S) :
    anfSliceCoeff hkn P i S + anfSliceCoeff hkn P i (insert (Fin.castLE hkn j) S) =
      anfSliceCoeff hkn P j S + anfSliceCoeff hkn P j (insert (Fin.castLE hkn i) S) := by
  have hL : anfSliceCoeff hkn P i S + anfSliceCoeff hkn P i (insert (Fin.castLE hkn j) S) =
      ∑ T ∈ S.powerset, P i (setInd (insert (Fin.castLE hkn i) (insert (Fin.castLE hkn j) T))) := by
    simp only [anfSliceCoeff, sum_powerset_insert hjS, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  have hR : anfSliceCoeff hkn P j S + anfSliceCoeff hkn P j (insert (Fin.castLE hkn i) S) =
      ∑ T ∈ S.powerset, P j (setInd (insert (Fin.castLE hkn j) (insert (Fin.castLE hkn i) T))) := by
    simp only [anfSliceCoeff, sum_powerset_insert hiS, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  rw [hL, hR]
  refine sum_congr rfl fun T _ => ?_
  rw [insert_comm]
  exact hPagree i j hij _ (by simp [setInd]) (by simp [setInd])

private theorem exists_castLE_notMem {n d k : ℕ} (hdk : d + 2 ≤ k) (hkn : k ≤ n)
    {S : Finset (Fin n)} (hS : #S ≤ d) : ∃ j : Fin k, Fin.castLE hkn j ∉ S := by
  by_contra hall
  push Not at hall
  have hc := card_le_card (show (univ : Finset (Fin k)).image (Fin.castLE hkn) ⊆ S from
    fun _ hx => by rcases mem_image.1 hx with ⟨j, _, rfl⟩; exact hall j)
  rw [card_image_of_injective _ (Fin.castLE_injective hkn), card_univ, Fintype.card_fin] at hc
  omega

private theorem anf_sewing_step_compat {n k : ℕ} (hkn : k ≤ n)
    (b : Fin k → Finset (Fin n) → ZMod 2) (α : Finset (Fin n) → ZMod 2)
    {S : Finset (Fin n)} {j j₀ : Fin k}
    (h1 : α (insert (Fin.castLE hkn j₀) S) +
      α (insert (Fin.castLE hkn j) (insert (Fin.castLE hkn j₀) S)) =
      b j (insert (Fin.castLE hkn j₀) S))
    (h2 : α (insert (Fin.castLE hkn j) S) +
      α (insert (Fin.castLE hkn j₀) (insert (Fin.castLE hkn j) S)) =
      b j₀ (insert (Fin.castLE hkn j) S))
    (h3 : b j₀ S + b j₀ (insert (Fin.castLE hkn j) S) =
      b j S + b j (insert (Fin.castLE hkn j₀) S)) :
    b j₀ S + α (insert (Fin.castLE hkn j₀) S) + α (insert (Fin.castLE hkn j) S) = b j S := by
  rw [insert_comm] at h1
  have hcomb : α (insert (Fin.castLE hkn j₀) S) + α (insert (Fin.castLE hkn j) S) =
      b j (insert (Fin.castLE hkn j₀) S) + b j₀ (insert (Fin.castLE hkn j) S) := by
    have hadd := congrArg₂ (· + ·) h1 h2
    have h2z :=
      CharTwo.add_self_eq_zero (α (insert (Fin.castLE hkn j₀) (insert (Fin.castLE hkn j) S)))
    calc _ = α (insert (Fin.castLE hkn j₀) S) + α (insert (Fin.castLE hkn j) S) +
          (α (insert (Fin.castLE hkn j₀) (insert (Fin.castLE hkn j) S)) +
            α (insert (Fin.castLE hkn j₀) (insert (Fin.castLE hkn j) S))) := by
          rw [h2z, add_zero]
      _ = _ := by
          rw [← hadd]
          ring
  have h2a := CharTwo.add_self_eq_zero (b j (insert (Fin.castLE hkn j₀) S))
  calc b j₀ S + α (insert (Fin.castLE hkn j₀) S) + α (insert (Fin.castLE hkn j) S)
      = b j₀ S + (b j (insert (Fin.castLE hkn j₀) S) +
          b j₀ (insert (Fin.castLE hkn j) S)) := by rw [add_assoc, hcomb]
    _ = (b j₀ S + b j₀ (insert (Fin.castLE hkn j) S)) + b j (insert (Fin.castLE hkn j₀) S) := by
        ring
    _ = b j S + (b j (insert (Fin.castLE hkn j₀) S) + b j (insert (Fin.castLE hkn j₀) S)) := by
        rw [h3]
        ring
    _ = b j S := by rw [h2a, add_zero]

private theorem anf_sewing_step {n d k : ℕ} (hdk : d + 2 ≤ k) (hkn : k ≤ n)
    (b : Fin k → Finset (Fin n) → ZMod 2)
    (hb_compat : ∀ i j : Fin k, i ≠ j → ∀ S : Finset (Fin n),
      Fin.castLE hkn i ∉ S → Fin.castLE hkn j ∉ S →
      b i S + b i (insert (Fin.castLE hkn j) S) = b j S + b j (insert (Fin.castLE hkn i) S))
    {t : ℕ} {α : Finset (Fin n) → ZMod 2} (hα0 : ∀ S, d < #S → α S = 0)
    (hαeq : ∀ S, d + 1 ≤ #S + t → ∀ j : Fin k, Fin.castLE hkn j ∉ S →
      α S + α (insert (Fin.castLE hkn j) S) = b j S) :
    ∃ α' : Finset (Fin n) → ZMod 2, (∀ S, d < #S → α' S = 0) ∧
      ∀ S, d + 1 ≤ #S + (t + 1) → ∀ j : Fin k, Fin.castLE hkn j ∉ S →
        α' S + α' (insert (Fin.castLE hkn j) S) = b j S := by
  classical
  let α' : Finset (Fin n) → ZMod 2 := fun S =>
    if hS : #S + (t + 1) = d + 1 then
      let j₀ := Classical.choose (exists_castLE_notMem hdk hkn (by omega : #S ≤ d))
      b j₀ S + α (insert (Fin.castLE hkn j₀) S)
    else α S
  refine ⟨α', fun S hS => by
      simp only [α', dite_eq_right (by omega : ¬ (#S + (t + 1) = d + 1))]
      exact hα0 S hS,
    fun S hS j hjS => ?_⟩
  have hne_ins : ¬ (#(insert (Fin.castLE hkn j) S) + (t + 1) = d + 1) := by
    rw [card_insert_of_notMem hjS]
    omega
  by_cases hcur : #S + (t + 1) = d + 1
  · simp only [α', dite_eq_left hcur, dite_eq_right hne_ins]
    set j₀ := Classical.choose (exists_castLE_notMem hdk hkn (by omega : #S ≤ d))
    have hj₀S : Fin.castLE hkn j₀ ∉ S :=
      Classical.choose_spec (exists_castLE_notMem hdk hkn (by omega : #S ≤ d))
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · have hne_val : Fin.castLE hkn j ≠ Fin.castLE hkn j₀ :=
        fun h => hjj₀ (Fin.castLE_injective hkn h)
      exact anf_sewing_step_compat hkn b α
        (hαeq (insert (Fin.castLE hkn j₀) S) (by rw [card_insert_of_notMem hj₀S]; omega) j
          (by simp [mem_insert, hne_val, hjS]))
        (hαeq (insert (Fin.castLE hkn j) S) (by rw [card_insert_of_notMem hjS]; omega) j₀
          (by simp [mem_insert, hne_val.symm, hj₀S]))
        (hb_compat j₀ j (Ne.symm hjj₀) S hj₀S hjS)
  · simp only [α', dite_eq_right hcur, dite_eq_right hne_ins]
    exact hαeq S (by omega) j hjS

private theorem anf_eval_split_coord {n : ℕ} (j' : Fin n) {y : Fin n → ZMod 2} (hyj : y j' = 1)
    (c : Finset (Fin n) → ZMod 2) :
    (∑ S : Finset (Fin n), c S * if ∀ i ∈ S, y i = 1 then 1 else 0) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => j' ∉ S),
        (c S + c (insert j' S)) * if ∀ i ∈ S, y i = 1 then 1 else 0 := by
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n))) (fun S => j' ∉ S)]
  have hbij : (∑ S ∈ univ.filter (fun S => ¬ j' ∉ S), c S * if ∀ i ∈ S, y i = 1 then 1 else 0) =
      ∑ S ∈ univ.filter (fun S => j' ∉ S),
        c (insert j' S) * if ∀ i ∈ S, y i = 1 then 1 else 0 := by
    refine (sum_nbij (fun S => insert j' S)
      (fun _ _ => by simp only [mem_filter, mem_univ, true_and, not_not, mem_insert, true_or])
      (fun S₁ hS₁ S₂ hS₂ hEq => by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hS₁ hS₂
        simpa only [erase_insert hS₁, erase_insert hS₂] using congrArg (fun T => T.erase j') hEq)
      (fun T hT => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, not_not] at hT
        exact ⟨T.erase j', by simp, insert_erase hT⟩) fun S _ => ?_).symm
    congr 1
    by_cases hS : ∀ i ∈ S, y i = 1
    · have hS' : ∀ i ∈ insert j' S, y i = 1 := fun i hi => by
        rcases mem_insert.1 hi with rfl | hi'
        · exact hyj
        · exact hS i hi'
      rw [ite_eq_left hS, ite_eq_left hS']
    · have hS' : ¬ ∀ i ∈ insert j' S, y i = 1 := fun h => hS fun i hi => h i (mem_insert_of_mem hi)
      rw [ite_eq_right hS, ite_eq_right hS']
  rw [hbij, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem anf_sewing {n d k : ℕ} (hdk : d + 2 ≤ k) (hkn : k ≤ n)
    (P : Fin k → (Fin n → ZMod 2) → ZMod 2)
    (hPmem : ∀ j, P j ∈ Code.reedMuller (ZMod 2) n d)
    (hPagree : ∀ i j : Fin k, i ≠ j → ∀ y : Fin n → ZMod 2,
      y (Fin.castLE hkn i) = 1 → y (Fin.castLE hkn j) = 1 → P i y = P j y) :
    ∃ Q ∈ Code.reedMuller (ZMod 2) n d,
      ∀ j : Fin k, ∀ y : Fin n → ZMod 2, y (Fin.castLE hkn j) = 1 → Q y = P j y := by
  have hb_zero (j : Fin k) (S : Finset (Fin n)) (hjS : Fin.castLE hkn j ∉ S) (hS : d < #S) :
      anfSliceCoeff hkn P j S = 0 := by
    rw [anfSliceCoeff_eq_add hkn P j hjS,
      (mem_reedMuller_zmod2_iff_subsetMobius.1 (hPmem j)) S hS,
      (mem_reedMuller_zmod2_iff_subsetMobius.1 (hPmem j)) (insert (Fin.castLE hkn j) S)
        (by rw [card_insert_of_notMem hjS]; omega), add_zero]
  have hbuild : ∀ t : ℕ, ∃ α : Finset (Fin n) → ZMod 2,
      (∀ S, d < #S → α S = 0) ∧
      ∀ S, d + 1 ≤ #S + t → ∀ j : Fin k, Fin.castLE hkn j ∉ S →
        α S + α (insert (Fin.castLE hkn j) S) = anfSliceCoeff hkn P j S := fun t => by
    induction t with
    | zero => exact ⟨fun _ => 0, fun _ _ => rfl, fun S hS j hjS => by
        rw [add_zero]; exact (hb_zero j S hjS (by omega)).symm⟩
    | succ t ih =>
      obtain ⟨α, hα0, hαeq⟩ := ih
      exact anf_sewing_step hdk hkn (anfSliceCoeff hkn P)
        (fun i j hij S hiS hjS => anfSliceCoeff_compat hkn P hPagree hij hiS hjS) hα0 hαeq
  obtain ⟨α, hα0, hαeq⟩ := hbuild (d + 1)
  let Q : (Fin n → ZMod 2) → ZMod 2 :=
    fun y => ∑ S : Finset (Fin n), α S * if ∀ i ∈ S, y i = 1 then 1 else 0
  have hQmem : Q ∈ Code.reedMuller (ZMod 2) n d := by
    rw [mem_reedMuller_zmod2_iff_lowDegree]
    have hQe : (fun c => Q (vecOfBool c)) =
        ∑ S : Finset (Fin n), α S • BitString.monomial (ZMod 2) S := funext fun c => by
      simp only [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BitString.monomial_apply]
      refine sum_congr rfl fun S _ => congrArg (α S * ·) ?_
      by_cases hS : ∀ i ∈ S, c i = true
      · rw [ite_eq_left (fun i hi => by simp [vecOfBool, boolToZMod2, BitString.bitVal, hS i hi]),
          ite_eq_left hS]
      · have hS' : ¬ ∀ i ∈ S, vecOfBool c i = 1 := fun h => hS fun i hi => by
          cases hci : c i
          · have := h i hi; simp [vecOfBool, boolToZMod2, BitString.bitVal, hci] at this
          · rfl
        rw [ite_eq_right hS', ite_eq_right hS]
    rw [hQe]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hSd : #S ≤ d
    · exact Submodule.smul_mem _ _ (BitString.monomial_mem_lowDegree hSd)
    · rw [hα0 S (by omega), zero_smul]; exact Submodule.zero_mem _
  refine ⟨Q, hQmem, fun j y hyj => ?_⟩
  rw [show Q y = ∑ S : Finset (Fin n), α S * if ∀ i ∈ S, y i = 1 then 1 else 0 from rfl,
    anf_eval_split_coord (Fin.castLE hkn j) hyj α, anf_eval_eq_sum (P j) y,
    anf_eval_split_coord (Fin.castLE hkn j) hyj]
  refine sum_congr rfl fun S hS => ?_
  have hjS : Fin.castLE hkn j ∉ S := (mem_filter.1 hS).2
  rw [hαeq S (by omega) j hjS, anfSliceCoeff_eq_add hkn P j hjS]

private theorem chi_dot_eq {n : ℕ} (a : Fin n → ZMod 2) (x : Fin n → Bool) :
    BitString.chi ℝ (univ.filter fun i : Fin n => a i = 1) x =
      if (∑ i : Fin n, a i * vecOfBool x i) = 1 then (-1 : ℝ) else 1 := by
  have hpar : ∀ S : Finset (Fin n),
      BitString.chi ℝ S x = if (∑ i ∈ S, vecOfBool x i) = 1 then (-1 : ℝ) else 1 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [BitString.chi, prod_insert hi, ← BitString.chi, ih, sum_insert hi]
      cases hxi : x i
      · simp [vecOfBool, boolToZMod2, BitString.bitVal, hxi]
      · have hvi : vecOfBool x i = 1 := by simp [vecOfBool, boolToZMod2, BitString.bitVal, hxi]
        rw [hvi, Bool.toNat_true, pow_one]
        rcases ZMod.eq_zero_or_one (∑ j ∈ S, vecOfBool x j) with hs | hs
        · rw [hs, add_zero]; norm_num
        · rw [hs, CharTwo.add_self_eq_zero]; norm_num
  rw [hpar]
  have hsum : (∑ i ∈ univ.filter (fun i : Fin n => a i = 1), vecOfBool x i) =
      ∑ i : Fin n, a i * vecOfBool x i := by
    simp only [← smul_eq_mul, ForMathlib.sum_zmodTwo_smul_eq_sum_filter,
      ForMathlib.ZMod.ne_zero_iff_eq_one]
  rw [hsum]

private theorem card_filter_vecOfBool {n : ℕ} (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] :
    #{x : Fin n → Bool | P (vecOfBool x)} = #{x : Fin n → ZMod 2 | P x} :=
  card_nbij vecOfBool
    (fun _ hx => by simpa only [mem_coe, mem_filter, mem_univ, true_and] using hx)
    (fun _ _ _ _ hEq => by simpa only [vecToBool_vecOfBool] using congrArg vecToBool hEq)
    (fun x hx => ⟨vecToBool x, by
      simpa only [mem_coe, mem_filter, mem_univ, true_and, vecOfBool_vecToBool] using hx,
      vecOfBool_vecToBool x⟩)

private theorem badHyperplanes_pairwise_agree {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {f P₁ P₂ : (Fin n → ZMod 2) → ZMod 2} {v₁ v₂ : Fin n → ZMod 2}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂)
    (hP₁ : P₁ ∈ Code.reedMuller (ZMod 2) n d) (hP₂ : P₂ ∈ Code.reedMuller (ZMod 2) n d)
    (hd₁ : (#{x : Fin n → ZMod 2 | (∑ i, v₁ i * x i) = b ∧ f x ≠ P₁ x} : ℝ) ≤
      (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1))
    (hd₂ : (#{x : Fin n → ZMod 2 | (∑ i, v₂ i * x i) = b ∧ f x ≠ P₂ x} : ℝ) ≤
      (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)) :
    ∀ x : Fin n → ZMod 2, (∑ i, v₁ i * x i) = b → (∑ i, v₂ i * x i) = b → P₁ x = P₂ x := by
  refine eq_on_inter_hyperplanes_of_card_lt (by omega) hv₁ hv₂ hne b hP₁ hP₂ ?_
  have hsub : (univ.filter fun x : Fin n → ZMod 2 =>
        (∑ i, v₁ i * x i) = b ∧ (∑ i, v₂ i * x i) = b ∧ P₁ x ≠ P₂ x) ⊆
      (univ.filter fun x : Fin n → ZMod 2 => (∑ i, v₁ i * x i) = b ∧ f x ≠ P₁ x) ∪
      (univ.filter fun x : Fin n → ZMod 2 => (∑ i, v₂ i * x i) = b ∧ f x ≠ P₂ x) := fun x hx => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    by_contra hboth; push Not at hboth
    exact hx.2.2 ((hboth.1 hx.1).symm.trans (hboth.2 hx.2.1))
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have hlhs : (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1) + (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1) =
      (2 : ℝ) ^ (n - d - 5 : ℕ) := by
    rw [← two_mul, ← mul_assoc, show (2 : ℝ) * (2 : ℝ) ^ (-(d + 5 : ℤ)) =
        (2 : ℝ) ^ ((1 : ℤ) + -(d + 5 : ℤ)) by rw [zpow_add₀ (by norm_num), zpow_one],
      ← zpow_natCast (2 : ℝ) (n - 1), ← zpow_add₀ (by norm_num),
      ← zpow_natCast (2 : ℝ) (n - d - 5)]
    congr 1; omega
  have h3 : (2 : ℝ) ^ (n - d - 5 : ℕ) < (2 : ℝ) ^ (n - 2 - d : ℕ) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  cast_linarith

private def shiftedCoord {n : ℕ} (E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (b : ZMod 2) : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun x := E x + fun _ => 1 + b
  invFun y := E.symm (y + fun _ => 1 + b)
  left_inv x := by
    simp only [add_assoc, zmod2_vec_add_self, add_zero, LinearEquiv.symm_apply_apply]
  right_inv y := by
    simp only [LinearEquiv.apply_symm_apply, add_assoc, zmod2_vec_add_self, add_zero]

private theorem badHyperplanes_sew_on_frame {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {G : Finset (Fin n → ZMod 2)} {a : Fin (d + 6) → Fin n → ZMod 2}
    (haG : ∀ j, a j ∈ G) (haFrame : IsFlatFrame a)
    (E : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (hE : ∀ (j : Fin (d + 6)) (x : Fin n → ZMod 2), (E x) (Fin.castLE hdn j) = ∑ i, a j i * x i)
    (Pof : (v : Fin n → ZMod 2) → v ∈ G → (Fin n → ZMod 2) → ZMod 2)
    (hPmem : ∀ v (hv : v ∈ G), Pof v hv ∈ Code.reedMuller (ZMod 2) n d)
    (hpair : ∀ v₁ v₂ (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G), v₁ ≠ v₂ →
      ∀ x : Fin n → ZMod 2, (∑ i, v₁ i * x i) = b → (∑ i, v₂ i * x i) = b →
        Pof v₁ hv₁ x = Pof v₂ hv₂ x) :
    ∃ Q ∈ Code.reedMuller (ZMod 2) n d, ∀ j : Fin (d + 6),
      ∀ x : Fin n → ZMod 2, (∑ i, a j i * x i) = b → Q x = Pof (a j) (haG j) x := by
  let e := shiftedCoord E b
  have hcoord_iff (j : Fin (d + 6)) (y : Fin n → ZMod 2) :
      y (Fin.castLE hdn j) = 1 ↔ (∑ i, a j i * e.symm y i) = b := by
    rw [← hE j (e.symm y)]
    simp only [e, shiftedCoord, Equiv.coe_fn_symm_mk, LinearEquiv.apply_symm_apply, Pi.add_apply]
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
      rcases ZMod.eq_zero_or_one (y (Fin.castLE hdn j)) with hy | hy <;>
      simp [hy, CharTwo.add_self_eq_zero]
  let P' : Fin (d + 6) → (Fin n → ZMod 2) → ZMod 2 := fun j y => Pof (a j) (haG j) (e.symm y)
  have hP'mem (j : Fin (d + 6)) : P' j ∈ Code.reedMuller (ZMod 2) n d := by
    convert comp_affine_mem_reedMuller (hPmem (a j) (haG j)) (E.symm fun _ => 1 + b)
      E.symm.toLinearMap using 1
    ext y; simp only [P', e, shiftedCoord, Equiv.coe_fn_symm_mk, LinearEquiv.coe_toLinearMap,
      ← map_add, add_comm]
  have hP'agree (i j : Fin (d + 6)) (hij : i ≠ j) (y : Fin n → ZMod 2)
      (hyi : y (Fin.castLE hdn i) = 1) (hyj : y (Fin.castLE hdn j) = 1) : P' i y = P' j y := by
    have hane : a i ≠ a j := fun hEq => by
      have hc : (∑ k : Fin (d + 6), (if k = i ∨ k = j then (1 : ZMod 2) else 0) • a k) = 0 := by
        rw [sum_eq_add i j hij (fun _ _ hki => by simp [hki.1, hki.2])
          (fun h => absurd (mem_univ i) h) (fun h => absurd (mem_univ j) h)]
        simp only [true_or, or_true, ↓reduceIte, one_smul, hEq, zmod2_vec_add_self]
      have h0 := congrFun (haFrame _ hc) i
      simp only [true_or, ↓reduceIte, Pi.zero_apply] at h0
      exact one_ne_zero h0
    exact hpair (a i) (a j) (haG i) (haG j) hane (e.symm y)
      ((hcoord_iff i y).1 hyi) ((hcoord_iff j y).1 hyj)
  obtain ⟨Q', hQ'mem, hQ'agree⟩ := anf_sewing (by omega : d + 2 ≤ d + 6) hdn P' hP'mem hP'agree
  let Q : (Fin n → ZMod 2) → ZMod 2 := fun x => Q' (e x)
  have hQmem : Q ∈ Code.reedMuller (ZMod 2) n d := by
    convert comp_affine_mem_reedMuller hQ'mem (fun _ => 1 + b) E.toLinearMap using 1
    ext x; simp only [Q, e, shiftedCoord, Equiv.coe_fn_mk, LinearEquiv.coe_toLinearMap, add_comm]
  refine ⟨Q, hQmem, fun j x hx => ?_⟩
  have hyj := (hcoord_iff j (e x)).2 (by rw [e.symm_apply_apply]; exact hx)
  simpa only [Q, P', e.symm_apply_apply] using hQ'agree j (e x) hyj

private theorem badHyperplanes_sew_global {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {G : Finset (Fin n → ZMod 2)} (hGne0 : ∀ v ∈ G, v ≠ 0)
    {a : Fin (d + 6) → Fin n → ZMod 2} (haG : ∀ j, a j ∈ G) (haFrame : IsFlatFrame a)
    (Pof : (v : Fin n → ZMod 2) → v ∈ G → (Fin n → ZMod 2) → ZMod 2)
    (hPmem : ∀ v (hv : v ∈ G), Pof v hv ∈ Code.reedMuller (ZMod 2) n d)
    (hpair : ∀ v₁ v₂ (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G), v₁ ≠ v₂ →
      ∀ x : Fin n → ZMod 2, (∑ i, v₁ i * x i) = b → (∑ i, v₂ i * x i) = b →
        Pof v₁ hv₁ x = Pof v₂ hv₂ x) :
    ∃ Q ∈ Code.reedMuller (ZMod 2) n d, ∀ v (hv : v ∈ G),
      ∀ x : Fin n → ZMod 2, (∑ i, v i * x i) = b → Q x = Pof v hv x := by
  obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq hdn haFrame
  obtain ⟨Q, hQmem, hQ_aj⟩ := badHyperplanes_sew_on_frame hdn b haG haFrame E hE Pof hPmem hpair
  let e := shiftedCoord E b
  refine ⟨Q, hQmem, fun v hv => ?_⟩
  by_cases hvmem : ∃ j : Fin (d + 6), a j = v
  · rcases hvmem with ⟨j, rfl⟩; exact hQ_aj j
  · push Not at hvmem
    refine eq_on_hyperplane_of_card_lt (by omega) (hGne0 v hv) b hQmem (hPmem v hv) ?_
    have hsub : (univ.filter fun x : Fin n → ZMod 2 => (∑ i, v i * x i) = b ∧ Q x ≠ Pof v hv x) ⊆
        univ.filter fun x : Fin n → ZMod 2 =>
          ∀ j : Fin (d + 6), e x (Fin.castLE hdn j) = 0 := fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      intro j
      rcases ZMod.eq_zero_or_one (e x (Fin.castLE hdn j)) with h0 | h1
      · exact h0
      · have hxj : (∑ i, a j i * x i) = b := by
          have h0 := hE j x
          simp only [e, shiftedCoord, Equiv.coe_fn_mk, Pi.add_apply] at h1
          rw [← h0]
          rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
            rcases ZMod.eq_zero_or_one (E x (Fin.castLE hdn j)) with he | he <;>
            simp [he, CharTwo.add_self_eq_zero] at h1 ⊢
        exact absurd ((hQ_aj j x hxj).trans (hpair (a j) v (haG j) hv (hvmem j) x hxj hx.1)) hx.2
    have hcard_zero : #{x : Fin n → ZMod 2 |
          ∀ j : Fin (d + 6), e x (Fin.castLE hdn j) = 0} = 2 ^ (n - (d + 6)) := by
      rw [← card_filter_prefix_eq hdn 0]
      exact card_nbij e
        (fun _ hx => by simpa only [mem_coe, mem_filter, mem_univ, true_and] using hx)
        (fun _ _ _ _ hEq => e.injective hEq)
        (fun y hy => ⟨e.symm y, by
          simpa only [mem_coe, mem_filter, mem_univ, true_and, e.apply_symm_apply] using hy,
          e.apply_symm_apply y⟩)
    exact (card_le_card hsub).trans_lt (hcard_zero ▸ Nat.pow_lt_pow_right (by norm_num) (by omega))

private theorem fourierCoeff_indErr_eq {n : ℕ} (hn : 1 ≤ n) (f Q : (Fin n → ZMod 2) → ZMod 2)
    (v : Fin n → ZMod 2) (b : ZMod 2) :
    let indErr : (Fin n → Bool) → ℝ := fun x => if f (vecOfBool x) ≠ Q (vecOfBool x) then 1 else 0
    let δ : ℝ := (hammingDist f Q : ℝ) / 2 ^ n
    let supp : Finset (Fin n) := univ.filter fun i => v i = 1
    BitString.fourierCoeff indErr supp =
      if b = 1 then
        δ - (#{x : Fin n → ZMod 2 | (∑ i, v i * x i) = b ∧ f x ≠ Q x} : ℝ) / (2 : ℝ) ^ (n - 1)
      else
        (#{x : Fin n → ZMod 2 | (∑ i, v i * x i) = b ∧ f x ≠ Q x} : ℝ) / (2 : ℝ) ^ (n - 1) - δ := by
  intro indErr δ supp
  have hcard_err : #{x : Fin n → Bool | f (vecOfBool x) ≠ Q (vecOfBool x)} = hammingDist f Q :=
    card_filter_vecOfBool (fun x => f x ≠ Q x)
  have hcard_b : #{x : Fin n → Bool | (∑ i, v i * vecOfBool x i) = b ∧
        f (vecOfBool x) ≠ Q (vecOfBool x)} =
      #{x : Fin n → ZMod 2 | (∑ i, v i * x i) = b ∧ f x ≠ Q x} :=
    card_filter_vecOfBool (fun x => (∑ i, v i * x i) = b ∧ f x ≠ Q x)
  have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hind_sum : (∑ x : Fin n → Bool, indErr x) = (hammingDist f Q : ℝ) := by
    simp only [indErr, sum_boole, hcard_err]
  rw [BitString.fourierCoeff_eq_sum, Fintype.card_fin]
  let s : ℝ := if b = 1 then -1 else 1
  have hterm (x : Fin n → Bool) : indErr x * BitString.chi ℝ supp x =
      s * (2 * (if (∑ i, v i * vecOfBool x i) = b ∧ f (vecOfBool x) ≠ Q (vecOfBool x)
        then (1 : ℝ) else 0) - indErr x) := by
    rw [chi_dot_eq]; simp only [indErr, s]
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
      rcases ZMod.eq_zero_or_one (∑ i, v i * vecOfBool x i) with h | h <;>
      by_cases herr : f (vecOfBool x) ≠ Q (vecOfBool x) <;> simp [h, herr] <;> norm_num
  simp only [hterm, ← mul_sum, sum_sub_distrib, sum_boole, hcard_b, hind_sum]
  rw [mul_div_assoc, sub_div, hpow_split, mul_div_mul_left _ _ (by norm_num), ← hpow_split]
  rcases ZMod.eq_zero_or_one b with rfl | rfl <;> simp [s, δ]

private theorem badHyperplanes_parseval_contra {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {f Q : (Fin n → ZMod 2) → ZMod 2} {G : Finset (Fin n → ZMod 2)}
    (hge : 2 ^ (d + 5) ≤ #G) (hδ_ge : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ (hammingDist f Q : ℝ) / 2 ^ n)
    (hQerr : ∀ v ∈ G, (#{x : Fin n → ZMod 2 | (∑ i, v i * x i) = b ∧ f x ≠ Q x} : ℝ) ≤
      (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)) : False := by
  let indErr : (Fin n → Bool) → ℝ := fun x => if f (vecOfBool x) ≠ Q (vecOfBool x) then 1 else 0
  set δ : ℝ := (hammingDist f Q : ℝ) / 2 ^ n
  have hδ_ge4 : 4 * (2 : ℝ) ^ (-(d + 5 : ℤ)) ≤ δ := by
    have h4 : (4 : ℝ) * (2 : ℝ) ^ (-(d + 5 : ℤ)) = (2 : ℝ) ^ (-(d + 3 : ℤ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        show (2 : ℤ) + -(d + 5 : ℤ) = -(d + 3 : ℤ) by omega]
    linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_ge4
  have hexp_sq : (𝔼 x : Fin n → Bool, indErr x ^ 2) = δ := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsq (x : Fin n → Bool) :
        indErr x ^ 2 = if f (vecOfBool x) ≠ Q (vecOfBool x) then (1 : ℝ) else 0 := by
      simp only [indErr]; split_ifs <;> norm_num
    simp only [hsq, sum_boole, card_filter_vecOfBool (fun x => f x ≠ Q x), Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, δ, hammingDist]
  let supp : (Fin n → ZMod 2) → Finset (Fin n) := fun v => univ.filter fun i => v i = 1
  have hcoeff_sq (v : Fin n → ZMod 2) (hv : v ∈ G) :
      ((3 / 4 : ℝ) * δ) ^ 2 ≤ BitString.fourierCoeff indErr (supp v) ^ 2 := by
    have hratio := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - 1))).2 (hQerr v hv)
    rw [fourierCoeff_indErr_eq (by omega) f Q v b]
    split_ifs <;> nlinarith
  have hparseval : (#G : ℝ) * ((3 / 4 : ℝ) * δ) ^ 2 ≤ δ := by
    calc (#G : ℝ) * ((3 / 4 : ℝ) * δ) ^ 2 = ∑ _v ∈ G, ((3 / 4 : ℝ) * δ) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ G, BitString.fourierCoeff indErr (supp v) ^ 2 := sum_le_sum hcoeff_sq
      _ = ∑ S ∈ G.image supp, BitString.fourierCoeff indErr S ^ 2 := by
          rw [sum_image (fun _ _ _ _ h => support_zmod2_injective h)]
      _ ≤ ∑ S : Finset (Fin n), BitString.fourierCoeff indErr S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = δ := (BitString.expect_sq_eq_sum_fourierCoeff_sq indErr).symm.trans hexp_sq
  have hG_prod : (4 : ℝ) ≤ (#G : ℝ) * δ := by
    have hmul : (2 : ℝ) ^ (d + 5 : ℕ) * (2 : ℝ) ^ (-(d + 3 : ℤ)) = 4 := by
      rw [← zpow_natCast (2 : ℝ) (d + 5), ← zpow_add₀ (by norm_num),
        show ((d + 5 : ℕ) : ℤ) + -(d + 3 : ℤ) = 2 by omega]
      norm_num
    calc (4 : ℝ) = (2 : ℝ) ^ (d + 5 : ℕ) * (2 : ℝ) ^ (-(d + 3 : ℤ)) := hmul.symm
      _ ≤ (#G : ℝ) * δ := mul_le_mul (by exact_mod_cast hge) hδ_ge (by positivity) (by positivity)
  nlinarith

open scoped Classical in
private theorem card_badHyperplanes_lt {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {f : (Fin n → ZMod 2) → ZMod 2} (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f) :
    #{a : Fin n → ZMod 2 | a ≠ 0 ∧
      ∃ P ∈ Code.reedMuller (ZMod 2) n d,
        (#{x : Fin n → ZMod 2 | (∑ i, a i * x i) = b ∧ f x ≠ P x} : ℝ) ≤
          (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)} < 2 ^ (d + 5) := by
  set G := (univ : Finset (Fin n → ZMod 2)).filter fun a => a ≠ 0 ∧
      ∃ P ∈ Code.reedMuller (ZMod 2) n d,
        (#{x : Fin n → ZMod 2 | (∑ i, a i * x i) = b ∧ f x ≠ P x} : ℝ) ≤
          (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)
  by_contra hge; push Not at hge
  have h0G : (0 : Fin n → ZMod 2) ∉ G := fun h0 => (mem_filter.1 h0).2.1 rfl
  obtain ⟨a, haG, haFrame⟩ := exists_flatFrame_of_card_ge_pow h0G hge
  let Pof : (v : Fin n → ZMod 2) → v ∈ G → (Fin n → ZMod 2) → ZMod 2 :=
    fun v hv => Classical.choose (mem_filter.1 hv).2.2
  have hPmem (v : Fin n → ZMod 2) (hv : v ∈ G) := (Classical.choose_spec (mem_filter.1 hv).2.2).1
  have hPdist (v : Fin n → ZMod 2) (hv : v ∈ G) := (Classical.choose_spec (mem_filter.1 hv).2.2).2
  have hpair (v₁ v₂ : Fin n → ZMod 2) (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G) (hne : v₁ ≠ v₂) :=
    badHyperplanes_pairwise_agree hdn b (mem_filter.1 hv₁).2.1 (mem_filter.1 hv₂).2.1 hne
      (hPmem v₁ hv₁) (hPmem v₂ hv₂) (hPdist v₁ hv₁) (hPdist v₂ hv₂)
  obtain ⟨Q, hQmem, hQ_all⟩ := badHyperplanes_sew_global hdn b (fun v hv => (mem_filter.1 hv).2.1)
    haG haFrame Pof hPmem hpair
  refine badHyperplanes_parseval_contra hdn b hge (hfar.trans (relDistRM_le_hammingDist hQmem))
    fun v hv => ?_
  have heq : (univ.filter fun x : Fin n → ZMod 2 => (∑ i, v i * x i) = b ∧ f x ≠ Q x) =
      univ.filter fun x : Fin n → ZMod 2 => (∑ i, v i * x i) = b ∧ f x ≠ Pof v hv x := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun hx => by rw [hQ_all v hv x hx]
  rw [heq]; exact hPdist v hv

open scoped Classical in
/-- **BKSSZ hyperplane-sewing bound** (`d + 6 ≤ n`) for an affine hyperplane
`{x | ∑ i, a i * x i = b}` [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
theorem bkssz_hyperplane_sewing_bound {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {f : (Fin n → ZMod 2) → ZMod 2} (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f) :
    #{a : Fin n → ZMod 2 | a ≠ 0 ∧
      ∃ P ∈ Code.reedMuller (ZMod 2) n d,
        (#{x : Fin n → ZMod 2 | (∑ i, a i * x i) = b ∧ f x ≠ P x} : ℝ) ≤
          (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)} < 2 ^ (d + 5) :=
  card_badHyperplanes_lt hdn b hfar

/-! ### Stage 3: BKSSZ universal-constant `1 / 64` soundness and `O(1 / ε + 2 ^ d)` tester -/

private noncomputable def rejProb (n d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  (#{p : (Fin n → ZMod 2) × FlatFrame n (d + 1) | flatSum f p.1 p.2.val ≠ 0} : ℝ) /
    Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1))

private theorem nonempty_flatFrame {n k : ℕ} (hkn : k ≤ n) : Nonempty (FlatFrame n k) := by
  refine ⟨⟨fun j => Pi.single (Fin.castLE hkn j) 1, fun c hc => ?_⟩⟩
  ext j
  have hj := congrFun hc (Fin.castLE hkn j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hj
  rw [sum_eq_single j] at hj
  · simpa only [↓reduceIte, mul_one, Pi.zero_apply] using hj
  · intro l _ hlj
    have hne : Fin.castLE hkn j ≠ Fin.castLE hkn l :=
      fun h => hlj (Fin.castLE_injective hkn h).symm
    simp [hne]
  · simp

private theorem passes_rmFlatTest_iff (n d : ℕ) (g : (Fin n → Bool) → Bool)
    (r : (Fin n → ZMod 2) × FlatFrame n (d + 1)) :
    (rmFlatTest n d).Passes g r ↔ flatSum (ofBoolTable g) r.1 r.2.val = 0 := by
  simp only [PCP.LocalTest.Passes, rmFlatTest, flatSum, ofBoolTable]
  have hterm (c : Fin (d + 1) → ZMod 2) :
      (if g (fun i => decide (r.1 i + ∑ j : Fin (d + 1), c j * r.2.val j i = 1))
        then (1 : ZMod 2) else 0) =
      if g (fun i => decide ((r.1 + ∑ j : Fin (d + 1), c j • r.2.val j) i = 1))
        then (1 : ZMod 2) else 0 := by
    have hin : (fun i => decide (r.1 i + ∑ j : Fin (d + 1), c j * r.2.val j i = 1)) =
        fun i => decide ((r.1 + ∑ j : Fin (d + 1), c j • r.2.val j) i = 1) := by
      ext i; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hin]
  simp only [hterm]

private theorem one_sub_acceptProb_rmFlatTest {n d : ℕ} (hdn : d + 1 ≤ n)
    (g : (Fin n → Bool) → Bool) :
    1 - (rmFlatTest n d).acceptProb g = rejProb n d (ofBoolTable g) := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  rw [PCP.LocalTest.one_sub_acceptProb, rejProb]
  congr 3
  ext r
  simp only [mem_filter, mem_univ, true_and, passes_rmFlatTest_iff]

private theorem rejProb_nonneg (n d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) :
    0 ≤ rejProb n d f := by
  unfold rejProb; positivity

private theorem exists_linearEquiv_swap_nonzero {n : ℕ} {u₁ u₂ : Fin n → ZMod 2}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    ∃ T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), T u₁ = u₂ := by
  by_cases hEq : u₁ = u₂
  · subst hEq; exact ⟨LinearEquiv.refl (ZMod 2) _, rfl⟩
  · have hexL : ∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2, L u₁ = 1 ∧ L u₂ = 1 := by
      by_cases hboth : ∃ i : Fin n, u₁ i = 1 ∧ u₂ i = 1
      · rcases hboth with ⟨i, h1, h2⟩; exact ⟨LinearMap.proj i, h1, h2⟩
      · push Not at hboth
        obtain ⟨i₁, hi₁⟩ := exists_coord_eq_one hu₁
        obtain ⟨i₂, hi₂⟩ := exists_coord_eq_one hu₂
        have hu₂i₁ : u₂ i₁ = 0 := (ZMod.eq_zero_or_one (u₂ i₁)).resolve_right (hboth i₁ hi₁)
        have hu₁i₂ : u₁ i₂ = 0 :=
          (ZMod.eq_zero_or_one (u₁ i₂)).resolve_right fun h => hboth i₂ h hi₂
        refine ⟨LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin n => ZMod 2) i₁ +
            LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin n => ZMod 2) i₂, ?_, ?_⟩
        · simp only [LinearMap.add_apply, LinearMap.proj_apply, hi₁, hu₁i₂, add_zero]
        · simp only [LinearMap.add_apply, LinearMap.proj_apply, hu₂i₁, hi₂, zero_add]
    rcases hexL with ⟨L, hL1, hL2⟩
    let Tfun : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun x => x + L x • (u₁ + u₂)
        map_add' := fun _ _ => by simp only [map_add, add_smul]; abel
        map_smul' := fun _ _ => by
          simp only [map_smul, RingHom.id_apply, smul_add, smul_eq_mul, mul_smul] }
    have hLsum : L (u₁ + u₂) = 0 := by rw [map_add, hL1, hL2, CharTwo.add_self_eq_zero]
    have hTinv (x : Fin n → ZMod 2) : Tfun (Tfun x) = x := by
      change (x + L x • (u₁ + u₂)) + L (x + L x • (u₁ + u₂)) • (u₁ + u₂) = x
      rw [map_add, map_smul, hLsum, smul_zero, add_zero, add_assoc, zmod2_vec_add_self, add_zero]
    refine ⟨LinearEquiv.ofLinearMap Tfun Tfun (LinearMap.ext hTinv) (LinearMap.ext hTinv), ?_⟩
    change u₁ + L u₁ • (u₁ + u₂) = u₂
    rw [hL1, one_smul, ← add_assoc, zmod2_vec_add_self, zero_add]

private def mapFlatFrame {n k : ℕ} (T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (v : FlatFrame n k) : FlatFrame n k :=
  ⟨fun j => T (v.val j), fun a ha => v.property a <| T.injective <| by
    rw [map_zero, map_sum]; simpa only [map_smul] using ha⟩

private theorem card_flatFrame_linComb_eq {n k : ℕ} {c : Fin k → ZMod 2}
    {u₁ u₂ : Fin n → ZMod 2} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    #{v : FlatFrame n k | (∑ j : Fin k, c j • v.val j) = u₁} =
      #{v : FlatFrame n k | (∑ j : Fin k, c j • v.val j) = u₂} := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_swap_nonzero hu₁ hu₂
  refine card_nbij (mapFlatFrame T) ?_ ?_ ?_
  · intro v hv
    simp only [mem_coe, mem_filter, mem_univ, true_and, mapFlatFrame] at hv ⊢
    calc ∑ j : Fin k, c j • T (v.val j) = T (∑ j : Fin k, c j • v.val j) := by
          rw [map_sum]; simp only [map_smul]
      _ = u₂ := by rw [hv, hT]
  · intro _ _ _ _ hEq
    exact Subtype.ext <| funext fun j => T.injective (congrFun (congrArg Subtype.val hEq) j)
  · intro w hw
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hw
    refine ⟨mapFlatFrame T.symm w, ?_, Subtype.ext <| funext fun j => by simp [mapFlatFrame]⟩
    simp only [mem_coe, mem_filter, mem_univ, true_and, mapFlatFrame]
    calc ∑ j : Fin k, c j • T.symm (w.val j) = T.symm (∑ j : Fin k, c j • w.val j) := by
          rw [map_sum]; simp only [map_smul]
      _ = u₁ := by rw [hw, ← hT, LinearEquiv.symm_apply_apply]

private theorem card_flatFrame_linComb_mul {n k : ℕ} {c : Fin k → ZMod 2} (hc : c ≠ 0)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (2 ^ n - 1) * #{v : FlatFrame n k | (∑ j : Fin k, c j • v.val j) = u} =
      Fintype.card (FlatFrame n k) := by
  let nonzeros : Finset (Fin n → ZMod 2) := (univ : Finset (Fin n → ZMod 2)).erase 0
  have hnzCard : #nonzeros = 2 ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hsum : ∑ w ∈ nonzeros, #{v : FlatFrame n k | (∑ j : Fin k, c j • v.val j) = w} =
      Fintype.card (FlatFrame n k) := by
    rw [← card_univ (α := FlatFrame n k),
      card_eq_sum_card_fiberwise (f := fun v : FlatFrame n k => ∑ j : Fin k, c j • v.val j)
        (t := nonzeros)]
    intro v _
    simp only [nonzeros, mem_coe, mem_erase, mem_univ, and_true]
    exact fun h0 => hc (v.property c h0)
  rw [← hsum, ← hnzCard, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun w hw => card_flatFrame_linComb_eq hu (mem_erase.1 hw).1

private theorem flatSum_ne_zero_of_card_err_eq_one {n d : ℕ}
    {f P : (Fin n → ZMod 2) → ZMod 2} (hPmem : P ∈ Code.reedMuller (ZMod 2) n d)
    (p : (Fin n → ZMod 2) × FlatFrame n (d + 1))
    (hN1 : #{c : Fin (d + 1) → ZMod 2 |
      f (p.1 + ∑ j : Fin (d + 1), c j • p.2.val j) ≠
        P (p.1 + ∑ j : Fin (d + 1), c j • p.2.val j)} = 1) :
    flatSum f p.1 p.2.val ≠ 0 := by
  have hPsum : flatSum P p.1 p.2.val = 0 := flatSum_eq_zero_of_mem_reedMuller hPmem p.1 p.2
  have hdiff : flatSum f p.1 p.2.val =
      ∑ c : Fin (d + 1) → ZMod 2,
        (f (p.1 + ∑ j, c j • p.2.val j) + P (p.1 + ∑ j, c j • p.2.val j)) := by
    rw [sum_add_distrib]
    change flatSum f p.1 p.2.val = flatSum f p.1 p.2.val + flatSum P p.1 p.2.val
    rw [hPsum, add_zero]
  rw [hdiff]
  have hterm (c : Fin (d + 1) → ZMod 2) :
      f (p.1 + ∑ j, c j • p.2.val j) + P (p.1 + ∑ j, c j • p.2.val j) =
        if f (p.1 + ∑ j, c j • p.2.val j) ≠ P (p.1 + ∑ j, c j • p.2.val j) then 1 else 0 := by
    rcases ZMod.eq_zero_or_one (f (p.1 + ∑ j, c j • p.2.val j)) with h1 | h1 <;>
      rcases ZMod.eq_zero_or_one (P (p.1 + ∑ j, c j • p.2.val j)) with h2 | h2 <;>
      simp [h1, h2, CharTwo.add_self_eq_zero]
  simp only [hterm]
  obtain ⟨c₀, hc₀⟩ := card_eq_one.1 hN1
  rw [← sum_filter, hc₀, sum_singleton]
  exact one_ne_zero

private theorem sum_flat_err_count {n d : ℕ} (E : Finset (Fin n → ZMod 2)) :
    (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
      #{c : Fin (d + 1) → ZMod 2 | p.1 + ∑ j : Fin (d + 1), c j • p.2.val j ∈ E}) =
    2 ^ (d + 1) * #E * Fintype.card (FlatFrame n (d + 1)) := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have hinner (c : Fin (d + 1) → ZMod 2) :
      (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
        if p.1 + ∑ j, c j • p.2.val j ∈ E then 1 else 0) =
      #E * Fintype.card (FlatFrame n (d + 1)) := by
    rw [Fintype.sum_prod_type_right]
    have hshift (v : FlatFrame n (d + 1)) :
        (∑ x₀ : Fin n → ZMod 2, if x₀ + ∑ j, c j • v.val j ∈ E then 1 else 0) = #E := by
      rw [Fintype.sum_equiv (Equiv.addRight (∑ j, c j • v.val j))
        (fun x₀ => if x₀ + ∑ j, c j • v.val j ∈ E then 1 else 0)
        (fun x => if x ∈ E then 1 else 0) fun _ => rfl]
      simp
    simp only [hshift, sum_const, card_univ, smul_eq_mul, mul_comm]
  simp only [hinner, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    smul_eq_mul]
  ring

private theorem sum_flat_pair_count {n d : ℕ} (E : Finset (Fin n → ZMod 2))
    {c₁ c₂ : Fin (d + 1) → ZMod 2} (hne : c₂ ≠ c₁) :
    (2 ^ n - 1) * (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
      if p.1 + ∑ j, c₁ j • p.2.val j ∈ E ∧ p.1 + ∑ j, c₂ j • p.2.val j ∈ E then 1 else 0) =
    #E * (#E - 1) * Fintype.card (FlatFrame n (d + 1)) := by
  have hcne : c₁ + c₂ ≠ 0 := fun h0 => hne (zmod2_vec_eq_of_add_eq_zero h0).symm
  have hreidx (v : FlatFrame n (d + 1)) :
      (∑ x₀ : Fin n → ZMod 2,
        if x₀ + ∑ j, c₁ j • v.val j ∈ E ∧ x₀ + ∑ j, c₂ j • v.val j ∈ E then 1 else 0) =
      ∑ x : Fin n → ZMod 2, if x ∈ E ∧ x + ∑ j, (c₁ + c₂) j • v.val j ∈ E then 1 else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight (∑ j, c₁ j • v.val j)) _ _ fun x₀ => ?_
    have hdiff : (∑ j, c₁ j • v.val j) + ∑ j, (c₁ + c₂) j • v.val j = ∑ j, c₂ j • v.val j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by
        rw [Pi.add_apply, add_smul, ← add_assoc, zmod2_vec_add_self, zero_add]
    simp only [Equiv.coe_addRight, add_assoc, hdiff]
  have hcount : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
      if p.1 + ∑ j, c₁ j • p.2.val j ∈ E ∧ p.1 + ∑ j, c₂ j • p.2.val j ∈ E then 1 else 0) =
      ∑ x ∈ E, ∑ y ∈ E.erase x,
        #{v : FlatFrame n (d + 1) | (∑ j, (c₁ + c₂) j • v.val j) = x + y} := by
    rw [Fintype.sum_prod_type_right]
    simp only [hreidx]
    rw [sum_comm, ← sum_subset (subset_univ E) fun _ _ hxE => sum_eq_zero fun _ _ => by simp [hxE]]
    refine sum_congr rfl fun x hx => ?_
    have hvne (v : FlatFrame n (d + 1)) : x + ∑ j, (c₁ + c₂) j • v.val j ≠ x := fun hEq =>
      hcne (v.property (c₁ + c₂) (by
        have hadd := congrArg (x + ·) hEq
        rwa [← add_assoc, zmod2_vec_add_self, zero_add] at hadd))
    have hstep : (∑ v : FlatFrame n (d + 1),
          if x ∈ E ∧ x + ∑ j, (c₁ + c₂) j • v.val j ∈ E then 1 else 0) =
        ∑ v : FlatFrame n (d + 1), ∑ y ∈ E.erase x,
          if (∑ j, (c₁ + c₂) j • v.val j) = x + y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      simp only [hx, true_and]
      by_cases hmem : x + ∑ j, (c₁ + c₂) j • v.val j ∈ E
      · rw [ite_eq_left hmem]; symm
        rw [sum_eq_single (x + ∑ j, (c₁ + c₂) j • v.val j)]
        · rw [← add_assoc, zmod2_vec_add_self, zero_add, ite_eq_left rfl]
        · intro y _ hy; refine ite_eq_right fun hEq => hy ?_
          rw [hEq, ← add_assoc, zmod2_vec_add_self, zero_add]
        · intro hnot; exact absurd (mem_erase.2 ⟨hvne v, hmem⟩) hnot
      · rw [ite_eq_right hmem]; symm
        refine sum_eq_zero fun y hy => ite_eq_right fun hEq => hmem ?_
        rw [hEq, ← add_assoc, zmod2_vec_add_self, zero_add]; exact (mem_erase.1 hy).2
    rw [hstep, sum_comm]
    exact sum_congr rfl fun y _ => (card_filter _ _).symm
  rw [hcount, mul_sum]
  have hxy (x : Fin n → ZMod 2) (hx : x ∈ E) : (2 ^ n - 1) * ∑ y ∈ E.erase x,
      #{v : FlatFrame n (d + 1) | (∑ j, (c₁ + c₂) j • v.val j) = x + y} =
      (#E - 1) * Fintype.card (FlatFrame n (d + 1)) := by
    rw [mul_sum]
    have h1 (y : Fin n → ZMod 2) (hy : y ∈ E.erase x) := card_flatFrame_linComb_mul hcne
      (fun h0 => (mem_erase.1 hy).1 (zmod2_vec_eq_of_add_eq_zero h0).symm)
    rw [sum_congr rfl h1, sum_const, card_erase_of_mem hx, smul_eq_mul]
  rw [sum_congr rfl hxy, sum_const, smul_eq_mul, mul_assoc]

private theorem sum_flat_err_pairs_nat {n d : ℕ} (E : Finset (Fin n → ZMod 2)) :
    let N (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℕ :=
      #{c : Fin (d + 1) → ZMod 2 | p.1 + ∑ j : Fin (d + 1), c j • p.2.val j ∈ E}
    (2 ^ n - 1) * (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), N p * (N p - 1)) =
      2 ^ (d + 1) * (2 ^ (d + 1) - 1) * (#E * (#E - 1)) * Fintype.card (FlatFrame n (d + 1)) := by
  intro N
  have hpair_id (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) : N p * (N p - 1) =
      ∑ c₁ : Fin (d + 1) → ZMod 2, ∑ c₂ ∈ (univ : Finset (Fin (d + 1) → ZMod 2)).erase c₁,
        if p.1 + ∑ j, c₁ j • p.2.val j ∈ E ∧ p.1 + ∑ j, c₂ j • p.2.val j ∈ E then 1 else 0 := by
    set S := univ.filter fun c : Fin (d + 1) → ZMod 2 => p.1 + ∑ j, c j • p.2.val j ∈ E
    have h1 : N p * (N p - 1) = ∑ c₁ ∈ S, ∑ _c₂ ∈ S.erase c₁, 1 := by
      change #S * (#S - 1) = _
      rw [sum_congr rfl fun c₁ hc₁ => by
            rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc₁],
        sum_const, smul_eq_mul]
    rw [h1, ← sum_subset (subset_univ S) fun _ _ hc₁ => sum_eq_zero fun _ _ => by
      simp only [S, mem_filter, mem_univ, true_and] at hc₁; simp [hc₁]]
    refine sum_congr rfl fun c₁ hc₁ => ?_
    have hsub : S.erase c₁ =
        ((univ : Finset (Fin (d + 1) → ZMod 2)).erase c₁).filter (· ∈ S) := by
      ext c₂; simp only [mem_filter, mem_erase, mem_univ, and_true]
    rw [hsub, sum_filter]
    simp only [S, mem_filter, mem_univ, true_and] at hc₁
    exact sum_congr rfl fun c₂ _ => by simp [S, hc₁]
  simp_rw [hpair_id]
  rw [sum_comm, mul_sum]
  have houter (c₁ : Fin (d + 1) → ZMod 2) : (2 ^ n - 1) *
      (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
        ∑ c₂ ∈ (univ : Finset (Fin (d + 1) → ZMod 2)).erase c₁,
          if p.1 + ∑ j, c₁ j • p.2.val j ∈ E ∧ p.1 + ∑ j, c₂ j • p.2.val j ∈ E then 1 else 0) =
      (2 ^ (d + 1) - 1) * (#E * (#E - 1)) * Fintype.card (FlatFrame n (d + 1)) := by
    rw [sum_comm, mul_sum, sum_congr rfl fun c₂ hc₂ => sum_flat_pair_count E (mem_erase.1 hc₂).1,
      sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, smul_eq_mul]
    ring
  rw [sum_congr rfl fun c₁ _ => houter c₁, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, smul_eq_mul]
  ring

private theorem sum_flat_err_pairs_le {n d : ℕ} (hn : 1 ≤ n) (E : Finset (Fin n → ZMod 2)) :
    let N (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℕ :=
      #{c : Fin (d + 1) → ZMod 2 | p.1 + ∑ j : Fin (d + 1), c j • p.2.val j ∈ E}
    (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ) * ((N p : ℝ) - 1)) ≤
      (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) * ((#E : ℝ) / 2 ^ n) ^ 2 *
        Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) := by
  intro N
  set δ : ℝ := (#E : ℝ) / 2 ^ n
  set M : ℝ := (Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℝ)
  have hM_eq : M = (2 : ℝ) ^ n * Fintype.card (FlatFrame n (d + 1)) := by
    simp only [M, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have h2n_ge2 : 2 ≤ 2 ^ n :=
    le_trans (by norm_num : 2 = 2 ^ 1).le (Nat.pow_le_pow_right (by norm_num) hn)
  have hE_le : #E ≤ 2 ^ n :=
    (card_le_univ E).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card])
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n1_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by cast_linarith
  have hfrac : (#E : ℝ) * ((#E : ℝ) - 1) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) ≤ δ ^ 2 := by
    simp only [δ]
    rw [div_pow, div_le_div_iff₀ (mul_pos h2n_pos h2n1_pos) (pow_pos h2n_pos 2)]
    have hdiff : (#E : ℝ) ^ 2 * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) -
        (#E : ℝ) * ((#E : ℝ) - 1) * ((2 : ℝ) ^ n) ^ 2 =
        (2 : ℝ) ^ n * (#E : ℝ) * ((2 : ℝ) ^ n - (#E : ℝ)) := by ring
    have hnn : 0 ≤ (2 : ℝ) ^ n * (#E : ℝ) * ((2 : ℝ) ^ n - (#E : ℝ)) :=
      mul_nonneg (by positivity) (by cast_linarith)
    linarith
  have hnat_cast : ((2 : ℝ) ^ n - 1) *
      (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ) * ((N p : ℝ) - 1)) =
      (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) * ((#E : ℝ) * ((#E : ℝ) - 1)) *
        Fintype.card (FlatFrame n (d + 1)) := by
    have hcast_mul_sub (m : ℕ) : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp
      · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    have hraw : (((2 ^ n - 1) *
        (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), N p * (N p - 1)) : ℕ) : ℝ) =
        ((2 ^ (d + 1) * (2 ^ (d + 1) - 1) * (#E * (#E - 1)) *
          Fintype.card (FlatFrame n (d + 1)) : ℕ) : ℝ) := by
      exact_mod_cast sum_flat_err_pairs_nat (d := d) E
    simp only [Nat.cast_mul, Nat.cast_sum, hcast_mul_sub, Nat.cast_sub (by omega : 1 ≤ 2 ^ n),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hraw
    exact hraw
  have hstep1 : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ) * ((N p : ℝ) - 1)) =
      (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) *
        ((#E : ℝ) * ((#E : ℝ) - 1) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1))) * M := by
    rw [hM_eq]; apply mul_left_cancel₀ h2n1_pos.ne'; rw [hnat_cast]; field_simp
  have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num); nlinarith
  rw [hstep1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac h2d_nn) (by positivity)

private theorem bonferroni_rejProb_ge {n d : ℕ} (hdn : d + 1 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2)
    (hsmall : relDistRM n d f ≤ (2 : ℝ) ^ (-(d + 2 : ℤ))) :
    (2 : ℝ) ^ d * relDistRM n d f ≤ rejProb n d f := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  obtain ⟨P, hPmem, hPdist⟩ := exists_closest_reedMuller (n := n) (d := d) f
  let E : Finset (Fin n → ZMod 2) := univ.filter fun x => f x ≠ P x
  set δ : ℝ := (#E : ℝ) / 2 ^ n
  have hδ : relDistRM n d f = δ := hPdist
  rw [hδ] at hsmall ⊢
  let N (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℕ :=
    #{c : Fin (d + 1) → ZMod 2 | p.1 + ∑ j : Fin (d + 1), c j • p.2.val j ∈ E}
  have hpt (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) :
      (N p : ℝ) - (N p : ℝ) * ((N p : ℝ) - 1) ≤
        if flatSum f p.1 p.2.val ≠ 0 then (1 : ℝ) else 0 := by
    rcases Nat.lt_trichotomy (N p) 1 with h0 | h1 | hge2
    · rw [show N p = 0 by omega]; split_ifs <;> norm_num
    · have hN1' : #{c : Fin (d + 1) → ZMod 2 |
          f (p.1 + ∑ j, c j • p.2.val j) ≠ P (p.1 + ∑ j, c j • p.2.val j)} = 1 := by
        simpa only [N, E, mem_filter, mem_univ, true_and] using h1
      rw [h1, ite_eq_left (flatSum_ne_zero_of_card_err_eq_one hPmem p hN1')]; norm_num
    · have hle0 : (N p : ℝ) - (N p : ℝ) * ((N p : ℝ) - 1) ≤ 0 := by cast_nlinarith
      exact hle0.trans (by split_ifs <;> norm_num)
  set M : ℝ := (Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have hsum_N : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ)) =
      (2 : ℝ) ^ (d + 1) * δ * M := by
    have hcast : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ)) =
        (2 : ℝ) ^ (d + 1) * (#E : ℝ) * Fintype.card (FlatFrame n (d + 1)) := by
      exact_mod_cast sum_flat_err_count (d := d) E
    have hM_eq : M = (2 : ℝ) ^ n * Fintype.card (FlatFrame n (d + 1)) := by
      simp only [M, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, hM_eq]; simp only [δ]; field_simp
  have hsum_pairs := sum_flat_err_pairs_le (d := d) (by omega : 1 ≤ n) E
  have h1 : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
        ((N p : ℝ) - (N p : ℝ) * ((N p : ℝ) - 1))) ≤
      (#{p : (Fin n → ZMod 2) × FlatFrame n (d + 1) | flatSum f p.1 p.2.val ≠ 0} : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    exact sum_le_sum fun p _ => by simpa using hpt p
  rw [sum_sub_distrib, hsum_N] at h1
  have h2d_small : (2 : ℝ) ^ (d + 1) * δ ≤ 1 / 2 := by
    have hmul : (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (-(d + 2 : ℤ)) = 1 / 2 := by
      rw [← zpow_natCast (2 : ℝ) (d + 1), ← zpow_add₀ (by norm_num),
        show ((d + 1 : ℕ) : ℤ) + -(d + 2 : ℤ) = -1 by omega]; norm_num
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq hmul
  have hquad : (2 : ℝ) ^ d * δ ≤
      (2 : ℝ) ^ (d + 1) * δ - (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) * δ ^ 2 := by
    have hsq_nn : 0 ≤ (2 : ℝ) ^ (d + 1) * δ ^ 2 := by positivity
    have h2d_δ : (2 : ℝ) ^ (d + 1) * δ = 2 * ((2 : ℝ) ^ d * δ) := by rw [pow_succ]; ring
    have hmul : ((2 : ℝ) ^ (d + 1) * δ) * ((2 : ℝ) ^ (d + 1) * δ) ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (d + 1) * δ) :=
      mul_le_mul_of_nonneg_right h2d_small (by positivity)
    have hring : (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) * δ ^ 2 =
        ((2 : ℝ) ^ (d + 1) * δ) * ((2 : ℝ) ^ (d + 1) * δ) - (2 : ℝ) ^ (d + 1) * δ ^ 2 := by ring
    linarith
  rw [rejProb]
  exact (le_div_iff₀ hMpos).2 (by linarith [mul_le_mul_of_nonneg_right hquad hMpos.le])

/-! #### Hyperplane embeddings, averaging, and BKSSZ induction -/

private noncomputable def pivotCoord {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    Fin (n + 1) :=
  Classical.choose (exists_coord_eq_one ha)

private theorem pivotCoord_spec {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    a (pivotCoord a ha) = 1 :=
  Classical.choose_spec (exists_coord_eq_one ha)

private noncomputable def hyperplaneLin {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun y :=
    Fin.insertNth (pivotCoord a ha)
      (∑ j : Fin n, a ((pivotCoord a ha).succAbove j) * y j) y
  map_add' y₁ y₂ := by
    ext i
    refine Fin.succAboveCases (pivotCoord a ha) ?_ (fun _ => by simp) i
    simp only [Fin.insertNth_apply_same, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c y := by
    ext i
    refine Fin.succAboveCases (pivotCoord a ha) ?_ (fun _ => by
      simp only [Fin.insertNth_apply_succAbove, RingHom.id_apply, Pi.smul_apply]) i
    simp only [Fin.insertNth_apply_same, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private noncomputable def hyperplaneProj {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x j := x ((pivotCoord a ha).succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def hyperplaneEmb {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (b : ZMod 2) (y : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  Pi.single (pivotCoord a ha) b + hyperplaneLin a ha y

private theorem hyperplaneLin_dot {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (y : Fin n → ZMod 2) : (∑ i : Fin (n + 1), a i * hyperplaneLin a ha y i) = 0 := by
  rw [Fin.sum_univ_succAbove _ (pivotCoord a ha)]
  simp only [hyperplaneLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, pivotCoord_spec a ha, one_mul, CharTwo.add_self_eq_zero]

private theorem hyperplaneEmb_dot {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (b : ZMod 2) (y : Fin n → ZMod 2) :
    (∑ i : Fin (n + 1), a i * hyperplaneEmb a ha b y i) = b := by
  simp only [hyperplaneEmb, Pi.add_apply, mul_add, sum_add_distrib, hyperplaneLin_dot, add_zero]
  rw [sum_eq_single (pivotCoord a ha)]
  · simp [pivotCoord_spec a ha]
  · intro i _ hi; simp [hi]
  · simp

private theorem hyperplaneLin_succAbove {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (y : Fin n → ZMod 2) (j : Fin n) :
    hyperplaneLin a ha y ((pivotCoord a ha).succAbove j) = y j := by
  simp [hyperplaneLin]

private theorem hyperplaneEmb_succAbove {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (b : ZMod 2) (y : Fin n → ZMod 2) (j : Fin n) :
    hyperplaneEmb a ha b y ((pivotCoord a ha).succAbove j) = y j := by
  simp only [hyperplaneEmb, Pi.add_apply, hyperplaneLin_succAbove,
    Pi.single_eq_of_ne (Fin.succAbove_ne _ _), zero_add]

private theorem hyperplaneLin_eq_self {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    {x : Fin (n + 1) → ZMod 2} (hx : (∑ i, a i * x i) = 0) :
    hyperplaneLin a ha (hyperplaneProj a ha x) = x := by
  ext i
  refine Fin.succAboveCases (pivotCoord a ha) ?_ (fun j => hyperplaneLin_succAbove a ha _ j) i
  simp only [hyperplaneLin, hyperplaneProj, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.insertNth_apply_same]
  rw [Fin.sum_univ_succAbove _ (pivotCoord a ha), pivotCoord_spec a ha, one_mul] at hx
  exact (CharTwo.add_eq_zero.mp hx).symm

private theorem hyperplaneEmb_eq_self {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (b : ZMod 2) {x : Fin (n + 1) → ZMod 2} (hx : (∑ i, a i * x i) = b) :
    hyperplaneEmb a ha b (hyperplaneProj a ha x) = x := by
  ext i
  refine Fin.succAboveCases (pivotCoord a ha) ?_ (fun j => hyperplaneEmb_succAbove a ha b _ j) i
  simp only [hyperplaneEmb, Pi.add_apply, Pi.single_eq_same, hyperplaneLin, hyperplaneProj,
    LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_same]
  rw [Fin.sum_univ_succAbove _ (pivotCoord a ha), pivotCoord_spec a ha, one_mul] at hx
  have hadd := congrArg (· + ∑ j : Fin n, a ((pivotCoord a ha).succAbove j) *
    x ((pivotCoord a ha).succAbove j)) hx
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
  exact hadd.symm

private theorem hyperplaneLin_injective {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    Injective (hyperplaneLin a ha) := fun _ _ h => funext fun j => by
  simpa only [hyperplaneLin_succAbove] using congrFun h ((pivotCoord a ha).succAbove j)

private theorem hyperplaneEmb_injective {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (b : ZMod 2) : Injective (hyperplaneEmb a ha b) := fun _ _ h => funext fun j => by
  simpa only [hyperplaneEmb_succAbove] using congrFun h ((pivotCoord a ha).succAbove j)

private theorem card_nonzero_vec (n : ℕ) :
    Fintype.card {a : Fin n → ZMod 2 // a ≠ 0} = 2 ^ n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Fintype.card_unique]

private theorem card_hyperplanes (n : ℕ) :
    Fintype.card ({a : Fin n → ZMod 2 // a ≠ 0} × ZMod 2) = 2 * (2 ^ n - 1) := by
  rw [Fintype.card_prod, card_nonzero_vec, ZMod.card, mul_comm]

private theorem card_hyperplanes_pos (m : ℕ) :
    (0 : ℝ) < Fintype.card ({a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2) := by
  have hpos : 0 < 2 * (2 ^ (m + 1) - 1) := by
    have := Nat.one_lt_two_pow (Nat.succ_ne_zero m); omega
  rw [card_hyperplanes]; exact_mod_cast hpos

private theorem card_orth_flatFrame {n k : ℕ} (hkn : k ≤ n) (v : FlatFrame n k) :
    #{a : Fin n → ZMod 2 | a ≠ 0 ∧ ∀ j : Fin k, (∑ i, a i * v.val j i) = 0} =
      2 ^ (n - k) - 1 := by
  obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq hkn v.property
  have hbij : #{a : Fin n → ZMod 2 | ∀ j : Fin k, (∑ i, a i * v.val j i) = 0} =
      #{y : Fin n → ZMod 2 | ∀ j : Fin k, y (Fin.castLE hkn j) = 0} := by
    refine card_nbij E (fun a ha => ?_) (fun _ _ _ _ h => E.injective h) fun y hy => ?_
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
      intro j; rw [hE j a]; simpa only [mul_comm] using ha j
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hy
      refine ⟨E.symm y, ?_, LinearEquiv.apply_symm_apply E y⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      intro j; have h0 := hE j (E.symm y); rw [LinearEquiv.apply_symm_apply] at h0
      simpa only [mul_comm, ← h0] using hy j
  have herase : (univ.filter fun a : Fin n → ZMod 2 =>
        a ≠ 0 ∧ ∀ j : Fin k, (∑ i, a i * v.val j i) = 0) =
      (univ.filter fun a : Fin n → ZMod 2 => ∀ j : Fin k, (∑ i, a i * v.val j i) = 0).erase 0 := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_erase]
  rw [herase, card_erase_of_mem (by simp), hbij, card_filter_prefix_eq hkn 0]

private noncomputable def hyperplaneFlatLift {n d : ℕ}
    (y : ({a : Fin (n + 1) → ZMod 2 // a ≠ 0} × ZMod 2) ×
      ((Fin n → ZMod 2) × FlatFrame n (d + 1))) :
    (Fin (n + 1) → ZMod 2) × FlatFrame (n + 1) (d + 1) :=
  (hyperplaneEmb y.1.1.val y.1.1.property y.1.2 y.2.1,
    ⟨fun j => hyperplaneLin y.1.1.val y.1.1.property (y.2.2.val j), fun c hc =>
      y.2.2.property c <| hyperplaneLin_injective y.1.1.val y.1.1.property <| by
        rw [map_zero, map_sum]; simpa only [map_smul] using hc⟩)

private theorem hyperplaneFlatLift_flatSum {n d : ℕ} (f : (Fin (n + 1) → ZMod 2) → ZMod 2)
    (y : ({a : Fin (n + 1) → ZMod 2 // a ≠ 0} × ZMod 2) ×
      ((Fin n → ZMod 2) × FlatFrame n (d + 1))) :
    flatSum (f ∘ hyperplaneEmb y.1.1.val y.1.1.property y.1.2) y.2.1 y.2.2.val =
      flatSum f (hyperplaneFlatLift y).1 (hyperplaneFlatLift y).2.val :=
  sum_congr rfl fun _ _ => congrArg f <| by
    simp only [hyperplaneFlatLift, hyperplaneEmb, map_add, map_sum, map_smul, add_assoc]

private theorem hyperplaneFlatLift_fiber_inj {n d : ℕ}
    {x : (Fin (n + 1) → ZMod 2) × FlatFrame (n + 1) (d + 1)}
    {y₁ y₂ : ({a : Fin (n + 1) → ZMod 2 // a ≠ 0} × ZMod 2) ×
      ((Fin n → ZMod 2) × FlatFrame n (d + 1))}
    (hy₁ : hyperplaneFlatLift y₁ = x) (hy₂ : hyperplaneFlatLift y₂ = x)
    (haEq : y₁.1.1.val = y₂.1.1.val) : y₁ = y₂ := by
  have hx₁ : hyperplaneEmb y₁.1.1.val y₁.1.1.property y₁.1.2 y₁.2.1 = x.1 := congrArg Prod.fst hy₁
  have hx₂ : hyperplaneEmb y₂.1.1.val y₂.1.1.property y₂.1.2 y₂.2.1 = x.1 := congrArg Prod.fst hy₂
  have hbEq : y₁.1.2 = y₂.1.2 := by
    have h1 := hyperplaneEmb_dot y₁.1.1.val y₁.1.1.property y₁.1.2 y₁.2.1
    have h2 := hyperplaneEmb_dot y₂.1.1.val y₂.1.1.property y₂.1.2 y₂.2.1
    rw [hx₁] at h1; rw [hx₂, ← haEq] at h2; exact h1.symm.trans h2
  have hH : y₁.1 = y₂.1 := Prod.ext (Subtype.ext haEq) hbEq
  rcases y₁ with ⟨h₁, ⟨p₁, w₁⟩⟩; rcases y₂ with ⟨h₂, ⟨p₂, w₂⟩⟩
  dsimp only at hH hy₁ hy₂ hx₁ hx₂ ⊢
  subst hH
  have hp : p₁ = p₂ := hyperplaneEmb_injective h₁.1.val h₁.1.property h₁.2 (hx₁.trans hx₂.symm)
  have hw : w₁ = w₂ := Subtype.ext <| funext fun j =>
    hyperplaneLin_injective h₁.1.val h₁.1.property <|
      (congrFun (congrArg (fun q => q.2.val) hy₁) j).trans
        (congrFun (congrArg (fun q => q.2.val) hy₂) j).symm
  rw [hp, hw]

private theorem hyperplaneFlatLift_card_fiber {n d : ℕ} (hdn : d + 1 ≤ n)
    (x : (Fin (n + 1) → ZMod 2) × FlatFrame (n + 1) (d + 1)) :
    #{y : ({a : Fin (n + 1) → ZMod 2 // a ≠ 0} × ZMod 2) ×
      ((Fin n → ZMod 2) × FlatFrame n (d + 1)) | hyperplaneFlatLift y = x} =
      2 ^ (n + 1 - (d + 1)) - 1 := by
  rw [← card_orth_flatFrame (by omega : d + 1 ≤ n + 1) x.2]
  refine card_nbij (fun y => y.1.1.val) ?_
    (fun _ hy₁ _ hy₂ haEq => hyperplaneFlatLift_fiber_inj (mem_filter.1 hy₁).2
      (mem_filter.1 hy₂).2 haEq) ?_
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨y.1.1.property, fun j => ?_⟩
    rw [← congrFun (congrArg (fun p => p.2.val) hy) j]
    exact hyperplaneLin_dot y.1.1.val y.1.1.property (y.2.2.val j)
  · intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha
    let b : ZMod 2 := ∑ i, a i * x.1 i
    let wfun : Fin (d + 1) → Fin n → ZMod 2 := fun j => hyperplaneProj a ha.1 (x.2.val j)
    have hw_lin (j : Fin (d + 1)) := hyperplaneLin_eq_self a ha.1 (ha.2 j)
    have hwFrame : IsFlatFrame wfun := fun c hc => x.2.property c <| by
      calc ∑ j, c j • x.2.val j = ∑ j, c j • hyperplaneLin a ha.1 (wfun j) :=
            sum_congr rfl fun j _ => by rw [hw_lin j]
        _ = hyperplaneLin a ha.1 (∑ j, c j • wfun j) := by rw [map_sum]; simp only [map_smul]
        _ = 0 := by rw [hc, map_zero]
    refine ⟨((⟨a, ha.1⟩, b), (hyperplaneProj a ha.1 x.1, ⟨wfun, hwFrame⟩)),
      mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), rfl⟩
    exact Prod.ext (hyperplaneEmb_eq_self a ha.1 b rfl) (Subtype.ext (funext hw_lin))

private theorem rejProb_succ_eq_expect_hyperplanes {n d : ℕ} (hdn : d + 1 ≤ n)
    (f : (Fin (n + 1) → ZMod 2) → ZMod 2) :
    rejProb (n + 1) d f =
      𝔼 h : {a : Fin (n + 1) → ZMod 2 // a ≠ 0} × ZMod 2,
        rejProb n d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  have : Nonempty (FlatFrame (n + 1) (d + 1)) := nonempty_flatFrame (by omega)
  let H := {a : Fin (n + 1) → ZMod 2 // a ≠ 0} × ZMod 2
  let Y := H × ((Fin n → ZMod 2) × FlatFrame n (d + 1))
  let X := (Fin (n + 1) → ZMod 2) × FlatFrame (n + 1) (d + 1)
  set C : ℕ := 2 ^ (n + 1 - (d + 1)) - 1
  have hCpos : 0 < C := by
    have : 2 ≤ 2 ^ (n + 1 - (d + 1)) :=
      le_trans (by norm_num : 2 = 2 ^ 1).le (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hYcard : Fintype.card Y = C * Fintype.card X := by
    rw [← card_univ (α := Y), card_eq_sum_card_fiberwise (f := hyperplaneFlatLift (d := d))
      (t := (univ : Finset X)) fun _ _ => mem_univ _]
    simp only [hyperplaneFlatLift_card_fiber hdn, sum_const, card_univ, smul_eq_mul, mul_comm, C, X]
  have hYrej : #{y : Y | flatSum (f ∘ hyperplaneEmb y.1.1.val y.1.1.property y.1.2)
        y.2.1 y.2.2.val ≠ 0} = C * #{x : X | flatSum f x.1 x.2.val ≠ 0} := by
    have hfilt : (univ.filter fun y : Y =>
          flatSum (f ∘ hyperplaneEmb y.1.1.val y.1.1.property y.1.2) y.2.1 y.2.2.val ≠ 0) =
        univ.filter fun y : Y => hyperplaneFlatLift y ∈
          univ.filter fun x : X => flatSum f x.1 x.2.val ≠ 0 := by
      ext y; simp only [mem_filter, mem_univ, true_and, hyperplaneFlatLift_flatSum]
    rw [hfilt]
    rw [card_eq_sum_card_fiberwise (f := hyperplaneFlatLift)
      (t := univ.filter fun x : X => flatSum f x.1 x.2.val ≠ 0)
      fun _ hy => mem_coe.2 (mem_filter.1 (mem_coe.1 hy)).2]
    have hfib_sub (x : X) (hx : x ∈ univ.filter fun x : X => flatSum f x.1 x.2.val ≠ 0) :
        #((univ.filter fun y : Y => hyperplaneFlatLift y ∈
            univ.filter fun x : X => flatSum f x.1 x.2.val ≠ 0).filter
          fun y => hyperplaneFlatLift y = x) = C := by
      rw [show C = 2 ^ (n + 1 - (d + 1)) - 1 from rfl, ← hyperplaneFlatLift_card_fiber hdn x]
      congr 1; ext y; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.1 hx).2, h⟩⟩
    rw [sum_congr rfl hfib_sub, sum_const, smul_eq_mul, mul_comm]
  have hsum_Yrej : (#{y : Y | flatSum (f ∘ hyperplaneEmb y.1.1.val y.1.1.property y.1.2)
        y.2.1 y.2.2.val ≠ 0} : ℝ) =
      ∑ h : H, (#{p : (Fin n → ZMod 2) × FlatFrame n (d + 1) |
        flatSum (f ∘ hyperplaneEmb h.1.val h.1.property h.2) p.1 p.2.val ≠ 0} : ℝ) := by
    exact_mod_cast (by simp only [card_filter]; exact Fintype.sum_prod_type _ :
      #{y : Y | flatSum (f ∘ hyperplaneEmb y.1.1.val y.1.1.property y.1.2) y.2.1 y.2.2.val ≠ 0} = _)
  rw [Fintype.expect_eq_sum_div_card]
  simp only [rejProb, div_eq_mul_inv, ← sum_mul, mul_assoc, ← mul_inv]
  rw [← hsum_Yrej, show (Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℝ) *
      Fintype.card ({a : Fin (n + 1) → ZMod 2 // a ≠ 0} × ZMod 2) = Fintype.card Y by
    simp only [Y, H, Fintype.card_prod, Nat.cast_mul, mul_comm],
    show (#{y : Y | flatSum (f ∘ hyperplaneEmb y.1.1.val y.1.1.property y.1.2)
        y.2.1 y.2.2.val ≠ 0} : ℝ) = (C : ℝ) * (#{x : X | flatSum f x.1 x.2.val ≠ 0} : ℝ) by
      exact_mod_cast hYrej,
    show (Fintype.card Y : ℝ) = (C : ℝ) * Fintype.card X by exact_mod_cast hYcard,
    ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (by exact_mod_cast hCpos.ne')]

private theorem monomial_translate_add_mem_lowDegree {n d : ℕ} (uBool : Fin n → Bool)
    {S : Finset (Fin n)} (hS : #S ≤ d + 1) :
    (fun b : Fin n → Bool =>
      BitString.monomial (ZMod 2) S (b + uBool) + BitString.monomial (ZMod 2) S b) ∈
      BitString.lowDegree (ZMod 2) (Fin n) d := by
  have hprod : (fun b : Fin n → Bool => BitString.monomial (ZMod 2) S (b + uBool)) =
      ∑ T ∈ S.powerset,
        (∏ i ∈ S \ T, BitString.bitVal (ZMod 2) (uBool i)) • BitString.monomial (ZMod 2) T := by
    funext b
    simp only [BitString.monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hbit (i : Fin n) : BitString.bitVal (ZMod 2) ((b + uBool) i) =
        BitString.bitVal (ZMod 2) (b i) + BitString.bitVal (ZMod 2) (uBool i) := by
      simp only [Pi.add_apply, Bool.add_eq_xor]
      cases b i <;> cases uBool i <;> simp [BitString.bitVal, CharTwo.add_self_eq_zero]
    simp_rw [hbit]
    rw [prod_add]
    exact sum_congr rfl fun _ _ => by ring
  have hdiff : (fun b : Fin n → Bool =>
        BitString.monomial (ZMod 2) S (b + uBool) + BitString.monomial (ZMod 2) S b) =
      ∑ T ∈ S.powerset.erase S,
        (∏ i ∈ S \ T, BitString.bitVal (ZMod 2) (uBool i)) • BitString.monomial (ZMod 2) T := by
    rw [show (fun b => BitString.monomial (ZMod 2) S (b + uBool) +
          BitString.monomial (ZMod 2) S b) =
        (fun b => BitString.monomial (ZMod 2) S (b + uBool)) + BitString.monomial (ZMod 2) S
        from rfl, hprod, ← add_sum_erase _ _ (mem_powerset_self S)]
    have hSterm : (∏ i ∈ S \ S, BitString.bitVal (ZMod 2) (uBool i)) •
        BitString.monomial (ZMod 2) S = BitString.monomial (ZMod 2) S := by simp
    rw [hSterm, add_right_comm, show BitString.monomial (ZMod 2) S + BitString.monomial (ZMod 2) S =
      0 from funext fun _ => CharTwo.add_self_eq_zero _, zero_add]
  rw [hdiff]
  refine Submodule.sum_mem _ fun T hT =>
    Submodule.smul_mem _ _ (BitString.monomial_mem_lowDegree ?_)
  have := card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨mem_powerset.1 (mem_erase.1 hT).2, (mem_erase.1 hT).1⟩)
  omega

private theorem translate_add_mem_reedMuller {n d : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : f ∈ Code.reedMuller (ZMod 2) n (d + 1))
    (u : Fin n → ZMod 2) :
    (fun x => f (x + u) + f x) ∈ Code.reedMuller (ZMod 2) n d := by
  rw [mem_reedMuller_zmod2_iff_lowDegree] at hf ⊢
  let uBool : Fin n → Bool := vecToBool u
  have hadd (b : Fin n → Bool) : vecOfBool b + u = vecOfBool (b + uBool) := funext fun i => by
    simp only [Pi.add_apply, vecOfBool, boolToZMod2, uBool, vecToBool, zmod2ToBool, Bool.add_eq_xor]
    cases b i <;> rcases ZMod.eq_zero_or_one (u i) with hu | hu <;>
      simp [hu, BitString.bitVal, CharTwo.add_self_eq_zero]
  have hgoal : (fun b : Fin n → Bool => f (vecOfBool b + u) + f (vecOfBool b)) =
      fun b => (fun y => f (vecOfBool y)) (b + uBool) + (fun y => f (vecOfBool y)) b :=
    funext fun b => by rw [hadd b]
  rw [hgoal]
  generalize (fun y => f (vecOfBool y)) = g at hf ⊢
  induction hf using Submodule.span_induction with
  | mem _ hm => obtain ⟨S, hS, rfl⟩ := hm; exact monomial_translate_add_mem_lowDegree uBool hS
  | zero =>
    simp only [Pi.zero_apply, add_zero]
    exact Submodule.zero_mem _
  | add h₁ h₂ _ _ ih₁ ih₂ =>
    rw [show (fun b => (h₁ + h₂) (b + uBool) + (h₁ + h₂) b) =
      (fun b => h₁ (b + uBool) + h₁ b) + (fun b => h₂ (b + uBool) + h₂ b) from
      funext fun _ => by simp only [Pi.add_apply]; abel]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c h _ ih =>
    rw [show (fun b => (c • h) (b + uBool) + (c • h) b) =
      c • (fun b => h (b + uBool) + h b) from
      funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_add]]
    exact Submodule.smul_mem _ c ih

private theorem base_rejProb_eq_one_of_eq {d : ℕ} {f : (Fin (d + 1) → ZMod 2) → ZMod 2}
    (hf : f ∉ Code.reedMuller (ZMod 2) (d + 1) d) : rejProb (d + 1) d f = 1 := by
  have : Nonempty (FlatFrame (d + 1) (d + 1)) := nonempty_flatFrame le_rfl
  have hflat_eq (x₀ : Fin (d + 1) → ZMod 2) (v : FlatFrame (d + 1) (d + 1)) :
      flatSum f x₀ v.val = ∑ x : Fin (d + 1) → ZMod 2, f x := by
    have hinj : Injective (fun c : Fin (d + 1) → ZMod 2 => x₀ + ∑ j, c j • v.val j) := by
      intro c₁ c₂ hEq
      have h1 : (∑ j, c₁ j • v.val j) = ∑ j, c₂ j • v.val j := by
        have hadd := congrArg (x₀ + ·) hEq
        rwa [← add_assoc, ← add_assoc, zmod2_vec_add_self, zero_add, zero_add] at hadd
      have hsub : (∑ j, (c₁ + c₂) j • v.val j) = 0 := by
        simp only [Pi.add_apply, add_smul, sum_add_distrib, h1, zmod2_vec_add_self]
      exact zmod2_vec_eq_of_add_eq_zero (v.property (c₁ + c₂) hsub)
    exact Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)) _ _
      fun _ => rfl
  have hsum_ne : (∑ x : Fin (d + 1) → ZMod 2, f x) ≠ 0 := fun h0 =>
    hf <| (mem_reedMuller_zmod2_iff_forall_flatSum f).2 fun x₀ v => by rw [hflat_eq x₀ v, h0]
  unfold rejProb
  have hall : (univ.filter fun p : (Fin (d + 1) → ZMod 2) × FlatFrame (d + 1) (d + 1) =>
      flatSum f p.1 p.2.val ≠ 0) = univ := by
    ext p; simp only [mem_filter, mem_univ, true_and, iff_true, hflat_eq p.1 p.2]; exact hsum_ne
  rw [hall, card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero)]

private theorem sum_powerset_succAbove_eq {m : ℕ} (f' : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (j : Fin (m + 1)) {T : Finset (Fin (m + 1))} (hjT : j ∉ T) :
    let T' : Finset (Fin m) := T.preimage j.succAbove Fin.succAbove_right_injective.injOn
    (∑ U ∈ T.powerset, f' fun i => if i ∈ U then 1 else 0) =
      ∑ U ∈ T'.powerset, f' (j.insertNth 0 fun r => if r ∈ U then 1 else 0) := by
  intro T'
  have hT'map : T'.map (Fin.succAboveEmb j) = T := by
    ext i
    refine Fin.succAboveCases j (by simp [Fin.succAbove_ne, hjT])
      (fun _ => by simp [T', mem_map, mem_preimage]) i
  refine (sum_nbij (fun U => U.map (Fin.succAboveEmb j))
    (fun _ hU => by rw [← hT'map]; exact mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hU)))
    (fun _ _ _ _ hEq => map_injective _ hEq) ?_ ?_).symm
  · intro U hU
    have hUsub : U ⊆ T := mem_powerset.1 hU
    have hjU : j ∉ U := fun h => hjT (hUsub h)
    refine ⟨U.preimage j.succAbove Fin.succAbove_right_injective.injOn,
      mem_powerset.2 fun _ hr => mem_preimage.2 (hUsub (mem_preimage.1 hr)), ?_⟩
    ext i
    refine Fin.succAboveCases j (by simp [Fin.succAbove_ne, hjU])
      (fun _ => by simp [mem_map, mem_preimage]) i
  · intro U _
    congr 1; ext i
    refine Fin.succAboveCases j ?_ ?_ i
    · simp only [Fin.insertNth_apply_same, mem_map, Fin.succAboveEmb_apply]; symm
      exact ite_eq_right fun ⟨r, _, hEq⟩ => Fin.succAbove_ne j r hEq
    · intro r; simp only [Fin.insertNth_apply_succAbove, mem_map, Fin.succAboveEmb_apply]
      by_cases hr : r ∈ U
      · rw [ite_eq_left hr, ite_eq_left ⟨r, hr, rfl⟩]
      · rw [ite_eq_right hr]; symm
        exact ite_eq_right fun ⟨r', hr', hEq⟩ => hr (Fin.succAbove_right_injective hEq ▸ hr')

private def insertNthZeroLin {m : ℕ} (j : Fin (m + 1)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 1) → ZMod 2) where
  toFun z := j.insertNth (α := fun _ => ZMod 2) 0 z
  map_add' _ _ := funext fun i => Fin.succAboveCases j (by simp) (fun _ => by simp) i
  map_smul' _ _ := funext fun i => Fin.succAboveCases j (by simp)
    (fun _ => by simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, RingHom.id_apply]) i

private theorem mem_reedMuller_of_deg_succ_and_slices {m d : ℕ} (hdm : d + 1 ≤ m)
    {f' : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf'1 : f' ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1))
    (hf'0 : ∀ j : Fin (m + 1),
      (fun z : Fin m → ZMod 2 => f' (j.insertNth 0 z)) ∈ Code.reedMuller (ZMod 2) m d) :
    f' ∈ Code.reedMuller (ZMod 2) (m + 1) d := by
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro T hT
  by_cases hT1 : d + 1 < #T
  · exact (mem_reedMuller_zmod2_iff_subsetMobius.1 hf'1) T hT1
  · have hexj : ∃ j : Fin (m + 1), j ∉ T := by
      by_contra hall
      push Not at hall
      have hc := card_le_card (show (univ : Finset (Fin (m + 1))) ⊆ T from fun j _ => hall j)
      rw [card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨j, hjT⟩ := hexj
    let T' : Finset (Fin m) := T.preimage j.succAbove Fin.succAbove_right_injective.injOn
    have hT'card : #T' = #T := by
      have hmap : T'.map (Fin.succAboveEmb j) = T := by
        ext i
        refine Fin.succAboveCases j (by simp [Fin.succAbove_ne, hjT])
          (fun _ => by simp [T', mem_map, mem_preimage]) i
      rw [← hmap, card_map]
    rw [sum_powerset_succAbove_eq f' j hjT]
    exact (mem_reedMuller_zmod2_iff_subsetMobius.1 (hf'0 j)) T' (by omega)

open scoped Classical in
private theorem card_zero_hyperplanes_lt_of_deg_succ {m d : ℕ} (hdm : d + 1 ≤ m)
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf : f ∉ Code.reedMuller (ZMod 2) (m + 1) d)
    (hf1 : f ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1)) :
    #{a : Fin (m + 1) → ZMod 2 | ∃ ha : a ≠ 0,
      f ∘ hyperplaneEmb a ha 0 ∈ Code.reedMuller (ZMod 2) m d} < 2 ^ m := by
  classical
  set S : Finset (Fin (m + 1) → ZMod 2) :=
    univ.filter fun a => ∃ ha : a ≠ 0, f ∘ hyperplaneEmb a ha 0 ∈ Code.reedMuller (ZMod 2) m d
  by_contra hge
  push Not at hge
  obtain ⟨a, haS, haFrame⟩ := exists_flatFrame_of_card_ge_pow
    (fun h0 => (mem_filter.1 h0).2.1 rfl) hge
  obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq le_rfl haFrame
  let f' : (Fin (m + 1) → ZMod 2) → ZMod 2 := fun y => f (E.symm y)
  have hf'1 : f' ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1) := by
    convert comp_affine_mem_reedMuller hf1 0 E.symm.toLinearMap using 1
    ext y
    simp [f']
  have hf'0 (j : Fin (m + 1)) :
      (fun z : Fin m → ZMod 2 => f' (j.insertNth 0 z)) ∈ Code.reedMuller (ZMod 2) m d := by
    obtain ⟨haj0, hmemj⟩ := (mem_filter.1 (haS j)).2
    convert comp_affine_mem_reedMuller hmemj 0
      ((hyperplaneProj (a j) haj0).comp (E.symm.toLinearMap.comp (insertNthZeroLin j))) using 1
    ext z
    simp only [zero_add, Function.comp_apply, LinearMap.comp_apply, f', insertNthZeroLin,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap]
    have hdot : (∑ i, a j i * E.symm (j.insertNth 0 z) i) = 0 := by
      have h0 := hE j (E.symm (j.insertNth 0 z))
      rw [LinearEquiv.apply_symm_apply] at h0
      simpa only [Fin.castLE_refl, Fin.insertNth_apply_same] using h0.symm
    exact congrArg f (hyperplaneEmb_eq_self (a j) haj0 0 hdot).symm
  have hf'd := mem_reedMuller_of_deg_succ_and_slices hdm hf'1 hf'0
  apply hf
  convert comp_affine_mem_reedMuller hf'd 0 E.toLinearMap using 1
  ext x
  simp [f']

open scoped Classical in
private theorem bad_hyperplanes_ge_of_deg_succ {m d : ℕ} (hdm : d + 1 ≤ m)
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf : f ∉ Code.reedMuller (ZMod 2) (m + 1) d)
    (hf1 : f ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1)) :
    2 ^ (m + 1) - 1 ≤ #{h : {a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2 |
      f ∘ hyperplaneEmb h.1.val h.1.property h.2 ∉ Code.reedMuller (ZMod 2) m d} := by
  classical
  set B := (univ : Finset ({a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2)).filter fun h =>
    f ∘ hyperplaneEmb h.1.val h.1.property h.2 ∉ Code.reedMuller (ZMod 2) m d
  set S : Finset (Fin (m + 1) → ZMod 2) :=
    univ.filter fun a => ∃ ha : a ≠ 0, f ∘ hyperplaneEmb a ha 0 ∈ Code.reedMuller (ZMod 2) m d
  have hS_lt : #S < 2 ^ m := card_zero_hyperplanes_lt_of_deg_succ hdm hf hf1
  have hboth_iff (a : Fin (m + 1) → ZMod 2) (ha : a ≠ 0) :
      f ∘ hyperplaneEmb a ha 0 ∈ Code.reedMuller (ZMod 2) m d ↔
        f ∘ hyperplaneEmb a ha 1 ∈ Code.reedMuller (ZMod 2) m d := by
    have hdiff : (fun y => f (hyperplaneEmb a ha 1 y) + f (hyperplaneEmb a ha 0 y)) ∈
        Code.reedMuller (ZMod 2) m d := by
      have htr := translate_add_mem_reedMuller hf1 (Pi.single (pivotCoord a ha) 1)
      convert comp_affine_mem_reedMuller htr 0 (hyperplaneLin a ha) using 1
      ext y; simp only [zero_add, hyperplaneEmb, Pi.single_zero, add_comm]
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · convert Submodule.add_mem _ hdiff h0 using 1
      ext y
      simp only [Function.comp_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · convert Submodule.add_mem _ h1 hdiff using 1
      ext y
      simp only [Function.comp_apply, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add]
  let T : Finset {a : Fin (m + 1) → ZMod 2 // a ≠ 0} := univ.filter fun a => a.val ∉ S
  have hTsub : T ×ˢ (univ : Finset (ZMod 2)) ⊆ B := by
    rintro ⟨a, b⟩ hab
    simp only [T, B, mem_product, mem_filter, mem_univ, true_and, and_true] at hab ⊢
    have hnot0 : f ∘ hyperplaneEmb a.val a.property 0 ∉ Code.reedMuller (ZMod 2) m d :=
      fun h0 => hab (mem_filter.2 ⟨mem_univ _, ⟨a.property, h0⟩⟩)
    rcases ZMod.eq_zero_or_one b with rfl | rfl
    · exact hnot0
    · exact fun h1 => hnot0 ((hboth_iff a.val a.property).2 h1)
  have hS_le : #{a : {a : Fin (m + 1) → ZMod 2 // a ≠ 0} | a.val ∈ S} ≤ #S :=
    card_le_card_of_injOn Subtype.val (fun _ ha => mem_coe.2 (mem_filter.1 ha).2)
      fun _ _ _ _ h => Subtype.ext h
  have hsumT : #{a : {a : Fin (m + 1) → ZMod 2 // a ≠ 0} | a.val ∈ S} + #T = 2 ^ (m + 1) - 1 := by
    have h := card_filter_add_card_filter_not
      (s := (univ : Finset {a : Fin (m + 1) → ZMod 2 // a ≠ 0})) (fun a => a.val ∈ S)
    rwa [card_univ, card_nonzero_vec] at h
  have hBcard : 2 * #T ≤ #B := by
    have hle := card_le_card hTsub
    rwa [card_product, card_univ, ZMod.card, mul_comm] at hle
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  omega

open scoped Classical in
private theorem bad_hyperplanes_ge_of_not_deg_succ {m d : ℕ}
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf1 : f ∉ Code.reedMuller (ZMod 2) (m + 1) (d + 1)) :
    2 ^ (m + 1) - 1 ≤ #{h : {a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2 |
      f ∘ hyperplaneEmb h.1.val h.1.property h.2 ∉ Code.reedMuller (ZMod 2) m d} := by
  classical
  set B := (univ : Finset ({a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2)).filter fun h =>
    f ∘ hyperplaneEmb h.1.val h.1.property h.2 ∉ Code.reedMuller (ZMod 2) m d
  have hexB (a : {a : Fin (m + 1) → ZMod 2 // a ≠ 0}) : ∃ b : ZMod 2, (a, b) ∈ B := by
    by_contra hnone; push Not at hnone
    have h0 : f ∘ hyperplaneEmb a.val a.property 0 ∈ Code.reedMuller (ZMod 2) m d := by
      simpa only [B, mem_filter, mem_univ, true_and, not_not] using hnone 0
    have h1 : f ∘ hyperplaneEmb a.val a.property 1 ∈ Code.reedMuller (ZMod 2) m d := by
      simpa only [B, mem_filter, mem_univ, true_and, not_not] using hnone 1
    let P₀ : (Fin (m + 1) → ZMod 2) → ZMod 2 :=
      fun x => (f ∘ hyperplaneEmb a.val a.property 0) (hyperplaneProj a.val a.property x)
    let P₁ : (Fin (m + 1) → ZMod 2) → ZMod 2 :=
      fun x => (f ∘ hyperplaneEmb a.val a.property 1) (hyperplaneProj a.val a.property x)
    have hP₀ : P₀ ∈ Code.reedMuller (ZMod 2) (m + 1) d := by
      convert comp_affine_mem_reedMuller h0 0 (hyperplaneProj a.val a.property) using 1
      ext x; simp [P₀]
    have hP₁ : P₁ ∈ Code.reedMuller (ZMod 2) (m + 1) d := by
      convert comp_affine_mem_reedMuller h1 0 (hyperplaneProj a.val a.property) using 1
      ext x; simp [P₁]
    let L : (Fin (m + 1) → ZMod 2) → ZMod 2 := fun x => ∑ i, a.val i * x i
    have hL : L ∈ Code.reedMuller (ZMod 2) (m + 1) 1 :=
      Code.mem_reedMuller.2 ⟨∑ i, MvPolynomial.C (a.val i) * MvPolynomial.X i,
        totalDegree_sum_le _ _ 1 fun i _ => (MvPolynomial.totalDegree_mul _ _).trans <| by
          rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X i).le,
        funext fun x => by simp [L, map_sum, map_mul]⟩
    have hf_eq : f = P₀ + L * (P₀ + P₁) := funext fun x => by
      simp only [Pi.add_apply, Pi.mul_apply, P₀, P₁, L, Function.comp_apply]
      rcases ZMod.eq_zero_or_one (∑ i, a.val i * x i) with hx0 | hx1
      · rw [hx0, zero_mul, add_zero, hyperplaneEmb_eq_self a.val a.property 0 hx0]
      · rw [hx1, one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
          hyperplaneEmb_eq_self a.val a.property 1 hx1]
    apply hf1; rw [hf_eq, mem_reedMuller_zmod2_iff_lowDegree]
    have hmul := BitString.mul_mem_lowDegree (mem_reedMuller_zmod2_iff_lowDegree.1 hL)
      (Submodule.add_mem _ (mem_reedMuller_zmod2_iff_lowDegree.1 hP₀)
        (mem_reedMuller_zmod2_iff_lowDegree.1 hP₁))
    rw [Nat.add_comm 1 d] at hmul
    exact Submodule.add_mem _ (BitString.lowDegree_mono (Nat.le_succ d)
      (mem_reedMuller_zmod2_iff_lowDegree.1 hP₀)) hmul
  rw [← card_nonzero_vec (m + 1), ← card_univ]
  exact card_le_card_of_injOn (fun a => (a, Classical.choose (hexB a)))
    (fun a _ => mem_coe.2 (Classical.choose_spec (hexB a))) fun _ _ _ _ h => congrArg Prod.fst h

private theorem base_rejProb_ge {n d : ℕ} (hdn : d + 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : f ∉ Code.reedMuller (ZMod 2) n d) :
    (2 : ℝ) ^ ((d + 1 : ℤ) - n) ≤ rejProb n d f := by
  classical
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hbase : m = d
    · subst m
      rw [base_rejProb_eq_one_of_eq hf, show (d + 1 : ℤ) - ((d + 1 : ℕ) : ℤ) = 0 by omega,
        zpow_zero]
    · have hdm : d + 1 ≤ m := by omega
      rw [rejProb_succ_eq_expect_hyperplanes hdm]
      let H := {a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2
      set B : Finset H := univ.filter fun h =>
        f ∘ hyperplaneEmb h.1.val h.1.property h.2 ∉ Code.reedMuller (ZMod 2) m d
      have hB_ge : 2 ^ (m + 1) - 1 ≤ #B := by
        by_cases hf1 : f ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1)
        · exact bad_hyperplanes_ge_of_deg_succ hdm hf hf1
        · exact bad_hyperplanes_ge_of_not_deg_succ hf1
      have hB_sum : (#B : ℝ) * (2 : ℝ) ^ ((d + 1 : ℤ) - m) ≤
          ∑ h : H, rejProb m d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) :=
        calc (#B : ℝ) * (2 : ℝ) ^ ((d + 1 : ℤ) - m) = ∑ _h ∈ B, (2 : ℝ) ^ ((d + 1 : ℤ) - m) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ h ∈ B, rejProb m d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) :=
              sum_le_sum fun h hh => ih hdm (mem_filter.1 hh).2
          _ ≤ ∑ h : H, rejProb m d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) :=
              sum_le_univ_sum_of_nonneg fun _ => rejProb_nonneg _ _ _
      rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (card_hyperplanes_pos m)]
      calc (2 : ℝ) ^ ((d + 1 : ℤ) - ↑(m + 1)) * Fintype.card H
          = (2 : ℝ) ^ ((d + 1 : ℤ) - ↑(m + 1)) * (2 * ((2 ^ (m + 1) - 1 : ℕ) : ℝ)) := by
            rw [card_hyperplanes, Nat.cast_mul, Nat.cast_ofNat]
        _ = ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((d + 1 : ℤ) - m) := by
            rw [mul_comm (2 : ℝ), ← mul_assoc, mul_comm _ ((2 ^ (m + 1) - 1 : ℕ) : ℝ), mul_assoc]
            congr 1
            rw [show (2 : ℝ) ^ ((d + 1 : ℤ) - ↑(m + 1)) * 2 =
                (2 : ℝ) ^ (((d + 1 : ℤ) - ↑(m + 1)) + 1) by
                  rw [zpow_add₀ (by norm_num), zpow_one]]
            congr 1; omega
        _ ≤ (#B : ℝ) * (2 : ℝ) ^ ((d + 1 : ℤ) - m) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hB_ge) (by positivity)
        _ ≤ _ := hB_sum

private theorem bkssz_bad_hyperplane_mem {m d : ℕ} {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (b : ZMod 2) (a : {a : Fin (m + 1) → ZMod 2 // a ≠ 0})
    (hab : relDistRM m d (f ∘ hyperplaneEmb a.val a.property b) ≤ (2 : ℝ) ^ (-(d + 5 : ℤ))) :
    ∃ P ∈ Code.reedMuller (ZMod 2) (m + 1) d,
      (#{x : Fin (m + 1) → ZMod 2 | (∑ i, a.val i * x i) = b ∧ f x ≠ P x} : ℝ) ≤
        (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ ((m + 1) - 1) := by
  obtain ⟨P₀, hP₀mem, hP₀dist⟩ :=
    exists_closest_reedMuller (n := m) (d := d) (f ∘ hyperplaneEmb a.val a.property b)
  let P : (Fin (m + 1) → ZMod 2) → ZMod 2 := fun x => P₀ (hyperplaneProj a.val a.property x)
  have hPmem : P ∈ Code.reedMuller (ZMod 2) (m + 1) d := by
    convert comp_affine_mem_reedMuller hP₀mem 0 (hyperplaneProj a.val a.property) using 1
    ext x; simp [P]
  refine ⟨P, hPmem, ?_⟩
  have hcard_eq : #{x : Fin (m + 1) → ZMod 2 | (∑ i, a.val i * x i) = b ∧ f x ≠ P x} =
      hammingDist (f ∘ hyperplaneEmb a.val a.property b) P₀ := by
    rw [hammingDist]
    refine (card_nbij (hyperplaneEmb a.val a.property b) ?_
      (fun _ _ _ _ hEq => hyperplaneEmb_injective a.val a.property b hEq) ?_).symm
    · intro y hy
      simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp_apply] at hy ⊢
      refine ⟨hyperplaneEmb_dot a.val a.property b y, ?_⟩
      have hPy : P (hyperplaneEmb a.val a.property b y) = P₀ y := by
        simp only [P, hyperplaneProj, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; ext j; exact hyperplaneEmb_succAbove a.val a.property b y j
      rwa [hPy]
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
      refine ⟨hyperplaneProj a.val a.property x, ?_, hyperplaneEmb_eq_self a.val a.property b hx.1⟩
      simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp_apply]
      rw [hyperplaneEmb_eq_self a.val a.property b hx.1]; exact hx.2
  rw [hcard_eq, Nat.add_sub_cancel]
  exact (div_le_iff₀ (by positivity)).1 (hP₀dist ▸ hab)

open scoped Classical in
private theorem bkssz_bad_hyperplanes_frac_le {m d : ℕ} (hdm : d + 6 ≤ m)
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM (m + 1) d f) :
    let H := {a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2
    let Bad : Finset H := univ.filter fun h =>
      relDistRM m d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) ≤ (2 : ℝ) ^ (-(d + 5 : ℤ))
    (#Bad : ℝ) / Fintype.card H ≤ (2 : ℝ) ^ ((d + 5 : ℤ) - ↑(m + 1)) := by
  intro H Bad
  have hbad_b (b : ZMod 2) : #{a : {a : Fin (m + 1) → ZMod 2 // a ≠ 0} | (a, b) ∈ Bad} <
      2 ^ (d + 5) :=
    (card_le_card_of_injOn Subtype.val (fun a ha => mem_coe.2 <| mem_filter.2 ⟨mem_univ _,
      a.property, bkssz_bad_hyperplane_mem b a (mem_filter.1 (mem_filter.1 ha).2).2⟩)
      fun _ _ _ _ h => Subtype.ext h).trans_lt (card_badHyperplanes_lt (by omega) b hfar)
  have hsplit : #Bad =
      #{a : {a : Fin (m + 1) → ZMod 2 // a ≠ 0} | (a, (0 : ZMod 2)) ∈ Bad} +
      #{a : {a : Fin (m + 1) → ZMod 2 // a ≠ 0} | (a, (1 : ZMod 2)) ∈ Bad} := by
    have hBadSum : #Bad = ∑ h : H, if h ∈ Bad then 1 else 0 := by rw [← card_filter]; simp
    rw [hBadSum, Fintype.sum_prod_type_right]
    have hz2 (F : ZMod 2 → ℕ) : (∑ b : ZMod 2, F b) = F 0 + F 1 := by
      rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair zero_ne_one]
    rw [hz2]; simp only [card_filter]
  have hBad_card : #Bad ≤ 2 * (2 ^ (d + 5) - 1) := by have := hbad_b 0; have := hbad_b 1; omega
  rw [div_le_iff₀ (card_hyperplanes_pos m)]
  have hu_eq : (2 : ℝ) ^ ((d + 5 : ℤ) - ↑(m + 1)) = (2 : ℝ) ^ (d + 5) / (2 : ℝ) ^ (m + 1) := by
    rw [show (d + 5 : ℤ) - ↑(m + 1) = ((d + 5 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) by omega,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have h2m1_ge1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by norm_num)
  have h2d5_ge1 : 1 ≤ 2 ^ (d + 5) := Nat.one_le_pow _ 2 (by norm_num)
  have hpow_le : 2 ^ (d + 5) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBad_r : (#Bad : ℝ) ≤ 2 * ((2 : ℝ) ^ (d + 5) - 1) := by
    have hraw : (#Bad : ℝ) ≤ 2 * ((2 ^ (d + 5) - 1 : ℕ) : ℝ) := by exact_mod_cast hBad_card
    rwa [Nat.cast_sub h2d5_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hraw
  rw [hu_eq, card_hyperplanes, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h2m1_ge1, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  refine hBad_r.trans (sub_nonneg.1 ?_)
  have heq : (2 : ℝ) ^ (d + 5) / (2 : ℝ) ^ (m + 1) * (2 * ((2 : ℝ) ^ (m + 1) - 1)) -
      2 * ((2 : ℝ) ^ (d + 5) - 1) =
      2 * ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (d + 5)) / (2 : ℝ) ^ (m + 1) := by field_simp; ring
  rw [heq]
  exact div_nonneg (by cast_linarith) (by positivity)

private theorem bkssz_good_hyperplane_rejProb_ge {m d : ℕ} (hdm : d + 1 ≤ m)
    {g : (Fin m → ZMod 2) → ZMod 2} {u : ℝ} (hu_le : u ≤ 1 / 4)
    (h4u : 4 * u = (2 : ℝ) ^ ((d + 6 : ℤ) - ↑m))
    (hih : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM m d g →
      (1 / 64 : ℝ) * (1 + (2 : ℝ) ^ ((d + 6 : ℤ) - ↑m)) ≤ rejProb m d g)
    (hgood : (2 : ℝ) ^ (-(d + 5 : ℤ)) < relDistRM m d g) :
    (1 / 64 : ℝ) * (1 + 4 * u) ≤ rejProb m d g := by
  by_cases hfar_h : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM m d g
  · rw [h4u]; exact hih hfar_h
  · push Not at hfar_h
    have hbonf := bonferroni_rejProb_ge hdm g
      (hfar_h.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
    have h132 : (1 / 32 : ℝ) ≤ (2 : ℝ) ^ d * relDistRM m d g := by
      have hmul : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d + 5 : ℤ)) = 1 / 32 := by
        rw [← zpow_natCast (2 : ℝ) d, ← zpow_add₀ (by norm_num),
          show (d : ℤ) + -(d + 5 : ℤ) = -5 by omega]; norm_num
      exact hmul.symm.trans_le (mul_le_mul_of_nonneg_left hgood.le (by positivity))
    exact (by linarith : (1 / 64 : ℝ) * (1 + 4 * u) ≤ 1 / 32).trans (h132.trans hbonf)

private theorem bkssz_far_rejProb_ge {n d : ℕ} (hdn : d + 6 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f) :
    (1 / 64 : ℝ) * (1 + (2 : ℝ) ^ ((d + 6 : ℤ) - n)) ≤ rejProb n d f := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = d + 6 + k := ⟨n - (d + 6), by omega⟩
  clear hdn
  induction k with
  | zero =>
    have hfnot : f ∉ Code.reedMuller (ZMod 2) (d + 6 + 0) d := fun hf => by
      rw [(relDistRM_eq_zero_iff f).2 hf] at hfar
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(d + 3 : ℤ)) by positivity]
    have hbase := base_rejProb_ge (n := d + 6 + 0) (d := d) (by omega) hfnot
    rw [show (d + 6 : ℤ) - ↑(d + 6 + 0) = 0 by omega, zpow_zero]
    rw [show (d + 1 : ℤ) - ↑(d + 6 + 0) = -5 by omega] at hbase
    norm_num at hbase ⊢; exact hbase
  | succ k ih =>
    set m := d + 6 + k
    change (1 / 64 : ℝ) * (1 + (2 : ℝ) ^ ((d + 6 : ℤ) - ↑(m + 1))) ≤ rejProb (m + 1) d f
    rw [rejProb_succ_eq_expect_hyperplanes (by omega : d + 1 ≤ m)]
    let H := {a : Fin (m + 1) → ZMod 2 // a ≠ 0} × ZMod 2
    set Bad : Finset H := univ.filter fun h =>
      relDistRM m d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) ≤ (2 : ℝ) ^ (-(d + 5 : ℤ))
    set u : ℝ := (2 : ℝ) ^ ((d + 5 : ℤ) - ↑(m + 1))
    have hu_le : u ≤ 1 / 4 := (zpow_le_zpow_right₀ (by norm_num) (by omega :
      (d + 5 : ℤ) - ↑(m + 1) ≤ -2)).trans_eq (by norm_num)
    have h4u : 4 * u = (2 : ℝ) ^ ((d + 6 : ℤ) - ↑m) := by
      simp only [u]; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        show (2 : ℤ) + ((d + 5 : ℤ) - ↑(m + 1)) = (d + 6 : ℤ) - ↑m by omega]
    have h2u : 2 * u = (2 : ℝ) ^ ((d + 6 : ℤ) - ↑(m + 1)) := by
      simp only [u]; rw [← zpow_one_add₀ (by norm_num),
        show (1 : ℤ) + ((d + 5 : ℤ) - ↑(m + 1)) = (d + 6 : ℤ) - ↑(m + 1) by omega]
    have hH_pos : (0 : ℝ) < Fintype.card H := card_hyperplanes_pos m
    have hgood_frac : 1 - u ≤ (#(univ \ Bad) : ℝ) / Fintype.card H := by
      have hcard_sdiff : #(univ \ Bad) + #Bad = Fintype.card H := by
        rw [card_sdiff_of_subset (subset_univ Bad), card_univ,
          Nat.sub_add_cancel (by simpa only [card_univ] using card_le_univ Bad)]
      have h1 : (#(univ \ Bad) : ℝ) / Fintype.card H = 1 - (#Bad : ℝ) / Fintype.card H := by
        rw [eq_sub_iff_add_eq, ← add_div, show (#(univ \ Bad) : ℝ) + (#Bad : ℝ) = Fintype.card H
          by exact_mod_cast hcard_sdiff, div_self hH_pos.ne']
      linarith [bkssz_bad_hyperplanes_frac_le (by omega : d + 6 ≤ m) hfar]
    have hexp_ge : (#(univ \ Bad) : ℝ) / Fintype.card H * ((1 / 64 : ℝ) * (1 + 4 * u)) ≤
        𝔼 h : H, rejProb m d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) := by
      rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hH_pos.le
      calc (#(univ \ Bad) : ℝ) * ((1 / 64 : ℝ) * (1 + 4 * u))
          = ∑ _h ∈ univ \ Bad, (1 / 64 : ℝ) * (1 + 4 * u) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ univ \ Bad, rejProb m d (f ∘ hyperplaneEmb h.1.val h.1.property h.2) :=
            sum_le_sum fun h hh => bkssz_good_hyperplane_rejProb_ge (by omega) hu_le h4u ih
              (by simpa only [Bad, mem_sdiff, mem_filter, mem_univ, true_and, not_le] using hh)
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => rejProb_nonneg _ _ _
    rw [← h2u]
    exact (by nlinarith [show 0 < u by positivity] :
      (1 / 64 : ℝ) * (1 + 2 * u) ≤ (1 - u) * ((1 / 64 : ℝ) * (1 + 4 * u))).trans
      ((mul_le_mul_of_nonneg_right hgood_frac (by positivity)).trans hexp_ge)

private theorem bkssz_rmFlatTest_single_sound {n d : ℕ} (hdn : d + 1 ≤ n)
    (g : (Fin n → Bool) → Bool) :
    min ((2 : ℝ) ^ d * relDistRM n d (ofBoolTable g)) (1 / 64) ≤
      1 - (rmFlatTest n d).acceptProb g := by
  rw [one_sub_acceptProb_rmFlatTest hdn g]
  set f := ofBoolTable g
  by_cases hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f
  · refine (min_le_right _ _).trans ?_
    by_cases h6 : d + 6 ≤ n
    · linarith [bkssz_far_rejProb_ge h6 hfar,
        show (0 : ℝ) ≤ (2 : ℝ) ^ ((d + 6 : ℤ) - n) by positivity]
    · have hfnot : f ∉ Code.reedMuller (ZMod 2) n d := fun hf => by
        rw [(relDistRM_eq_zero_iff f).2 hf] at hfar
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(d + 3 : ℤ)) by positivity]
      have h132 : (1 / 64 : ℝ) ≤ (2 : ℝ) ^ ((d + 1 : ℤ) - n) :=
        (by norm_num : (1 / 64 : ℝ) ≤ (2 : ℝ) ^ (-5 : ℤ)).trans
          (zpow_le_zpow_right₀ (by norm_num) (by omega))
      exact h132.trans (base_rejProb_ge hdn hfnot)
  · push Not at hfar
    exact (min_le_left _ _).trans (bonferroni_rejProb_ge hdn f
      (hfar.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))))

private theorem bkssz_rmFlatTest_amplify {n d : ℕ} (hdn : d + 1 ≤ n)
    (g : (Fin n → Bool) → Bool) {ε : ℝ} (hε : 0 < ε) (hdist : ε ≤ relDistRM n d (ofBoolTable g)) :
    let k := max ⌈2 / ((2 : ℝ) ^ d * ε)⌉₊ 128
    ((rmFlatTest n d).repeatAll k).acceptProb g ≤ 1 / 3 := by
  intro k
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  set p : ℝ := 1 - (rmFlatTest n d).acceptProb g
  have hp_le1 : p ≤ 1 := by linarith [(rmFlatTest n d).acceptProb_nonneg g]
  have hp_ge : min ((2 : ℝ) ^ d * ε) (1 / 64) ≤ p :=
    (min_le_min_right (1 / 64) (mul_le_mul_of_nonneg_left hdist (by positivity))).trans
      (bkssz_rmFlatTest_single_sound hdn g)
  have hp_nn : 0 ≤ p := (le_min (by positivity) (by norm_num)).trans hp_ge
  have hkp : (2 : ℝ) ≤ (k : ℝ) * p := by
    rcases le_total ((2 : ℝ) ^ d * ε) (1 / 64) with hle | hle
    · have hp1 : (2 : ℝ) ^ d * ε ≤ p := (min_eq_left hle).symm ▸ hp_ge
      have hk1 : 2 / ((2 : ℝ) ^ d * ε) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ 128))
      calc (2 : ℝ) = (2 / ((2 : ℝ) ^ d * ε)) * ((2 : ℝ) ^ d * ε) := by field_simp
        _ ≤ (k : ℝ) * p := mul_le_mul hk1 hp1 (by positivity) (Nat.cast_nonneg k)
    · have hp1 : (1 / 64 : ℝ) ≤ p := (min_eq_right hle).symm ▸ hp_ge
      have hk1 : 128 ≤ k := le_max_right _ 128
      cast_nlinarith
  rw [PCP.LocalTest.acceptProb_repeatAll, show (rmFlatTest n d).acceptProb g = 1 - p by simp [p]]
  exact (Real.one_sub_pow_le_one_div_one_add_mul hp_nn hp_le1 k).trans
    ((div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith))

/-- **BKSSZ universal-constant `1 / 64` soundness and `O(1 / ε + 2 ^ d)` tester** (`k` repeated
trials of `rmFlatTest n d`, bounding both the query-index cardinality and the image of `query r` for
every random choice `r` by `4 / ε + 256 * 2 ^ d`)
[BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
theorem bkssz_rmFlatTest_complete_and_sound {n d : ℕ} (hdn : d + 1 ≤ n) :
    (∀ g : (Fin n → Bool) → Bool, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d →
      ∀ k : ℕ, ((rmFlatTest n d).repeatAll k).acceptProb g = 1) ∧
    (∀ g : (Fin n → Bool) → Bool,
      min ((2 : ℝ) ^ d * relDistRM n d (ofBoolTable g)) (1 / 64) ≤
        1 - (rmFlatTest n d).acceptProb g) ∧
    (∀ g : (Fin n → Bool) → Bool, ∀ ε : ℝ, 0 < ε → ε ≤ relDistRM n d (ofBoolTable g) →
      let k := max ⌈2 / ((2 : ℝ) ^ d * ε)⌉₊ 128
      ((rmFlatTest n d).repeatAll k).acceptProb g ≤ 1 / 3) ∧
    (∀ ε : ℝ, 0 < ε →
      let k := max ⌈2 / ((2 : ℝ) ^ d * ε)⌉₊ 128
      (fun {P R Q Γ : Type} [Fintype Q] (_ : PCP.LocalTest P R Q Γ) => (Fintype.card Q : ℝ))
          ((rmFlatTest n d).repeatAll k) ≤ 4 / ε + 256 * (2 : ℝ) ^ d ∧
      ∀ r, (#(univ.image (((rmFlatTest n d).repeatAll k).query r)) : ℝ) ≤
          4 / ε + 256 * (2 : ℝ) ^ d) := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  refine ⟨fun g hg k => ?_, bkssz_rmFlatTest_single_sound hdn,
    fun g _ hε hdist => bkssz_rmFlatTest_amplify hdn g hε hdist, fun ε hε => ?_⟩
  · rw [PCP.LocalTest.acceptProb_repeatAll]
    have h1 : (rmFlatTest n d).acceptProb g = 1 :=
      (PCP.LocalTest.acceptProb_eq_one_iff _).2 fun r =>
        (passes_rmFlatTest_iff n d g r).2 ((mem_reedMuller_zmod2_iff_forall_flatSum _).1 hg r.1 r.2)
    rw [h1, one_pow]
  · intro k
    have hcard : (Fintype.card (Fin k × (Fin (d + 1) → ZMod 2)) : ℝ) =
        (k : ℝ) * (2 * (2 : ℝ) ^ d) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        pow_succ']
      push_cast
      ring
    have hk_le : (k : ℝ) ≤ 2 / ((2 : ℝ) ^ d * ε) + 128 := by
      dsimp only [k]
      rw [Nat.cast_max]
      exact max_le
        ((Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith))
        (by norm_num; positivity)
    have hQ_le :
        (Fintype.card (Fin k × (Fin (d + 1) → ZMod 2)) : ℝ) ≤ 4 / ε + 256 * (2 : ℝ) ^ d := by
      rw [hcard]
      calc (k : ℝ) * (2 * (2 : ℝ) ^ d)
          ≤ (2 / ((2 : ℝ) ^ d * ε) + 128) * (2 * (2 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 4 / ε + 256 * (2 : ℝ) ^ d := by
            have hd_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
            field_simp [hd_ne]
            ring
    refine ⟨hQ_le, fun r => ?_⟩
    exact (Nat.cast_le.mpr (card_image_le.trans_eq card_univ)).trans hQ_le

end Cslib.PropertyTesting.ReedMuller
