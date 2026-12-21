/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation.LinearProbing
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# Boolean Affine Hashing: Exact `3`-Wise Independence and `Ω(log₂ m)` Linear-Probing Lower Bound

Zero-`Real`, exact integer counting proof that `3`-wise independent hashing fails to achieve
constant expected linear-probing cost (cf. [PatrascuThorup2010], sharpness counterpart to
[PaghPaghRuzic2009]):

1. **Exact `3`-wise independence** (`affineBitHash_threeWise`): over `AffineSeed b` (random
   `b × b` Boolean matrix and `b`-bit shift), `affineBitHash b` has exact uniform `3`-tuple fibers
   into `Fin (2 ^ b)`.
2. **Explicit `3 / 4`-load key set** (`threeQuarterKeyList_spec`): duplicate-free key list of
   size `3 * 2 ^ (b - 2)` omitting `zeroKey b`.
3. **`Ω(log₂ m)` average linear-probing lower bound** (`affineBitHash_linearProbing_omega_log`):
   for every `b ≥ 4` (`m = 2 ^ b`, `n = 3 * 2 ^ (b - 2)`), the average unsuccessful probe count on
   `zeroKey b` is at least `1 + (b - 3) / 256`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.AffineSeed`: seed `(matrix, shift)` of the
  Boolean affine hash family.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.boolDot`, `ofBits`, `affineBitHash`:
  Boolean inner product, binary bit decoding into `Fin (2 ^ b)`, and affine hash evaluation.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.threeQuarterKeyList`, `zeroKey`,
  `ThreeQuarterKeyListSpec`: explicit `3 / 4`-load key list, omitted query key, and its named
  specification structure.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.card_affineSeed`: exact cardinality
  `(2 ^ b) ^ b * 2 ^ b` of `AffineSeed b`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.threeQuarterKeyList_spec`: `Nodup`,
  cardinality `3 * 2 ^ (b - 2)`, and absence of `zeroKey b`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.affineBitHash_threeWise`: exact `3`-wise
  independence of `affineBitHash b`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.affineBitHash_linearProbing_omega_log`:
  exact integer average-probe lower bound `1 + (b - 3) / 256` at load `3 / 4`.

## Implementation notes

* `boolToZMod2 : Bool ≃+* ZMod 2` and `vecEquiv b` lift Boolean XOR/AND inner products to
  `ZMod 2` vector-space linear algebra, reducing `3`-wise independence to surjectivity of a
  `2 × b` difference matrix (`affineRowHom_surjective`) and `AddMonoidHom` fiber counting.
* The `Ω(log₂ m)` lower bound partitions bad seeds into pairwise disjoint scale events
  `InBadEvent b k` (`4 ≤ k ≤ b`), represented as a private `Prop`-valued `structure` with named
  fields. At scale `k`, rows `k, …, b - 1` and `k - 2` are linearly independent of `{e₀, e₁}`,
  row `k - 1` falls into the span of rows `k, …, b - 1`, and shift bits `(k - 2, k - 3, k - 4)`
  equal `(1, 0, 0)`.
* Each scale `k` occurs with exact fraction `≥ 2^{-(k + 4)}` (`card_badEvent_ge`, using
  `card_badMatrix_eq` and `prod_indep_ge_half`) and overflows a length-`2 ^ (k - 2)` cyclic
  interval by `2 ^ (k - 3)` keys (`badEvent_overflow_count`), forcing at least `2 ^ (k - 4)`
  skipped probes on `zeroKey b` (`probes_ge_on_badEvent`). Summing over `k ∈ [4, b]` yields
  `(b - 3) / 256` extra probes on average.

## References

* [PaghPaghRuzic2009]
* [PatrascuThorup2010]
-/

assert_not_exists Real
assert_not_exists Complex

public section

open Cslib.ForMathlib.Fintype (card_filter_forall_mem_eq)

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-! ### 1. Boolean Affine Hash Family and `3 / 4`-Load Key Set -/

/-- Seed `(matrix, shift)` of the Boolean affine hash `(Fin b → Bool) → Fin (2 ^ b)`. -/
@[ext] structure AffineSeed (b : ℕ) where
  /-- `b × b` Boolean matrix whose `j`-th row defines the linear part of output bit `j`. -/
  matrix : Fin b → Fin b → Bool
  /-- `b`-bit affine shift vector XORed onto the matrix-vector product. -/
  shift : Fin b → Bool
  deriving DecidableEq

instance (b : ℕ) : Fintype (AffineSeed b) :=
  Fintype.ofEquiv ((Fin b → Fin b → Bool) × (Fin b → Bool))
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.matrix, s.shift), fun _ => rfl, fun _ => rfl⟩

/-- Cardinality of the Boolean affine seed space `AffineSeed b`. -/
@[simp] theorem card_affineSeed (b : ℕ) :
    Fintype.card (AffineSeed b) = (2 ^ b) ^ b * 2 ^ b := by
  let e : AffineSeed b ≃ (Fin b → Fin b → Bool) × (Fin b → Bool) :=
    ⟨fun s => (s.matrix, s.shift), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp

/-- Standard Boolean inner product `⨁_i (a i ∧ x i)` over `Fin b`. -/
@[expose] def boolDot {b : ℕ} (a x : Fin b → Bool) : Bool :=
  (List.finRange b).foldl (fun acc i => xor acc (a i && x i)) false

/-- Binary decoding of `b` bits into `Fin (2 ^ b)`. -/
@[expose] def ofBits {b : ℕ} (f : Fin b → Bool) : Fin (2 ^ b) :=
  ⟨∑ i : Fin b, if f i then 2 ^ i.val else 0, by
    have hbd : ∀ (n : ℕ) (g : Fin n → Bool),
        (∑ i : Fin n, if g i then 2 ^ i.val else 0) < 2 ^ n := by
      intro n
      induction n with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have hlt := ih (fun i => g i.castSucc)
        simp only [Fin.val_castSucc, Fin.val_last]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
          rw [Nat.pow_succ]
          omega
        cases g (Fin.last n) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    exact hbd b f⟩

/-- Boolean affine hash `x ↦ ofBits (fun j => xor (boolDot (s.matrix j) x) (s.shift j))`. -/
@[expose] def affineBitHash (b : ℕ) (s : AffineSeed b) (x : Fin b → Bool) : Fin (2 ^ b) :=
  ofBits fun j : Fin b => xor (boolDot (s.matrix j) x) (s.shift j)

/-- Explicit duplicate-free key list of size `3 * 2 ^ (b - 2)` (load factor `3 / 4 < 1`),
excluding `zeroKey b`. -/
@[expose] def threeQuarterKeyList (b : ℕ) (hb : 2 ≤ b) : List (Fin b → Bool) :=
  (List.finRange (2 ^ b)).filterMap fun idx : Fin (2 ^ b) =>
    let x : Fin b → Bool := fun i => idx.val.testBit i.val
    if x ⟨0, by omega⟩ || x ⟨1, by omega⟩ then some x else none

/-- All-false query key `0 : Fin b → Bool` (absent from `threeQuarterKeyList b hb`). -/
@[expose] def zeroKey (b : ℕ) : Fin b → Bool := fun _ => false

/-- Specification of the explicit `3 / 4`-load key list `threeQuarterKeyList b hb`. -/
structure ThreeQuarterKeyListSpec (b : ℕ) (hb : 2 ≤ b) : Prop where
  /-- The key list contains no duplicate keys. -/
  nodup : (threeQuarterKeyList b hb).Nodup
  /-- The key list has exact cardinality `3 * 2 ^ (b - 2)`. -/
  length_eq : (threeQuarterKeyList b hb).length = 3 * 2 ^ (b - 2)
  /-- The all-false query key `zeroKey b` is absent from the list. -/
  zeroKey_notMem : zeroKey b ∉ threeQuarterKeyList b hb

section BitHelpers

variable {b : ℕ}

private lemma ofBits_eq_equivFin (f : Fin b → Bool) :
    ofBits f = BitString.equivFin b f := by
  apply Fin.ext
  simp only [ofBits, BitString.val_equivFin_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by cases f i <;> simp

private lemma mem_threeQuarterKeyList_iff (hb : 2 ≤ b) (x : Fin b → Bool) :
    x ∈ threeQuarterKeyList b hb ↔ (x ⟨0, by omega⟩ || x ⟨1, by omega⟩) = true := by
  simp only [threeQuarterKeyList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨idx, hsome⟩
    split_ifs at hsome with hc
    · obtain rfl := Option.some.inj hsome
      exact hc
  · intro hx
    refine ⟨BitString.equivFin b x, ?_⟩
    have h0 : (BitString.equivFin b x : ℕ).testBit 0 = x ⟨0, by omega⟩ :=
      BitString.testBit_equivFin x ⟨0, by omega⟩
    have h1 : (BitString.equivFin b x : ℕ).testBit 1 = x ⟨1, by omega⟩ :=
      BitString.testBit_equivFin x ⟨1, by omega⟩
    simp only [h0, h1, hx, ↓reduceIte, Option.some.injEq]
    exact funext (BitString.testBit_equivFin x)

end BitHelpers

/-- `threeQuarterKeyList b hb` is duplicate-free, has length `3 * 2 ^ (b - 2)`, and omits `0`. -/
theorem threeQuarterKeyList_spec (b : ℕ) (hb : 2 ≤ b) :
    ThreeQuarterKeyListSpec b hb := by
  -- Duplicate-freeness follows from injectivity of bit extraction on `Fin (2 ^ b)`.
  have hnodup : (threeQuarterKeyList b hb).Nodup := by
    unfold threeQuarterKeyList
    refine List.Nodup.filterMap ?_ (List.nodup_finRange (2 ^ b))
    intro idx₁ idx₂ x h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ h₂ <;>
      simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h₁ h₂
    refine (BitString.equivFin b).symm.injective (funext fun i => ?_)
    simp only [BitString.equivFin_symm_apply]
    exact congrFun (h₁.trans h₂.symm) i
  have hnot0 : zeroKey b ∉ threeQuarterKeyList b hb := by
    rw [mem_threeQuarterKeyList_iff]
    simp [zeroKey]
  -- Count keys via the complement `B` of keys whose first two bits are both `false`.
  have hlen : (threeQuarterKeyList b hb).length = 3 * 2 ^ (b - 2) := by
    rw [← List.toFinset_card_of_nodup hnodup]
    let A := (threeQuarterKeyList b hb).toFinset
    let S2 : Finset (Fin b) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    let B := Finset.univ.filter fun x : Fin b → Bool => ∀ i ∈ S2, x i = false
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
      have hx1 : (x ⟨0, by omega⟩ || x ⟨1, by omega⟩) = true :=
        (mem_threeQuarterKeyList_iff hb x).mp (List.mem_toFinset.mp hxA)
      have hxB' := (Finset.mem_filter.mp hxB).2
      have h0 : x ⟨0, by omega⟩ = false := hxB' _ (Finset.mem_insert_self _ _)
      have h1 : x ⟨1, by omega⟩ = false :=
        hxB' _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [h0, h1] at hx1
      cases hx1
    have hunion : A ∪ B = Finset.univ := by
      ext x
      rw [Finset.mem_union, List.mem_toFinset, mem_threeQuarterKeyList_iff hb x]
      simp only [B, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, iff_true]
      cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩
      · right
        rintro i (rfl | rfl)
        · exact h0
        · exact h1
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hS2 : S2.card = 2 :=
      Finset.card_pair (Fin.ne_of_val_ne Nat.zero_ne_one)
    have hBcard : B.card = 2 ^ (b - 2) := by
      simpa only [B, Fintype.card_bool, Finset.card_compl, Fintype.card_fin, hS2] using
        card_filter_forall_mem_eq S2 (fun _ => false)
    have htot : A.card + B.card = 2 ^ b := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
      have hb_eq : 2 + (b - 2) = b := Nat.add_sub_cancel' hb
      calc
        2 ^ b = 2 ^ (2 + (b - 2)) := by rw [hb_eq]
        _ = 2 ^ 2 * 2 ^ (b - 2) := Nat.pow_add 2 2 (b - 2)
        _ = 4 * 2 ^ (b - 2) := by ring
    change A.card = 3 * 2 ^ (b - 2)
    omega
  exact ⟨hnodup, hlen, hnot0⟩

/-! ### 2. `ZMod 2` Linear-Algebra Lift and Exact `3`-Wise Independence -/

private def boolToZMod2 : Bool ≃+* ZMod 2 where
  toFun c := if c then 1 else 0
  invFun z := decide (z = 1)
  left_inv c := by cases c <;> decide
  right_inv z := by fin_cases z <;> rfl
  map_mul' c d := by cases c <;> cases d <;> decide
  map_add' c d := by cases c <;> cases d <;> decide

private def vecEquiv (b : ℕ) : (Fin b → Bool) ≃+* (Fin b → ZMod 2) :=
  RingEquiv.piCongrRight fun _ => boolToZMod2

section ZModLift

variable {b : ℕ}

private lemma boolDot_eq_dotProduct (a x : Fin b → Bool) :
    boolDot a x = a ⬝ᵥ x := by
  rw [dotProduct, Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
  rfl

private lemma boolToZMod2_boolDot (a x : Fin b → Bool) :
    boolToZMod2 (boolDot a x) = vecEquiv b a ⬝ᵥ vecEquiv b x := by
  rw [boolDot_eq_dotProduct, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_mul boolToZMod2 (a i) (x i)

private lemma vecEquiv_affineBitHash (s : AffineSeed b) (x : Fin b → Bool) (j : Fin b) :
    vecEquiv b ((BitString.equivFin b).symm (affineBitHash b s x)) j =
      vecEquiv b (s.matrix j) ⬝ᵥ vecEquiv b x + boolToZMod2 (s.shift j) := by
  simp only [affineBitHash, ofBits_eq_equivFin, Equiv.symm_apply_apply]
  change boolToZMod2 (boolDot (s.matrix j) x + s.shift j) = _
  rw [map_add, boolToZMod2_boolDot]

private lemma affineRowHom_surjective {v : Fin 3 → (Fin b → ZMod 2)}
    (hinj : Function.Injective v) :
    Function.Surjective (fun ac : (Fin b → ZMod 2) × ZMod 2 =>
      fun r : Fin 3 => ac.1 ⬝ᵥ v r + ac.2) := by
  intro t
  have hli : LinearIndependent (ZMod 2) ![v 1 - v 0, v 2 - v 0] := by
    refine (LinearIndependent.pair_iff' (sub_ne_zero.mpr (hinj.ne (by decide)))).mpr fun a ha => ?_
    rcases ZMod.eq_zero_or_one a with rfl | rfl
    · rw [zero_smul] at ha
      exact hinj.ne (by decide : (2 : Fin 3) ≠ 0) (sub_eq_zero.mp ha.symm)
    · rw [one_smul] at ha
      exact hinj.ne (by decide : (1 : Fin 3) ≠ 2) (sub_left_inj.mp ha)
  obtain ⟨a, ha⟩ :=
    (LinearIndependent.mulVec_surjective (M := Matrix.of ![v 1 - v 0, v 2 - v 0]) hli)
      ![t 1 - t 0, t 2 - t 0]
  have h1 : a ⬝ᵥ v 1 - a ⬝ᵥ v 0 = t 1 - t 0 := by
    simpa only [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, dotProduct_comm,
      dotProduct_sub] using congrFun ha 0
  have h2 : a ⬝ᵥ v 2 - a ⬝ᵥ v 0 = t 2 - t 0 := by
    simpa only [Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      dotProduct_comm, dotProduct_sub] using congrFun ha 1
  refine ⟨(a, t 0 - a ⬝ᵥ v 0), funext fun r => ?_⟩
  fin_cases r
  · exact add_sub_cancel (a ⬝ᵥ v 0) (t 0)
  · change a ⬝ᵥ v 1 + (t 0 - a ⬝ᵥ v 0) = t 1
    rw [eq_add_of_sub_eq h1]
    ring
  · change a ⬝ᵥ v 2 + (t 0 - a ⬝ᵥ v 0) = t 2
    rw [eq_add_of_sub_eq h2]
    ring

end ZModLift

/-- **Exact `3`-Wise Independence of `affineBitHash b`** (uniform fiber equation). -/
theorem affineBitHash_threeWise (b : ℕ) {x : Fin 3 → (Fin b → Bool)} (hinj : Function.Injective x)
    (y : Fin 3 → Fin (2 ^ b)) :
    (Finset.univ.filter fun s : AffineSeed b =>
      ∀ r : Fin 3, affineBitHash b s (x r) = y r).card * (2 ^ b) ^ 3 =
      Fintype.card (AffineSeed b) := by
  let v : Fin 3 → (Fin b → ZMod 2) := fun r => vecEquiv b (x r)
  have hvinj : Function.Injective v := (vecEquiv b).injective.comp hinj
  -- Model affine hashing on the 3 keys as a surjective `AddMonoidHom` over `ZMod 2`.
  let φ : ((Fin b → Fin b → ZMod 2) × (Fin b → ZMod 2)) →+ (Fin 3 → Fin b → ZMod 2) :=
    { toFun := fun s r j => s.1 j ⬝ᵥ v r + s.2 j
      map_zero' := by
        ext r j
        simp
      map_add' := fun s₁ s₂ => by
        ext r j
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]
        ring }
  have hsurj : Function.Surjective φ := fun target => by
    choose f hf using fun j : Fin b => affineRowHom_surjective hvinj (fun r => target r j)
    exact ⟨(fun j => (f j).1, fun j => (f j).2), funext fun r => funext fun j => congrFun (hf j) r⟩
  let target : Fin 3 → Fin b → ZMod 2 := fun r => vecEquiv b ((BitString.equivFin b).symm (y r))
  let seedEquiv : AffineSeed b ≃ (Fin b → Fin b → ZMod 2) × (Fin b → ZMod 2) :=
    { toFun s := (fun j => vecEquiv b (s.matrix j), vecEquiv b s.shift)
      invFun p := ⟨fun j => (vecEquiv b).symm (p.1 j), (vecEquiv b).symm p.2⟩
      left_inv s := AffineSeed.ext (funext fun j => (vecEquiv b).symm_apply_apply _)
        ((vecEquiv b).symm_apply_apply _)
      right_inv p := Prod.ext (funext fun j => (vecEquiv b).apply_symm_apply _)
        ((vecEquiv b).apply_symm_apply _) }
  have hbij : (Finset.univ.filter fun s : AffineSeed b =>
      ∀ r : Fin 3, affineBitHash b s (x r) = y r).card =
      (Finset.univ.filter fun s => φ s = target).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv seedEquiv fun s => ?_)
    rw [funext_iff]
    refine forall_congr' fun r => ?_
    rw [← (BitString.equivFin b).symm.injective.eq_iff, ← (vecEquiv b).injective.eq_iff]
    simp only [funext_iff]
    exact forall_congr' fun j => by
      rw [vecEquiv_affineBitHash]
      rfl
  rw [hbij]
  simpa only [card_affineSeed, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    using AddMonoidHom.card_filter_eq_mul_card_of_surjective φ hsurj target

/-! ### 3. Linear-Independence Counting and Product Lower Bounds over `ZMod 2` -/

open Classical in
private lemma card_linearIndependent_append {b d : ℕ} (W₀ : Fin d → (Fin b → ZMod 2))
    (hW₀ : LinearIndependent (ZMod 2) W₀) (r : ℕ) :
    (Finset.univ.filter fun U : Fin r → (Fin b → ZMod 2) =>
      LinearIndependent (ZMod 2) (Fin.append W₀ U)).card =
      ∏ i : Fin r, (2 ^ b - 2 ^ (d + i.val)) := by
  induction r with
  | zero =>
    have heq : ∀ U : Fin 0 → (Fin b → ZMod 2), Fin.append W₀ U = W₀ := fun U =>
      funext fun i => by
        simpa only [Fin.castAdd_zero, Fin.cast_refl, id_eq] using Fin.append_left W₀ U i
    simp [heq, hW₀]
  | succ r ih =>
    let e : { U : Fin (r + 1) → (Fin b → ZMod 2) //
        LinearIndependent (ZMod 2) (Fin.append W₀ U) } ≃
      Σ U : { U : Fin r → (Fin b → ZMod 2) //
          LinearIndependent (ZMod 2) (Fin.append W₀ U) },
        { w : Fin b → ZMod 2 //
          w ∉ Submodule.span (ZMod 2) (Set.range (Fin.append W₀ U.val)) } :=
      { toFun U :=
          have h := linearIndependent_finSnoc.mp (by
            have hU := U.property
            rwa [← Fin.snoc_init_self U.val, Fin.append_snoc] at hU)
          ⟨⟨Fin.init U.val, h.1⟩, ⟨U.val (Fin.last r), h.2⟩⟩
        invFun p := ⟨Fin.snoc p.fst.val p.snd.val, by
          rw [Fin.append_snoc]
          exact linearIndependent_finSnoc.mpr ⟨p.fst.property, p.snd.property⟩⟩
        left_inv U := Subtype.ext (Fin.snoc_init_self U.val)
        right_inv p := by
          rcases p with ⟨⟨U, hU⟩, ⟨w, hw⟩⟩
          exact Sigma.subtype_ext (Subtype.ext (by simp)) (by simp) }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ U : { U : Fin r → (Fin b → ZMod 2) //
        LinearIndependent (ZMod 2) (Fin.append W₀ U) },
        Fintype.card { w : Fin b → ZMod 2 //
          w ∉ Submodule.span (ZMod 2) (Set.range (Fin.append W₀ U.val)) } =
          2 ^ b - 2 ^ (d + r) := fun U => by
      rw [Fintype.card_subtype_compl,
        Module.card_eq_pow_finrank (K := ZMod 2)
          (V := Submodule.span (ZMod 2) (Set.range (Fin.append W₀ U.val))),
        finrank_span_eq_card U.property, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Fintype.card_fin]
    simp [hfiber, Fintype.card_subtype, ih, Fin.prod_univ_castSucc]

private lemma two_mul_prod_pow_sub_one_ge (a : ℕ) (ha : 2 ≤ a) :
    ∀ n : ℕ, a ≤ n + 1 →
      (2 ^ (n - 1) + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t ≤
        2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1) := by
  intro n
  induction n with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro hle
    by_cases hbase : a = n + 2
    · -- Base case: the interval `Icc (n + 2) (n + 1)` is empty.
      subst hbase
      have hemp : Finset.Icc (n + 2) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty, Finset.prod_empty, Nat.mul_one, Nat.mul_one]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      simp only [Nat.add_sub_cancel]
      omega
    · -- Inductive step: peel `t = n + 1` off `Icc a (n + 1)` and apply the quadratic comparison.
      have han : a ≤ n + 1 := by omega
      have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc a n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
      have hih := ih han
      have hn1 : 1 ≤ n := by omega
      have hstep : (2 ^ n + 1) * 2 ^ n ≤ (2 ^ (n - 1) + 1) * (2 ^ (n + 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by omega)
        have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          have hne : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hne, Nat.pow_succ]
          ring
        have h2n1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
          rw [Nat.pow_succ, h2n]
          ring
        have hsub' : 1 ≤ 4 * 2 ^ (n - 1) := by omega
        rw [h2n, h2n1]
        zify [hsub']
        nlinarith
      have hprod_le :
          (2 ^ n + 1) * (2 ^ (n + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t) =
            2 * ((2 ^ n + 1) * 2 ^ n) * ∏ t ∈ Finset.Icc a n, 2 ^ t := by
        rw [Nat.pow_succ]
        ring
      have hprod_rhs :
          2 ^ (n + 1) * ((2 ^ (n + 1) - 1) * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) =
            2 * (2 ^ (n + 1) - 1) * (2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) := by
        rw [Nat.pow_succ]
        ring
      simp only [Nat.add_sub_cancel]
      rw [hprod_le, hprod_rhs]
      calc
        2 * ((2 ^ n + 1) * 2 ^ n) * ∏ t ∈ Finset.Icc a n, 2 ^ t
            ≤ 2 * ((2 ^ (n - 1) + 1) * (2 ^ (n + 1) - 1)) * ∏ t ∈ Finset.Icc a n, 2 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hstep)
        _ = 2 * (2 ^ (n + 1) - 1) * ((2 ^ (n - 1) + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t) := by
          ring
        _ ≤ 2 * (2 ^ (n + 1) - 1) * (2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) :=
          Nat.mul_le_mul_left _ hih

private lemma prod_indep_ge_half {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    (2 ^ b) ^ (b - k + 1) ≤ 2 * ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) := by
  -- Factor `2 ^ (2 + i)` out of each term `2 ^ b - 2 ^ (2 + i)`.
  have hfactor : ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) =
      (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
        ∏ i : Fin (b - k + 1), (2 ^ (b - 2 - i.val) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : 2 + i.val ≤ b := by omega
    have hexp : 2 ^ b = 2 ^ (2 + i.val) * 2 ^ (b - 2 - i.val) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hexp, Nat.mul_sub_left_distrib, Nat.mul_one]
  -- Reindex `i ↦ b - 2 - i` from `Fin (b - k + 1)` onto `Icc (k - 2) (b - 2)`.
  have hreidx : ∀ f : ℕ → ℕ,
      ∏ i : Fin (b - k + 1), f (b - 2 - i.val) = ∏ t ∈ Finset.Icc (k - 2) (b - 2), f t := by
    intro f
    refine Finset.prod_bij (fun (i : Fin (b - k + 1)) _ => b - 2 - i.val) ?_ ?_ ?_ ?_
    · intro i _
      have := i.isLt
      simp only [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ heq
      have := i₁.isLt
      have := i₂.isLt
      ext
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨⟨b - 2 - t, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro _ _
      rfl
  have hhalf : ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t ≤
      2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1) := by
    have hmain := two_mul_prod_pow_sub_one_ge (k - 2) (by omega) (b - 2) (by omega)
    have h2 : 2 ^ (b - 2) ≤ 2 * (2 ^ (b - 2 - 1) + 1) := by
      have hbe : b - 2 = (b - 2 - 1) + 1 := by omega
      conv_lhs => rw [hbe, Nat.pow_succ]
      omega
    have hmul : 2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t ≤
        2 ^ (b - 2) * (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by
      calc
        2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t
            ≤ 2 * (2 ^ (b - 2 - 1) + 1) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t :=
          Nat.mul_le_mul_right _ h2
        _ = 2 * ((2 ^ (b - 2 - 1) + 1) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t) := by ring
        _ ≤ 2 * (2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) :=
          Nat.mul_le_mul_left 2 hmain
        _ = 2 ^ (b - 2) * (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  -- Combine the factored powers with `hhalf`.
  have hpow_prod : (2 ^ b) ^ (b - k + 1) =
      (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
        ∏ i : Fin (b - k + 1), 2 ^ (b - 2 - i.val) := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : ∏ i : Fin (b - k + 1), 2 ^ (2 + i.val) * 2 ^ (b - 2 - i.val) =
        ∏ _i : Fin (b - k + 1), 2 ^ b := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have := i.isLt
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow_prod, hfactor, hreidx (fun t => 2 ^ t), hreidx (fun t => 2 ^ t - 1)]
  calc
    (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t
        ≤ (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
            (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) :=
      Nat.mul_le_mul_left _ hhalf
    _ = 2 * ((∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
          ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by ring

/-! ### 4. Scale-`k` Bad Events, Counting, and `Ω(log₂ m)` Probe Lower Bound -/

section BadEvents

private def e01 (b : ℕ) (hb : 2 ≤ b) : Fin 2 → (Fin b → ZMod 2) :=
  fun i => Pi.single (i.castLE hb) 1

private lemma linearIndependent_e01 (b : ℕ) (hb : 2 ≤ b) :
    LinearIndependent (ZMod 2) (e01 b hb) := by
  unfold e01
  simpa only [Function.comp_def, Pi.basisFun_apply] using
    (Pi.basisFun (ZMod 2) (Fin b)).linearIndependent.comp _ (Fin.castLE_injective hb)

private def highRows (b k : ℕ) (hkb : k ≤ b)
    (A : Fin b → Fin b → Bool) : Fin (b - k) → (Fin b → ZMod 2) :=
  fun t => vecEquiv b (A ⟨k + t.val, by omega⟩)

private def badRows (b k : ℕ) (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (A : Fin b → Fin b → Bool) : Fin (b - k + 1) → (Fin b → ZMod 2) :=
  Fin.snoc (highRows b k hkb A) (vecEquiv b (A ⟨k - 2, by omega⟩))

/-- Scale-`k` bad event for `s : AffineSeed b` (`4 ≤ k ≤ b`): rows `k, …, b - 1` and `k - 2`
are linearly independent of `{e₀, e₁}`, row `k - 1` lies in the span of rows `k, …, b - 1`, and
shift bits `(k - 2, k - 3, k - 4)` equal `(true, false, false)`. -/
private structure InBadEvent (b k : ℕ) (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (s : AffineSeed b) : Prop where
  /-- `{e₀, e₁}` together with high rows `k, …, b - 1` and row `k - 2` are linearly independent. -/
  rows_indep :
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb s.matrix))
  /-- Row `k - 1` lies in the `ZMod 2`-span of the high rows `k, …, b - 1`. -/
  row_pred_mem_span :
    vecEquiv b (s.matrix ⟨k - 1, by omega⟩) ∈
      Submodule.span (ZMod 2) (Set.range (highRows b k hkb s.matrix))
  /-- Shift bit `k - 2` is `true`, placing `zeroKey b` inside the overflow band. -/
  shift_sub_two : s.shift ⟨k - 2, by omega⟩ = true
  /-- Shift bit `k - 3` is `false`. -/
  shift_sub_three : s.shift ⟨k - 3, by omega⟩ = false
  /-- Shift bit `k - 4` is `false`. -/
  shift_sub_four : s.shift ⟨k - 4, by omega⟩ = false

private lemma inBadEvent_disjoint {b k₁ k₂ : ℕ}
    (hk₁4 : 4 ≤ k₁) (hk₁b : k₁ ≤ b) (hk₂4 : 4 ≤ k₂) (hk₂b : k₂ ≤ b)
    (hlt : k₁ < k₂) (s : AffineSeed b) :
    ¬ (InBadEvent b k₁ hk₁4 hk₁b s ∧ InBadEvent b k₂ hk₂4 hk₂b s) := by
  rintro ⟨h1, h2⟩
  have hbad1 : LinearIndependent (ZMod 2) (badRows b k₁ hk₁4 hk₁b s.matrix) := by
    have hcomp := h1.rows_indep.comp (Fin.natAdd 2) (Fin.natAdd_injective _ 2)
    simpa only [Function.comp_def, Fin.append_right] using hcomp
  have hhigh1 : LinearIndependent (ZMod 2) (highRows b k₁ hk₁b s.matrix) :=
    (linearIndependent_finSnoc.mp hbad1).1
  let idx : Fin (b - k₂ + 1) → Fin (b - k₁) := fun t => ⟨k₂ - 1 - k₁ + t.val, by omega⟩
  have hidx_inj : Function.Injective idx := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hcons : highRows b k₁ hk₁b s.matrix ∘ idx =
      Fin.cons (vecEquiv b (s.matrix ⟨k₂ - 1, by omega⟩)) (highRows b k₂ hk₂b s.matrix) := by
    funext t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp only [Function.comp_apply, idx, Fin.val_zero, Nat.add_zero, highRows, Fin.cons_zero]
      refine congrArg (fun m => vecEquiv b (s.matrix m)) (Fin.ext ?_)
      dsimp only
      omega
    · simp only [Function.comp_apply, idx, Fin.val_succ, highRows, Fin.cons_succ]
      refine congrArg (fun m => vecEquiv b (s.matrix m)) (Fin.ext ?_)
      dsimp only
      omega
  have hli2 : LinearIndependent (ZMod 2)
      (Fin.cons (vecEquiv b (s.matrix ⟨k₂ - 1, by omega⟩)) (highRows b k₂ hk₂b s.matrix)) :=
    hcons ▸ hhigh1.comp idx hidx_inj
  exact (linearIndependent_finCons.mp hli2).2 h2.row_pred_mem_span

/-- Named decomposition of the constrained rows (`badRows` plus row `k - 1`) of a bad-event
matrix, avoiding nested `Prod`/`Sigma` projections in `card_badMatrix_eq`. -/
@[ext] private structure BadHighRows (b k : ℕ) where
  /-- The `b - k + 1` rows forming `badRows` (high rows `k, …, b - 1` and row `k - 2`). -/
  bad : Fin (b - k + 1) → (Fin b → ZMod 2)
  /-- Row `k - 1`, constrained to lie in the span of `Fin.init bad`. -/
  depRow : Fin b → ZMod 2

private instance (b k : ℕ) : Fintype (BadHighRows b k) :=
  Fintype.ofEquiv ((Fin (b - k + 1) → (Fin b → ZMod 2)) × (Fin b → ZMod 2))
    ⟨fun p => ⟨p.1, p.2⟩, fun h => (h.bad, h.depRow), fun _ => rfl, fun _ => rfl⟩

open Classical in
/-- Counting constrained high-row configurations `(bad, depRow)`: each valid choice of `bad`
determines a `(b - k)`-dimensional span for `depRow`, contributing `2 ^ (b - k)` extensions. -/
private lemma card_badHighRows_eq {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    (Finset.univ.filter fun h : BadHighRows b k =>
      LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) h.bad) ∧
      h.depRow ∈ Submodule.span (ZMod 2) (Set.range (Fin.init h.bad))).card =
    (Finset.univ.filter fun U : Fin (b - k + 1) → (Fin b → ZMod 2) =>
      LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) U)).card * 2 ^ (b - k) := by
  let Row := Fin b → ZMod 2
  let GoodU := Finset.univ.filter fun U : Fin (b - k + 1) → Row =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) U)
  let HighSet := Finset.univ.filter fun h : BadHighRows b k =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) h.bad) ∧
    h.depRow ∈ Submodule.span (ZMod 2) (Set.range (Fin.init h.bad))
  let Sig := GoodU.sigma fun U =>
    Finset.univ.filter fun w : Row => w ∈ Submodule.span (ZMod 2) (Set.range (Fin.init U))
  have hHighBij : HighSet.card = Sig.card := by
    refine Finset.card_nbij' (fun h => ⟨h.bad, h.depRow⟩) (fun q => ⟨q.1, q.2⟩) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro h hh
      rcases (Finset.mem_filter.mp hh).2 with ⟨hind, hspan⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspan⟩⟩
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hqU, hqw⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hqU).2, (Finset.mem_filter.mp hqw).2⟩
  have hSigCard : Sig.card = GoodU.card * 2 ^ (b - k) := by
    rw [Finset.card_sigma]
    have hterm : ∀ U ∈ GoodU,
        (Finset.univ.filter fun w : Row =>
          w ∈ Submodule.span (ZMod 2) (Set.range (Fin.init U))).card = 2 ^ (b - k) := by
      intro U hU
      have hUli : LinearIndependent (ZMod 2) U := by
        simpa only [Function.comp_def, Fin.append_right] using
          (Finset.mem_filter.mp hU).2.comp (Fin.natAdd 2) (Fin.natAdd_injective _ 2)
      have hinitLi : LinearIndependent (ZMod 2) (Fin.init U) :=
        hUli.comp Fin.castSucc (Fin.castSucc_injective (b - k))
      rw [← Fintype.card_subtype,
        Module.card_eq_pow_finrank (K := ZMod 2)
          (V := Submodule.span (ZMod 2) (Set.range (Fin.init U))),
        finrank_span_eq_card hinitLi]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  exact hHighBij.trans hSigCard

open Classical in
private lemma card_badMatrix_eq {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    (Finset.univ.filter fun A : Fin b → Fin b → Bool =>
      LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb A)) ∧
      vecEquiv b (A ⟨k - 1, by omega⟩) ∈
        Submodule.span (ZMod 2) (Set.range (highRows b k hkb A))).card =
    (Finset.univ.filter fun U : Fin (b - k + 1) → (Fin b → ZMod 2) =>
      LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) U)).card *
        (2 ^ (b - k) * (2 ^ b) ^ (k - 2)) := by
  let Row := Fin b → ZMod 2
  let M := Finset.univ.filter fun A : Fin b → Fin b → Bool =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb A)) ∧
    vecEquiv b (A ⟨k - 1, by omega⟩) ∈ Submodule.span (ZMod 2) (Set.range (highRows b k hkb A))
  let HighSet := Finset.univ.filter fun h : BadHighRows b k =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) h.bad) ∧
    h.depRow ∈ Submodule.span (ZMod 2) (Set.range (Fin.init h.bad))
  -- Separate the `k - 2` unconstrained low rows from the constrained `BadHighRows`.
  let toPair : (Fin b → Fin b → Bool) → BadHighRows b k × (Fin (k - 2) → Row) := fun A =>
    (⟨badRows b k hk4 hkb A, vecEquiv b (A ⟨k - 1, by omega⟩)⟩,
      fun t => vecEquiv b (A ⟨t.val, by omega⟩))
  let ofPair : BadHighRows b k × (Fin (k - 2) → Row) → (Fin b → Fin b → Bool) := fun p j =>
    if h1 : j.val < k - 2 then (vecEquiv b).symm (p.2 ⟨j.val, h1⟩)
    else if h2 : j.val = k - 2 then (vecEquiv b).symm (p.1.bad (Fin.last (b - k)))
    else if h3 : j.val = k - 1 then (vecEquiv b).symm p.1.depRow
    else (vecEquiv b).symm (p.1.bad ⟨j.val - k, by omega⟩)
  have hbad_inv : ∀ p, badRows b k hk4 hkb (ofPair p) = p.1.bad := fun p => by
    funext t
    refine Fin.lastCases ?_ (fun j => ?_) t
    · simp [badRows, ofPair]
    · have h1 : ¬ (k + j.val < k - 2) := by omega
      have h2 : ¬ (k + j.val = k - 2) := by omega
      have h3 : ¬ (k + j.val = k - 1) := by omega
      simp only [badRows, Fin.snoc_castSucc, highRows, ofPair]
      simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, RingEquiv.apply_symm_apply]
      refine congrArg p.1.bad (Fin.ext ?_)
      simp only [Fin.val_castSucc]
      omega
  have hw_inv : ∀ p, vecEquiv b (ofPair p ⟨k - 1, by omega⟩) = p.1.depRow := fun p => by
    have h1 : ¬ (k - 1 < k - 2) := by omega
    have h2 : ¬ (k - 1 = k - 2) := by omega
    simp only [ofPair, dite_eq_right h1, dite_eq_right h2, ↓reduceDIte, RingEquiv.apply_symm_apply]
  have hMbij : M.card = (HighSet ×ˢ (Finset.univ : Finset (Fin (k - 2) → Row))).card := by
    refine Finset.card_nbij' toPair ofPair ?_ ?_ ?_ ?_
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hind, hspan⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind, ?_⟩,
        Finset.mem_univ _⟩
      simpa only [toPair, badRows, Fin.init_snoc] using hspan
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hpH, _⟩
      rcases (Finset.mem_filter.mp hpH).2 with ⟨hind, hspan⟩
      have hhigh : highRows b k hkb (ofPair p) = Fin.init p.1.bad := by
        simpa only [badRows, Fin.init_snoc] using congrArg Fin.init (hbad_inv p)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hbad_inv p ▸ hind, (hw_inv p).symm ▸ hhigh.symm ▸ hspan⟩
    · intro A _
      funext j
      by_cases h1 : j.val < k - 2
      · simp [ofPair, toPair, dite_eq_left h1]
      · by_cases h2 : j.val = k - 2
        · simp only [ofPair, toPair, dite_eq_right h1, dite_eq_left h2, badRows, Fin.snoc_last,
            RingEquiv.symm_apply_apply]
          exact congrArg A (Fin.ext h2.symm)
        · by_cases h3 : j.val = k - 1
          · simp only [ofPair, toPair, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
              RingEquiv.symm_apply_apply]
            exact congrArg A (Fin.ext h3.symm)
          · simp only [ofPair, toPair, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
            have hj : (⟨j.val - k, by omega⟩ : Fin (b - k + 1)) =
                (⟨j.val - k, by omega⟩ : Fin (b - k)).castSucc := rfl
            rw [hj]
            simp only [badRows, Fin.snoc_castSucc, highRows, RingEquiv.symm_apply_apply]
            refine congrArg A (Fin.ext ?_)
            dsimp only
            omega
    · intro p _
      have hrest : (fun t : Fin (k - 2) => vecEquiv b (ofPair p ⟨t.val, by omega⟩)) = p.2 :=
        funext fun t => by simp [ofPair, dite_eq_left t.isLt]
      exact Prod.ext (BadHighRows.ext (hbad_inv p) (hw_inv p)) hrest
  rw [hMbij, Finset.card_product, card_badHighRows_eq hk4 hkb]
  have hlow : (Finset.univ : Finset (Fin (k - 2) → Row)).card = (2 ^ b) ^ (k - 2) := by
    simp [Row]
  rw [hlow, Nat.mul_assoc]

/-- Fixing the three distinct shift coordinates `k - 2, k - 3, k - 4` leaves `2 ^ b / 8` shifts. -/
private lemma card_badShift_mul_eight {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    (Finset.univ.filter fun c : Fin b → Bool =>
      c ⟨k - 2, by omega⟩ = true ∧ c ⟨k - 3, by omega⟩ = false ∧
      c ⟨k - 4, by omega⟩ = false).card * 8 = 2 ^ b := by
  set C := Finset.univ.filter fun c : Fin b → Bool =>
    c ⟨k - 2, by omega⟩ = true ∧ c ⟨k - 3, by omega⟩ = false ∧ c ⟨k - 4, by omega⟩ = false
  let S3 : Finset (Fin b) := {⟨k - 2, by omega⟩, ⟨k - 3, by omega⟩, ⟨k - 4, by omega⟩}
  let vals : Fin b → Bool := fun i => decide (i.val = k - 2)
  have hCeq : C = Finset.univ.filter fun c : Fin b → Bool => ∀ i ∈ S3, c i = vals i := by
    have hne32 : k - 3 ≠ k - 2 := by omega
    have hne42 : k - 4 ≠ k - 2 := by omega
    ext c
    simp [C, S3, vals, hne32, hne42]
  have hS3card : S3.card = 3 := by
    have hne : ∀ {i j : ℕ} (hi : i < b) (hj : j < b), i ≠ j → (⟨i, hi⟩ : Fin b) ≠ ⟨j, hj⟩ :=
      fun _ _ h hEq => h (congrArg Fin.val hEq)
    have hne1 : (⟨k - 2, by omega⟩ : Fin b) ≠ ⟨k - 3, by omega⟩ := hne _ _ (by omega)
    have hne2 : (⟨k - 2, by omega⟩ : Fin b) ≠ ⟨k - 4, by omega⟩ := hne _ _ (by omega)
    have hne3 : (⟨k - 3, by omega⟩ : Fin b) ≠ ⟨k - 4, by omega⟩ := hne _ _ (by omega)
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
    simp [hne1, hne2]
  have hCexact : C.card = 2 ^ (b - 3) := by
    rw [hCeq, card_filter_forall_mem_eq S3 vals, Fintype.card_bool, Finset.card_compl,
      Fintype.card_fin, hS3card]
  calc
    C.card * 8 = 2 ^ (b - 3) * 2 ^ 3 := by rw [hCexact]
    _ = 2 ^ (b - 3 + 3) := (Nat.pow_add 2 (b - 3) 3).symm
    _ = 2 ^ b := by rw [Nat.sub_add_cancel (by omega)]

open Classical in
private lemma card_badEvent_ge {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    Fintype.card (AffineSeed b) ≤
      2 ^ (k + 4) * (Finset.univ.filter fun s : AffineSeed b =>
        InBadEvent b k hk4 hkb s).card := by
  let M := Finset.univ.filter fun A : Fin b → Fin b → Bool =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) (badRows b k hk4 hkb A)) ∧
    vecEquiv b (A ⟨k - 1, by omega⟩) ∈ Submodule.span (ZMod 2) (Set.range (highRows b k hkb A))
  let C := Finset.univ.filter fun c : Fin b → Bool =>
    c ⟨k - 2, by omega⟩ = true ∧ c ⟨k - 3, by omega⟩ = false ∧ c ⟨k - 4, by omega⟩ = false
  -- Split `InBadEvent` into independent matrix (`M`) and shift (`C`) constraints.
  have hprod : (Finset.univ.filter fun s : AffineSeed b => InBadEvent b k hk4 hkb s).card =
      (M ×ˢ C).card := by
    refine Finset.card_nbij' (fun s => (s.matrix, s.shift)) (fun p => ⟨p.1, p.2⟩) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro s hs
      have hbad : InBadEvent b k hk4 hkb s := (Finset.mem_filter.mp hs).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad.rows_indep, hbad.row_pred_mem_span⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hbad.shift_sub_two, hbad.shift_sub_three, hbad.shift_sub_four⟩⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hpM, hpC⟩
      rcases (Finset.mem_filter.mp hpM).2 with ⟨hind, hspan⟩
      rcases (Finset.mem_filter.mp hpC).2 with ⟨hs2, hs3, hs4⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hind, hspan, hs2, hs3, hs4⟩⟩
  have hCcard : C.card * 8 = 2 ^ b := card_badShift_mul_eight hk4 hkb
  -- Bound `M.card` from below via `card_badMatrix_eq` and `prod_indep_ge_half`.
  let GoodU := Finset.univ.filter fun U : Fin (b - k + 1) → (Fin b → ZMod 2) =>
    LinearIndependent (ZMod 2) (Fin.append (e01 b (by omega)) U)
  have hGoodU : (2 ^ b) ^ (b - k + 1) ≤ 2 * GoodU.card := by
    have hcardU := card_linearIndependent_append (e01 b (by omega))
      (linearIndependent_e01 b (by omega)) (b - k + 1)
    change GoodU.card = ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) at hcardU
    rw [hcardU]
    exact prod_indep_ge_half hk4 hkb
  have hMge : (2 ^ b) ^ b ≤ 2 ^ (k + 1) * M.card := by
    rw [card_badMatrix_eq hk4 hkb]
    have h2kb : 2 ^ k * 2 ^ (b - k) = 2 ^ b := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hkb]
    have hpowb : (2 ^ b) ^ b = (2 ^ b) ^ (b - k + 1) * (2 ^ b * (2 ^ b) ^ (k - 2)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1
      omega
    calc
      (2 ^ b) ^ b = (2 ^ b) ^ (b - k + 1) * (2 ^ b * (2 ^ b) ^ (k - 2)) := hpowb
      _ ≤ (2 * GoodU.card) * (2 ^ b * (2 ^ b) ^ (k - 2)) := Nat.mul_le_mul_right _ hGoodU
      _ = (2 * GoodU.card) * ((2 ^ k * 2 ^ (b - k)) * (2 ^ b) ^ (k - 2)) := by rw [h2kb]
      _ = 2 ^ (k + 1) * (GoodU.card * (2 ^ (b - k) * (2 ^ b) ^ (k - 2))) := by
        rw [Nat.pow_succ]
        ring
  rw [hprod, Finset.card_product, card_affineSeed]
  calc
    (2 ^ b) ^ b * 2 ^ b = (2 ^ b) ^ b * (C.card * 8) := by rw [hCcard]
    _ ≤ (2 ^ (k + 1) * M.card) * (C.card * 8) := Nat.mul_le_mul_right _ hMge
    _ = 2 ^ (k + 4) * (M.card * C.card) := by
      have hk4_eq : k + 4 = (k + 1) + 3 := by omega
      have hpow4 : 2 ^ (k + 4) = 2 ^ (k + 1) * 8 := by
        rw [hk4_eq, Nat.pow_add]
      rw [hpow4]
      ring

section BitSplit

variable {b : ℕ}

private def highBitsSum (f : Fin b → Bool) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin b => t ≤ j.val, if f j then 2 ^ j.val else 0

private def lowBitsSum (f : Fin b → Bool) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < t, if f j then 2 ^ j.val else 0

private lemma ofBits_val_eq_high_add_low (f : Fin b → Bool) (t : ℕ) :
    (ofBits f).val = highBitsSum f t + lowBitsSum f t := by
  unfold ofBits highBitsSum lowBitsSum
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b => t ≤ j.val)]
  congr 1
  have hnot : (Finset.univ.filter fun j : Fin b => ¬ (t ≤ j.val)) =
      (Finset.univ.filter fun j : Fin b => j.val < t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hnot]

private lemma lowBitsSum_lt (f : Fin b → Bool) {t : ℕ} (ht : t ≤ b) :
    lowBitsSum f t < 2 ^ t := by
  let g : Fin t → Bool := fun i => f ⟨i.val, by omega⟩
  have heq : lowBitsSum f t = (ofBits g).val := by
    unfold lowBitsSum ofBits
    dsimp only
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin t → ℕ) h))
      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [heq]
  exact (ofBits g).isLt

private lemma lowBitsSum_succ (f : Fin b → Bool) {t : ℕ} (ht : t < b) :
    lowBitsSum f (t + 1) = (if f ⟨t, ht⟩ then 2 ^ t else 0) + lowBitsSum f t := by
  unfold lowBitsSum
  have hset : (Finset.univ.filter fun j : Fin b => j.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter fun j : Fin b => j.val < t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨t, ht⟩ : Fin b) ∉ Finset.univ.filter fun j : Fin b => j.val < t := by
    simp
  rw [hset, Finset.sum_insert hnot]

private lemma lowBitsSum_eq_add_of_eq (f : Fin b → Bool) {t u : ℕ}
    (htu : t = u + 1) (hub : u < b) :
    lowBitsSum f t = (if f ⟨u, hub⟩ then 2 ^ u else 0) + lowBitsSum f u := by
  subst htu
  exact lowBitsSum_succ f hub

private lemma lowBitsSum_true_add_one :
    ∀ {t : ℕ}, t ≤ b → lowBitsSum (b := b) (fun _ => true) t + 1 = 2 ^ t
  | 0, _ => by
    simp [lowBitsSum]
  | t + 1, ht => by
    rw [lowBitsSum_succ (fun _ => true) (by omega)]
    simp only [↓reduceIte]
    have ih := lowBitsSum_true_add_one (t := t) (by omega)
    rw [Nat.pow_succ]
    omega

private lemma highBitsSum_add_pow_le (f : Fin b → Bool) {t : ℕ} (ht : t ≤ b) :
    highBitsSum f t + 2 ^ t ≤ 2 ^ b := by
  let fmax : Fin b → Bool := fun j => if t ≤ j.val then f j else true
  have hsplit := ofBits_val_eq_high_add_low fmax t
  have hhi : highBitsSum fmax t = highBitsSum f t :=
    Finset.sum_congr rfl fun j hj => by
      simp [fmax, (Finset.mem_filter.mp hj).2]
  have hlo : lowBitsSum fmax t = lowBitsSum (b := b) (fun _ => true) t :=
    Finset.sum_congr rfl fun j hj => by
      have hlt : ¬ (t ≤ j.val) := by
        have := (Finset.mem_filter.mp hj).2
        omega
      simp [fmax, hlt]
  have hgeom := lowBitsSum_true_add_one (b := b) ht
  have hlt := (ofBits fmax).isLt
  omega

end BitSplit

/-- High-bit anchor slot `∑_{j ≥ k - 1} shift_j · 2 ^ j` in `Fin (2 ^ b)`. -/
private def badIntervalStart {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (shift : Fin b → Bool) : Fin (2 ^ b) :=
  ⟨highBitsSum shift (k - 1), by
    have hbd := highBitsSum_add_pow_le shift (t := k - 1) (by omega)
    have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
    omega⟩

/-- Target cyclic interval of length `2 ^ (k - 2)` anchored at `badIntervalStart`. -/
private def badInterval {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (shift : Fin b → Bool) : Finset (Fin (2 ^ b)) :=
  (Finset.range (2 ^ (k - 2))).image (cyclicSlot (2 ^ b) (badIntervalStart hk4 hkb shift))

private def badTarget (b k : ℕ) (t0 t1 : ZMod 2) : Fin (2 + (b - k + 1)) → ZMod 2 :=
  Fin.append ![t0, t1] (Fin.snoc 0 1)

private lemma badEvent_vector_in_interval {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    {s : AffineSeed b} (hs : InBadEvent b k hk4 hkb s)
    {v : Fin b → ZMod 2} {t0 t1 : ZMod 2} (ht : t0 = 1 ∨ t1 = 1)
    (hdot : ∀ i, Fin.append (e01 b (by omega)) (badRows b k hk4 hkb s.matrix) i ⬝ᵥ v =
      badTarget b k t0 t1 i) :
    (vecEquiv b).symm v ∈ threeQuarterKeyList b (by omega) ∧
    affineBitHash b s ((vecEquiv b).symm v) ∈ badInterval hk4 hkb s.shift := by
  -- First, `(t0 = 1 ∨ t1 = 1)` forces bit `0` or `1` of `v` to be `1`, placing it in the key list.
  have hmem_keys : (vecEquiv b).symm v ∈ threeQuarterKeyList b (by omega) := by
    rw [mem_threeQuarterKeyList_iff]
    rcases ht with rfl | rfl
    · have hv0 : v ⟨0, by omega⟩ = 1 := by
        have h := hdot (Fin.castAdd (b - k + 1) 0)
        simp only [Fin.append_left, e01, single_dotProduct, one_mul, badTarget,
          Matrix.cons_val_zero] at h
        exact h
      change (boolToZMod2.symm (v ⟨0, by omega⟩) || _) = true
      rw [hv0, map_one]
      exact Bool.true_or _
    · have hv1 : v ⟨1, by omega⟩ = 1 := by
        have h := hdot (Fin.castAdd (b - k + 1) 1)
        simp only [Fin.append_left, e01, single_dotProduct, one_mul, badTarget,
          Matrix.cons_val_one, Matrix.cons_val_zero] at h
        exact h
      change (_ || boolToZMod2.symm (v ⟨1, by omega⟩)) = true
      rw [hv1, map_one]
      exact Bool.or_true _
  -- Second, evaluate the output bits `j ≥ k - 2` of `affineBitHash b s ((vecEquiv b).symm v)`.
  have hdot_high : ∀ j : Fin b, k ≤ j.val → vecEquiv b (s.matrix j) ⬝ᵥ v = 0 := by
    intro j hj
    have h := hdot (Fin.natAdd 2 (⟨j.val - k, by omega⟩ : Fin (b - k)).castSucc)
    simp only [Fin.append_right, badRows, Fin.snoc_castSucc, highRows, badTarget,
      Pi.zero_apply] at h
    have hidx : (⟨k + (j.val - k), by omega⟩ : Fin b) = j := Fin.ext (Nat.add_sub_cancel' hj)
    rwa [hidx] at h
  have hdot_km1 : vecEquiv b (s.matrix ⟨k - 1, by omega⟩) ⬝ᵥ v = 0 := by
    refine ForMathlib.dotProduct_eq_zero_of_mem_span_left ?_ hs.row_pred_mem_span
    rintro _ ⟨i, rfl⟩
    exact hdot_high ⟨k + i.val, by omega⟩ (Nat.le_add_right k i.val)
  have hdot_km2 : vecEquiv b (s.matrix ⟨k - 2, by omega⟩) ⬝ᵥ v = 1 := by
    simpa only [Fin.append_right, badRows, Fin.snoc_last, badTarget] using
      hdot (Fin.natAdd 2 (Fin.last (b - k)))
  let f : Fin b → Bool := fun j => xor (boolDot (s.matrix j) ((vecEquiv b).symm v)) (s.shift j)
  have hf_high : ∀ j : Fin b, k - 1 ≤ j.val → f j = s.shift j := by
    intro j hj
    refine boolToZMod2.injective ?_
    change boolToZMod2 (boolDot (s.matrix j) ((vecEquiv b).symm v) + s.shift j) = _
    rw [map_add, boolToZMod2_boolDot, RingEquiv.apply_symm_apply]
    by_cases hjk : k ≤ j.val
    · rw [hdot_high j hjk, zero_add]
    · have hj_eq : j = ⟨k - 1, by omega⟩ := by
        refine Fin.ext ?_
        dsimp only
        omega
      rw [hj_eq, hdot_km1, zero_add]
  have hf_km2 : f ⟨k - 2, by omega⟩ = false := by
    refine boolToZMod2.injective ?_
    change boolToZMod2 (boolDot (s.matrix ⟨k - 2, by omega⟩) ((vecEquiv b).symm v) +
      s.shift ⟨k - 2, by omega⟩) = boolToZMod2 false
    rw [map_add, boolToZMod2_boolDot, RingEquiv.apply_symm_apply, hdot_km2, hs.shift_sub_two]
    decide
  -- Therefore the hash lands at `highBitsSum s.shift (k - 1) + lowBitsSum f (k - 2)`.
  have hval_eq : (affineBitHash b s ((vecEquiv b).symm v)).val =
      highBitsSum s.shift (k - 1) + lowBitsSum f (k - 2) := by
    change (ofBits f).val = highBitsSum s.shift (k - 1) + lowBitsSum f (k - 2)
    rw [ofBits_val_eq_high_add_low f (k - 1)]
    have hhi : highBitsSum f (k - 1) = highBitsSum s.shift (k - 1) :=
      Finset.sum_congr rfl fun j hj => by rw [hf_high j (Finset.mem_filter.mp hj).2]
    have hlo : lowBitsSum f (k - 1) = lowBitsSum f (k - 2) := by
      rw [lowBitsSum_eq_add_of_eq f (u := k - 2) (by omega) (by omega), hf_km2]
      simp
    rw [hhi, hlo]
  have hrem_lt : lowBitsSum f (k - 2) < 2 ^ (k - 2) := lowBitsSum_lt f (by omega)
  refine ⟨hmem_keys, Finset.mem_image.mpr ⟨lowBitsSum f (k - 2), Finset.mem_range.mpr hrem_lt, ?_⟩⟩
  ext
  simp only [cyclicSlot, badIntervalStart, hval_eq]
  have hbd := highBitsSum_add_pow_le s.shift (t := k - 1) (by omega)
  have hpow : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

private lemma badEvent_overflow_count {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    {s : AffineSeed b} (hs : InBadEvent b k hk4 hkb s) :
    2 ^ (k - 2) + 2 ^ (k - 3) ≤
      (((threeQuarterKeyList b (by omega)).map (affineBitHash b s)).filter
        fun h => decide (h ∈ badInterval hk4 hkb s.shift)).length := by
  classical
  -- Surjectivity of the linear constraints gives `2 ^ (k - 3)` solutions for each of 3 targets.
  let rows := Fin.append (e01 b (by omega)) (badRows b k hk4 hkb s.matrix)
  let φ := (Matrix.of rows).mulVecLin
  have hsurj : Function.Surjective φ :=
    LinearIndependent.mulVec_surjective (M := Matrix.of rows) hs.rows_indep
  have hfib_card : ∀ target : Fin (2 + (b - k + 1)) → ZMod 2,
      (Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = target).card = 2 ^ (k - 3) := by
    intro target
    have h := AddMonoidHom.card_filter_eq_mul_card_of_surjective φ hsurj target
    have hdom : Fintype.card (Fin b → ZMod 2) = 2 ^ b := by simp
    have hcod : Fintype.card (Fin (2 + (b - k + 1)) → ZMod 2) = 2 ^ (b - k + 3) := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      congr 1
      omega
    rw [hdom, hcod] at h
    have hmul : 2 ^ (k - 3) * 2 ^ (b - k + 3) = 2 ^ b := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [← hmul] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h
  let F1 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k 1 0
  let F2 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k 0 1
  let F3 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k 1 1
  have hdisj : ∀ {a₁ b₁ a₂ b₂ : ZMod 2}, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      Disjoint (Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k a₁ b₁)
        (Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = badTarget b k a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    have heq := (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
    rcases hne with ha | hb'
    · exact ha (by
        simpa only [badTarget, Fin.append_left, Matrix.cons_val_zero] using
          congrFun heq (Fin.castAdd (b - k + 1) 0))
    · exact hb' (by
        simpa only [badTarget, Fin.append_left, Matrix.cons_val_one, Matrix.cons_val_zero] using
          congrFun heq (Fin.castAdd (b - k + 1) 1))
  have hdisj12 : Disjoint F1 F2 := hdisj (Or.inl one_ne_zero)
  have hdisj13 : Disjoint F1 F3 := hdisj (Or.inr zero_ne_one)
  have hdisj23 : Disjoint F2 F3 := hdisj (Or.inl zero_ne_one)
  let GoodV := F1 ∪ F2 ∪ F3
  have hGoodV_card : GoodV.card = 3 * 2 ^ (k - 3) := by
    have h1 : F1.card = 2 ^ (k - 3) := hfib_card (badTarget b k 1 0)
    have h2 : F2.card = 2 ^ (k - 3) := hfib_card (badTarget b k 0 1)
    have h3 : F3.card = 2 ^ (k - 3) := hfib_card (badTarget b k 1 1)
    finset_card
  -- Every vector in `GoodV` decodes to a key in `threeQuarterKeyList` hashing into `badInterval`.
  let keys := threeQuarterKeyList b (by omega)
  let I := badInterval hk4 hkb s.shift
  have hflt_map : ((keys.map (affineBitHash b s)).filter fun h => decide (h ∈ I)).length =
      (keys.filter fun x => decide (affineBitHash b s x ∈ I)).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [hflt_map,
    ← List.toFinset_card_of_nodup ((threeQuarterKeyList_spec b (by omega)).nodup.filter _)]
  have hsub : GoodV.image (vecEquiv b).symm ⊆
      (keys.filter fun x => decide (affineBitHash b s x ∈ I)).toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rcases Finset.mem_union.mp hv with hv12 | hv3
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · exact badEvent_vector_in_interval hb hk4 hkb hs (Or.inl rfl)
          (fun i => congrFun (Finset.mem_filter.mp hv1).2 i)
      · exact badEvent_vector_in_interval hb hk4 hkb hs (Or.inr rfl)
          (fun i => congrFun (Finset.mem_filter.mp hv2).2 i)
    · exact badEvent_vector_in_interval hb hk4 hkb hs (Or.inl rfl)
        (fun i => congrFun (Finset.mem_filter.mp hv3).2 i)
  have hcard_img : (GoodV.image (vecEquiv b).symm).card = 3 * 2 ^ (k - 3) := by
    rw [Finset.card_image_of_injective GoodV (vecEquiv b).symm.injective, hGoodV_card]
  have h3 : 2 ^ (k - 2) + 2 ^ (k - 3) = 3 * 2 ^ (k - 3) := by
    have hk2 : k - 2 = (k - 3) + 1 := by omega
    rw [hk2, Nat.pow_succ]
    ring
  rw [h3, ← hcard_img]
  exact Finset.card_le_card hsub

private lemma probes_ge_on_badEvent {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    {s : AffineSeed b} (hs : InBadEvent b k hk4 hkb s) :
    2 ^ (k - 4) + 1 ≤
      linearProbingProbes (2 ^ b) (affineBitHash b s)
        (threeQuarterKeyList b (by omega)) (zeroKey b) := by
  let L : ℕ := highBitsSum s.shift (k - 1)
  have hL_bound : L + 2 ^ (k - 1) ≤ 2 ^ b := highBitsSum_add_pow_le s.shift (by omega)
  let start : Fin (2 ^ b) := badIntervalStart hk4 hkb s.shift
  -- Locate `affineBitHash b s (zeroKey b)` inside the first half of the overflow region.
  have hzero_hash : affineBitHash b s (zeroKey b) = ofBits s.shift := by
    unfold affineBitHash
    congr 1
    ext j
    have hdot0 : boolDot (s.matrix j) (zeroKey b) = false := by
      rw [boolDot_eq_dotProduct]
      exact dotProduct_zero (s.matrix j)
    rw [hdot0, Bool.false_xor]
  let r0 := lowBitsSum s.shift (k - 4)
  have hr0_lt : r0 < 2 ^ (k - 4) := lowBitsSum_lt s.shift (by omega)
  have hzero_val : (affineBitHash b s (zeroKey b)).val = L + 2 ^ (k - 2) + r0 := by
    rw [hzero_hash, ofBits_val_eq_high_add_low s.shift (k - 1)]
    have hlo : lowBitsSum s.shift (k - 1) = 2 ^ (k - 2) + r0 := by
      rw [lowBitsSum_eq_add_of_eq s.shift (u := k - 2) (by omega) (by omega), hs.shift_sub_two,
        lowBitsSum_eq_add_of_eq s.shift (u := k - 3) (by omega) (by omega), hs.shift_sub_three,
        lowBitsSum_eq_add_of_eq s.shift (u := k - 4) (by omega) (by omega), hs.shift_sub_four]
      simp [r0]
    rw [hlo, Nat.add_assoc]
  have hzero_slot :
      affineBitHash b s (zeroKey b) = cyclicSlot (2 ^ b) start (2 ^ (k - 2) + r0) := by
    ext
    simp only [cyclicSlot, start, badIntervalStart, hzero_val, ← Nat.add_assoc]
    have h1 : 2 ^ (k - 2) + 2 ^ (k - 4) ≤ 2 ^ (k - 1) := by
      have hk1 : k - 1 = (k - 4) + 3 := by omega
      have hk2 : k - 2 = (k - 4) + 2 := by omega
      rw [hk1, hk2, Nat.pow_add, Nat.pow_add]
      omega
    exact (Nat.mod_eq_of_lt (by omega)).symm
  -- Apply overflow pigeonhole to conclude all `2 ^ (k - 4)` slots from `h(0)` are occupied.
  have hover := badEvent_overflow_count hb hk4 hkb hs
  have hocc_run : ∀ t < 2 ^ (k - 4),
      cyclicSlot (2 ^ b) (affineBitHash b s (zeroKey b)) t ∈
        linearProbeOccupiedList (2 ^ b)
          ((threeQuarterKeyList b (by omega)).map (affineBitHash b s)) := by
    intro t ht
    rw [hzero_slot, ← cyclicSlot_add, Nat.add_assoc]
    have hrt : r0 + t < 2 ^ (k - 3) := by
      have hk3 : k - 3 = (k - 4) + 1 := by omega
      rw [hk3, Nat.pow_succ]
      omega
    exact mem_linearProbeOccupiedList_of_overflow (2 ^ b) _ start hover hrt
  have hskip : 2 ^ (k - 4) ≤ skipOccupiedAux (2 ^ b)
      (linearProbeOccupiedList (2 ^ b)
        ((threeQuarterKeyList b (by omega)).map (affineBitHash b s)))
      (affineBitHash b s (zeroKey b)) (2 ^ b) 0 :=
    le_skipOccupiedAux_of_forall_mem (2 ^ b) _ _
      (Nat.pow_le_pow_right (by omega) (by omega)) hocc_run
  unfold linearProbingProbes
  exact Nat.add_le_add_right hskip 1

end BadEvents

/-- **`3`-Wise Independent Linear Probing `Ω(log₂ m)` Lower Bound** (cf. [PatrascuThorup2010],
sharpness counterpart to [PaghPaghRuzic2009]): for every `b ≥ 4` (`m = 2 ^ b`,
`n = 3 * 2 ^ (b - 2)`), the average unsuccessful probe count of `zeroKey b` under
`affineBitHash b` is at least `1 + (b - 3) / 256`. -/
theorem affineBitHash_linearProbing_omega_log (b : ℕ) (hb : 4 ≤ b) :
    (256 + (b - 3)) * Fintype.card (AffineSeed b) ≤
      256 * ∑ s : AffineSeed b,
        linearProbingProbes (2 ^ b) (affineBitHash b s)
          (threeQuarterKeyList b (by omega)) (zeroKey b) := by
  classical
  let probes : AffineSeed b → ℕ := fun s =>
    linearProbingProbes (2 ^ b) (affineBitHash b s)
      (threeQuarterKeyList b (by omega)) (zeroKey b)
  let extra : AffineSeed b → ℕ := fun s =>
    skipOccupiedAux (2 ^ b)
      (linearProbeOccupiedList (2 ^ b)
        ((threeQuarterKeyList b (by omega)).map (affineBitHash b s)))
      (affineBitHash b s (zeroKey b)) (2 ^ b) 0
  -- Peel the constant `1` probe per seed off the total probe sum.
  have hsplit : ∑ s : AffineSeed b, probes s =
      Fintype.card (AffineSeed b) + ∑ s : AffineSeed b, extra s := by
    have heq : ∀ s : AffineSeed b, probes s = 1 + extra s := fun s => by
      simp only [probes, extra, linearProbingProbes]
      omega
    rw [Finset.sum_congr rfl (fun s _ => heq s), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.mul_one]
  -- Collect the pairwise disjoint bad-event sets `F k` across scales `k ∈ Icc 4 b`.
  let F : ℕ → Finset (AffineSeed b) := fun k =>
    if h : 4 ≤ k ∧ k ≤ b then
      Finset.univ.filter fun s : AffineSeed b => InBadEvent b k h.1 h.2 s
    else ∅
  have hdisj : (Finset.Icc 4 b : Set ℕ).PairwiseDisjoint F := by
    intro k₁ hk₁ k₂ hk₂ hne
    have h1 : 4 ≤ k₁ ∧ k₁ ≤ b := Finset.mem_Icc.mp hk₁
    have h2 : 4 ≤ k₂ ∧ k₂ ≤ b := Finset.mem_Icc.mp hk₂
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
    simp only [F, h1, h2, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      at hs₁ hs₂
    by_cases hlt : k₁ < k₂
    · exact inBadEvent_disjoint h1.1 h1.2 h2.1 h2.2 hlt s ⟨hs₁, hs₂⟩
    · exact inBadEvent_disjoint h2.1 h2.2 h1.1 h1.2 (by omega) s ⟨hs₂, hs₁⟩
  have hsum_extra : ∑ k ∈ Finset.Icc 4 b, ∑ s ∈ F k, extra s ≤ ∑ s : AffineSeed b, extra s := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  -- Each scale `k ∈ Icc 4 b` contributes at least `|AffineSeed b| / 256` to `∑ extra`.
  have hterm : ∀ k ∈ Finset.Icc 4 b,
      Fintype.card (AffineSeed b) ≤ 256 * ∑ s ∈ F k, extra s := by
    intro k hk
    have hk' : 4 ≤ k ∧ k ≤ b := Finset.mem_Icc.mp hk
    have hle_each : ∀ s ∈ F k, 2 ^ (k - 4) ≤ extra s := by
      intro s hs
      simp only [F, hk', and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hp := probes_ge_on_badEvent hb hk'.1 hk'.2 hs
      unfold linearProbingProbes at hp
      exact Nat.le_of_add_le_add_right hp
    have hsum_k : (F k).card * 2 ^ (k - 4) ≤ ∑ s ∈ F k, extra s := by
      calc
        (F k).card * 2 ^ (k - 4) = ∑ _s ∈ F k, 2 ^ (k - 4) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ s ∈ F k, extra s := Finset.sum_le_sum hle_each
    have hcard_k : Fintype.card (AffineSeed b) ≤ 2 ^ (k + 4) * (F k).card := by
      simpa only [F, hk', and_self, ↓reduceDIte] using card_badEvent_ge hb hk'.1 hk'.2
    have hpow8 : 256 * 2 ^ (k - 4) = 2 ^ (k + 4) := by
      have h256 : 256 = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_add]
      congr 1
      omega
    calc
      Fintype.card (AffineSeed b) ≤ 2 ^ (k + 4) * (F k).card := hcard_k
      _ = 256 * ((F k).card * 2 ^ (k - 4)) := by
        rw [← hpow8]
        ring
      _ ≤ 256 * ∑ s ∈ F k, extra s := Nat.mul_le_mul_left 256 hsum_k
  -- Sum the `b - 3` disjoint scale contributions to obtain the `Ω(log₂ m)` lower bound.
  have hsum_all : (b - 3) * Fintype.card (AffineSeed b) ≤ 256 * ∑ s : AffineSeed b, extra s := by
    calc
      (b - 3) * Fintype.card (AffineSeed b) =
          ∑ _k ∈ Finset.Icc 4 b, Fintype.card (AffineSeed b) := by
        have hIcc_card : (Finset.Icc 4 b).card = b - 3 := by
          rw [Nat.card_Icc]
          omega
        rw [Finset.sum_const, hIcc_card, smul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 4 b, 256 * ∑ s ∈ F k, extra s := Finset.sum_le_sum hterm
      _ = 256 * ∑ k ∈ Finset.Icc 4 b, ∑ s ∈ F k, extra s := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * ∑ s : AffineSeed b, extra s := Nat.mul_le_mul_left 256 hsum_extra
  rw [hsplit, Nat.mul_add]
  linarith

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
