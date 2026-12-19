/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Sunflowers.LocalFilter
public import CslibFrontier.Foundations.Combinatorics.Sunflowers.WordTransfer
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Broadcast codes, binary error correction, and alphabet-uniform equality filters

This module formalizes the controlled broadcast and recursive equality-filter construction of
[OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], built directly on
`Cslib.PartyTensor`, `Cslib.PartyTensor.AdditiveSpectralPoint`, `ControlMap`, and `fourierMatrix`:

* **Broadcast parameters and codes (`BroadcastCode`):** Pigeonhole selection of spherical and
  orthogonal-slice embeddings `H`, `V` into `{0, ..., q - 1}^m` (`BroadcastCode.nonempty_of_card`)
  together with sphere rigidity (`broadcast_relation_iff`, `broadcast_mod_relation_iff`).
* **Controlled broadcasting (`Broadcasts`, `exists_broadcast`):** Character-orthogonality
  broadcasting of a common source label to a disjoint target set at slope arbitrarily close to
  `maskDiagonalPrice φ (P ∪ T) - maskDiagonalPrice φ P`.
* **Binary error correction (`CorrectionMaps`, `exists_correction`):** Pairing forward and return
  broadcasts emits the unique nonzero binary difference direction on unequal inputs.
* **Recursive equality filtering (`EqualityMaps`, `exists_equality_filter`):** Whenever a disjoint
  source-target pair `(P, T)` satisfies the strict diagonal gap
  `0 < maskDiagonalPrice φ P + maskDiagonalPrice φ T - maskDiagonalPrice φ (P ∪ T)`, the
  geometric sum of correction ratios converges to a uniform constant `C`, giving equality-filter
  devices for every finite alphabet `Fin n` with cost at most `C`.

## Main definitions

* `Cslib.Combinatorics.Sunflowers.BroadcastCode`, `broadcastDim`, `broadcastOverhead`.
* `Cslib.Combinatorics.Sunflowers.Broadcasts`, `CorrectionMaps`, `EqualityMaps`.

## Main results

* `Cslib.Combinatorics.Sunflowers.BroadcastCode.nonempty_of_card`,
  `broadcast_relation_iff`, `broadcast_mod_relation_iff`.
* `Cslib.Combinatorics.Sunflowers.exists_broadcast`, `exists_correction`,
  `filter_step_maps`, `exists_equality_filter_of_corrections`, `exists_equality_filter`.

## References

* [OpenAI, *An Exponential Bound for Sunflowers*][OpenAI2026Sunflowers], source revision
  `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Combinatorics.Sunflower.{BroadcastParameters,
  BroadcastCode,Rigidity,Broadcast,CorrectionSpec,Correction,Filter,Summability,FilterBound,
  PositiveFilter}`)
-/

public section

namespace Cslib.Combinatorics.Sunflowers

open Finset Cslib.PartyTensor
open scoped BigOperators

section BroadcastParameters

/-- Box dimension `h + 6` for broadcasting with excess slope `6 / h`. -/
@[expose] def broadcastDim (h : ℕ) : ℕ := h + 6

private def broadcastDepth (h b : ℕ) : ℕ := b / h + broadcastDim h + 2

private def broadcastSide (h b : ℕ) : ℕ := 2 ^ broadcastDepth h b

private def broadcastModulus (h b sites : ℕ) : ℕ := 2 ^ (broadcastDepth h b + sites)

private def broadcastBits (h b sites : ℕ) : ℕ := (broadcastDepth h b + sites) * broadcastDim h

/-- Alphabet-independent additive broadcast overhead at slope parameter `h`. -/
@[expose] def broadcastOverhead (sites h : ℕ) : ℝ :=
  (broadcastDim h : ℝ) * ((broadcastDim h : ℝ) + 2 + sites)

private theorem broadcastModulus_pos (h b sites : ℕ) : 0 < broadcastModulus h b sites := by
  unfold broadcastModulus
  positivity

private theorem broadcastSide_pos (h b : ℕ) : 0 < broadcastSide h b := by
  unfold broadcastSide
  positivity

private theorem broadcastModulus_pow_dim (h b sites : ℕ) :
    broadcastModulus h b sites ^ broadcastDim h = 2 ^ broadcastBits h b sites := by
  rw [broadcastModulus, broadcastBits, pow_mul]

private theorem broadcast_no_wrap (h b sites : ℕ) :
    sites * (broadcastSide h b - 1) < broadcastModulus h b sites := by
  rw [broadcastModulus, pow_add, mul_comm (2 ^ broadcastDepth h b)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le (broadcastSide h b) 1))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := sites)) (broadcastSide_pos h b))

private theorem box_bucket_bound (h b : ℕ) :
    1 + broadcastDim h * (broadcastSide h b - 1) ^ 2 ≤ broadcastSide h b ^ 3 := by
  let m := broadcastDim h
  let q := broadcastSide h b
  have hmq : m + 1 ≤ q := by
    have hmd : m ≤ broadcastDepth h b :=
      (Nat.le_add_left m (b / h)).trans (Nat.le_add_right _ 2)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hmd (Nat.lt_two_pow_self (n := broadcastDepth h b)))
  have hq : 0 < q := broadcastSide_pos h b
  have sq : 1 ≤ q ^ 2 := Nat.succ_le_of_lt (pow_pos hq 2)
  calc
    1 + m * (q - 1) ^ 2 ≤ q ^ 2 + m * q ^ 2 := by
      gcongr
      exact Nat.sub_le _ _
    _ = (m + 1) * q ^ 2 := by ring
    _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hmq
    _ = q ^ 3 := by ring

private theorem broadcast_code_capacity {h : ℕ} (hh : 0 < h) (b : ℕ) :
    (1 + broadcastDim h * (broadcastSide h b - 1) ^ 2) ^ 2 * 2 ^ b ≤
      broadcastSide h b ^ broadcastDim h := by
  have hb : b ≤ broadcastDepth h b * h := by
    have hr := Nat.mod_lt b hh
    have hdiv := Nat.div_add_mod b h
    unfold broadcastDepth
    rw [Nat.add_mul, Nat.add_mul, mul_comm (b / h)]
    omega
  have hcap : 2 ^ b ≤ broadcastSide h b ^ h := by
    rw [broadcastSide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hb
  calc
    _ ≤ (broadcastSide h b ^ 3) ^ 2 * broadcastSide h b ^ h := by
      gcongr
      exact box_bucket_bound h b
    _ = broadcastSide h b ^ (h + 6) := by rw [← pow_mul, pow_add, mul_comm]

private theorem broadcastBits_le {h : ℕ} (hh : 0 < h) (b sites : ℕ) :
    (broadcastBits h b sites : ℝ) ≤
      (1 + 6 / (h : ℝ)) * b + broadcastOverhead sites h := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hdiv : ((b / h : ℕ) : ℝ) ≤ b / h := Nat.cast_div_le
  unfold broadcastBits broadcastDepth broadcastOverhead
  push_cast
  calc
    _ ≤ ((b : ℝ) / h + broadcastDim h + 2 + sites) * broadcastDim h := by gcongr
    _ = _ := by
      unfold broadcastDim
      push_cast
      field_simp
      ring

end BroadcastParameters

section BroadcastCodes

/-- A finite code for broadcasting a shared label: `H` maps control symbols to a common integer
sphere, and for each control `x`, `V x` maps source indices to a sphere in a hyperplane orthogonal
to `H x`. -/
structure BroadcastCode (m q N : ℕ) where
  /-- Embedding of control symbols into the box `{0, ..., q - 1}^m`. -/
  H : Fin N ↪ (Fin m → Fin q)
  /-- Embedding of source indices for each fixed control symbol. -/
  V : Fin N → Fin N ↪ (Fin m → Fin q)
  /-- All `H x` lie on the same sphere. -/
  H_norm : ∀ x y, (∑ j, (H x j : ℕ) ^ 2) = ∑ j, (H y j : ℕ) ^ 2
  /-- For fixed `x`, all `V x y` lie on the same sphere. -/
  V_norm : ∀ x y z, (∑ j, (V x y j : ℕ) ^ 2) = ∑ j, (V x z j : ℕ) ^ 2
  /-- For fixed `x`, all `V x y` have the same inner product with `H x`. -/
  dot_eq : ∀ x y z,
    (∑ j, (H x j : ℕ) * (V x y j : ℕ)) = ∑ j, (H x j : ℕ) * (V x z j : ℕ)

namespace BroadcastCode

private theorem exists_constant_embedding {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] {N : ℕ} (f : α → β) (h : Fintype.card β * N ≤ Fintype.card α) :
    ∃ e : Fin N ↪ α, ∀ x y, f (e x) = f (e y) := by
  classical
  obtain ⟨v, hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin N) (by simpa using hv)
  have hf (x : Fin N) : f (e x) = v := by simpa using he (Set.mem_range_self x)
  exact ⟨e, fun x y => (hf x).trans (hf y).symm⟩

private def dot {m q : ℕ} (a b : Fin m → Fin q) : ℕ :=
  ∑ j, (a j : ℕ) * (b j : ℕ)

private theorem dot_le {m q : ℕ} (a b : Fin m → Fin q) :
    dot a b ≤ m * (q - 1) ^ 2 := by
  have hab (j : Fin m) : (a j : ℕ) * (b j : ℕ) ≤ (q - 1) ^ 2 := by
    have ha := (a j).isLt
    have hb := (b j).isLt
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ ∑ _j : Fin m, (q - 1) ^ 2 := Finset.sum_le_sum fun j _ => hab j
    _ = _ := by simp

/-- Pigeonhole existence of a `BroadcastCode m q N` whenever
`(1 + m * (q - 1) ^ 2) ^ 2 * N ≤ q ^ m`. -/
theorem nonempty_of_card {m q N : ℕ}
    (h : (1 + m * (q - 1) ^ 2) ^ 2 * N ≤ q ^ m) :
    Nonempty (BroadcastCode m q N) := by
  let B := 1 + m * (q - 1) ^ 2
  have hB : 0 < B := by dsimp [B]; omega
  let : NeZero B := ⟨Nat.ne_of_gt hB⟩
  let val (a b : Fin m → Fin q) : Fin B := ⟨dot a b, by
    have := dot_le a b
    dsimp [B]
    omega⟩
  let radius (b : Fin m → Fin q) := val b b
  have h₂ : Fintype.card (Fin B × Fin B) * N ≤ Fintype.card (Fin m → Fin q) := by
    simpa [B, pow_two] using h
  obtain ⟨H, hH⟩ := exists_constant_embedding
    (fun b : Fin m → Fin q => (radius b, radius b)) h₂
  have hV (x : Fin N) := exists_constant_embedding
    (fun b : Fin m → Fin q => (radius b, val (H x) b)) h₂
  choose V hV using hV
  refine ⟨⟨H, V, ?_, ?_, ?_⟩⟩
  · intro x y
    simpa [radius, val, dot, pow_two] using
      congrArg (fun z : Fin B × Fin B => z.1.val) (hH x y)
  · intro x y z
    simpa [radius, val, dot, pow_two] using
      congrArg (fun p : Fin B × Fin B => p.1.val) (hV x y z)
  · intro x y z
    exact congrArg (fun p : Fin B × Fin B => p.2.val) (hV x y z)

end BroadcastCode

end BroadcastCodes

section Rigidity

private theorem sphere_rigidity_int {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℤ) (w : Z → D → ℤ)
    (hn : ∀ z, ∑ i, (w z i) ^ 2 = ∑ i, (u i) ^ 2)
    (hd : ∑ z, ∑ i, u i * w z i = Fintype.card Z * ∑ i, (u i) ^ 2) :
    ∀ z, w z = u := by
  classical
  have hdist (z : Z) :
      ∑ i, (w z i - u i) ^ 2 = 2 * ((∑ i, (u i) ^ 2) - ∑ i, u i * w z i) := by
    calc
      _ = ∑ i, ((w z i) ^ 2 + (u i) ^ 2 - 2 * (u i * w z i)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hn]; ring
  have hz : ∑ z, ∑ i, (w z i - u i) ^ 2 = 0 := by
    simp_rw [hdist]
    rw [← mul_sum, sum_sub_distrib, hd, sum_const, card_univ, nsmul_eq_mul]
    ring
  intro z
  have hz' := (sum_eq_zero_iff_of_nonneg fun z _ => sum_nonneg
    fun i _ => sq_nonneg (w z i - u i)).mp hz z (mem_univ _)
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w z i - u i)).mp
    hz' i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

private theorem sphere_rigidity {D Z : Type*} [Fintype D] [Fintype Z]
    (u : D → ℕ) (w : Z → D → ℕ)
    (hn : ∀ z, ∑ i, (w z i) ^ 2 = ∑ i, (u i) ^ 2)
    (hd : ∑ z, ∑ i, u i * w z i = Fintype.card Z * ∑ i, (u i) ^ 2) :
    ∀ z, w z = u := by
  classical
  have he := sphere_rigidity_int (fun i => (u i : ℤ)) (fun z i => (w z i : ℤ))
    (fun z => by exact_mod_cast hn z) (by exact_mod_cast hd)
  intro z
  funext i
  exact_mod_cast congrFun (he z) i

private theorem dot_sum {D Z : Type*} [Fintype D] [Fintype Z] (u : D → ℕ) (w : Z → D → ℕ) :
    ∑ i, u i * (∑ z, w z i) = ∑ z, ∑ i, u i * w z i := by
  simp_rw [mul_sum]
  exact sum_comm

private theorem dot_multiple {D : Type*} [Fintype D] (u v : D → ℕ) (c : ℕ) :
    ∑ i, u i * (c * v i) = c * ∑ i, u i * v i := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => Nat.mul_left_comm _ _ _

/-- On a common sphere for targets and a common spherical slice for sources, the integer broadcast
relation characterizes exact agreement. -/
theorem broadcast_relation_iff {D Z J : Type*} [Fintype D] [Fintype Z] [Fintype J]
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (hg : ∀ z, ∑ i, (g z i) ^ 2 = ∑ i, (u i) ^ 2)
    (hv : ∀ j, ∑ i, (v j i) ^ 2 = ∑ i, (v₀ i) ^ 2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    (∀ i, (∑ z, g z i) + Fintype.card J * v₀ i = Fintype.card Z * u i + ∑ j, v j i) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  classical
  constructor
  · intro h
    have hpair := sum_congr (s₁ := (univ : Finset D)) rfl
      fun i _ => congrArg (u i * ·) (h i)
    simp only [Nat.mul_add, sum_add_distrib, dot_sum, dot_multiple] at hpair
    simp_rw [huv] at hpair
    simp only [sum_const, card_univ, nsmul_eq_mul] at hpair
    have htarget : ∀ z, g z = u := by
      apply sphere_rigidity u g hg
      simpa only [sq, Nat.cast_id, Nat.add_right_cancel_iff] using hpair
    have hsource (i : D) : (∑ j, v j i) = Fintype.card J * v₀ i := by
      simpa only [htarget, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
        Nat.add_left_cancel_iff] using (h i).symm
    refine ⟨htarget, sphere_rigidity v₀ v hv ?_⟩
    simp_rw [sq]
    rw [← dot_sum, ← dot_multiple]
    simp_rw [hsource]
  · rintro ⟨ht, hs⟩ i
    simp [ht, hs]

private theorem sum_box_le {q : ℕ} {I : Type*} [Fintype I] (f : I → ℕ)
    (hf : ∀ x, f x ≤ q - 1) : ∑ x, f x ≤ Fintype.card I * (q - 1) := by
  simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset I))
    (g := fun _ => q - 1) fun x _ => hf x

/-- Modular version of `broadcast_relation_iff` in `D → ZMod L` without wrap-around. -/
theorem broadcast_mod_relation_iff {D Z J : Type*} [Fintype D] [Fintype Z] [Fintype J]
    {q L : ℕ} (hL : (Fintype.card Z + Fintype.card J) * (q - 1) < L)
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (bu : ∀ i, u i ≤ q - 1) (bv₀ : ∀ i, v₀ i ≤ q - 1)
    (bg : ∀ z i, g z i ≤ q - 1) (bv : ∀ j i, v j i ≤ q - 1)
    (hg : ∀ z, ∑ i, (g z i) ^ 2 = ∑ i, (u i) ^ 2)
    (hv : ∀ j, ∑ i, (v j i) ^ 2 = ∑ i, (v₀ i) ^ 2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    ((∑ z, fun i => (g z i : ZMod L)) + Fintype.card J • (fun i => (v₀ i : ZMod L)) =
       Fintype.card Z • (fun i => (u i : ZMod L)) + ∑ j, fun i => (v j i : ZMod L)) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  classical
  rw [← broadcast_relation_iff u v₀ g v hg hv huv, add_mul] at *
  constructor
  · intro h i
    have h₁ := lt_of_le_of_lt (Nat.add_le_add (sum_box_le (g · i) (bg · i))
      (Nat.mul_le_mul_left _ (bv₀ i))) hL
    have h₂ := lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (bu i))
      (sum_box_le (v · i) (bv · i))) hL
    have e : (((∑ z, g z i) + Fintype.card J * v₀ i : ℕ) : ZMod L) =
        ((Fintype.card Z * u i + ∑ j, v j i : ℕ) : ZMod L) := by
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using
        congrFun h i
    simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using
      congrArg ZMod.val e
  · intro h
    funext i
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using
      congrArg (Nat.cast (R := ZMod L)) (h i)

end Rigidity

noncomputable section BroadcastAndCorrection

variable {I A : Type} [Fintype I] [DecidableEq I]

/-- A controlled tensor restriction from `R` to `Q` plus a target copy of the common source
symbol in `A`. -/
@[expose] def Broadcasts (P T : Finset I) (A : Type) (R Q : PartyTensor ℂ I) : Prop :=
  ∃ M : ControlMap (fun _ : I => A) R.Index (fun i => Q.Index i × MaskLeg T A i),
    ∀ (a : A) (c : I → A), (∀ i ∈ P, c i = a) →
      ∀ y, M.eval c R.entry y = Q.entry (fun i => (y i).1) *
        open Classical in if (fun i => (y i).2) = (fun _ _ => a) then 1 else 0

private def bPhase {Γ : Type} [AddCommGroup Γ] (P T : Finset I) (s : I)
    (H : A → Γ) (V : A → A → Γ) (i : I) (c : A)
    (y : MaskLeg P A i × MaskLeg T A i) : Γ :=
  if hp : i ∈ P then
    if i = s then (P.erase s).card • V c (y.1 hp) - T.card • H c
    else -V c (y.1 hp)
  else if ht : i ∈ T then H (y.2 ht) else 0

omit [Fintype I] in
private theorem sum_bPhase {Γ : Type} [AddCommGroup Γ] (P T : Finset I)
    (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (H : A → Γ) (V : A → A → Γ) (a : A) (c : I → A)
    (hc : ∀ i ∈ P, c i = a) (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, bPhase P T s H V i (c i) (y i)) = 0 ↔
      (∑ z : T, H ((y z).2 z.property)) + (P.erase s).card • V a ((y s).1 hs) =
        T.card • H a + ∑ j : P.erase s, V a ((y j).1 (Finset.mem_of_mem_erase j.property)) := by
  classical
  let f (i : I) := bPhase P T s H V i (c i) (y i)
  have hex : (∑ i ∈ P.erase s, f i) =
      -(∑ j : P.erase s, V a ((y j).1 (Finset.mem_of_mem_erase j.property))) := by
    rw [← Finset.sum_coe_sort, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := Finset.mem_erase.mp j.property
    simp [f, bPhase, h.1, h.2, hc j h.2]
  have htar : (∑ i ∈ T, f i) = ∑ z : T, H ((y z).2 z.property) := by
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz : (z : I) ∉ P := fun hp => Finset.disjoint_left.mp hPT hp z.property
    simp [f, bPhase, hz, z.property]
  have hsrc : f s = (P.erase s).card • V a ((y s).1 hs) - T.card • H a := by
    simp [f, bPhase, hs, hc s hs]
  change (∑ i ∈ P ∪ T, f i) = 0 ↔ _
  rw [Finset.sum_union hPT, ← Finset.sum_erase_add P f hs, hex, hsrc, htar]
  exact ⟨fun h => sub_eq_zero.mp (by convert h using 1; abel),
    fun h => by convert sub_eq_zero.mpr h using 1; abel⟩

omit [Fintype I] in
private theorem zero_sum_agrees {m q N L : ℕ} (d : BroadcastCode m q N) (e : A ≃ Fin N)
    (P T : Finset I) (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (hL : (T.card + (P.erase s).card) * (q - 1) < L)
    (a : A) (c : I → A) (hc : ∀ i ∈ P, c i = a)
    (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, bPhase P T s
      (fun x j => ((d.H (e x) j : ℕ) : ZMod L))
      (fun x t j => ((d.V (e x) (e t) j : ℕ) : ZMod L)) i (c i) (y i)) = 0 ↔
      (∀ i (hi : i ∈ P), (y i).1 hi = (y s).1 hs) ∧
      ((fun i => (y i).2) = (fun _ _ => a)) := by
  classical
  rw [sum_bPhase P T hPT s hs _ _ a c hc]
  let h (x : A) (i : Fin m) : ℕ := d.H (e x) i
  let v (x : A) (i : Fin m) : ℕ := d.V (e a) (e x) i
  let idx (j : P.erase s) := (y j).1 (Finset.mem_of_mem_erase j.property)
  let tar (z : T) := (y z).2 z.property
  let t₀ := (y s).1 hs
  have hinj : Function.Injective h := fun x z he =>
    e.injective (d.H.injective (funext fun i => Fin.ext (congrFun he i)))
  have vinj : Function.Injective v := fun x z he =>
    e.injective ((d.V (e a)).injective (funext fun i => Fin.ext (congrFun he i)))
  have hb (x : Fin q) : x.val ≤ q - 1 := by have := x.isLt; omega
  have rel := broadcast_mod_relation_iff (D := Fin m) (Z := T) (J := P.erase s)
    (q := q) (L := L) (by simpa using hL) (h a) (v t₀)
    (fun z => h (tar z)) (fun j => v (idx j))
    (fun _ => hb _) (fun _ => hb _) (fun _ _ => hb _) (fun _ _ => hb _)
    (fun _ => d.H_norm _ _) (fun _ => d.V_norm _ _ _) (fun _ => d.dot_eq _ _ _)
  simp only [Fintype.card_coe] at rel
  refine rel.trans ⟨?_, ?_⟩
  · rintro ⟨ht, hp⟩
    refine ⟨fun i hi => ?_, funext fun i => funext fun hi => hinj (ht ⟨i, hi⟩)⟩
    by_cases hsame : i = s
    · subst i; rfl
    · exact vinj (hp ⟨i, Finset.mem_erase.mpr ⟨hsame, hi⟩⟩)
  · rintro ⟨hp, ht⟩
    exact ⟨fun z => congrArg h (congrFun (congrFun ht z) z.property),
      fun j => congrArg v (hp j (Finset.mem_of_mem_erase j.property))⟩

private theorem broadcasts_code [Fintype A] [DecidableEq A] {m q N L : ℕ} [NeZero L]
    (d : BroadcastCode m q N) (e : A ≃ Fin N) (P T : Finset I) (hPT : Disjoint P T)
    (s : I) (hs : s ∈ P) (hL : (T.card + (P.erase s).card) * (q - 1) < L) :
    Broadcasts P T A (maskDiagonal (P ∪ T) (AddChar (Fin m → ZMod L) ℂ)) (maskDiagonal P A) := by
  classical
  let H (x : A) (j : Fin m) : ZMod L := (d.H (e x) j : ℕ)
  let V (x t : A) (j : Fin m) : ZMod L := (d.V (e x) (e t) j : ℕ)
  refine ⟨fourierMatrix (P ∪ T) s (bPhase P T s H V), fun a c hc y => ?_⟩
  change ∀ i, MaskLeg P A i × MaskLeg T A i at y
  refine (eval_fourierMatrix (P ∪ T) s (bPhase P T s H V) c y).trans ?_
  rw [maskDiagonal_entry_at hs (fun i => (y i).1),
    if_congr (zero_sum_agrees d e P T hPT s hs hL a c hc y) rfl rfl]
  split_ifs <;> simp_all

/-- Existence of a controlled broadcast from `P` to a disjoint set `T` over any `2 ^ b`-element
alphabet `A`, with log-price slope `maskDiagonalPrice φ (P ∪ T) - maskDiagonalPrice φ P + 6 / h`. -/
theorem exists_broadcast [Nonempty I] [Fintype A]
    (φ : AdditiveSpectralPoint ℂ I)
    (P T : Finset I) (hP : P.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) (hA : Fintype.card A = 2 ^ b) :
    ∃ R Q : PartyTensor ℂ I, (∃ x, R.entry x ≠ 0) ∧ (∃ x, Q.entry x ≠ 0) ∧
      Broadcasts P T A R Q ∧
      logPrice φ R - logPrice φ Q ≤
        (maskDiagonalPrice φ (P ∪ T) - maskDiagonalPrice φ P + 6 / (h : ℝ)) * b +
          broadcastOverhead (Fintype.card I) h := by
  classical
  have : Nonempty A := Fintype.card_pos_iff.mp (by rw [hA]; positivity)
  obtain ⟨s, hs⟩ := hP
  let sites := Fintype.card I
  let L := broadcastModulus h b sites
  let m := broadcastDim h
  let q := broadcastSide h b
  let : NeZero L := ⟨(broadcastModulus_pos _ _ _).ne'⟩
  obtain ⟨code⟩ := BroadcastCode.nonempty_of_card (broadcast_code_capacity hh b)
  let e : A ≃ Fin (2 ^ b) := Fintype.equivOfCardEq (by simpa using hA)
  have hcard : T.card + (P.erase s).card ≤ sites := by
    dsimp [sites]
    finset_card [hPT, hs]
  have hn : (T.card + (P.erase s).card) * (q - 1) < L :=
    (Nat.mul_le_mul_right _ hcard).trans_lt (broadcast_no_wrap h b sites)
  let D := AddChar (Fin m → ZMod L) ℂ
  have hk : (P ∪ T).Nonempty := ⟨s, Finset.mem_union_left _ hs⟩
  refine ⟨maskDiagonal (P ∪ T) D, maskDiagonal P A,
    maskDiagonal_exists_ne_zero hk D, maskDiagonal_exists_ne_zero ⟨s, hs⟩ A,
    broadcasts_code code e P T hPT s hs hn, ?_⟩
  have dcard : Fintype.card D = 2 ^ broadcastBits h b sites := by
    simp [D, AddChar.card_eq, ZMod.card, L, m, broadcastModulus_pow_dim]
  rw [logPrice_maskDiagonal φ hk D, logPrice_maskDiagonal φ ⟨s, hs⟩ A, dcard, hA]
  push_cast
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have wpos := maskDiagonalPrice_nonneg φ (P ∪ T)
  have wle := maskDiagonalPrice_le_one φ (P ∪ T)
  have hbits := broadcastBits_le hh b sites
  have costnn : 0 ≤ broadcastOverhead sites h := by unfold broadcastOverhead; positivity
  have hover : 0 ≤ 6 / (h : ℝ) * (b : ℝ) + broadcastOverhead sites h := by positivity
  have hu := mul_le_mul_of_nonneg_left hbits wpos
  have hv := mul_le_mul_of_nonneg_right wle hover
  linarith only [hu, hv]

/-- Controlled correction maps emitting the unique nonzero difference direction on unequal
`BinaryWord (b + 1)` controls. -/
@[expose] def CorrectionMaps (P T : Finset I) (b : ℕ) (U V : PartyTensor ℂ I) : Prop :=
  ∃ M : ControlMap (fun _ : I => BinaryWord (b + 1)) U.Index
      (V * maskDiagonal (P ∪ T) (BinaryDirection (b + 1))).Index,
    ∀ x y (c : I → BinaryWord (b + 1)), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) →
      ∀ o, M.eval c U.entry o = V.entry (fun i => (o i).1) *
        ∑ p : BinaryDirection (b + 1), if p.val = x + y then
          open Classical in (if (fun i => (o i).2) = (fun _ _ => p) then 1 else 0) else 0

private theorem sum_dir_eq_indicator {b : ℕ} (K : Finset I) (hK : K.Nonempty)
    (q : ∀ i, MaskLeg K (BinaryDirection (b + 1)) i) (z : BinaryWord (b + 1)) :
    (∑ d : BinaryDirection (b + 1), open Classical in if d.val = z then
        (if q = (fun _ _ => d) then (1 : ℂ) else 0) else 0) =
      open Classical in if ∀ i (h : i ∈ K), (q i h).val = z then 1 else 0 := by
  classical
  obtain ⟨j, hj⟩ := hK
  by_cases ha : ∀ i (h : i ∈ K), (q i h).val = z
  · have hq : q = fun _ _ => q j hj :=
      funext fun i => funext fun hi => Subtype.ext ((ha i hi).trans (ha j hj).symm)
    rw [ite_eq_left ha, Finset.sum_eq_single (q j hj)]
    · rw [ite_eq_left (ha j hj), ite_eq_left hq]
    · exact fun e _ he => ite_eq_right fun h => he (Subtype.ext (h.trans (ha j hj).symm))
    · simp
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : d.val = z
    · simp [hd, show q ≠ (fun _ _ => d) from fun h => ha fun i hi => by simpa [h] using hd]
    · simp [hd]

private theorem binary_decode {b : ℕ} (p : BinaryDirection b) (x y : BinaryWord b) :
    p.val + y = x ↔ p.val = x + y := by
  have bit : ∀ a v w : ZMod 2, a + w = v ↔ a = v + w := by decide
  exact ⟨fun h => funext fun i => (bit _ _ _).mp (congrFun h i),
    fun h => funext fun i => (bit _ _ _).mpr (congrFun h i)⟩

private theorem correction_maps {b : ℕ} (P T : Finset I) (hT : T.Nonempty)
    (R₁ Q₁ R₂ Q₂ : PartyTensor ℂ I)
    (h₁ : Broadcasts P T (BinaryWord (b + 1)) R₁ Q₁)
    (h₂ : Broadcasts T P (BinaryWord (b + 1)) R₂ Q₂) :
    CorrectionMaps P T b (R₁ * R₂) (Q₁ * Q₂) := by
  classical
  obtain ⟨M, hM⟩ := h₁
  obtain ⟨N, hN⟩ := h₂
  let left (i : I) (c : BinaryWord (b + 1)) (q : MaskLeg (P ∪ T) (BinaryDirection (b + 1)) i) :
      MaskLeg T (BinaryWord (b + 1)) i := fun hi => (q (Finset.mem_union_right P hi)).val + c
  let right (i : I) (q : MaskLeg (P ∪ T) (BinaryDirection (b + 1)) i) :
      MaskLeg P (BinaryWord (b + 1)) i := fun hi => (q (Finset.mem_union_left T hi)).val
  let ctrl (i : I) (c : BinaryWord (b + 1)) (q : MaskLeg (P ∪ T) (BinaryDirection (b + 1)) i) :=
    if hi : i ∈ T then (q (Finset.mem_union_right P hi)).val else c
  refine ⟨fun i c => Matrix.of fun o a =>
      M i c (o.1.1, left i c o.2) a.1 * N i (ctrl i c o.2) (o.1.2, right i o.2) a.2,
    fun x y c hP hT' o => ?_⟩
  let q (i : I) : MaskLeg (P ∪ T) (BinaryDirection (b + 1)) i := (o i).2
  let a₁ i := ((o i).1.1, left i (c i) (q i))
  let a₂ i := ((o i).1.2, right i (q i))
  let c₂ i := ctrl i (c i) (q i)
  refine (ControlMap.eval_prodMap (C := fun _ : I => Unit) (fun i _ => M i (c i))
    (fun i _ => N i (c₂ i)) (fun _ => ()) R₁.entry R₂.entry (fun i => (a₁ i, a₂ i))).trans ?_
  change M.eval c R₁.entry a₁ * N.eval c₂ R₂.entry a₂ = _
  refine Eq.trans (b := ((Q₁ * Q₂).entry fun i => (o i).1) *
      if ∀ i (hi : i ∈ P ∪ T), (q i hi).val = x + y then 1 else 0) ?_
    (congrArg (((Q₁ * Q₂).entry fun i => (o i).1) * ·)
      ((sum_dir_eq_indicator (P ∪ T) (hT.mono Finset.subset_union_right) q (x + y)).symm.trans
        (Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | rfl | contradiction)))
  rw [hM x c hP]
  have ht : ((fun i => (a₁ i).2) = fun _ _ => x) ↔
      ∀ i (hi : i ∈ T), (q i (Finset.mem_union_right P hi)).val = x + y :=
    ⟨fun hh i hi => (binary_decode _ x y).mp
        (by simpa [a₁, left, hT' i hi] using congrFun (congrFun hh i) hi),
      fun hh => funext fun i => funext fun hi =>
        by simpa [a₁, left, hT' i hi] using (binary_decode _ x y).mpr (hh i hi)⟩
  have hp : ((fun i => (a₂ i).2) = fun _ _ => x + y) ↔
      ∀ i (hi : i ∈ P), (q i (Finset.mem_union_left T hi)).val = x + y :=
    ⟨fun hh i hi => congrFun (congrFun hh i) hi, fun hh => funext fun i => funext (hh i)⟩
  have hu : (∀ i (hi : i ∈ P ∪ T), (q i hi).val = x + y) ↔
      ((∀ i (hi : i ∈ P), (q i (Finset.mem_union_left T hi)).val = x + y) ∧
        (∀ i (hi : i ∈ T), (q i (Finset.mem_union_right P hi)).val = x + y)) :=
    ⟨fun h => ⟨fun i hi => h i _, fun i hi => h i _⟩,
      fun ⟨hp', ht'⟩ i hi => (Finset.mem_union.1 hi).elim (hp' i) (ht' i)⟩
  by_cases h : ∀ i (hi : i ∈ T), (q i (Finset.mem_union_right P hi)).val = x + y
  · have hc₂ : ∀ i ∈ T, c₂ i = x + y := fun i hi => by simpa [c₂, ctrl, hi] using h i hi
    rw [ite_eq_left (ht.mpr h), hN (x + y) c₂ hc₂]
    by_cases hp' : ∀ i (hi : i ∈ P), (q i (Finset.mem_union_left T hi)).val = x + y
    · rw [ite_eq_left (hp.mpr hp'), ite_eq_left (hu.mpr ⟨hp', h⟩)]
      simp only [mul_one, mul_entry, a₁, a₂]
    · rw [ite_eq_right (mt hp.mp hp'), ite_eq_right fun H => hp' (hu.mp H).1]
      simp only [mul_zero]
  · rw [ite_eq_right (mt ht.mp h), ite_eq_right fun H => h (hu.mp H).2]
    simp only [mul_zero, zero_mul]

/-- Existence of binary correction maps with cost slope arbitrarily close to
`maskDiagonalPrice φ (P ∪ T) - (maskDiagonalPrice φ P + maskDiagonalPrice φ T -
maskDiagonalPrice φ (P ∪ T))`. -/
theorem exists_correction [Nonempty I] (φ : AdditiveSpectralPoint ℂ I)
    (P T : Finset I) (hP : P.Nonempty) (hT : T.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) :
    ∃ U V : PartyTensor ℂ I, (∃ x, U.entry x ≠ 0) ∧ (∃ x, V.entry x ≠ 0) ∧
      CorrectionMaps P T b U V ∧
      logPrice φ U - logPrice φ V ≤
        (maskDiagonalPrice φ (P ∪ T) -
          (maskDiagonalPrice φ P + maskDiagonalPrice φ T - maskDiagonalPrice φ (P ∪ T)) +
          12 / (h : ℝ)) * (b + 1 : ℕ) + 2 * broadcastOverhead (Fintype.card I) h := by
  classical
  obtain ⟨R₁, Q₁, hR₁, hQ₁, hB₁, e₁⟩ :=
    exists_broadcast (A := BinaryWord (b + 1)) φ P T hP hPT hh _ (card_binaryWord _)
  obtain ⟨R₂, Q₂, hR₂, hQ₂, hB₂, e₂⟩ :=
    exists_broadcast (A := BinaryWord (b + 1)) φ T P hT hPT.symm hh _ (card_binaryWord _)
  refine ⟨R₁ * R₂, Q₁ * Q₂, mul_exists_ne_zero hR₁ hR₂, mul_exists_ne_zero hQ₁ hQ₂,
    correction_maps P T hT R₁ Q₁ R₂ Q₂ hB₁ hB₂, ?_⟩
  rw [logPrice_mul φ hR₁ hR₂, logPrice_mul φ hQ₁ hQ₂]
  rw [Finset.union_comm T P] at e₂
  linear_combination e₁ + e₂

end BroadcastAndCorrection

noncomputable section RecursiveFilter

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A promised equality test between `P` and `T` over alphabet `A`: outputs `Q` when the common
symbols on `P` and `T` agree, and `0` when they disagree. -/
@[expose] def EqualityMaps (P T : Finset I) (A : Type) (R Q : PartyTensor ℂ I) : Prop :=
  ∃ M : ControlMap (fun _ : I => A) R.Index Q.Index, ∀ x y (c : I → A),
    (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      M.eval c R.entry o = open Classical in if x = y then Q.entry o else 0

/-- Restricting the control alphabet along an embedding preserves `EqualityMaps`. -/
theorem EqualityMaps.precompose {P T : Finset I} {R Q : PartyTensor ℂ I}
    {A B : Type} (e : B ↪ A) (h : EqualityMaps P T A R Q) :
    EqualityMaps P T B R Q := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨M.pre (fun _ => e), fun x y c hc₁ hc₂ o => ?_⟩
  rw [ControlMap.eval_pre, hM (e x) (e y) (fun i => e (c i))
    (fun i hi => congrArg e (hc₁ i hi)) (fun i hi => congrArg e (hc₂ i hi))]
  by_cases hxy : x = y <;> simp [hxy, e.injective.eq_iff]

private def readDir {K : Finset I} {b : ℕ} (i : I)
    (a : MaskLeg K (BinaryDirection (b + 1)) i) : BinaryDirection (b + 1) :=
  if h : i ∈ K then a h else Classical.choice inferInstance

private def matchMap (K : Finset I) {b : ℕ} {R Q : PartyTensor ℂ I}
    (V : PartyTensor ℂ I) (M : ControlMap (fun _ : I => BinaryWord b) R.Index Q.Index) :
    let D := maskDiagonal K (BinaryDirection (b + 1))
    ControlMap (fun _ : I => BinaryWord (b + 1)) (R * (V * D)).Index (Q * (V * D)).Index :=
  fun i c => Matrix.of fun o a =>
    M i (pairName (readDir i o.2.2) c) o.1 a.1 *
      (ControlMap.idMap (C := fun _ : I => BinaryWord (b + 1)) (A := (V * _).Index) i c) o.2 a.2

private theorem maskDiagonal_entry_eq_sum_fun {K : Finset I} {α : Type}
    [Fintype α] [DecidableEq α] (x : ∀ i, MaskLeg K α i) :
    (maskDiagonal K α).entry x =
      ∑ p : α, open Classical in if x = (fun _ _ => p) then (1 : ℂ) else 0 := by
  classical
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (funext fun i => funext fun hi => h1 i hi)).elim
  · exact (h1 fun i hi => congrFun (congrFun h2 i) hi).elim
  · rfl

private theorem matchMap_eval {P T : Finset I} {b : ℕ} {R Q : PartyTensor ℂ I}
    (V : PartyTensor ℂ I) (M : ControlMap (fun _ : I => BinaryWord b) R.Index Q.Index)
    (hM : ∀ x y (c : I → BinaryWord b), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      M.eval c R.entry o = if x = y then Q.entry o else 0)
    (x y : BinaryWord (b + 1)) (c : I → BinaryWord (b + 1))
    (hcP : ∀ i ∈ P, c i = x) (hcT : ∀ i ∈ T, c i = y) :
    let K := P ∪ T
    let D := maskDiagonal K (BinaryDirection (b + 1))
    ∀ o : ∀ i, (Q * (V * D)).Index i,
      (matchMap K V M).eval c (R * (V * D)).entry o =
        Q.entry (fun i => (o i).1) * V.entry (fun i => (o i).2.1) *
        ∑ p : BinaryDirection (b + 1), if pairName p x = pairName p y then
          open Classical in (if (fun i => (o i).2.2) = (fun _ _ => p) then 1 else 0) else 0 := by
  classical
  intro K D o
  let dir (i : I) := readDir (K := K) i (o i).2.2
  let names (i : I) := pairName (dir i) (c i)
  let N := M.pre (fun i w => pairName (dir i) w)
  have h : (matchMap K V M).eval c (R * (V * D)).entry o =
      M.eval names R.entry (fun i => (o i).1) *
        (V.entry (fun i => (o i).2.1) * D.entry (fun i => (o i).2.2)) := by
    have hcongr : (matchMap K V M).eval c (R * (V * D)).entry o =
        (N.prodMap (ControlMap.idMap (A := (V * D).Index))).eval c (R * (V * D)).entry o :=
      ControlMap.eval_congr_at _ fun _ _ => rfl
    rw [hcongr]
    exact (ControlMap.eval_prodMap N ControlMap.idMap c R.entry (V * D).entry o).trans
      (by simp [ControlMap.eval_idMap, N, names, mul_entry])
  have hD : D.entry (fun i => (o i).2.2) =
      ∑ p : BinaryDirection (b + 1), if (fun i => (o i).2.2) = (fun _ _ => p) then (1 : ℂ) else 0 :=
    (maskDiagonal_entry_eq_sum_fun (fun i => (o i).2.2)).trans
      (Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | rfl | contradiction)
  rw [h, hD, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (fun i => (o i).2.2) = (fun _ _ => p)
  · have hd (i) (hi : i ∈ K) : dir i = p := by simp [dir, readDir, hi, congrFun hp i]
    have hP (i) (hi : i ∈ P) : names i = pairName p x := by
      simp [names, hd i (Finset.mem_union_left T hi), hcP i hi]
    have hT (i) (hi : i ∈ T) : names i = pairName p y := by
      simp [names, hd i (Finset.mem_union_right P hi), hcT i hi]
    rw [hM _ _ names hP hT]
    by_cases hxy : pairName p x = pairName p y <;> simp [hp, hxy]
  · by_cases hn : pairName p x = pairName p y <;> simp [hp, hn]

private theorem equalityMaps_one (P T : Finset I) : EqualityMaps P T (BinaryWord 0) 1 1 := by
  refine ⟨ControlMap.idMap, fun x y c _ _ o => ?_⟩
  simp [Subsingleton.elim x y]

/-- One recursive step of the binary equality filter, reducing `(b + 1)`-bit equality testing to
`b`-bit equality testing plus a binary correction map. -/
theorem filter_step_maps (j : I) {P T : Finset I} {b : ℕ} {R Q U V : PartyTensor ℂ I}
    (hM : EqualityMaps P T (BinaryWord b) R Q) (hC : CorrectionMaps P T b U V) :
    let D := maskDiagonal (P ∪ T) (BinaryDirection (b + 1))
    EqualityMaps P T (BinaryWord (b + 1)) ((R * (V * D)).directSum (Q * U)) (Q * (V * D)) := by
  classical
  intro D
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C, hC⟩ := hC
  let L : ControlMap (fun _ : I => BinaryWord (b + 1)) (R * (V * D)).Index (Q * (V * D)).Index :=
    matchMap (P ∪ T) V M
  let N : ControlMap (fun _ : I => BinaryWord (b + 1)) (Q * U).Index (Q * (V * D)).Index :=
    (ControlMap.idMap (C := fun _ : I => BinaryWord (b + 1)) (A := Q.Index)).prodMap C
  refine ⟨ControlMap.diffMap j L N, fun x y c hcP hcT o => ?_⟩
  refine (ControlMap.eval_diffMap j (R * (V * D)) (Q * U) L N c o).trans ?_
  rw [matchMap_eval V M (fun a d e h1 h2 z => by
      have h := hM a d e h1 h2 z
      by_cases h' : a = d <;> simpa [h'] using h) x y c hcP hcT o]
  have hN : N.eval c (Q * U).entry o =
      Q.entry (fun i => (o i).1) * C.eval c U.entry (fun i => (o i).2) :=
    (ControlMap.eval_prodMap ControlMap.idMap C c Q.entry U.entry o).trans (by simp)
  rw [hN, hC x y c hcP hcT]
  by_cases he : x = y
  · subst y
    have hn (p : BinaryDirection (b + 1)) : p.val ≠ 0 := p.property
    simp only [binaryWord_add_self, hn, ↓reduceIte, Finset.sum_const_zero, mul_zero, sub_zero]
    have hD : (∑ p : BinaryDirection (b + 1),
        if (fun i => (o i).2.2) = (fun _ _ => p) then (1 : ℂ) else 0) =
        D.entry (fun i => (o i).2.2) :=
      ((maskDiagonal_entry_eq_sum_fun (fun i => (o i).2.2)).trans
        (Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | rfl | contradiction)).symm
    exact (congrArg (((Q.entry fun i => (o i).1) * V.entry fun i => (o i).2.1) * ·) hD).trans
      (mul_assoc _ _ _)
  · simp only [pairName_eq_iff, he, false_or, ite_false]
    ring

private theorem filterRatio_bounded_of_affine {f : ℕ → ℝ} {A d : ℝ} (hd : 0 < d)
    (hstep : ∀ b : ℕ, f (b + 1) ≤ f b + (2 : ℝ) ^ (A - d * (b : ℝ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, f b ≤ M := by
  let q := (2 : ℝ) ^ (-d)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd)
  have hq1 : 0 < 1 - q := sub_pos.mpr hq
  let reserve := (2 : ℝ) ^ A / (1 - q)
  have hr : reserve * (1 - q) = (2 : ℝ) ^ A := div_mul_cancel₀ _ hq1.ne'
  have budget (b : ℕ) : f b + reserve * q ^ b ≤ f 0 + reserve := by
    induction b with
    | zero => simp
    | succ b ih =>
      have h := hstep b
      rw [show A - d * (b : ℝ) = A + -d * (b : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num), ← hr] at h
      rw [pow_succ]
      linarith only [h, ih]
  refine ⟨max 1 (f 0 + reserve), le_max_left .., fun b => ?_⟩
  exact (le_add_of_nonneg_right (by positivity)).trans ((budget b).trans (le_max_right ..))

private theorem matchingIndex_log_lower (b : ℕ) :
    (b : ℝ) ≤ Real.logb 2 ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
  have h : 2 ^ b ≤ 2 ^ (b + 1) - 1 := by
    have hp : 0 < 2 ^ b := pow_pos (by decide) _
    rw [pow_succ]
    omega
  have h' : (2 : ℝ) ^ b ≤ ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hp : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := (pow_pos (by norm_num) _).trans_le h'
  apply (Real.le_logb_iff_rpow_le (by norm_num) hp).2
  simpa using h'

private theorem filterIncrement_le_of_cost (b : ℕ) {u v θ d B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hθ : 0 ≤ θ)
    (hc : Real.logb 2 u - Real.logb 2 v ≤ (θ - d) * ((b : ℝ) + 1) + B) :
    u / (v * ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ^ θ) ≤
      (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := by
  have hl : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : b + 1 ≠ 0))
  have hpow := Real.rpow_pos_of_pos hl θ
  apply (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hu (mul_pos hv hpow))).1
  rw [Real.logb_div hu.ne' (mul_pos hv hpow).ne', Real.logb_mul hv.ne' hpow.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hl]
  linarith only [hc, mul_le_mul_of_nonneg_left (matchingIndex_log_lower b) hθ]

private theorem exists_broadcastParameter {g : ℝ} (hg : 0 < g) :
    ∃ h : ℕ, 1 ≤ h ∧ (12 / (h : ℝ)) < g / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (24 / g)
  refine ⟨n + 1, by omega, ?_⟩
  have hn' : 24 < (n : ℝ) * g := (div_lt_iff₀ hg).mp hn
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (↑(n + 1) : ℝ))).mpr
  cast_linarith

private theorem bounded_filter_induction [Nonempty I] (φ : AdditiveSpectralPoint ℂ I)
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hbase : EqualityMaps P T (BinaryWord 0) 1 1)
    (hstep : ∀ (b : ℕ) (R Q : PartyTensor ℂ I), EqualityMaps P T (BinaryWord b) R Q →
      ∃ U V : PartyTensor ℂ I, (∃ x, U.entry x ≠ 0) ∧ (∃ x, V.entry x ≠ 0) ∧
        logPrice φ U - logPrice φ V ≤
          (maskDiagonalPrice φ (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
        let D := maskDiagonal (P ∪ T) (BinaryDirection (b + 1))
        EqualityMaps P T (BinaryWord (b + 1)) ((R * (V * D)).directSum (Q * U)) (Q * (V * D))) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : PartyTensor ℂ I, (∃ x, R.entry x ≠ 0) ∧ (∃ x, Q.entry x ≠ 0) ∧
      logPrice φ R - logPrice φ Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  classical
  let θ := maskDiagonalPrice φ (P ∪ T)
  let f : ℕ → ℝ := Nat.rec 1 fun b f => f + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ))
  have hf (b : ℕ) : f (b + 1) = f b + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := rfl
  obtain ⟨M, -, hbound⟩ := filterRatio_bounded_of_affine hd fun b => (hf b).le
  have hlevels (b : ℕ) : ∃ R Q : PartyTensor ℂ I, (∃ x, R.entry x ≠ 0) ∧ (∃ x, Q.entry x ≠ 0) ∧
      spectralValue φ R / spectralValue φ Q ≤ f b ∧ EqualityMaps P T (BinaryWord b) R Q := by
    induction b with
    | zero =>
      exact ⟨1, 1, ⟨fun _ => (), one_ne_zero⟩, ⟨fun _ => (), one_ne_zero⟩, by simp [f], hbase⟩
    | succ b ih =>
      obtain ⟨R, Q, ⟨xR, hxR⟩, ⟨xQ, hxQ⟩, hratio, hmaps⟩ := ih
      obtain ⟨U, V, ⟨xU, hxU⟩, ⟨xV, hxV⟩, hc, hnext⟩ := hstep b R Q hmaps
      let D := maskDiagonal (P ∪ T) (BinaryDirection (b + 1))
      obtain ⟨xD, hxD⟩ := maskDiagonal_exists_ne_zero hK (BinaryDirection (b + 1))
      have hvalD : spectralValue φ D = ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ^ θ := by
        simpa [D, θ] using spectralValue_maskDiagonal φ hK (BinaryDirection (b + 1))
      have hinc := filterIncrement_le_of_cost b (d := d) (B := B)
        (spectralValue_pos φ hxU) (spectralValue_pos φ hxV) (maskDiagonalPrice_nonneg φ (P ∪ T)) hc
      have hR' : 0 < spectralValue φ ((R * (V * D)).directSum (Q * U)) := by
        rw [spectralValue_directSum]
        exact add_pos
          (spectralValue_pos φ (T := R * (V * D)) (x := fun i => (xR i, (xV i, xD i)))
            (mul_ne_zero hxR (mul_ne_zero hxV hxD)))
          (spectralValue_pos φ (T := Q * U) (x := fun i => (xQ i, xU i)) (mul_ne_zero hxQ hxU))
      refine ⟨_, _, exists_entry_ne_zero_of_spectralValue_pos φ hR',
        mul_exists_ne_zero ⟨xQ, hxQ⟩ (mul_exists_ne_zero ⟨xV, hxV⟩ ⟨xD, hxD⟩), ?_, hnext⟩
      rw [spectralRatio_filter_step φ R Q U V D ⟨xQ, hxQ⟩ ⟨xV, hxV⟩ ⟨xD, hxD⟩, hvalD, hf]
      exact add_le_add hratio hinc
  refine ⟨Real.logb 2 M, fun n => ?_⟩
  obtain ⟨R, Q, ⟨xR, hxR⟩, ⟨xQ, hxQ⟩, hratio, hmaps⟩ := hlevels n
  refine ⟨R, Q, ⟨xR, hxR⟩, ⟨xQ, hxQ⟩, ?_, hmaps.precompose (binaryAlphabetEmbedding n)⟩
  have hposR := spectralValue_pos φ hxR
  have hposQ := spectralValue_pos φ hxQ
  simpa [logPrice, Real.logb_div hposR.ne' hposQ.ne'] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hposR hposQ)
      (hratio.trans (hbound n))

/-- Corrections with slope strictly below `maskDiagonalPrice φ (P ∪ T)` yield alphabet-uniform
equality filters. -/
theorem exists_equality_filter_of_corrections [Nonempty I] (φ : AdditiveSpectralPoint ℂ I)
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hcorr : ∀ b : ℕ, ∃ U V : PartyTensor ℂ I, (∃ x, U.entry x ≠ 0) ∧ (∃ x, V.entry x ≠ 0) ∧
      logPrice φ U - logPrice φ V ≤ (maskDiagonalPrice φ (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
      CorrectionMaps P T b U V) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : PartyTensor ℂ I, (∃ x, R.entry x ≠ 0) ∧ (∃ x, Q.entry x ≠ 0) ∧
      logPrice φ R - logPrice φ Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  refine bounded_filter_induction φ P T hK hd (B := B) (equalityMaps_one P T) fun b R Q hmaps => ?_
  obtain ⟨U, V, hU, hV, hc, hC⟩ := hcorr b
  exact ⟨U, V, hU, hV, hc, filter_step_maps (Classical.choice inferInstance) hmaps hC⟩

/-- A strict partial-diagonal gap `0 < maskDiagonalPrice φ P + maskDiagonalPrice φ T -
maskDiagonalPrice φ (P ∪ T)` yields equality-test devices for every finite alphabet `Fin n` at a
uniform log-price bound `C`. -/
theorem exists_equality_filter [Nonempty I] (φ : AdditiveSpectralPoint ℂ I)
    (P T : Finset I) (hPT : Disjoint P T)
    (hg : 0 < maskDiagonalPrice φ P + maskDiagonalPrice φ T - maskDiagonalPrice φ (P ∪ T)) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : PartyTensor ℂ I, (∃ x, R.entry x ≠ 0) ∧ (∃ x, Q.entry x ≠ 0) ∧
      logPrice φ R - logPrice φ Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  have hP : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, maskDiagonalPrice_empty, Finset.empty_union] at hg
    linarith
  have hT : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, maskDiagonalPrice_empty, Finset.union_empty] at hg
    linarith
  let g := maskDiagonalPrice φ P + maskDiagonalPrice φ T - maskDiagonalPrice φ (P ∪ T)
  obtain ⟨h, hh, he⟩ := exists_broadcastParameter (g := g) hg
  refine exists_equality_filter_of_corrections φ P T (hP.mono Finset.subset_union_left)
    (half_pos hg) (B := 2 * broadcastOverhead (Fintype.card I) h) fun b => ?_
  obtain ⟨U, V, hU, hV, hcor, hcost⟩ := exists_correction φ P T hP hT hPT (by omega : 0 < h) b
  refine ⟨U, V, hU, hV, hcost.trans ?_, hcor⟩
  push_cast
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) _
  dsimp [g] at he ⊢
  linarith only [he]

end RecursiveFilter

end Cslib.Combinatorics.Sunflowers
