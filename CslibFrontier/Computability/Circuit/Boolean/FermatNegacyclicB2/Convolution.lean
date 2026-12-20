/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.RingArithmetic
public import CslibFrontier.Foundations.Algebra.Negacyclic
import CslibFrontier.Foundations.Algebra.DFT
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negacyclic Convolution over `ZMod (2 ^ m + 1)` and `ZMod (2 ^ (k + 2))`

This module establishes `B₂` `Synthesis` bounds for the two negacyclic convolution legs
combined by Garner CRT in each Schönhage–Strassen recursive stage:

1. **Fermat-ring negacyclic FFT (`synthesis_b2_fermatNegacyclicMul`):** radix-2 Cooley–Tukey DFT
   and twisted negacyclic convolution in `ZMod (2 ^ m + 1)` using power-of-2 roots of unity and
   zero integer multiplications outside the recursive pointwise calls, costing at most
   `2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)` `B₂` gates.
2. **Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution
   (`synthesis_b2_modPow2NegacyclicMul`):** packs `2 ^ k` residues of width `k + 2` at stride
   `3 * k + 4`, computes one Karatsuba wide integer product, and subtracts the wraparound slots
   in `Karatsuba.gates (2 ^ k * (3 * k + 4)) + 1 + 6 * 2 ^ k * (k + 2)` `B₂` gates.

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.vecFermatWires`: wire set of a `Fin R`-indexed
  vector of canonical Fermat words.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.packWords`: zero-gate stride-`s` radix packing of
  `R` words of width `w` into an `(R * s)`-bit word.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatNegacyclicMul`: `B₂`
  `Synthesis` bound for negacyclic convolution over `ZMod (2 ^ m + 1)` via Cooley–Tukey
  butterflies.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.toNat_packWords`: radix-`2 ^ s` evaluation of
  `packWords`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_modPow2NegacyclicMul`: `B₂`
  `Synthesis` bound for negacyclic convolution modulo `2 ^ (k + 2)` via Kronecker substitution
  and Karatsuba multiplication.

## Implementation notes

* `packWords` is kept non-exposed with explicit interface lemmas (`getLsbD_packWords`,
  `wordWires_packWords_subset`, `toNat_packWords`) so downstream modules can reason about packed
  radix sums without unfolding bit-indexing arithmetic.
* The radix upper bound `radixSum_lt` is factored out once and shared between `toNat_packWords`
  and `testBit_radixSum`.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset

/-! ### 1. Radix-2 Cooley–Tukey DFT and negacyclic convolution in `ZMod (2 ^ m + 1)` -/

/-- The union of `wordWires` over a `Fin R`-indexed vector of canonical Fermat words. -/
abbrev vecFermatWires {n m R : ℕ} (a : Fin R → BitString n → ZMod (2 ^ m + 1)) :
    Set (BooleanFunction n) :=
  ⋃ j : Fin R, wordWires fun x => canonicalFermatWord m (a j x)

/-- Principal half-order identity `((2 ^ (2 * e)) ^ (2 ^ (k - 1))) = -1` in `ZMod (2 ^ m + 1)`
when `1 ≤ k` and `e * 2 ^ k = m`. -/
private theorem two_pow_two_mul_half_eq_neg_one {m k e : ℕ} (hk : 1 ≤ k) (he : e * 2 ^ k = m) :
    ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) ^ (2 ^ (k - 1)) = -1 := by
  rw [← pow_mul, show 2 * e * 2 ^ (k - 1) = m by
      rw [mul_comm 2 e, mul_assoc, ← pow_succ', Nat.sub_add_cancel hk, he],
    two_pow_eq_neg_one_zmod]

section FermatDFT

variable {n m : ℕ}

/-- Radix-2 Cooley–Tukey DFT synthesis over `ZMod (2 ^ m + 1)` (`m ≥ 1`) for length `2 ^ k`
with power-of-2 root `ω = 2 ^ e` satisfying `ω ^ (2 ^ (k - 1)) = -1` (when `k ≥ 1`).
Uses `≤ 25 * k * 2 ^ k * (m + 1)` `B₂` gates and zero integer multiplications. -/
private theorem synthesis_b2_fermatDFT (hm : 1 ≤ m) :
    ∀ (k e : ℕ), (1 ≤ k → ((2 : ZMod (2 ^ m + 1)) ^ e) ^ (2 ^ (k - 1)) = -1) →
      ∀ {s : Set (BooleanFunction n)} (a : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1)),
      vecFermatWires a ⊆ s → (fun _ => false) ∈ s → (fun _ => true) ∈ s →
      Synthesis B2Interp s
        (vecFermatWires fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ e) (fun i => a i x) j)
        (25 * k * 2 ^ k * (m + 1))
  | 0, e, _, _, a, ha, _, _ =>
    (Synthesis.of_subset <| Set.iUnion_subset fun j => by
      simpa only [Cslib.dft_fin_one] using
        (Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (a i x)) j).trans
          ha).mono .rfl .rfl (by simp)
  | k + 1, e, hω, s, a, ha, hF, hT => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hω_half : ((2 : ZMod (2 ^ m + 1)) ^ e) ^ (2 ^ k) = -1 := by
      simpa only [Nat.add_sub_cancel] using hω (Nat.succ_pos k)
    have hω2 : 1 ≤ k → ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) ^ (2 ^ (k - 1)) = -1 := fun hk => by
      rw [mul_comm 2 e, pow_mul, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
      exact hω_half
    have hSub (off : ℕ) (hoff : off ≤ 1) :
        Synthesis B2Interp s
          (vecFermatWires fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
            (fun i : Fin (2 ^ k) => a ⟨2 * i.val + off, by omega⟩ x) j)
          (25 * k * 2 ^ k * (m + 1)) :=
      synthesis_b2_fermatDFT hm k (2 * e) hω2 (fun i x => a ⟨2 * i.val + off, by omega⟩ x)
        (Set.iUnion_subset fun i =>
          (Set.subset_iUnion (fun l => wordWires fun x => canonicalFermatWord m (a l x))
            ⟨2 * i.val + off, by omega⟩).trans ha) hF hT
    let E : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) (fun i => a ⟨2 * i.val, by omega⟩ x) j
    let O : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
        (fun i => a ⟨2 * i.val + 1, by omega⟩ x) j
    let s₁ := s ∪ (vecFermatWires E ∪ vecFermatWires O)
    have hB := Synthesis.iUnion (I := B2Interp) (s := s₁)
      (fun j : Fin (2 ^ k) =>
        wordWires (fun x =>
          canonicalFermatWord m (E j x + O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))) ∪
        wordWires (fun x =>
          canonicalFermatWord m (E j x - O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))))
      (fun _ => 50 * (m + 1)) fun j => by
        let Tw := fun x => O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val)
        have hEj : wordWires (fun x => canonicalFermatWord m (E j x)) ⊆
            s₁ ∪ wordWires (fun x => canonicalFermatWord m (Tw x)) :=
          ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (E i x)) j).trans
            (Set.subset_union_left.trans Set.subset_union_right)).trans Set.subset_union_left
        exact ((synthesis_b2_fermatMulPow2 hm (e * j.val) (O j)
            ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (O i x)) j).trans
              (Set.subset_union_right.trans Set.subset_union_right))
            (.inl hF) (.inl hT)).trans
          ((synthesis_b2_fermatAdd (E j) Tw hEj Set.subset_union_right (.inl (.inl hF))
            (.inl (.inl hT))).union
            (synthesis_b2_fermatSub (E j) Tw hEj Set.subset_union_right (.inl (.inl hF))
              (.inl (.inl hT))))).mono
          .rfl .rfl (by omega)
    refine (((hSub 0 (by omega)).union (hSub 1 le_rfl)).trans hB).mono .rfl ?_ ?_
    · intro f hf
      obtain ⟨j, ⟨bit, rfl⟩⟩ := Set.mem_iUnion.mp hf
      have hsq : ((2 : ZMod (2 ^ m + 1)) ^ e) ^ 2 = (2 : ZMod (2 ^ m + 1)) ^ (2 * e) := by
        rw [← pow_mul, mul_comm]
      by_cases hj : j.val < 2 ^ k
      · refine Set.mem_iUnion.mpr ⟨⟨j.val, hj⟩, .inl ⟨bit, funext fun x => congrArg
            (fun z => (canonicalFermatWord m z).getLsbD bit.val) ?_⟩⟩
        simpa only [E, O, hsq, ← pow_mul, mul_comm ((2 : ZMod (2 ^ m + 1)) ^ (e * j.val))] using
          (Cslib.dft_eq_add_of_lt hpow ((2 : ZMod (2 ^ m + 1)) ^ e) (fun i => a i x) j hj).symm
      · refine Set.mem_iUnion.mpr ⟨⟨j.val - 2 ^ k, by omega⟩, .inr ⟨bit, funext fun x => congrArg
            (fun z => (canonicalFermatWord m z).getLsbD bit.val) ?_⟩⟩
        simpa only [E, O, hsq, ← pow_mul,
          mul_comm ((2 : ZMod (2 ^ m + 1)) ^ (e * (j.val - 2 ^ k)))] using
          (Cslib.dft_eq_sub_of_le hpow hω_half (fun i => a i x) j (by omega)).symm
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hpow]
      exact le_of_eq (by ring)

/-- Negacyclic convolution equals twisted cyclic convolution when `ψ ^ R = -1`. -/
private theorem negacyclicMul_eq_inv_twist_cyclicConv {R : ℕ} {A : Type*} [CommRing A]
    {ψ : A} (hψ : ψ ^ R = -1) (a b : Fin R → A) (r : Fin R) :
    ψ ^ r.val * Cslib.negacyclicMul a b r =
      Cslib.cyclicConv (fun i => a i * ψ ^ i.val) (fun j => b j * ψ ^ j.val) r := by
  rw [Cslib.negacyclicMul_comm, Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct,
    Cslib.cyclicConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply]
  split_ifs with hle
  · rw [show r - i = ⟨r.val - i.val, by omega⟩ from
        Fin.ext (by rw [Fin.val_sub, sub_add_mod_self hle r.isLt]),
      show ψ ^ r.val = ψ ^ i.val * ψ ^ (r.val - i.val) by
        rw [← pow_add, Nat.add_sub_cancel' hle]]
    ring
  · rw [show r - i = ⟨R + r.val - i.val, by omega⟩ from
        Fin.ext (by rw [Fin.val_sub, show R - i.val + r.val = R + r.val - i.val by omega,
          Nat.mod_eq_of_lt (by omega)]),
      show ψ ^ r.val = -(ψ ^ i.val * ψ ^ (R + r.val - i.val)) by
        rw [← pow_add, show i.val + (R + r.val - i.val) = R + r.val by omega, pow_add, hψ,
          neg_one_mul, neg_neg]]
    ring

/-- Algebraic inversion identity for twisted length-`2 ^ k` negacyclic DFT over
`ZMod (2 ^ m + 1)` with `e * 2 ^ k = m`. -/
private theorem fermat_negacyclic_dft_inversion {k e : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (he : e * 2 ^ k = m)
    (a b : Fin (2 ^ k) → ZMod (2 ^ m + 1)) (r : Fin (2 ^ k)) :
    haveI : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
    Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
      (fun l =>
        Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
          (fun i => a i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)) l *
        Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
          (fun i => b i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)) l) (-r) *
      (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) =
      Cslib.negacyclicMul a b r := by
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  let ψ : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ e
  let ω : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ (2 * e)
  have hψ : ψ ^ (2 ^ k) = -1 := by simp only [ψ, ← pow_mul, he, two_pow_eq_neg_one_zmod]
  have hω_princ : IsPrincipalRoot ω (2 ^ k) := by
    rw [show 2 ^ k = 2 ^ ((k - 1) + 1) by rw [Nat.sub_add_cancel hk]]
    exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one (two_pow_two_mul_half_eq_neg_one hk he)
  have her : e * r.val < m :=
    (Nat.mul_lt_mul_of_pos_left r.isLt
      (Nat.pos_of_ne_zero fun h => by simp [h] at he; omega)).trans_eq he
  have hD : Cslib.dft ω (fun l => Cslib.dft ω (fun i => a i * ψ ^ i.val) l *
        Cslib.dft ω (fun i => b i * ψ ^ i.val) l) (-r) =
      ((2 ^ k : ℕ) : ZMod (2 ^ m + 1)) * (ψ ^ r.val * Cslib.negacyclicMul a b r) := by
    rw [show (fun l => _) = Cslib.dft ω (Cslib.cyclicConv _ _) from funext fun l =>
        (Cslib.dft_cyclicConv hω_princ.pow_eq_one _ _ l).symm,
      Cslib.dft_dft_neg hω_princ, ← negacyclicMul_eq_inv_twist_cyclicConv hψ]
  have h1 : (2 : ZMod (2 ^ m + 1)) ^ k * (2 : ZMod (2 ^ m + 1)) ^ (e * r.val) *
      (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) = 1 := by
    rw [← pow_add, ← pow_add, show k + e * r.val + (4 * m - k - e * r.val) = 2 * (2 * m) by omega,
      pow_mul', two_pow_two_mul_eq_one_zmod, one_pow]
  simp only [ψ, ← pow_mul] at hD
  rw [hD, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination Cslib.negacyclicMul a b r * h1

/-- Length-`2 ^ k` negacyclic convolution in `ZMod (2 ^ m + 1)` via radix-2 Cooley–Tukey DFT
with `e * 2 ^ k = m` (`k ≥ 1`, `m ≥ 1`), given a pointwise `ZMod (2 ^ m + 1)` multiplier of cost
`mulCost`. Costs at most `2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)` `B₂` gates. -/
theorem synthesis_b2_fermatNegacyclicMul {k e mulCost : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (he : e * 2 ^ k = m)
    (hMul : ∀ {s' : Set (BooleanFunction n)} (u v : BitString n → ZMod (2 ^ m + 1)),
      wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s' →
      wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s' →
      (fun _ => false) ∈ s' → (fun _ => true) ∈ s' →
      Synthesis B2Interp s' (wordWires fun x => canonicalFermatWord m (u x * v x)) mulCost)
    {s : Set (BooleanFunction n)}
    (a b : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (ha : vecFermatWires a ⊆ s) (hb : vecFermatWires b ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (vecFermatWires fun r x => Cslib.negacyclicMul (fun i => a i x) (fun j => b j x) r)
      (2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)) := by
  let R := 2 ^ k
  have : NeZero R := ⟨(Nat.two_pow_pos k).ne'⟩
  let ω : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ (2 * e)
  have hω_half : ω ^ (2 ^ (k - 1)) = -1 := two_pow_two_mul_half_eq_neg_one hk he
  let a' : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun i x => a i x * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  let b' : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun i x => b i x * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  let A : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun i => a' i x) j
  let B : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun i => b' i x) j
  let C : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => A j x * B j x
  let D : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun l => C l x) j
  have hScale {s' : Set (BooleanFunction n)} (v : Fin R → BitString n → ZMod (2 ^ m + 1))
      (hv : vecFermatWires v ⊆ s') (hFs : (fun _ => false) ∈ s') (hTs : (fun _ => true) ∈ s')
      (idx : Fin R → Fin R) (sh : Fin R → ℕ) :
      Synthesis B2Interp s'
        (vecFermatWires fun r x => v (idx r) x * (2 : ZMod (2 ^ m + 1)) ^ sh r)
        (R * (14 * m + 15)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Synthesis.iUnion (I := B2Interp) (s := s')
        (fun r : Fin R => wordWires fun x =>
          canonicalFermatWord m (v (idx r) x * (2 : ZMod (2 ^ m + 1)) ^ sh r))
        (fun _ => 14 * m + 15) fun r =>
          synthesis_b2_fermatMulPow2 hm (sh r) (v (idx r))
            ((Set.subset_iUnion (fun i =>
              wordWires fun x => canonicalFermatWord m (v i x)) (idx r)).trans hv)
            hFs hTs
  have hFwd := ((hScale a ha hF hT id (e * ·.val)).union (hScale b hb hF hT id (e * ·.val))).trans
    ((synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) a'
        (Set.subset_union_left.trans Set.subset_union_right) (.inl hF) (.inl hT)).union
      (synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) b'
        (Set.subset_union_right.trans Set.subset_union_right) (.inl hF) (.inl hT)))
  have hPt : Synthesis B2Interp (s ∪ (vecFermatWires A ∪ vecFermatWires B))
      (vecFermatWires C) (R * mulCost) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Synthesis.iUnion (I := B2Interp) (s := s ∪ (vecFermatWires A ∪ vecFermatWires B))
        (fun j : Fin R => wordWires fun x => canonicalFermatWord m (C j x))
        (fun _ => mulCost) fun j =>
          hMul (A j) (B j)
            ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (A i x)) j).trans
              (Set.subset_union_left.trans Set.subset_union_right))
            ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (B i x)) j).trans
              (Set.subset_union_right.trans Set.subset_union_right))
            (.inl hF) (.inl hT)
  rw [show (fun r x => Cslib.negacyclicMul (fun i => a i x) (fun j => b j x) r) =
      fun r x => D (-r) x * (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) from
    funext fun r => funext fun x =>
      (fermat_negacyclic_dft_inversion hm hk hkm he (fun i => a i x) (fun j => b j x) r).symm]
  refine (((hFwd.trans hPt).trans
    (synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) C Set.subset_union_right
      (.inl hF) (.inl hT))).trans
    (hScale D Set.subset_union_right (.inl hF) (.inl hT) (-·)
      (fun r => 4 * m - k - e * r.val))).mono .rfl .rfl ?_
  have hkmul : 2 ^ k * (m + 1) ≤ k * 2 ^ k * (m + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_right (2 ^ k) hk)
  dsimp only [R]
  nlinarith only [hkmul, Nat.zero_le (2 ^ k * m)]

end FermatDFT

/-! ### 2. Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution via Karatsuba -/

/-- Pack `R` words of width `w` at stride `s` (`w ≤ s`) into an `(R * s)`-bit word with zero
padding in bits `[w, s)` of each slot. -/
@[expose] def packWords {R w s : ℕ} (a : Fin R → BitVec w) : BitVec (R * s) :=
  BitString.equivBitVec fun i : Fin (R * s) =>
    if hs : s = 0 then false
    else if i.val % s < w then
      (a ⟨i.val / s, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hs)).mpr i.isLt⟩).getLsbD
        (i.val % s)
    else false

/-- Bit-level specification of `packWords` at any in-range index `idx < R * s` when `0 < s`. -/
theorem getLsbD_packWords {R w s : ℕ} (hs : 0 < s) (a : Fin R → BitVec w)
    {idx : ℕ} (hidx : idx < R * s) :
    (packWords (s := s) a).getLsbD idx =
      if idx % s < w then
        (a ⟨idx / s, (Nat.div_lt_iff_lt_mul hs).mpr hidx⟩).getLsbD (idx % s)
      else false := by
  rw [packWords, BitString.getLsbD_equivBitVec _ ⟨idx, hidx⟩]
  simp only [hs.ne', ↓reduceDIte]

/-- `packWords` only rewires bits of `a` and the `false` constant (zero gates). -/
theorem wordWires_packWords_subset {n R w s : ℕ} {avail : Set (BooleanFunction n)}
    (a : Fin R → BitString n → BitVec w)
    (ha : ∀ i : Fin R, wordWires (a i) ⊆ avail) (hF : (fun _ => false) ∈ avail) :
    wordWires (fun x => packWords (s := s) (fun i => a i x)) ⊆ avail := by
  rintro _ ⟨idx, rfl⟩
  have hspos : 0 < s := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt)
  by_cases hrem : idx.val % s < w
  · convert ha ⟨idx.val / s, (Nat.div_lt_iff_lt_mul hspos).mpr idx.isLt⟩
      ⟨⟨idx.val % s, hrem⟩, rfl⟩ using 1
    funext x
    simp only [getLsbD_packWords hspos _ idx.isLt, hrem, ↓reduceIte]
  · convert hF using 1
    funext x
    simp only [getLsbD_packWords hspos _ idx.isLt, hrem, ↓reduceIte]

/-- Radix-`2 ^ s` upper bound: if every digit `f i < 2 ^ s`, then
`∑ i : Fin m, f i * 2 ^ (i * s) < 2 ^ (m * s)`. -/
private theorem radixSum_lt (s : ℕ) :
    ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 2 ^ s) →
      ∑ i : Fin m, f i * 2 ^ (i.val * s) < 2 ^ (m * s)
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [Fin.sum_univ_castSucc, Fin.val_last, add_mul, one_mul, pow_add]
    simp only [Fin.val_castSucc]
    have h1 := radixSum_lt s m (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last m) + 1 ≤ 2 ^ s := hf (Fin.last m)
    nlinarith [Nat.two_pow_pos (m * s)]

/-- Bit `j` of a radix-`2 ^ s` sum reads bit `j % s` of slot `j / s`. -/
private theorem testBit_radixSum {s : ℕ} (hs : 0 < s) :
    ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 2 ^ s) → ∀ j (hj : j < m * s),
      (∑ i : Fin m, f i * 2 ^ (i.val * s)).testBit j =
        (f ⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩).testBit (j % s)
  | 0, _, _, _, hj => by omega
  | m + 1, f, hf, j, hj => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, mul_comm (f (Fin.last m))]
    rw [Nat.testBit_add_two_pow_mul (radixSum_lt s m _ fun i => hf i.castSucc)]
    split_ifs with hjm
    · exact testBit_radixSum hs m (fun i => f i.castSucc) (fun i => hf i.castSucc) j hjm
    · have hdiv : j / s = m := Nat.le_antisymm
          (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr hj))
          ((Nat.le_div_iff_mul_le hs).mpr (by omega))
      rw [show (⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩ : Fin (m + 1)) = Fin.last m from
          Fin.ext hdiv,
        show j - m * s = j % s by have := Nat.div_add_mod j s; rw [hdiv, mul_comm] at this; omega]

/-- Natural-number value of `packWords`: `∑ i : Fin R, (a i).toNat * 2 ^ (i * s)` when `w ≤ s`. -/
theorem toNat_packWords {R w s : ℕ} (hws : w ≤ s) (hs : 0 < s) (a : Fin R → BitVec w) :
    (packWords (s := s) a).toNat = ∑ i : Fin R, (a i).toNat * 2 ^ (i.val * s) := by
  have hf_lt : ∀ i : Fin R, (a i).toNat < 2 ^ s := fun i =>
    (a i).isLt.trans_le (Nat.pow_le_pow_right two_pos hws)
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < R * s
  · rw [BitVec.testBit_toNat, getLsbD_packWords hs a hj,
      testBit_radixSum hs R (fun i => (a i).toNat) hf_lt j hj]
    split_ifs with hrem
    · exact BitVec.testBit_toNat ..
    · exact (Nat.testBit_lt_two_pow
        ((a _).isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))).symm
  · rw [Nat.testBit_lt_two_pow
        ((packWords (s := s) a).isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow
        ((radixSum_lt s R _ hf_lt).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]

/-- Wide integer product of two Kronecker-packed `2 ^ k`-vectors of `(k + 2)`-bit words at stride
`3 * k + 4`. -/
private def kroneckerProd {k : ℕ} (aLow bLow : Fin (2 ^ k) → BitVec (k + 2)) :
    BitVec (2 ^ k * (3 * k + 4) + 2 ^ k * (3 * k + 4)) :=
  let pw := 2 ^ k * (3 * k + 4)
  (packWords (s := 3 * k + 4) aLow).setWidth (pw + pw) *
    (packWords (s := 3 * k + 4) bLow).setWidth (pw + pw)

/-- Slot extraction from the Kronecker-packed product of two `R = 2 ^ k`-vectors of
`(k + 2)`-bit words at stride `3 * k + 4`: slot `t` holds the linear convolution coefficient
modulo `2 ^ (k + 2)`. -/
private theorem kronecker_linear_conv_slot {k : ℕ}
    (aLow bLow : Fin (2 ^ k) → BitVec (k + 2)) (t : Fin (2 * 2 ^ k)) :
    ((kroneckerProd aLow bLow >>> (t.val * (3 * k + 4))).setWidth (k + 2)).toNat =
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
        if i.val + j.val = t.val then (aLow i).toNat * (bLow j).toNat else 0) % 2 ^ (k + 2) := by
  let R := 2 ^ k
  let stride := 3 * k + 4
  let coeff : Fin (2 * R) → ℕ := fun t' =>
    ∑ i : Fin R, ∑ j : Fin R,
      if i.val + j.val = t'.val then (aLow i).toNat * (bLow j).toNat else 0
  have hcoeff_lt (t' : Fin (2 * R)) : coeff t' < 2 ^ stride := by
    calc coeff t' < ∑ _i : Fin R, 2 ^ (2 * (k + 2)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.two_pow_pos k⟩⟩)
            fun i _ => by
              by_cases hj : i.val ≤ t'.val ∧ t'.val - i.val < R
              · rw [Finset.sum_eq_single_of_mem ⟨t'.val - i.val, hj.2⟩ (Finset.mem_univ _)]
                · simp only [show i.val + (t'.val - i.val) = t'.val by omega, ↓reduceIte]
                  exact (Nat.mul_lt_mul'' (aLow i).isLt (bLow _).isLt).trans_eq
                    (by rw [← pow_add, ← two_mul])
                · intro j _ hne
                  simp only [show i.val + j.val ≠ t'.val by grind, ↓reduceIte]
              · rw [Finset.sum_eq_zero fun j _ => by
                  simp only [show i.val + j.val ≠ t'.val by omega, ↓reduceIte]]
                exact Nat.two_pow_pos _
      _ = 2 ^ stride := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, R,
            ← pow_add]
          congr 1
          omega
  have hP_val : (kroneckerProd aLow bLow).toNat =
      ∑ t' : Fin (2 * R), coeff t' * 2 ^ (t'.val * stride) := by
    have hpw := Nat.pow_le_pow_right two_pos (show R * stride ≤ R * stride + R * stride by omega)
    rw [kroneckerProd, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt ((packWords (s := stride) aLow).isLt.trans_le hpw),
      Nat.mod_eq_of_lt ((packWords (s := stride) bLow).isLt.trans_le hpw),
      Nat.mod_eq_of_lt (mul_lt_two_pow_add (packWords (s := stride) aLow).isLt
        (packWords (s := stride) bLow).isLt),
      toNat_packWords (by omega) (by omega), toNat_packWords (by omega) (by omega),
      Finset.sum_mul_sum]
    simp_rw [coeff, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Eq.symm ?_
    rw [Finset.sum_eq_single_of_mem ⟨i.val + j.val, by omega⟩ (Finset.mem_univ _)]
    · simp only [↓reduceIte]
      rw [add_mul, pow_add]
      ring
    · intro t' _ hne
      simp only [show i.val + j.val ≠ t'.val by grind, ↓reduceIte, zero_mul]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hP_val]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_shiftRight]
  by_cases hj : j < k + 2
  · have ht : t.val < 2 * R := t.isLt
    have hj' : j < stride := by omega
    rw [decide_eq_true hj, Bool.true_and, Bool.true_and,
      testBit_radixSum (by omega : 0 < stride) (2 * R) coeff hcoeff_lt _
        (by dsimp only [stride] at hj' ⊢; nlinarith [ht, hj']),
      show (⟨(t.val * stride + j) / stride, _⟩ : Fin (2 * R)) = t from Fin.ext (by
        dsimp only
        rw [mul_comm t.val stride, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]),
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · simp [hj]

/-- Expand `Cslib.negacyclicMul` modulo `2 ^ (k + 2)` as the difference of the non-wrapped
(`i + j = r`) and wrapped (`i + j = r + 2 ^ k`) linear convolution sums on truncated inputs. -/
private theorem negacyclicMul_zmod_eq_sum_sub_sum {k b : ℕ}
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    ((Cslib.negacyclicMul (R := ℤ) (fun i => ((a i).toNat : ℤ))
        (fun j => ((bvec j).toNat : ℤ)) r : ℤ) : ZMod (2 ^ (k + 2))) =
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
        if i.val + j.val = r.val then
          (((a i).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) *
            (((bvec j).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) else 0) -
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
        if i.val + j.val = r.val + 2 ^ k then
          (((a i).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) *
            (((bvec j).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) else 0) := by
  rw [Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct]
  push_cast
  simp_rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, BitVec.toNat_setWidth, ZMod.natCast_mod]
  split_ifs with hle
  · rw [Finset.sum_eq_single_of_mem ⟨r.val - j.val, by omega⟩ (Finset.mem_univ _)]
    · simp only [Nat.sub_add_cancel hle,
        show r.val ≠ r.val + 2 ^ k by have := Nat.two_pow_pos k; omega,
        ↓reduceIte, sub_zero, Int.cast_natCast]
    · intro i _ hne
      have := i.isLt
      simp only [show i.val + j.val ≠ r.val by grind,
        show i.val + j.val ≠ r.val + 2 ^ k by omega, ↓reduceIte, sub_self]
  · rw [Finset.sum_eq_single_of_mem ⟨2 ^ k + r.val - j.val, by omega⟩ (Finset.mem_univ _)]
    · simp only [show 2 ^ k + r.val - j.val + j.val = r.val + 2 ^ k by omega,
        show r.val + 2 ^ k ≠ r.val by have := Nat.two_pow_pos k; omega,
        ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_natCast, neg_mul]
    · intro i _ hne
      simp only [show i.val + j.val ≠ r.val by omega,
        show i.val + j.val ≠ r.val + 2 ^ k by grind, ↓reduceIte, sub_self]

/-- Subtracting the wraparound slot `r + R` from slot `r` in the Kronecker-packed product computes
`Cslib.negacyclicMul` modulo `2 ^ (k + 2)`. -/
private theorem kronecker_negacyclic_mod_pow_two {k b : ℕ}
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    ((kroneckerProd (fun i => (a i).setWidth (k + 2)) (fun j => (bvec j).setWidth (k + 2)) >>>
        (r.val * (3 * k + 4))).setWidth (k + 2)) -
      (if r.val + 1 < 2 ^ k then
        (kroneckerProd (fun i => (a i).setWidth (k + 2)) (fun j => (bvec j).setWidth (k + 2)) >>>
          ((r.val + 2 ^ k) * (3 * k + 4))).setWidth (k + 2)
      else 0) =
      BitVec.ofNat (k + 2) (((Cslib.negacyclicMul (R := ℤ)
        (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r : ℤ) :
          ZMod (2 ^ (k + 2)))).val := by
  set posChunk := (kroneckerProd (fun i => (a i).setWidth (k + 2))
    (fun j => (bvec j).setWidth (k + 2)) >>> (r.val * (3 * k + 4))).setWidth (k + 2)
  set negChunk : BitVec (k + 2) :=
    if r.val + 1 < 2 ^ k then
      (kroneckerProd (fun i => (a i).setWidth (k + 2))
        (fun j => (bvec j).setWidth (k + 2)) >>> ((r.val + 2 ^ k) * (3 * k + 4))).setWidth (k + 2)
    else 0
  have hcast : (((posChunk - negChunk).toNat : ℕ) : ZMod (2 ^ (k + 2))) =
      ((Cslib.negacyclicMul (R := ℤ) (fun i => ((a i).toNat : ℤ))
        (fun j => ((bvec j).toNat : ℤ)) r : ℤ) : ZMod (2 ^ (k + 2))) := by
    rw [BitVec.toNat_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub negChunk.isLt.le,
      ZMod.natCast_self, zero_sub, neg_add_eq_sub,
      kronecker_linear_conv_slot _ _ ⟨r.val, by omega⟩, ZMod.natCast_mod,
      negacyclicMul_zmod_eq_sum_sub_sum]
    congr 1
    · push_cast
      rfl
    · dsimp only [negChunk]
      split_ifs with hlt
      · rw [kronecker_linear_conv_slot _ _ ⟨r.val + 2 ^ k, by omega⟩, ZMod.natCast_mod]
        push_cast
        rfl
      · rw [show (0 : BitVec (k + 2)).toNat = 0 from rfl, Nat.cast_zero]
        exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          simp only [show i.val + j.val ≠ r.val + 2 ^ k by omega, ↓reduceIte]).symm
  refine BitVec.eq_of_toNat_eq ?_
  have h1 := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (posChunk - negChunk).isLt] at h1
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution of two `R = 2 ^ k` vectors of
`b`-bit words using one Karatsuba multiplication of width `R * (3 * k + 4)` plus `6 * R * (k + 2)`
gates for the wraparound subtractions. -/
theorem synthesis_b2_modPow2NegacyclicMul {n k b : ℕ}
    {s : Set (BooleanFunction n)}
    (a bvec : Fin (2 ^ k) → BitString n → BitVec b)
    (ha : ∀ i, wordWires (a i) ⊆ s) (hb : ∀ i, wordWires (bvec i) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (⋃ r : Fin (2 ^ k), wordWires fun x =>
        BitVec.ofNat (k + 2)
          (((Cslib.negacyclicMul (R := ℤ)
              (fun i => ((a i x).toNat : ℤ))
              (fun j => ((bvec j x).toNat : ℤ)) r : ℤ) : ZMod (2 ^ (k + 2)))).val)
      (Karatsuba.gates (2 ^ k * (3 * k + 4)) + 1 + 6 * 2 ^ k * (k + 2)) := by
  let aLow : Fin (2 ^ k) → BitString n → BitVec (k + 2) := fun i x => (a i x).setWidth (k + 2)
  let bLow : Fin (2 ^ k) → BitString n → BitVec (k + 2) := fun j x => (bvec j x).setWidth (k + 2)
  let P : BitString n → BitVec (2 ^ k * (3 * k + 4) + 2 ^ k * (3 * k + 4)) :=
    fun x => kroneckerProd (fun i => aLow i x) (fun j => bLow j x)
  have hMul := synthesis_b2_word_mul_karatsuba
    (fun x => packWords (s := 3 * k + 4) (fun i => aLow i x))
    (fun x => packWords (s := 3 * k + 4) (fun i => bLow i x))
    (wordWires_packWords_subset aLow (fun i => wordWires_setWidth_subset (ha i) hF) hF)
    (wordWires_packWords_subset bLow (fun i => wordWires_setWidth_subset (hb i) hF) hF)
  have hSubAll := Synthesis.iUnion (I := B2Interp) (s := s ∪ wordWires P)
    (fun r : Fin (2 ^ k) => wordWires fun x =>
      (P x >>> (r.val * (3 * k + 4))).setWidth (k + 2) -
        if r.val + 1 < 2 ^ k then (P x >>> ((r.val + 2 ^ k) * (3 * k + 4))).setWidth (k + 2) else 0)
    (fun _ => 6 * (k + 2)) fun r =>
      synthesis_b2_word_sub _ _
        (wordWires_setWidth_subset (wordWires_ushiftRight_subset Set.subset_union_right (.inl hF))
          (.inl hF))
        (by
          split_ifs
          · exact wordWires_setWidth_subset
              (wordWires_ushiftRight_subset Set.subset_union_right (.inl hF)) (.inl hF)
          · exact wordWires_const_subset 0 (.inl hF) (.inl hT))
        (.inl hT)
  refine (hMul.trans hSubAll).mono .rfl ?_ ?_
  · intro f hf
    obtain ⟨r, ⟨bit, rfl⟩⟩ := Set.mem_iUnion.mp hf
    exact Set.mem_iUnion.mpr ⟨r, ⟨bit, funext fun x => congrArg (fun w => w.getLsbD bit.val)
      (kronecker_negacyclic_mod_pow_two (fun i => a i x) (fun j => bvec j x) r)⟩⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)

end Cslib.Circuits.Boolean.FermatNegacyclicB2
