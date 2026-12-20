/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.CSSCode
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small-Set Boundary Expansion and Soundness-Free Low-Syndrome Clustering for CSS Codes

Good quantum LDPC codes (such as quantum Tanner codes [LeverrierZemor2022]) do not in general
satisfy full-space linear local-testability soundness (`CSSCode.HasSoundnessZ`,
`CSSCode.HasSoundnessX`), which remains an open problem (`qLTC`). To prove constant-energy-density
circuit depth lower bounds without global soundness, [AnshuBreuckmannNirkhe2023, §2–§3] replaces
global local testability with **small-set boundary expansion** (linear syndrome growth on
low-weight stabilizer-coset representatives) and clusters low-syndrome strings directly into
pairwise well-separated coset-ball neighborhoods without requiring proximity to codewords.

This module formalizes three layers on top of `CslibFrontier.Foundations.Quantum.CSSCode`:

1. **Small-set boundary expansion predicates and basic consequences
   (`CSSCode.HasSmallSetBoundaryExpansionZ`, `CSSCode.HasSmallSetBoundaryExpansionX`,
   `CSSCode.hasSmallSetBoundaryExpansionZ_iff_minimalRep`,
   `CSSCode.hasDistanceZ_of_smallSetBoundaryExpansionZ` and `X`-duals):**
   A CSS code has `Z`-sector small-set boundary expansion `(β, γ)` if every `e : Fin n → Bool`
   with quotient distance `codeDist C.stabX e ≤ β` satisfies
   `γ · codeDist C.stabX e ≤ |hz *ᵥ e|`. This is equivalent to the same bound restricted to
   minimum-weight coset representatives (`hammingNorm e = codeDist C.stabX e`), and with `0 < γ`
   it automatically implies `CSSCode.HasDistanceZ (β + 1)`.
2. **Strict weakening relative to global soundness
   (`CSSCode.hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ`, `soundnessSeparationCSSCode`,
   `soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ`,
   `soundnessSeparationCSSCode_soundnessZ_le` and `X`-duals):**
   Global soundness `HasSoundnessZ sZ` together with distance `dZ ≥ 2 β` implies
   `HasSmallSetBoundaryExpansionZ β (sZ · mZ / n)`. Conversely, the explicit `2 k`-qubit family
   `soundnessSeparationCSSCode k` (with `logicalDim = 0`) satisfies both `Z`- and `X`-sector
   small-set boundary expansion at linear radius `β = k / 2 = n / 4` and unit expansion `γ = 1`,
   while every global soundness parameter satisfies `sZ ≤ 2 / k` and `sX ≤ 2 / k`.
3. **ABN22 soundness-free low-syndrome clustering (`CSSCode.lowSyndromeSetZ`,
   `CSSCode.one_sub_le_sum_diagProbZ_lowSyndromeSetZ`, `CSSCode.exists_smallSet_clustersZ` and
   `X`-duals):**
   Using only `CSSCode.energy_eq_expected_syndrome` (no global soundness), Markov's inequality
   concentrates `diagProbZ ρ` onto `lowSyndromeSetZ (γ · r / 2)`. Whenever `2 r ≤ β` and
   `HasSmallSetBoundaryExpansionZ β γ` (`0 < γ`), the quotient distance `codeDist C.stabX (z₁ + z₂)`
   between any two low-syndrome strings exhibits a forbidden gap `(r, β]`. Consequently,
   `codeDist C.stabX (z₁ + z₂) ≤ r` is an equivalence relation on `lowSyndromeSetZ (γ · r / 2)`
   partitioning it into pairwise `> β`-Hamming-separated clusters, each contained in some
   `C.clusterZ r z₀` (centered at a possibly non-codeword `z₀`) and therefore of cardinality at
   most `Nat.card C.stabX · |B_H(n, r)|`.

## Main definitions

* `Cslib.Quantum.CSSCode.HasSmallSetBoundaryExpansionZ`,
  `Cslib.Quantum.CSSCode.HasSmallSetBoundaryExpansionX`:
  small-set boundary/syndrome expansion on low-weight stabilizer cosets.
* `Cslib.Quantum.CSSCode.lowSyndromeSetZ`, `Cslib.Quantum.CSSCode.lowSyndromeSetX`:
  sets of bit strings whose `Z`- or `X`-syndrome weight is at most a threshold `τ`.
* `Cslib.Quantum.soundnessSeparationMatrix`, `Cslib.Quantum.soundnessSeparationCSSCode`:
  explicit `2 k`-qubit CSS code family separating linear-radius small-set boundary expansion from
  constant-parameter global soundness.

## Main results

* `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionZ_iff_minimalRep`,
  `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionX_iff_minimalRep`:
  equivalence between quotient-distance and minimum-weight-representative formulations.
* `Cslib.Quantum.CSSCode.hasDistanceZ_of_smallSetBoundaryExpansionZ`,
  `Cslib.Quantum.CSSCode.hasDistanceX_of_smallSetBoundaryExpansionX`:
  small-set boundary expansion up to `β` implies quantum distance at least `β + 1`.
* `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ`,
  `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionX_of_hasSoundnessX`:
  global soundness plus distance `≥ 2 β` implies small-set boundary expansion.
* `Cslib.Quantum.soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ`,
  `Cslib.Quantum.soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX`,
  `Cslib.Quantum.soundnessSeparationCSSCode_soundnessZ_le`,
  `Cslib.Quantum.soundnessSeparationCSSCode_soundnessX_le`:
  asymptotic separation of small-set boundary expansion from global soundness.
* `Cslib.Quantum.CSSCode.one_sub_le_sum_diagProbZ_lowSyndromeSetZ`,
  `Cslib.Quantum.CSSCode.one_sub_le_sum_diagProbX_lowSyndromeSetX`:
  soundness-free Markov concentration onto low-syndrome strings.
* `Cslib.Quantum.CSSCode.exists_smallSet_clustersZ`,
  `Cslib.Quantum.CSSCode.exists_smallSet_clustersX`:
  ABN22 soundness-free clustering of low-syndrome strings into pairwise `> β`-separated,
  volume-bounded clusters ([AnshuBreuckmannNirkhe2023, §2–§3]).

## References

* [A. Anshu, N. P. Breuckmann, C. Nirkhe, *NLTS Hamiltonians from Good Quantum Codes*]
  [AnshuBreuckmannNirkhe2023], §2–§3
* [A. Leverrier, G. Zémor, *Quantum Tanner Codes*][LeverrierZemor2022]
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString

/-! ### 1. Quotient Hamming metric properties of `codeDist` -/

/-- Shifting a vector by an element of `S` preserves `codeDist S`. -/
theorem codeDist_add_mem {n : ℕ} (S : Submodule Bool (Fin n → Bool))
    {x u : Fin n → Bool} (hu : u ∈ S) :
    codeDist S (x + u) = codeDist S x := by
  have hle (y : Fin n → Bool) : codeDist S (y + u) ≤ codeDist S y := by
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_codeDist S y
    exact ((codeDist_le S (S.add_mem hc hu)).trans_eq (hammingDist_add_right y c u)).trans_eq hdist
  exact le_antisymm (hle x) (by simpa only [BitString.add_cancel_right] using hle (x + u))

/-- Triangle inequality for the quotient Hamming seminorm `codeDist S`. -/
theorem codeDist_add_le {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x y : Fin n → Bool) :
    codeDist S (x + y) ≤ codeDist S x + codeDist S y := by
  obtain ⟨u, hu, hux⟩ := exists_mem_hammingDist_eq_codeDist S x
  obtain ⟨v, hv, hvy⟩ := exists_mem_hammingDist_eq_codeDist S y
  calc codeDist S (x + y) ≤ hammingNorm ((x + u) + (y + v)) := by
        simpa only [hammingDist_eq_hammingNorm_add,
          show (x + y) + (u + v) = (x + u) + (y + v) by abel] using
          codeDist_le S (x := x + y) (S.add_mem hu hv)
    _ ≤ codeDist S x + codeDist S y := by
        simpa only [← hammingDist_eq_hammingNorm_add, hux, hvy] using
          hammingNorm_add_le (x + u) (y + v)

/-! ### 2. Small-set boundary expansion predicates and basic implications -/

namespace CSSCode

variable {n mX mZ : ℕ}

/-- `Z`-sector **small-set boundary expansion** with radius `β` and rate `γ`: every word `e` at
quotient distance `codeDist C.stabX e ≤ β` from `stabX` satisfies
`γ · codeDist C.stabX e ≤ |hz *ᵥ e|`.

This is the soundness-free expansion criterion used in [AnshuBreuckmannNirkhe2023, §2–§3] to
cluster low-energy states without assuming global local testability (`HasSoundnessZ`). -/
@[expose] def HasSmallSetBoundaryExpansionZ (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) : Prop :=
  ∀ e : Fin n → Bool, codeDist C.stabX e ≤ β →
    γ * (codeDist C.stabX e : ℝ) ≤ (hammingNorm (C.hz *ᵥ e) : ℝ)

/-- `X`-sector **small-set boundary expansion** with radius `β` and rate `γ`: every word `e` at
quotient distance `codeDist C.stabZ e ≤ β` from `stabZ` satisfies
`γ · codeDist C.stabZ e ≤ |hx *ᵥ e|`. -/
@[expose] def HasSmallSetBoundaryExpansionX (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) : Prop :=
  ∀ e : Fin n → Bool, codeDist C.stabZ e ≤ β →
    γ * (codeDist C.stabZ e : ℝ) ≤ (hammingNorm (C.hx *ᵥ e) : ℝ)

/-- `HasSmallSetBoundaryExpansionZ` is equivalent to the same bound restricted to minimum-weight
`stabX`-coset representatives (`hammingNorm e = codeDist C.stabX e`) of weight at most `β`. -/
theorem hasSmallSetBoundaryExpansionZ_iff_minimalRep (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) :
    C.HasSmallSetBoundaryExpansionZ β γ ↔
      ∀ e : Fin n → Bool, hammingNorm e = codeDist C.stabX e → hammingNorm e ≤ β →
        γ * (hammingNorm e : ℝ) ≤ (hammingNorm (C.hz *ᵥ e) : ℝ) := by
  refine ⟨fun h e hmin hwt => hmin ▸ h e (hmin ▸ hwt), fun h e hle => ?_⟩
  obtain ⟨u, hu, hdist⟩ := exists_mem_hammingDist_eq_codeDist C.stabX e
  have hnorm : hammingNorm (e + u) = codeDist C.stabX e :=
    (hammingDist_eq_hammingNorm_add e u).symm.trans hdist
  have hsyn : C.hz *ᵥ (e + u) = C.hz *ᵥ e := by
    rw [Matrix.mulVec_add, Cslib.Code.mem_parityCheckCode.mp (C.stabX_le_codeZ hu), add_zero]
  simpa only [hnorm, hsyn] using
    h (e + u) (hnorm.trans (codeDist_add_mem C.stabX hu).symm) (hnorm.le.trans hle)

/-- `HasSmallSetBoundaryExpansionX` is equivalent to the same bound restricted to minimum-weight
`stabZ`-coset representatives (`hammingNorm e = codeDist C.stabZ e`) of weight at most `β`. -/
theorem hasSmallSetBoundaryExpansionX_iff_minimalRep (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) :
    C.HasSmallSetBoundaryExpansionX β γ ↔
      ∀ e : Fin n → Bool, hammingNorm e = codeDist C.stabZ e → hammingNorm e ≤ β →
        γ * (hammingNorm e : ℝ) ≤ (hammingNorm (C.hx *ᵥ e) : ℝ) :=
  C.dual.hasSmallSetBoundaryExpansionZ_iff_minimalRep β γ

/-- `Z`-sector small-set boundary expansion up to `β` with positive rate `γ > 0` implies
`HasDistanceZ (β + 1)`. -/
theorem hasDistanceZ_of_smallSetBoundaryExpansionZ (C : CSSCode n mX mZ) {β : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionZ β γ) (hγ : 0 < γ) :
    C.HasDistanceZ (β + 1) := by
  intro z hz hnot
  have hpos : 0 < codeDist C.stabX z :=
    Nat.pos_of_ne_zero fun h0 => hnot ((codeDist_eq_zero_iff C.stabX z).mp h0)
  have hgt : β < codeDist C.stabX z := by
    by_contra! hle
    have hbd := hExp z hle
    rw [Cslib.Code.mem_parityCheckCode.mp hz, hammingNorm_zero, Nat.cast_zero] at hbd
    have : (0 : ℝ) < codeDist C.stabX z := Nat.cast_pos.mpr hpos
    nlinarith
  have := (codeDist_le C.stabX C.stabX.zero_mem).trans_eq (hammingDist_zero_right z)
  omega

/-- `X`-sector small-set boundary expansion up to `β` with positive rate `γ > 0` implies
`HasDistanceX (β + 1)`. -/
theorem hasDistanceX_of_smallSetBoundaryExpansionX (C : CSSCode n mX mZ) {β : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionX β γ) (hγ : 0 < γ) :
    C.HasDistanceX (β + 1) :=
  C.dual.hasDistanceZ_of_smallSetBoundaryExpansionZ hExp hγ

/-- Global `Z`-soundness `HasSoundnessZ sZ` together with distance `dZ ≥ 2 β` implies
`Z`-sector small-set boundary expansion `HasSmallSetBoundaryExpansionZ β (sZ · mZ / n)`. -/
theorem hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ (C : CSSCode n mX mZ) {dZ β : ℕ} {sZ : ℝ}
    (hn_pos : 0 < n) (hdZ : C.HasDistanceZ dZ) (hβ : 2 * β ≤ dZ)
    (hS : C.HasSoundnessZ sZ) :
    C.HasSmallSetBoundaryExpansionZ β (sZ * (mZ : ℝ) / (n : ℝ)) := by
  intro e hle
  obtain ⟨u, hu, hdist_u⟩ := exists_mem_hammingDist_eq_codeDist C.stabX e
  have hcd_le : codeDist C.codeZ e ≤ codeDist C.stabX e :=
    (codeDist_le C.codeZ (C.stabX_le_codeZ hu)).trans_eq hdist_u
  have hcd_eq : codeDist C.stabX e = codeDist C.codeZ e := by
    refine le_antisymm ?_ hcd_le
    by_contra! hlt
    obtain ⟨c, hc, hdist_c⟩ := exists_mem_hammingDist_eq_codeDist C.codeZ e
    by_cases hcu : c + u ∈ C.stabX
    · have := (codeDist_le C.stabX
        (BitString.add_cancel_right c u ▸ C.stabX.add_mem hcu hu)).trans_eq hdist_c
      omega
    · have htri := hammingDist_triangle c e u
      rw [hammingDist_comm c e, hdist_c, hdist_u, hammingDist_eq_hammingNorm_add] at htri
      have := hdZ (c + u) (C.codeZ.add_mem hc (C.stabX_le_codeZ hu)) hcu
      omega
  rw [hcd_eq, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
  linarith [hS e]

/-- Global `X`-soundness `HasSoundnessX sX` together with distance `dX ≥ 2 β` implies
`X`-sector small-set boundary expansion `HasSmallSetBoundaryExpansionX β (sX · mX / n)`. -/
theorem hasSmallSetBoundaryExpansionX_of_hasSoundnessX (C : CSSCode n mX mZ) {dX β : ℕ} {sX : ℝ}
    (hn_pos : 0 < n) (hdX : C.HasDistanceX dX) (hβ : 2 * β ≤ dX)
    (hS : C.HasSoundnessX sX) :
    C.HasSmallSetBoundaryExpansionX β (sX * (mX : ℝ) / (n : ℝ)) :=
  C.dual.hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ hn_pos hdX hβ hS

end CSSCode

/-! ### 3. Explicit asymptotic separation between small-set expansion and global soundness -/

/-- The `k × k` binary matrix whose first `k - 1` columns are standard basis vectors and whose
last column is the all-ones vector. Every nonzero vector of weight at most `k / 2` has syndrome
weight at least its own Hamming weight, while the all-ones vector has syndrome weight `1`. -/
@[expose] def soundnessSeparationMatrix (k : ℕ) : Matrix (Fin k) (Fin k) Bool :=
  Matrix.of fun i j => decide (i = j ∨ j.val + 1 = k)

private lemma soundnessSeparationMatrix_mulVec_last {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool) :
    (soundnessSeparationMatrix k *ᵥ x) ⟨k - 1, by omega⟩ = x ⟨k - 1, by omega⟩ := by
  let last : Fin k := ⟨k - 1, by omega⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single last (fun j _ hj => ?_) (by simp)]
  · simp [soundnessSeparationMatrix, last, Bool.mul_eq_and]
  · have : j.val + 1 ≠ k := fun h => hj (Fin.ext (by dsimp only [last]; omega))
    simp [soundnessSeparationMatrix, last, hj.symm, this, ← Bool.zero_eq_false]

private lemma soundnessSeparationMatrix_mulVec_of_ne_last {k : ℕ} (hk : 1 ≤ k)
    (x : Fin k → Bool) {i : Fin k} (hi : i ≠ ⟨k - 1, by omega⟩) :
    (soundnessSeparationMatrix k *ᵥ x) i = x i + x ⟨k - 1, by omega⟩ := by
  let last : Fin k := ⟨k - 1, by omega⟩
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ {i, last}) (fun j _ hj => ?_), Finset.sum_pair hi]
  · simp [soundnessSeparationMatrix, show k - 1 + 1 = k by omega, Bool.mul_eq_and]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have : j.val + 1 ≠ k := fun h => hj.2 (Fin.ext (by dsimp only [last]; omega))
    simp [soundnessSeparationMatrix, Ne.symm hj.1, this, ← Bool.zero_eq_false]

private lemma soundnessSeparationMatrix_mulVec_eq_self {k : ℕ} (hk : 1 ≤ k) {x : Fin k → Bool}
    (hlast : x ⟨k - 1, by omega⟩ = false) :
    soundnessSeparationMatrix k *ᵥ x = x := by
  ext i
  by_cases hi : i = ⟨k - 1, by omega⟩
  · exact hi ▸ soundnessSeparationMatrix_mulVec_last hk x
  · rw [soundnessSeparationMatrix_mulVec_of_ne_last hk x hi, hlast]
    exact Bool.xor_false (x i)

private lemma soundnessSeparationMatrix_mulVec_inj {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (soundnessSeparationMatrix k).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hlast : x ⟨k - 1, by omega⟩ = false := by
    simpa [soundnessSeparationMatrix_mulVec_last hk, Bool.zero_eq_false] using
      congrFun hx ⟨k - 1, by omega⟩
  simpa [soundnessSeparationMatrix_mulVec_eq_self hk hlast] using hx

private lemma soundnessSeparationMatrix_hammingNorm_add {k : ℕ} (hk : 1 ≤ k) {x : Fin k → Bool}
    (hlast : x ⟨k - 1, by omega⟩ = true) :
    hammingNorm (soundnessSeparationMatrix k *ᵥ x) + hammingNorm x = k + 1 := by
  let last : Fin k := ⟨k - 1, by omega⟩
  simp only [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat,
    ← Finset.sum_add_distrib]
  have hterm (i : Fin k) :
      ((soundnessSeparationMatrix k *ᵥ x) i).toNat + (x i).toNat = if i = last then 2 else 1 := by
    by_cases hi : i = last
    · subst hi
      simp [last, soundnessSeparationMatrix_mulVec_last hk, hlast]
    · rw [ite_eq_right hi, soundnessSeparationMatrix_mulVec_of_ne_last hk x hi, hlast]
      cases x i <;> rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.add_sum_erase _ _ (Finset.mem_univ last),
    ite_eq_left rfl, Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

private lemma soundnessSeparationMatrix_smallSet {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool)
    (hle : hammingNorm x ≤ k / 2) :
    hammingNorm x ≤ hammingNorm (soundnessSeparationMatrix k *ᵥ x) := by
  cases hlast : x ⟨k - 1, by omega⟩
  · rw [soundnessSeparationMatrix_mulVec_eq_self hk hlast]
  · have hsum := soundnessSeparationMatrix_hammingNorm_add hk hlast
    omega

private lemma soundnessSeparationMatrix_allOnes {k : ℕ} (hk : 1 ≤ k) :
    hammingNorm (soundnessSeparationMatrix k *ᵥ (fun _ => true)) = 1 := by
  have hsum := soundnessSeparationMatrix_hammingNorm_add hk (x := fun _ => true) rfl
  have hall : hammingNorm (fun _ : Fin k => true) = k := by
    simp [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
  omega

/-- Explicit `2 k`-qubit block CSS code with `hx` acting as `soundnessSeparationMatrix k` on the
second block of `k` qubits and `hz` acting as `soundnessSeparationMatrix k` on the first block of
`k` qubits. This family has `logicalDim = 0` and separates linear-radius small-set boundary
expansion (`β = k / 2 = n / 4`, `γ = 1`) from global constant soundness (`sZ, sX ≤ 2 / k`). -/
@[expose] def soundnessSeparationCSSCode (k : ℕ) : CSSCode (2 * k) k k where
  hx := Matrix.of fun i j =>
    if h : k ≤ j.val then soundnessSeparationMatrix k i ⟨j.val - k, by omega⟩ else false
  hz := Matrix.of fun i j =>
    if h : j.val < k then soundnessSeparationMatrix k i ⟨j.val, h⟩ else false
  orth i j := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun q _ => ?_
    change (if h : k ≤ q.val then soundnessSeparationMatrix k i ⟨q.val - k, by omega⟩ else false) *
      (if h : q.val < k then soundnessSeparationMatrix k j ⟨q.val, h⟩ else false) = 0
    by_cases hq : q.val < k
    · have hnot : ¬ k ≤ q.val := by omega
      simp only [hnot, hq, ↓reduceDIte, Bool.mul_eq_and, Bool.false_and, Bool.zero_eq_false]
    · have hge : k ≤ q.val := by omega
      simp only [hge, hq, ↓reduceDIte, Bool.mul_eq_and, Bool.and_false, Bool.zero_eq_false]

private def splitLeft {k : ℕ} (z : Fin (2 * k) → Bool) : Fin k → Bool :=
  fun i => z ⟨i.val, by omega⟩

private def splitRight {k : ℕ} (z : Fin (2 * k) → Bool) : Fin k → Bool :=
  fun i => z ⟨k + i.val, by omega⟩

/-- Involutive block swap on `Fin (2 * k)` exchanging the first `k` and last `k` coordinates. -/
private def swapBlocks {k : ℕ} : Fin (2 * k) ≃ Fin (2 * k) where
  toFun q := if h : q.val < k then ⟨q.val + k, by omega⟩ else ⟨q.val - k, by omega⟩
  invFun q := if h : q.val < k then ⟨q.val + k, by omega⟩ else ⟨q.val - k, by omega⟩
  left_inv q := by
    by_cases h : q.val < k
    · have h' : ¬ (q.val + k < k) := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega
    · have h' : q.val - k < k := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega
  right_inv q := by
    by_cases h : q.val < k
    · have h' : ¬ (q.val + k < k) := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega
    · have h' : q.val - k < k := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega

private def swapVec {k : ℕ} (v : Fin (2 * k) → Bool) : Fin (2 * k) → Bool :=
  fun q => v (swapBlocks q)

private lemma swapVec_involutive {k : ℕ} (v : Fin (2 * k) → Bool) : swapVec (swapVec v) = v :=
  funext fun q => congrArg v (swapBlocks.left_inv q)

private lemma swapVec_add {k : ℕ} (u v : Fin (2 * k) → Bool) :
    swapVec (u + v) = swapVec u + swapVec v := rfl

private lemma dotProduct_swapVec {k : ℕ} (u v : Fin (2 * k) → Bool) :
    swapVec u ⬝ᵥ swapVec v = u ⬝ᵥ v :=
  Fintype.sum_equiv swapBlocks _ _ fun _ => rfl

private lemma hammingDist_swapVec {k : ℕ} (u v : Fin (2 * k) → Bool) :
    hammingDist (swapVec u) (swapVec v) = hammingDist u v := by
  simp only [hammingDist_eq_hammingNorm_add, ← swapVec_add, ← Cslib.BitString.weight_eq_hammingNorm,
    Cslib.BitString.weight_eq_sum_toNat]
  exact Fintype.sum_equiv swapBlocks _ _ fun _ => rfl

private lemma soundnessSeparationCSSCode_hz_swapBlocks {k : ℕ} (i : Fin k) (q : Fin (2 * k)) :
    (soundnessSeparationCSSCode k).hz i (swapBlocks q) = (soundnessSeparationCSSCode k).hx i q := by
  dsimp only [soundnessSeparationCSSCode, Matrix.of_apply, swapBlocks, Equiv.coe_fn_mk]
  by_cases hq : q.val < k
  · simp [hq, show ¬ k ≤ q.val by omega, show ¬ q.val + k < k by omega]
  · simp [hq, show k ≤ q.val by omega, show q.val - k < k by omega]

private lemma soundnessSeparationCSSCode_hx_mulVec_eq_hz {k : ℕ} (x : Fin (2 * k) → Bool) :
    (soundnessSeparationCSSCode k).hx *ᵥ x = (soundnessSeparationCSSCode k).hz *ᵥ swapVec x := by
  ext i
  exact Fintype.sum_equiv swapBlocks _ _ fun q => by
    simp [soundnessSeparationCSSCode_hz_swapBlocks, swapVec,
      show swapBlocks (swapBlocks q) = q from swapBlocks.left_inv q]

private lemma soundnessSeparationCSSCode_hz_mulVec {k : ℕ} (z : Fin (2 * k) → Bool) :
    (soundnessSeparationCSSCode k).hz *ᵥ z = soundnessSeparationMatrix k *ᵥ splitLeft z := by
  ext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Fintype.sum_equiv (finCongr (show k + k = 2 * k by omega)) _ _ (fun _ => rfl),
    Fin.sum_univ_add]
  simp only [finCongr_apply]
  have hR : ∑ q : Fin k, (soundnessSeparationCSSCode k).hz i
      (Fin.cast (by omega) (Fin.natAdd k q)) * z (Fin.cast (by omega) (Fin.natAdd k q)) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      dsimp only [soundnessSeparationCSSCode, Matrix.of_apply]
      rw [dite_eq_right (by fin_index), ← Bool.zero_eq_false, zero_mul]
  rw [hR, add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [soundnessSeparationCSSCode, Matrix.of_apply, splitLeft]
  rw [dite_eq_left (by fin_index)]
  rfl

private lemma soundnessSeparationCSSCode_mem_codeZ {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 * k) → Bool) :
    z ∈ (soundnessSeparationCSSCode k).codeZ ↔ splitLeft z = 0 := by
  rw [CSSCode.codeZ, Cslib.Code.mem_parityCheckCode, soundnessSeparationCSSCode_hz_mulVec]
  exact ⟨fun h => soundnessSeparationMatrix_mulVec_inj hk (by simpa using h),
    fun h => by rw [h, Matrix.mulVec_zero]⟩

private lemma soundnessSeparationCSSCode_mem_codeX_iff_swap {k : ℕ} (x : Fin (2 * k) → Bool) :
    x ∈ (soundnessSeparationCSSCode k).codeX ↔
      swapVec x ∈ (soundnessSeparationCSSCode k).codeZ := by
  rw [CSSCode.codeX, CSSCode.codeZ, Cslib.Code.mem_parityCheckCode,
    Cslib.Code.mem_parityCheckCode, soundnessSeparationCSSCode_hx_mulVec_eq_hz]

private lemma soundnessSeparationCSSCode_mem_stabX {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 * k) → Bool) :
    z ∈ (soundnessSeparationCSSCode k).stabX ↔ splitLeft z = 0 := by
  rw [CSSCode.stabX, Cslib.BitString.mem_orthogonal]
  refine ⟨fun h => funext fun i => ?_, fun h x hx => Finset.sum_eq_zero fun q _ => ?_⟩
  · have hbasis : Pi.single (⟨i.val, by omega⟩ : Fin (2 * k)) true ∈
        (soundnessSeparationCSSCode k).codeX := by
      rw [soundnessSeparationCSSCode_mem_codeX_iff_swap, soundnessSeparationCSSCode_mem_codeZ hk]
      ext j
      simpa only [splitLeft, swapVec, Pi.zero_apply] using
        Pi.single_eq_of_ne (M := fun _ => Bool) (by fin_index [swapBlocks, Equiv.coe_fn_mk]) true
    simpa [dotProduct_comm, dotProduct_single, Bool.mul_eq_and, splitLeft] using h _ hbasis
  · have hxR := (soundnessSeparationCSSCode_mem_codeZ hk _).mp
      ((soundnessSeparationCSSCode_mem_codeX_iff_swap x).mp hx)
    by_cases hq : q.val < k
    · rw [show z q = 0 from congrFun h ⟨q.val, hq⟩, mul_zero]
    · have hsw : swapBlocks (⟨q.val - k, by omega⟩ : Fin (2 * k)) = q := by
        ext; simp [swapBlocks, show q.val - k < k by omega]; omega
      have hx0 : x q = 0 := by
        simpa [splitLeft, swapVec, hsw] using congrFun hxR ⟨q.val - k, by omega⟩
      rw [hx0, zero_mul]

private lemma soundnessSeparationCSSCode_mem_stabZ_iff_swap {k : ℕ} (x : Fin (2 * k) → Bool) :
    x ∈ (soundnessSeparationCSSCode k).stabZ ↔
      swapVec x ∈ (soundnessSeparationCSSCode k).stabX := by
  rw [CSSCode.stabZ, CSSCode.stabX, Cslib.BitString.mem_orthogonal, Cslib.BitString.mem_orthogonal]
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · rw [← dotProduct_swapVec, swapVec_involutive]
    exact h _ ((soundnessSeparationCSSCode_mem_codeX_iff_swap v).mp hv)
  · rw [← dotProduct_swapVec]
    exact h _ (by rwa [soundnessSeparationCSSCode_mem_codeX_iff_swap, swapVec_involutive])

private lemma hammingNorm_eq_splitLeft_add_splitRight {k : ℕ} (v : Fin (2 * k) → Bool) :
    hammingNorm v = hammingNorm (splitLeft v) + hammingNorm (splitRight v) := by
  simp only [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
  rw [← Fintype.sum_equiv (finCongr (show k + k = 2 * k by omega)) _ _ (fun _ => rfl),
    Fin.sum_univ_add]
  rfl

private lemma soundnessSeparationCSSCode_codeDist_stabX {k : ℕ} (hk : 1 ≤ k)
    (z : Fin (2 * k) → Bool) :
    codeDist (soundnessSeparationCSSCode k).stabX z = hammingNorm (splitLeft z) := by
  apply le_antisymm
  · let u : Fin (2 * k) → Bool := fun q => if q.val < k then false else z q
    have hu : u ∈ (soundnessSeparationCSSCode k).stabX :=
      (soundnessSeparationCSSCode_mem_stabX hk u).mpr
        (funext fun i => by simp [splitLeft, u, i.isLt, ← Bool.zero_eq_false])
    refine (codeDist_le _ hu).trans_eq ?_
    rw [hammingDist_eq_hammingNorm_add, hammingNorm_eq_splitLeft_add_splitRight]
    have hL : splitLeft (z + u) = splitLeft z := funext fun i => by
      simp [splitLeft, u, i.isLt, Bool.add_eq_xor]
    have hR : splitRight (z + u) = 0 := funext fun i => by
      simp [splitRight, u, show ¬ k + i.val < k by omega, Bool.add_eq_xor, ← Bool.zero_eq_false]
    rw [hL, hR, hammingNorm_zero, add_zero]
  · obtain ⟨u, hu, hdist⟩ := exists_mem_hammingDist_eq_codeDist _ z
    have huL := (soundnessSeparationCSSCode_mem_stabX hk u).mp hu
    have hL : splitLeft (z + u) = splitLeft z := funext fun i => by
      simp [splitLeft, show u ⟨i.val, by omega⟩ = 0 from congrFun huL i]
    rw [← hdist, hammingDist_eq_hammingNorm_add, hammingNorm_eq_splitLeft_add_splitRight, hL]
    exact Nat.le_add_right _ _

private lemma codeDist_swap_eq {k : ℕ}
    {S T : Submodule Bool (Fin (2 * k) → Bool)}
    (hST : ∀ v, v ∈ S ↔ swapVec v ∈ T) (x : Fin (2 * k) → Bool) :
    codeDist S x = codeDist T (swapVec x) := by
  have hle {A B : Submodule Bool (Fin (2 * k) → Bool)} (hAB : ∀ v, v ∈ A → swapVec v ∈ B)
      (y : Fin (2 * k) → Bool) : codeDist B (swapVec y) ≤ codeDist A y := by
    obtain ⟨a, ha, hd⟩ := exists_mem_hammingDist_eq_codeDist A y
    exact ((codeDist_le B (hAB a ha)).trans_eq (hammingDist_swapVec y a)).trans_eq hd
  exact le_antisymm
    (by simpa [swapVec_involutive] using
      hle (fun v hv => (hST _).mpr (by rwa [swapVec_involutive])) (swapVec x))
    (hle (fun v hv => (hST v).mp hv) x)

/-- `soundnessSeparationCSSCode k` satisfies `Z`-sector small-set boundary expansion at linear
radius `k / 2 = n / 4` and unit expansion rate `1`. -/
theorem soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ {k : ℕ} :
    (soundnessSeparationCSSCode k).HasSmallSetBoundaryExpansionZ (k / 2) 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro e _
    have hcd : codeDist (soundnessSeparationCSSCode 0).stabX e = 0 := by
      rw [show e = 0 from funext fun i => Fin.elim0 i, codeDist_eq_zero_iff]
      exact Submodule.zero_mem _
    simp [hcd]
  · intro e hle
    rw [soundnessSeparationCSSCode_codeDist_stabX hk] at hle ⊢
    rw [one_mul, soundnessSeparationCSSCode_hz_mulVec]
    exact_mod_cast soundnessSeparationMatrix_smallSet hk (splitLeft e) hle

/-- `soundnessSeparationCSSCode k` satisfies `X`-sector small-set boundary expansion at linear
radius `k / 2 = n / 4` and unit expansion rate `1`. -/
theorem soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX {k : ℕ} :
    (soundnessSeparationCSSCode k).HasSmallSetBoundaryExpansionX (k / 2) 1 := by
  intro e hle
  rw [codeDist_swap_eq soundnessSeparationCSSCode_mem_stabZ_iff_swap] at hle ⊢
  rw [soundnessSeparationCSSCode_hx_mulVec_eq_hz]
  exact soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ (swapVec e) hle

/-- Any global `Z`-soundness parameter of `soundnessSeparationCSSCode k` satisfies `sZ ≤ 2 / k`. -/
theorem soundnessSeparationCSSCode_soundnessZ_le {k : ℕ} (hk : 1 ≤ k) {sZ : ℝ}
    (hS : (soundnessSeparationCSSCode k).HasSoundnessZ sZ) :
    sZ ≤ 2 / (k : ℝ) := by
  let zStar : Fin (2 * k) → Bool := fun q => decide (q.val < k)
  have hL : splitLeft zStar = fun _ => true := funext fun i => decide_eq_true i.isLt
  have hcodeEq : (soundnessSeparationCSSCode k).codeZ = (soundnessSeparationCSSCode k).stabX :=
    SetLike.ext fun z => (soundnessSeparationCSSCode_mem_codeZ hk z).trans
      (soundnessSeparationCSSCode_mem_stabX hk z).symm
  have hcd : codeDist (soundnessSeparationCSSCode k).codeZ zStar = k := by
    rw [hcodeEq, soundnessSeparationCSSCode_codeDist_stabX hk, hL,
      ← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
    simp
  have hbd := hS zStar
  rw [hcd, soundnessSeparationCSSCode_hz_mulVec, hL, soundnessSeparationMatrix_allOnes hk] at hbd
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]
  cast_nlinarith

/-- Any global `X`-soundness parameter of `soundnessSeparationCSSCode k` satisfies `sX ≤ 2 / k`. -/
theorem soundnessSeparationCSSCode_soundnessX_le {k : ℕ} (hk : 1 ≤ k) {sX : ℝ}
    (hS : (soundnessSeparationCSSCode k).HasSoundnessX sX) :
    sX ≤ 2 / (k : ℝ) := by
  refine soundnessSeparationCSSCode_soundnessZ_le hk (sZ := sX) fun z => ?_
  have hx := hS (swapVec z)
  rw [codeDist_swap_eq soundnessSeparationCSSCode_mem_codeX_iff_swap,
    soundnessSeparationCSSCode_hx_mulVec_eq_hz, swapVec_involutive] at hx
  exact hx

/-! ### 4. Soundness-free low-syndrome Markov concentration and ABN22 clustering -/

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The set of `Z`-basis strings whose `Z`-syndrome weight is at most `τ`. -/
@[expose] noncomputable def lowSyndromeSetZ (C : CSSCode n mX mZ) (τ : ℝ) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun z : Fin n → Bool => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ
  Finset.univ.filter fun z => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ

/-- The set of `X`-basis strings whose `X`-syndrome weight is at most `τ`. -/
@[expose] noncomputable def lowSyndromeSetX (C : CSSCode n mX mZ) (τ : ℝ) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun x : Fin n → Bool => (hammingNorm (C.hx *ᵥ x) : ℝ) ≤ τ
  Finset.univ.filter fun x => (hammingNorm (C.hx *ᵥ x) : ℝ) ≤ τ

/-- Membership characterization for `lowSyndromeSetZ`. -/
theorem mem_lowSyndromeSetZ (C : CSSCode n mX mZ) (τ : ℝ) (z : Fin n → Bool) :
    z ∈ C.lowSyndromeSetZ τ ↔ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ := by
  let _ := Classical.decPred fun z : Fin n → Bool => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ
  simp only [lowSyndromeSetZ, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `lowSyndromeSetX`. -/
theorem mem_lowSyndromeSetX (C : CSSCode n mX mZ) (τ : ℝ) (x : Fin n → Bool) :
    x ∈ C.lowSyndromeSetX τ ↔ (hammingNorm (C.hx *ᵥ x) : ℝ) ≤ τ :=
  C.dual.mem_lowSyndromeSetZ τ x

/-- **Soundness-free Markov concentration (`Z`-basis):** for any `τ > 0` and any density matrix `ρ`,
the `Z`-basis probability mass on `lowSyndromeSetZ τ` is at least
`1 - (mX + mZ) · Tr(H ρ) / τ` (requiring no `CSSCode.HasSoundnessZ`). -/
theorem one_sub_le_sum_diagProbZ_lowSyndromeSetZ (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {τ : ℝ} (hτ : 0 < τ) :
    1 - ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / τ ≤
      ∑ z ∈ C.lowSyndromeSetZ τ, diagProbZ ρ z := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun z => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ) (diagProbZ ρ)
  rw [sum_diagProbZ_eq_one hρ] at hsplit
  have htail :
      ∑ z ∈ Finset.univ.filter (fun z => ¬ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ), diagProbZ ρ z ≤
        ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / τ := by
    rw [le_div_iff₀ hτ, Finset.sum_mul, C.energy_eq_expected_syndrome hρ]
    calc ∑ z ∈ Finset.univ.filter (fun z => ¬ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ),
            diagProbZ ρ z * τ
        ≤ ∑ z ∈ Finset.univ.filter (fun z => ¬ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ),
            diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
            (not_le.mp (Finset.mem_filter.mp hz).2).le (diagProbZ_nonneg hρ z)
      _ ≤ ∑ z, diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg (diagProbZ_nonneg hρ z) (Nat.cast_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left <| Finset.sum_nonneg fun x _ =>
          mul_nonneg (diagProbX_nonneg hρ x) (Nat.cast_nonneg _)
  have hset : C.lowSyndromeSetZ τ =
      Finset.univ.filter fun z => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ :=
    Finset.ext fun z => by simp [mem_lowSyndromeSetZ]
  linarith [hset ▸ hsplit]

/-- **Soundness-free Markov concentration (`X`-basis):** for any `τ > 0` and any density matrix `ρ`,
the `X`-basis probability mass on `lowSyndromeSetX τ` is at least
`1 - (mX + mZ) · Tr(H ρ) / τ` (requiring no `CSSCode.HasSoundnessX`). -/
theorem one_sub_le_sum_diagProbX_lowSyndromeSetX (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {τ : ℝ} (hτ : 0 < τ) :
    1 - ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / τ ≤
      ∑ x ∈ C.lowSyndromeSetX τ, diagProbX ρ x := by
  have h := C.dual.one_sub_le_sum_diagProbZ_lowSyndromeSetZ
    (isDensityMatrix_hadamardN_conj hρ) hτ
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

/-- Forbidden quotient-distance gap `(r, β]` between any two low-syndrome strings under
`HasSmallSetBoundaryExpansionZ β γ`. -/
private theorem lowSyndrome_codeDist_gap (C : CSSCode n mX mZ) {β r : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionZ β γ) (hγ : 0 < γ)
    {z₁ z₂ : Fin n → Bool}
    (hz₁ : z₁ ∈ C.lowSyndromeSetZ (γ * (r : ℝ) / 2))
    (hz₂ : z₂ ∈ C.lowSyndromeSetZ (γ * (r : ℝ) / 2))
    (hle : codeDist C.stabX (z₁ + z₂) ≤ β) :
    codeDist C.stabX (z₁ + z₂) ≤ r := by
  have h1 := (C.mem_lowSyndromeSetZ _ z₁).mp hz₁
  have h2 := (C.mem_lowSyndromeSetZ _ z₂).mp hz₂
  have htri_nat : hammingNorm (C.hz *ᵥ (z₁ + z₂)) ≤
      hammingNorm (C.hz *ᵥ z₁) + hammingNorm (C.hz *ᵥ z₂) :=
    Matrix.mulVec_add C.hz z₁ z₂ ▸ hammingNorm_add_le (C.hz *ᵥ z₁) (C.hz *ᵥ z₂)
  have htri : (hammingNorm (C.hz *ᵥ (z₁ + z₂)) : ℝ) ≤ γ * (r : ℝ) := by cast_linarith
  have hbd := hExp (z₁ + z₂) hle
  exact_mod_cast (show (codeDist C.stabX (z₁ + z₂) : ℝ) ≤ r by nlinarith)

/-- **ABN22 Soundness-Free Low-Syndrome Clustering Theorem (`Z`-basis):**
Following [AnshuBreuckmannNirkhe2023, §2–§3], if `C` satisfies `HasSmallSetBoundaryExpansionZ β γ`
with `0 < γ` and `2 r ≤ β`, then the low-syndrome set `lowSyndromeSetZ (γ · r / 2)` admits an
exact partition into `T > 0` pairwise disjoint clusters `K : Fin T → Finset (Fin n → Bool)` such
that:
1. `Finset.univ.biUnion K = C.lowSyndromeSetZ (γ * r / 2)`;
2. distinct clusters are pairwise separated by Hamming distance strictly greater than `β`;
3. every cluster has cardinality at most `Nat.card C.stabX · |B_H(n, r)|`. -/
theorem exists_smallSet_clustersZ (C : CSSCode n mX mZ) {β r : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionZ β γ) (hγ : 0 < γ) (hr : 2 * r ≤ β) :
    ∃ (T : ℕ) (K : Fin T → Finset (Fin n → Bool)),
      0 < T ∧
      Finset.univ.biUnion K = C.lowSyndromeSetZ (γ * (r : ℝ) / 2) ∧
      (∀ i j : Fin T, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i j : Fin T, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, β < hammingDist x y) ∧
      (∀ i : Fin T, #(K i) ≤ Nat.card C.stabX * #{e : Fin n → Bool | hammingNorm e ≤ r}) := by
  classical
  let L := C.lowSyndromeSetZ (γ * (r : ℝ) / 2)
  have htrans {z₁ z₂ z₃} (hz₁ : z₁ ∈ L) (hz₃ : z₃ ∈ L)
      (h12 : codeDist C.stabX (z₁ + z₂) ≤ r) (h23 : codeDist C.stabX (z₂ + z₃) ≤ r) :
      codeDist C.stabX (z₁ + z₃) ≤ r := by
    have hsum : z₁ + z₃ = (z₁ + z₂) + (z₂ + z₃) := by
      rw [show (z₁ + z₂) + (z₂ + z₃) = (z₁ + z₃) + (z₂ + z₂) by abel, BitString.add_self, add_zero]
    exact C.lowSyndrome_codeDist_gap hExp hγ hz₁ hz₃
      (hsum ▸ (codeDist_add_le _ _ _).trans (by omega))
  let cl (z : Fin n → Bool) := L.filter fun w => codeDist C.stabX (z + w) ≤ r
  have hcl_eq {z₁ z₂} (hz₁ : z₁ ∈ L) (hz₂ : z₂ ∈ L) (h12 : codeDist C.stabX (z₁ + z₂) ≤ r) :
      cl z₁ = cl z₂ := Finset.ext fun w => by
    simp only [cl, Finset.mem_filter]
    exact ⟨fun ⟨hw, h1w⟩ => ⟨hw, htrans hz₂ hw (by rwa [add_comm]) h1w⟩,
      fun ⟨hw, h2w⟩ => ⟨hw, htrans hz₁ hw h12 h2w⟩⟩
  let classes := L.image cl
  have h0L : (0 : Fin n → Bool) ∈ L := by
    rw [C.mem_lowSyndromeSetZ, Matrix.mulVec_zero, hammingNorm_zero, Nat.cast_zero]
    positivity
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe classes)).symm
  let K (i : Fin #classes) := (e i).val
  have hK_mem (i : Fin #classes) : ∃ z ∈ L, K i = cl z := by
    obtain ⟨z, hz, hcl⟩ := Finset.mem_image.mp (e i).property
    exact ⟨z, hz, hcl.symm⟩
  have hsep : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, β < hammingDist x y :=
    fun i j hij x hx y hy => by
      obtain ⟨zi, hzi, hKi⟩ := hK_mem i
      obtain ⟨zj, hzj, hKj⟩ := hK_mem j
      obtain ⟨hxL, hix⟩ := Finset.mem_filter.mp (hKi ▸ hx)
      obtain ⟨hyL, hjy⟩ := Finset.mem_filter.mp (hKj ▸ hy)
      by_contra! hle
      have hcd_le : codeDist C.stabX (x + y) ≤ β :=
        ((codeDist_le _ C.stabX.zero_mem).trans_eq
          ((hammingDist_zero_right _).trans (hammingDist_eq_hammingNorm_add x y).symm)).trans hle
      have hxy := C.lowSyndrome_codeDist_gap hExp hγ hxL hyL hcd_le
      exact hij (e.injective (Subtype.ext <| hKi.trans <|
        (hcl_eq hzi hzj (htrans hzi hzj (htrans hzi hyL hix hxy) (by rwa [add_comm]))).trans
          hKj.symm))
  refine ⟨#classes, K, Finset.card_pos.mpr ⟨cl 0, Finset.mem_image_of_mem _ h0L⟩, ?_, ?_, hsep, ?_⟩
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hzi⟩ => ?_, fun hz => ⟨e.symm ⟨cl z, Finset.mem_image_of_mem _ hz⟩, ?_⟩⟩
    · obtain ⟨_, _, hKi⟩ := hK_mem i
      exact (Finset.mem_filter.mp (hKi ▸ hzi)).1
    · simp only [K, Equiv.apply_symm_apply, cl, Finset.mem_filter, BitString.add_self,
        (codeDist_eq_zero_iff _ _).mpr C.stabX.zero_mem, Nat.zero_le, and_true]
      exact hz
  · refine fun i j hij => Finset.disjoint_left.mpr fun x hxi hxj => ?_
    have hlt := hsep i j hij x hxi x hxj
    rw [hammingDist_self] at hlt
    omega
  · intro i
    obtain ⟨z₀, _, hKi⟩ := hK_mem i
    refine (Finset.card_le_card fun w hw => ?_).trans (C.card_clusterZ_le r z₀)
    obtain ⟨u, hu, hd⟩ := (codeDist_le_iff _ _ _).mp
      (Finset.mem_filter.mp (show w ∈ L.filter _ from hKi ▸ hw)).2
    exact (C.mem_clusterZ r z₀ w).mpr ⟨u, hu, by
      simpa only [hammingDist_eq_hammingNorm_add, show w + (z₀ + u) = (z₀ + w) + u by abel]
        using hd⟩

/-- **ABN22 Soundness-Free Low-Syndrome Clustering Theorem (`X`-basis):**
Exact `X`-dual of `exists_smallSet_clustersZ`. -/
theorem exists_smallSet_clustersX (C : CSSCode n mX mZ) {β r : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionX β γ) (hγ : 0 < γ) (hr : 2 * r ≤ β) :
    ∃ (T : ℕ) (K : Fin T → Finset (Fin n → Bool)),
      0 < T ∧
      Finset.univ.biUnion K = C.lowSyndromeSetX (γ * (r : ℝ) / 2) ∧
      (∀ i j : Fin T, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i j : Fin T, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, β < hammingDist x y) ∧
      (∀ i : Fin T, #(K i) ≤ Nat.card C.stabZ * #{e : Fin n → Bool | hammingNorm e ≤ r}) :=
  C.dual.exists_smallSet_clustersZ hExp hγ hr

end CSSCode

end Cslib.Quantum
