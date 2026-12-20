/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.TargetCollisionResistant
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.ReplaceRow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PadicVal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Foundations.Logic.Function.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shoup XOR-masking composition (`[Shoup2000]`, `[HHRVW2020]` Lemma 5.7)

This module formalizes Shoup's XOR-masking composition theorem (`[Shoup2000]`; restated as
`[HHRVW2020]`, Section 5.1.4, Lemma 5.7, pp. 29–30), stretching a target collision-resistant
shrinking compression function
$H_K : \{0, 1\}^{b + s} \to \{0, 1\}^b$ ($s \ge 1$) to $t$ sequential steps with a single shared
subkey $K$ and $\lfloor \log_2 t \rfloor + 1$ public $b$-bit XOR masks (`O(|K| + b log t)` total
key bits):

1. **XOR-masked sequential cascade (`shoupState`, `shoupCascade`,
   `exists_shoupCascade_step_collision`)**: iterates `i = 1, ..., t` with mask
   `BitString.listRow b (padicValNat 2 i) masks` and `s`-bit chunk `shoupChunk b s i x`,
   extracting an in-range step collision (`1 ≤ i ≤ t`) from any fixed-length message collision
   when `b ≤ L ≤ b + t * s`.
2. **Mask-reconstruction bijection (`shoupPackMasks`, `shoupStepInput_shoupPackMasks`,
   `uniformList_map_shoupPackMasks`, `computableInPolyTime_shoupPackMasks`)**: reconstructs the
   XOR masks via one downward scan using binary trailing-zero (`padicValNat 2`) last-occurrence
   breakpoints, proving both that step `iStar` receives
   `listRow b (padicValNat 2 iStar) T ++ shoupChunk b s iStar x` and that `T ↦ shoupPackMasks ... T`
   preserves `BitString.uniformList (shoupMasksLen b t)` via an explicit left-inverse.
3. **Target collision-resistant composition (`shoupComposeKeyLen`, `shoupComposeEval`,
   `shoupComposeChoose`, `shoupComposeFindWith`, `shoupComposeAdversary`,
   `targetCollisionResistantOn_shoupCompose`)**: packages `[Shoup2000]` / `[HHRVW2020]` Lemma 5.7
   with `O(|y| log t)` key length (`shoupComposeKeyLen_le`) and explicit multiplicative loss
   `dyadicSize (t n)`, exposing the pre-key and post-key reduction stages so downstream candidate
   concatenations can reuse them directly.

## Main definitions

* `Cslib.Crypto.shoupMaskCount`, `Cslib.Crypto.shoupMasksLen`: number and total bit length of the
  $\lfloor \log_2 t \rfloor + 1$ XOR masks.
* `Cslib.Crypto.shoupChunk`, `Cslib.Crypto.shoupStepInput`, `Cslib.Crypto.shoupState`,
  `Cslib.Crypto.shoupCascade`: Shoup's $\nu_2(i)$-indexed XOR-masked sequential cascade.
* `Cslib.Crypto.shoupPackMasks`: polynomial-time mask-reconstruction algorithm (`[Shoup2000]`;
  `[HHRVW2020]`, Section 5.1.4, Lemma 5.7, pp. 29–30).
* `Cslib.Crypto.shoupComposeKeyLen`, `Cslib.Crypto.shoupComposeEval`,
  `Cslib.Crypto.shoupComposeChoose`, `Cslib.Crypto.shoupComposeFindWith`,
  `Cslib.Crypto.shoupComposeAdversary`: standalone `[HHRVW2020]` Lemma 5.7 construction and
  reduction stages.

## Main results

* `Cslib.Crypto.exists_shoupCascade_step_collision`: deterministic step-collision extractor from a
  distinct equal-length message collision on `shoupCascade`.
* `Cslib.Crypto.shoupStepInput_shoupPackMasks`: planted target input at step `iStar`.
* `Cslib.Crypto.uniformList_map_shoupPackMasks`: exact uniform distribution of constructed masks.
* `Cslib.Crypto.shoupComposeKeyLen_le`: `keyLen n + (Nat.log 2 (t n) + 1) * b n ≤
  (Nat.log 2 (t n) + 2) * keyLen n` when `b n ≤ keyLen n` (`O(|y| log t)` bound).
* `Cslib.Crypto.succProbability_targetCollisionGame_shoupCompose_le`,
  `Cslib.Crypto.targetCollisionResistantOn_shoupCompose`,
  `Cslib.Crypto.exists_withinControlProfile_shoupComposeChoose`,
  `Cslib.Crypto.exists_withinControlProfile_shoupComposeFindWith`: `[Shoup2000]` / `[HHRVW2020]`
  Lemma 5.7 concrete, asymptotic, and finite-control stage theorems with loss `dyadicSize (t n)`.

## References

* [V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*, EUROCRYPT 2000,
  LNCS 1807, pp. 445–452][Shoup2000]
* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*, Section 5.1.4, Lemma 5.7, pp. 29–30][HHRVW2020]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Finset ProbComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 2-adic valuation combinatorics (`[Shoup2000]`; `[HHRVW2020]`, Lemma 5.7, pp. 29–30) -/

private theorem two_prime_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem pow_mul_div_padicValNat_odd {m v : ℕ} (hm : 1 ≤ m) (hv : padicValNat 2 m = v) :
    2 ^ v * (m / 2 ^ v) = m ∧ (m / 2 ^ v) % 2 = 1 := by
  have := two_prime_fact
  have hv_mult : multiplicity 2 m = v := Nat.padicValNat_def.symm.trans hv
  have hm_eq : 2 ^ v * (m / 2 ^ v) = m := Nat.mul_div_cancel' (hv_mult ▸ pow_multiplicity_dvd 2 m)
  have hnd : ¬ 2 ^ (v + 1) ∣ m := hv_mult ▸ pow_succ_multiplicity_not_dvd (p := 2) (by omega)
  rw [← hm_eq, pow_succ] at hnd
  have h2 : ¬ 2 ∣ m / 2 ^ v := fun h => hnd (mul_dvd_mul_left (2 ^ v) h)
  exact ⟨hm_eq, by omega⟩

private theorem shoup_fact1 {A B : ℕ} (hA : 1 ≤ A) (hAB : A < B)
    (hv : padicValNat 2 A = padicValNat 2 B) :
    ∃ C, A < C ∧ C < B ∧ padicValNat 2 A < padicValNat 2 C := by
  have := two_prime_fact
  set v := padicValNat 2 A
  obtain ⟨hA_eq, ha_odd⟩ := pow_mul_div_padicValNat_odd hA (rfl : padicValNat 2 A = v)
  obtain ⟨hB_eq, hb_odd⟩ := pow_mul_div_padicValNat_odd (by omega) hv.symm
  set a := A / 2 ^ v
  set b := B / 2 ^ v
  have hpow : 0 < 2 ^ v := Nat.two_pow_pos v
  have hab : a < b := Nat.lt_of_mul_lt_mul_left (hA_eq.symm ▸ hB_eq.symm ▸ hAB)
  refine ⟨2 ^ v * (a + 1),
    hA_eq ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpow,
    hB_eq ▸ Nat.mul_lt_mul_of_pos_left (by omega) hpow, ?_⟩
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (by positivity)).mp
    (pow_succ 2 v ▸ mul_dvd_mul_left (2 ^ v) (show 2 ∣ a + 1 by omega))

private theorem shoup_fact2 {A B ν : ℕ} (_hA : 1 ≤ A) (hAB : A < B)
    (hν : ν < min (padicValNat 2 A) (padicValNat 2 B)) :
    ∃ C, A < C ∧ C < B ∧ padicValNat 2 C = ν := by
  have := two_prime_fact
  obtain ⟨qa, hqa⟩ := (multiplicity_dvd_iff_le (by omega)).mpr
    (Nat.padicValNat_def (p := 2) ▸ (Nat.lt_min.mp hν).1)
  obtain ⟨qb, hqb⟩ := (multiplicity_dvd_iff_le (by omega)).mpr
    (Nat.padicValNat_def (p := 2) ▸ (Nat.lt_min.mp hν).2)
  have hq : qa < qb := Nat.lt_of_mul_lt_mul_left (hqa.symm ▸ hqb.symm ▸ hAB)
  have hstep : A + 2 ^ (ν + 1) ≤ B := by
    calc A + 2 ^ (ν + 1) = 2 ^ (ν + 1) * (qa + 1) := by rw [hqa, mul_add, mul_one]
      _ ≤ 2 ^ (ν + 1) * qb := Nat.mul_le_mul_left _ hq
      _ = B := hqb.symm
  have hpow : 0 < 2 ^ ν := Nat.two_pow_pos ν
  have h2pow : 2 ^ (ν + 1) = 2 * 2 ^ ν := pow_succ' 2 ν
  have hA_add : A + 2 ^ ν = 2 ^ ν * (2 * qa + 1) := by
    rw [hqa, pow_succ]
    ring
  refine ⟨A + 2 ^ ν, by omega, by omega, ?_⟩
  rw [hA_add, Nat.padicValNat_def, Nat.multiplicity_mul hpow.ne' (by omega),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by omega), add_zero]

private def shoupIsLastOcc (iStar k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k ≤ iStar ∧ iStar < k + 2 ^ (padicValNat 2 k + 1))

private def shoupLastOcc (iStar j : ℕ) : ℕ :=
  let q := iStar / 2 ^ j
  2 ^ j * (if q % 2 = 1 then q else q - 1)

private theorem shoupIsLastOcc_self {iStar : ℕ} (hi : 1 ≤ iStar) :
    shoupIsLastOcc iStar iStar = true := by
  simp only [shoupIsLastOcc, decide_eq_true_eq]
  exact ⟨hi, le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩

private theorem shoupIsLastOcc_unique {iStar k m : ℕ} (hk : shoupIsLastOcc iStar k = true)
    (hkm : k ≤ m) (hmi : m ≤ iStar) (hv : padicValNat 2 m = padicValNat 2 k) : m = k := by
  simp only [shoupIsLastOcc, decide_eq_true_eq] at hk
  set v := padicValNat 2 k
  obtain ⟨hk_eq, ha_odd⟩ := pow_mul_div_padicValNat_odd hk.1 (rfl : padicValNat 2 k = v)
  obtain ⟨hm_eq, hb_odd⟩ := pow_mul_div_padicValNat_odd (by omega) hv
  set a := k / 2 ^ v
  set b := m / 2 ^ v
  have hle : a ≤ b := Nat.le_of_mul_le_mul_left (hk_eq.symm ▸ hm_eq.symm ▸ hkm) (Nat.two_pow_pos v)
  have hlt : b < a + 2 := Nat.lt_of_mul_lt_mul_left (a := 2 ^ v) <| by
    rw [hm_eq, mul_add, hk_eq, ← pow_succ]
    omega
  rw [← hm_eq, ← hk_eq, show b = a by omega]

private theorem shoupLastOcc_ge {iStar k : ℕ} (hk : 1 ≤ k) (hki : k ≤ iStar) :
    k ≤ shoupLastOcc iStar (padicValNat 2 k) := by
  obtain ⟨hk_eq, hka_odd⟩ := pow_mul_div_padicValNat_odd hk rfl
  have hkq : k / 2 ^ padicValNat 2 k ≤ iStar / 2 ^ padicValNat 2 k := Nat.div_le_div_right hki
  unfold shoupLastOcc
  calc k = 2 ^ padicValNat 2 k * (k / 2 ^ padicValNat 2 k) := hk_eq.symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by split_ifs <;> omega)

private theorem shoupLastOcc_le {iStar j : ℕ} : shoupLastOcc iStar j ≤ iStar := by
  dsimp only [shoupLastOcc]
  split_ifs
  · exact Nat.mul_div_le iStar (2 ^ j)
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le iStar (2 ^ j))

private theorem shoupLastOcc_oddPart {iStar j : ℕ} (hi : 1 ≤ iStar)
    (hj : j ≤ Nat.log 2 iStar) :
    let q := iStar / 2 ^ j
    let oddQ := if q % 2 = 1 then q else q - 1
    0 < 2 ^ j ∧ 1 ≤ oddQ ∧ oddQ % 2 = 1 := by
  have hpow : 0 < 2 ^ j := Nat.two_pow_pos j
  have hq : 1 ≤ iStar / 2 ^ j := Nat.div_pos
    ((Nat.pow_le_pow_right (by decide) hj).trans (Nat.pow_log_le_self 2 (by omega))) hpow
  exact ⟨hpow, by split_ifs <;> omega, by split_ifs <;> omega⟩

@[local grind =]
private theorem padicValNat_two_shoupLastOcc {iStar j : ℕ} (hi : 1 ≤ iStar)
    (hj : j ≤ Nat.log 2 iStar) : padicValNat 2 (shoupLastOcc iStar j) = j := by
  have := two_prime_fact
  obtain ⟨hpow, hodd_pos, hodd_mod⟩ := shoupLastOcc_oddPart hi hj
  dsimp only [shoupLastOcc]
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hpow.ne' (by omega),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by omega), add_zero]

@[local grind =]
private theorem shoupIsLastOcc_shoupLastOcc {iStar j : ℕ} (hi : 1 ≤ iStar)
    (hj : j ≤ Nat.log 2 iStar) : shoupIsLastOcc iStar (shoupLastOcc iStar j) = true := by
  obtain ⟨hpow, hodd_pos, _⟩ := shoupLastOcc_oddPart hi hj
  simp only [shoupIsLastOcc, decide_eq_true_eq, padicValNat_two_shoupLastOcc hi hj]
  refine ⟨Nat.mul_pos hpow hodd_pos, shoupLastOcc_le, ?_⟩
  have hle : iStar / 2 ^ j + 1 ≤
      (if (iStar / 2 ^ j) % 2 = 1 then iStar / 2 ^ j else iStar / 2 ^ j - 1) + 2 := by
    split_ifs <;> omega
  calc iStar < 2 ^ j * (iStar / 2 ^ j + 1) := by
        nlinarith [Nat.div_add_mod iStar (2 ^ j), Nat.mod_lt iStar hpow]
    _ ≤ 2 ^ j * _ := Nat.mul_le_mul_left _ hle
    _ = shoupLastOcc iStar j + 2 ^ (j + 1) := by
        simp only [shoupLastOcc, mul_add, pow_succ]

@[local grind =]
private theorem shoupLastOcc_padicValNat_eq {iStar k : ℕ} (hk : shoupIsLastOcc iStar k = true) :
    shoupLastOcc iStar (padicValNat 2 k) = k := by
  have hk' := (decide_eq_true_eq.mp hk)
  exact shoupIsLastOcc_unique hk (shoupLastOcc_ge hk'.1 hk'.2.1) shoupLastOcc_le
    (padicValNat_two_shoupLastOcc (by omega)
      (Nat.padicValNat_def ▸ (multiplicity_le_nat_log k).trans (Nat.log_mono_right hk'.2.1)))

private theorem shoupLastOcc_gt_between {iStar lo hi i : ℕ}
    (hhi_last : shoupIsLastOcc iStar hi = true)
    (hbetween : ∀ m, lo < m → m < hi → shoupIsLastOcc iStar m = false)
    (h1 : 1 ≤ i) (hlo : lo < i) (hhi : i < hi) :
    hi < shoupLastOcc iStar (padicValNat 2 i) := by
  have hhi_info := decide_eq_true_eq.mp hhi_last
  have lastOcc_ge_hi : ∀ m, 1 ≤ m → lo < m → m < hi →
      hi ≤ shoupLastOcc iStar (padicValNat 2 m) ∧
      padicValNat 2 (shoupLastOcc iStar (padicValNat 2 m)) = padicValNat 2 m := by
    intro m hm1 hmlo hmhi
    have hlog : padicValNat 2 m ≤ Nat.log 2 iStar :=
      Nat.padicValNat_def ▸
        (multiplicity_le_nat_log m).trans (Nat.log_mono_right (hmhi.le.trans hhi_info.2.1))
    have hge := shoupLastOcc_ge hm1 (hmhi.le.trans hhi_info.2.1)
    exact ⟨not_lt.mp fun hlt => by grind, by grind⟩
  obtain ⟨hp_ge, hp_val⟩ := lastOcc_ge_hi i h1 hlo hhi
  refine lt_of_le_of_ne hp_ge fun hpeq => ?_
  have hv_iB : padicValNat 2 i = padicValNat 2 hi := by grind
  obtain ⟨C₀, hC₀1, hC₀2, hC₀v⟩ := shoup_fact1 h1 hhi hv_iB
  let S := (Finset.Ioo i hi).filter fun c => padicValNat 2 i < padicValNat 2 c
  obtain ⟨C, hCm, hCmax⟩ := S.exists_max_image (padicValNat 2)
    ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hC₀1, hC₀2⟩, hC₀v⟩⟩
  have ⟨hClt, hCv⟩ := Finset.mem_filter.mp hCm
  have ⟨hiC, Chi⟩ := Finset.mem_Ioo.mp hClt
  set D := shoupLastOcc iStar (padicValNat 2 C)
  obtain ⟨hD_ge, hD_val⟩ := lastOcc_ge_hi C (by omega) (hlo.trans hiC) Chi
  have hBD : hi < D := lt_of_le_of_ne hD_ge fun h => by grind
  obtain ⟨E, hCE, hED, hEv⟩ := shoup_fact1 (by omega) (Chi.trans hBD) hD_val.symm
  have hBE : hi < E := not_le.mp fun hle => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := hCmax E (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hiC.trans hCE, hlt⟩,
        hCv.trans hEv⟩)
      omega
  obtain ⟨F, hEF, hFD, hFv⟩ := shoup_fact2 (by omega) hED
    (lt_min (hv_iB ▸ hCv.trans hEv) (hv_iB ▸ hD_val ▸ hCv))
  have := shoupIsLastOcc_unique hhi_last (hBE.trans hEF).le (hFD.le.trans shoupLastOcc_le) hFv
  omega

@[fun_prop]
private theorem computableInPolyTime_shoupIsLastOcc {γ : Type} {encIn : γ ↪ List Bool}
    {iStar k : γ → ℕ}
    (hi : ComputableInPolyTime iStar encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => shoupIsLastOcc (iStar a) (k a)) encIn encBool := by
  have _ : ComputableInPolyTime (fun a => decide (iStar a < k a + 2 ^ (padicValNat 2 (k a) + 1)))
      encIn encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hi) (by polytime)
  polytime [shoupIsLastOcc]

/-! ### Mask-count schedule and XOR-masked cascade (`[Shoup2000]`; `[HHRVW2020]` Lemma 5.7) -/

/-- Number `⌊log₂ t⌋ + 1` of `b`-bit XOR masks needed for a `t`-step Shoup cascade. -/
@[expose] def shoupMaskCount (t : ℕ) : ℕ := Nat.log 2 t + 1

/-- Total mask bit length `(⌊log₂ t⌋ + 1) * b` for `t` steps and chaining width `b`. -/
@[expose] def shoupMasksLen (b t : ℕ) : ℕ := shoupMaskCount t * b

@[fun_prop]
theorem computableInPolyTime_shoupMaskCount {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ℕ} (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun a => shoupMaskCount (t a)) encIn encUnary := by
  polytime [shoupMaskCount]

@[fun_prop]
theorem computableInPolyTime_shoupMasksLen {γ : Type} {encIn : γ ↪ List Bool}
    {b t : γ → ℕ} (hb : ComputableInPolyTime b encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun a => shoupMasksLen (b a) (t a)) encIn encUnary := by
  polytime [shoupMasksLen]

/-- `s`-bit message chunk for step `i` (`1 ≤ i ≤ t`) after removing the initial `b`-bit block. -/
@[expose] def shoupChunk (b s i : ℕ) (x : List Bool) : List Bool :=
  BitString.listRow s (i - 1) (x.drop b)

@[simp]
theorem length_shoupChunk (b s i : ℕ) (x : List Bool) :
    (shoupChunk b s i x).length = s :=
  BitString.length_listRow _ _ _

/-- Input to `step` at step `i` (`1 ≤ i ≤ t`): `(state ⊕ M_{ν₂(i)}) ++ chunk_i(x)`. -/
@[expose] def shoupStepInput (b s : ℕ) (masks x : List Bool) (i : ℕ) (state : List Bool) :
    List Bool :=
  BitString.listXor b [state, BitString.listRow b (padicValNat 2 i) masks] ++
    shoupChunk b s i x

@[simp]
theorem length_shoupStepInput (b s : ℕ) (masks x : List Bool) (i : ℕ) (state : List Bool) :
    (shoupStepInput b s masks x i state).length = b + s := by
  simp [shoupStepInput]

@[fun_prop]
theorem computableInPolyTime_shoupStepInput {γ : Type} {encIn : γ ↪ List Bool}
    {b s i : γ → ℕ} {masks x state : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hmasks : ComputableInPolyTime masks encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hstate : ComputableInPolyTime state encIn encBits) :
    ComputableInPolyTime
      (fun a => shoupStepInput (b a) (s a) (masks a) (x a) (i a) (state a))
      encIn encBits := by
  realize_ppt [shoupStepInput, shoupChunk]

/-- Chaining value `h_k` after `k` steps of Shoup's cascade under `step` and `masks`. -/
@[expose] def shoupState (b s : ℕ) (step : List Bool → List Bool) (masks x : List Bool) :
    ℕ → List Bool
  | 0 => BitString.listRow b 0 x
  | k + 1 => step (shoupStepInput b s masks x (k + 1) (shoupState b s step masks x k))

/-- Output of the `t`-step Shoup cascade. -/
@[expose] def shoupCascade (b s t : ℕ) (step : List Bool → List Bool)
    (masks x : List Bool) : List Bool :=
  shoupState b s step masks x t

theorem length_shoupState (b s : ℕ) (step : List Bool → List Bool)
    (hstep : ∀ w, w.length = b + s → (step w).length = b)
    (masks x : List Bool) (k : ℕ) :
    (shoupState b s step masks x k).length = b := by
  cases k with
  | zero => simp [shoupState]
  | succ k => exact hstep _ (length_shoupStepInput _ _ _ _ _ _)

theorem length_shoupCascade (b s t : ℕ) (step : List Bool → List Bool)
    (hstep : ∀ w, w.length = b + s → (step w).length = b)
    (masks x : List Bool) :
    (shoupCascade b s t step masks x).length = b :=
  length_shoupState b s step hstep masks x t

private def shoupIterStep (b s : ℕ) (step : List Bool → List Bool) (masks x : List Bool)
    (acc : ℕ × List Bool) : ℕ × List Bool :=
  let i := acc.1 + 1
  (i, step (shoupStepInput b s masks x i acc.2))

private def shoupAdvance (b s : ℕ) (step : List Bool → List Bool)
    (masks x : List Bool) (lo hi : ℕ) (initH : List Bool) : List Bool :=
  ((shoupIterStep b s step masks x)^[hi - lo] (lo, initH)).2

private theorem fst_iterate_shoupIterStep (b s : ℕ) (step : List Bool → List Bool)
    (masks x : List Bool) (lo : ℕ) (initH : List Bool) (d : ℕ) :
    ((shoupIterStep b s step masks x)^[d] (lo, initH)).1 = lo + d :=
  Function.Semiconj.iterate_right_add_one (g := Prod.fst) (f := shoupIterStep b s step masks x)
    (fun _ => rfl) d (lo, initH)

private theorem shoupAdvance_succ (b s : ℕ) (step : List Bool → List Bool)
    (masks x : List Bool) {lo hi : ℕ} (hlo : lo < hi) (initH : List Bool) :
    shoupAdvance b s step masks x lo hi initH =
      step (shoupStepInput b s masks x hi (shoupAdvance b s step masks x lo (hi - 1) initH)) := by
  dsimp only [shoupAdvance]
  rw [show hi - lo = (hi - 1 - lo) + 1 by omega, Function.iterate_succ_apply']
  dsimp only [shoupIterStep]
  rw [fst_iterate_shoupIterStep, show lo + (hi - 1 - lo) + 1 = hi by omega]

private theorem iterate_shoupIterStep_from (b s : ℕ) (step : List Bool → List Bool)
    (masks x : List Bool) (lo d : ℕ) :
    (shoupIterStep b s step masks x)^[d] (lo, shoupState b s step masks x lo) =
      (lo + d, shoupState b s step masks x (lo + d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private theorem shoupAdvance_shoupState {b s : ℕ} (step : List Bool → List Bool)
    (masks x : List Bool) {lo hi : ℕ} (hlo : lo ≤ hi) :
    shoupAdvance b s step masks x lo hi (shoupState b s step masks x lo) =
      shoupState b s step masks x hi := by
  dsimp only [shoupAdvance]
  rw [iterate_shoupIterStep_from, Nat.add_sub_of_le hlo]

private theorem shoupAdvance_congr {b s : ℕ} (step : List Bool → List Bool)
    (m₁ m₂ x : List Bool) {lo hi : ℕ} (_hlo : lo ≤ hi) (initH : List Bool)
    (hagree : ∀ i, lo < i → i ≤ hi →
      BitString.listRow b (padicValNat 2 i) m₁ = BitString.listRow b (padicValNat 2 i) m₂) :
    shoupAdvance b s step m₁ x lo hi initH = shoupAdvance b s step m₂ x lo hi initH := by
  suffices h : ∀ d ≤ hi - lo,
      (shoupIterStep b s step m₁ x)^[d] (lo, initH) =
        (shoupIterStep b s step m₂ x)^[d] (lo, initH) from
    congrArg Prod.snd (h (hi - lo) le_rfl)
  intro d hd
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hd)]
    dsimp only [shoupIterStep, shoupStepInput]
    rw [fst_iterate_shoupIterStep, hagree _ (by omega) (by omega)]

@[fun_prop]
private theorem computableInPolyTime_shoupAdvance {γ : Type} {encIn : γ ↪ List Bool}
    {b s : γ → ℕ} {step : γ → List Bool → List Bool}
    {masks x : γ → List Bool} {lo hi : γ → ℕ} {initH : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hstep : ComputableInPolyTime (fun p : γ × List Bool => step p.1 p.2)
      (encProd encIn encBits) encBits)
    (hstep_len : ∀ a w, w.length = b a + s a → (step a w).length = b a)
    (hmasks : ComputableInPolyTime masks encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits)
    (hlo : ComputableInPolyTime lo encIn encUnary)
    (hhi : ComputableInPolyTime hi encIn encUnary)
    (hinit : ComputableInPolyTime initH encIn encBits)
    (hinit_len : ∀ a, (initH a).length = b a) :
    ComputableInPolyTime
      (fun a => shoupAdvance (b a) (s a) (step a) (masks a) (x a) (lo a) (hi a) (initH a))
      encIn encBits := by
  obtain ⟨heff, _⟩ := ComputableInPolyTime.iterateWith_spec
    (encPar := encProd encIn (encProd encUnary (encProd encUnary (encProd encBits encBits))))
    (encState := encProd encUnary encBits)
    (par := fun a => (a, b a, s a, masks a, x a)) (count := fun a => hi a - lo a)
    (init := fun a => (lo a, initH a))
    (step := fun p acc => shoupIterStep p.2.1 p.2.2.1 (step p.1) p.2.2.2.1 p.2.2.2.2 acc)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt [shoupIterStep])
    (fun a i acc => acc.1 = lo a + i ∧ acc.2.length = b a)
    (fun a => ⟨(Nat.add_zero _).symm, hinit_len a⟩)
    (fun a i acc _ ⟨hacc1, _⟩ => by
      dsimp only [shoupIterStep]
      exact ⟨by omega, hstep_len a _ (length_shoupStepInput _ _ _ _ _ _)⟩)
    (size := fun a => 2 * (lo a + hi a + b a) + 4)
    (ComputableInPolyTime.polyBounded (by realize_ppt))
    (fun a i acc hi_lt ⟨hacc1, hacc2⟩ => by enc_len [hacc2])
  exact (ComputableInPolyTime.snd encUnary encBits).comp heff

@[fun_prop]
theorem computableInPolyTime_shoupState {γ : Type} {encIn : γ ↪ List Bool}
    {b s t : γ → ℕ} {step : γ → List Bool → List Bool} {masks x : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hstep : ComputableInPolyTime (fun p : γ × List Bool => step p.1 p.2)
      (encProd encIn encBits) encBits)
    (hstep_len : ∀ a w, w.length = b a + s a → (step a w).length = b a)
    (hmasks : ComputableInPolyTime masks encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => shoupState (b a) (s a) (step a) (masks a) (x a) (t a))
      encIn encBits := by
  have heq (a : γ) :
      shoupState (b a) (s a) (step a) (masks a) (x a) (t a) =
        shoupAdvance (b a) (s a) (step a) (masks a) (x a) 0 (t a)
          (BitString.listRow (b a) 0 (x a)) :=
    (shoupAdvance_shoupState (step a) (masks a) (x a) (Nat.zero_le (t a))).symm
  simpa only [heq] using computableInPolyTime_shoupAdvance hb hs hstep hstep_len hmasks hx
    (.const 0) ht (ComputableInPolyTime.bitsRowWithInput hb (.const 0) hx)
    (fun _ => BitString.length_listRow _ _ _)

@[fun_prop]
theorem computableInPolyTime_shoupCascade {γ : Type} {encIn : γ ↪ List Bool}
    {b s t : γ → ℕ} {step : γ → List Bool → List Bool} {masks x : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hstep : ComputableInPolyTime (fun p : γ × List Bool => step p.1 p.2)
      (encProd encIn encBits) encBits)
    (hstep_len : ∀ a w, w.length = b a + s a → (step a w).length = b a)
    (hmasks : ComputableInPolyTime masks encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => shoupCascade (b a) (s a) (t a) (step a) (masks a) (x a))
      encIn encBits :=
  computableInPolyTime_shoupState hb hs ht hstep hstep_len hmasks hx

/-- Deterministic step-collision extraction from any equal-length collision on `shoupCascade`. -/
theorem exists_shoupCascade_step_collision {b s t L : ℕ}
    (hs_pos : 1 ≤ s) (hb_le : b ≤ L) (hL_le : L ≤ b + t * s)
    (step : List Bool → List Bool)
    (hstep : ∀ w, w.length = b + s → (step w).length = b)
    (masks x₀ x₁ : List Bool)
    (hx₀ : x₀.length = L) (hx₁ : x₁.length = L) (hne : x₀ ≠ x₁)
    (hcoll : shoupCascade b s t step masks x₀ = shoupCascade b s t step masks x₁) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧
      shoupStepInput b s masks x₀ i (shoupState b s step masks x₀ (i - 1)) ≠
        shoupStepInput b s masks x₁ i (shoupState b s step masks x₁ (i - 1)) ∧
      step (shoupStepInput b s masks x₀ i (shoupState b s step masks x₀ (i - 1))) =
        step (shoupStepInput b s masks x₁ i (shoupState b s step masks x₁ (i - 1))) := by
  by_contra hno
  push Not at hno
  have hback : ∀ d ≤ t,
      shoupState b s step masks x₀ (t - d) = shoupState b s step masks x₁ (t - d) ∧
      ∀ i, t - d < i → i ≤ t → shoupChunk b s i x₀ = shoupChunk b s i x₁ := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨hcoll, fun _ _ _ => by omega⟩
    | succ d ih =>
      intro hd
      set k := t - (d + 1)
      obtain ⟨hnext, hchunks⟩ := ih (Nat.le_of_succ_le hd)
      rw [show t - d = k + 1 by omega] at hnext hchunks
      obtain ⟨hxor, hchunk⟩ := List.append_inj
        (not_ne_iff.mp fun hne_in => hno (k + 1) (by omega) (by omega) hne_in hnext)
        (by simp only [BitString.length_listXor])
      exact ⟨(BitString.listXor_pair_left_inj (length_shoupState b s step hstep masks x₀ k)
          (length_shoupState b s step hstep masks x₁ k) _).mp hxor,
        fun i hi1 hi2 => (eq_or_lt_of_le (Nat.succ_le_of_lt hi1)).elim (· ▸ hchunk)
          (hchunks i · hi2)⟩
  obtain ⟨h0, hchunks⟩ := hback t le_rfl
  rw [Nat.sub_self] at h0 hchunks
  have listRow_zero_take (x : List Bool) (hx : x.length = L) :
      BitString.listRow b 0 x = x.take b := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList_eq_take,
      List.take_append_of_le_length (by omega)]
  have htake : x₀.take b = x₁.take b :=
    (listRow_zero_take x₀ hx₀).symm.trans (h0.trans (listRow_zero_take x₁ hx₁))
  have hdrop : x₀.drop b = x₁.drop b := List.ext_getElem (by simp [hx₀, hx₁]) fun j hj₀ hj₁ => by
    have hr_lt : j % s < s := Nat.mod_lt j hs_pos
    have hq_lt : j / s < t := Nat.div_lt_of_lt_mul (by
      have : j < L - b := by simpa [hx₀] using hj₀
      rw [mul_comm]
      omega)
    simpa only [shoupChunk, Nat.add_sub_cancel, BitString.getD_listRow hr_lt,
      Nat.div_add_mod' j s, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj₀, List.getElem?_eq_getElem hj₁, Option.getD_some] using
      congrArg (fun l => l.getD (j % s) false) (hchunks (j / s + 1) (Nat.succ_pos _) hq_lt)
  exact hne (by rw [← List.take_append_drop b x₀, htake, hdrop, List.take_append_drop])

/-! ### Shoup XOR-mask reconstruction (`[Shoup2000]`; `[HHRVW2020]` Lemma 5.7, p. 30) -/

private structure ShoupPackAcc where
  rem : ℕ
  activeOwner : ℕ
  activeS : List Bool
  masks : List Bool

private enc_structure encShoupPackAcc : ShoupPackAcc where
  rem : encUnary,
  activeOwner : encUnary,
  activeS : encBits,
  masks : encBits

private def shoupSegStart (b s : ℕ) (step : List Bool → List Bool) (x T0 : List Bool)
    (lo : ℕ) : List Bool :=
  if decide (lo = 0) then BitString.listRow b 0 x
  else step (BitString.listRow b (padicValNat 2 lo) T0 ++ shoupChunk b s lo x)

private def shoupPackStep (b s t iStar : ℕ) (step : List Bool → List Bool) (x T : List Bool)
    (acc : ShoupPackAcc) : ShoupPackAcc :=
  let k := acc.rem - 1
  if decide (k = 0) || shoupIsLastOcc iStar k then
    let hEnd := shoupAdvance b s step acc.masks x k (acc.activeOwner - 1)
      (shoupSegStart b s step x T k)
    let newMask := BitString.listXor b [hEnd, acc.activeS]
    let newMasks := BitString.replaceRow b (shoupMaskCount t)
      (padicValNat 2 acc.activeOwner) newMask acc.masks
    let nextS := BitString.listRow b (padicValNat 2 k) T
    ⟨k, k, nextS, newMasks⟩
  else
    ⟨k, acc.activeOwner, acc.activeS, acc.masks⟩

/-- Shoup's XOR-mask reconstruction algorithm (`[Shoup2000]`; `[HHRVW2020]` Lemma 5.7, p. 30):
given base step `step`, target message `x`, planted collision step `iStar` (`1 ≤ iStar ≤ t`),
and uniform random block vector `T` of length `shoupMasksLen b t`, builds the
`shoupMasksLen b t`-bit mask list `M` satisfying both planted-input equality at `iStar` and exact
uniformity. -/
def shoupPackMasks (b s t iStar : ℕ) (step : List Bool → List Bool)
    (x T : List Bool) : List Bool :=
  let T0 := BitString.listRow (shoupMasksLen b t) 0 T
  ((shoupPackStep b s t iStar step x T0)^[iStar]
    ⟨iStar, iStar, BitString.listRow b (padicValNat 2 iStar) T0, T0⟩).masks

theorem length_shoupPackMasks (b s t iStar : ℕ) (step : List Bool → List Bool)
    (x T : List Bool) :
    (shoupPackMasks b s t iStar step x T).length = shoupMasksLen b t := by
  suffices ∀ m (acc : ShoupPackAcc), acc.masks.length = shoupMasksLen b t →
      ((shoupPackStep b s t iStar step x
        (BitString.listRow (shoupMasksLen b t) 0 T))^[m] acc).masks.length =
        shoupMasksLen b t from
    this iStar _ (BitString.length_listRow _ _ _)
  intro m
  induction m with
  | zero => exact fun _ h => h
  | succ m ih =>
    intro acc h
    rw [Function.iterate_succ_apply]
    apply ih
    dsimp only [shoupPackStep]
    split <;> simp [BitString.length_replaceRow, shoupMasksLen, h]

private theorem padicValNat_two_lt_maskCount {a t : ℕ} (h : a ≤ t) :
    padicValNat 2 a < shoupMaskCount t :=
  Nat.lt_succ_of_le <|
    Nat.padicValNat_def ▸ (multiplicity_le_nat_log a).trans (Nat.log_mono_right h)

local grind_pattern padicValNat_two_lt_maskCount => padicValNat 2 a, shoupMaskCount t

private def ShoupSeg (iStar lo p bound : ℕ) : Prop :=
  bound ≤ lo ∧ lo < p ∧ p ≤ iStar ∧
  (lo = 0 ∨ shoupIsLastOcc iStar lo = true) ∧
  shoupIsLastOcc iStar p = true ∧
  ∀ m, lo < m → m < p → shoupIsLastOcc iStar m = false

private theorem shoupAdvance_replaceRow_congr {b s t iStar own lo p : ℕ}
    (step : List Bool → List Bool) (masks newMask x initH : List Bool)
    (hlen : newMask.length = b) (hit : iStar ≤ t) (hp_le : p ≤ iStar) (hlo : lo < p)
    (hown_le : own ≤ p) (hown_last : shoupIsLastOcc iStar own = true)
    (hp_last : shoupIsLastOcc iStar p = true)
    (hbtw : ∀ m, lo < m → m < p → shoupIsLastOcc iStar m = false) :
    shoupAdvance b s step
        (BitString.replaceRow b (shoupMaskCount t) (padicValNat 2 own) newMask masks) x
        lo (p - 1) initH =
      shoupAdvance b s step masks x lo (p - 1) initH := by
  refine shoupAdvance_congr step _ masks x (by omega) initH fun i hi1 hi2 => ?_
  have hj_lt : padicValNat 2 i < shoupMaskCount t := by grind
  rw [BitString.listRow_replaceRow hlen masks hj_lt]
  have hgt : p < shoupLastOcc iStar (padicValNat 2 i) :=
    shoupLastOcc_gt_between hp_last hbtw (by omega) hi1 (by omega)
  have hne : padicValNat 2 i ≠ padicValNat 2 own := by grind
  simp only [hne, ↓reduceIte]

private def shoupPackInv (b s t iStar : ℕ) (step : List Bool → List Bool) (x T0 : List Bool)
    (m : ℕ) (st : ShoupPackAcc) : Prop :=
  st.rem = iStar - m ∧
  (∀ j, Nat.log 2 iStar < j → j < shoupMaskCount t →
    BitString.listRow b j st.masks = BitString.listRow b j T0) ∧
  (if m < iStar then
    st.rem ≤ st.activeOwner ∧ st.activeOwner ≤ iStar ∧
    shoupIsLastOcc iStar st.activeOwner = true ∧
    (∀ i', st.rem ≤ i' → i' < st.activeOwner → shoupIsLastOcc iStar i' = false) ∧
    st.activeS = BitString.listRow b (padicValNat 2 st.activeOwner) T0
  else st.activeOwner = 0) ∧
  (∀ lo p, ShoupSeg iStar lo p (if m < iStar then st.activeOwner else 0) →
    BitString.listRow b (padicValNat 2 p) st.masks =
      BitString.listXor b
        [shoupAdvance b s step st.masks x lo (p - 1) (shoupSegStart b s step x T0 lo),
         BitString.listRow b (padicValNat 2 p) T0])

private theorem shoupPackStep_preserves_inv {b s t iStar : ℕ} (step : List Bool → List Bool)
    (hit : iStar ≤ t) (x T0 : List Bool) {m : ℕ} (hm : m < iStar) {st : ShoupPackAcc}
    (hinv : shoupPackInv b s t iStar step x T0 m st) :
    shoupPackInv b s t iStar step x T0 (m + 1) (shoupPackStep b s t iStar step x T0 st) := by
  obtain ⟨hrem, hhi_j, hbranch, hsegs⟩ := hinv
  simp only [hm, ↓reduceIte] at hbranch hsegs
  obtain ⟨h_lt_own, h_own_le, h_own_last, h_no_btw, hs_eq⟩ := hbranch
  set k := st.rem - 1 with hk_eq
  dsimp only [shoupPackStep]
  by_cases htrig : (decide (k = 0) || shoupIsLastOcc iStar k) = true
  · simp only [← hk_eq, htrig, ↓reduceIte, hs_eq]
    have hown_log : padicValNat 2 st.activeOwner ≤ Nat.log 2 iStar :=
      Nat.lt_succ_iff.mp (padicValNat_two_lt_maskCount h_own_le)
    have hown_lt : padicValNat 2 st.activeOwner < shoupMaskCount t := by grind
    set newMask := BitString.listXor b
      [shoupAdvance b s step st.masks x k (st.activeOwner - 1) (shoupSegStart b s step x T0 k),
       BitString.listRow b (padicValNat 2 st.activeOwner) T0]
    set newMasks := BitString.replaceRow b (shoupMaskCount t)
      (padicValNat 2 st.activeOwner) newMask st.masks
    have hmlen : newMask.length = b := BitString.length_listXor _ _
    have hrow_ne {j : ℕ} (hne : j ≠ padicValNat 2 st.activeOwner) (hj : j < shoupMaskCount t) :
        BitString.listRow b j newMasks = BitString.listRow b j st.masks := by
      simp only [newMasks, BitString.listRow_replaceRow hmlen st.masks hj, hne, ↓reduceIte]
    refine ⟨?_, fun j hj1 hj2 => by rw [hrow_ne (by omega) hj2, hhi_j j hj1 hj2],
      by split_ifs <;> grind, fun lo p hseg => ?_⟩
    · dsimp only
      omega
    rw [show (if m + 1 < iStar then k else 0) = k by split_ifs <;> omega] at hseg
    rcases hseg with ⟨h_k_lo, h_lo_p, h_p_le, h_lo_cond, h_p_last, h_btw⟩
    rcases eq_or_lt_of_le h_k_lo with rfl | hlo_gt
    · obtain rfl : p = st.activeOwner := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> grind
      simp only [newMasks, BitString.listRow_replaceRow hmlen st.masks hown_lt, ↓reduceIte]
      rw [shoupAdvance_replaceRow_congr step st.masks newMask x _ hmlen hit h_own_le
        h_lo_p le_rfl h_own_last h_own_last h_btw]
    · have hown_lo : st.activeOwner ≤ lo := by
        by_contra hlt
        rcases h_lo_cond with rfl | hl <;> grind
      have hp_ne : padicValNat 2 p ≠ padicValNat 2 st.activeOwner := fun heq => by
        have := shoupLastOcc_padicValNat_eq h_p_last
        grind
      rw [hrow_ne hp_ne (padicValNat_two_lt_maskCount (h_p_le.trans hit)),
        hsegs lo p ⟨hown_lo, h_lo_p, h_p_le, h_lo_cond, h_p_last, h_btw⟩,
        shoupAdvance_replaceRow_congr step st.masks newMask x _ hmlen hit h_p_le h_lo_p
          (hown_lo.trans h_lo_p.le) h_own_last h_p_last h_btw]
  · simp only [← hk_eq, Bool.eq_false_iff.mpr htrig, Bool.false_eq_true, ↓reduceIte]
    have hm1 : m + 1 < iStar := by grind
    refine ⟨?_, hhi_j, ?_,
      fun lo p hseg => hsegs lo p (by simpa only [hm1, ↓reduceIte] using hseg)⟩
    · dsimp only
      omega
    · simp only [hm1, ↓reduceIte]
      grind

private theorem shoupPack_prevBreak {iStar k : ℕ} (hk : 0 < k) :
    ∃ lo < k, (lo = 0 ∨ shoupIsLastOcc iStar lo = true) ∧
      ∀ m, lo < m → m < k → shoupIsLastOcc iStar m = false := by
  let S := (Finset.range k).filter fun m => decide (m = 0 ∨ shoupIsLastOcc iStar m = true)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simp⟩⟩
  have hmem := Finset.max'_mem S hS
  rw [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hmem
  refine ⟨S.max' hS, hmem.1, hmem.2, fun m h1 h2 => by_contra fun hf => ?_⟩
  have := Finset.le_max' S m (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr h2, decide_eq_true_eq.mpr (Or.inr (Bool.eq_true_of_not_eq_false hf))⟩)
  omega

private theorem shoupPack_breakUniq {iStar lo₁ lo₂ u v : ℕ} (h1u : lo₁ < u) (h2v : lo₂ ≤ v)
    (huv : u = v + 1) (h1c : lo₁ = 0 ∨ shoupIsLastOcc iStar lo₁ = true)
    (h2c : lo₂ = 0 ∨ shoupIsLastOcc iStar lo₂ = true)
    (h1b : ∀ m, lo₁ < m → m < u → shoupIsLastOcc iStar m = false)
    (h2b : ∀ m, lo₂ < m → m ≤ v → shoupIsLastOcc iStar m = false) : lo₂ = lo₁ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h1c.elim (by omega) fun hl => Bool.noConfusion (hl.symm.trans (h2b lo₁ hlt (by omega)))
  · exact h2c.elim (by omega) fun hl => Bool.noConfusion (hl.symm.trans (h1b lo₂ hgt (by omega)))

private theorem shoupState_eq_shoupAdvance {b s iStar : ℕ} (step : List Bool → List Bool)
    (masks x T0 : List Bool)
    (hsegs : ∀ lo p, ShoupSeg iStar lo p 0 →
      BitString.listRow b (padicValNat 2 p) masks =
        BitString.listXor b
          [shoupAdvance b s step masks x lo (p - 1) (shoupSegStart b s step x T0 lo),
           BitString.listRow b (padicValNat 2 p) T0]) :
    ∀ k ≤ iStar, ∃ lo ≤ k, (lo = 0 ∨ shoupIsLastOcc iStar lo = true) ∧
      (∀ m, lo < m → m ≤ k → shoupIsLastOcc iStar m = false) ∧
      shoupState b s step masks x k =
        shoupAdvance b s step masks x lo k (shoupSegStart b s step x T0 lo) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, le_rfl, Or.inl rfl, fun _ h1 h2 => by omega, by
      simp only [shoupState, shoupAdvance, shoupSegStart, Nat.sub_self, Function.iterate_zero,
        id_eq, decide_true, ↓reduceIte]⟩
  | succ k ih =>
    intro hk_le
    obtain ⟨lo, hlo_lt, hlo_c, hbtw⟩ := shoupPack_prevBreak (iStar := iStar) (Nat.succ_pos k)
    obtain ⟨lo', hlo'_le, hlo'_c, hbtw', hst'⟩ := ih (Nat.le_of_succ_le hk_le)
    have hlo_eq : lo' = lo := shoupPack_breakUniq hlo_lt hlo'_le rfl hlo_c hlo'_c hbtw hbtw'
    rw [hlo_eq] at hbtw' hst'
    by_cases hlast : shoupIsLastOcc iStar (k + 1) = true
    · refine ⟨k + 1, le_rfl, Or.inr hlast, fun _ h1 h2 => by omega, ?_⟩
      have hrow := hsegs lo (k + 1) ⟨Nat.zero_le _, hlo_lt, hk_le, hlo_c, hlast, hbtw⟩
      dsimp only [shoupState, shoupStepInput, shoupAdvance, shoupSegStart]
      rw [Nat.sub_self, Function.iterate_zero, id_eq]
      simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hst', hrow, Nat.add_sub_cancel,
        BitString.listXor_pair_self_left_of_length _ (BitString.length_listRow _ _ _)]
    · have hf : shoupIsLastOcc iStar (k + 1) = false := Bool.eq_false_of_not_eq_true hlast
      refine ⟨lo, hlo_lt.le, hlo_c, fun m h1 h2 =>
        (eq_or_lt_of_le h2).elim (· ▸ hf) (fun h => hbtw' m h1 (by omega)), ?_⟩
      rw [shoupAdvance_succ b s step masks x hlo_lt, Nat.succ_sub_one, ← hst']
      rfl

private theorem shoupPackMasks_spec (b s t iStar : ℕ) (step : List Bool → List Bool)
    (hstep : ∀ w, w.length = b + s → (step w).length = b)
    (hi_pos : 1 ≤ iStar) (hit : iStar ≤ t) (x T : List Bool) :
    let masks := shoupPackMasks b s t iStar step x T
    (∀ j, Nat.log 2 iStar < j → j < shoupMaskCount t →
      BitString.listRow b j masks = BitString.listRow b j T) ∧
    (∀ j ≤ Nat.log 2 iStar,
      let p := shoupLastOcc iStar j
      shoupState b s step masks x (p - 1) =
        BitString.listXor b [BitString.listRow b j masks, BitString.listRow b j T]) := by
  let T0 := BitString.listRow (shoupMasksLen b t) 0 T
  have hinv : ∀ m ≤ iStar, shoupPackInv b s t iStar step x T0 m
      ((shoupPackStep b s t iStar step x T0)^[m]
        ⟨iStar, iStar, BitString.listRow b (padicValNat 2 iStar) T0, T0⟩) := fun m => by
    induction m with
    | zero =>
      intro _
      have h0 : 0 < iStar := hi_pos
      refine ⟨by simp, fun _ _ _ => rfl, ?_, fun _ _ hseg => ?_⟩
      · simp only [Function.iterate_zero, id_eq, h0, ↓reduceIte, le_refl,
          shoupIsLastOcc_self hi_pos, true_and, and_true]
        intro _ h1 h2
        omega
      · simp only [Function.iterate_zero, id_eq, h0, ↓reduceIte] at hseg
        rcases hseg with ⟨h1, h2, h3, _⟩
        omega
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply']
      exact shoupPackStep_preserves_inv step hit x T0 hm (ih (Nat.le_of_succ_le hm))
  obtain ⟨_, hhi, _, hsegs⟩ := hinv iStar le_rfl
  simp only [lt_irrefl, ↓reduceIte] at hsegs
  let masks := shoupPackMasks b s t iStar step x T
  have hmasks : ((shoupPackStep b s t iStar step x T0)^[iStar]
      ⟨iStar, iStar, BitString.listRow b (padicValNat 2 iStar) T0, T0⟩).masks = masks := rfl
  rw [hmasks] at hhi hsegs
  have hT0 (j : ℕ) (hj : j < shoupMaskCount t) :
      BitString.listRow b j T0 = BitString.listRow b j T :=
    List.ext_getElem (by simp) fun col hc _ => by
      rw [BitString.length_listRow] at hc
      rw [BitString.getElem_listRow hc, BitString.getElem_listRow hc,
        BitString.getD_listRow_zero (shoupMasksLen b t) T (j * b + col)
          ((Nat.add_lt_add_left hc _).trans_le
            ((Nat.succ_mul j b).symm ▸ Nat.mul_le_mul_right b hj))]
  refine ⟨fun j h1 h2 => (hhi j h1 h2).trans (hT0 j h2), fun j hj => ?_⟩
  set p := shoupLastOcc iStar j
  have hp_last : shoupIsLastOcc iStar p = true := shoupIsLastOcc_shoupLastOcc hi_pos hj
  have hp_info := decide_eq_true_eq.mp hp_last
  obtain ⟨lo, hlo_lt, hlo_c, hbtw⟩ := shoupPack_prevBreak (iStar := iStar) hp_info.1
  obtain ⟨lo', hlo'_le, hlo'_c, hbtw', hst'⟩ := shoupState_eq_shoupAdvance step masks x T0 hsegs
    (p - 1) (by omega)
  rw [shoupPack_breakUniq hlo_lt hlo'_le (by omega) hlo_c hlo'_c hbtw hbtw'] at hst'
  have hrow := hsegs lo p ⟨Nat.zero_le _, hlo_lt, hp_info.2.1, hlo_c, hp_last, hbtw⟩
  rw [padicValNat_two_shoupLastOcc hi_pos hj,
    hT0 j (Nat.lt_succ_of_le (hj.trans (Nat.log_mono_right hit)))] at hrow
  have hlen_st : (shoupAdvance b s step masks x lo (p - 1)
      (shoupSegStart b s step x T0 lo)).length = b :=
    hst' ▸ length_shoupState b s step hstep masks x (p - 1)
  change shoupState b s step masks x (p - 1) =
    BitString.listXor b [BitString.listRow b j masks, BitString.listRow b j T]
  rw [hst', hrow, BitString.listXor_pair_comm b (BitString.listXor b _),
    BitString.listXor_pair_comm b (shoupAdvance _ _ _ _ _ _ _ _),
    BitString.listXor_pair_self_left_of_length _ hlen_st]

theorem shoupStepInput_shoupPackMasks {b s t iStar : ℕ}
    (step : List Bool → List Bool) (hstep : ∀ w, w.length = b + s → (step w).length = b)
    (hi_pos : 1 ≤ iStar) (hit : iStar ≤ t) (x T : List Bool) :
    let masks := shoupPackMasks b s t iStar step x T
    shoupStepInput b s masks x iStar (shoupState b s step masks x (iStar - 1)) =
      BitString.listRow b (padicValNat 2 iStar) T ++ shoupChunk b s iStar x := by
  intro masks
  have hp := (shoupPackMasks_spec b s t iStar step hstep hi_pos hit x T).2
    (padicValNat 2 iStar) (Nat.lt_succ_iff.mp (padicValNat_two_lt_maskCount le_rfl))
  rw [shoupLastOcc_padicValNat_eq (shoupIsLastOcc_self hi_pos)] at hp
  dsimp only [shoupStepInput]
  rw [hp, BitString.listXor_pair_comm b (BitString.listXor b _),
    BitString.listXor_pair_self_left_of_length _ (BitString.length_listRow _ _ _)]

private def shoupUnpackMasks (b s t iStar : ℕ) (step : List Bool → List Bool)
    (x masks : List Bool) : List Bool :=
  (List.range (shoupMaskCount t)).flatMap fun j =>
    if decide (j ≤ Nat.log 2 iStar) then
      let p := shoupLastOcc iStar j
      BitString.listXor b
        [shoupState b s step masks x (p - 1), BitString.listRow b j masks]
    else
      BitString.listRow b j masks

private theorem length_shoupUnpackMasks (b s t iStar : ℕ) (step : List Bool → List Bool)
    (x masks : List Bool) :
    (shoupUnpackMasks b s t iStar step x masks).length = shoupMasksLen b t := by
  unfold shoupUnpackMasks shoupMasksLen
  rw [List.length_flatMap]
  have hsum : (List.range (shoupMaskCount t)).map (fun j =>
      (if decide (j ≤ Nat.log 2 iStar) then
        BitString.listXor b
          [shoupState b s step masks x (shoupLastOcc iStar j - 1), BitString.listRow b j masks]
      else BitString.listRow b j masks).length) = List.replicate (shoupMaskCount t) b :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      split_ifs <;> simp
  rw [hsum, List.sum_replicate, smul_eq_mul]

private theorem shoupUnpack_shoupPack {b s t iStar : ℕ}
    (step : List Bool → List Bool) (hstep : ∀ w, w.length = b + s → (step w).length = b)
    (hi_pos : 1 ≤ iStar) (hit : iStar ≤ t) (x T : List Bool)
    (hT : T.length = shoupMasksLen b t) :
    shoupUnpackMasks b s t iStar step x (shoupPackMasks b s t iStar step x T) = T := by
  obtain ⟨hhi_m, hlo_m⟩ := shoupPackMasks_spec b s t iStar step hstep hi_pos hit x T
  set masks := shoupPackMasks b s t iStar step x T
  rw [← BitString.flatten_listRows_of_length (length_shoupUnpackMasks b s t iStar step x masks),
    ← BitString.flatten_listRows_of_length hT]
  refine congrArg List.flatten <| List.ext_getElem (by simp) fun j hj _ => ?_
  have hj' : j < shoupMaskCount t := by simpa using hj
  simp only [BitString.listRows_eq_ofFn, List.getElem_ofFn, ← BitString.listRow_eq_ofFn]
  have hrow := BitString.listRow_flatMap_append (width := b)
    (fun k => if decide (k ≤ Nat.log 2 iStar) then
      BitString.listXor b
        [shoupState b s step masks x (shoupLastOcc iStar k - 1), BitString.listRow b k masks]
    else BitString.listRow b k masks)
    (List.range (shoupMaskCount t)) (fun k _ => by split_ifs <;> simp) [] j (by simpa using hj')
  simp only [List.append_nil, List.getElem_range] at hrow
  change BitString.listRow b j (shoupUnpackMasks b s t iStar step x masks) = _ at hrow
  rw [hrow]
  split_ifs with hle
  · rw [hlo_m j (of_decide_eq_true hle), BitString.listXor_pair_comm b (BitString.listXor b _),
      BitString.listXor_pair_self_left_of_length _ (BitString.length_listRow _ _ _)]
  · exact hhi_m j (Nat.lt_of_not_ge (fun h => hle (decide_eq_true h))) hj'

/-- Shoup's mask-reconstruction map preserves `BitString.uniformList (shoupMasksLen b t)`
whenever `1 ≤ iStar ≤ t`. -/
theorem uniformList_map_shoupPackMasks (b s t iStar : ℕ) (step : List Bool → List Bool)
    (hstep : ∀ w, w.length = b + s → (step w).length = b)
    (hi_pos : 1 ≤ iStar) (hit : iStar ≤ t) (x : List Bool) :
    (BitString.uniformList (shoupMasksLen b t)).map (shoupPackMasks b s t iStar step x) =
      BitString.uniformList (shoupMasksLen b t) := by
  let fFin : BitString (shoupMasksLen b t) → BitString (shoupMasksLen b t) :=
    fun T => BitString.ofList (shoupMasksLen b t) (shoupPackMasks b s t iStar step x (List.ofFn T))
  rw [BitString.uniformList]
  relabel_uniform fFin with T
  · intro T₁ T₂ heq
    have hf := congrArg (shoupUnpackMasks b s t iStar step x ∘ List.ofFn) heq
    simp only [Function.comp_apply, fFin,
      BitString.ofFn_ofList (length_shoupPackMasks _ _ _ _ _ _ _),
      shoupUnpack_shoupPack step hstep hi_pos hit x _ List.length_ofFn] at hf
    exact List.ofFn_injective hf
  · exact (BitString.ofFn_ofList (length_shoupPackMasks _ _ _ _ _ _ _)).symm

@[fun_prop]
theorem computableInPolyTime_shoupPackMasks {γ : Type} {encIn : γ ↪ List Bool}
    {b s t iStar : γ → ℕ} {step : γ → List Bool → List Bool} {x T : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hi : ComputableInPolyTime iStar encIn encUnary)
    (hstep : ComputableInPolyTime (fun p : γ × List Bool => step p.1 p.2)
      (encProd encIn encBits) encBits)
    (hstep_len : ∀ a w, w.length = b a + s a → (step a w).length = b a)
    (hx : ComputableInPolyTime x encIn encBits)
    (hT : ComputableInPolyTime T encIn encBits) :
    ComputableInPolyTime
      (fun a => shoupPackMasks (b a) (s a) (t a) (iStar a) (step a) (x a) (T a))
      encIn encBits := by
  let T0 (a : γ) := BitString.listRow (shoupMasksLen (b a) (t a)) 0 (T a)
  let encPar := encProd encIn (encProd encUnary (encProd encBits encBits))
  let encQ := encProd encPar encShoupPackAcc
  have hadv := computableInPolyTime_shoupAdvance (encIn := encQ)
    (b := fun q => b q.1.1) (s := fun q => s q.1.1) (step := fun q => step q.1.1)
    (masks := fun q => q.2.masks) (x := fun ((_, _, x₀, _), _) => x₀)
    (lo := fun q => q.2.rem - 1) (hi := fun q => q.2.activeOwner - 1)
    (initH := fun ((a, _, x₀, T₀), acc) => shoupSegStart (b a) (s a) (step a) x₀ T₀ (acc.rem - 1))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun q w hw => hstep_len q.1.1 w hw)
    (by fun_prop) (by realize_ppt) (by fun_prop) (by fun_prop)
    (by realize_ppt [shoupSegStart, shoupChunk]) fun
      | ((a, _, x₀, T₀), acc) => by
        dsimp only [shoupSegStart]
        split_ifs
        · exact BitString.length_listRow _ _ _
        · exact hstep_len _ _ (by simp only [shoupChunk, List.length_append,
            BitString.length_listRow])
  let iterF : (γ × ℕ × List Bool × List Bool) → ShoupPackAcc → ShoupPackAcc
    | (a, iS, x₀, T₀), acc => shoupPackStep (b a) (s a) (t a) iS (step a) x₀ T₀ acc
  have hiter_step : ComputableInPolyTime
      (fun q : (γ × ℕ × List Bool × List Bool) × ShoupPackAcc => iterF q.1 q.2)
      encQ encShoupPackAcc := by
    dsimp only [iterF, shoupPackStep]
    realize_ppt
  have hT0 : ComputableInPolyTime T0 encIn encBits := by polytime [T0]
  obtain ⟨heff, _⟩ := ComputableInPolyTime.iterateWith_spec
    (by fun_prop : ComputableInPolyTime (fun a : γ => (a, iStar a, x a, T0 a)) encIn encPar) hi
    (by fun_prop : ComputableInPolyTime (fun a : γ => (⟨iStar a, iStar a,
      BitString.listRow (b a) (padicValNat 2 (iStar a)) (T0 a), T0 a⟩ : ShoupPackAcc))
      encIn encShoupPackAcc)
    hiter_step
    (fun a _ acc => acc.rem ≤ iStar a ∧ acc.activeOwner ≤ iStar a ∧
      acc.activeS.length = b a ∧ acc.masks.length = shoupMasksLen (b a) (t a))
    (fun _ => ⟨le_rfl, le_rfl, BitString.length_listRow _ _ _, BitString.length_listRow _ _ _⟩)
    (fun a _ acc _ ⟨h1, h2, h3, h4⟩ => by
      dsimp only [iterF, shoupPackStep]
      by_cases htrig : (decide (acc.rem - 1 = 0) || shoupIsLastOcc (iStar a) (acc.rem - 1)) = true
      · simp only [htrig, ↓reduceIte]
        exact ⟨by omega, by omega, BitString.length_listRow _ _ _,
          BitString.length_replaceRow (BitString.length_listXor _ _) _⟩
      · simp only [htrig, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, h2, h3, h4⟩)
    (size := fun a => 8 * (iStar a + b a + shoupMasksLen (b a) (t a)) + 20)
    (ComputableInPolyTime.polyBounded (by realize_ppt))
    fun a _ acc _ ⟨h1, h2, h3, h4⟩ => by enc_len [encShoupPackAcc_apply, h3, h4]
  exact encShoupPackAcc_masks_polyTime heff

/-! ### Standalone Shoup composition (`[Shoup2000]`, `[HHRVW2020]` Lemma 5.7) -/

/-- Total key bit-length `baseKeyLen n + (Nat.log 2 (t n) + 1) * outLen n` for `t n`-step Shoup
XOR-masking composition (`[Shoup2000]`; `[HHRVW2020]`, Section 5.1.4, Lemma 5.7, p. 30). -/
@[expose]
def shoupComposeKeyLen (baseKeyLen outLen t : ℕ → ℕ) (n : ℕ) : ℕ :=
  baseKeyLen n + shoupMasksLen (outLen n) (t n)

/-- **`O(|y| log t)` key-length bound**: whenever `outLen n ≤ baseKeyLen n`, the composed key has
length at most `(Nat.log 2 (t n) + 2) * baseKeyLen n`. -/
theorem shoupComposeKeyLen_le {baseKeyLen outLen t : ℕ → ℕ} {n : ℕ}
    (hout_le : outLen n ≤ baseKeyLen n) :
    shoupComposeKeyLen baseKeyLen outLen t n ≤ (Nat.log 2 (t n) + 2) * baseKeyLen n := by
  dsimp only [shoupComposeKeyLen, shoupMasksLen, shoupMaskCount]
  have hmul := Nat.mul_le_mul_left (Nat.log 2 (t n) + 1) hout_le
  linarith

@[fun_prop]
theorem computableInPolyTime_shoupComposeKeyLen
    {γ : Type} {encIn : γ ↪ List Bool}
    {baseKeyLen outLen t : ℕ → ℕ} {f : γ → ℕ}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => shoupComposeKeyLen baseKeyLen outLen t (f a))
      encIn encUnary := by
  polytime [shoupComposeKeyLen]

/-- Composed evaluator applying `t n` steps of `shoupCascade` to base evaluator `h n key` where
`key := BitString.listRow (baseKeyLen n) 0 K` and `masks := K.drop (baseKeyLen n)`. -/
@[expose]
def shoupComposeEval (baseKeyLen outLen s t : ℕ → ℕ)
    (h : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (K x : List Bool) : List Bool :=
  shoupCascade (outLen n) (s n) (t n) (h n (BitString.listRow (baseKeyLen n) 0 K))
    (K.drop (baseKeyLen n)) x

@[simp]
theorem length_shoupComposeEval {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {K x : List Bool}
    (h_len : ∀ k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n) :
    (shoupComposeEval baseKeyLen outLen s t h n K x).length = outLen n :=
  length_shoupState (outLen n) (s n) (h n (BitString.listRow (baseKeyLen n) 0 K))
    (fun w => h_len _ w (BitString.length_listRow (baseKeyLen n) 0 K))
    (K.drop (baseKeyLen n)) x (t n)

@[fun_prop]
theorem computableInPolyTime_shoupComposeEval
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        shoupComposeEval baseKeyLen outLen s t h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_shoupCascade (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt)
    (fun q w hw => h_len q.1 _ w (BitString.length_listRow _ _ _) hw)
    (by realize_ppt) (by fun_prop)

private structure ShoupSavedState where
  iStar : ℕ
  x₀ : List Bool
  advState : List Bool
  T : List Bool

private dec_structure encShoupState shoupStateDecoder : ShoupSavedState where
  iStar : Decoder.unary, x₀ : Decoder.bits, advState : Decoder.bits, T : Decoder.bits

/-- Pre-key target-selection stage of Shoup's Lemma 5.7 reduction (`[Shoup2000]`; `[HHRVW2020]`,
Section 5.1.4, Lemma 5.7, p. 30): samples a dyadic cascade step guess `rawSlot`, runs
`adversary.choose n`, draws a uniform mask-seed vector `T`, and outputs the `(outLen n + s n)`-bit
planted step target `w₀` together with the encoded state passed to `shoupComposeFindWith`. -/
noncomputable def shoupComposeChoose (outLen s t : ℕ → ℕ)
    (adversary : TargetCollisionFinder) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let rawSlot ← sampleDyadicIndex (t n)
  let choice ← adversary.choose n
  let T ← BitString.sampleList (shoupMasksLen (outLen n) (t n))
  let iStar := min (rawSlot + 1) (t n)
  let w₀ := BitString.listRow (outLen n) (padicValNat 2 iStar) T ++
    shoupChunk (outLen n) (s n) iStar choice.1
  return (w₀, encShoupState ⟨iStar, choice.1, choice.2, T⟩)

theorem length_fst_of_mem_support_shoupComposeChoose {outLen s t : ℕ → ℕ}
    {adversary : TargetCollisionFinder} {n : ℕ} {p : List Bool × List Bool}
    (hp : p ∈ (ProbComp.eval (shoupComposeChoose outLen s t adversary n)).support) :
    p.1.length = outLen n + s n := by
  supp_cases hp [shoupComposeChoose]
  simp only [List.length_append, BitString.length_listRow, length_shoupChunk]

theorem isPPTOn_shoupComposeChoose {outLen s t : ℕ → ℕ} {adversary : TargetCollisionFinder}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hchoose : IsPPTOn encUnary (encProd encBits encBits) adversary.choose) :
    IsPPTOn encUnary (encProd encBits encBits) (shoupComposeChoose outLen s t adversary) := by
  have := isPPTOn_sampleDyadicIndex ht
  realize_ppt [shoupComposeChoose, shoupChunk]

/-- Post-key collision-extraction stage of Shoup's Lemma 5.7 reduction (`[Shoup2000]`;
`[HHRVW2020]`, Section 5.1.4, Lemma 5.7, p. 30): decodes `savedState`, normalizes `k` to
`baseKeyLen` bits, reconstructs the masks via `shoupPackMasks` for `stepOfKey key`, runs
`adversary.find n st.advState (key ++ masks)`, and returns the step-`iStar` input. -/
noncomputable def shoupComposeFindWith (baseKeyLen outLen s t : ℕ)
    (stepOfKey : List Bool → List Bool → List Bool)
    (adversary : TargetCollisionFinder) (n : ℕ) (savedState k : List Bool) :
    ProbComp (List Bool) := do
  let st := shoupStateDecoder.decode savedState
  let key := BitString.listRow baseKeyLen 0 k
  let step := stepOfKey key
  let masks := shoupPackMasks outLen s t st.iStar step st.x₀ st.T
  let x₁ ← adversary.find n st.advState (key ++ masks)
  let prev := shoupState outLen s step masks x₁ (st.iStar - 1)
  return shoupStepInput outLen s masks x₁ st.iStar prev

theorem length_of_mem_support_shoupComposeFindWith {baseKeyLen outLen s t : ℕ}
    {stepOfKey : List Bool → List Bool → List Bool}
    {adversary : TargetCollisionFinder} {n : ℕ} {savedState k w₁ : List Bool}
    (hw₁ : w₁ ∈ (ProbComp.eval
      (shoupComposeFindWith baseKeyLen outLen s t stepOfKey adversary n savedState k)).support) :
    w₁.length = outLen + s := by
  supp_cases hw₁ [shoupComposeFindWith]
  exact length_shoupStepInput _ _ _ _ _ _

private theorem shoupFind_packMasks_and_post
    {γ : Type} {encIn : γ ↪ List Bool}
    {baseKeyLen outLen s t : γ → ℕ}
    {stepOfKey : γ → List Bool → List Bool → List Bool}
    {savedState k : γ → List Bool}
    (hbase : ComputableInPolyTime baseKeyLen encIn encUnary)
    (hout : ComputableInPolyTime outLen encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hstep_key : ComputableInPolyTime
      (fun q : γ × List Bool × List Bool => stepOfKey q.1 q.2.1 q.2.2)
      (encProd encIn (encProd encBits encBits)) encBits)
    (h_len : ∀ a key w, key.length = baseKeyLen a → w.length = outLen a + s a →
      (stepOfKey a key w).length = outLen a)
    (hsaved : ComputableInPolyTime savedState encIn encBits)
    (hk : ComputableInPolyTime k encIn encBits) :
    ComputableInPolyTime
      (fun a : γ =>
        let st := shoupStateDecoder.decode (savedState a)
        shoupPackMasks (outLen a) (s a) (t a) st.iStar
          (stepOfKey a (BitString.listRow (baseKeyLen a) 0 (k a))) st.x₀ st.T)
      encIn encBits ∧
    ComputableInPolyTime
      (fun r : γ × List Bool =>
        let st := shoupStateDecoder.decode (savedState r.1)
        let key := BitString.listRow (baseKeyLen r.1) 0 (k r.1)
        let step := stepOfKey r.1 key
        shoupState (outLen r.1) (s r.1) step
          (shoupPackMasks (outLen r.1) (s r.1) (t r.1) st.iStar step st.x₀ st.T)
          r.2 (st.iStar - 1))
      (encProd encIn encBits) encBits := by
  have _ : ComputableInPolyTime (fun a : γ => shoupStateDecoder.decode (savedState a))
      encIn encShoupState := shoupStateDecoder.computableInPolyTime.comp hsaved
  have hmasks : ComputableInPolyTime
      (fun a : γ =>
        let st := shoupStateDecoder.decode (savedState a)
        shoupPackMasks (outLen a) (s a) (t a) st.iStar
          (stepOfKey a (BitString.listRow (baseKeyLen a) 0 (k a))) st.x₀ st.T) encIn encBits :=
    computableInPolyTime_shoupPackMasks hout hs ht (by fun_prop) (by realize_ppt)
      (fun a w hw => h_len a _ w (BitString.length_listRow _ _ _) hw) (by fun_prop) (by fun_prop)
  exact ⟨hmasks,
    computableInPolyTime_shoupState (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt)
      (fun r w hw => h_len r.1 _ w (BitString.length_listRow _ _ _) hw)
      (hmasks.comp (.fst encIn encBits)) (by fun_prop)⟩

theorem isPPTOn_shoupComposeFindWith
    {γ : Type} {encIn : γ ↪ List Bool}
    {baseKeyLen outLen s t n : γ → ℕ}
    {stepOfKey : γ → List Bool → List Bool → List Bool}
    {savedState k : γ → List Bool}
    {adversary : TargetCollisionFinder}
    (hbase : ComputableInPolyTime baseKeyLen encIn encUnary)
    (hout : ComputableInPolyTime outLen encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hstep_key : ComputableInPolyTime
      (fun q : γ × List Bool × List Bool => stepOfKey q.1 q.2.1 q.2.2)
      (encProd encIn (encProd encBits encBits)) encBits)
    (h_len : ∀ a key w, key.length = baseKeyLen a → w.length = outLen a + s a →
      (stepOfKey a key w).length = outLen a)
    (hsaved : ComputableInPolyTime savedState encIn encBits)
    (hk : ComputableInPolyTime k encIn encBits)
    (hfind : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨m, st, key⟩ => adversary.find m st key)) :
    IsPPTOn encIn encBits fun a =>
      shoupComposeFindWith (baseKeyLen a) (outLen a) (s a) (t a) (stepOfKey a) adversary
        (n a) (savedState a) (k a) := by
  have _ : ComputableInPolyTime (fun a : γ => shoupStateDecoder.decode (savedState a))
      encIn encShoupState := shoupStateDecoder.computableInPolyTime.comp hsaved
  obtain ⟨hmasks, hqprev⟩ := shoupFind_packMasks_and_post hbase hout hs ht hstep_key h_len hsaved hk
  dsimp only [shoupComposeFindWith] at hmasks hqprev ⊢
  realize_ppt

/-- Reduction adversary turning a target collision finder on `shoupComposeEval` into a target
collision finder on the underlying shrinking compression function `h`, guessing the colliding step
`1 ≤ iStar ≤ t n` and reconstructing the `log t`-mask vector via `shoupPackMasks` (`[Shoup2000]`;
`[HHRVW2020]`, Section 5.1.4, Lemma 5.7, p. 30). -/
@[expose] noncomputable def shoupComposeAdversary
    (baseKeyLen outLen s t : ℕ → ℕ)
    (h : ℕ → List Bool → List Bool → List Bool)
    (adversary : TargetCollisionFinder) : TargetCollisionFinder where
  choose := shoupComposeChoose outLen s t adversary
  find n savedState k :=
    shoupComposeFindWith (baseKeyLen n) (outLen n) (s n) (t n) (h n) adversary n savedState k

/-- `shoupComposeAdversary` is uniformly strict PPT whenever `adversary` is strict PPT and all
parameters and `h` are polynomial time. -/
theorem isPPT_shoupComposeAdversary
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    {adversary : TargetCollisionFinder}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (ha : adversary.IsPPT) :
    (shoupComposeAdversary baseKeyLen outLen s t h adversary).IsPPT := by
  refine ⟨isPPTOn_shoupComposeChoose hout hs ht ha.choose, ?_⟩
  exact isPPTOn_shoupComposeFindWith (encIn := encKeyedInput encBits)
    (baseKeyLen := fun p : ℕ × List Bool × List Bool => baseKeyLen p.1)
    (outLen := fun p => outLen p.1) (s := fun p => s p.1) (t := fun p => t p.1) (n := fun p => p.1)
    (savedState := fun (_, savedState, _) => savedState) (k := fun (_, _, k) => k)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by realize_ppt) (fun p => h_len p.1) (by fun_prop) (by fun_prop) ha.find

/-! ### Finite-control stage bounds for `shoupComposeAdversary` -/

/-- Finite-control bound for `shoupComposeChoose outLen s t adversary`: fixed reduction overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃)` independent of `adversary` and `n` lift any
`WithinControlProfile` bound on `adversary.choose` to `shoupComposeChoose`. -/
theorem exists_withinControlProfile_shoupComposeChoose
    {outLen s t : ℕ → ℕ}
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (n : ℕ) (B : ControlTime.ControlProfile) (adversary : TargetCollisionFinder),
        ControlTime.WithinControlProfile encUnary (encProd encBits encBits) n B adversary.choose →
        ControlTime.WithinControlProfile encUnary (encProd encBits encBits) n
          (ControlTime.samplePrepareControlProfile k₃ s₃ c₃ d₃
            (ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
              (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)))
          (shoupComposeChoose outLen s t adversary) := by
  let samp : ℕ → ProbComp (ℕ × List Bool) := fun n => do
    let rawSlot ← sampleDyadicIndex (t n)
    let T ← BitString.sampleList (shoupMasksLen (outLen n) (t n))
    return (rawSlot, T)
  have hsamp : IsPPTOn encUnary (encProd encUnary encBits) samp := by
    have := isPPTOn_sampleDyadicIndex ht
    realize_ppt [samp]
  let encMid : ℕ × (ℕ × List Bool) ↪ List Bool :=
    encProd encUnary (encProd encUnary encBits)
  let post : (ℕ × (ℕ × List Bool)) × (List Bool × List Bool) → List Bool × List Bool :=
    fun q =>
      let iStar := min (q.1.2.1 + 1) (t q.1.1)
      (BitString.listRow (outLen q.1.1) (padicValNat 2 iStar) q.1.2.2 ++
        shoupChunk (outLen q.1.1) (s q.1.1) iStar q.2.1,
        encShoupState ⟨iStar, q.2.1, q.2.2, q.1.2.2⟩)
  have hpost : ComputableInPolyTime post (encProd encMid (encProd encBits encBits))
      (encProd encBits encBits) := by
    realize_ppt [post, shoupChunk]
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hprep⟩ := ControlTime.exists_withinControlProfile_prepare
    (output := encProd encBits encBits)
    (ComputableInPolyTime.fst encUnary (encProd encUnary encBits))
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hwrap⟩ := ControlTime.exists_withinControlProfile_wrap
    (ComputableInPolyTime.id' (encIn := encMid)) hpost
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, hsp⟩ := ControlTime.exists_withinControlProfile_samplePrepare
    (output := encProd encBits encBits) hsamp (ComputableInPolyTime.id' (encIn := encMid))
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun n B adversary hch => ?_⟩
  have h1 := hprep n B adversary.choose hch
  have h2 := hwrap n (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B)
    (fun q : ℕ × (ℕ × List Bool) => adversary.choose q.1) h1
  refine (hsp n _ _ h2).congr fun m => ?_
  simp only [shoupComposeChoose, samp, post, pmf_norm]
  pmf_swap

/-- Finite-control bound for `shoupComposeFindWith`: fixed reduction overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `adversary` and `n` lift any
`WithinControlProfile` bound on `adversary.find` to `shoupComposeFindWith`. -/
theorem exists_withinControlProfile_shoupComposeFindWith
    {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlTime.ControlProfile) (adversary : TargetCollisionFinder),
        ControlTime.WithinControlProfile (encProd encUnary (encProd encBits encBits)) encBits n B
          (fun ⟨m, savedState, key⟩ => adversary.find m savedState key) →
        ControlTime.WithinControlProfile (encProd encUnary (encProd encBits encBits)) encBits n
          (ControlTime.wrapControlProfile k₂ s₂ c₂ d₂
            (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B))
          (fun ⟨m, savedState, key⟩ =>
            shoupComposeFindWith (baseKeyLen m) (outLen m) (s m) (t m) (h m) adversary
              m savedState key) := by
  let encIn : ℕ × List Bool × List Bool ↪ List Bool := encProd encUnary (encProd encBits encBits)
  have hst : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => shoupStateDecoder.decode p.2.1)
      encIn encShoupState :=
    shoupStateDecoder.computableInPolyTime.comp (by fun_prop)
  obtain ⟨hmasks, hqprev⟩ := shoupFind_packMasks_and_post
    (encIn := encIn) (baseKeyLen := fun p => baseKeyLen p.1) (outLen := fun p => outLen p.1)
    (s := fun p => s p.1) (t := fun p => t p.1) (stepOfKey := fun p => h p.1)
    (savedState := fun p => p.2.1) (k := fun p => p.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt)
    (fun p => h_len p.1) (by fun_prop) (by fun_prop)
  let mkMasks : ℕ × List Bool × List Bool → List Bool := fun p =>
    let st := shoupStateDecoder.decode p.2.1
    shoupPackMasks (outLen p.1) (s p.1) (t p.1) st.iStar
      (h p.1 (BitString.listRow (baseKeyLen p.1) 0 p.2.2)) st.x₀ st.T
  let prep : ℕ × List Bool × List Bool → ℕ × List Bool × List Bool := fun p =>
    (p.1, (shoupStateDecoder.decode p.2.1).advState,
      BitString.listRow (baseKeyLen p.1) 0 p.2.2 ++ mkMasks p)
  let post : (ℕ × List Bool × List Bool) × List Bool → List Bool := fun q =>
    let p := q.1
    let st := shoupStateDecoder.decode p.2.1
    let key := BitString.listRow (baseKeyLen p.1) 0 p.2.2
    shoupStepInput (outLen p.1) (s p.1) (mkMasks p) q.2 st.iStar
      (shoupState (outLen p.1) (s p.1) (h p.1 key) (mkMasks p) q.2 (st.iStar - 1))
  have hprep : ComputableInPolyTime prep encIn encIn := by
    have _ : ComputableInPolyTime mkMasks encIn encBits := hmasks
    have _ := hst
    realize_ppt [prep]
  have hpost : ComputableInPolyTime post (encProd encIn encBits) encBits :=
    computableInPolyTime_shoupStepInput (by fun_prop) (by fun_prop)
      (hmasks.comp (.fst encIn encBits)) (by fun_prop)
      (by
        have _ := hst.comp (.fst encIn encBits)
        fun_prop) hqprev
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hprepCT⟩ := ControlTime.exists_withinControlProfile_prepare
    (output := encBits) hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hwrapCT⟩ := ControlTime.exists_withinControlProfile_wrap
    (ComputableInPolyTime.id' (encIn := encIn)) hpost
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B adversary hfind => ?_⟩
  exact (hwrapCT n (ControlTime.prepareControlProfile k₁ s₁ c₁ d₁ B) _
    (hprepCT n B (fun p => adversary.find p.1 p.2.1 p.2.2) hfind)).congr fun ⟨m, st, k⟩ => by
      simp [shoupComposeFindWith, mkMasks, prep, post, pmf_norm]

private noncomputable def shoupTargetDist (baseKeyLen outLen t : ℕ → ℕ)
    (adversary : TargetCollisionFinder) (n : ℕ) :
    PMF ((List Bool × List Bool) × List Bool × List Bool) := do
  let choice ← ProbComp.eval (adversary.choose n)
  let K ← BitString.uniformList (shoupComposeKeyLen baseKeyLen outLen t n)
  (ProbComp.eval (adversary.find n choice.2 K)).map fun x₁ => (choice, K, x₁)

private noncomputable def shoupSlotTrial (baseKeyLen outLen s t : ℕ → ℕ)
    (h : ℕ → List Bool → List Bool → List Bool) (adversary : TargetCollisionFinder)
    (n rawSlot : ℕ) : Game := do
  let iStar := min (rawSlot + 1) (t n)
  let choice ← ProbComp.eval (adversary.choose n)
  let T ← BitString.uniformList (shoupMasksLen (outLen n) (t n))
  let k ← BitString.uniformList (baseKeyLen n)
  let step := h n (BitString.listRow (baseKeyLen n) 0 k)
  let masks := shoupPackMasks (outLen n) (s n) (t n) iStar step choice.1 T
  let x₁ ← ProbComp.eval (adversary.find n choice.2 (BitString.listRow (baseKeyLen n) 0 k ++ masks))
  let w₀ := BitString.listRow (outLen n) (padicValNat 2 iStar) T ++
    shoupChunk (outLen n) (s n) iStar choice.1
  let w₁ := shoupStepInput (outLen n) (s n) masks x₁ iStar
    (shoupState (outLen n) (s n) step masks x₁ (iStar - 1))
  PMF.pure (isCollision (h n) (fun m w => w.length == outLen m + s m) n k w₀ w₁)

private def shoupSlotWin (baseKeyLen outLen s t : ℕ → ℕ)
    (h : ℕ → List Bool → List Bool → List Bool) (n rawSlot : ℕ)
    (tup : (List Bool × List Bool) × List Bool × List Bool) : Bool :=
  if rawSlot < t n then
    let iStar := rawSlot + 1
    let k := BitString.listRow (baseKeyLen n) 0 tup.2.1
    let masks := tup.2.1.drop (baseKeyLen n)
    isCollision (h n) (fun m w => w.length == outLen m + s m) n k
      (shoupStepInput (outLen n) (s n) masks tup.1.1 iStar
        (shoupState (outLen n) (s n) (h n k) masks tup.1.1 (iStar - 1)))
      (shoupStepInput (outLen n) (s n) masks tup.2.2 iStar
        (shoupState (outLen n) (s n) (h n k) masks tup.2.2 (iStar - 1)))
  else false

private theorem shoupSlotTrial_eq_map {baseKeyLen outLen s t : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool} (adversary : TargetCollisionFinder)
    {n rawSlot : ℕ} (hraw : rawSlot < t n)
    (h_len : ∀ k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n) :
    shoupSlotTrial baseKeyLen outLen s t h adversary n rawSlot =
      (shoupTargetDist baseKeyLen outLen t adversary n).map
        (shoupSlotWin baseKeyLen outLen s t h n rawSlot) := by
  set iStar := rawSlot + 1
  simp only [shoupSlotTrial, shoupTargetDist, Nat.min_eq_left (Nat.succ_le_of_lt hraw), pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  rw [PMF.bind_comm (BitString.uniformList (shoupMasksLen (outLen n) (t n)))
    (BitString.uniformList (baseKeyLen n))]
  simp only [PMF.map, Function.comp_def]
  conv_rhs =>
    rw [show shoupComposeKeyLen baseKeyLen outLen t n =
        baseKeyLen n + shoupMasksLen (outLen n) (t n) from rfl,
      (PMF.bind_congr_on_support _ _ _ fun K _ => by conv_rhs => rw [List.take_append_drop]).trans
        (BitString.uniformList_bind_split (baseKeyLen n) (shoupMasksLen (outLen n) (t n))
          fun k masks => (ProbComp.eval (adversary.find n choice.2 (k ++ masks))).bind fun x₁ =>
            PMF.pure (shoupSlotWin baseKeyLen outLen s t h n rawSlot (choice, k ++ masks, x₁)))]
  refine PMF.bind_congr_on_support _ _ _ fun k hk_supp => ?_
  have hk_len : k.length = baseKeyLen n := BitString.length_of_mem_support_uniformList hk_supp
  have hrow_k : BitString.listRow (baseKeyLen n) 0 k = k := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList hk_len]
  conv_rhs =>
    rw [← uniformList_map_shoupPackMasks (outLen n) (s n) (t n) iStar (h n k)
        (fun w hw => h_len k w hk_len hw) (Nat.succ_pos _) hraw choice.1, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun T _ => ?_
  have hkm : BitString.listRow (baseKeyLen n) 0
      (k ++ shoupPackMasks (outLen n) (s n) (t n) iStar (h n k) choice.1 T) = k := by
    rw [BitString.listRow_zero, BitString.ofFn_ofList_eq_take,
      List.take_append_of_le_length (by simp [hk_len]), List.take_left' hk_len]
  simp only [Function.comp_apply, hrow_k, shoupSlotWin, hraw, ↓reduceIte,
    List.drop_left' hk_len, hkm,
    ← shoupStepInput_shoupPackMasks (h n k) (fun w hw => h_len k w hk_len hw)
      (Nat.succ_pos _) hraw choice.1 T]
  rfl

/-- **Concrete `[Shoup2000]` / `[HHRVW2020]` Lemma 5.7 reduction**: the target-collision
advantage of `adversary` against `shoupComposeEval` on `L n`-bit inputs (`outLen n ≤ L n ≤
outLen n + t n * s n`) is at most `dyadicSize (t n)` times the target-collision advantage of
`shoupComposeAdversary` against `h` on `(outLen n + s n)`-bit inputs. -/
theorem succProbability_targetCollisionGame_shoupCompose_le
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (adversary : TargetCollisionFinder) (n : ℕ)
    (hs_pos : 1 ≤ s n)
    (hb_le : outLen n ≤ L n) (hL_le : L n ≤ outLen n + t n * s n)
    (h_len : ∀ k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n) :
    Game.succProbability
      (ProbComp.eval
        (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
          (shoupComposeEval baseKeyLen outLen s t h)
          (fun m x => x.length == L m) adversary n)) ≤
      (dyadicSize (t n) : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (targetCollisionGame baseKeyLen h
              (fun m w => w.length == outLen m + s m)
              (shoupComposeAdversary baseKeyLen outLen s t h adversary) n)) := by
  set D := dyadicSize (t n)
  set μ := shoupTargetDist baseKeyLen outLen t adversary n
  let winComp (tup : (List Bool × List Bool) × List Bool × List Bool) : Bool :=
    isCollision (shoupComposeEval baseKeyLen outLen s t h n) (fun m x => x.length == L m) n
      tup.2.1 tup.1.1 tup.2.2
  have hcomp_eq : ProbComp.eval (targetCollisionGame (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) adversary n) =
      μ.map winComp := by
    simp only [targetCollisionGame, μ, shoupTargetDist, winComp, BitString.eval_sampleList,
      pmf_norm, PMF.map]
  have hred_eq : ProbComp.eval (targetCollisionGame baseKeyLen h
      (fun m w => w.length == outLen m + s m)
      (shoupComposeAdversary baseKeyLen outLen s t h adversary) n) =
      (PMF.uniformOfFintype (Fin D)).bind fun a =>
        shoupSlotTrial baseKeyLen outLen s t h adversary n a.val := by
    simp only [targetCollisionGame, shoupComposeAdversary, shoupComposeChoose,
      shoupComposeFindWith, shoupSlotTrial, eval_sampleDyadicIndex, BitString.eval_sampleList,
      shoupStateDecoder.decode_enc, pmf_norm, PMF.map, Function.comp_def]
    rfl
  have hcover : ∀ tup ∈ μ.support, winComp tup = true →
      (List.range D).any (fun r => shoupSlotWin baseKeyLen outLen s t h n r tup) = true := by
    rintro ⟨choice, K, x₁⟩ _ hW
    obtain ⟨hx₀, hx₁, hne, hcol⟩ := isCollision_eq_true_iff.mp hW
    obtain ⟨i, hi_pos, hi_le, hw_ne, hw_col⟩ := exists_shoupCascade_step_collision
      hs_pos hb_le hL_le (h n (BitString.listRow (baseKeyLen n) 0 K))
      (fun w => h_len _ w (BitString.length_listRow _ 0 K)) (K.drop (baseKeyLen n))
      choice.1 x₁ (by simpa only [beq_iff_eq] using hx₀) (by simpa only [beq_iff_eq] using hx₁)
      hne hcol
    refine List.any_eq_true.mpr ⟨i - 1, List.mem_range.mpr ((by omega : i - 1 < t n).trans
      (lt_dyadicSize (t n))), ?_⟩
    simp only [shoupSlotWin, show i - 1 < t n by omega, ↓reduceIte,
      show i - 1 + 1 = i by omega, isCollision_eq_true_iff, beq_iff_eq,
      length_shoupStepInput, true_and]
    exact ⟨hw_ne, hw_col⟩
  have hsum : (μ.map winComp) true ≤
      ∑ r : Fin D, (shoupSlotTrial baseKeyLen outLen s t h adversary n r.val) true := by
    refine ((PMF.map_true_mono μ hcover).trans
      (PMF.map_any_range_true_le_sum μ D (shoupSlotWin baseKeyLen outLen s t h n))).trans ?_
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_le_sum fun r hr => ?_
    simp only [Finset.mem_range.mp hr, ↓reduceDIte]
    by_cases hraw : r < t n
    · rw [shoupSlotTrial_eq_map adversary hraw h_len]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm => by supp_cases hm [shoupSlotWin, hraw]]
      exact zero_le
  have : Nonempty (Fin D) := ⟨⟨0, dyadicSize_pos (t n)⟩⟩
  rw [hcomp_eq, hred_eq, Game.succProbability_uniform, Fintype.card_fin,
    mul_div_cancel₀ _ (by exact_mod_cast (dyadicSize_pos (t n)).ne')]
  ennreal_to_nnreal [Game.succProbability] using hsum

/-- **Asymptotic `[Shoup2000]` / `[HHRVW2020]` Lemma 5.7**: if `h` is target collision
resistant on `(outLen n + s n)`-bit inputs with `1 ≤ s n` and `outLen n ≤ L n ≤
outLen n + t n * s n`, then `shoupComposeEval` is target collision resistant on `L n`-bit inputs
with compact key length `baseKeyLen n + (Nat.log 2 (t n) + 1) * outLen n`. -/
theorem targetCollisionResistantOn_shoupCompose
    {baseKeyLen outLen s t L : ℕ → ℕ}
    {h : ℕ → List Bool → List Bool → List Bool}
    (hbase : ComputableInPolyTime baseKeyLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => h p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hb_le : ∀ n, outLen n ≤ L n) (hL_le : ∀ n, L n ≤ outLen n + t n * s n)
    (h_len : ∀ n k w, k.length = baseKeyLen n → w.length = outLen n + s n →
      (h n k w).length = outLen n)
    (hTCR : TargetCollisionResistantOn baseKeyLen h (fun m w => w.length == outLen m + s m)) :
    TargetCollisionResistantOn (shoupComposeKeyLen baseKeyLen outLen t)
      (shoupComposeEval baseKeyLen outLen s t h) (fun m x => x.length == L m) := by
  apply TargetCollisionResistantOn.of_negligible
  intro adversary hadversary
  have _ := hTCR.negligible _ (isPPT_shoupComposeAdversary hbase hout hs ht hh h_len hadversary)
  negligible using fun n => succProbability_targetCollisionGame_shoupCompose_le adversary n
    (hs_pos n) (hb_le n) (hL_le n) (h_len n)

end Cslib.Crypto
