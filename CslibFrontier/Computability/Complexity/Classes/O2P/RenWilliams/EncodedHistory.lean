/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Complexity.Classes.PNPRounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Compression
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Foundations.Data.Code.IndividualDegreeSoundness
import CslibFrontier.Foundations.Data.Nat.Bitwise.Sparse
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ren–Williams Tower Parameters, Exact-Lagrange Lifting, and GGM Compression

This module develops the quantitative and algebraic backbone of the Ren–Williams iterative win-win
proof of `E^{prMA}/1 ⊄ SIZE[2^n / (5 * (n + 1))]`:

1. **Modular sampling, repetition amplification, and Bertrand primes**
   (`card_mod_lower_bound`, `card_repeat_accept_le`, `rwBertrandPrime`,
   `computableInPolyTime_rwBertrandPrime`).
2. **Tower parameters and termination arithmetic** (`rwBeta = 128`, `rwLen`, `rwGridParams`,
   `rwGridParams_invariants`, `rwTower_termination`): for every `n₀ ≥ 16`, the tower
   `n_r = 128^r * n₀` keeps grid parameters polynomial in `M_r = 2^{n_r}` while `2 * m_r * w_r`
   is bounded by `24^(r + 1) * 2^{n₀} + 120 * 128^r * n₀`, forcing trivial synthesis to beat
   `M_{n₀ + 1}^5` at `r = n₀`.
3. **Exact-Lagrange lifting and `< p` slack-bit equations** (`exact_lt_of_slack_eq`,
   `exact_restrictDegree_of_lagrange_lift`): lifting a bit-extracted table from `ZMod p_prev` into
   `ZMod p_cur` via a single linear slack equation and a single Lagrange-quotient equation forces
   100%-exact individual degree `≤ D` (zero corrupted entries) and uniquely determines every slack
   and quotient bit.
4. **Coordinate-wise binary-halving GGM tree compression** (`rwGGMActiveCoord`,
   `exists_circuit_of_ggmCoord_layers`): connects carry-free coordinate-wise binary halving on
   `Fin m → Fin (2 ^ e)` (`e * m` layers, pairing `k[q := 2 * v]` and `k[q := 2 * v + 1]` inside a
   single coordinate `q`) directly to `exists_circuit_of_ggm_layers`.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Code Cslib.Complexity Finset Turing.MultiTapeTM

/-! ### 1. Repetition amplification, modular sampling, and Bertrand primes -/

/-- **Repetition amplification**: if a test on `B` random bits rejects on at least an `α`-fraction
of inputs (`0 < α ≤ 1`) and `2 ≤ R * α`, then `R` independent trials all accept on at most `1 / 3`
of all `R * B`-bit strings (i.e. `3 * #{all accept} ≤ 2 ^ (R * B)`). -/
theorem card_repeat_accept_le {B R : ℕ} (good : (Fin B → Bool) → Bool) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hR : 2 ≤ (R : ℝ) * α)
    (hrej : α * (2 : ℝ) ^ B ≤
      ((univ.filter fun u : Fin B → Bool => good u = false).card : ℝ)) :
    3 * (univ.filter fun U : Fin R → Fin B → Bool => ∀ s, good (U s) = true).card ≤
      2 ^ (R * B) := by
  classical
  let A : Finset (Fin B → Bool) := univ.filter fun u => good u = true
  let F : Finset (Fin B → Bool) := univ.filter fun u => good u = false
  have hdisj : Disjoint A F :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
      rw [h1] at h2
      cases h2
  have hunion : A ∪ F = univ := by
    ext u
    simp only [A, F, mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases good u <;> simp
  have hsum : A.card + F.card = 2 ^ B := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hA_le : (A.card : ℝ) ≤ (1 - α) * (2 : ℝ) ^ B := by
    have hsumR : (A.card : ℝ) + (F.card : ℝ) = (2 : ℝ) ^ B := by exact_mod_cast hsum
    linarith
  have hprod_card :
      (univ.filter fun U : Fin R → Fin B → Bool => ∀ s, good (U s) = true).card =
        A.card ^ R := by
    have heq : (univ.filter fun U : Fin R → Fin B → Bool => ∀ s, good (U s) = true) =
        Fintype.piFinset fun _ : Fin R => A := by
      ext U
      simp [A, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hreal : (3 : ℝ) * ((A.card : ℝ) ^ R) ≤ (2 : ℝ) ^ (R * B) := by
    have h1 : (A.card : ℝ) ^ R ≤ ((1 - α) * (2 : ℝ) ^ B) ^ R :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le R
    rw [mul_pow, ← pow_mul, mul_comm B R] at h1
    have hbern := Cslib.one_sub_pow_mul_one_add_mul_le_one hα0.le hα1 R
    have h3 : (3 : ℝ) * (1 - α) ^ R ≤ 1 := by
      have hpos : 0 ≤ (1 - α) ^ R := pow_nonneg (by linarith) R
      have : (3 : ℝ) * (1 - α) ^ R ≤ (1 - α) ^ R * (1 + (R : ℝ) * α) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) hpos
      linarith
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (R * B) := by positivity
    calc (3 : ℝ) * (A.card : ℝ) ^ R
        ≤ (3 : ℝ) * ((1 - α) ^ R * (2 : ℝ) ^ (R * B)) := by linarith
      _ = ((3 : ℝ) * (1 - α) ^ R) * (2 : ℝ) ^ (R * B) := by ring
      _ ≤ 1 * (2 : ℝ) ^ (R * B) := mul_le_mul_of_nonneg_right h3 h2pos
      _ = (2 : ℝ) ^ (R * B) := one_mul _
  rw [hprod_card]
  exact_mod_cast hreal

/-- **Modular sampling lower bound**: for `0 < p` and `4 * n * p ≤ 2 ^ W`, sampling `n` independent
`W`-bit words and reducing modulo `p` hits any target set `S ⊆ (ZMod p)^n` with at least `3 / 4`
of its uniform probability. -/
theorem card_mod_lower_bound {p n W : ℕ} [NeZero p] (hW : 4 * n * p ≤ 2 ^ W)
    (S : Finset (Fin n → ZMod p)) :
    (3 / 4 : ℝ) * ((S.card : ℝ) / (p : ℝ) ^ n) * (2 : ℝ) ^ (n * W) ≤
      ((univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) ∈ S).card : ℝ) := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set q := 2 ^ W / p
  set r := 2 ^ W % p
  have hdiv : q * p + r = 2 ^ W := by
    have := Nat.div_add_mod (2 ^ W) p
    dsimp only [q, r]
    linarith
  have hr_lt : r < p := Nat.mod_lt _ hp
  -- For each `a : ZMod p`, at least `q` words in `Fin W → Bool` reduce to `a`.
  have hfiber (a : ZMod p) :
      q ≤ (univ.filter fun u : Fin W → Bool =>
        ((BitString.equivFin W u : ℕ) : ZMod p) = a).card := by
    let f : Fin q → (Fin W → Bool) := fun k =>
      (BitString.equivFin W).symm ⟨k.val * p + a.val, by
        have hk : k.val + 1 ≤ q := k.isLt
        have hm := Nat.mul_le_mul_right p hk
        rw [Nat.add_one_mul] at hm
        have ha : a.val < p := ZMod.val_lt a
        omega⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ h => by
      have h1 := (BitString.equivFin W).symm.injective h
      have h2 : k₁.val * p + a.val = k₂.val * p + a.val := congrArg Fin.val h1
      have h3 : k₁.val * p = k₂.val * p := Nat.add_right_cancel h2
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hp h3)
    have hf_mem : ∀ k : Fin q,
        f k ∈ univ.filter fun u : Fin W → Bool => ((BitString.equivFin W u : ℕ) : ZMod p) = a := by
      intro k
      simp only [mem_filter, mem_univ, true_and, f, Equiv.apply_symm_apply]
      push_cast
      simp
    calc q = (univ.image f).card := by
          rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card fun u hu => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp hu
          exact hf_mem k
  -- For each `z : Fin n → ZMod p`, at least `q ^ n` tuples `U` reduce to `z`.
  have htuple (z : Fin n → ZMod p) :
      q ^ n ≤ (univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) = z).card := by
    have hpi : (univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) = z) =
        Fintype.piFinset fun i : Fin n =>
          univ.filter fun u : Fin W → Bool => ((BitString.equivFin W u : ℕ) : ZMod p) = z i := by
      ext U
      simp [Fintype.mem_piFinset, funext_iff]
    rw [hpi, Fintype.card_piFinset]
    calc q ^ n = ∏ _i : Fin n, q := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := by
          gcongr
          exact hfiber _
  -- Sum over `z ∈ S`: `S.card * q ^ n ≤ card`
  have hcard_nat : S.card * q ^ n ≤
      (univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) ∈ S).card := by
    have hbi := Finset.card_biUnion (s := S)
      (t := fun z => univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) = z)
      (fun z₁ _ z₂ _ hne => Finset.disjoint_filter.mpr fun U _ h1 h2 => hne (h1.symm.trans h2))
    have hsub : S.biUnion (fun z => univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) = z) =
        univ.filter fun U : Fin n → Fin W → Bool =>
          (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) ∈ S := by
      ext U
      simp
    rw [← hsub, hbi]
    calc S.card * q ^ n = ∑ _z ∈ S, q ^ n := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun z _ => htuple z
  -- Bound `(q * p / 2^W) ^ n ≥ 3 / 4` via Bernoulli!
  have h2Wpos : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqp : (1 - (p : ℝ) / (2 : ℝ) ^ W) ≤ ((q : ℝ) * (p : ℝ)) / (2 : ℝ) ^ W := by
    rw [le_div_iff₀ h2Wpos]
    have hdivR : (q : ℝ) * (p : ℝ) + (r : ℝ) = (2 : ℝ) ^ W := by exact_mod_cast hdiv
    have hrR : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hr_lt.le
    have h1 : (1 - (p : ℝ) / (2 : ℝ) ^ W) * (2 : ℝ) ^ W = (2 : ℝ) ^ W - (p : ℝ) := by
      field_simp
    linarith
  have hpow_lb : (3 / 4 : ℝ) ≤ (((q : ℝ) * (p : ℝ)) / (2 : ℝ) ^ W) ^ n := by
    rcases n with _ | n
    · norm_num
    · have hnp : 4 * ((n + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ W := by exact_mod_cast hW
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hx1 : (p : ℝ) / (2 : ℝ) ^ W ≤ 1 := by
        rw [div_le_one h2Wpos]
        exact (le_mul_of_one_le_left (Nat.cast_nonneg p) (by linarith)).trans hnp
      have h34 : (3 / 4 : ℝ) ≤ 1 - ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (2 : ℝ) ^ W) := by
        have h1 : ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (2 : ℝ) ^ W) ≤ 1 / 4 := by
          rw [← mul_div_assoc, div_le_iff₀ h2Wpos]
          linarith
        linarith
      have hbern : 1 - ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / (2 : ℝ) ^ W) ≤
          (1 - (p : ℝ) / (2 : ℝ) ^ W) ^ (n + 1) := by
        simpa [sub_eq_add_neg, mul_neg] using
          one_add_mul_le_pow (a := -((p : ℝ) / (2 : ℝ) ^ W)) (by linarith) (n + 1)
      exact h34.trans (hbern.trans (pow_le_pow_left₀ (by linarith) hqp (n + 1)))
  have hcardR : (S.card : ℝ) * (q : ℝ) ^ n ≤
      ((univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) ∈ S).card : ℝ) := by
    exact_mod_cast hcard_nat
  have h2nW : (2 : ℝ) ^ (n * W) = ((2 : ℝ) ^ W) ^ n := by rw [mul_comm n W, pow_mul]
  have halg : (((q : ℝ) * (p : ℝ)) / (2 : ℝ) ^ W) ^ n * ((S.card : ℝ) / (p : ℝ) ^ n) *
      (2 : ℝ) ^ (n * W) = (S.card : ℝ) * (q : ℝ) ^ n := by
    rw [h2nW, div_pow, mul_pow]
    have hp_ne : (p : ℝ) ^ n ≠ 0 := by positivity
    have h2_ne : ((2 : ℝ) ^ W) ^ n ≠ 0 := by positivity
    field_simp
  calc (3 / 4 : ℝ) * ((S.card : ℝ) / (p : ℝ) ^ n) * (2 : ℝ) ^ (n * W)
      ≤ (((q : ℝ) * (p : ℝ)) / (2 : ℝ) ^ W) ^ n * ((S.card : ℝ) / (p : ℝ) ^ n) *
          (2 : ℝ) ^ (n * W) := by
        have hnn : 0 ≤ ((S.card : ℝ) / (p : ℝ) ^ n) * (2 : ℝ) ^ (n * W) := by positivity
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpow_lb hnn
    _ = (S.card : ℝ) * (q : ℝ) ^ n := halg
    _ ≤ _ := hcardR

/-- Bertrand prime strictly above `max B 1`, delegating to `Cslib.bertrandPrime`. -/
def rwBertrandPrime (B : ℕ) : ℕ :=
  Cslib.bertrandPrime (max B 1)

theorem rwBertrandPrime_spec (B : ℕ) :
    (rwBertrandPrime B).Prime ∧ B < rwBertrandPrime B ∧ rwBertrandPrime B ≤ 2 * max B 1 := by
  obtain ⟨hp, hlt, hle⟩ := Cslib.bertrandPrime_spec (B := max B 1) (by omega)
  exact ⟨hp, lt_of_le_of_lt (le_max_left B 1) hlt, hle⟩

theorem computableInPolyTime_rwBertrandPrime :
    ComputableInPolyTime rwBertrandPrime encUnary encUnary := by
  polytime [rwBertrandPrime]

/-! ### 2. Ren–Williams tower parameters and termination arithmetic -/

/-- Fixed tower jump factor `β = 128 = 2 ^ 7`. -/
@[expose] def rwBeta : ℕ := 128

/-- Input length `n_r = 128 ^ r * n₀` at tower level `r`. -/
@[expose] def rwLen (n₀ r : ℕ) : ℕ := rwBeta ^ r * n₀

/-- `rwLen n₀ r` is always at least the base length `n₀`. -/
theorem rwLen_ge_self (n₀ r : ℕ) : n₀ ≤ rwLen n₀ r := by
  unfold rwLen
  exact Nat.le_mul_of_pos_left n₀ (Nat.one_le_pow r rwBeta (by decide))

/-- One tower step multiplies `rwLen` by `128`. -/
theorem rwLen_succ (n₀ r : ℕ) : rwLen n₀ (r + 1) = 128 * rwLen n₀ r := by
  unfold rwLen rwBeta
  rw [pow_succ']
  ring

/-- Half-table size `N_r = 2 ^ (n_r - 1)` at tower level `r`. -/
@[expose] def rwHalf (n₀ r : ℕ) : ℕ := 2 ^ (rwLen n₀ r - 1)

/-- Full truth-table size `M_r = 2 ^ n_r` at tower level `r`. -/
@[expose] def rwFull (n₀ r : ℕ) : ℕ := 2 ^ rwLen n₀ r

/-- Grid and field parameters for one level `r` of the Ren–Williams tower. -/
structure RWGridParams where
  /-- Input length `n_r = 128 ^ r * n₀`. -/
  n : ℕ
  /-- Half-table size `N_r = 2 ^ (n_r - 1)`. -/
  N : ℕ
  /-- Log grid side `e_r` (`h_r = 2 ^ e_r`). -/
  e : ℕ
  /-- Grid dimension `m_r`. -/
  m : ℕ
  /-- Subfields per digit (`e_r = qStep * w_{r-1}` for `r ≥ 1`, `1` for `r = 0`). -/
  qStep : ℕ
  /-- Single prime `p_r > PBound_r`. -/
  p : ℕ
  /-- Bit-width `w_r = p_r.size`. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Tuple unary encoding of `RWGridParams`. -/
enc_structure encRWGridParams : RWGridParams where
  n : encUnary, N : encUnary, e : encUnary, m : encUnary,
  qStep : encUnary, p : encUnary, w : encUnary

/-- Prime lower bound at grid side `h = 2 ^ e` and dimension `m`. -/
@[expose] def rwPrimeBound (h m : ℕ) : ℕ :=
  400 * (2 * m) ^ 3 * (4 * h + 1) ^ 3 + 4 * h + 10

/-- Next level grid parameters computed from previous level `prev` and next length `nNext`,
half-size `NNext`. -/
@[expose] def rwNextGridParams (prev : RWGridParams) (nNext NNext : ℕ) : RWGridParams :=
  let wPrev := max prev.w 1
  let qStep := (nNext + wPrev - 1) / wPrev
  let e := qStep * wPrev
  let h := 2 ^ e
  let m := 1 + (2 * prev.m + qStep - 1) / qStep
  let p := rwBertrandPrime (rwPrimeBound h m)
  ⟨nNext, NNext, e, m, qStep, p, p.size⟩

/-- Base level `r = 0` grid parameters from `n₀` and `N₀ = 2 ^ (n₀ - 1)`. -/
@[expose] def rwBaseGridParams (n₀ N₀ : ℕ) : RWGridParams :=
  let M₀ := 2 * N₀
  let e := n₀ + 2
  let h := 2 ^ e
  let m := (M₀ + e - 1) / e
  let p := rwBertrandPrime (rwPrimeBound h m)
  ⟨n₀, N₀, e, m, 1, p, p.size⟩

/-- Recursive grid parameters `rwGridParams n₀ r` at tower level `r`. -/
@[expose] def rwGridParams (n₀ : ℕ) : ℕ → RWGridParams
  | 0 => rwBaseGridParams n₀ (rwHalf n₀ 0)
  | r + 1 => rwNextGridParams (rwGridParams n₀ r) (rwLen n₀ (r + 1)) (rwHalf n₀ (r + 1))

/-- Total log-size `E_r = 2 * m_r * w_r + 2 * e_r` of the canonical level-`r` proof table
(strictly bounding the number of input bits of `Π_r` with power-of-2 padding). -/
@[expose] def rwProofBits (gp : RWGridParams) : ℕ :=
  2 * gp.m * gp.w + 2 * gp.e

private theorem rwPrimeBound_le_pow_eight {h m : ℕ} (hm : m ≤ h) (hh : 4000 ≤ h) :
    rwPrimeBound h m ≤ h ^ 8 := by
  unfold rwPrimeBound
  have h2m : (2 * m) ^ 3 ≤ (2 * h) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4h : (4 * h + 1) ^ 3 ≤ (5 * h) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hprod : 400 * (2 * m) ^ 3 * (4 * h + 1) ^ 3 ≤ 400000 * h ^ 6 := by
    have hmul := Nat.mul_le_mul h2m h4h
    calc 400 * (2 * m) ^ 3 * (4 * h + 1) ^ 3
        = 400 * ((2 * m) ^ 3 * (4 * h + 1) ^ 3) := by ring
      _ ≤ 400 * ((2 * h) ^ 3 * (5 * h) ^ 3) := Nat.mul_le_mul_left 400 hmul
      _ = 400000 * h ^ 6 := by ring
  have h400k : 400000 + 4 + 10 ≤ h ^ 2 :=
    Nat.le_trans (by norm_num) (Nat.pow_le_pow_left hh 2)
  have hh6 : 1 ≤ h ^ 6 := Nat.one_le_pow 6 h (by omega)
  have hh1 : h ≤ h ^ 6 := Nat.le_self_pow (by decide) h
  calc 400 * (2 * m) ^ 3 * (4 * h + 1) ^ 3 + 4 * h + 10
      ≤ 400000 * h ^ 6 + 4 * h ^ 6 + 10 * h ^ 6 := by omega
    _ = (400000 + 4 + 10) * h ^ 6 := by ring
    _ ≤ h ^ 2 * h ^ 6 := Nat.mul_le_mul_right _ h400k
    _ = h ^ 8 := by ring

private theorem rwBertrandPrime_size_le {e m : ℕ} (hm : m ≤ 2 ^ e) (he : 12 ≤ e) :
    (rwBertrandPrime (rwPrimeBound (2 ^ e) m)).size ≤ 9 * e := by
  set h := 2 ^ e
  set B := rwPrimeBound h m
  have hh_ge : 4000 ≤ h := by
    have h12 : 2 ^ 12 ≤ h := Nat.pow_le_pow_right two_pos he
    omega
  have hB_le : B ≤ h ^ 8 := rwPrimeBound_le_pow_eight hm hh_ge
  obtain ⟨-, -, hp2B⟩ := rwBertrandPrime_spec B
  have hB1 : max B 1 = B := Nat.max_eq_left (by
    unfold B rwPrimeBound
    omega)
  rw [hB1] at hp2B
  have h2h : 2 * h ^ 8 < h ^ 9 := by
    rw [show h ^ 9 = h * h ^ 8 from pow_succ' h 8]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have hh9 : h ^ 9 = 2 ^ (9 * e) := by
    dsimp only [h]
    rw [← pow_mul, mul_comm]
  exact Nat.size_le.2 (by omega)

/-- Every tower level's prime bit-width `w_r = p_r.size` is positive. -/
theorem rwGridParams_w_pos (n₀ r : ℕ) : 1 ≤ (rwGridParams n₀ r).w := by
  cases r with
  | zero =>
    dsimp only [rwGridParams, rwBaseGridParams]
    exact Nat.size_pos.2 (rwBertrandPrime_spec _).1.pos
  | succ r' =>
    dsimp only [rwGridParams, rwNextGridParams]
    exact Nat.size_pos.2 (rwBertrandPrime_spec _).1.pos

/-- The next-level log grid side `e` is at least `nNext`. -/
private theorem rwNextGridParams_le_e (prev : RWGridParams) (nNext NNext : ℕ) :
    nNext ≤ (rwNextGridParams prev nNext NNext).e := by
  dsimp only [rwNextGridParams]
  set wPrev := max prev.w 1
  have hwPrev_pos : 0 < wPrev := by
    dsimp only [wPrev]
    omega
  have hdm := Nat.div_add_mod (nNext + wPrev - 1) wPrev
  have hlt := Nat.mod_lt (nNext + wPrev - 1) hwPrev_pos
  have hcomm : wPrev * ((nNext + wPrev - 1) / wPrev) =
      ((nNext + wPrev - 1) / wPrev) * wPrev := Nat.mul_comm _ _
  omega

/-- The next-level log grid side `e` is at most `2 * nNext` whenever `max prev.w 1 ≤ nNext`. -/
theorem rwNextGridParams_e_le (prev : RWGridParams) {nNext NNext : ℕ}
    (hw : max prev.w 1 ≤ nNext) :
    (rwNextGridParams prev nNext NNext).e ≤ 2 * nNext := by
  dsimp only [rwNextGridParams]
  have hdiv : ((nNext + max prev.w 1 - 1) / max prev.w 1) * max prev.w 1 ≤
      nNext + max prev.w 1 - 1 := Nat.div_mul_le_self _ _
  omega

/-- Step bound `m_{r+1} * e_{r+1} ≤ 2 * m_r * max w_r 1 + 2 * e_{r+1}` for `rwNextGridParams`. -/
theorem rwNextGridParams_m_mul_e_le (prev : RWGridParams) (nNext NNext : ℕ) :
    (rwNextGridParams prev nNext NNext).m * (rwNextGridParams prev nNext NNext).e ≤
      2 * prev.m * max prev.w 1 + 2 * (rwNextGridParams prev nNext NNext).e := by
  dsimp only [rwNextGridParams]
  set wPrev := max prev.w 1
  set qStep := (nNext + wPrev - 1) / wPrev
  have hdiv : ((2 * prev.m + qStep - 1) / qStep) * qStep ≤ 2 * prev.m + qStep - 1 :=
    Nat.div_mul_le_self _ qStep
  have h1 : (1 + (2 * prev.m + qStep - 1) / qStep) * qStep ≤ 2 * prev.m + 2 * qStep := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc (1 + (2 * prev.m + qStep - 1) / qStep) * (qStep * wPrev)
      = ((1 + (2 * prev.m + qStep - 1) / qStep) * qStep) * wPrev := by ring
    _ ≤ (2 * prev.m + 2 * qStep) * wPrev := Nat.mul_le_mul_right wPrev h1
    _ = 2 * prev.m * wPrev + 2 * (qStep * wPrev) := by ring

/-- Key arithmetic invariants of `rwGridParams n₀ r` for `n₀ ≥ 16` and `r ≤ n₀`. -/
theorem rwGridParams_invariants {n₀ : ℕ} (hn₀ : 16 ≤ n₀) :
    ∀ r ≤ n₀,
      let gp := rwGridParams n₀ r
      gp.n = rwLen n₀ r ∧ gp.N = rwHalf n₀ r ∧
      gp.p.Prime ∧ rwPrimeBound (2 ^ gp.e) gp.m < gp.p ∧
      gp.n ≤ gp.e ∧ gp.e ≤ 2 * gp.n ∧
      1 ≤ gp.m ∧ gp.m ≤ 2 ^ gp.e ∧
      gp.w ≤ 9 * gp.e + 1 ∧
      2 * gp.m * gp.w ≤ 24 ^ (r + 1) * 2 ^ n₀ + 120 * rwBeta ^ r * n₀ := by
  intro r
  induction r with
  | zero =>
    intro _
    dsimp only [rwGridParams, rwBaseGridParams]
    set N₀ := rwHalf n₀ 0
    have hN₀ : N₀ = 2 ^ (n₀ - 1) := by simp [N₀, rwHalf, rwLen]
    have h2N : 2 * N₀ = 2 ^ n₀ := by
      rw [hN₀, ← pow_succ', Nat.sub_add_cancel (by omega)]
    set e := n₀ + 2
    set h := 2 ^ e
    set m := (2 * N₀ + e - 1) / e
    set B := rwPrimeBound h m
    set p := rwBertrandPrime B
    obtain ⟨hp, hBp, -⟩ := rwBertrandPrime_spec B
    have h2n_ge : n₀ + 2 ≤ 2 ^ n₀ :=
      Nat.le_induction (by norm_num) (fun k hk ih => by
        rw [pow_succ]
        omega) n₀ (by omega : 4 ≤ n₀)
    have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < e)).2 (by omega)
    have hm_le_M : m ≤ 2 ^ n₀ := by
      refine Nat.div_le_of_le_mul ?_
      have : 2 * 2 ^ n₀ ≤ e * 2 ^ n₀ := Nat.mul_le_mul_right _ (by omega)
      omega
    have hh_eq : h = 4 * 2 ^ n₀ := by
      dsimp only [h, e]
      rw [pow_add]
      ring
    have hm_le_h : m ≤ h := by omega
    have hw_le_9e : p.size ≤ 9 * e := rwBertrandPrime_size_le hm_le_h (by omega)
    have hmw : 2 * m * p.size ≤ 24 ^ (0 + 1) * 2 ^ n₀ + 120 * rwBeta ^ 0 * n₀ := by
      have hme : m * e ≤ 2 ^ n₀ + e := by
        have h1 : m * e ≤ 2 * N₀ + e - 1 := Nat.div_mul_le_self _ e
        omega
      have h2m_e : 2 * m * p.size ≤ 18 * (m * e) := by
        have := Nat.mul_le_mul_left (2 * m) hw_le_9e
        linarith
      calc 2 * m * p.size ≤ 18 * (m * e) := h2m_e
        _ ≤ 18 * (2 ^ n₀ + e) := Nat.mul_le_mul_left 18 hme
        _ ≤ 24 ^ (0 + 1) * 2 ^ n₀ + 120 * rwBeta ^ 0 * n₀ := by
          dsimp only [e]
          simp only [zero_add, pow_one, pow_zero, mul_one]
          omega
    exact ⟨by simp [rwLen], rfl, hp, hBp, by omega, by omega, hm1, hm_le_h, by omega, hmw⟩
  | succ r ih =>
    intro hr
    set prev := rwGridParams n₀ r
    obtain ⟨hn_p, -, -, -, -, he_hi_p, -, -, hw_p, hmw_p⟩ := ih (by omega)
    set nNext := rwLen n₀ (r + 1)
    set NNext := rwHalf n₀ (r + 1)
    set gp := rwNextGridParams prev nNext NNext
    have hprev_ge : 16 ≤ prev.n := hn_p ▸ hn₀.trans (rwLen_ge_self n₀ r)
    have hnNext_eq : nNext = 128 * prev.n := by
      rw [hn_p]
      exact rwLen_succ n₀ r
    have hwPrev_eq : max prev.w 1 = prev.w := Nat.max_eq_left (rwGridParams_w_pos n₀ r)
    have he_lo : nNext ≤ gp.e := rwNextGridParams_le_e prev nNext NNext
    have he_hi : gp.e ≤ 2 * nNext := rwNextGridParams_e_le prev (by omega)
    have hm_mul_e : gp.m * gp.e ≤ 2 * prev.m * prev.w + 2 * gp.e := by
      simpa only [hwPrev_eq] using rwNextGridParams_m_mul_e_le prev nNext NNext
    have h24_le : 24 ^ (r + 1) * 2 ^ n₀ ≤ 2 ^ nNext := by
      have h1 : 24 ^ (r + 1) ≤ (2 ^ 5) ^ (r + 1) := Nat.pow_le_pow_left (by decide) (r + 1)
      have h2 : (2 ^ 5) ^ (r + 1) * 2 ^ n₀ = 2 ^ (5 * (r + 1) + n₀) := by
        rw [← pow_mul, ← pow_add]
      have h3 : 5 * (r + 1) + n₀ ≤ nNext := by
        have hpow : r + 1 ≤ 128 ^ (r + 1) :=
          Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) (r + 1))
        have h128 : 128 ≤ 128 ^ (r + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 128) (Nat.succ_pos r)
        have hmul1 := Nat.mul_le_mul_left 5 hpow
        have hmul2 := Nat.mul_le_mul_right (n₀ - 5) h128
        calc 5 * (r + 1) + n₀ ≤ 128 ^ (r + 1) * 5 + 128 ^ (r + 1) * (n₀ - 5) := by omega
          _ = nNext := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
            rfl
      exact (Nat.mul_le_mul_right _ h1).trans (h2.symm ▸ Nat.pow_le_pow_right two_pos h3)
    have h120_le : 120 * rwBeta ^ r * n₀ ≤ 2 ^ nNext := by
      have h1 : 120 * rwBeta ^ r * n₀ ≤ nNext := by
        have hn_eq : nNext = 128 * (rwBeta ^ r * n₀) := rwLen_succ n₀ r
        rw [Nat.mul_assoc]
        omega
      exact h1.trans Nat.lt_two_pow_self.le
    have hm_le_h : gp.m ≤ 2 ^ gp.e := by
      have h2n_le_h : 2 ^ nNext ≤ 2 ^ gp.e := Nat.pow_le_pow_right two_pos he_lo
      have hme3 : gp.m * 16 ≤ 4 * 2 ^ gp.e + 2 * gp.e := by
        have h16 : gp.m * 16 ≤ gp.m * gp.e := Nat.mul_le_mul_left gp.m (by omega)
        omega
      have he_lt_h : gp.e ≤ 2 ^ gp.e := Nat.lt_two_pow_self.le
      omega
    have hp_spec : gp.p.Prime ∧ rwPrimeBound (2 ^ gp.e) gp.m < gp.p := by
      dsimp only [gp, rwNextGridParams]
      exact ⟨(rwBertrandPrime_spec _).1, (rwBertrandPrime_spec _).2.1⟩
    have hw_le_9e : gp.w ≤ 9 * gp.e := by
      have he12 : 12 ≤ gp.e := by omega
      dsimp only [gp, rwNextGridParams] at hm_le_h he12 ⊢
      exact rwBertrandPrime_size_le hm_le_h he12
    have hmw_next :
        2 * gp.m * gp.w ≤ 24 ^ (r + 1 + 1) * 2 ^ n₀ + 120 * rwBeta ^ (r + 1) * n₀ := by
      have h1 : 2 * gp.m * gp.w ≤ 18 * (gp.m * gp.e) :=
        calc 2 * gp.m * gp.w ≤ 2 * gp.m * (9 * gp.e) := Nat.mul_le_mul_left (2 * gp.m) hw_le_9e
          _ = 18 * (gp.m * gp.e) := by ring
      have hbp : rwBeta ^ (r + 1) = 128 * rwBeta ^ r := by
        rw [pow_succ']
        rfl
      have h6 : 18 * (120 * rwBeta ^ r * n₀) + 72 * (rwBeta ^ (r + 1) * n₀) ≤
          120 * rwBeta ^ (r + 1) * n₀ := by
        rw [hbp]
        ring_nf
        omega
      have h7 : 18 * (24 ^ (r + 1) * 2 ^ n₀) ≤ 24 ^ (r + 1 + 1) * 2 ^ n₀ := by
        rw [pow_succ']
        ring_nf
        omega
      have hn_def : nNext = rwBeta ^ (r + 1) * n₀ := rfl
      omega
    exact ⟨rfl, rfl, hp_spec.1, hp_spec.2, he_lo, he_hi, Nat.le_add_right 1 _, hm_le_h,
      hw_le_9e.trans (Nat.le_succ _), hmw_next⟩

/-- At the top level `r = n₀` (`n₀ ≥ 16`), the proof-table width term satisfies
`2 * m_{n₀} * w_{n₀} ≤ 144 * rwLen n₀ n₀`. -/
theorem rwGridParams_top_mw_le {n₀ : ℕ} (hn₀ : 16 ≤ n₀) :
    2 * (rwGridParams n₀ n₀).m * (rwGridParams n₀ n₀).w ≤ 144 * rwLen n₀ n₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmw⟩ := rwGridParams_invariants hn₀ n₀ le_rfl
  have h24 : 24 ^ (n₀ + 1) * 2 ^ n₀ ≤ 24 * rwLen n₀ n₀ := by
    calc 24 ^ (n₀ + 1) * 2 ^ n₀
        = 24 * 48 ^ n₀ := by
          rw [pow_succ', mul_assoc, ← mul_pow]
          norm_num
      _ ≤ 24 * (128 ^ n₀ * n₀) :=
          Nat.mul_le_mul_left 24
            ((Nat.pow_le_pow_left (by decide) n₀).trans (Nat.le_mul_of_pos_right _ (by omega)))
      _ = 24 * rwLen n₀ n₀ := rfl
  have h120 : 120 * rwBeta ^ n₀ * n₀ = 120 * rwLen n₀ n₀ := by
    unfold rwLen
    ring
  omega

/-- **Tower termination bound**: for every `n₀ ≥ 16`, at `r = n₀` the trivial synthesis size
`4 * 2 ^ (rwProofBits (rwGridParams n₀ n₀)) + 2` is bounded by `(rwFull n₀ (n₀ + 1)) ^ 5`. -/
theorem rwTower_termination {n₀ : ℕ} (hn₀ : 16 ≤ n₀) :
    4 * 2 ^ rwProofBits (rwGridParams n₀ n₀) + 2 ≤ (rwFull n₀ (n₀ + 1)) ^ 5 := by
  obtain ⟨hn, -, -, -, -, he_hi, -, -, -, -⟩ := rwGridParams_invariants hn₀ n₀ le_rfl
  set gp := rwGridParams n₀ n₀
  have hmw := rwGridParams_top_mw_le hn₀
  have hE3 : rwProofBits gp + 3 ≤ 640 * rwLen n₀ n₀ := by
    unfold rwProofBits
    have hpos : 1 ≤ rwLen n₀ n₀ := (by omega : 1 ≤ n₀).trans (rwLen_ge_self n₀ n₀)
    dsimp only [gp] at hn he_hi ⊢
    omega
  have hrhs : (rwFull n₀ (n₀ + 1)) ^ 5 = 2 ^ (640 * rwLen n₀ n₀) := by
    unfold rwFull
    rw [← pow_mul, rwLen_succ]
    congr 1
    ring
  rw [hrhs]
  calc 4 * 2 ^ rwProofBits gp + 2
      ≤ 8 * 2 ^ rwProofBits gp := by
        have := Nat.one_le_two_pow (n := rwProofBits gp)
        omega
    _ = 2 ^ (rwProofBits gp + 3) := by
      rw [pow_add]
      ring
    _ ≤ 2 ^ (640 * rwLen n₀ n₀) := Nat.pow_le_pow_right two_pos hE3

/-! ### 3. Exact-Lagrange lifting and `< p` slack-bit uniqueness -/

/-- **Slack-bit `< p_prev` uniqueness**: if `b, s : Fin w → ZMod p` are Boolean (`∈ {0, 1}`) and
satisfy `∑ 2^i b_i + 1 + ∑ 2^i s_i = p_prev` in `ZMod p` (with `2 * 2^w < p` and `p_prev < 2^w`),
then `v := ∑ 2^i b_i.val < p_prev` in `ℕ` AND `s_i` is uniquely determined as the binary digits of
`p_prev - 1 - v`. -/
theorem exact_lt_of_slack_eq {w p_prev p : ℕ} (hp_big : 2 * 2 ^ w < p) (hpv : p_prev < 2 ^ w)
    (b s : Fin w → ZMod p)
    (hb : ∀ i, b i = 0 ∨ b i = 1) (hs : ∀ i, s i = 0 ∨ s i = 1)
    (heq : (∑ i : Fin w, ((2 ^ i.val : ℕ) : ZMod p) * b i) + 1 +
        (∑ i : Fin w, ((2 ^ i.val : ℕ) : ZMod p) * s i) = (p_prev : ZMod p)) :
    bitsValNat b < p_prev ∧
      ∀ i : Fin w, s i = if (p_prev - 1 - bitsValNat b).testBit i.val then 1 else 0 := by
  have : Fact (1 < p) := ⟨by
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega⟩
  have : NeZero p := ⟨by omega⟩
  have hbits_eq (f : Fin w → ZMod p) (hf : ∀ i, f i = 0 ∨ f i = 1) :
      bitsValNat f = ∑ j : Fin w, (decide (f j = 1)).toNat * 2 ^ j.val :=
    Finset.sum_congr rfl fun j _ => by
      rcases hf j with h | h <;> simp [h, ZMod.val_one]
  have hlt (f : Fin w → ZMod p) (hf : ∀ i, f i = 0 ∨ f i = 1) : bitsValNat f < 2 ^ w := by
    rw [hbits_eq f hf]
    exact Nat.sum_injective_lt_two_pow univ Fin.val Fin.val_injective.injOn _ fun j _ => j.isLt
  have hcast (f : Fin w → ZMod p) (hf : ∀ i, f i = 0 ∨ f i = 1) :
      ((bitsValNat f : ℕ) : ZMod p) = ∑ i : Fin w, ((2 ^ i.val : ℕ) : ZMod p) * f i := by
    unfold bitsValNat
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hf i with h | h <;> simp [h, ZMod.val_one]
  have hnat_zmod : ((bitsValNat b + 1 + bitsValNat s : ℕ) : ZMod p) = (p_prev : ZMod p) := by
    push_cast
    rw [hcast b hb, hcast s hs]
    exact heq
  have hblt := hlt b hb
  have hslt := hlt s hs
  have hnat : bitsValNat b + 1 + bitsValNat s = p_prev := by
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hnat_zmod
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  refine ⟨by omega, fun i => ?_⟩
  have hs_eq : bitsValNat s = p_prev - 1 - bitsValNat b := by omega
  have htb : (p_prev - 1 - bitsValNat b).testBit i.val = decide (s i = 1) := by
    rw [← hs_eq, hbits_eq s hs, Bool.eq_iff_iff,
      Nat.testBit_sum_injective univ Fin.val Fin.val_injective.injOn]
    simp [← Fin.ext_iff]
  rw [htb]
  rcases hs i with h | h <;> simp [h]

/-- **Exact-Lagrange lifting lemma**:
suppose `p_prev` is prime with `D < p_prev`, `v : (Fin n → Fin p_prev) → ℕ` satisfies
`v x < p_prev`, and for every axis `a : Fin n` and point `x`, a natural quotient `q a x < Q_max`
satisfies the lifted Lagrange identity in `ZMod p`:
  `v x + q a x * p_prev = ∑ u : Fin (D + 1), λ(x_a, u) * v(update x a u)`
where `λ(z, u) = ((Lagrange.basis (range (D + 1)) Nat.cast u).eval (z : ZMod p_prev)).val < p_prev`
and `p_prev + Q_max * p_prev < p` and `(D + 1) * p_prev ^ 2 < p`.
Then:
1. `fun x => (v (fun i => ⟨(x i).val, ZMod.val_lt _⟩) : ZMod p_prev)` equals `MvPolynomial.eval · P`
   for some `P ∈ MvPolynomial.restrictDegree (Fin n) (ZMod p_prev) D`
   at **100% of points** `x : Fin n → ZMod p_prev`!
2. `q a x` is **100% uniquely determined** by `v`. -/
theorem exact_restrictDegree_of_lagrange_lift {n D p_prev Q_max p : ℕ}
    [Fact p_prev.Prime] (hDp : D < p_prev)
    (hp1 : p_prev + Q_max * p_prev < p) (hp2 : (D + 1) * p_prev * p_prev < p)
    (v : (Fin n → Fin p_prev) → ℕ) (hv : ∀ x, v x < p_prev)
    (q : Fin n → (Fin n → Fin p_prev) → ℕ) (hq : ∀ a x, q a x < Q_max)
    (hlift : ∀ (a : Fin n) (x : Fin n → Fin p_prev),
      ((v x : ZMod p) + (q a x : ZMod p) * (p_prev : ZMod p)) =
        ∑ u : Fin (D + 1),
          (((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
              (x a : ZMod p_prev)).val : ZMod p) *
            (v (Function.update x a ⟨u.val, by omega⟩) : ZMod p)) :
    (∃ P ∈ MvPolynomial.restrictDegree (Fin n) (ZMod p_prev) D,
      ∀ x : Fin n → ZMod p_prev,
        (v (fun i => ⟨(x i).val, ZMod.val_lt (x i)⟩) : ZMod p_prev) = MvPolynomial.eval x P) ∧
    (∀ a x, q a x =
      (∑ u : Fin (D + 1),
        ((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
          (x a : ZMod p_prev)).val * v (Function.update x a ⟨u.val,
              by omega⟩) - v x) / p_prev) := by
  have hpp : p_prev.Prime := Fact.out
  have hp_pos : 0 < p_prev := hpp.pos
  have : NeZero p_prev := ⟨hpp.ne_zero⟩
  have : NeZero p := ⟨by omega⟩
  -- First prove exact `ℕ`-equality at every `(a, x)`:
  have hnat_eq : ∀ (a : Fin n) (x : Fin n → Fin p_prev),
      v x + q a x * p_prev =
        ∑ u : Fin (D + 1),
          ((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
            (x a : ZMod p_prev)).val * v (Function.update x a ⟨u.val, by omega⟩) := by
    intro a x
    have hL_lt : v x + q a x * p_prev < p := by
      have h1 : q a x * p_prev ≤ Q_max * p_prev := Nat.mul_le_mul_right p_prev (hq a x).le
      have h2 := hv x
      omega
    have hR_lt : ∑ u : Fin (D + 1),
        ((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
          (x a : ZMod p_prev)).val * v (Function.update x a ⟨u.val, by omega⟩) < p := by
      have hle : ∑ u : Fin (D + 1),
          ((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
            (x a : ZMod p_prev)).val * v (Function.update x a ⟨u.val, by omega⟩) ≤
          ∑ _u : Fin (D + 1), p_prev * p_prev := by
        refine Finset.sum_le_sum fun u _ =>
          Nat.mul_le_mul (ZMod.val_lt _).le (hv _).le
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.mul_assoc] at hle
      omega
    have hzmod : ((v x + q a x * p_prev : ℕ) : ZMod p) =
        ((∑ u : Fin (D + 1),
          ((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
            (x a : ZMod p_prev)).val * v (Function.update x a ⟨u.val,
                by omega⟩) : ℕ) : ZMod p) := by
      push_cast
      exact hlift a x
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hzmod
    rwa [Nat.mod_eq_of_lt hL_lt, Nat.mod_eq_of_lt hR_lt] at hmod
  -- Reduce `hnat_eq` modulo `p_prev` to deduce `IsIndividualDeg D` on `ZMod p_prev`!
  let f : (Fin n → ZMod p_prev) → ZMod p_prev :=
    fun x => (v (fun i => ⟨(x i).val, ZMod.val_lt (x i)⟩) : ZMod p_prev)
  have hind : IsIndividualDeg D f := by
    intro x a
    let xf : Fin n → Fin p_prev := fun i => ⟨(x i).val, ZMod.val_lt (x i)⟩
    let P_line : Polynomial (ZMod p_prev) :=
      Lagrange.interpolate (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev))
        (fun u => (v (Function.update xf a ⟨u % p_prev, Nat.mod_lt _ hp_pos⟩) : ZMod p_prev))
    refine ⟨P_line, ?_, fun t => ?_⟩
    · have hinj : Set.InjOn (fun r : ℕ => (r : ZMod p_prev)) (range (D + 1) : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [coe_range, Set.mem_Iio] at hr₁ hr₂
        have hm := (ZMod.natCast_eq_natCast_iff' r₁ r₂ p_prev).mp heq
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      have hlt := Lagrange.degree_interpolate_lt (fun u =>
        (v (Function.update xf a ⟨u % p_prev, Nat.mod_lt _ hp_pos⟩) : ZMod p_prev)) hinj
      rw [card_range] at hlt
      by_cases hP0 : P_line = 0
      · simp [hP0]
      · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hlt)
    · let xft : Fin n → Fin p_prev := Function.update xf a ⟨t.val, ZMod.val_lt t⟩
      have hxft_eq : (fun i => ⟨(Function.update x a t i).val, ZMod.val_lt _⟩) = xft := by
        funext i
        by_cases hia : i = a
        · subst hia
          simp [xft]
        · simp [xft, xf, hia]
      have hmod := congrArg (Nat.cast : ℕ → ZMod p_prev) (hnat_eq a xft)
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
        Nat.cast_sum, ZMod.natCast_zmod_val] at hmod
      change Polynomial.eval t P_line = f (Function.update x a t)
      dsimp only [f, P_line]
      rw [hxft_eq, hmod, Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      have hxa : (xft a : ZMod p_prev) = t := by simp [xft]
      have hupd : Function.update xft a ⟨u.val, by omega⟩ =
          Function.update xf a ⟨u.val % p_prev, Nat.mod_lt _ hp_pos⟩ := by
        funext i
        by_cases hia : i = a
        · subst hia
          simp [xft, Nat.mod_eq_of_lt (by omega : u.val < p_prev)]
        · simp [xft, hia]
      rw [hxa, hupd, mul_comm]
  obtain ⟨P, hPdeg, hPeq⟩ := exists_mem_restrictDegree_of_isIndividualDeg hind
  refine ⟨⟨P, hPdeg, fun x => (hPeq x).symm⟩, fun a x => ?_⟩
  have h := hnat_eq a x
  rw [← h, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp_pos]

/-! ### 4. Coordinate-wise binary-halving GGM tree compression -/

/-- Active grid-index bijection `rwGGMActiveCoord e m ℓ idx` mapping `idx < 2 ^ (e * m - ℓ)` to
the corresponding active coordinate tuple at GGM layer `ℓ` (`0 ≤ ℓ ≤ e * m`). -/
@[expose] def rwGGMActiveCoord (e m ℓ idx : ℕ) : Fin m → Fin (2 ^ e) := fun i =>
  let q := ℓ / e
  let s := ℓ % e
  if i.val < q then ⟨0, Nat.two_pow_pos e⟩
  else if i.val = q then
    ⟨idx % 2 ^ (e - s),
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le e s))⟩
  else
    ⟨(idx / 2 ^ (e - s)) / (2 ^ e) ^ (i.val - q - 1) % 2 ^ e, Nat.mod_lt _ (Nat.two_pow_pos e)⟩

private theorem rwGGMActiveCoord_val (e m ℓ idx : ℕ) (i : Fin m) :
    (rwGGMActiveCoord e m ℓ idx i).val =
      if i.val < ℓ / e then 0
      else if i.val = ℓ / e then idx % 2 ^ (e - ℓ % e)
      else (idx / 2 ^ (e - ℓ % e)) / (2 ^ e) ^ (i.val - ℓ / e - 1) % 2 ^ e := by
  dsimp only [rwGGMActiveCoord]
  split_ifs <;> rfl

private theorem rwGGMActiveCoord_zero {e m idx : ℕ} :
    rwGGMActiveCoord e m 0 idx = radixDigits (2 ^ e) m idx (Nat.two_pow_pos e) := by
  funext i
  apply Fin.ext
  rw [rwGGMActiveCoord_val]
  dsimp only [radixDigits]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  by_cases hi0 : i.val = 0
  · rw [ite_eq_left hi0, hi0, pow_zero, Nat.div_one]
  · rw [ite_eq_right hi0, show i.val = (i.val - 1) + 1 by omega, pow_succ',
      Nat.div_div_eq_div_mul, Nat.add_sub_cancel]

private theorem rwGGMActiveCoord_succ_lt {e m ℓ k : ℕ} (i : Fin m) (hi : i.val < ℓ / e) :
    (rwGGMActiveCoord e m (ℓ + 1) k i).val = 0 := by
  rw [rwGGMActiveCoord_val, ite_eq_left (lt_of_lt_of_le hi (Nat.div_le_div_right (Nat.le_succ ℓ)))]

private theorem rwGGMActiveCoord_succ_diag_lt {e m ℓ k : ℕ} (he : 0 < e) (hq : ℓ / e < m) :
    (rwGGMActiveCoord e m (ℓ + 1) k ⟨ℓ / e, hq⟩).val < 2 ^ (e - (ℓ % e + 1)) := by
  rw [rwGGMActiveCoord_val]
  dsimp only [Fin.val_mk]
  set q := ℓ / e
  set s := ℓ % e
  have hs_lt : s < e := Nat.mod_lt ℓ he
  have hdm : e * q + s = ℓ := Nat.div_add_mod ℓ e
  by_cases hs1 : s + 1 < e
  · have hdiv1 : (ℓ + 1) / e = q := by
      rw [show ℓ + 1 = e * q + (s + 1) by linarith, Nat.mul_add_div he, Nat.div_eq_of_lt hs1,
        add_zero]
    have hmod1 : (ℓ + 1) % e = s + 1 := by
      rw [show ℓ + 1 = e * q + (s + 1) by linarith, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1]
    rw [hdiv1, hmod1, ite_eq_right (lt_irrefl q), ite_eq_left rfl]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · have hdiv1 : (ℓ + 1) / e = q + 1 := by
      have : s + 1 = e := by omega
      rw [show ℓ + 1 = e * (q + 1) by linarith, Nat.mul_div_cancel_left _ he]
    rw [hdiv1, ite_eq_left (by omega)]
    exact Nat.two_pow_pos _

private theorem rwGGMActiveCoord_step {e m ℓ k b : ℕ} (he : 0 < e) (hq : ℓ / e < m) (hb : b < 2)
    {v : Fin (2 ^ e)} (hv : v.val = 2 * (rwGGMActiveCoord e m (ℓ + 1) k ⟨ℓ / e, hq⟩).val + b) :
    Function.update (rwGGMActiveCoord e m (ℓ + 1) k) ⟨ℓ / e, hq⟩ v =
      rwGGMActiveCoord e m ℓ (2 * k + b) := by
  have hs_lt : ℓ % e < e := Nat.mod_lt ℓ he
  have hdm : e * (ℓ / e) + ℓ % e = ℓ := Nat.div_add_mod ℓ e
  have hdiv2 : (2 * k + b) / 2 = k := by omega
  funext i
  apply Fin.ext
  by_cases hs1 : ℓ % e + 1 < e
  · have hdiv1 : (ℓ + 1) / e = ℓ / e := by
      rw [show ℓ + 1 = e * (ℓ / e) + (ℓ % e + 1) by linarith, Nat.mul_add_div he,
        Nat.div_eq_of_lt hs1, add_zero]
    have hmod1 : (ℓ + 1) % e = ℓ % e + 1 := by
      rw [show ℓ + 1 = e * (ℓ / e) + (ℓ % e + 1) by linarith, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hs1]
    have hpow_es : 2 ^ (e - ℓ % e) = 2 * 2 ^ (e - (ℓ % e + 1)) := by
      rw [show e - ℓ % e = (e - (ℓ % e + 1)) + 1 by omega, pow_succ']
    by_cases hiq : i = ⟨ℓ / e, hq⟩
    · subst hiq
      rw [Function.update_self, hv, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1, hmod1]
      simp only [lt_irrefl, ↓reduceIte, hpow_es]
      have hd := Nat.div_add_mod k (2 ^ (e - (ℓ % e + 1)))
      have hm := Nat.mod_lt k (Nat.two_pow_pos (e - (ℓ % e + 1)))
      have hdecomp : 2 * k + b =
          (2 * (k % 2 ^ (e - (ℓ % e + 1))) + b) +
            (2 * 2 ^ (e - (ℓ % e + 1))) * (k / 2 ^ (e - (ℓ % e + 1))) := by
        linarith
      conv_rhs => rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Function.update_of_ne hiq, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1, hmod1]
      have hne : i.val ≠ ℓ / e := fun h => hiq (Fin.ext h)
      by_cases hlt : i.val < ℓ / e
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, hne, ↓reduceIte, hpow_es, ← Nat.div_div_eq_div_mul, hdiv2]
  · have hse : ℓ % e + 1 = e := by omega
    have hes1 : e - ℓ % e = 1 := by omega
    have hdiv1 : (ℓ + 1) / e = ℓ / e + 1 := by
      rw [show ℓ + 1 = e * (ℓ / e + 1) by linarith, Nat.mul_div_cancel_left _ he]
    have hmod1 : (ℓ + 1) % e = 0 := by
      rw [show ℓ + 1 = e * (ℓ / e + 1) by linarith, Nat.mul_mod_right]
    by_cases hiq : i = ⟨ℓ / e, hq⟩
    · subst hiq
      rw [Function.update_self, hv, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1]
      simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, hes1, pow_one]
      omega
    · rw [Function.update_of_ne hiq, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1, hmod1]
      have hne : i.val ≠ ℓ / e := fun h => hiq (Fin.ext h)
      by_cases hlt : i.val < ℓ / e
      · simp only [hlt, show i.val < ℓ / e + 1 by omega, ↓reduceIte]
      · simp only [show ¬ i.val < ℓ / e + 1 by omega, hlt, hne, ↓reduceIte, Nat.sub_zero, hes1,
          pow_one, hdiv2]
        by_cases hiq1 : i.val = ℓ / e + 1
        · rw [ite_eq_left hiq1, show i.val - ℓ / e - 1 = 0 by omega, pow_zero, Nat.div_one]
        · rw [ite_eq_right hiq1, show i.val - ℓ / e - 1 = (i.val - (ℓ / e + 1) - 1) + 1 by omega,
            pow_succ', ← Nat.div_div_eq_div_mul]

/-- **Coordinate-wise binary-halving GGM compression**:
if `e * m` layers of `2 ^ p`-bit blocks `L ℓ : (Fin m → Fin (2 ^ e)) → BitString (2 ^ p)` satisfy
the carry-free single-coordinate halving recurrence at layer `ℓ = q * e + s`:
  `G (L (ℓ + 1) k) = L ℓ (k[q := 2 * k_q]) ++ L ℓ (k[q := 2 * k_q + 1])`
on active coordinates (`k_i = 0` for `i < q` and `k_q < 2 ^ (e - s - 1)`),
then the `(p + e * m)`-input truth table `L 0` has a De Morgan circuit of size at most
`2 + (e * m) * (G.size + 4 * 2 ^ p) + 4 * 2 ^ p`. -/
theorem exists_circuit_of_ggmCoord_layers {p e m : ℕ} (he : 0 < e)
    (G : Circuit signature (2 ^ p) (2 ^ p + 2 ^ p))
    (L : ℕ → (Fin m → Fin (2 ^ e)) → BitString (2 ^ p))
    (hstep : ∀ ℓ < e * m,
      let q := ℓ / e
      let s := ℓ % e
      ∀ k : Fin m → Fin (2 ^ e),
        (∀ i : Fin m, i.val < q → (k i).val = 0) →
        (hq : q < m) →
        (hkq : (k ⟨q, hq⟩).val < 2 ^ (e - (s + 1))) →
        G.eval interpretation (L (ℓ + 1) k) =
          Fin.append
            (L ℓ (Function.update k ⟨q, hq⟩ ⟨2 * (k ⟨q, hq⟩).val, by
              have hmod : ℓ % e < e := Nat.mod_lt ℓ he
              have h1 : e - ℓ % e = (e - (ℓ % e + 1)) + 1 := by omega
              have h2 : 2 * (k ⟨q, hq⟩).val < 2 ^ (e - ℓ % e) := by
                rw [h1, pow_succ']
                dsimp only [s] at hkq
                omega
              exact h2.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le e _))⟩))
            (L ℓ (Function.update k ⟨q, hq⟩ ⟨2 * (k ⟨q, hq⟩).val + 1, by
              have hmod : ℓ % e < e := Nat.mod_lt ℓ he
              have h1 : e - ℓ % e = (e - (ℓ % e + 1)) + 1 := by omega
              have h2 : 2 * (k ⟨q, hq⟩).val + 1 < 2 ^ (e - ℓ % e) := by
                rw [h1, pow_succ']
                dsimp only [s] at hkq
                omega
              exact h2.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le e _))⟩))) :
    ∃ C : Circuit signature (p + e * m) 1,
      C.size ≤ 2 + (e * m) * (G.size + 4 * 2 ^ p) + 4 * 2 ^ p ∧
      ∀ (xLow : BitString p) (xHigh : BitString (e * m)),
        C.eval interpretation (Fin.append xLow xHigh) 0 =
          L 0 (radixDigits (2 ^ e) m (BitString.equivFin (e * m) xHigh).val (Nat.two_pow_pos e))
            (BitString.equivFin p xLow) := by
  let blocks (ℓ idx : ℕ) : BitString (2 ^ p) := L ℓ (rwGGMActiveCoord e m ℓ idx)
  have hblocks_step : ∀ ℓ < e * m, ∀ k < 2 ^ (e * m - (ℓ + 1)),
      G.eval interpretation (blocks (ℓ + 1) k) =
        Fin.append (blocks ℓ (2 * k)) (blocks ℓ (2 * k + 1)) := by
    intro ℓ hℓ k _
    have hq_lt : ℓ / e < m := (Nat.div_lt_iff_lt_mul he).2 (Nat.mul_comm e m ▸ hℓ)
    have hst := hstep ℓ hℓ (rwGGMActiveCoord e m (ℓ + 1) k)
      (fun i hi => rwGGMActiveCoord_succ_lt i hi) hq_lt (rwGGMActiveCoord_succ_diag_lt he hq_lt)
    dsimp only [blocks]
    rw [hst]
    congr 1
    · congr 1
      exact rwGGMActiveCoord_step (k := k) (b := 0) he hq_lt (by decide) rfl
    · congr 1
      exact rwGGMActiveCoord_step (k := k) (b := 1) he hq_lt (by decide) rfl
  obtain ⟨C, hCsz, hCev⟩ := exists_circuit_of_ggm_layers G blocks hblocks_step
  refine ⟨C, hCsz, fun xLow xHigh => ?_⟩
  rw [hCev xLow xHigh]
  dsimp only [blocks]
  rw [rwGGMActiveCoord_zero]

/-! ### 5. Polynomial-time computability of tower parameters -/

/-- Total unary-polytime field components for `rwNextGridParamsCap`. -/
private def rwNextQStep (prev : RWGridParams) (nNext : ℕ) : ℕ :=
  (nNext + max prev.w 1 - 1) / max prev.w 1

/-- Next-level bit-width `e_{r+1} = qStep * max w_r 1`. -/
private def rwNextE (prev : RWGridParams) (nNext : ℕ) : ℕ :=
  rwNextQStep prev nNext * max prev.w 1

/-- Capped next-level grid side `min (4 * (N_{r+1} + 1) ^ 2) (2 ^ e_{r+1})`. -/
private def rwNextHCap (prev : RWGridParams) (nNext NNext : ℕ) : ℕ :=
  min (4 * (NNext + 1) ^ 2) (2 ^ rwNextE prev nNext)

/-- Next-level grid dimension `m_{r+1}`. -/
private def rwNextM (prev : RWGridParams) (nNext : ℕ) : ℕ :=
  1 + (2 * prev.m + rwNextQStep prev nNext - 1) / rwNextQStep prev nNext

/-- Capped next-level Bertrand prime `p_{r+1}`. -/
private def rwNextPCap (prev : RWGridParams) (nNext NNext : ℕ) : ℕ :=
  rwBertrandPrime (rwPrimeBound (rwNextHCap prev nNext NNext) (rwNextM prev nNext))

/-- Total unary-polytime step `rwNextGridParamsCap` capping `h = min (4 * (NNext + 1) ^ 2) (2 ^ e)`,
agreeing identically with `rwNextGridParams` on all valid tower steps. -/
def rwNextGridParamsCap (prev : RWGridParams) (nNext NNext : ℕ) : RWGridParams :=
  ⟨nNext, NNext, rwNextE prev nNext, rwNextM prev nNext, rwNextQStep prev nNext,
    rwNextPCap prev nNext NNext, (rwNextPCap prev nNext NNext).size⟩

theorem rwNextGridParamsCap_eq {prev : RWGridParams} {nNext NNext : ℕ}
    (hN : 2 * NNext = 2 ^ nNext)
    (he : ((nNext + max prev.w 1 - 1) / max prev.w 1) * max prev.w 1 ≤ 2 * nNext) :
    rwNextGridParamsCap prev nNext NNext = rwNextGridParams prev nNext NNext := by
  unfold rwNextGridParamsCap rwNextPCap rwNextHCap rwNextM rwNextE rwNextQStep rwNextGridParams
  dsimp only
  have hle : 2 ^ (((nNext + max prev.w 1 - 1) / max prev.w 1) * max prev.w 1) ≤
      4 * (NNext + 1) ^ 2 := by
    calc 2 ^ (((nNext + max prev.w 1 - 1) / max prev.w 1) * max prev.w 1)
        ≤ 2 ^ (2 * nNext) := Nat.pow_le_pow_right two_pos he
      _ = (2 ^ nNext) ^ 2 := by rw [pow_mul']
      _ = (2 * NNext) ^ 2 := by rw [hN]
      _ ≤ 4 * (NNext + 1) ^ 2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ _) 2)
  rw [Nat.min_eq_right hle]

/-- Base level `r = 0` capped grid parameters agreeing identically with `rwBaseGridParams` when
`2 * N₀ = 2 ^ n₀`. -/
def rwBaseGridParamsCap (n₀ N₀ : ℕ) : RWGridParams :=
  let M₀ := 2 * N₀
  let e := n₀ + 2
  let h := 4 * M₀
  let m := (M₀ + e - 1) / e
  let p := rwBertrandPrime (rwPrimeBound h m)
  ⟨n₀, N₀, e, m, 1, p, p.size⟩

theorem rwBaseGridParamsCap_eq {n₀ N₀ : ℕ} (hN : 2 * N₀ = 2 ^ n₀) :
    rwBaseGridParamsCap n₀ N₀ = rwBaseGridParams n₀ N₀ := by
  unfold rwBaseGridParamsCap rwBaseGridParams
  dsimp only
  have hh : 4 * (2 * N₀) = 2 ^ (n₀ + 2) := by
    rw [hN, pow_add]
    ring
  rw [hh]

private theorem rwPrimeBound_pt {α : Type} {enc : α ↪ List Bool} {h m : α → ℕ}
    (hh : ComputableInPolyTime h enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => rwPrimeBound (h x) (m x)) enc encUnary := by
  polytime [rwPrimeBound]

private theorem unary_size_of {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => (f x).size) enc encUnary := by
  have _ : ComputableInPolyTime f enc encNat := by polytime
  polytime

attribute [local fun_prop] rwPrimeBound_pt unary_size_of computableInPolyTime_rwBertrandPrime

theorem computableInPolyTime_rwBaseGridParamsCap :
    ComputableInPolyTime (fun q : ℕ × ℕ => rwBaseGridParamsCap q.1 q.2)
      (encProd encUnary encUnary) encRWGridParams := by
  polytime [rwBaseGridParamsCap]

theorem computableInPolyTime_rwNextGridParamsCap :
    ComputableInPolyTime
      (fun q : RWGridParams × (ℕ × ℕ) => rwNextGridParamsCap q.1 q.2.1 q.2.2)
      (encProd encRWGridParams (encProd encUnary encUnary)) encRWGridParams := by
  polytime [rwNextGridParamsCap, rwNextPCap, rwNextHCap, rwNextM, rwNextE, rwNextQStep]

end Cslib.Complexity.RenWilliams
