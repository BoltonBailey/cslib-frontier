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
open Cslib.ForMathlib.Nat (sum_injective_lt_two_pow testBit_sum_injective)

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
  have hsum : A.card + (univ.filter fun u : Fin B → Bool => good u = false).card = 2 ^ B := by
    simpa [A, Bool.not_eq_true] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin B → Bool))) (good · = true)
  have hA_le : (A.card : ℝ) ≤ (1 - α) * (2 : ℝ) ^ B := by
    have : (A.card : ℝ) + ((univ.filter fun u : Fin B → Bool => good u = false).card : ℝ) =
        (2 : ℝ) ^ B := by exact_mod_cast hsum
    linarith
  have hprod_card :
      (univ.filter fun U : Fin R → Fin B → Bool => ∀ s, good (U s) = true).card = A.card ^ R := by
    rw [show (univ.filter fun U : Fin R → Fin B → Bool => ∀ s, good (U s) = true) =
        Fintype.piFinset fun _ : Fin R => A from
          Finset.ext fun U => by simp [A, Fintype.mem_piFinset]]
    simp
  rw [hprod_card]
  have h1 : (A.card : ℝ) ^ R ≤ (1 - α) ^ R * (2 : ℝ) ^ (R * B) := by
    simpa only [mul_pow, ← pow_mul, mul_comm B R] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le R
  have hbern := Cslib.one_sub_pow_mul_one_add_mul_le_one hα0.le hα1 R
  have h3 : (3 : ℝ) * (1 - α) ^ R ≤ 1 := by
    nlinarith [pow_nonneg (show 0 ≤ 1 - α by linarith) R]
  exact_mod_cast (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (R * B) by positivity] :
    (3 : ℝ) * (A.card : ℝ) ^ R ≤ (2 : ℝ) ^ (R * B))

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
  have hfiber (a : ZMod p) :
      q ≤ (univ.filter fun u : Fin W → Bool =>
        ((BitString.equivFin W u : ℕ) : ZMod p) = a).card := by
    have hdiv : p * q + 2 ^ W % p = 2 ^ W := Nat.div_add_mod (2 ^ W) p
    let f : Fin q → Fin W → Bool := fun k => (BitString.equivFin W).symm
      ⟨k.val * p + a.val, by
        have hmul := Nat.mul_le_mul_right p k.isLt
        rw [Nat.add_one_mul, Nat.mul_comm q p] at hmul
        have := ZMod.val_lt a
        omega⟩
    simpa using (card_image_of_injective (f := f) univ fun k₁ k₂ h =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel
        (congrArg Fin.val ((BitString.equivFin W).symm.injective h))))).symm.trans_le
      (card_le_card (image_subset_iff.mpr fun k _ => by simp [f]))
  have hcard_nat : S.card * q ^ n ≤
      (univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) ∈ S).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    refine (by rw [sum_const, smul_eq_mul] : S.card * q ^ n = ∑ _z ∈ S, q ^ n).trans_le
      (sum_le_sum fun z _ => ?_)
    rw [show (univ.filter fun U : Fin n → Fin W → Bool =>
        (fun i => ((BitString.equivFin W (U i) : ℕ) : ZMod p)) = z) =
        Fintype.piFinset fun i : Fin n =>
          univ.filter fun u : Fin W → Bool => ((BitString.equivFin W u : ℕ) : ZMod p) = z i
        from Finset.ext fun U => by simp [Fintype.mem_piFinset, funext_iff],
      Fintype.card_piFinset]
    exact (by simp : q ^ n = ∏ _i : Fin n, q).trans_le (by
      gcongr
      exact hfiber _)
  have hpow_lb : (3 / 4 : ℝ) ≤ (((q : ℝ) * (p : ℝ)) / (2 : ℝ) ^ W) ^ n := by
    rcases n with _ | n
    · norm_num
    · have h2W : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
      have hx : ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / 2 ^ W) ≤ 1 / 4 := by
        rw [← mul_div_assoc, div_le_iff₀ h2W]
        linarith [show 4 * ((n + 1 : ℕ) : ℝ) * p ≤ (2 : ℝ) ^ W by exact_mod_cast hW]
      have hqp : 1 - (p : ℝ) / 2 ^ W ≤ ((q : ℝ) * p) / 2 ^ W := by
        rw [le_div_iff₀ h2W, sub_mul, one_mul, div_mul_cancel₀ _ h2W.ne']
        linarith [show (p : ℝ) * q + (2 ^ W % p : ℕ) = (2 : ℝ) ^ W by
            exact_mod_cast Nat.div_add_mod (2 ^ W) p,
          show ((2 ^ W % p : ℕ) : ℝ) ≤ p by exact_mod_cast (Nat.mod_lt (2 ^ W) hp).le]
      have hx1 : (p : ℝ) / 2 ^ W ≤ 1 := by
        nlinarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n]
      calc (3 / 4 : ℝ) ≤ 1 - ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / 2 ^ W) := by linarith
        _ ≤ (1 - (p : ℝ) / 2 ^ W) ^ (n + 1) := by
            simpa [sub_eq_add_neg, mul_neg] using
              one_add_mul_le_pow (a := -((p : ℝ) / 2 ^ W)) (by linarith) (n + 1)
        _ ≤ (((q : ℝ) * p) / 2 ^ W) ^ (n + 1) := pow_le_pow_left₀ (by linarith) hqp _
  calc (3 / 4 : ℝ) * ((S.card : ℝ) / (p : ℝ) ^ n) * (2 : ℝ) ^ (n * W)
      ≤ (((q : ℝ) * (p : ℝ)) / (2 : ℝ) ^ W) ^ n * ((S.card : ℝ) / (p : ℝ) ^ n) *
          (2 : ℝ) ^ (n * W) := by gcongr
    _ = (S.card : ℝ) * (q : ℝ) ^ n := by
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp
        rw [mul_comm n W, pow_mul, div_pow, mul_pow]
        field_simp
    _ ≤ _ := by exact_mod_cast hcard_nat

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

private theorem rwBertrandPrime_size_le {e m : ℕ} (hm : m ≤ 2 ^ e) (he : 12 ≤ e) :
    (rwBertrandPrime (rwPrimeBound (2 ^ e) m)).size ≤ 9 * e := by
  set h := 2 ^ e
  have hh : 4000 ≤ h := (by decide : 4000 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right two_pos he)
  have hB : rwPrimeBound h m ≤ h ^ 8 := by
    unfold rwPrimeBound
    have hprod : 400 * (2 * m) ^ 3 * (4 * h + 1) ^ 3 ≤ 400000 * h ^ 6 := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 400
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 * m ≤ 2 * h) 3)
        (Nat.pow_le_pow_left (by omega : 4 * h + 1 ≤ 5 * h) 3))).trans_eq (by ring)
    have h6 : h ≤ h ^ 6 := Nat.le_self_pow (by decide) h
    have hsq : 400014 * h ^ 6 ≤ h ^ 8 :=
      (Nat.mul_le_mul_right _ ((by decide : 400014 ≤ 4000 ^ 2).trans
        (Nat.pow_le_pow_left hh 2))).trans_eq (by ring)
    omega
  obtain ⟨-, -, hp⟩ := rwBertrandPrime_spec (rwPrimeBound h m)
  have hB1 : 1 ≤ rwPrimeBound h m := Nat.le_add_left _ _ |>.trans' (by decide : 1 ≤ 10)
  rw [Nat.max_eq_left hB1] at hp
  have hh9 : 2 ^ (9 * e) = h * h ^ 8 := by
    dsimp only [h]
    rw [← pow_succ', ← pow_mul, mul_comm]
  exact Nat.size_le.2 (by nlinarith [Nat.pow_pos (show 0 < h by omega) (n := 8)])

/-- Every tower level's prime bit-width `w_r = p_r.size` is positive. -/
theorem rwGridParams_w_pos (n₀ r : ℕ) : 1 ≤ (rwGridParams n₀ r).w := by
  cases r <;> dsimp only [rwGridParams, rwBaseGridParams, rwNextGridParams] <;>
    exact Nat.size_pos.2 (rwBertrandPrime_spec _).1.pos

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
  have hdiv := Nat.div_mul_le_self (2 * prev.m + qStep - 1) qStep
  have h1 : (1 + (2 * prev.m + qStep - 1) / qStep) * qStep ≤ 2 * prev.m + 2 * qStep := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  nlinarith [Nat.mul_le_mul_right wPrev h1]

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
    have h2N : 2 * rwHalf n₀ 0 = 2 ^ n₀ := by
      rw [rwHalf, rwLen, pow_zero, one_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hlt : n₀ - 1 < rwHalf n₀ 0 := by
      simpa [rwHalf, rwLen] using Nat.lt_two_pow_self (n := n₀ - 1)
    set e := n₀ + 2
    set m := (2 * rwHalf n₀ 0 + e - 1) / e
    obtain ⟨hp, hBp, -⟩ := rwBertrandPrime_spec (rwPrimeBound (2 ^ e) m)
    have hh_eq : 2 ^ e = 4 * 2 ^ n₀ := by
      rw [show e = n₀ + 2 from rfl, pow_add, show 2 ^ 2 = 4 from rfl, mul_comm]
    have hm_le_h : m ≤ 2 ^ e := (Nat.div_le_self _ _).trans (by omega)
    have hw := rwBertrandPrime_size_le hm_le_h (by omega)
    have hdiv : m * e ≤ 2 * rwHalf n₀ 0 + e - 1 := Nat.div_mul_le_self _ e
    have hme : m * e ≤ 2 ^ n₀ + e := by omega
    refine ⟨by simp [rwLen], rfl, hp, hBp, by omega, by omega, Nat.div_pos (by omega) (by omega),
      hm_le_h, hw.trans (Nat.le_succ _), ?_⟩
    simp only [zero_add, pow_one, pow_zero, mul_one]
    linarith [Nat.mul_le_mul_left (2 * m) hw, show e = n₀ + 2 from rfl]
  | succ r ih =>
    intro hr
    set prev := rwGridParams n₀ r
    obtain ⟨hn_p, -, -, -, -, he_hi_p, -, -, hw_p, hmw_p⟩ := ih (by omega)
    set nNext := rwLen n₀ (r + 1)
    set gp := rwNextGridParams prev nNext (rwHalf n₀ (r + 1))
    have hprev_ge : n₀ ≤ prev.n := hn_p ▸ rwLen_ge_self n₀ r
    have hnNext_eq : nNext = 128 * prev.n := hn_p ▸ rwLen_succ n₀ r
    have he_lo : nNext ≤ gp.e := by
      dsimp only [gp, rwNextGridParams]
      have hdm := Nat.div_add_mod (nNext + max prev.w 1 - 1) (max prev.w 1)
      have hlt := Nat.mod_lt (nNext + max prev.w 1 - 1) (by omega : 0 < max prev.w 1)
      rw [Nat.mul_comm] at hdm
      omega
    have he_hi : gp.e ≤ 2 * nNext := rwNextGridParams_e_le prev (by omega)
    have hm_mul_e : gp.m * gp.e ≤ 2 * prev.m * prev.w + 2 * gp.e :=
      Nat.max_eq_left (rwGridParams_w_pos n₀ r) ▸
        rwNextGridParams_m_mul_e_le prev nNext (rwHalf n₀ (r + 1))
    have hm_le_h : gp.m ≤ 2 ^ gp.e := by
      have h24 : 24 ^ (r + 1) * 2 ^ n₀ ≤ 2 ^ nNext :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 24 ≤ 2 ^ 5) _)).trans <| by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right two_pos (by omega)
      have h120 : 120 * rwBeta ^ r * n₀ ≤ 2 ^ nNext :=
        (by nlinarith [show nNext = 128 * (rwBeta ^ r * n₀) from rwLen_succ n₀ r] : _ ≤ nNext).trans
          Nat.lt_two_pow_self.le
      have := Nat.pow_le_pow_right two_pos he_lo
      have := Nat.mul_le_mul_left gp.m (by omega : 16 ≤ gp.e)
      have := Nat.lt_two_pow_self (n := gp.e)
      omega
    obtain ⟨hp1, hp2, hw_le_9e⟩ :
        gp.p.Prime ∧ rwPrimeBound (2 ^ gp.e) gp.m < gp.p ∧ gp.w ≤ 9 * gp.e := by
      have he12 : 12 ≤ gp.e := by omega
      dsimp only [gp, rwNextGridParams] at hm_le_h he12 ⊢
      obtain ⟨hp1, hp2, -⟩ := rwBertrandPrime_spec _
      exact ⟨hp1, hp2, rwBertrandPrime_size_le hm_le_h he12⟩
    refine ⟨rfl, rfl, hp1, hp2, he_lo, he_hi, Nat.le_add_right 1 _, hm_le_h,
      hw_le_9e.trans (Nat.le_succ _), ?_⟩
    have hcomb : 18 * (24 ^ (r + 1) * 2 ^ n₀ + 120 * rwBeta ^ r * n₀ + 4 * nNext) ≤
        24 ^ (r + 1 + 1) * 2 ^ n₀ + 120 * rwBeta ^ (r + 1) * n₀ := by
      rw [pow_succ' 24, pow_succ' rwBeta, hnNext_eq, hn_p, rwLen, rwBeta]
      ring_nf
      omega
    change 2 * gp.m * gp.w ≤ _
    linarith [Nat.mul_le_mul_left (2 * gp.m) hw_le_9e]

/-- At the top level `r = n₀` (`n₀ ≥ 16`), the proof-table width term satisfies
`2 * m_{n₀} * w_{n₀} ≤ 144 * rwLen n₀ n₀`. -/
theorem rwGridParams_top_mw_le {n₀ : ℕ} (hn₀ : 16 ≤ n₀) :
    2 * (rwGridParams n₀ n₀).m * (rwGridParams n₀ n₀).w ≤ 144 * rwLen n₀ n₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmw⟩ := rwGridParams_invariants hn₀ n₀ le_rfl
  have h24 : 24 ^ (n₀ + 1) * 2 ^ n₀ ≤ 24 * rwLen n₀ n₀ := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left 24
      ((Nat.pow_le_pow_left (by decide) n₀).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have h120 : 120 * rwBeta ^ n₀ * n₀ = 120 * rwLen n₀ n₀ := by
    unfold rwLen
    ring
  omega

/-- **Tower termination bound**: for every `n₀ ≥ 16`, at `r = n₀` the trivial synthesis size
`4 * 2 ^ (rwProofBits (rwGridParams n₀ n₀)) + 2` is bounded by `(rwFull n₀ (n₀ + 1)) ^ 5`. -/
theorem rwTower_termination {n₀ : ℕ} (hn₀ : 16 ≤ n₀) :
    4 * 2 ^ rwProofBits (rwGridParams n₀ n₀) + 2 ≤ (rwFull n₀ (n₀ + 1)) ^ 5 := by
  obtain ⟨hn, -, -, -, -, he_hi, -, -, -, -⟩ := rwGridParams_invariants hn₀ n₀ le_rfl
  have hmw := rwGridParams_top_mw_le hn₀
  have hpos : 1 ≤ rwLen n₀ n₀ := (by omega : 1 ≤ n₀).trans (rwLen_ge_self n₀ n₀)
  calc 4 * 2 ^ rwProofBits (rwGridParams n₀ n₀) + 2
      ≤ 2 ^ (rwProofBits (rwGridParams n₀ n₀) + 3) := by
        have := Nat.one_le_two_pow (n := rwProofBits (rwGridParams n₀ n₀))
        rw [pow_add]
        omega
    _ ≤ (rwFull n₀ (n₀ + 1)) ^ 5 := by
        rw [rwFull, ← pow_mul, rwLen_succ]
        refine Nat.pow_le_pow_right two_pos ?_
        unfold rwProofBits
        omega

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
  have : Fact (1 < p) := ⟨(Nat.one_le_two_pow (n := w)).trans_lt (by omega)⟩
  have : NeZero p := ⟨by omega⟩
  have hbits_eq (f : Fin w → ZMod p) (hf : ∀ i, f i = 0 ∨ f i = 1) :
      bitsValNat f = ∑ j : Fin w, (decide (f j = 1)).toNat * 2 ^ j.val :=
    Finset.sum_congr rfl fun j _ => by rcases hf j with h | h <;> simp [h, ZMod.val_one]
  have hlt (f : Fin w → ZMod p) (hf : ∀ i, f i = 0 ∨ f i = 1) : bitsValNat f < 2 ^ w :=
    hbits_eq f hf ▸ sum_injective_lt_two_pow univ Fin.val Fin.val_injective.injOn _ fun j _ =>
      j.isLt
  have hnat : bitsValNat b + 1 + bitsValNat s = p_prev := by
    have hz : ((bitsValNat b + 1 + bitsValNat s : ℕ) : ZMod p) = (p_prev : ZMod p) := by
      simpa only [bitsValNat, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul,
        ZMod.natCast_zmod_val, mul_comm] using heq
    have := hlt b hb
    have := hlt s hs
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  refine ⟨by omega, fun i => ?_⟩
  have htb : (p_prev - 1 - bitsValNat b).testBit i.val = decide (s i = 1) := by
    rw [show p_prev - 1 - bitsValNat b = bitsValNat s by omega, hbits_eq s hs,
      Bool.eq_iff_iff, testBit_sum_injective univ Fin.val Fin.val_injective.injOn]
    simp [← Fin.ext_iff]
  rcases hs i with h | h <;> simp [htb, h]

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
  have hp_pos : 0 < p_prev := (Fact.out : p_prev.Prime).pos
  have : NeZero p_prev := ⟨hp_pos.ne'⟩
  have : NeZero p := ⟨by omega⟩
  have hnat_eq (a : Fin n) (x : Fin n → Fin p_prev) :
      v x + q a x * p_prev =
        ∑ u : Fin (D + 1),
          ((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
            (x a : ZMod p_prev)).val * v (Function.update x a ⟨u.val, by omega⟩) := by
    set rhs := ∑ u : Fin (D + 1),
      ((Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val).eval
        (x a : ZMod p_prev)).val * v (Function.update x a ⟨u.val, by omega⟩)
    have hL_lt : v x + q a x * p_prev < p := by nlinarith [hq a x, hv x]
    have hR_lt : rhs < p := by
      refine ((Finset.sum_le_sum fun u _ =>
        Nat.mul_le_mul (ZMod.val_lt _).le (hv _).le).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])).trans_lt ?_
      nlinarith
    have hzmod : ((v x + q a x * p_prev : ℕ) : ZMod p) = (rhs : ZMod p) := by
      push_cast [rhs]
      exact hlift a x
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hzmod
    rwa [Nat.mod_eq_of_lt hL_lt, Nat.mod_eq_of_lt hR_lt] at hmod
  have hinj : Set.InjOn (fun r : ℕ => (r : ZMod p_prev)) (range (D + 1) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [coe_range, Set.mem_Iio] at hr₁ hr₂
    have hm := (ZMod.natCast_eq_natCast_iff' r₁ r₂ p_prev).mp heq
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
  have hind : IsIndividualDeg D fun x : Fin n → ZMod p_prev =>
      (v (fun i => ⟨(x i).val, ZMod.val_lt (x i)⟩) : ZMod p_prev) := by
    intro x a
    let xf : Fin n → Fin p_prev := fun i => ⟨(x i).val, ZMod.val_lt (x i)⟩
    refine ⟨∑ u : Fin (D + 1),
        Polynomial.C (v (Function.update xf a ⟨u.val, by omega⟩) : ZMod p_prev) *
          Lagrange.basis (range (D + 1)) (fun r : ℕ => (r : ZMod p_prev)) u.val,
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans_eq (by
          rw [Lagrange.natDegree_basis hinj (mem_range.mpr u.isLt),
            card_range, Nat.add_sub_cancel]),
      fun t => ?_⟩
    have hmod := congrArg (Nat.cast : ℕ → ZMod p_prev)
      (hnat_eq a (Function.update xf a ⟨t.val, ZMod.val_lt t⟩))
    have hxft : (fun i => ⟨(Function.update x a t i).val, ZMod.val_lt _⟩) =
        Function.update xf a ⟨t.val, ZMod.val_lt t⟩ :=
      funext fun i => by by_cases hia : i = a <;> simp [xf, hia]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, Nat.cast_sum,
      ZMod.natCast_zmod_val, Function.update_self, Function.update_idem] at hmod
    simpa only [lineRestrict, hxft, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, mul_comm] using hmod.symm
  obtain ⟨P, hPdeg, hPeq⟩ := exists_mem_restrictDegree_of_isIndividualDeg hind
  refine ⟨⟨P, hPdeg, fun x => (hPeq x).symm⟩, fun a x => ?_⟩
  rw [← hnat_eq a x, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp_pos]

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
  refine Fin.ext ?_
  rw [rwGGMActiveCoord_val]
  simp only [radixDigits, Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  split_ifs with h
  · simp [h]
  · rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem rwGGMActiveCoord_succ_lt {e m ℓ k : ℕ} (i : Fin m) (hi : i.val < ℓ / e) :
    (rwGGMActiveCoord e m (ℓ + 1) k i).val = 0 := by
  rw [rwGGMActiveCoord_val, ite_eq_left (lt_of_lt_of_le hi (Nat.div_le_div_right (Nat.le_succ ℓ)))]

private theorem rwGGMActiveCoord_succ_diag_lt {e m ℓ k : ℕ} (he : 0 < e) (hq : ℓ / e < m) :
    (rwGGMActiveCoord e m (ℓ + 1) k ⟨ℓ / e, hq⟩).val < 2 ^ (e - (ℓ % e + 1)) := by
  rw [rwGGMActiveCoord_val]
  by_cases hs1 : ℓ % e + 1 < e
  · obtain ⟨hdiv1, hmod1⟩ : (ℓ + 1) / e = ℓ / e ∧ (ℓ + 1) % e = ℓ % e + 1 :=
      (Nat.div_mod_unique he).2 ⟨by linarith [Nat.div_add_mod ℓ e], hs1⟩
    simp [hdiv1, hmod1, Nat.mod_lt _ (Nat.two_pow_pos _)]
  · obtain ⟨hdiv1, -⟩ : (ℓ + 1) / e = ℓ / e + 1 ∧ (ℓ + 1) % e = 0 :=
      (Nat.div_mod_unique he).2 ⟨by linarith [Nat.div_add_mod ℓ e, Nat.mod_lt ℓ he], he⟩
    simp [hdiv1]

private theorem rwGGMActiveCoord_step {e m ℓ k b : ℕ} (he : 0 < e) (hq : ℓ / e < m) (hb : b < 2)
    {v : Fin (2 ^ e)} (hv : v.val = 2 * (rwGGMActiveCoord e m (ℓ + 1) k ⟨ℓ / e, hq⟩).val + b) :
    Function.update (rwGGMActiveCoord e m (ℓ + 1) k) ⟨ℓ / e, hq⟩ v =
      rwGGMActiveCoord e m ℓ (2 * k + b) := by
  have hdiv2 : (2 * k + b) / 2 = k := by omega
  funext i
  apply Fin.ext
  by_cases hlt : i.val < ℓ / e
  · rw [Function.update_of_ne fun h => absurd (h ▸ hlt) (lt_irrefl _),
      rwGGMActiveCoord_val, rwGGMActiveCoord_val]
    simp only [hlt, lt_of_lt_of_le hlt (Nat.div_le_div_right (Nat.le_succ ℓ)), ↓reduceIte]
  · by_cases hs1 : ℓ % e + 1 < e
    · obtain ⟨hdiv1, hmod1⟩ : (ℓ + 1) / e = ℓ / e ∧ (ℓ + 1) % e = ℓ % e + 1 :=
        (Nat.div_mod_unique he).2 ⟨by linarith [Nat.div_add_mod ℓ e], hs1⟩
      have hpow_es : 2 ^ (e - ℓ % e) = 2 * 2 ^ (e - (ℓ % e + 1)) := by
        rw [show e - ℓ % e = (e - (ℓ % e + 1)) + 1 by omega, pow_succ']
      by_cases hiq : i = ⟨ℓ / e, hq⟩
      · subst hiq
        rw [Function.update_self, hv, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1, hmod1]
        simp only [lt_irrefl, ↓reduceIte, hpow_es]
        have hmodk := Nat.mod_lt k (Nat.two_pow_pos (e - (ℓ % e + 1)))
        have huniq : (2 * k + b) / (2 * 2 ^ (e - (ℓ % e + 1))) = k / 2 ^ (e - (ℓ % e + 1)) ∧
            (2 * k + b) % (2 * 2 ^ (e - (ℓ % e + 1))) = 2 * (k % 2 ^ (e - (ℓ % e + 1))) + b :=
          (Nat.div_mod_unique (by positivity)).2
            ⟨by linarith [Nat.div_add_mod k (2 ^ (e - (ℓ % e + 1)))], by omega⟩
        exact huniq.2.symm
      · rw [Function.update_of_ne hiq, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1, hmod1]
        simp only [hlt, show i.val ≠ ℓ / e from fun h => hiq (Fin.ext h), ↓reduceIte, hpow_es,
          ← Nat.div_div_eq_div_mul, hdiv2]
    · obtain ⟨hdiv1, hmod1⟩ : (ℓ + 1) / e = ℓ / e + 1 ∧ (ℓ + 1) % e = 0 :=
        (Nat.div_mod_unique he).2 ⟨by linarith [Nat.div_add_mod ℓ e, Nat.mod_lt ℓ he], he⟩
      have hes1 : e - ℓ % e = 1 := by
        have := Nat.mod_lt ℓ he
        omega
      by_cases hiq : i = ⟨ℓ / e, hq⟩
      · subst hiq
        rw [Function.update_self, hv, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1]
        simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, hes1, pow_one]
        omega
      · rw [Function.update_of_ne hiq, rwGGMActiveCoord_val, rwGGMActiveCoord_val, hdiv1, hmod1]
        have hne : i.val ≠ ℓ / e := fun h => hiq (Fin.ext h)
        simp only [show ¬ i.val < ℓ / e + 1 by omega, hlt, hne, ↓reduceIte, Nat.sub_zero, hes1,
          pow_one, hdiv2]
        split_ifs with hiq1
        · rw [show i.val - ℓ / e - 1 = 0 by omega, pow_zero, Nat.div_one]
        · rw [show i.val - ℓ / e - 1 = (i.val - (ℓ / e + 1) - 1) + 1 by omega,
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
  obtain ⟨C, hCsz, hCev⟩ := exists_circuit_of_ggm_layers G
    (fun ℓ idx => L ℓ (rwGGMActiveCoord e m ℓ idx)) fun ℓ hℓ k _ => by
      have hq_lt : ℓ / e < m := (Nat.div_lt_iff_lt_mul he).2 (Nat.mul_comm e m ▸ hℓ)
      rw [hstep ℓ hℓ _ (fun _ => rwGGMActiveCoord_succ_lt _) hq_lt
        (rwGGMActiveCoord_succ_diag_lt he hq_lt),
        rwGGMActiveCoord_step (k := k) (b := 0) he hq_lt (by decide) rfl,
        rwGGMActiveCoord_step (k := k) (b := 1) he hq_lt (by decide) rfl, Nat.add_zero]
  exact ⟨C, hCsz, fun xLow xHigh => by simpa only [rwGGMActiveCoord_zero] using hCev xLow xHigh⟩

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
      4 * (NNext + 1) ^ 2 :=
    (Nat.pow_le_pow_right two_pos he).trans <| by
      rw [pow_mul', ← hN, mul_pow]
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
