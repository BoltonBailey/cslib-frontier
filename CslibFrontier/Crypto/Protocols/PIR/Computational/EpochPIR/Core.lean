/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Hints
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Algebra.Negacyclic.Monomial
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EpochPIR Core: Hint Rounding, Column Selector `Col`, and Pluggable `RowSelector`

Formalizes the deterministic rounding, column-selection, and row-selection layers of EpochPIR over
`Negacyclic (ZMod q) d` and `Negacyclic (ZMod Q) d'` layered on `EpochPIR.Hints`, `RLWE.BFV.Basic`,
`RLWE.CMuxTree`, and `RLWE.AsymModSwitch`:

1. **Hint rounding & column selector `Col`** (`roundHint`, `roundAns`, `epochAnswer`,
   `dotProduct_query_eq_epochAnswer`, `hintRoundingNoiseBound`, `hintRounding_error_le`,
   `colSelect`, `colSelectNoiseBound`, `colSelect_phase_and_noise_le`):
   bridges SimplePIR query vectors `c_k = A *ᵥ s_k + e_k + (q / p) • e_j` with `H = D * A` over
   an independent column dimension `m_col` to `epochAnswer`, applies `ZMod.modulusSwitch`
   (`q' = q / 2 ^ r`, `p ∣ q'`) to `H` and `ans`, bounds the rounding error by
   `‖D *ᵥ e_k‖_∞ / 2 ^ r + (1 + ‖s‖₁) / 2`, and subtracts `W_{b, k}` from `Δ_{q'} • ans'^{(b)}_k`
   to obtain a BFV ciphertext encrypting column `D^{(b)}[:, j]`.
2. **Pluggable `RowSelector` & concrete `cmuxRowSelector`** (`RowSelector`,
   `RowSelector.CorrectWithNoiseBound`, `cmuxRowSelect`, `cmuxRowDecode`, `cmuxRowNoiseBound`,
   `cmuxRowSelector_deterministic_correct`, `cmuxRowSelector`, `cmuxRowSelector_correct`):
   modular row-selection interface instantiated via `cmuxTree`, `rgswExternalProduct` monomial
   folding, `asymModSwitch`, and `ZMod.modulusSwitch`.

## Scope and modeling boundaries

* **Pluggable components & deterministic correctness**: This core module proves exact algebraic
  identities and worst-case `ℓ_∞` noise bounds for hint rounding, `Col`, and `cmuxRowSelector`
  given valid ciphertexts in support; adaptive privacy and end-to-end composition are outside this
  module's scope.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.roundHint`,
  `Cslib.Crypto.Protocols.PIR.Computational.roundAns`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.colSelect`: rounded SimplePIR views and `Col`
  column-selector ciphertext.
* `Cslib.Crypto.Protocols.PIR.Computational.RowSelector`,
  `Cslib.Crypto.Protocols.PIR.Computational.cmuxRowSelector`: pluggable row-selector interface and
  its `cmuxTree` + monomial-fold + asymmetric modulus-switching instantiation.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.dotProduct_query_eq_epochAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintRounding_error_le`,
  `Cslib.Crypto.Protocols.PIR.Computational.colSelect_phase_and_noise_le`: SimplePIR query-answer
  bridge, rounding noise bound, and `Col` BFV encryption correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.cmuxRowSelector_deterministic_correct`,
  `Cslib.Crypto.Protocols.PIR.Computational.cmuxRowSelector_correct`: exact row selection under
  `RowSelector.CorrectWithNoiseBound`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

open scoped BigOperators Matrix

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE

/-! ## Section 1: Hint Rounding and Column Selector `Col` -/

/-- Round the hint matrix `H` from modulus `q` to modulus `q' = q / 2^r` using
`ZMod.modulusSwitch`. -/
@[expose] def roundHint {B d' d : ℕ} (r q : ℕ)
    (H : Fin B → Fin d' → Fin d → ZMod q) : Fin B → Fin d' → Fin d → ZMod (q / 2 ^ r) :=
  fun b i t => ZMod.modulusSwitch (q / 2 ^ r) (H b i t)

/-- Round the SimplePIR answer vector `ans` from modulus `q` to modulus `q' = q / 2^r` using
`ZMod.modulusSwitch`. -/
@[expose] def roundAns {B d' : ℕ} (r q : ℕ) (ans : Fin B → Fin d' → ZMod q) :
    Fin B → Fin d' → ZMod (q / 2 ^ r) :=
  fun b i => ZMod.modulusSwitch (q / 2 ^ r) (ans b i)

/-- Integer form `⌊(2 * B_De + 2^r * (1 + s_l1)) / 2^(r+1)⌋` of the hint-rounding noise bound
`B_De / 2^r + (1 + s_l1) / 2` in `hintRounding_error_le`. -/
@[expose] def hintRoundingNoiseBound (r B_De s_l1 : ℕ) : ℕ :=
  (2 * B_De + 2 ^ r * (1 + s_l1)) / 2 ^ (r + 1)

/-- The SimplePIR answer to the `k`-th epoch query before rounding, written through the hint `H`:
`H *ᵥ epochSecret s k + D *ᵥ e_k + (q / p) • D[:, j]`, over a database column dimension `m_col`
independent of the epoch-rotation degree `d`. It is the server answer `D *ᵥ c_k` when `H = D * A`
(`dotProduct_query_eq_epochAnswer`). -/
@[expose] def epochAnswer {B d' m_col d : ℕ} (q p : ℕ) (s_int : Negacyclic ℤ d)
    (D : Fin B → Fin d' → Fin m_col → ZMod p) (H : Fin B → Fin d' → Fin d → ZMod q)
    (e_k : Fin m_col → ℤ) (j : Fin m_col) (k : Fin d) : Fin B → Fin d' → ZMod q := fun b i =>
  H b i ⬝ᵥ epochSecret (castPoly (q := q) s_int) k +
    ∑ c : Fin m_col, ((D b i c).val : ZMod q) * (e_k c : ZMod q) +
    ((q / p : ℕ) : ZMod q) * ((D b i j).val : ZMod q)

/-- The SimplePIR server answer `D *ᵥ c_k` to the query
`c_k = A *ᵥ epochSecret s_q k + e_k + (q / p) • e_j` against the preprocessed hint `H = D * A` is
`epochAnswer`. -/
theorem dotProduct_query_eq_epochAnswer {B d' m_col d : ℕ} (q p : ℕ)
    (s_int : Negacyclic ℤ d) (D : Fin B → Fin d' → Fin m_col → ZMod p)
    (A : Matrix (Fin m_col) (Fin d) (ZMod q)) (H : Fin B → Fin d' → Fin d → ZMod q)
    (b : Fin B) (i : Fin d')
    (hH : ∀ t : Fin d, H b i t = ∑ c : Fin m_col, ((D b i c).val : ZMod q) * A c t)
    (e_k : Fin m_col → ℤ) (j : Fin m_col) (k : Fin d) :
    let c_k : Fin m_col → ZMod q := fun c =>
      (A *ᵥ epochSecret (castPoly (q := q) s_int) k) c + (e_k c : ZMod q) +
        ((q / p : ℕ) : ZMod q) * (Pi.single (M := fun _ => ZMod q) j (1 : ZMod q) c)
    (fun c => ((D b i c).val : ZMod q)) ⬝ᵥ c_k = epochAnswer q p s_int D H e_k j k b i := by
  dsimp only [dotProduct, epochAnswer, Matrix.mulVec]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    simp only [hH, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro c _ hcj
      simp [Pi.single_eq_of_ne hcj]
    · exact fun hj => absurd (Finset.mem_univ j) hj

/-- Rounding one SimplePIR row: switching `(h, a)` from modulus `q` to `q'` keeps the phase under
the integer secret `epochSecret s k` within `(1 + ‖s‖₁) / 2` of the scaled integer phase `e`. -/
private theorem roundRow_phase {d q q' : ℕ} (hq : 0 < q) (s_int : Negacyclic ℤ d)
    (k : Fin d) (h : Fin d → ZMod q) (a : ZMod q) (e : ℤ)
    (he : (e : ZMod q) = a - h ⬝ᵥ epochSecret (castPoly (q := q) s_int) k) :
    ∃ e' : ℤ, ZMod.modulusSwitch q' a - (fun t => ZMod.modulusSwitch q' (h t)) ⬝ᵥ
        epochSecret (castPoly (q := q') s_int) k = (e' : ZMod q') ∧
      |(e' : ℚ) - (q' : ℚ) / q * e| ≤ (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2 := by
  have hcast {n : ℕ} (t : Fin d) :
      epochSecret (castPoly (q := n) s_int) k t = ((epochSecret s_int k t : ℤ) : ZMod n) :=
    (epochSecret_mapPoly (Int.castRingHom (ZMod n)) s_int k t).symm
  let s : Fin d → Fin 1 → ℤ := fun t _ => epochSecret s_int k t
  have hinner {n : ℕ} (v : Fin d → ZMod n) :
      innerPoly (fun t (_ : Fin 1) => v t) (fun t l => (s t l : ZMod n)) 0 =
        v ⬝ᵥ epochSecret (castPoly (q := n) s_int) k := by
    simp [innerPoly, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct, s, hcast]
  obtain ⟨e', hph, hbd, -⟩ := exists_moduleLWEModulusSwitch_phase_of_intCast (p := q') hq
    ((fun t _ => h t, fun _ => a) : ModuleLWECiphertext d 1 q) s (fun _ => e) (by
      funext l
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact he.trans (congrArg (a - ·) (hinner h).symm))
  refine ⟨e' 0, ?_, ?_⟩
  · have h0 := congrFun hph 0
    change ZMod.modulusSwitch q' a - innerPoly (fun t (_ : Fin 1) => ZMod.modulusSwitch q' (h t))
      (fun t l => (s t l : ZMod q')) 0 = (e' 0 : ZMod q') at h0
    rwa [hinner] at h0
  · have hsum : (∑ t : Fin d, ∑ l : Fin 1, |(s t l : ℚ)|) =
        ∑ t : Fin d, (|s_int.coeffs t| : ℚ) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, s]
      exact_mod_cast sum_abs_epochSecret_eq s_int k
    simpa only [hsum] using hbd 0

/-- Hint-rounding error bound: for `2^r ∣ q` (`q' = q / 2^r`) and `p ∣ q'` (`Δ' = q' / p`),
rounding `H` and `ans_k = epochAnswer q p s_int D H e_k j k` gives
`ans'_k - H' *ᵥ epochSecret s' k ≡ Δ' • D[:, j] + η_k [ZMOD q']` with
`‖η_k‖_∞ ≤ ‖D *ᵥ e_k‖_∞ / 2^r + (1 + ‖s‖₁) / 2` (and integer bound `hintRoundingNoiseBound`).
Each row is a degree-`1` `moduleLWEModulusSwitch` from `q` to `q'` with secret
`epochSecret s k`. -/
theorem hintRounding_error_le {B d' m_col d r q p B_De : ℕ} [NeZero q]
    (hr : 2 ^ r ∣ q) (hp : p ∣ q / 2 ^ r)
    (s_int : Negacyclic ℤ d) (D : Fin B → Fin d' → Fin m_col → ZMod p)
    (H : Fin B → Fin d' → Fin d → ZMod q) (e_k : Fin m_col → ℤ)
    (he_De : ∀ b i, |∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c| ≤ B_De)
    (j : Fin m_col) (k : Fin d) :
    let q' := q / 2 ^ r
    let Δ' := q' / p
    let s_q' : Negacyclic (ZMod q') d := castPoly (q := q') s_int
    let H' := roundHint r q H
    let ans' := roundAns r q (epochAnswer q p s_int D H e_k j k)
    ∃ η : Fin B → Fin d' → ℤ,
      (∀ b i, ans' b i - H' b i ⬝ᵥ epochSecret s_q' k =
        (Δ' : ZMod q') * ((D b i j).val : ZMod q') + (η b i : ZMod q')) ∧
      (∀ b i, |(η b i : ℚ)| ≤
        |(∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c : ℚ)| / (2 ^ r : ℚ) +
          (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2) ∧
      (∀ b i, |η b i| ≤ hintRoundingNoiseBound r B_De (∑ t : Fin d, (s_int.coeffs t).natAbs)) := by
  intro q' Δ' s_q' H' ans'
  have hq_pos : 0 < q := NeZero.pos q
  have hq_eq : q = 2 ^ r * q' := (Nat.mul_div_cancel' hr).symm
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h => hq_pos.ne' (by rw [hq_eq, h, mul_zero])
  have hp' : p ∣ q' := hp
  have hq'eq : q' = p * Δ' := (Nat.mul_div_cancel' hp').symm
  have hqp : q / p = 2 ^ r * Δ' := by
    rw [hq_eq, hq'eq, show 2 ^ r * (p * Δ') = p * (2 ^ r * Δ') by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hp' hq'_pos)]
  have hlift : ∀ b i, ∃ e' : ℤ, ans' b i - H' b i ⬝ᵥ epochSecret s_q' k = (e' : ZMod q') ∧
      |(e' : ℚ) - Δ' * (D b i j).val - (∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c : ℚ) / 2 ^ r|
        ≤ (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2 := fun b i => by
    obtain ⟨e', hmod, hbd⟩ := roundRow_phase (q' := q') hq_pos s_int k (H b i)
      (epochAnswer q p s_int D H e_k j k b i)
      (∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c + 2 ^ r * Δ' * (D b i j).val)
      (by
        simp only [epochAnswer, hqp]
        push_cast
        ring)
    refine ⟨e', hmod, le_of_eq_of_le (congrArg abs ?_) hbd⟩
    have hq' : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'_pos.ne'
    rw [show (q : ℚ) = 2 ^ r * q' by exact_mod_cast hq_eq]
    push_cast
    field_simp
    ring
  choose e' he' hbd using hlift
  have hrat : ∀ b i, |((e' b i - Δ' * (D b i j).val : ℤ) : ℚ)| ≤
      |(∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c : ℚ)| / (2 ^ r : ℚ) +
        (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2 := fun b i => by
    have h := (abs_sub_abs_le_abs_sub _ _).trans (hbd b i)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ r)] at h
    push_cast at h ⊢
    linarith
  refine ⟨fun b i => e' b i - Δ' * (D b i j).val, fun b i => ?_, hrat, fun b i => ?_⟩
  · rw [he' b i]
    push_cast
    ring
  · have hX : |(∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c : ℚ)| ≤ B_De := by
      exact_mod_cast he_De b i
    have hdiv : |(∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c : ℚ)| / (2 ^ r : ℚ) ≤
        (B_De : ℚ) / 2 ^ r := div_le_div_of_nonneg_right hX (by positivity)
    have hb : |((e' b i - Δ' * (D b i j).val : ℤ) : ℚ)| ≤
        (B_De : ℚ) / 2 ^ r + (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2 := by
      linarith [hrat b i]
    rw [← Int.natCast_natAbs, hintRoundingNoiseBound]
    refine Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
    have hmul := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℚ) ≤ 2 ^ (r + 1))
    have hexp : ((B_De : ℚ) / 2 ^ r + (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2) *
        2 ^ (r + 1) = 2 * B_De + 2 ^ r * (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) := by
      rw [pow_succ]
      field_simp
    rw [hexp] at hmul
    exact_mod_cast (show (((e' b i - Δ' * (D b i j).val).natAbs * 2 ^ (r + 1) : ℕ) : ℚ) ≤
        ((2 * B_De + 2 ^ r * (1 + ∑ t : Fin d, (s_int.coeffs t).natAbs) : ℕ) : ℚ) by
      push_cast [Nat.cast_natAbs] at hmul ⊢
      linarith)

/-- Column selector `Col`: subtracts the precomputed homomorphic hint product `W_{b, k}` from
`(0, Δ_{q'} • ans'^{(b)}_k)` in `Ciphertext d' Q`. -/
@[expose] def colSelect {d' q' Q : ℕ} (ans'_b : Fin d' → ZMod q') (W_bk : Ciphertext d' Q) :
    Ciphertext d' Q :=
  ⟨0, (BFV.delta Q q' : ZMod Q) • Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q)⟩ - W_bk

/-- Closed-form `ℓ_∞` column-selector noise bound: `Δ_{q'} * B_η + B_W + (Q % q')`. -/
@[expose] def colSelectNoiseBound (q' Q B_η B_W : ℕ) : ℕ :=
  BFV.delta Q q' * B_η + B_W + Q % q'

private theorem colSelect_wrap_bound {p q' Δ' : ℕ} (hq' : 0 < q') (hq'_eq : q' = p * Δ')
    (h_dot a'_b : ZMod q') (D_col : ZMod p) (η_b : ℤ) (hη : |η_b| ≤ Δ')
    (h_ans : a'_b - h_dot = (Δ' : ZMod q') * (D_col.val : ZMod q') + (η_b : ZMod q')) :
    ∃ K : ℤ, (a'_b.val : ℤ) - h_dot.val = Δ' * D_col.val + η_b + q' * K ∧
      -1 ≤ K ∧ K ≤ 1 ∧ (K = 1 → D_col.val = 0) := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by simp [h] at hq'_eq; omega
  have hΔ : 0 < Δ' := Nat.pos_of_ne_zero fun h => by simp [h] at hq'_eq; omega
  let : NeZero q' := ⟨hq'.ne'⟩
  let : NeZero p := ⟨hp.ne'⟩
  have hdvd : (q' : ℤ) ∣ (a'_b.val : ℤ) - h_dot.val - Δ' * D_col.val - η_b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h_ans]
    ring
  obtain ⟨K, hK⟩ := hdvd
  refine ⟨K, by linarith, ?_⟩
  have ha : (a'_b.val : ℤ) < q' := by exact_mod_cast ZMod.val_lt a'_b
  have hh : (h_dot.val : ℤ) < q' := by exact_mod_cast ZMod.val_lt h_dot
  have hDΔ : (Δ' : ℤ) * D_col.val + Δ' ≤ q' := by
    have h : Δ' * D_col.val + Δ' ≤ q' :=
      calc Δ' * D_col.val + Δ' = Δ' * (D_col.val + 1) := by ring
        _ ≤ Δ' * p := Nat.mul_le_mul_left _ (ZMod.val_lt D_col)
        _ = q' := by rw [hq'_eq, mul_comm]
    exact_mod_cast h
  have hX : (0 : ℤ) ≤ Δ' * D_col.val := by positivity
  have hη' := abs_le.mp hη
  have h0a : (0 : ℤ) ≤ a'_b.val := Int.natCast_nonneg _
  have h0h : (0 : ℤ) ≤ h_dot.val := Int.natCast_nonneg _
  refine ⟨?_, ?_, fun hK1 => ?_⟩
  · by_contra hlt
    nlinarith
  · by_contra hlt
    nlinarith
  · subst hK1
    by_contra hD
    have hD1 : (1 : ℤ) ≤ D_col.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD
    nlinarith

/-- Column-selector BFV correctness and `ℓ_∞` noise bound: whenever `p ∣ q'`, `W_{b, k}`
encrypts `Δ_{q'} • h_dot` with noise `≤ B_W`, and
`ans'_b - h_dot ≡ (q' / p) • D_col + η_b [ZMOD q']` with `‖η_b‖_∞ ≤ B_η ≤ q' / p`,
`colSelect ans'_b W_{b, k}` is a BFV encryption of `D_col` under `z` with
`‖e_Col‖_∞ ≤ Δ_{q'} * B_η + B_W + (Q % q')`. -/
theorem colSelect_phase_and_noise_le {d' p q' Q B_η B_W : ℕ} [NeZero q'] (hp_dvd : p ∣ q')
    (z : Negacyclic (ZMod Q) d') (W_bk : Ciphertext d' Q) (h_dot : Fin d' → ZMod q')
    (ϵ_W : Negacyclic ℤ d')
    (hW : W_bk.phase z =
      (BFV.delta Q q' : ZMod Q) • castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs h_dot)) +
        castPoly ϵ_W)
    (hϵ_W : ∀ i : Fin d', |ϵ_W.coeffs i| ≤ B_W)
    (ans'_b : Fin d' → ZMod q') (D_col : Fin d' → ZMod p) (η_b : Fin d' → ℤ)
    (h_ans : ∀ i : Fin d',
      ans'_b i - h_dot i = ((q' / p : ℕ) : ZMod q') * ((D_col i).val : ZMod q') + (η_b i : ZMod q'))
    (hη : ∀ i : Fin d', |η_b i| ≤ B_η) (hη_le : B_η ≤ q' / p) :
    ∃ e_Col : Negacyclic ℤ d',
      (colSelect ans'_b W_bk).phase z =
        (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs D_col)) +
          castPoly e_Col ∧
      ∀ i : Fin d', |e_Col.coeffs i| ≤ colSelectNoiseBound q' Q B_η B_W := by
  have hq' : 0 < q' := NeZero.pos q'
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hp_dvd hq'
  let : NeZero p := ⟨hp.ne'⟩
  have hq'eq : q' = p * (q' / p) := (Nat.mul_div_cancel' hp_dvd).symm
  generalize q' / p = Δ' at h_ans hη_le hq'eq
  have hΔ_eq : BFV.delta Q p = Δ' * BFV.delta Q q' + Q % q' / p := by
    have hQ : Q = p * (Δ' * BFV.delta Q q') + Q % q' := by
      calc Q = q' * BFV.delta Q q' + Q % q' := (Nat.div_add_mod Q q').symm
        _ = p * (Δ' * BFV.delta Q q') + Q % q' := by rw [hq'eq, mul_assoc]
    change Q / p = _
    conv_lhs => rw [hQ]
    rw [Nat.mul_add_div hp]
  have hwrap := fun i => colSelect_wrap_bound hq' hq'eq (h_dot i) (ans'_b i) (D_col i) (η_b i)
    ((hη i).trans (by exact_mod_cast hη_le)) (h_ans i)
  choose K hK hK_lo hK_hi hK_one using hwrap
  let e_Col : Negacyclic ℤ d' := Negacyclic.ofCoeffs (fun i =>
    (BFV.delta Q q' : ℤ) * η_b i - ((Q % q' : ℕ) * K i + (Q % q' / p : ℕ) * (D_col i).val)) - ϵ_W
  refine ⟨e_Col, ?_, fun i => ?_⟩
  · rw [colSelect, Ciphertext.phase_sub, hW]
    have h0 : Ciphertext.phase z ⟨0, (BFV.delta Q q' : ZMod Q) •
        Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q)⟩ =
        (BFV.delta Q q' : ZMod Q) • Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q) := by
      simp [Ciphertext.phase]
    rw [h0]
    ext i
    have h1 := congrArg (fun x : ℤ => (x : ZMod Q)) (hK i)
    have h2 := BFV.delta_mul_mod_eq_neg_rem Q q'
    have h3 := congrArg (fun x : ℕ => (x : ZMod Q)) hΔ_eq
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffs_mapPoly, Int.coe_castRingHom,
      BFV.coeffs_plainLift, e_Col, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Nat.cast_add, Nat.cast_mul] at h1 h3 ⊢
    linear_combination (BFV.delta Q q' : ZMod Q) * h1 + (K i : ZMod Q) * h2 -
      ((D_col i).val : ZMod Q) * h3
  · have hu : ((Q % q' / p : ℕ) : ℤ) * (D_col i).val ≤ (Q % q' : ℕ) := by
      have h := Nat.mul_le_mul_left (Q % q' / p) (ZMod.val_lt (D_col i)).le
      exact_mod_cast h.trans (Nat.div_mul_le_self (Q % q') p)
    have hu0 : (0 : ℤ) ≤ ((Q % q' / p : ℕ) : ℤ) * (D_col i).val := by positivity
    have hρ0 : (0 : ℤ) ≤ ((Q % q' : ℕ) : ℤ) := Int.natCast_nonneg _
    have hρK : |((Q % q' : ℕ) : ℤ) * K i + ((Q % q' / p : ℕ) : ℤ) * (D_col i).val| ≤
        (Q % q' : ℕ) := by
      rw [abs_le]
      have hlo := hK_lo i
      have hhi := hK_hi i
      obtain h | h | h : K i = -1 ∨ K i = 0 ∨ K i = 1 := by omega
      · rw [h]
        constructor <;> linarith
      · rw [h]
        constructor <;> linarith
      · rw [h, hK_one i h]
        simp only [Nat.cast_zero, mul_zero, add_zero, mul_one]
        constructor <;> linarith
    have hδη : |(BFV.delta Q q' : ℤ) * η_b i| ≤ (BFV.delta Q q' : ℤ) * B_η := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hη i) (Int.natCast_nonneg _)
    simp only [e_Col, Negacyclic.coeffs_sub, Pi.sub_apply, colSelectNoiseBound, Nat.cast_add,
      Nat.cast_mul]
    have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hδη hρK))
      (hϵ_W i))
    linarith

/-! ## Section 2: Pluggable `RowSelector` Interface and `cmuxRowSelector` -/

/-- Pluggable row-selector interface abstracting any scheme mapping `B` column-selected RLWE
ciphertexts in `Ciphertext d' Q` (encrypting `B * d'` rows of `D[:, j]`) to a compressed response
decoding `D[i*, j]`. -/
structure RowSelector (d' Q p B : ℕ) where
  /-- Row-selector secret key type. -/
  SecretKey : Type
  /-- Public / evaluation key type. -/
  EvalKey : Type
  /-- Per-query row-selection query message type. -/
  Query : Type
  /-- Server response type. -/
  Resp : Type
  /-- Underlying RLWE secret key in `Negacyclic (ZMod Q) d'` shared with `Col`. -/
  rlweSecret : SecretKey → Negacyclic (ZMod Q) d'
  /-- Randomized key generation sampling `(sk, ek)`. -/
  keyGen : ProbComp (SecretKey × EvalKey)
  /-- Randomized query generation for target row `(bStar, lStar) : Fin B × Fin d'`. -/
  query : SecretKey → EvalKey → (Fin B × Fin d') → ProbComp Query
  /-- Deterministic server row selection over `B` column-selected RLWE ciphertexts. -/
  select : EvalKey → Query → (Fin B → Ciphertext d' Q) → Resp
  /-- Deterministic client response decoding returning the database entry in `ZMod p`. -/
  decode : SecretKey → (Fin B × Fin d') → Resp → ZMod p

/-- Noise-tolerance correctness predicate for a `RowSelector`: whenever every block `C b` is a BFV
encryption of `cols b` under `Row.rlweSecret sk` with `ℓ_∞` noise at most `B_in`, every supported
key/query execution recovers `(cols bStar).coeffs lStar` exactly. -/
@[expose] def RowSelector.CorrectWithNoiseBound {d' Q p B : ℕ}
    (Row : RowSelector d' Q p B) (B_in : ℕ) : Prop :=
  ∀ (sk : Row.SecretKey) (ek : Row.EvalKey),
    (sk, ek) ∈ (ProbComp.eval Row.keyGen).support →
    ∀ (bStar : Fin B) (lStar : Fin d') (q_row : Row.Query),
      q_row ∈ (ProbComp.eval (Row.query sk ek (bStar, lStar))).support →
      ∀ (cols : Fin B → Negacyclic (ZMod p) d') (C : Fin B → Ciphertext d' Q)
        (e_in : Fin B → Negacyclic ℤ d'),
        (∀ b : Fin B,
          (C b).phase (Row.rlweSecret sk) =
            (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift (cols b)) +
              castPoly (e_in b)) →
        (∀ (b : Fin B) (l : Fin d'), |(e_in b).coeffs l| ≤ B_in) →
        Row.decode sk (bStar, lStar) (Row.select ek q_row C) = (cols bStar).coeffs lStar

/-- Concrete server selection for `cmuxRowSelector`: runs `cmuxTree` (`2^v → 1`),
`rgswExternalProduct` monomial folding (slot `lStar → 0`), and `asymModSwitch qA qB`. -/
@[expose] def cmuxRowSelect {d' Q : ℕ} (v bDec ℓ qA qB : ℕ)
    (sel : Fin v → RGSWCiphertext d' Q ℓ) (C_mono : RGSWCiphertext d' Q ℓ)
    (C : Fin (2 ^ v) → Ciphertext d' Q) : AsymRLWECt d' qA qB :=
  asymModSwitch qA qB (rgswExternalProduct bDec ℓ C_mono (cmuxTree bDec ℓ v sel C))

/-- Concrete client decoding for `cmuxRowSelector`: rescales `AsymRLWECt d' qA qB` back to `Q`,
computes `Ciphertext.phase z`, reads slot `0`, and runs `ZMod.modulusSwitch p`. -/
@[expose] def cmuxRowDecode {d' Q p qA qB : ℕ} (hd' : d' ≠ 0) (z : Negacyclic (ZMod Q) d')
    (resp : AsymRLWECt d' qA qB) : ZMod p :=
  ZMod.modulusSwitch p
    (((asymModRescale Q resp).phase z).coeffs ⟨0, Nat.pos_of_ne_zero hd'⟩)

/-- Closed-form `ℓ_∞` noise added by `cmuxRowSelect`: `(v + 1)` RGSW external products plus
asymmetric `(qA, qB)` modulus switching. -/
@[expose] def cmuxRowNoiseBound (d' v bDec ℓ B_rgsw Q qA qB B_z : ℕ) : ℕ :=
  (v + 1) * (2 * ℓ * d' * (2 ^ bDec - 1 : ℕ) * B_rgsw) +
    asymModSwitchNoiseBound Q qA qB d' B_z

/-- Deterministic correctness of `cmuxRowSelect` + `cmuxRowDecode` for arbitrary valid RGSW
selectors `sel`, `C_mono` and secret `z = castPoly z_int` (`‖z_int‖_∞ ≤ B_z`). -/
theorem cmuxRowSelector_deterministic_correct {d' Q p v bDec ℓ qA qB B_rgsw B_z B_in : ℕ}
    [NeZero p] (hQ_dec : Q ≤ 2 ^ (ℓ * bDec))
    (hqA : 0 < qA) (hqB : 0 < qB) (z_int : Negacyclic ℤ d')
    (hz : ∀ i : Fin d', |z_int.coeffs i| ≤ B_z) (bStar : Fin (2 ^ v)) (lStar : Fin d')
    (sel : Fin v → RGSWCiphertext d' Q ℓ) (e0_sel e1_sel : Fin v → Fin ℓ → Negacyclic ℤ d')
    (hsel : ∀ lvl : Fin v, IsRGSW bDec (castPoly (q := Q) z_int)
      (if bStar.val.testBit lvl.val then 1 else 0) (sel lvl) (e0_sel lvl) (e1_sel lvl))
    (he0_sel : ∀ lvl j i, |(e0_sel lvl j).coeffs i| ≤ B_rgsw)
    (he1_sel : ∀ lvl j i, |(e1_sel lvl j).coeffs i| ≤ B_rgsw)
    (C_mono : RGSWCiphertext d' Q ℓ) (e0_m e1_m : Fin ℓ → Negacyclic ℤ d')
    (hmono : IsRGSW bDec (castPoly (q := Q) z_int)
      (negacyclicMonomial (2 * d' - lStar.val)) C_mono e0_m e1_m)
    (he0_m : ∀ j i, |(e0_m j).coeffs i| ≤ B_rgsw)
    (he1_m : ∀ j i, |(e1_m j).coeffs i| ≤ B_rgsw)
    (C : Fin (2 ^ v) → Ciphertext d' Q) (colStar : Negacyclic (ZMod p) d')
    (e_in : Negacyclic ℤ d')
    (hC : (C bStar).phase (castPoly (q := Q) z_int) =
      (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift colStar) + castPoly e_in)
    (hein : ∀ l : Fin d', |e_in.coeffs l| ≤ B_in)
    (hnoise : 2 * p * (B_in + cmuxRowNoiseBound d' v bDec ℓ B_rgsw Q qA qB B_z) +
      2 * (p - 1) * (Q % p) < Q) :
    cmuxRowDecode lStar.pos.ne' (castPoly (q := Q) z_int)
        (cmuxRowSelect v bDec ℓ qA qB sel C_mono C) =
      colStar.coeffs lStar := by
  have hQ_pos : 0 < Q := by omega
  let : NeZero Q := ⟨hQ_pos.ne'⟩
  let z := castPoly (q := Q) z_int
  let μ : Negacyclic (ZMod Q) d' :=
    (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift colStar)
  obtain ⟨e_cmux, hcmux_ph, hcmux_bd⟩ := cmuxTree_correct_and_noise_le bDec ℓ B_rgsw v hQ_dec z
    bStar sel e0_sel e1_sel hsel he0_sel he1_sel C
  have h1 : d' / d' = 1 := Nat.div_self lStar.pos
  have hcmux_slot : (cmuxTree bDec ℓ v sel C).phase z =
      (∑ r : Fin d', ∑ w : Fin (d' / d'),
        μ.coeffs ⟨r.val * (d' / d') + w.val, RLWE.strided_lt r w⟩ •
          negacyclicMonomial (r.val * (d' / d') + w.val)) + castPoly (e_in + e_cmux) := by
    rw [hcmux_ph, hC, map_add, ← add_assoc,
      ← RLWE.ofCoeffs_eq_sum_strided (t := d') μ.coeffs fun i hi => by
        rw [h1, mul_one] at hi
        exact absurd hi (not_le_of_gt i.isLt)]
  have hcmux_bd' : ∀ l : Fin d', |(e_in + e_cmux).coeffs l| ≤
      B_in + v * (2 * ℓ * d' * (2 ^ bDec - 1 : ℕ) * B_rgsw) := fun l => by
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hein l) (hcmux_bd l))
  let zero1 : Fin (d' / d') := ⟨0, h1 ▸ Nat.zero_lt_one⟩
  obtain ⟨hfold_ph, hfold_bd⟩ := rgswExternalProduct_monomialFold_correct bDec ℓ B_rgsw
    (B_in + v * (2 * ℓ * d' * (2 ^ bDec - 1 : ℕ) * B_rgsw)) hQ_dec z lStar C_mono e0_m e1_m
    (by simpa [h1] using hmono) he0_m he1_m (cmuxTree bDec ℓ v sel C)
    (fun r w => μ.coeffs ⟨r.val * (d' / d') + w.val, RLWE.strided_lt r w⟩)
    (e_in + e_cmux) hcmux_slot hcmux_bd'
  let ct_fold := rgswExternalProduct bDec ℓ C_mono (cmuxTree bDec ℓ v sel C)
  obtain ⟨hms_ph, hms_bd⟩ := asymModSwitch_phase_error_le (qA := qA) (qB := qB)
    hQ_pos hqA hqB z_int hz ct_fold
  let zeroD : Fin d' := ⟨0, lStar.pos⟩
  have hms_0 := congrArg (fun p : Negacyclic (ZMod Q) d' => p.coeffs zeroD) hms_ph
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom] at hms_0
  have hidx_eq : (⟨lStar.val * (d' / d') + zero1.val, RLWE.strided_lt lStar zero1⟩ : Fin d') =
      lStar := Fin.ext (by simp [zero1, h1])
  have hmu_lstar : μ.coeffs lStar =
      ((((Q / p : ℕ) : ℤ) * ((colStar.coeffs lStar).val : ℤ) : ℤ) : ZMod Q) := by
    simp only [μ, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_mapPoly,
      Int.coe_castRingHom, BFV.coeffs_plainLift, BFV.delta, Int.cast_mul, Int.cast_natCast]
  have hM : |((colStar.coeffs lStar).val : ℤ)| ≤ (p - 1 : ℕ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt _)
  have he : |(negacyclicMonomial (2 * d' - lStar.val * (d' / d')) * (e_in + e_cmux) +
        rgswExtNoise bDec ℓ (cmuxTree bDec ℓ v sel C) e0_m e1_m).coeffs zeroD +
      (asymModSwitchPhaseError qA qB z_int ct_fold).coeffs zeroD| ≤
      (B_in + cmuxRowNoiseBound d' v bDec ℓ B_rgsw Q qA qB B_z : ℕ) := by
    have hf := hfold_bd zeroD
    have hm := hms_bd zeroD
    dsimp only [cmuxRowNoiseBound]
    push_cast at hf hm ⊢
    linarith [abs_add_le
      ((negacyclicMonomial (2 * d' - lStar.val * (d' / d')) * (e_in + e_cmux) +
        rgswExtNoise bDec ℓ (cmuxTree bDec ℓ v sel C) e0_m e1_m).coeffs zeroD)
      ((asymModSwitchPhaseError qA qB z_int ct_fold).coeffs zeroD)]
  rw [cmuxRowDecode, cmuxRowSelect]
  change ZMod.modulusSwitch p (((asymModRescale Q (asymModSwitch qA qB ct_fold)).phase z).coeffs
    zeroD) = _
  rw [hms_0, hfold_ph zero1, hidx_eq, coeffs_mapPoly, Int.coe_castRingHom, hmu_lstar, add_assoc,
    ← Int.cast_add, ← Int.cast_add,
    ZMod.modulusSwitch_scale_add_eq hM he (lt_of_eq_of_lt (by ring) hnoise), Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- Concrete `RowSelector` instantiation (`cmuxRowSelector`) using `cmuxTree` (`B = 2^v`),
`rgswExternalProduct` monomial folding, and `asymModSwitch` (`qA, qB`). -/
@[expose] noncomputable def cmuxRowSelector (m' v Q p bDec ℓ qA qB : ℕ) [NeZero Q]
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m'))) :
    RowSelector (2 ^ m') Q p (2 ^ v) where
  SecretKey := Negacyclic ℤ (2 ^ m')
  EvalKey := Unit
  Query := (Fin v → RGSWCiphertext (2 ^ m') Q ℓ) × RGSWCiphertext (2 ^ m') Q ℓ
  Resp := AsymRLWECt (2 ^ m') qA qB
  rlweSecret z_int := castPoly (q := Q) z_int
  keyGen := do
    let z_int ← zSamp
    return (z_int, ())
  query z_int _ idx := do
    let z : Negacyclic (ZMod Q) (2 ^ m') := castPoly (q := Q) z_int
    let sel ← OracleComp.pi fun lvl : Fin v => do
      let a0 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let a1 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let e0 ← OracleComp.replicateFin ℓ eSamp
      let e1 ← OracleComp.replicateFin ℓ eSamp
      return rgswEncrypt bDec z (if idx.1.val.testBit lvl.val then 1 else 0) a0 a1 e0 e1
    let a0_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let a1_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let e0_m ← OracleComp.replicateFin ℓ eSamp
    let e1_m ← OracleComp.replicateFin ℓ eSamp
    let C_mono := rgswEncrypt bDec z
      (negacyclicMonomial (2 * 2 ^ m' - idx.2.val)) a0_m a1_m e0_m e1_m
    return (sel, C_mono)
  select _ q_row C := cmuxRowSelect v bDec ℓ qA qB q_row.1 q_row.2 C
  decode z_int _ resp := cmuxRowDecode (pow_ne_zero m' (by decide)) (castPoly (q := Q) z_int) resp

private theorem cmuxRowSelector_query_support_valid {m' v Q p bDec ℓ qA qB B_rgsw : ℕ} [NeZero Q]
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (z_int : Negacyclic ℤ (2 ^ m')) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m'))
    (q_row : (cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).Query)
    (hq : q_row ∈
      (ProbComp.eval ((cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).query
        z_int () (bStar, lStar))).support) :
    (∃ e0_s e1_s : Fin v → Fin ℓ → Negacyclic ℤ (2 ^ m'),
      (∀ lvl : Fin v, IsRGSW bDec (castPoly (q := Q) z_int)
        (if bStar.val.testBit lvl.val then 1 else 0) (q_row.1 lvl) (e0_s lvl) (e1_s lvl)) ∧
      (∀ lvl j i, |(e0_s lvl j).coeffs i| ≤ B_rgsw) ∧
      (∀ lvl j i, |(e1_s lvl j).coeffs i| ≤ B_rgsw)) ∧
    (∃ e0_m e1_m : Fin ℓ → Negacyclic ℤ (2 ^ m'),
      IsRGSW bDec (castPoly (q := Q) z_int)
        (negacyclicMonomial (2 * 2 ^ m' - lStar.val)) q_row.2 e0_m e1_m ∧
      (∀ j i, |(e0_m j).coeffs i| ≤ B_rgsw) ∧
      (∀ j i, |(e1_m j).coeffs i| ≤ B_rgsw)) := by
  dsimp only [cmuxRowSelector] at hq
  supp_cases hq with ⟨sel, hsel_supp, a0_m, a1_m, e0_m, he0m, e1_m, ⟨he1m, rfl⟩⟩
  rw [ProbComp.mem_support_pi_iff] at hsel_supp
  rw [ProbComp.mem_support_replicateFin_iff] at he0m he1m
  have hsel_ex : ∀ lvl : Fin v, ∃ e0 e1 : Fin ℓ → Negacyclic ℤ (2 ^ m'),
      IsRGSW bDec (castPoly (q := Q) z_int)
        (if bStar.val.testBit lvl.val then 1 else 0) (sel lvl) e0 e1 ∧
      (∀ j i, |(e0 j).coeffs i| ≤ B_rgsw) ∧ (∀ j i, |(e1 j).coeffs i| ≤ B_rgsw) := fun lvl => by
    have hlvl := hsel_supp lvl
    supp_cases hlvl with ⟨a0, a1, e0, he0, e1, ⟨he1, heq⟩⟩
    rw [ProbComp.mem_support_replicateFin_iff] at he0 he1
    exact ⟨e0, e1, heq ▸ isRGSW_rgswEncrypt _ _ _ _ _ _ _,
      fun j i => he _ (he0 j) i, fun j i => he _ (he1 j) i⟩
  choose e0_s e1_s hvalid_s he0_s he1_s using hsel_ex
  exact ⟨⟨e0_s, e1_s, hvalid_s, he0_s, he1_s⟩,
    ⟨e0_m, e1_m, isRGSW_rgswEncrypt _ _ _ _ _ _ _,
      fun j i => he _ (he0m j) i, fun j i => he _ (he1m j) i⟩⟩

/-- Correctness of `cmuxRowSelector`: under bounded secret `zSamp` (`‖z_int‖_∞ ≤ B_z`), bounded
RGSW error `eSamp` (`‖e‖_∞ ≤ B_rgsw`), `Q ≤ 2 ^ (ℓ * bDec)`, and noise threshold
`2 * p * (B_in + cmuxRowNoiseBound ...) + 2 * (p - 1) * (Q % p) < Q`,
`cmuxRowSelector` satisfies `RowSelector.CorrectWithNoiseBound B_in`. -/
theorem cmuxRowSelector_correct (m' v Q p bDec ℓ qA qB B_rgsw B_z B_in : ℕ)
    [NeZero Q] [NeZero p] (hQ_dec : Q ≤ 2 ^ (ℓ * bDec)) (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (hnoise : 2 * p * (B_in + cmuxRowNoiseBound (2 ^ m') v bDec ℓ B_rgsw Q qA qB B_z) +
      2 * (p - 1) * (Q % p) < Q) :
    (cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).CorrectWithNoiseBound B_in := by
  intro z_int ek hsk bStar lStar q_row hq cols C e_in hC hein
  dsimp only [cmuxRowSelector] at hsk
  supp_cases hsk
  rename_i hz0
  obtain ⟨⟨e0_s, e1_s, hvalid_s, he0_s, he1_s⟩, ⟨e0_m, e1_m, hvalid_m, he0_m, he1_m⟩⟩ :=
    cmuxRowSelector_query_support_valid zSamp eSamp he z_int bStar lStar q_row hq
  exact cmuxRowSelector_deterministic_correct hQ_dec hqA hqB z_int
    (hz z_int hz0) bStar lStar q_row.1 e0_s e1_s hvalid_s he0_s he1_s q_row.2 e0_m e1_m hvalid_m
    he0_m he1_m C (cols bStar) (e_in bStar) (hC bStar) (hein bStar) hnoise

/-- Concrete non-vacuity witness (`d = 2, m_col = 3, d' = 2, r = 1, q = 32, p = 2, Q = 65537`)
with signed secret `s_int = 1 - X` and `m_col ≠ d`, exercising
`dotProduct_query_eq_epochAnswer`, `hintRounding_error_le`, and `cmuxRowSelector_correct`. -/
private example :
    let s_int : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let D : Fin 2 → Fin 2 → Fin 3 → ZMod 2 := fun b i c => ((b.val + i.val + c.val : ℕ) : ZMod 2)
    let A : Matrix (Fin 3) (Fin 2) (ZMod 32) := ![![3, 5], ![7, 11], ![13, 17]]
    let H : Fin 2 → Fin 2 → Fin 2 → ZMod 32 :=
      fun b i t => ∑ c : Fin 3, ((D b i c).val : ZMod 32) * A c t
    let e_k : Fin 3 → ℤ := ![1, -1, 0]
    (∀ b i, (fun c => ((D b i c).val : ZMod 32)) ⬝ᵥ (fun c =>
        (A *ᵥ epochSecret (castPoly (q := 32) s_int) 1) c + (e_k c : ZMod 32) +
          ((32 / 2 : ℕ) : ZMod 32) *
            Pi.single (M := fun _ => ZMod 32) (2 : Fin 3) (1 : ZMod 32) c) =
      epochAnswer 32 2 s_int D H e_k 2 1 b i) ∧
    (∃ η : Fin 2 → Fin 2 → ℤ,
      (∀ b i, roundAns 1 32 (epochAnswer 32 2 s_int D H e_k 2 1) b i -
          roundHint 1 32 H b i ⬝ᵥ epochSecret (castPoly (q := 32 / 2 ^ 1) s_int) 1 =
        ((32 / 2 ^ 1 / 2 : ℕ) : ZMod (32 / 2 ^ 1)) * ((D b i 2).val : ZMod (32 / 2 ^ 1)) +
          (η b i : ZMod (32 / 2 ^ 1))) ∧
      ∀ b i, |η b i| ≤ hintRoundingNoiseBound 1 1 (∑ t : Fin 2, (s_int.coeffs t).natAbs)) ∧
    (cmuxRowSelector 1 1 65537 2 2 9 16384 8192
      (pure (Negacyclic.ofCoeffs ![1, -1]))
      (pure (Negacyclic.ofCoeffs ![1, -1]))).CorrectWithNoiseBound 0 := by
  intro s_int D A H e_k
  refine ⟨fun b i =>
      dotProduct_query_eq_epochAnswer 32 2 s_int D A H b i (fun _ => rfl) e_k 2 1,
    ?_, ?_⟩
  · obtain ⟨η, hmod, _, hbd⟩ := hintRounding_error_le (B := 2) (d' := 2) (m_col := 3) (d := 2)
      (r := 1) (q := 32) (p := 2) (B_De := 1) (by decide) (by decide) s_int D H e_k
      (fun b i => by fin_cases b <;> fin_cases i <;> decide) 2 1
    exact ⟨η, hmod, hbd⟩
  · exact cmuxRowSelector_correct 1 1 65537 2 2 9 16384 8192 1 1 0 (by decide) (by decide)
      (by decide) _ _ (fun _ hz i => by
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        fin_cases i <;> decide)
      (fun _ he i => by
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at he
        subst he
        fin_cases i <;> decide)
      (by decide)

end Cslib.Crypto.Protocols.PIR.Computational
