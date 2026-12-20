/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel -- shake: keep

/-!
# KOS '15-Style Column-Wise Field-VOLE Consistency Check for OT Extension

This module formalizes a fixed-instance, base-OT-hybrid **column-wise field-VOLE consistency
check**, output unmasking identity, adaptive malicious-receiver soundness bounds, and exact
malicious-sender simulation over an arbitrary finite field `F` (specializing directly to
`|F| = 2 ^ s`), motivated by the Keller–Orsini–Scholl [KellerOrsiniScholl2015] actively secure
oblivious transfer (OT) extension protocol (CRYPTO 2015, LNCS 9215, pp. 724–741 / ePrint 2015/546)
and backed by `CslibFrontier.Crypto.Protocols.VOLE.Basic`.

## Protocol overview

Given parameters `m : ℕ` (extended OTs), `κ : ℕ` (base OTs), and a finite ring or field `F`:

1. **Base-OT correlation (`kos15SenderMatrix`, `kos15ColumnVOLE`)**:
   - The sender holds a binary base-OT key `Δ : Fin κ → Bool`.
   - The honest receiver holds choice vector `x : Fin m → F`, uniform padding `x_pad : F`
     (combined into `Fin.snoc x x_pad : Fin (m + 1) → F`), and a uniform matrix
     `T : Fin κ → Fin (m + 1) → F`, submitting `(T i, T i + Fin.snoc x x_pad)` in column `i`.
   - A malicious receiver submits arbitrary column pairs `(T i, U i)` with column differences
     `d i = U i - T i`. The sender receives `Q i = if Δ i then U i else T i`.
   - Each column `i` forms a valid `VOLECorrelation F (m + 1)` under the binary key
     `kos15BitVec Δ i ∈ {0, 1}` (`kos15ColumnVOLE_valid`).
2. **Consistency check (`kos15Check`, `kos15LinComb`, `kos15CheckTags`)**:
   - On random challenge `χ : Fin m → F`, the honest receiver sends
     `x_check = kos15LinComb χ (Fin.snoc x x_pad)` and `t_check = kos15CheckTags χ T`.
   - The sender computes `kos15CheckTags χ Q` and checks `kos15Check Δ Q χ x_check t_check`:
     `∀ i, kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0`.
3. **Output unmasking (`kos15Masked`, `kos15ReceiverOutput`)**:
   - For binary choices `r : Fin m → Bool` (`x = kos15BitVec r`) and any hash family
     `H : Fin m → (Fin κ → F) → L`, the sender masks `X j b` with `H j (q_j - b • Δ_vec)` and
     the receiver unmasks `Y j (r j)` with `H j t_j` (`kos15_mask_input`, `kos15_correct`).

## Scope and modeling boundaries

* **Material deviation from [KellerOrsiniScholl2015]**: Actual KOS '15 runs the base OTs over a
  binary matrix (`𝔽_2`) and aggregates the consistency check in a finite extension field
  (`𝔽_{2^κ}` / `𝔽_{2^s}`) with `O(κ)` bit communication (and its original Lemma 1 had a known
  flaw later addressed by Roy CRYPTO 2022 / Diamond 2022). Here, we formalize the cleaner
  **column-wise field-VOLE** variant where base-OT columns live in `F ^ (m + 1)` (`T, U : Fin κ →
  Fin (m + 1) → F`), `Δ : Fin κ → Bool` is binary, and the receiver sends `x_check : F` together
  with `t_check : Fin κ → F`.
* **Field-size regime**: Because `Δ` is binary while matrix entries live in `F`, the soundness
  bounds `w / |F| + 2 ^ (-w)` are non-trivial (`< 1`) over large finite fields (such as
  `|F| = 2 ^ s`) and vacuous (`≥ 1`) at `F = ZMod 2`.
* **Fixed-instance base-OT hybrid**: This module does **not** formalize a uniform PPT reduction,
  an asymptotic correlation-robustness output-phase game (see
  `CslibFrontier.Crypto.Protocols.MPC.IKNP` and `IKNP/Family` for the binary semi-honest
  correlation-robustness layer), or a UC composition theorem replacing the ideal base OTs.
* **Source verification note**: Bibliographic metadata for [KellerOrsiniScholl2015] (CRYPTO 2015,
  LNCS 9215, pp. 724–741) was verified against `references.bib`; the raw paper PDF was not opened
  locally, so specific section and theorem numbers are not cited verbatim.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.kos15BitVec`, `Cslib.Crypto.Protocols.MPC.kos15MainRow`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderMatrix`, `Cslib.Crypto.Protocols.MPC.kos15ColDiff`:
  Boolean-to-`{0, 1}` embedding, main-row projection, sender base-OT matrix, and column difference.
* `Cslib.Crypto.Protocols.MPC.kos15LinComb`, `Cslib.Crypto.Protocols.MPC.kos15CheckTags`,
  `Cslib.Crypto.Protocols.MPC.kos15Check`, `Cslib.Crypto.Protocols.MPC.kos15BadCols`,
  `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE`: consistency check, bad-column set, and per-column
  VOLE view.
* `Cslib.Crypto.Protocols.MPC.kos15Masked`, `Cslib.Crypto.Protocols.MPC.kos15ReceiverOutput`:
  output-phase masking and receiver unmasking.
* `Cslib.Crypto.Protocols.MPC.KOS15SenderView`,
  `Cslib.Crypto.Protocols.MPC.kos15RealSenderView`,
  `Cslib.Crypto.Protocols.MPC.kos15MaliciousSenderSim`: structured sender transcript and real vs.
  simulated base-OT-hybrid views.

## Main results

* `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE_valid`,
  `Cslib.Crypto.Protocols.MPC.kos15CheckTags_senderMatrix`: per-column VOLE validity and additive
  check-tag decomposition.
* `Cslib.Crypto.Protocols.MPC.kos15Check_honest`, `Cslib.Crypto.Protocols.MPC.kos15_mask_input`,
  `Cslib.Crypto.Protocols.MPC.kos15ReceiverOutput_honest`,
  `Cslib.Crypto.Protocols.MPC.kos15_correct`: honest execution passes `kos15Check`, maintains the
  row correlation, and recovers `fun j => X j (r j)`.
* `Cslib.Crypto.Protocols.MPC.kos15_selectiveFailure_bound`: for any `(T, U, χ, x_check, t_check)`,
  passing over uniform `Δ` has probability at most `2 ^ (-(kos15BadCols d χ x_check).card)`.
* `Cslib.Crypto.Protocols.MPC.kos15_inconsistent_columns_prob_eq`: if two columns disagree on
  `Fin m`, the probability over uniform `χ` that some `x_check` avoids marking either bad is
  exactly `|F|⁻¹`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_honestTCheck`: with honest
  `kos15CheckTags χ T` and `Δ i₁ = Δ i₂ = true`, inconsistent columns pass with probability at
  most `|F|⁻¹`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_pairs`,
  `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness`,
  `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_of_forall_disagree`: against an
  arbitrary adaptive malicious receiver choosing `(x_check, t_check)` after seeing `χ`, `w`
  disjoint disagreeing pairs, a subset `S` disagreeing from a reference `x_ref` with at least
  `|S|` agreeing columns, or universal disagreement `≥ w` (for arbitrary `w : ℕ`) force passing
  probability at most `w / |F| + 2 ^ (-w)`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousSender_private`: exact base-OT-hybrid simulation of
  `KOS15SenderView` against any malicious sender key `Δ` and adaptive challenge strategy `advChi`.

## References

* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015], CRYPTO 2015, LNCS 9215, pp. 724–741.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Finset
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Protocol Primitives and VOLE Connection -/

section ProtocolDefinitions

/-- Embed a Boolean vector `b : Fin n → Bool` into `Fin n → F` via `false ↦ 0, true ↦ 1`. Used for
both the sender's base-OT key `Δ : Fin κ → Bool` and the receiver's choices `r : Fin m → Bool`. -/
@[expose] def kos15BitVec {n : ℕ} {F : Type*} [Zero F] [One F] (b : Fin n → Bool) : Fin n → F :=
  fun i => if b i then 1 else 0

/-- Extract the `j`-th main (non-padding) row of a column-indexed `(m + 1) × κ` matrix `M`. -/
@[expose] def kos15MainRow {m κ : ℕ} {F : Type*} (M : Fin κ → Fin (m + 1) → F) (j : Fin m) :
    Fin κ → F :=
  fun i => M i j.castSucc

/-- Matrix `Q` received by the sender from the base OTs: `Q i = if Δ i then U i else T i`. -/
@[expose] def kos15SenderMatrix {m κ : ℕ} {F : Type*}
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => if Δ i then U i else T i

/-- Column differences `d i = U i - T i` of a receiver's base-OT inputs `(T, U)`. -/
@[expose] def kos15ColDiff {m κ : ℕ} {F : Type*} [Sub F]
    (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => U i - T i

/-- Linear combination of a padded column `v : Fin (m + 1) → F` with challenge `χ : Fin m → F`:
`v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc`. -/
@[expose] def kos15LinComb {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (v : Fin (m + 1) → F) : F :=
  v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc

/-- Column-wise consistency-check tag vector `fun i => kos15LinComb χ (M i)` (applied to `T` for the
honest receiver's tags and to `Q` for the sender's recomputed tags). -/
@[expose] def kos15CheckTags {m κ : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (M : Fin κ → Fin (m + 1) → F) : Fin κ → F :=
  fun i => kos15LinComb χ (M i)

/-- Sender consistency check: for every base-OT column `i : Fin κ`,
`kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0`. -/
@[expose] def kos15Check {m κ : ℕ} {F : Type*} [Semiring F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) : Prop :=
  ∀ i : Fin κ, kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0

instance {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    Decidable (kos15Check Δ Q χ x_check t_check) :=
  inferInstanceAs
    (Decidable (∀ i : Fin κ, kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0))

/-- Sender's output-phase masked OT pairs `X j b + H j (q_j - b • Δ_vec)`. -/
def kos15Masked {m κ : ℕ} {F L : Type*} [Zero F] [One F] [Sub F] [Add L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F) : Fin m → Bool → L :=
  fun j b =>
    X j b + H j (if b then kos15MainRow Q j - kos15BitVec Δ else kos15MainRow Q j)

@[simp] theorem kos15Masked_apply {m κ : ℕ} {F L : Type*} [Zero F] [One F] [Sub F] [Add L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F) (j : Fin m) (b : Bool) :
    kos15Masked H X Δ Q j b =
      X j b + H j (if b then kos15MainRow Q j - kos15BitVec Δ else kos15MainRow Q j) := by
  rfl

/-- Receiver's output-phase unmasking `Y j (r j) - H j t_j`. -/
def kos15ReceiverOutput {m κ : ℕ} {F L : Type*} [Sub L]
    (H : Fin m → (Fin κ → F) → L) (r : Fin m → Bool)
    (T : Fin κ → Fin (m + 1) → F) (Y : Fin m → Bool → L) : Fin m → L :=
  fun j => Y j (r j) - H j (kos15MainRow T j)

@[simp] theorem kos15ReceiverOutput_apply {m κ : ℕ} {F L : Type*} [Sub L]
    (H : Fin m → (Fin κ → F) → L) (r : Fin m → Bool)
    (T : Fin κ → Fin (m + 1) → F) (Y : Fin m → Bool → L) (j : Fin m) :
    kos15ReceiverOutput H r T Y j = Y j (r j) - H j (kos15MainRow T j) := by
  rfl

/-- Each base-OT column `i : Fin κ` defines a length-`(m + 1)` VOLE / IT-MAC correlation
authenticating `d i = U i - T i` under the binary MAC key `kos15BitVec Δ i`. -/
def kos15ColumnVOLE {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    VOLECorrelation F (m + 1) where
  u := kos15ColDiff T U i
  v := T i
  delta := kos15BitVec Δ i
  w := kos15SenderMatrix Δ T U i

@[simp] theorem kos15ColumnVOLE_u {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).u = kos15ColDiff T U i := by
  rfl

@[simp] theorem kos15ColumnVOLE_v {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).v = T i := by
  rfl

@[simp] theorem kos15ColumnVOLE_delta {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).delta = kos15BitVec Δ i := by
  rfl

@[simp] theorem kos15ColumnVOLE_w {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).w = kos15SenderMatrix Δ T U i := by
  rfl

/-- Every column of the base-OT correlation satisfies `VOLECorrelation.Valid`. -/
theorem kos15ColumnVOLE_valid {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).Valid := fun j => by
  cases hΔ : Δ i <;> simp [kos15ColumnVOLE, kos15ColDiff, kos15BitVec, kos15SenderMatrix, hΔ]

/-- **Additive check-tag decomposition**: in every column `i`, the sender's check tag
`kos15CheckTags χ (kos15SenderMatrix Δ T U) i` equals
`kos15CheckTags χ T i + if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0`. -/
theorem kos15CheckTags_senderMatrix {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (i : Fin κ) :
    kos15CheckTags χ (kos15SenderMatrix Δ T U) i =
      kos15CheckTags χ T i +
        if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0 := by
  cases hΔ : Δ i <;>
    simp only [kos15CheckTags, kos15SenderMatrix, kos15LinComb, kos15ColDiff, hΔ,
      Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] <;>
    abel

end ProtocolDefinitions

/-! ### Correctness -/

section Correctness

/-- An honest receiver always passes `kos15Check`. -/
theorem kos15Check_honest {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (x : Fin m → F) (x_pad : F)
    (T : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) :
    kos15Check Δ (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)) χ
      (kos15LinComb χ (Fin.snoc x x_pad)) (kos15CheckTags χ T) := fun i => by
  simp [kos15CheckTags_senderMatrix, kos15ColDiff]

/-- **Key mask-input identity**: on the chosen branch `b = r j`, the sender's mask input equals
the receiver's row `kos15MainRow T j`; on the unchosen branch `b ≠ r j`, it is shifted by
`± kos15BitVec Δ`. -/
theorem kos15_mask_input {m κ : ℕ} {F : Type*} [Ring F]
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (j : Fin m) (b : Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15BitVec r) x_pad)
    (if b then kos15MainRow Q j - kos15BitVec Δ else kos15MainRow Q j) =
      if b = r j then kos15MainRow T j
      else if r j then kos15MainRow T j + kos15BitVec Δ
      else kos15MainRow T j - kos15BitVec Δ := funext fun i => by
  cases b <;> cases hr : r j <;> cases hΔ : Δ i <;>
    simp [kos15MainRow, kos15SenderMatrix, kos15BitVec, Fin.snoc_castSucc, hr, hΔ]

/-- For binary choices `r : Fin m → Bool`, an honest execution delivers `X j (r j)` to the
receiver for every `j : Fin m`. -/
theorem kos15ReceiverOutput_honest {m κ : ℕ} {F L : Type*} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15BitVec r) x_pad)
    kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) := funext fun j => by
  simp [kos15_mask_input r x_pad T Δ j (r j)]

/-- **Honest correctness**: for any honest receiver with binary choices `r : Fin m → Bool`
(`x = kos15BitVec r`), padding `x_pad : F`, matrix `T`, sender key `Δ`, and challenge `χ`:
1. The receiver always passes `kos15Check`.
2. Every main entry satisfies `Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0`.
3. The output phase recovers `fun j => X j (r j)`. -/
theorem kos15_correct {m κ : ℕ} {F L : Type*} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (χ : Fin m → F) :
    let x : Fin m → F := kos15BitVec r
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
    kos15Check Δ Q χ (kos15LinComb χ (Fin.snoc x x_pad)) (kos15CheckTags χ T) ∧
      (∀ (i : Fin κ) (j : Fin m), Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) :=
  ⟨kos15Check_honest Δ (kos15BitVec r) x_pad T χ,
    fun i j => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ, Fin.snoc_castSucc],
    kos15ReceiverOutput_honest H X r x_pad T Δ⟩

end Correctness

/-! ### Malicious Receiver Soundness and Selective-Failure Bounds -/

section MaliciousReceiverSoundness

/-- Columns `i : Fin κ` whose linear combination `kos15LinComb χ (d i)` disagrees with `x_check`. -/
@[expose] def kos15BadCols {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) : Finset (Fin κ) :=
  Finset.univ.filter fun i => kos15LinComb χ (d i) ≠ x_check

private theorem kos15_selectiveFailure_card_le {m κ : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    (Finset.univ.filter fun Δ : Fin κ → Bool =>
      kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check).card ≤
      2 ^ (κ - (kos15BadCols (kos15ColDiff T U) χ x_check).card) := by
  set B := kos15BadCols (kos15ColDiff T U) χ x_check
  simpa [Fintype.card_subtype_compl] using Finset.card_le_card_of_injOn
    (fun Δ : Fin κ → Bool => fun i : {i : Fin κ // i ∉ B} => Δ i.val) (fun _ _ => Finset.mem_univ _)
    fun Δ₁ h₁ Δ₂ h₂ hres => funext fun i => by
      by_cases hi : i ∈ B
      · have eq₁ := kos15CheckTags_senderMatrix Δ₁ T U χ i ▸ (Finset.mem_filter.mp h₁).2 i
        have eq₂ := kos15CheckTags_senderMatrix Δ₂ T U χ i ▸ (Finset.mem_filter.mp h₂).2 i
        cases hΔ₁ : Δ₁ i <;> cases hΔ₂ : Δ₂ i <;> simp_all [B, kos15BadCols]
      · exact congrFun hres ⟨i, hi⟩

private theorem kos15_selectiveFailure_outerMeasure_le {m κ : ℕ} {F : Type*} [Ring F]
    [DecidableEq F] (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F)
    (t_check : Fin κ → F) :
    (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool | kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check} ≤
      (2 ^ (κ - (kos15BadCols (kos15ColDiff T U) χ x_check).card) : ℝ≥0∞) / (2 ^ κ : ℝ≥0∞) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  simpa [Nat.cast_pow] using mul_le_mul_left
    (Nat.cast_le.mpr (kos15_selectiveFailure_card_le T U χ x_check t_check))
    ((2 ^ κ : ℝ≥0∞)⁻¹)

private lemma two_pow_sub_div_eq_zpow_neg {κ k : ℕ} (hk : k ≤ κ) :
    (2 : ℝ) ^ (κ - k) / (2 : ℝ) ^ κ = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num), Nat.cast_sub hk,
    sub_sub_cancel_left]

/-- **Selective-failure bound on `Δ`**: for any `(T, U, χ, x_check, t_check)`, the probability over
uniform `Δ : Fin κ → Bool` that `kos15Check` passes is at most
`2 ^ (-(kos15BadCols (kos15ColDiff T U) χ x_check).card)`. -/
theorem kos15_selectiveFailure_bound {m κ : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool | kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check}).toReal ≤
      (2 : ℝ) ^ (-((kos15BadCols (kos15ColDiff T U) χ x_check).card : ℤ)) := by
  have hle := kos15_selectiveFailure_outerMeasure_le T U χ x_check t_check
  ennreal_to_real at hle
  rwa [two_pow_sub_div_eq_zpow_neg
    (by simpa using Finset.card_le_univ (kos15BadCols (kos15ColDiff T U) χ x_check))] at hle

private theorem kos15_inconsistent_columns_outerMeasure_eq {m κ : ℕ} {F : Type*} [Field F]
    [Fintype F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  classical
  convert Cslib.Probability.toOuterMeasure_uniform_linearComb_eq
    (d := fun j : Fin m => d i₁ j.castSucc - d i₂ j.castSucc) (sub_ne_zero.mpr hne)
    (d i₂ (Fin.last m) - d i₁ (Fin.last m)) using 2
  ext χ
  simp only [Set.mem_ofPred_eq, kos15LinComb, mul_sub, Finset.sum_sub_distrib]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- **Inconsistent-column collision probability**: if two columns `i₁, i₂` disagree on some row
`j₀ : Fin m`, the probability over uniform `χ : Fin m → F` that some `x_check` avoids marking
either `i₁` or `i₂` as bad equals `(Fintype.card F : ℝ)⁻¹`. -/
theorem kos15_inconsistent_columns_prob_eq {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check}).toReal =
      (Fintype.card F : ℝ)⁻¹ := by
  have hset :
      {χ : Fin m → F |
        ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check} =
      {χ : Fin m → F | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} := by
    ext χ
    simp only [Set.mem_ofPred_eq, kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not]
    exact ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨_, rfl, h.symm⟩⟩
  rw [hset, kos15_inconsistent_columns_outerMeasure_eq hne]
  simp

/-- **Malicious receiver soundness with honest `t_check`**: whenever `Δ i₁ = Δ i₂ = true` and
`d i₁` differs from `d i₂` on `Fin m`, any adaptive choice `advX χ` with honest `kos15CheckTags χ T`
passes `kos15Check` with probability at most `(Fintype.card F : ℝ)⁻¹` over uniform
`χ : Fin m → F`. -/
theorem kos15_maliciousReceiver_soundness_honestTCheck {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {Δ : Fin κ → Bool} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (advX : (Fin m → F) → F) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15CheckTags χ T)}).toReal ≤
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans
    (kos15_inconsistent_columns_prob_eq hne).le
  exact fun χ hchk => ⟨advX χ,
    by simpa [kos15BadCols, kos15CheckTags_senderMatrix, hΔ₁] using hchk i₁,
    by simpa [kos15BadCols, kos15CheckTags_senderMatrix, hΔ₂] using hchk i₂⟩

/-- **Adaptive malicious receiver soundness from `w` disjoint disagreeing column pairs**:
if there are `w` pairwise-disjoint pairs `(a k, b k)` of base-OT columns such that `d (a k)` and
`d (b k)` disagree on `Fin m`, then for any adaptive malicious receiver `(advX, advT)` choosing
`(x_check, t_check)` after observing `χ`, the passing probability over uniform `(Δ, χ)` is at most
`(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_pairs {m κ w : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {a b : Fin w → Fin κ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hdisj : ∀ k l : Fin w, a k ≠ b l)
    (hne : ∀ k : Fin w, ∃ j : Fin m,
      kos15ColDiff T U (a k) j.castSucc ≠ kos15ColDiff T U (b k) j.castSucc)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  classical
  set d := kos15ColDiff T U
  let G (χ : Fin m → F) : Prop :=
    ∀ k : Fin w, kos15LinComb χ (d (a k)) ≠ kos15LinComb χ (d (b k))
  have hw_le_κ : w ≤ κ := by simpa using Fintype.card_le_of_injective a ha
  have htop : (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure {χ | ¬ G χ} ≤
      (w : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    let μ := (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
    refine ((μ.mono fun χ hχ => ?_).trans (MeasureTheory.measure_biUnion_finset_le (μ := μ)
      Finset.univ (fun k : Fin w =>
        {χ | kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))}))).trans_eq ?_
    · simp only [Set.mem_ofPred_eq, G, not_forall, not_ne_iff] at hχ
      exact hχ.elim fun k hk => Set.mem_biUnion (Finset.mem_univ k) hk
    · simp [μ, fun k => (hne k).elim fun _ => kos15_inconsistent_columns_outerMeasure_eq,
        div_eq_mul_inv]
  have hbot (χ : Fin m → F) (hχ : G χ) :
      (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ | kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)} ≤
      ((2 : ℝ≥0∞) ^ (κ - w)) / ((2 : ℝ≥0∞) ^ κ) := by
    let pick (k : Fin w) : Fin κ := if kos15LinComb χ (d (a k)) ≠ advX χ then a k else b k
    have hw_le_bad : w ≤ (kos15BadCols d χ (advX χ)).card := by
      simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin w))) pick
        (fun k _ => by
          have := hχ k
          dsimp only [pick]
          split_ifs <;> simp_all [kos15BadCols, ne_comm])
        (fun k _ l _ h => by grind)
    exact (kos15_selectiveFailure_outerMeasure_le T U χ (advX χ) (advT χ)).trans
      (ENNReal.div_le_div_right (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hw_le_bad κ)) _)
  have henn := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
    (Equiv.prodComm (Fin κ → Bool) (Fin m → F)) G
    (fun p => kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)) htop hbot
  ennreal_to_real at henn
  simpa [two_pow_sub_div_eq_zpow_neg hw_le_κ] using henn

/-- **Malicious receiver soundness for columns disagreeing from a reference vector `x_ref`**:
if `S : Finset (Fin κ)` is a set of columns whose main rows disagree with `x_ref : Fin m → F` and
at least `S.card` columns agree with `x_ref`, then against any adaptive malicious receiver
`(advX, advT)`, the passing probability over uniform `(Δ, χ)` is at most
`(S.card : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(S.card : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F} (x_ref : Fin m → F) (S : Finset (Fin κ))
    (hS_ne : ∀ i ∈ S, ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j)
    (hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin κ =>
      ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(S.card : ℤ)) := by
  set G := Finset.univ.filter fun i : Fin κ =>
    ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j
  let eS := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eG := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  exact kos15_maliciousReceiver_soundness_pairs
    (a := fun k => (eS k).val) (b := fun k => (eG (Fin.castLE hS_maj k)).val)
    (Subtype.val_injective.comp eS.injective)
    (Subtype.val_injective.comp (eG.injective.comp (Fin.castLE_injective hS_maj)))
    (fun k l h => by
      obtain ⟨j, hj⟩ := hS_ne _ (eS k).property
      exact hj (h ▸ (Finset.mem_filter.mp (eG _).property).2 j))
    (fun k => by
      obtain ⟨j, hj⟩ := hS_ne _ (eS k).property
      exact ⟨j, (Finset.mem_filter.mp (eG _).property).2 j ▸ hj⟩)
    advX advT

private lemma kos15_pair_weight_le {κ w t₀ g : ℕ}
    (ht₀ : 1 ≤ t₀) (htw : t₀ + 1 ≤ w) (hwk : t₀ + w ≤ κ) (hgt : κ - w < g) (hg : g ≤ κ) :
    κ * (κ - 1) ≤ w * g * (g - t₀) * 2 ^ (κ - g) := by
  rcases Nat.eq_zero_or_pos (κ - g) with hk0 | hkpos
  · obtain rfl : g = κ := by omega
    rw [Nat.sub_self, pow_zero, mul_one]
    zify [show 1 ≤ g by omega, show t₀ ≤ g by omega] at ht₀ htw hwk ⊢
    nlinarith [show (g : ℤ) - 1 ≤ w * (g - t₀) by nlinarith]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    refine le_trans ?_ (Nat.mul_le_mul_left _ (show 2 * (κ - g) ≤ 2 ^ (κ - g) by
      linarith [Nat.lt_two_pow_self (n := m), show 2 ^ (κ - g) = 2 * 2 ^ m by rw [hm, pow_succ']]))
    zify [show 1 ≤ κ by omega, show t₀ ≤ g by omega, hg, show w ≤ κ by omega] at *
    nlinarith [show (g : ℤ) ≤ w * (g - t₀) by nlinarith,
      show (κ - g : ℤ) * (κ - g + 1) ≤ w * (κ - g) by nlinarith,
      mul_nonneg (show (0 : ℤ) ≤ w * g by positivity) (show (0 : ℤ) ≤ g - t₀ by omega),
      mul_nonneg (show (0 : ℤ) ≤ w * g by positivity) (show (0 : ℤ) ≤ κ - g by omega),
      mul_nonneg (by omega : (0 : ℤ) ≤ g - 1) (by nlinarith : (0 : ℤ) ≤ (κ - g) * (κ - g - 1))]

/-- **General adaptive malicious receiver soundness without majority or `2 * w ≤ κ` assumption**:
if every candidate vector `x_ref : Fin m → F` disagrees with at least `w` base-OT columns, then
against any adaptive malicious receiver `(advX, advT)`, the passing probability over uniform
`(Δ, χ)` is at most `(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_of_forall_disagree {m κ w : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F}
    (hdisagree : ∀ x_ref : Fin m → F,
      w ≤ (Finset.univ.filter fun i : Fin κ =>
        ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · exact (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _).trans_eq (by simp)
  have hκpos : 0 < κ := Nat.pos_of_ne_zero fun h => hwpos.not_ge (by simpa [h] using hdisagree 0)
  set d := kos15ColDiff T U
  let color : Fin κ → (Fin m → F) := fun i j => d i j.castSucc
  let C (c : Fin m → F) : Finset (Fin κ) := Finset.univ.filter (color · = c)
  obtain ⟨cstar, -, hcap⟩ := Finset.exists_max_image Finset.univ (fun c => (C c).card) ⟨0, by simp⟩
  set t₀ := (C cstar).card
  have ht₀_pos : 1 ≤ t₀ := ((Finset.one_le_card (s := C (color ⟨0, hκpos⟩))).mpr
    ⟨⟨0, hκpos⟩, by simp [C]⟩).trans (hcap _ (Finset.mem_univ _))
  have hdis_cstar : w ≤ (C cstar)ᶜ.card := by
    simpa [C, color, Function.ne_iff, Finset.compl_filter] using hdisagree cstar
  have htwk : t₀ + w ≤ κ := (Nat.add_le_add_left hdis_cstar t₀).trans_eq (by simp [t₀])
  by_cases hwt : w ≤ t₀
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hdis_cstar
    simpa [hScard] using kos15_maliciousReceiver_soundness cstar S
      (fun i hi => Function.ne_iff.mp (by simpa [C] using hSsub hi))
      (by simpa [hScard, t₀, C, color, funext_iff] using hwt) advX advT
  have hkk_pos : (0 : ℝ) < (κ * (κ - 1) : ℕ) := by exact_mod_cast Nat.mul_pos hκpos (by omega)
  let f (χ : Fin m → F) : ℝ := ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
    {Δ | kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)}).toReal
  let Off := (Finset.univ : Finset (Fin κ)).offDiag.filter fun q => color q.1 ≠ color q.2
  let P_set (χ : Fin m → F) := Off.filter fun q => kos15LinComb χ (d q.1) = kos15LinComb χ (d q.2)
  let α : ℝ := (w : ℝ) / (κ * (κ - 1) : ℕ)
  have hpt (χ : Fin m → F) : f χ ≤ (2 : ℝ) ^ (-(w : ℤ)) + α * (P_set χ).card := by
    set G := Finset.univ.filter fun i : Fin κ => kos15LinComb χ (d i) = advX χ
    have hbad : (kos15BadCols d χ (advX χ)).card = κ - G.card := by
      simpa [kos15BadCols, G, ← Finset.compl_filter] using Finset.card_compl G
    refine (hbad ▸ kos15_selectiveFailure_bound T U χ (advX χ) (advT χ)).trans ?_
    by_cases hg : G.card ≤ κ - w
    · exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
        (le_add_of_nonneg_right (by positivity))
    have hP_ge : G.card * (G.card - t₀) ≤ (P_set χ).card := by
      refine le_trans ?_ (Finset.card_le_card
        (s := (G ×ˢ G).filter fun q => color q.1 ≠ color q.2) fun q hq => by grind)
      simpa [Finset.sdiff_eq_filter, Finset.card_filter, Finset.sum_product, C, ne_comm] using
        Finset.sum_le_sum fun i₁ (_ : i₁ ∈ G) =>
          (Nat.sub_le_sub_left (hcap _ (Finset.mem_univ _)) G.card).trans (Finset.le_card_sdiff _ _)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [zpow_neg, zpow_natCast, div_mul_eq_mul_div, le_div_iff₀ hkk_pos,
      inv_mul_le_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ _)]
    exact_mod_cast (kos15_pair_weight_le ht₀_pos (by omega) htwk (by omega)
      (by simpa using Finset.card_le_univ G)).trans
      (Nat.mul_le_mul_right _ (by simpa [mul_assoc] using Nat.mul_le_mul_left w hP_ge))
  calc _ = (∑ χ, f χ) / Fintype.card (Fin m → F) := by
        simp only [f, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
          Set.mem_ofPred_eq, ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul,
          ← Nat.cast_sum, Finset.card_filter, Fintype.sum_prod_type_right]
    _ ≤ (∑ χ, ((2 : ℝ) ^ (-(w : ℤ)) + α * (P_set χ).card)) / Fintype.card (Fin m → F) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => hpt χ) (by positivity)
    _ = (2 : ℝ) ^ (-(w : ℤ)) + α * ((∑ χ, ((P_set χ).card : ℝ)) / Fintype.card (Fin m → F)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ (by positivity), mul_div_assoc]
    _ = (2 : ℝ) ^ (-(w : ℤ)) + α * ((Off.card : ℝ) / Fintype.card F) := by
        congr 2
        rw [← Nat.cast_sum]
        simp only [P_set, Finset.card_filter]
        rw [Finset.sum_comm]
        simp only [← Finset.card_filter, Nat.cast_sum, Finset.sum_div]
        rw [Finset.sum_eq_card_nsmul (b := (Fintype.card F : ℝ)⁻¹), nsmul_eq_mul, div_eq_mul_inv]
        intro q hq
        obtain ⟨_, hj⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hq).2
        simpa only [Set.mem_ofPred_eq, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
          (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal _).symm.trans
            (congrArg ENNReal.toReal (kos15_inconsistent_columns_outerMeasure_eq (d := d) hj))
    _ ≤ (2 : ℝ) ^ (-(w : ℤ)) + α * ((κ * (κ - 1) : ℕ) / (Fintype.card F : ℝ)) := by
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq
          (by simp [Finset.offDiag_card, Nat.mul_sub_one])
    _ = _ := by rw [div_mul_div_cancel₀ hkk_pos.ne', add_comm]

end MaliciousReceiverSoundness

/-! ### Malicious Sender Privacy (Exact Base-OT-Hybrid Simulation) -/

section MaliciousSenderPrivacy

/-- Transcript observed by a malicious sender in the base-OT hybrid model: the received base-OT
matrix `Q`, the consistency-check scalar `xCheck`, and the consistency-check tag vector `tCheck`. -/
@[ext]
structure KOS15SenderView (m κ : ℕ) (F : Type*) where
  /-- Base-OT output matrix received by the sender (`Q i = if Δ i then U i else T i`). -/
  Q : Fin κ → Fin (m + 1) → F
  /-- Consistency-check scalar `x_check : F` sent by the receiver. -/
  xCheck : F
  /-- Consistency-check tag vector `t_check : Fin κ → F` sent by the receiver. -/
  tCheck : Fin κ → F

/-- Real distribution of the receiver's transcript seen by a malicious sender holding base-OT key
`Δ` and adaptive challenge strategy `advChi`, in the base-OT hybrid model. -/
noncomputable def kos15RealSenderView {m κ : ℕ} {F : Type*} [Semiring F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF (KOS15SenderView m κ F) := do
  let x_pad ← PMF.uniformOfFintype F
  let T ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  let χ := advChi Q
  return ⟨Q, kos15LinComb χ (Fin.snoc x x_pad), kos15CheckTags χ T⟩

/-- Explicit simulator for a malicious sender in the base-OT hybrid model: samples uniform `Q`,
computes `χ := advChi Q`, samples uniform `xCheck : F`, and solves the consistency-check equation
for `tCheck i = kos15CheckTags χ Q i - if Δ i then xCheck else 0`. -/
noncomputable def kos15MaliciousSenderSim {m κ : ℕ} {F : Type*} [Ring F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF (KOS15SenderView m κ F) := do
  let Q ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let χ := advChi Q
  let xCheck ← PMF.uniformOfFintype F
  return ⟨Q, xCheck, fun i => kos15CheckTags χ Q i - if Δ i then xCheck else 0⟩

/-- Specification of `kos15RealSenderView` as a nested `PMF.bind`. -/
theorem kos15RealSenderView_eq {m κ : ℕ} {F : Type*} [Semiring F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15RealSenderView x Δ advChi =
      (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun T =>
          let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
          let χ := advChi Q
          PMF.pure ⟨Q, kos15LinComb χ (Fin.snoc x x_pad), kos15CheckTags χ T⟩ := by
  rfl

/-- Specification of `kos15MaliciousSenderSim` as a nested `PMF.bind`. -/
theorem kos15MaliciousSenderSim_eq {m κ : ℕ} {F : Type*} [Ring F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15MaliciousSenderSim Δ advChi =
      (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun Q =>
        (PMF.uniformOfFintype F).bind fun xCheck =>
          PMF.pure ⟨Q, xCheck,
            fun i => kos15CheckTags (advChi Q) Q i - if Δ i then xCheck else 0⟩ := by
  rfl

private def kos15SenderMatrixEquiv {m κ : ℕ} {F : Type*} [AddGroup F]
    (x : Fin m → F) (x_pad : F) (Δ : Fin κ → Bool) :
    (Fin κ → Fin (m + 1) → F) ≃ (Fin κ → Fin (m + 1) → F) where
  toFun T := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  invFun Q i := if Δ i then Q i - Fin.snoc x x_pad else Q i
  left_inv T := funext fun i => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]
  right_inv Q := funext fun i => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]

/-- **Exact privacy against a malicious sender** (base-OT hybrid model): for every receiver input
`x : Fin m → F`, malicious sender key `Δ : Fin κ → Bool`, and adaptive challenge strategy `advChi`,
the simulated view `kos15MaliciousSenderSim Δ advChi` has the exact same `PMF` as
`kos15RealSenderView x Δ advChi`. -/
theorem kos15_maliciousSender_private {m κ : ℕ} {F : Type*} [Ring F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15RealSenderView x Δ advChi = kos15MaliciousSenderSim Δ advChi := by
  rw [kos15RealSenderView_eq, kos15MaliciousSenderSim_eq]
  calc _ = (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun Q =>
          PMF.pure ⟨Q, kos15LinComb (advChi Q) (Fin.snoc x x_pad),
            fun i => kos15CheckTags (advChi Q) Q i -
              if Δ i then kos15LinComb (advChi Q) (Fin.snoc x x_pad) else 0⟩ := by
        congr 1 with x_pad : 1
        relabel_uniform (kos15SenderMatrixEquiv x x_pad Δ) with T
        exact congrArg PMF.pure (KOS15SenderView.ext rfl rfl (funext fun i =>
          eq_sub_iff_add_eq.mpr (kos15Check_honest Δ x x_pad T (advChi _) i).symm))
    _ = _ := by
        pmf_swap with Q
        relabel_uniform (Equiv.addRight (∑ j : Fin m, advChi Q j * x j)) with x_pad
        simp [kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc]

end MaliciousSenderPrivacy

end Cslib.Crypto.Protocols.MPC
