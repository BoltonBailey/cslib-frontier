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
# KOS '15-Style Column-Wise Subfield-VOLE Consistency Check (`#11047`)

This module formalizes an intermediate fixed-instance, base-OT-hybrid **column-wise subfield-VOLE
consistency check** over `GF(2) ⊆ F` (`[CharP F 2]`), output unmasking identity, adaptive
malicious-receiver consistency-check soundness bounds, and check-phase sender-view simulation over a
characteristic-`2` finite field `F` (such as `|F| = 2 ^ s` with `s ≥ 2`), motivated by the
Keller-Orsini-Scholl [KellerOrsiniScholl2015] actively secure oblivious transfer (OT) extension
protocol (CRYPTO 2015, LNCS 9215, pp. 724-741 / ePrint 2015/546) and backed by
`CslibFrontier.Crypto.Protocols.VOLE.Basic`. Full KOS '15 OT extension remains open under `#11047`.

## Protocol overview

Given parameters `m : ℕ` (extended OTs), `κ : ℕ` (base OTs), and a characteristic-`2` ring or field
`F` (`[CharP F 2]`):

1. **Subfield-VOLE base-OT correlation (`kos15SubfieldCols`, `kos15SenderMatrix`,
   `kos15ColumnVOLE`)**:
   - The sender holds a binary base-OT key `Δ : Fin κ → Bool`.
   - The honest receiver holds binary choice vector `r : Fin m → Bool`, uniform field padding
     `x_pad : F`, uniform binary main rows `T_main : Fin κ → Fin m → Bool`, and uniform field
     blinding row `T_pad : Fin κ → F`, submitting `(T_main i, fun j => T_main i j ^^ r j)` on the
     `m` main rows (lifted into `{0, 1} ⊆ F` via `kos15BitVec`) and `(T_pad i, T_pad i + x_pad)` on
     the blinding row (`kos15SubfieldCols`).
   - A malicious receiver submits arbitrary binary main rows `(T_main i, U_main i)` and field
     blinding rows `(T_pad i, U_pad i)`. Because `[CharP F 2]`, every main-row column difference
     equals `kos15BitVec (fun j => U_main i j ^^ T_main i j) ∈ {0, 1} ^ m`
     (`kos15ColDiff_main_eq_bitVec_xor`).
   - Each column `i` forms a valid `VOLECorrelation F (m + 1)` under the binary key
     `kos15BitVec Δ i ∈ {0, 1}` (`kos15ColumnVOLE_valid`).
2. **Consistency check (`kos15Check`, `kos15LinComb`, `kos15CheckTags`)**:
   - On random challenge `χ : Fin m → F`, the honest receiver sends
     `x_check = kos15LinComb χ (Fin.snoc (kos15BitVec r) x_pad)` and `t_check = kos15CheckTags χ T`.
   - The sender computes `kos15CheckTags χ Q` and checks `kos15Check Δ Q χ x_check t_check`:
     `∀ i, kos15CheckTags χ Q i = t_check i + if Δ i then x_check else 0`.
3. **Output unmasking (`kos15Masked`, `kos15ReceiverOutput`)**:
   - For binary choices `r : Fin m → Bool` and any hash family `H : Fin m → (Fin κ → F) → L`, the
     sender masks `X j b` with `H j (q_j - b • Δ_vec)` and the receiver unmasks `Y j (r j)` with
     `H j t_j` (`kos15_mask_input`, `kos15SubfieldVOLE_correct`).

## Scope and modeling boundaries

* **Intermediate column-wise subfield-VOLE variant (`#11047`)**: Actual [KellerOrsiniScholl2015]
  runs binary base OTs on all rows (including `s` binary padding rows) and aggregates the
  consistency check into a single `GF(2 ^ s)` tag with `O(κ)` bit communication (and its original
  Lemma 1 had a known flaw later addressed by Roy CRYPTO 2022 / Diamond 2022). Here we formalize an
  intermediate column-wise `GF(2) ⊆ F` subfield-VOLE step (`#11047`) where the `m` main rows are
  binary (`T_main, U_main : Fin κ → Fin m → Bool`), the blinding row lives in `F`
  (`T_pad, U_pad : Fin κ → F`), `Δ : Fin κ → Bool` is binary, and the receiver sends `x_check : F`
  together with `t_check : Fin κ → F`.
* **Binary main-row typing and `[CharP F 2]` (`GF(2) ⊆ F`)**: Restricting `T_main, U_main` to
  `Bool` under `[CharP F 2]` enforces binary OT choices at the ideal base-OT / subfield-VOLE
  interface: every column difference on the `m` main rows lies in `{0, 1} ^ m`
  (`kos15ColDiff_main_eq_bitVec_xor`), soundness quantifies over binary references
  `r_ref : Fin m → Bool`, and on every `r_ref`-agreeing column `kos15Masked` evaluates `H j` only
  on `t_j` and `t_j ± kos15BitVec Δ` (`kos15_mask_input`), ruling out the non-Boolean main-row
  shift bypass that arises if `T, U` are widened to unconstrained `F ^ (m + 1)` over `|F| ≥ 3`.
* **Single weight-`1` `x_pad : F` one-time pad**: `kos15LinComb` masks `∑ j, χ j * v j.castSucc` by
  a single uniform `x_pad : F` with fixed coefficient `1` rather than challenge-weighted binary
  padding rows; this exact one-time pad over `F` is what gives `0` statistical simulation error even
  when a malicious sender chooses `χ = advChi Q` adaptively after observing `Q`.
* **Check-phase view-only sender simulation**: `KOS15SubfieldVOLESenderCheckView` (`Q`, `xCheck`,
  `tCheck`) and `kos15SubfieldVOLE_maliciousSender_checkView_eq` simulate only the consistency-check
  transcript observed by the sender, without modeling the output-phase ciphertexts
  `Y = kos15Masked H X Δ Q`, the joint honest-receiver output `kos15ReceiverOutput`, or extraction
  of a malicious sender's effective OT inputs.
* **Field-size regime and fixed-instance hybrid**: Soundness bounds `w / |F| + 2 ^ (-w)` are
  non-trivial (`< 1`) over extension fields `|F| = 2 ^ s` with `s ≥ 2` and vacuous (`≥ 1`) at
  `F = ZMod 2`. Uniform PPT reductions, output-phase correlation-robustness games, and UC
  base-OT composition remain open under `#11047`.
* **Source verification note**: Bibliographic metadata for [KellerOrsiniScholl2015] (CRYPTO 2015,
  LNCS 9215, pp. 724-741) was verified against `references.bib`; the raw paper PDF was not opened
  locally, so specific section and theorem numbers are not cited verbatim.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.kos15BitVec`, `Cslib.Crypto.Protocols.MPC.kos15SubfieldCols`,
  `Cslib.Crypto.Protocols.MPC.kos15MainRow`, `Cslib.Crypto.Protocols.MPC.kos15SenderMatrix`,
  `Cslib.Crypto.Protocols.MPC.kos15ColDiff`: Boolean-to-`{0, 1}` embedding, subfield-VOLE column
  assembly, main-row projection, sender base-OT matrix, and column difference.
* `Cslib.Crypto.Protocols.MPC.kos15LinComb`, `Cslib.Crypto.Protocols.MPC.kos15CheckTags`,
  `Cslib.Crypto.Protocols.MPC.kos15Check`, `Cslib.Crypto.Protocols.MPC.kos15BadCols`,
  `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE`: consistency check, bad-column set, and per-column
  VOLE view.
* `Cslib.Crypto.Protocols.MPC.kos15Masked`, `Cslib.Crypto.Protocols.MPC.kos15ReceiverOutput`:
  output-phase masking and receiver unmasking.
* `Cslib.Crypto.Protocols.MPC.KOS15SubfieldVOLESenderCheckView`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLERealSenderCheckView`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLEMaliciousSenderCheckSim`: check-phase sender
  transcript and real vs. simulated base-OT-hybrid check views.

## Main results

* `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE_valid`,
  `Cslib.Crypto.Protocols.MPC.kos15ColDiff_main_eq_bitVec_xor`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldCols_xor_eq_add`,
  `Cslib.Crypto.Protocols.MPC.kos15CheckTags_senderMatrix`: per-column VOLE validity,
  characteristic-`2` binary main-row difference invariant, and additive check-tag decomposition.
* `Cslib.Crypto.Protocols.MPC.kos15Check_honest`, `Cslib.Crypto.Protocols.MPC.kos15_mask_input`,
  `Cslib.Crypto.Protocols.MPC.kos15ReceiverOutput_honest`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_correct`: honest execution passes `kos15Check`,
  keeps mask queries in `{t_j, t_j ± kos15BitVec Δ}`, and recovers `fun j => X j (r j)`.
* `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_selectiveFailure_bound`: passing `kos15Check` over
  uniform `Δ` has probability at most `2 ^ (-(kos15BadCols d χ x_check).card)`.
* `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_inconsistent_columns_prob_eq`: if two columns
  disagree on `Fin m`, the probability over uniform `χ` that some `x_check` avoids marking either
  bad is `|F|⁻¹`.
* `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_maliciousReceiver_soundness_honestTCheck`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_maliciousReceiver_soundness_pairs`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_maliciousReceiver_soundness`,
  `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_maliciousReceiver_soundness_of_forall_disagree`:
  adaptive malicious-receiver consistency-check soundness steps toward `#11047` over `[CharP F 2]`
  against binary references `r_ref : Fin m → Bool`, bounded by `w / |F| + 2 ^ (-w)`.
* `Cslib.Crypto.Protocols.MPC.kos15SubfieldVOLE_maliciousSender_checkView_eq`: base-OT-hybrid
  check-phase view simulation of `KOS15SubfieldVOLESenderCheckView` against any malicious sender
  key `Δ` and adaptive challenge strategy `advChi` (`#11047`).

## References

* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015], CRYPTO 2015, LNCS 9215, pp. 724-741.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Finset
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Protocol Primitives and Subfield-VOLE Connection -/

section ProtocolDefinitions

/-- Embed a Boolean vector `b : Fin n → Bool` into `Fin n → F` via `false ↦ 0, true ↦ 1`. Used for
both the sender's base-OT key `Δ : Fin κ → Bool` and the receiver's binary rows and choices. -/
@[expose] def kos15BitVec {n : ℕ} {F : Type*} [Zero F] [One F] (b : Fin n → Bool) : Fin n → F :=
  fun i => if b i then 1 else 0

/-- Assemble a column-indexed `(m + 1) × κ` subfield-VOLE matrix over `F` from `m` binary main rows
`M_main : Fin κ → Fin m → Bool` (embedded via `kos15BitVec`) and one `F`-valued blinding row
`M_pad : Fin κ → F`. -/
@[expose] def kos15SubfieldCols {m κ : ℕ} {F : Type*} [Zero F] [One F]
    (M_main : Fin κ → Fin m → Bool) (M_pad : Fin κ → F) : Fin κ → Fin (m + 1) → F :=
  fun i => Fin.snoc (kos15BitVec (M_main i)) (M_pad i)

/-- Extract the `j`-th main (non-padding) row of a column-indexed `(m + 1) × κ` matrix `M`. -/
@[expose] def kos15MainRow {m κ : ℕ} {F : Type*} (M : Fin κ → Fin (m + 1) → F) (j : Fin m) :
    Fin κ → F :=
  fun i => M i j.castSucc

/-- Matrix `Q` received by the sender from the subfield-VOLE base OTs on binary main rows
`(T_main, U_main)` and `F`-valued blinding rows `(T_pad, U_pad)`. -/
@[expose] def kos15SenderMatrix {m κ : ℕ} {F : Type*} [Zero F] [One F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) : Fin κ → Fin (m + 1) → F :=
  fun i => if Δ i then kos15SubfieldCols U_main U_pad i else kos15SubfieldCols T_main T_pad i

/-- Column differences `d i = U i - T i` of a receiver's subfield-VOLE base-OT inputs
`(T_main, T_pad)` and `(U_main, U_pad)`. -/
@[expose] def kos15ColDiff {m κ : ℕ} {F : Type*} [Zero F] [One F] [Sub F]
    (T_main U_main : Fin κ → Fin m → Bool) (T_pad U_pad : Fin κ → F) :
    Fin κ → Fin (m + 1) → F :=
  fun i => kos15SubfieldCols U_main U_pad i - kos15SubfieldCols T_main T_pad i

/-- Linear combination of a padded column `v : Fin (m + 1) → F` with challenge `χ : Fin m → F`:
`v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc`. -/
@[expose] def kos15LinComb {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (v : Fin (m + 1) → F) : F :=
  v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc

/-- Column-wise consistency-check tag vector `fun i => kos15LinComb χ (M i)`. -/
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

/-- Each subfield-VOLE base-OT column `i : Fin κ` defines a length-`(m + 1)` VOLE / IT-MAC
correlation authenticating `kos15ColDiff T_main U_main T_pad U_pad i` under `kos15BitVec Δ i`. -/
def kos15ColumnVOLE {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) (i : Fin κ) :
    VOLECorrelation F (m + 1) where
  u := kos15ColDiff T_main U_main T_pad U_pad i
  v := kos15SubfieldCols T_main T_pad i
  delta := kos15BitVec Δ i
  w := kos15SenderMatrix Δ T_main U_main T_pad U_pad i

@[simp] theorem kos15ColumnVOLE_u {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T_main U_main T_pad U_pad i).u =
      kos15ColDiff T_main U_main T_pad U_pad i := by
  rfl

@[simp] theorem kos15ColumnVOLE_v {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T_main U_main T_pad U_pad i).v = kos15SubfieldCols T_main T_pad i := by
  rfl

@[simp] theorem kos15ColumnVOLE_delta {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T_main U_main T_pad U_pad i).delta = kos15BitVec Δ i := by
  rfl

@[simp] theorem kos15ColumnVOLE_w {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T_main U_main T_pad U_pad i).w =
      kos15SenderMatrix Δ T_main U_main T_pad U_pad i := by
  rfl

/-- Every column of the subfield-VOLE base-OT correlation satisfies `VOLECorrelation.Valid`. -/
theorem kos15ColumnVOLE_valid {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T_main U_main T_pad U_pad i).Valid := fun j => by
  cases hΔ : Δ i <;>
    simp [kos15ColumnVOLE, kos15ColDiff, kos15BitVec, kos15SenderMatrix, hΔ]

/-- In characteristic `2`, every main-row column difference of `kos15ColDiff` lies in `{0, 1}` and
equals `kos15BitVec (fun j => U_main i j ^^ T_main i j)`. -/
theorem kos15ColDiff_main_eq_bitVec_xor {m κ : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (T_main U_main : Fin κ → Fin m → Bool) (T_pad U_pad : Fin κ → F) (i : Fin κ) :
    (fun j : Fin m => kos15ColDiff T_main U_main T_pad U_pad i j.castSucc) =
      kos15BitVec (fun j => U_main i j ^^ T_main i j) := funext fun j => by
  cases hT : T_main i j <;> cases hU : U_main i j <;>
    simp [kos15ColDiff, kos15SubfieldCols, kos15BitVec, hT, hU, CharTwo.neg_eq]

/-- In characteristic `2`, XORing `T_main i` with binary choice bits `r` and shifting `T_pad i` by
`x_pad` adds `Fin.snoc (kos15BitVec r) x_pad` to `kos15SubfieldCols T_main T_pad i`. -/
theorem kos15SubfieldCols_xor_eq_add {m κ : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (T_main : Fin κ → Fin m → Bool) (r : Fin m → Bool)
    (T_pad : Fin κ → F) (x_pad : F) (i : Fin κ) :
    kos15SubfieldCols (fun i' j => T_main i' j ^^ r j) (fun i' => T_pad i' + x_pad) i =
      kos15SubfieldCols T_main T_pad i + Fin.snoc (kos15BitVec r) x_pad := by
  funext k
  refine Fin.lastCases (by simp [kos15SubfieldCols]) (fun j => ?_) k
  cases hT : T_main i j <;> cases hr : r j <;>
    simp [kos15SubfieldCols, kos15BitVec, hT, hr, CharTwo.add_self_eq_zero]

/-- **Additive check-tag decomposition**: in every column `i`, the sender's check tag
`kos15CheckTags χ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) i` equals
`kos15CheckTags χ (kos15SubfieldCols T_main T_pad) i + if Δ i then kos15LinComb χ (d i) else 0`. -/
theorem kos15CheckTags_senderMatrix {m κ : ℕ} {F : Type*} [Ring F]
    (Δ : Fin κ → Bool) (T_main U_main : Fin κ → Fin m → Bool)
    (T_pad U_pad : Fin κ → F) (χ : Fin m → F) (i : Fin κ) :
    kos15CheckTags χ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) i =
      kos15CheckTags χ (kos15SubfieldCols T_main T_pad) i +
        if Δ i then kos15LinComb χ (kos15ColDiff T_main U_main T_pad U_pad i) else 0 := by
  cases hΔ : Δ i <;>
    simp only [kos15CheckTags, kos15SenderMatrix, kos15LinComb, kos15ColDiff, hΔ,
      Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] <;>
    abel

end ProtocolDefinitions

/-! ### Correctness -/

section Correctness

/-- In characteristic `2`, an honest subfield-VOLE receiver with binary choices `r : Fin m → Bool`
always passes `kos15Check`. -/
theorem kos15Check_honest {m κ : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (Δ : Fin κ → Bool) (r : Fin m → Bool) (x_pad : F)
    (T_main : Fin κ → Fin m → Bool) (T_pad : Fin κ → F) (χ : Fin m → F) :
    let T := kos15SubfieldCols T_main T_pad
    let Q := kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r j)
      T_pad (fun i => T_pad i + x_pad)
    kos15Check Δ Q χ (kos15LinComb χ (Fin.snoc (kos15BitVec r) x_pad)) (kos15CheckTags χ T) :=
  fun i => by
    simp [kos15CheckTags_senderMatrix, kos15ColDiff,
      kos15SubfieldCols_xor_eq_add T_main r T_pad x_pad i]

/-- **Key mask-input identity**: on the chosen branch `b = r j`, the sender's mask input equals
the receiver's row `kos15MainRow T j`; on the unchosen branch `b ≠ r j`, it is shifted by
`± kos15BitVec Δ`. -/
theorem kos15_mask_input {m κ : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (r : Fin m → Bool) (x_pad : F) (T_main : Fin κ → Fin m → Bool) (T_pad : Fin κ → F)
    (Δ : Fin κ → Bool) (j : Fin m) (b : Bool) :
    let T := kos15SubfieldCols T_main T_pad
    let Q := kos15SenderMatrix Δ T_main (fun i k => T_main i k ^^ r k)
      T_pad (fun i => T_pad i + x_pad)
    (if b then kos15MainRow Q j - kos15BitVec Δ else kos15MainRow Q j) =
      if b = r j then kos15MainRow T j
      else if r j then kos15MainRow T j + kos15BitVec Δ
      else kos15MainRow T j - kos15BitVec Δ := funext fun i => by
  cases b <;> cases hr : r j <;> cases hT : T_main i j <;> cases hΔ : Δ i <;>
    simp [kos15MainRow, kos15SenderMatrix, kos15SubfieldCols, kos15BitVec, hr, hT, hΔ,
      CharTwo.add_self_eq_zero, CharTwo.neg_eq]

/-- For binary choices `r : Fin m → Bool` in characteristic `2`, an honest execution delivers
`X j (r j)` to the receiver for every `j : Fin m`. -/
theorem kos15ReceiverOutput_honest {m κ : ℕ} {F L : Type*} [Ring F] [CharP F 2] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T_main : Fin κ → Fin m → Bool) (T_pad : Fin κ → F)
    (Δ : Fin κ → Bool) :
    let T := kos15SubfieldCols T_main T_pad
    let Q := kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r j)
      T_pad (fun i => T_pad i + x_pad)
    kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) := funext fun j => by
  simp [kos15_mask_input r x_pad T_main T_pad Δ j (r j)]

/-- Intermediate base-OT-hybrid step for the column-wise `GF(2) ⊆ F` subfield-VOLE consistency-check
variant toward `#11047` (falls short of the binary-padding / aggregated-tag OT extension of
[KellerOrsiniScholl2015], which remains open under `#11047`): for any honest receiver with binary
choices `r : Fin m → Bool`, field padding `x_pad : F`, binary main rows `T_main`, field blinding
row `T_pad`, sender key `Δ`, and challenge `χ` over `[Ring F] [CharP F 2]`:
1. The receiver always passes `kos15Check`.
2. Every main entry satisfies
   `Q i j.castSucc = T i j.castSucc + if Δ i then kos15BitVec r j else 0`.
3. The output phase recovers `fun j => X j (r j)`. -/
theorem kos15SubfieldVOLE_correct {m κ : ℕ} {F L : Type*} [Ring F] [CharP F 2] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T_main : Fin κ → Fin m → Bool) (T_pad : Fin κ → F)
    (Δ : Fin κ → Bool) (χ : Fin m → F) :
    let x : Fin m → F := kos15BitVec r
    let T := kos15SubfieldCols T_main T_pad
    let Q := kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r j)
      T_pad (fun i => T_pad i + x_pad)
    kos15Check Δ Q χ (kos15LinComb χ (Fin.snoc x x_pad)) (kos15CheckTags χ T) ∧
      (∀ (i : Fin κ) (j : Fin m), Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) :=
  ⟨kos15Check_honest Δ r x_pad T_main T_pad χ,
    fun i j => by
      cases hΔ : Δ i <;>
        simp [kos15SenderMatrix, hΔ, kos15SubfieldCols_xor_eq_add T_main r T_pad x_pad i],
    kos15ReceiverOutput_honest H X r x_pad T_main T_pad Δ⟩

end Correctness

/-! ### Malicious Receiver Soundness and Selective-Failure Bounds -/

section MaliciousReceiverSoundness

/-- Columns `i : Fin κ` whose linear combination `kos15LinComb χ (d i)` disagrees with `x_check`. -/
@[expose] def kos15BadCols {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) : Finset (Fin κ) :=
  Finset.univ.filter fun i => kos15LinComb χ (d i) ≠ x_check

private theorem kos15_selectiveFailure_card_le {m κ : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (T_main U_main : Fin κ → Fin m → Bool) (T_pad U_pad : Fin κ → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    (Finset.univ.filter fun Δ : Fin κ → Bool =>
      kos15Check Δ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) χ x_check t_check).card ≤
      2 ^ (κ - (kos15BadCols (kos15ColDiff T_main U_main T_pad U_pad) χ x_check).card) := by
  set B := kos15BadCols (kos15ColDiff T_main U_main T_pad U_pad) χ x_check
  simpa [Fintype.card_subtype_compl] using Finset.card_le_card_of_injOn
    (fun Δ : Fin κ → Bool => fun i : {i : Fin κ // i ∉ B} => Δ i.val) (fun _ _ => Finset.mem_univ _)
    fun Δ₁ h₁ Δ₂ h₂ hres => funext fun i => by
      by_cases hi : i ∈ B
      · have eq₁ := kos15CheckTags_senderMatrix Δ₁ T_main U_main T_pad U_pad χ i ▸
          (Finset.mem_filter.mp h₁).2 i
        have eq₂ := kos15CheckTags_senderMatrix Δ₂ T_main U_main T_pad U_pad χ i ▸
          (Finset.mem_filter.mp h₂).2 i
        cases hΔ₁ : Δ₁ i <;> cases hΔ₂ : Δ₂ i <;> simp_all [B, kos15BadCols]
      · exact congrFun hres ⟨i, hi⟩

private theorem kos15_selectiveFailure_outerMeasure_le {m κ : ℕ} {F : Type*} [Ring F]
    [DecidableEq F] (T_main U_main : Fin κ → Fin m → Bool) (T_pad U_pad : Fin κ → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    (PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool |
          kos15Check Δ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) χ x_check t_check} ≤
      (2 ^ (κ - (kos15BadCols (kos15ColDiff T_main U_main T_pad U_pad) χ x_check).card) : ℝ≥0∞) /
        (2 ^ κ : ℝ≥0∞) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  simpa [Nat.cast_pow] using mul_le_mul_left
    (Nat.cast_le.mpr (kos15_selectiveFailure_card_le T_main U_main T_pad U_pad χ x_check t_check))
    ((2 ^ κ : ℝ≥0∞)⁻¹)

private lemma two_pow_sub_div_eq_zpow_neg {κ k : ℕ} (hk : k ≤ κ) :
    (2 : ℝ) ^ (κ - k) / (2 : ℝ) ^ κ = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num), Nat.cast_sub hk,
    sub_sub_cancel_left]

/-- Intermediate base-OT-hybrid selective-failure step for the column-wise subfield-VOLE
consistency-check variant toward `#11047` (full KOS '15 OT extension remains open under `#11047`):
for any `(T_main, U_main, T_pad, U_pad, χ, x_check, t_check)`, the probability over uniform
`Δ : Fin κ → Bool` that `kos15Check` passes is at most
`2 ^ (-(kos15BadCols (kos15ColDiff T_main U_main T_pad U_pad) χ x_check).card)`. -/
theorem kos15SubfieldVOLE_selectiveFailure_bound {m κ : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (T_main U_main : Fin κ → Fin m → Bool) (T_pad U_pad : Fin κ → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool |
          kos15Check Δ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) χ x_check t_check}).toReal ≤
      (2 : ℝ) ^
        (-((kos15BadCols (kos15ColDiff T_main U_main T_pad U_pad) χ x_check).card : ℤ)) := by
  have hle := kos15_selectiveFailure_outerMeasure_le T_main U_main T_pad U_pad χ x_check t_check
  ennreal_to_real at hle
  rwa [two_pow_sub_div_eq_zpow_neg (by
    simpa using Finset.card_le_univ
      (kos15BadCols (kos15ColDiff T_main U_main T_pad U_pad) χ x_check))] at hle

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

/-- **Inconsistent-column collision probability** (`#11047`): if two columns `i₁, i₂` disagree on
some row `j₀ : Fin m`, the probability over uniform `χ : Fin m → F` that some `x_check` avoids
marking either `i₁` or `i₂` as bad equals `(Fintype.card F : ℝ)⁻¹`. -/
theorem kos15SubfieldVOLE_inconsistent_columns_prob_eq {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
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

/-- Intermediate base-OT-hybrid step for the column-wise `GF(2) ⊆ F` subfield-VOLE consistency-check
variant toward `#11047` (full KOS '15 OT extension remains open under `#11047`): whenever
`Δ i₁ = Δ i₂ = true` and columns `i₁, i₂` differ on `Fin m`, any adaptive choice `advX χ` with
honest `kos15CheckTags χ (kos15SubfieldCols T_main T_pad)` passes `kos15Check` with probability at
most `(Fintype.card F : ℝ)⁻¹` over uniform `χ : Fin m → F`. -/
theorem kos15SubfieldVOLE_maliciousReceiver_soundness_honestTCheck {m κ : ℕ} {F : Type*}
    [Field F] [Fintype F]
    {T_main U_main : Fin κ → Fin m → Bool} {T_pad U_pad : Fin κ → F}
    {Δ : Fin κ → Bool} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T_main U_main T_pad U_pad i₁ j₀.castSucc ≠
      kos15ColDiff T_main U_main T_pad U_pad i₂ j₀.castSucc)
    (advX : (Fin m → F) → F) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          kos15Check Δ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) χ (advX χ)
            (kos15CheckTags χ (kos15SubfieldCols T_main T_pad))}).toReal ≤
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans
    (kos15SubfieldVOLE_inconsistent_columns_prob_eq hne).le
  exact fun χ hchk => ⟨advX χ,
    by simpa [kos15BadCols, kos15CheckTags_senderMatrix, hΔ₁] using hchk i₁,
    by simpa [kos15BadCols, kos15CheckTags_senderMatrix, hΔ₂] using hchk i₂⟩

/-- Intermediate base-OT-hybrid step for the column-wise `GF(2) ⊆ F` subfield-VOLE consistency-check
variant toward `#11047` (full KOS '15 OT extension remains open under `#11047`): if there are `w`
pairwise-disjoint pairs `(a k, b k)` of base-OT columns disagreeing on `Fin m`, then for any
adaptive malicious receiver `(advX, advT)` choosing `(x_check, t_check)` after observing `χ`, the
passing probability over uniform `(Δ, χ)` is at most `(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-w)`. -/
theorem kos15SubfieldVOLE_maliciousReceiver_soundness_pairs {m κ w : ℕ} {F : Type*}
    [Field F] [Fintype F]
    {T_main U_main : Fin κ → Fin m → Bool} {T_pad U_pad : Fin κ → F}
    {a b : Fin w → Fin κ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hdisj : ∀ k l : Fin w, a k ≠ b l)
    (hne : ∀ k : Fin w, ∃ j : Fin m,
      kos15ColDiff T_main U_main T_pad U_pad (a k) j.castSucc ≠
        kos15ColDiff T_main U_main T_pad U_pad (b k) j.castSucc)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T_main U_main T_pad U_pad) p.2
            (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  classical
  set d := kos15ColDiff T_main U_main T_pad U_pad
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
        {Δ | kos15Check Δ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) χ (advX χ) (advT χ)} ≤
      ((2 : ℝ≥0∞) ^ (κ - w)) / ((2 : ℝ≥0∞) ^ κ) := by
    let pick (k : Fin w) : Fin κ := if kos15LinComb χ (d (a k)) ≠ advX χ then a k else b k
    have hw_le_bad : w ≤ (kos15BadCols d χ (advX χ)).card := by
      simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin w))) pick
        (fun k _ => by
          have := hχ k
          dsimp only [pick]
          split_ifs <;> simp_all [kos15BadCols, ne_comm])
        (fun k _ l _ h => by grind)
    exact (kos15_selectiveFailure_outerMeasure_le T_main U_main T_pad U_pad χ (advX χ)
      (advT χ)).trans
      (ENNReal.div_le_div_right (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hw_le_bad κ)) _)
  have henn := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le
    (Equiv.prodComm (Fin κ → Bool) (Fin m → F)) G
    (fun p => kos15Check p.1 (kos15SenderMatrix p.1 T_main U_main T_pad U_pad) p.2
      (advX p.2) (advT p.2)) htop hbot
  ennreal_to_real at henn
  simpa [two_pow_sub_div_eq_zpow_neg hw_le_κ] using henn

/-- Intermediate base-OT-hybrid step for the column-wise `GF(2) ⊆ F` subfield-VOLE consistency-check
variant toward `#11047` (falls short of the binary-padding / aggregated-tag OT extension of
[KellerOrsiniScholl2015], which remains open under `#11047`): if `S : Finset (Fin κ)` is a set of
columns whose main rows disagree with the binary choice vector `r_ref : Fin m → Bool`
(`kos15BitVec r_ref`) and at least `S.card` columns agree with `r_ref`, then against any adaptive
malicious receiver `(advX, advT)`, the passing probability over uniform `(Δ, χ)` is at most
`(S.card : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(S.card : ℤ))`. -/
theorem kos15SubfieldVOLE_maliciousReceiver_soundness {m κ : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {T_main U_main : Fin κ → Fin m → Bool} {T_pad U_pad : Fin κ → F}
    (r_ref : Fin m → Bool) (S : Finset (Fin κ))
    (hS_ne : ∀ i ∈ S, ∃ j : Fin m,
      kos15ColDiff T_main U_main T_pad U_pad i j.castSucc ≠ kos15BitVec r_ref j)
    (hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin κ =>
      ∀ j : Fin m,
        kos15ColDiff T_main U_main T_pad U_pad i j.castSucc = kos15BitVec r_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T_main U_main T_pad U_pad) p.2
            (advX p.2) (advT p.2)}).toReal ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(S.card : ℤ)) := by
  set G := Finset.univ.filter fun i : Fin κ =>
    ∀ j : Fin m, kos15ColDiff T_main U_main T_pad U_pad i j.castSucc = kos15BitVec r_ref j
  let eS := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eG := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  exact kos15SubfieldVOLE_maliciousReceiver_soundness_pairs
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

private lemma kos15_weight_le {κ w t₀ g : ℕ}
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

/-- Intermediate base-OT-hybrid step for the column-wise `GF(2) ⊆ F` subfield-VOLE consistency-check
variant toward `#11047` (falls short of the binary-padding / aggregated-tag OT extension of
[KellerOrsiniScholl2015], which remains open under `#11047`): over `[Field F] [CharP F 2]`, if
every binary choice vector `r_ref : Fin m → Bool` (`kos15BitVec r_ref`) disagrees on `Fin m` with
at least `w` base-OT columns, then against any adaptive malicious receiver `(advX, advT)` (without
majority or `2 * w ≤ κ` assumptions), the passing probability over uniform `(Δ, χ)` is at most
`(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15SubfieldVOLE_maliciousReceiver_soundness_of_forall_disagree {m κ w : ℕ} {F : Type*}
    [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {T_main U_main : Fin κ → Fin m → Bool} {T_pad U_pad : Fin κ → F}
    (hdisagree : ∀ r_ref : Fin m → Bool,
      w ≤ (Finset.univ.filter fun i : Fin κ =>
        ∃ j : Fin m,
          kos15ColDiff T_main U_main T_pad U_pad i j.castSucc ≠ kos15BitVec r_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T_main U_main T_pad U_pad) p.2
            (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  set d := kos15ColDiff T_main U_main T_pad U_pad
  let col (i : Fin κ) (j : Fin m) : F := d i j.castSucc
  let C (c : Fin m → F) : Finset (Fin κ) := Finset.univ.filter (col · = c)
  obtain ⟨rstar, -, hcapB⟩ := Finset.exists_max_image Finset.univ
    (fun r => (C (kos15BitVec r)).card) ⟨default, Finset.mem_univ _⟩
  set t₀ := (C (kos15BitVec rstar)).card
  have hdis : w ≤ (C (kos15BitVec rstar))ᶜ.card := by
    simpa [C, col, Function.ne_iff, Finset.compl_filter] using hdisagree rstar
  by_cases hwt : w ≤ t₀
  · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hdis
    simpa [hScard] using kos15SubfieldVOLE_maliciousReceiver_soundness rstar S
      (fun i hi => Function.ne_iff.mp (by simpa [C] using hSsub hi))
      (by simpa [hScard, t₀, C, col, funext_iff] using hwt) advX advT
  have hw : t₀ + w ≤ κ := (Nat.add_le_add_left hdis t₀).trans_eq (by simp [t₀])
  have hC (i : Fin κ) : (C (col i)).card ≤ t₀ := by
    simpa only [col, d, kos15ColDiff_main_eq_bitVec_xor] using hcapB _ (Finset.mem_univ _)
  have ht : 1 ≤ t₀ := (hC ⟨0, by omega⟩).trans' (Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [C]⟩)
  have hk : (0 : ℝ) < (κ * (κ - 1) : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  let f (χ : Fin m → F) : ℝ := ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
    {Δ | kos15Check Δ (kos15SenderMatrix Δ T_main U_main T_pad U_pad) χ (advX χ) (advT χ)}).toReal
  let Off := (Finset.univ : Finset (Fin κ)).offDiag.filter fun q => col q.1 ≠ col q.2
  let P_set (χ : Fin m → F) := Off.filter fun q => kos15LinComb χ (d q.1) = kos15LinComb χ (d q.2)
  have hpt (χ : Fin m → F) : f χ ≤ 2 ^ (-(w : ℤ)) + w / ↑(κ * (κ - 1)) * (P_set χ).card := by
    let G := (kos15BadCols d χ (advX χ))ᶜ
    have hbad : (kos15BadCols d χ (advX χ)).card = κ - G.card := by simpa [G] using G.card_compl
    refine (hbad ▸ kos15SubfieldVOLE_selectiveFailure_bound
      T_main U_main T_pad U_pad χ (advX χ) (advT χ)).trans ?_
    by_cases hg : G.card ≤ κ - w
    · exact le_add_of_le_of_nonneg (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
    have hP : G.card * (G.card - t₀) ≤ (P_set χ).card := by
      refine le_trans ?_ (Finset.card_le_card (s := (G ×ˢ G).filter fun q => col q.1 ≠ col q.2)
        fun _ _ => by grind [kos15BadCols, Finset.mem_compl])
      simpa [Finset.sdiff_eq_filter, Finset.card_filter, Finset.sum_product, C, ne_comm] using
        Finset.sum_le_sum fun i (_ : i ∈ G) =>
          (Nat.sub_le_sub_left (hC i) G.card).trans (Finset.le_card_sdiff _ _)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀' hk, zpow_neg, mul_inv_le_iff₀ (by positivity)]
    exact_mod_cast (kos15_weight_le ht (by omega) hw (by omega) (by simpa using G.card_le_univ))
      |>.trans (Nat.mul_le_mul_right _ (by simpa [mul_assoc] using Nat.mul_le_mul_left w hP))
  have hsum : ((∑ χ, ((P_set χ).card : ℝ)) / Fintype.card (Fin m → F)) ≤
      (κ * (κ - 1) : ℕ) / (Fintype.card F : ℝ) := by
    simp only [← Nat.cast_sum, P_set, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter, Nat.cast_sum, Finset.sum_div]
    rw [(Finset.sum_eq_card_nsmul fun q hq => by
      obtain ⟨_, hj⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hq).2
      simpa only [Set.mem_ofPred_eq, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
        (Probability.PMF.toOuterMeasure_uniformOfFintype_toReal _).symm.trans
          (congrArg ENNReal.toReal (kos15_inconsistent_columns_outerMeasure_eq (d := d) hj))),
      nsmul_eq_mul, ← div_eq_mul_inv]
    gcongr
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp [Nat.mul_sub_one])
  refine le_of_eq_of_le (b := (∑ χ, f χ) / Fintype.card (Fin m → F))
    (by simp only [f, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
          Set.mem_ofPred_eq, ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul,
          ← Nat.cast_sum, Finset.card_filter, Fintype.sum_prod_type_right])
    (((div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => hpt χ) (by positivity)).trans_eq
      (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc, add_comm,
            Fintype.card_ne_zero])).trans (add_le_add_left
      ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (div_mul_div_cancel₀ hk.ne')) _))

end MaliciousReceiverSoundness

/-! ### Malicious Sender Check-Phase View Simulation (Base-OT Hybrid) -/

section MaliciousSenderCheckPrivacy

/-- Check-phase transcript observed by a malicious sender in the subfield-VOLE base-OT hybrid
model: the received base-OT matrix `Q`, the consistency-check scalar `xCheck`, and the
consistency-check tag vector `tCheck` (excluding output-phase ciphertexts `Y`). -/
@[ext]
structure KOS15SubfieldVOLESenderCheckView (m κ : ℕ) (F : Type) where
  /-- Base-OT output matrix received by the sender (`Q i = if Δ i then U i else T i`). -/
  Q : Fin κ → Fin (m + 1) → F
  /-- Consistency-check scalar `x_check : F` sent by the receiver. -/
  xCheck : F
  /-- Consistency-check tag vector `t_check : Fin κ → F` sent by the receiver. -/
  tCheck : Fin κ → F

/-- Real distribution of the check-phase transcript seen by a malicious sender holding base-OT key
`Δ` and adaptive challenge strategy `advChi` when the honest receiver holds binary choice vector
`r : Fin m → Bool`, uniform `x_pad : F`, uniform binary main rows `T_main`, and uniform `T_pad`. -/
noncomputable def kos15SubfieldVOLERealSenderCheckView {m κ : ℕ} {F : Type}
    [Semiring F] [Fintype F]
    (r : Fin m → Bool) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF (KOS15SubfieldVOLESenderCheckView m κ F) := do
  let x_pad ← PMF.uniformOfFintype F
  let T_main ← PMF.uniformOfFintype (Fin κ → Fin m → Bool)
  let T_pad ← PMF.uniformOfFintype (Fin κ → F)
  let T := kos15SubfieldCols T_main T_pad
  let Q := kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r j)
    T_pad (fun i => T_pad i + x_pad)
  let χ := advChi Q
  return ⟨Q, kos15LinComb χ (Fin.snoc (kos15BitVec r) x_pad), kos15CheckTags χ T⟩

/-- Check-phase view simulator for a malicious sender in the subfield-VOLE base-OT hybrid model:
samples uniform `Q_main : Fin κ → Fin m → Bool` and `Q_pad : Fin κ → F` to form
`Q := kos15SubfieldCols Q_main Q_pad`, computes `χ := advChi Q`, samples uniform `xCheck : F`, and
sets `tCheck i = kos15CheckTags χ Q i - if Δ i then xCheck else 0`. -/
noncomputable def kos15SubfieldVOLEMaliciousSenderCheckSim {m κ : ℕ} {F : Type}
    [Ring F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF (KOS15SubfieldVOLESenderCheckView m κ F) := do
  let Q_main ← PMF.uniformOfFintype (Fin κ → Fin m → Bool)
  let Q_pad ← PMF.uniformOfFintype (Fin κ → F)
  let Q := kos15SubfieldCols Q_main Q_pad
  let χ := advChi Q
  let xCheck ← PMF.uniformOfFintype F
  return ⟨Q, xCheck, fun i => kos15CheckTags χ Q i - if Δ i then xCheck else 0⟩

/-- Specification of `kos15SubfieldVOLERealSenderCheckView` as nested `PMF.bind`s. -/
theorem kos15SubfieldVOLERealSenderCheckView_eq {m κ : ℕ} {F : Type} [Semiring F] [Fintype F]
    (r : Fin m → Bool) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15SubfieldVOLERealSenderCheckView r Δ advChi =
      (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin m → Bool)).bind fun T_main =>
          (PMF.uniformOfFintype (Fin κ → F)).bind fun T_pad =>
            let T := kos15SubfieldCols T_main T_pad
            let Q := kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r j)
              T_pad (fun i => T_pad i + x_pad)
            let χ := advChi Q
            PMF.pure ⟨Q, kos15LinComb χ (Fin.snoc (kos15BitVec r) x_pad), kos15CheckTags χ T⟩ := by
  rfl

/-- Specification of `kos15SubfieldVOLEMaliciousSenderCheckSim` as nested `PMF.bind`s. -/
theorem kos15SubfieldVOLEMaliciousSenderCheckSim_eq {m κ : ℕ} {F : Type} [Ring F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15SubfieldVOLEMaliciousSenderCheckSim Δ advChi =
      (PMF.uniformOfFintype (Fin κ → Fin m → Bool)).bind fun Q_main =>
        (PMF.uniformOfFintype (Fin κ → F)).bind fun Q_pad =>
          (PMF.uniformOfFintype F).bind fun xCheck =>
            let Q := kos15SubfieldCols Q_main Q_pad
            PMF.pure ⟨Q, xCheck,
              fun i => kos15CheckTags (advChi Q) Q i - if Δ i then xCheck else 0⟩ := by
  rfl

private def kos15SenderMainEquiv {m κ : ℕ} (r : Fin m → Bool) (Δ : Fin κ → Bool) :
    (Fin κ → Fin m → Bool) ≃ (Fin κ → Fin m → Bool) where
  toFun T_main i j := if Δ i then T_main i j ^^ r j else T_main i j
  invFun Q_main i j := if Δ i then Q_main i j ^^ r j else Q_main i j
  left_inv T_main := funext fun i => funext fun j => by
    cases hΔ : Δ i <;> cases hT : T_main i j <;> cases hr : r j <;> simp [hΔ, hT, hr]
  right_inv Q_main := funext fun i => funext fun j => by
    cases hΔ : Δ i <;> cases hQ : Q_main i j <;> cases hr : r j <;> simp [hΔ, hQ, hr]

private def kos15SenderPadEquiv {κ : ℕ} {F : Type*} [AddGroup F]
    (x_pad : F) (Δ : Fin κ → Bool) : (Fin κ → F) ≃ (Fin κ → F) where
  toFun T_pad i := if Δ i then T_pad i + x_pad else T_pad i
  invFun Q_pad i := if Δ i then Q_pad i - x_pad else Q_pad i
  left_inv T_pad := funext fun i => by cases hΔ : Δ i <;> simp [hΔ]
  right_inv Q_pad := funext fun i => by cases hΔ : Δ i <;> simp [hΔ]

private lemma kos15SenderMatrix_eq_subfieldCols {m κ : ℕ} {F : Type*} [AddGroup F]
    [One F] (r : Fin m → Bool) (x_pad : F) (Δ : Fin κ → Bool)
    (T_main : Fin κ → Fin m → Bool) (T_pad : Fin κ → F) :
    kos15SenderMatrix Δ T_main (fun i j => T_main i j ^^ r j)
        T_pad (fun i => T_pad i + x_pad) =
      kos15SubfieldCols (kos15SenderMainEquiv r Δ T_main)
        (kos15SenderPadEquiv x_pad Δ T_pad) := funext fun i => by
  cases hΔ : Δ i <;>
    simp [kos15SenderMatrix, kos15SubfieldCols, kos15SenderMainEquiv, kos15SenderPadEquiv, hΔ]

/-- Intermediate base-OT-hybrid check-phase view simulation step for the column-wise `GF(2) ⊆ F`
subfield-VOLE variant toward `#11047` (covers only `KOS15SubfieldVOLESenderCheckView` using the
weight-`1` `x_pad : F` one-time pad, without output-phase ciphertexts `Y`, joint honest-receiver
output `kos15ReceiverOutput`, or sender-input extraction; full KOS '15 OT extension remains open
under `#11047`): over `[Ring F] [CharP F 2] [Fintype F]`, for every binary receiver choice vector
`r : Fin m → Bool`, malicious sender key `Δ : Fin κ → Bool`, and adaptive challenge strategy
`advChi`, `kos15SubfieldVOLEMaliciousSenderCheckSim Δ advChi` equals
`kos15SubfieldVOLERealSenderCheckView r Δ advChi`. -/
theorem kos15SubfieldVOLE_maliciousSender_checkView_eq {m κ : ℕ} {F : Type}
    [Ring F] [CharP F 2] [Fintype F]
    (r : Fin m → Bool) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15SubfieldVOLERealSenderCheckView r Δ advChi =
      kos15SubfieldVOLEMaliciousSenderCheckSim Δ advChi := by
  rw [kos15SubfieldVOLERealSenderCheckView_eq, kos15SubfieldVOLEMaliciousSenderCheckSim_eq]
  calc _ = (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin m → Bool)).bind fun Q_main =>
          (PMF.uniformOfFintype (Fin κ → F)).bind fun Q_pad =>
            let Q := kos15SubfieldCols Q_main Q_pad
            PMF.pure ⟨Q, kos15LinComb (advChi Q) (Fin.snoc (kos15BitVec r) x_pad),
              fun i => kos15CheckTags (advChi Q) Q i -
                if Δ i then kos15LinComb (advChi Q) (Fin.snoc (kos15BitVec r) x_pad) else 0⟩ := by
        congr 1 with x_pad : 1
        relabel_uniform (kos15SenderMainEquiv r Δ) with T_main
        relabel_uniform (kos15SenderPadEquiv x_pad Δ) with T_pad
        have hQ := kos15SenderMatrix_eq_subfieldCols r x_pad Δ T_main T_pad
        refine congrArg PMF.pure (KOS15SubfieldVOLESenderCheckView.ext hQ ?_ (funext fun i => ?_))
        · rw [hQ]
        · rw [← hQ]
          exact eq_sub_iff_add_eq.mpr
            (kos15Check_honest Δ r x_pad T_main T_pad (advChi _) i).symm
    _ = _ := by
        pmf_swap with Q_main Q_pad
        let Q := kos15SubfieldCols Q_main Q_pad
        relabel_uniform (Equiv.addRight (∑ j : Fin m, advChi Q j * kos15BitVec r j)) with x_pad
        simp [Q, kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc]

end MaliciousSenderCheckPrivacy

end Cslib.Crypto.Protocols.MPC
