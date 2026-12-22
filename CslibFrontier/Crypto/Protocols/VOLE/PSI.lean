/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.OKVS
public import CslibFrontier.Crypto.Protocols.VOLE.World
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Unhashed Linear VOLE-PSI Core from a Linear OKVS

This module formalizes the unhashed linear VOLE-OPRF and receiver-side private set intersection
(PSI) core underlying the VOLE-PSI protocol of Rindal and Schoppmann [RindalSchoppmann2021],
built from a linear oblivious key-value store (`Cslib.Crypto.OKVS.LinearOKVS`)
[GarimellaPinkasRosulekTrieuYanai2021; PinkasRosulekTrieuYanai2020] and one vector oblivious
linear evaluation (VOLE) correlation of length `m`
(`Cslib.Crypto.Protocols.VOLE.VOLECorrelation`). The receiver holds keys `Y : Fin nY → K`, the
sender holds keys `X : Fin nX → K`, and `H : K → R` is a public key embedding. From the ideal
VOLE functionality the receiver obtains `(u, v)` and the sender obtains a key `Δ` and tags `w`
satisfying `w i = u i * Δ + v i`.

1. The receiver encodes a store `P` with `O.decode P (Y i) = H (Y i)` and sends the witness
   commitment `A = P - u` (`voleReceiverMessage`).
2. The sender adjusts its tags `B = w + A * Δ = v + Δ • P` (`voleSenderKey`) and sends its
   unhashed linear evaluations `senderOPRF x = O.decode B x - Δ * H x` for `x ∈ X`
   (`voleSenderMessage`).
3. The receiver computes `receiverOPRF y = O.decode v y` and outputs the receiver-side matches
   `volePSIReceiverOutput O c msg Y = {y ∈ Y | ∃ a, msg a = receiverOPRF y}`.

Because `senderOPRF x = receiverOPRF x + Δ * (O.decode P x - H x)` (`senderOPRF_eq`), the two
evaluations agree on every encoded key, so `volePSIReceiverOutput` always contains the true
intersection (no false negatives, `inter_subset_volePSIReceiverOutput`). Over a finite field `F`,
for any key with `O.decode P x ≠ H x` the sender's value is uniform over `Δ`
(`senderOPRF_uniform`), giving exact `1 / |F|` collision probability (`senderOPRF_collision_prob`)
and an `nX * nY / |F|` union bound on non-member collisions (`voleOPRF_falsePositive_le`). Under
the ideal VOLE distribution `voleIdealDist F m`, randomness over both `v` and `Δ` rules out
receiver-side `O.decode v y₁ = O.decode v y₂` collisions as well
(`voleIdealDist_senderOPRF_eq_receiverOPRF_prob`), so `volePSIReceiverOutput` recovers the exact
intersection except with probability at most `nX * nY / |F|`
(`volePSIReceiverOutput_ne_inter_prob_le`, `volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist`).
In both `voleIdealDist` and the cached ideal VOLE world (`voleWorld`), the PSI sender's view
`((Δ, w), A)` is exactly uniform (`voleIdealDist_map_psiSenderView`,
`volePSI_ideal_receiver_private`, `volePSISenderViewWorld_eq_uniform`), establishing exact
zero-error semi-honest receiver privacy.

## Scope and limitations

* **Omitted outer hash `H₂`:** In [RindalSchoppmann2021], the multi-point OPRF applies an outer
  correlation-robust or random-oracle hash `H₂(x, O.decode B x - Δ * H₁ x)` (and
  `H₂(y, O.decode v y)`). This module omits `H₂` and formalizes only the unhashed linear
  VOLE-OPRF core. Without `H₂`, `senderOPRF` is affine-linear in `Δ` and is not a PRF: knowing
  even one non-member `x ∉ Y` with `O.decode P x ≠ H x` and its value `senderOPRF x` recovers
  `Δ = (senderOPRF x - O.decode v x) / (O.decode P x - H x)` (`delta_eq_of_senderOPRF`) and lets
  the receiver evaluate `senderOPRF` on arbitrary keys.
  `CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed` adds the
  key-bound outer random oracle `H₂`, tag shuffling, and concrete semi-honest ideal-VOLE,
  fixed-input, query-bounded NPROM sender-privacy bounds (under `X.Nodup` and a decode-collision
  bound or `HasSlack`).
* **No sender privacy:** Sender privacy (hiding `X \ Y` from the receiver) is not proved here and
  cannot hold for the unhashed linear core without the outer hash `H₂` (concrete semi-honest
  ideal-VOLE, fixed-input, query-bounded NPROM sender-privacy bounds under `X.Nodup` and a
  decode-collision bound or `HasSlack` are proved in
  `CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed`).
* **Pairwise separation / non-member non-collision premise:** Exact intersection recovery in
  `volePSIReceiverOutput_ne_inter_prob_le` assumes pairwise separation
  `O.decode P (X a) ≠ H (X a) ∨ O.row (X a) ≠ O.row (Y b)` for distinct `X a ≠ Y b` (and
  `volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist` specializes this for general OKVSes using
  non-member non-collision `O.decode P (X a) ≠ H (X a)` for `X a ∉ Y`). Bounding the probability
  that an OKVS encoding satisfies `O.decode P (X a) ≠ H (X a)` (e.g., via random-oracle or
  row-independence assumptions on `O` and `H`) is out of scope.
* **Model boundary:** Privacy results cover semi-honest receiver privacy in the ideal VOLE model
  only; malicious security, hashing/cuckoo extensions, and circuit-PSI variants from
  [RindalSchoppmann2021] are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PSI.voleReceiverMessage`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleSenderKey`,
  `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF`,
  `Cslib.Crypto.Protocols.VOLE.PSI.receiverOPRF`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleSenderMessage`: protocol messages and unhashed linear
  VOLE-OPRF core evaluations.
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput`: the receiver-computable PSI output.
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSISenderViewProgram`: the protocol program recording the
  PSI sender's view in one session of `voleWorld`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF_eq`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_eq_of_decode_eq`,
  `Cslib.Crypto.Protocols.VOLE.PSI.inter_subset_volePSIReceiverOutput`,
  `Cslib.Crypto.Protocols.VOLE.PSI.delta_eq_of_senderOPRF`: OPRF identity, zero false negatives
  for the receiver-computable output, and deterministic `Δ` recovery on the unhashed linear core.
* `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF_uniform`,
  `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF_collision_prob`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_falsePositive_le`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleIdealDist_senderOPRF_eq_receiverOPRF_prob`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleIdealDist_receiverOPRF_eq_receiverOPRF_prob`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleIdealDist_senderOPRF_eq_senderOPRF_prob`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput_ne_inter_prob_le`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist`:
  uniformity of non-encoded evaluations, exact `1 / |F|` collision laws over `Δ` and
  `voleIdealDist`, and `nX * nY / |F|` exact intersection recovery for `volePSIReceiverOutput`.
* `Cslib.Crypto.Protocols.VOLE.PSI.voleIdealDist_map_psiSenderView`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSI_ideal_receiver_private`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSISenderViewWorld_eq_uniform`: exact zero-error
  semi-honest receiver privacy in `voleIdealDist` and `voleWorld`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRosulekTrieuYanai2020]
-/

public section

open Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal

namespace Cslib.Crypto.Protocols.VOLE.PSI

/-! ### 1. The unhashed linear VOLE-OPRF core and receiver-side PSI -/

section Protocol

variable {K R : Type*} [CommRing R] {m : ℕ}

/-- The receiver's single message `A = P - u`: its OKVS store `P` masked by the VOLE vector `u`
via `voleCommitWitness`. -/
@[expose] def voleReceiverMessage (c : VOLECorrelation R m) (P : Fin m → R) : Fin m → R :=
  voleCommitWitness P c.u

/-- The sender's derived key vector `B = w + A * Δ`, reusing `voleAdjustReceiver`. -/
@[expose] def voleSenderKey (c : VOLECorrelation R m) (A : Fin m → R) : Fin m → R :=
  voleAdjustReceiver c.w A c.delta

variable (O : LinearOKVS K R m) (H : K → R)

/-- The sender's unhashed linear VOLE-OPRF core evaluation at `x`:
`O.decode B x - Δ * H x`. -/
@[expose] def senderOPRF (c : VOLECorrelation R m) (P : Fin m → R) (x : K) : R :=
  O.decode (voleSenderKey c (voleReceiverMessage c P)) x - c.delta * H x

/-- The receiver's unhashed linear VOLE-OPRF core evaluation at `y`: `O.decode v y`. -/
@[expose] def receiverOPRF (c : VOLECorrelation R m) (y : K) : R :=
  O.decode c.v y

/-- The sender's single message: its unhashed linear evaluations on its `nX` keys. -/
@[expose] def voleSenderMessage {nX : ℕ} (c : VOLECorrelation R m) (P : Fin m → R)
    (X : Fin nX → K) : Fin nX → R :=
  fun a => senderOPRF O H c P (X a)

/-- The receiver-side PSI output, computed from the sender's message and the receiver's own data:
the receiver keys whose evaluation appears in the sender's message. -/
@[expose] def volePSIReceiverOutput [DecidableEq K] [DecidableEq R] {nX nY : ℕ}
    (c : VOLECorrelation R m) (msg : Fin nX → R) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image Y).filter fun y => ∃ a, msg a = receiverOPRF O c y

/-- For a valid VOLE correlation, the sender's derived key is `B = v + Δ • P`. -/
theorem voleSenderKey_eq {c : VOLECorrelation R m} (hc : c.Valid) (P : Fin m → R) :
    voleSenderKey c (voleReceiverMessage c P) = c.v + c.delta • P := by
  funext j
  simp only [voleSenderKey, voleReceiverMessage, voleAdjustReceiver_voleCommitWitness hc,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The linear VOLE-OPRF identity**: for a valid correlation,
`senderOPRF x = receiverOPRF x + Δ * (O.decode P x - H x)`. -/
theorem senderOPRF_eq {c : VOLECorrelation R m} (hc : c.Valid) (P : Fin m → R) (x : K) :
    senderOPRF O H c P x = receiverOPRF O c x + c.delta * (O.decode P x - H x) := by
  rw [senderOPRF, receiverOPRF, voleSenderKey_eq hc, LinearOKVS.decode_add,
    LinearOKVS.decode_smul]
  ring

/-- **Agreement on an encoded key**: if `O.decode P x = H x`, then for every valid VOLE
correlation the sender and receiver evaluations agree at `x`. -/
theorem voleOPRF_eq_of_decode_eq {c : VOLECorrelation R m} (hc : c.Valid)
    {P : Fin m → R} {x : K} (hx : O.decode P x = H x) :
    senderOPRF O H c P x = receiverOPRF O c x := by
  rw [senderOPRF_eq O H hc, hx, sub_self, mul_zero, add_zero]

/-- **Zero false negatives for the receiver-side PSI output**: for every valid VOLE correlation
and store `P` encoding `H` on `Y`, the receiver-computable output `volePSIReceiverOutput`
contains `X ∩ Y`. -/
theorem inter_subset_volePSIReceiverOutput [DecidableEq K] [DecidableEq R] {nX nY : ℕ}
    {c : VOLECorrelation R m} (hc : c.Valid) {Y : Fin nY → K} {P : Fin m → R}
    (hP : ∀ i, O.decode P (Y i) = H (Y i)) (X : Fin nX → K) :
    Finset.univ.image X ∩ Finset.univ.image Y ⊆
      volePSIReceiverOutput O c (voleSenderMessage O H c P X) Y := by
  intro y hy
  obtain ⟨hyX, hyY⟩ := Finset.mem_inter.1 hy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hyX
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hyY
  exact Finset.mem_filter.2 ⟨hyY, a, by
    rw [voleSenderMessage, ← hb, voleOPRF_eq_of_decode_eq O H hc (hP b)]⟩

end Protocol

/-! ### 2. False positives and exact intersection recovery -/

section FalsePositive

variable {K F : Type*} [Field F] [Fintype F] {m : ℕ} (O : LinearOKVS K F m) (H : K → F)

omit [Fintype F] in
/-- **Key recovery without an outer hash**: for any valid VOLE correlation `c`, knowing the
unhashed `senderOPRF` value at a single key `x` with `O.decode P x ≠ H x` recovers `c.delta`
deterministically from `(P, v)`. -/
theorem delta_eq_of_senderOPRF {c : VOLECorrelation F m} (hc : c.Valid) (P : Fin m → F) {x : K}
    (hx : O.decode P x ≠ H x) :
    (senderOPRF O H c P x - receiverOPRF O c x) / (O.decode P x - H x) = c.delta := by
  rw [senderOPRF_eq O H hc, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.2 hx)]

/-- **Uniformity of a non-encoded sender evaluation**: with the receiver's VOLE vectors `(u, v)`
and store `P` fixed (hence also its message `A = P - u`), if `O.decode P x ≠ H x` then
`senderOPRF` at `x` is uniformly distributed over the sender's uniform key `Δ`. -/
theorem senderOPRF_uniform (u v P : Fin m → F) {x : K} (hx : O.decode P x ≠ H x) :
    (PMF.uniformOfFintype F).map (fun Δ => senderOPRF O H (voleSample u v Δ) P x) =
      PMF.uniformOfFintype F := by
  relabel_uniform ((Equiv.mulRight₀ (O.decode P x - H x) (sub_ne_zero.2 hx)).trans
    (Equiv.addLeft (O.decode v x))) with Δ
  rw [senderOPRF_eq O H (valid_voleSample u v Δ)]
  simp [receiverOPRF]

/-- **Collision probability of a non-encoded key**: if `O.decode P x ≠ H x`, the sender's
evaluation at `x` equals the receiver's evaluation at any `y` with probability exactly `1 / |F|`
over `Δ`. -/
theorem senderOPRF_collision_prob (u v P : Fin m → F) {x : K} (hx : O.decode P x ≠ H x)
    (y : K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | senderOPRF O H (voleSample u v Δ) P x = receiverOPRF O (voleSample u v Δ) y} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hset : {Δ | senderOPRF O H (voleSample u v Δ) P x = receiverOPRF O (voleSample u v Δ) y} =
      (fun Δ => senderOPRF O H (voleSample u v Δ) P x) ⁻¹' {O.decode v y} := by
    ext Δ
    simp [receiverOPRF]
  rw [hset, ← PMF.toOuterMeasure_map_apply, senderOPRF_uniform O H u v P hx,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

/-- **Non-member collision union bound over `Δ`**: with `(u, v, P)` fixed, the probability over
uniform `Δ` that some sender key `X a` with `O.decode P (X a) ≠ H (X a)` collides with some
receiver evaluation is at most `nX * nY / |F|`. -/
theorem voleOPRF_falsePositive_le {nX nY : ℕ} (u v P : Fin m → F) (X : Fin nX → K)
    (Y : Fin nY → K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | ∃ a b, O.decode P (X a) ≠ H (X a) ∧
          senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  have hset : {Δ | ∃ a b, O.decode P (X a) ≠ H (X a) ∧
      senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} =
      ⋃ p : Fin nX × Fin nY, {Δ | O.decode P (X p.1) ≠ H (X p.1) ∧
        senderOPRF O H (voleSample u v Δ) P (X p.1) =
          receiverOPRF O (voleSample u v Δ) (Y p.2)} := by
    ext Δ
    simp [Prod.exists]
  have hp : ∀ p : Fin nX × Fin nY, (PMF.uniformOfFintype F).toOuterMeasure
      {Δ | O.decode P (X p.1) ≠ H (X p.1) ∧
        senderOPRF O H (voleSample u v Δ) P (X p.1) =
          receiverOPRF O (voleSample u v Δ) (Y p.2)} ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := fun p => by
    by_cases hx : O.decode P (X p.1) = H (X p.1)
    · simp [hx]
    · rw [← senderOPRF_collision_prob O H u v P hx (Y p.2)]
      exact (PMF.uniformOfFintype F).toOuterMeasure.mono fun _ h => h.2
  rw [hset]
  calc _ ≤ ∑ p : Fin nX × Fin nY, (PMF.uniformOfFintype F).toOuterMeasure
          {Δ | O.decode P (X p.1) ≠ H (X p.1) ∧
            senderOPRF O H (voleSample u v Δ) P (X p.1) =
              receiverOPRF O (voleSample u v Δ) (Y p.2)} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin nX × Fin nY, (Fintype.card F : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun p _ => hp p
    _ = (nX * nY : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]

/-- Two keys with distinct OKVS rows collide under a uniform receiver mask `v` with probability
exactly `1 / |F|`. -/
private theorem receiverOPRF_collision_prob {x y : K} (hrow : O.row x ≠ O.row y) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure {v | O.decode v x = O.decode v y} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let φ : (Fin m → F) →+ F :=
    { toFun := fun v => O.decode v x - O.decode v y
      map_zero' := by simp [LinearOKVS.decode]
      map_add' := fun v₁ v₂ => by simp only [LinearOKVS.decode_add]; ring }
  have hsurj : Function.Surjective φ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrow
    intro t
    refine ⟨Pi.single j ((O.row x j - O.row y j)⁻¹ * t), ?_⟩
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearOKVS.decode, dotProduct_single]
    rw [← sub_mul, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hj), one_mul]
  have hset : {v : Fin m → F | O.decode v x = O.decode v y} = φ ⁻¹' {0} := by
    ext v
    simp [φ, sub_eq_zero]
  rw [hset, ← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_map_addHom φ hsurj,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

/-- **Receiver self-collision under `voleIdealDist`**: two keys with distinct OKVS rows get equal
receiver evaluations with probability exactly `1 / |F|`. -/
theorem voleIdealDist_receiverOPRF_eq_receiverOPRF_prob {x y : K} (hrow : O.row x ≠ O.row y) :
    (voleIdealDist F m).toOuterMeasure {c | receiverOPRF O c x = receiverOPRF O c y} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hmapv : (voleIdealDist F m).map VOLECorrelation.v = PMF.uniformOfFintype (Fin m → F) := by
    simp only [pmf_norm, voleIdealDist, voleSample_v, PMF.bind_const]
  rw [show {c | receiverOPRF O c x = receiverOPRF O c y} =
      VOLECorrelation.v ⁻¹' {v | O.decode v x = O.decode v y} from rfl,
    ← PMF.toOuterMeasure_map_apply, hmapv]
  exact receiverOPRF_collision_prob O hrow

/-- **Sender self-collision.** For any store `P` and keys `x₁, x₂` with distinct rows, the sender's
outputs at `x₁` and `x₂` agree with probability exactly `1 / |F|` over `c ← voleIdealDist F m`. -/
theorem voleIdealDist_senderOPRF_eq_senderOPRF_prob {P : Fin m → F} {x₁ x₂ : K}
    (hrow : O.row x₁ ≠ O.row x₂) :
    (voleIdealDist F m).toOuterMeasure {c | senderOPRF O H c P x₁ = senderOPRF O H c P x₂} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hrow
  have hswap : voleIdealDist F m =
      (PMF.uniformOfFintype (Fin m → F)).bind fun u => (PMF.uniformOfFintype F).bind fun Δ =>
        (PMF.uniformOfFintype (Fin m → F)).map fun v => voleSample u v Δ := by
    simp only [voleIdealDist, pmf_norm, PMF.map]
    pmf_swap
  have hv (u : Fin m → F) (Δ : F) :
      ((PMF.uniformOfFintype (Fin m → F)).map (fun v => voleSample u v Δ)).toOuterMeasure
          {c | senderOPRF O H c P x₁ = senderOPRF O H c P x₂} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_map_apply]
    have hset : (fun v => voleSample u v Δ) ⁻¹'
        {c | senderOPRF O H c P x₁ = senderOPRF O H c P x₂} =
        {v | ∑ i, v i * (O.row x₁ i - O.row x₂ i) =
          Δ * ((O.decode P x₂ - H x₂) - (O.decode P x₁ - H x₁))} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        senderOPRF_eq O H (valid_voleSample u v Δ), receiverOPRF, voleSample_v, voleSample_delta,
        LinearOKVS.decode]
      rw [dotProduct_comm (O.row x₁) v, dotProduct_comm (O.row x₂) v]
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    rw [hset,
      toOuterMeasure_uniform_linearComb_eq (d := fun i => O.row x₁ i - O.row x₂ i)
        (sub_ne_zero.mpr hj), one_div]
  rw [hswap]
  simp only [PMF.toOuterMeasure_bind_apply, hv, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Pair collision probability under `voleIdealDist`**: for any pair `(x, y)` such that either
`O.decode P x ≠ H x` (collision randomness from `Δ`) or `O.row x ≠ O.row y` (collision randomness
from `v` when `O.decode P x = H x`), the sender's evaluation at `x` equals the receiver's
evaluation at `y` with probability exactly `1 / |F|` under `voleIdealDist F m`. -/
theorem voleIdealDist_senderOPRF_eq_receiverOPRF_prob {P : Fin m → F} {x y : K}
    (hxy : O.decode P x ≠ H x ∨ O.row x ≠ O.row y) :
    (voleIdealDist F m).toOuterMeasure {c | senderOPRF O H c P x = receiverOPRF O c y} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  by_cases hx : O.decode P x = H x
  · have hrow : O.row x ≠ O.row y := hxy.resolve_left (not_not.mpr hx)
    have heq : (voleIdealDist F m).toOuterMeasure
        {c | senderOPRF O H c P x = receiverOPRF O c y} =
        (voleIdealDist F m).toOuterMeasure
          {c | receiverOPRF O c x = receiverOPRF O c y} := by
      refine (voleIdealDist F m).toOuterMeasure_apply_eq_of_inter_support_eq ?_
      ext c
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_left fun hc => ?_
      rw [voleOPRF_eq_of_decode_eq O H (valid_of_mem_support_voleIdealDist hc) hx]
    exact heq.trans (voleIdealDist_receiverOPRF_eq_receiverOPRF_prob O hrow)
  · have hΔ : ∀ u v : Fin m → F,
        ((PMF.uniformOfFintype F).bind fun Δ => PMF.pure (voleSample u v Δ)).toOuterMeasure
            {c | senderOPRF O H c P x = receiverOPRF O c y} =
          (Fintype.card F : ℝ≥0∞)⁻¹ := fun u v => by
      change ((PMF.uniformOfFintype F).map (voleSample u v)).toOuterMeasure _ = _
      rw [PMF.toOuterMeasure_map_apply]
      exact senderOPRF_collision_prob O H u v P hx y
    simp only [voleIdealDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_bind_apply, hΔ, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Exact intersection recovery for the receiver-side PSI output**: under `voleIdealDist F m`,
if `P` encodes `H` on `Y` and every distinct sender/receiver key pair `(X a, Y b)` satisfies
either `O.decode P (X a) ≠ H (X a)` or `O.row (X a) ≠ O.row (Y b)`, then `volePSIReceiverOutput`
equals the true intersection `X ∩ Y` except with probability at most `nX * nY / |F|`. -/
theorem volePSIReceiverOutput_ne_inter_prob_le [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    {P : Fin m → F} {X : Fin nX → K} {Y : Fin nY → K}
    (hP : ∀ i, O.decode P (Y i) = H (Y i))
    (hsep : ∀ a b, X a ≠ Y b → O.decode P (X a) ≠ H (X a) ∨ O.row (X a) ≠ O.row (Y b)) :
    (voleIdealDist F m).toOuterMeasure
        {c | volePSIReceiverOutput O c (voleSenderMessage O H c P X) Y ≠
          Finset.univ.image X ∩ Finset.univ.image Y} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  have hsub : {c | volePSIReceiverOutput O c (voleSenderMessage O H c P X) Y ≠
      Finset.univ.image X ∩ Finset.univ.image Y} ∩ (voleIdealDist F m).support ⊆
      ⋃ p : Fin nX × Fin nY, {c | X p.1 ≠ Y p.2 ∧
        senderOPRF O H c P (X p.1) = receiverOPRF O c (Y p.2)} := by
    rintro c ⟨hne, hc⟩
    have hinc := inter_subset_volePSIReceiverOutput O H (valid_of_mem_support_voleIdealDist hc) hP X
    obtain ⟨y, hy, hyinter⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hinc (Ne.symm hne))
    obtain ⟨hyY, a, ha⟩ := Finset.mem_filter.1 hy
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hyY
    refine Set.mem_iUnion.2 ⟨(a, b), fun heq => hyinter (Finset.mem_inter.2 ⟨?_, hyY⟩), ha⟩
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, heq⟩
  have hpair : ∀ p : Fin nX × Fin nY, (voleIdealDist F m).toOuterMeasure
      {c | X p.1 ≠ Y p.2 ∧ senderOPRF O H c P (X p.1) = receiverOPRF O c (Y p.2)} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := fun p => by
    by_cases hne : X p.1 = Y p.2
    · simp [hne]
    · rw [← voleIdealDist_senderOPRF_eq_receiverOPRF_prob O H (hsep p.1 p.2 hne)]
      exact (voleIdealDist F m).toOuterMeasure.mono fun _ h => h.2
  calc _ ≤ (voleIdealDist F m).toOuterMeasure
          (⋃ p : Fin nX × Fin nY, {c | X p.1 ≠ Y p.2 ∧
            senderOPRF O H c P (X p.1) = receiverOPRF O c (Y p.2)}) :=
        (voleIdealDist F m).toOuterMeasure_mono hsub
    _ ≤ ∑ p : Fin nX × Fin nY, (voleIdealDist F m).toOuterMeasure
          {c | X p.1 ≠ Y p.2 ∧ senderOPRF O H c P (X p.1) = receiverOPRF O c (Y p.2)} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin nX × Fin nY, (Fintype.card F : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun p _ => hpair p
    _ = (nX * nY : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv]

/-- **End-to-end exact intersection recovery from `encodeDist`**: if `Rinv` is a right inverse of
`O.rowMatrix Y` and `P` lies in the support of `encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)`, then
both key decoding and distinctness of receiver rows hold automatically, so `volePSIReceiverOutput`
recovers `X ∩ Y` except with probability at most `nX * nY / |F|` under `voleIdealDist F m`. -/
theorem volePSIReceiverOutput_ne_inter_prob_le_of_encodeDist [DecidableEq K] [DecidableEq F]
    {nX nY : ℕ} {Rinv : Matrix (Fin m) (Fin nY) F} {P : Fin m → F}
    {X : Fin nX → K} {Y : Fin nY → K}
    (hR : O.rowMatrix Y * Rinv = 1)
    (hP : P ∈ (encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).support)
    (hXY : ∀ a, X a ∉ Finset.univ.image Y → O.decode P (X a) ≠ H (X a)) :
    (voleIdealDist F m).toOuterMeasure
        {c | volePSIReceiverOutput O c (voleSenderMessage O H c P X) Y ≠
          Finset.univ.image X ∩ Finset.univ.image Y} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  have hrow : ∀ i j, Y i ≠ Y j → O.row (Y i) ≠ O.row (Y j) := fun i j hij heq => by
    have hne : i ≠ j := fun h => hij (congrArg Y h)
    have h0 : (O.rowMatrix Y * Rinv) i j = 0 := by rw [hR, Matrix.one_apply_ne hne]
    have h1 : (O.rowMatrix Y * Rinv) j j = 1 := by rw [hR, Matrix.one_apply_eq]
    have hmul : (O.rowMatrix Y * Rinv) i j = (O.rowMatrix Y * Rinv) j j := by
      simp only [Matrix.mul_apply, LinearOKVS.rowMatrix_apply, heq]
    exact zero_ne_one (h0.symm.trans (hmul.trans h1))
  refine volePSIReceiverOutput_ne_inter_prob_le O H (encodeDist_correct O Y hR (H ∘ Y) P hP)
    fun a b hne => ?_
  by_cases hmem : X a ∈ Finset.univ.image Y
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    exact Or.inr (hi ▸ hrow i b (hi.symm ▸ hne))
  · exact Or.inl (hXY a hmem)

end FalsePositive

/-! ### 3. Semi-honest receiver privacy -/

section Privacy

variable {K R : Type*} [CommRing R] [Fintype R] {m : ℕ}

/-- **Exact receiver privacy against the PSI sender (fixed store)**: in the ideal VOLE
functionality, the PSI sender's view `(c.receiverView, voleReceiverMessage c P) = ((Δ, w), P - u)`
is exactly uniform, whatever the store `P`. -/
theorem voleIdealDist_map_psiSenderView (P : Fin m → R) :
    (voleIdealDist R m).map (fun c => (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((R × (Fin m → R)) × (Fin m → R)) := by
  let e : (Fin m → R) × (Fin m → R) × R ≃ (R × (Fin m → R)) × (Fin m → R) :=
    { toFun := fun ⟨u, v, Δ⟩ => ((Δ, fun i => u i * Δ + v i), P - u)
      invFun := fun ⟨⟨Δ, w⟩, A⟩ => (P - A, fun i => w i - (P - A) i * Δ, Δ)
      left_inv := fun ⟨u, v, Δ⟩ => by
        refine Prod.ext (sub_sub_cancel P u) (Prod.ext ?_ rfl)
        funext i
        simp only [sub_sub_cancel, add_sub_cancel_left]
      right_inv := fun ⟨⟨Δ, w⟩, A⟩ => by
        refine Prod.ext (Prod.ext rfl ?_) (sub_sub_cancel P A)
        funext i
        exact add_sub_cancel _ _ }
  simp only [voleIdealDist, pmf_norm, VOLECorrelation.receiverView, voleReceiverMessage,
    voleCommitWitness, voleSample]
  relabel_uniform e with x

/-- **Exact zero-error semi-honest receiver privacy of VOLE-PSI**: in the ideal VOLE
functionality, the PSI sender's entire view `((Δ, w), A)` is exactly uniform and hence
independent of the receiver's set `Y`, for any linear OKVS, key embedding `H`, and reconstruction
matrix `Rinv`. -/
theorem volePSI_ideal_receiver_private {nY : ℕ} (O : LinearOKVS K R m) (H : K → R)
    (Y : Fin nY → K) (Rinv : Matrix (Fin m) (Fin nY) R) :
    ((encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).bind fun P =>
      (voleIdealDist R m).map fun c => (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((R × (Fin m → R)) × (Fin m → R)) := by
  simp only [voleIdealDist_map_psiSenderView, PMF.bind_const]

end Privacy

/-! ### 4. The PSI sender's view in the cached ideal VOLE world -/

section World

open Cslib

variable {R : Type} [CommRing R] [Fintype R] {m : ℕ}

/-- The PSI program in one session of the cached ideal VOLE world, recording the PSI sender's
view: the receiver reads its VOLE vectors `(u, v)` through the sender interface of the
correlation and sends `A = P - u`, while the PSI sender reads its share `(Δ, w)` through the
receiver interface. -/
@[expose] noncomputable def volePSISenderViewProgram (P : Fin m → R) :
    ProbOracleComp (voleSenderSpec R m ⊕ₒ voleReceiverSpec R m)
      ((R × (Fin m → R)) × (Fin m → R)) := do
  let uv ← ProbOracleComp.query (Sum.inl ())
  let share ← ProbOracleComp.query (Sum.inr ())
  return (share, voleCommitWitness P uv.1)

/-- **Exact zero-error receiver privacy in `voleWorld`**: the PSI sender's view in the cached
ideal VOLE world is exactly uniform, for every receiver store `P`. -/
theorem volePSISenderViewWorld_eq_uniform (P : Fin m → R) :
    (voleWorld R m).eval (volePSISenderViewProgram P) =
      PMF.uniformOfFintype ((R × (Fin m → R)) × (Fin m → R)) := by
  rw [← voleIdealDist_map_psiSenderView P]
  unfold volePSISenderViewProgram
  simp only [voleWorld_eval, interp_norm, pmf_norm, ProbOracleComp.query, OracleComp.sumHandler,
    VOLECorrelation.senderView, PMF.map]
  rfl

end World

end Cslib.Crypto.Protocols.VOLE.PSI
