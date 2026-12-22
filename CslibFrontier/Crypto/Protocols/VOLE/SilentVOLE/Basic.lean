/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.PiHybrid
public import CslibFrontier.Crypto.Protocols.VOLE.Compression
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE
public import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.ZMod.Basic -- shake: keep

/-!
# Shared Concrete Building Blocks for Silent-VOLE

Provides the concrete definitions and Layer-2 multi-tree SPVOLE reductions over a commutative ring
`F` (with no `CharP F 2` restriction; `svSender_multiTree_advantage_le` additionally requires a
finite ring with bijection `leafEquiv : BitString κ ≃ F`, forcing dyadic cardinality
`|F| = 2 ^ κ`, matching `BitRingFamily` and `ExecSPVOLEFamily`'s exact-width `R.bitLen n = n` in
the uniform modules) shared by
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/UniformBase.lean`,
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/MultiTree.lean`, Forward Silent-VOLE, and
Reverse-Gilboa Silent-VOLE ([BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]):

* **Bit decomposition (`RingBitDecomp`, `RingBitDecomp.ofZMod`):** additive bit-basis weights
  `pow2 : Fin d → F` and bit extractor `bits : F → Fin d → Bool` satisfying
  `toDelta pow2 (bits x) = x`, together with the canonical base-`2` decomposition for `ZMod q`
  when `q ≤ 2 ^ d`.
* **Concrete regular-noise ring dual-LPN games (`ringDualLPNReal`, `ringDualLPNIdeal`):** compares
  `H *ᵥ regularSparseVec α uBase` against a uniform vector in `Fin m → F`.
* **Shared concrete compression, probability, and correctness helpers
  (`packBlocks_singlePoint_w_eq`, `packBlocks_singlePoint_v_eq`, `eval_pi_bind_pure`,
  `advantage_bind_le_tsum_step`, `avg_le_of_le`, `avg_le_one_of_le_one`, `sum_fin_le`,
  `spvole_multiTree_compress_fail_le`):** single-point block-compression identities, bounded
  `PMF`-mixture advantage steps, and the `t`-tree SPVOLE compression failure bound.
* **Shared Layer-2 multi-tree SPVOLE reductions and bounds (`svSenderTreeReal`, `svSenderTreeSim`,
  `svSenderCompress`, `svToLayer2OTRecvDist`, `svToLayer2PPRFDist`,
  `svSender_multiTree_advantage_le`, `svRecvTreeReal`, `svRecvTreeSim`, `svRecvCompress`,
  `svToLayer2OTSenderDist`, `svRecv_multiTree_advantage_le`):** lifts single-tree SPVOLE security
  (`spvoleExec_corruptSenderAdvantage_le`, `spvoleExec_corruptReceiverAdvantage_le`) across `t`
  parallel compressed trees via `Game.advantage_pi_le_sum`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.RingBitDecomp`,
  `Cslib.Crypto.Protocols.VOLE.RingBitDecomp.ofZMod`: additive bit-basis ring decomposition and
  its canonical `ZMod q` constructor for `q ≤ 2 ^ d`.
* `Cslib.Crypto.Protocols.VOLE.ringDualLPNReal`,
  `Cslib.Crypto.Protocols.VOLE.ringDualLPNIdeal`: concrete regular-noise ring dual-LPN games.
* `Cslib.Crypto.Protocols.VOLE.svSenderTreeReal`,
  `Cslib.Crypto.Protocols.VOLE.svSenderTreeSim`,
  `Cslib.Crypto.Protocols.VOLE.svSenderCompress`,
  `Cslib.Crypto.Protocols.VOLE.svToLayer2OTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.svToLayer2PPRFDist`: corrupted-sender multi-tree SPVOLE block
  programs, compression map, and concrete Layer-2 reductions.
* `Cslib.Crypto.Protocols.VOLE.svRecvTreeReal`,
  `Cslib.Crypto.Protocols.VOLE.svRecvTreeSim`,
  `Cslib.Crypto.Protocols.VOLE.svRecvCompress`,
  `Cslib.Crypto.Protocols.VOLE.svToLayer2OTSenderDist`: corrupted-receiver multi-tree SPVOLE block
  programs, compression map, and concrete Layer-2 reduction.

## Main results

* `Cslib.Crypto.Protocols.VOLE.packBlocks_singlePoint_w_eq`,
  `Cslib.Crypto.Protocols.VOLE.packBlocks_singlePoint_v_eq`,
  `Cslib.Crypto.Protocols.VOLE.eval_pi_bind_pure`,
  `Cslib.Crypto.Protocols.VOLE.advantage_bind_le_tsum_step`,
  `Cslib.Crypto.Protocols.VOLE.avg_le_of_le`,
  `Cslib.Crypto.Protocols.VOLE.avg_le_one_of_le_one`,
  `Cslib.Crypto.Protocols.VOLE.sum_fin_le`,
  `Cslib.Crypto.Protocols.VOLE.spvole_multiTree_compress_fail_le`: shared single-point block
  compression identities, bounded `PMF`-mixture advantage helpers, and Layer-2 multi-tree SPVOLE
  compression failure-probability bound.
* `Cslib.Crypto.Protocols.VOLE.svSender_multiTree_advantage_le`,
  `Cslib.Crypto.Protocols.VOLE.svRecv_multiTree_advantage_le`: shared `t`-tree Layer-2 SPVOLE
  concrete security reductions.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Bit Decomposition and Concrete Ring Dual-LPN Games -/

section CoreDefinitions

/-- Additive bit-basis decomposition of width `d` for a ring `F`: basis weights `pow2 : Fin d → F`
and bit extractor `bits : F → Fin d → Bool` satisfying `toDelta pow2 (bits x) = x`. -/
structure RingBitDecomp (F : Type) [AddCommMonoid F] (d : ℕ) where
  /-- Additive basis elements `pow2 i` in `F`. -/
  pow2 : Fin d → F
  /-- Bit decomposition `F → Fin d → Bool`. -/
  bits : F → Fin d → Bool
  /-- Reconstruction identity `toDelta pow2 (bits x) = x`. -/
  sum_bits : ∀ x : F, toDelta pow2 (bits x) = x

/-- Canonical base-`2` bit decomposition of width `d` for `ZMod q` whenever `q ≤ 2 ^ d`. -/
@[expose] def RingBitDecomp.ofZMod {q d : ℕ} [NeZero q] (hq : q ≤ 2 ^ d) :
    RingBitDecomp (ZMod q) d where
  pow2 i := (2 ^ i.val : ZMod q)
  bits x i := x.val.testBit i.val
  sum_bits x := by
    have hnat : (∑ i : Fin d, (x.val.testBit i.val).toNat * 2 ^ i.val) = x.val := by
      rw [← Nat.foldr_bit_ofFn,
        show List.ofFn (fun i : Fin d => x.val.testBit i.val) =
          (List.range d).map x.val.testBit from List.ext_getElem (by simp) (by simp),
        Nat.foldr_bit_testBit (Nat.size_le.mpr (lt_of_lt_of_le x.val_lt hq))]
    calc toDelta (fun i : Fin d => (2 ^ i.val : ZMod q)) (fun i => x.val.testBit i.val)
        = ((∑ i : Fin d, (x.val.testBit i.val).toNat * 2 ^ i.val : ℕ) : ZMod q) := by
          rw [toDelta, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases x.val.testBit i.val <;> simp
      _ = (x.val : ZMod q) := congrArg Nat.cast hnat
      _ = x := ZMod.natCast_zmod_val x

/-- Concrete regular-noise dual-LPN real distinguishing game over a commutative ring `F` for
parity-check matrix `H : Matrix (Fin m) (Fin (t * 2 ^ d)) F` and block-weight law `uDist`. -/
@[expose] noncomputable def ringDualLPNReal {F : Type} [CommRing F] {m t d : ℕ}
    (H : Matrix (Fin m) (Fin (t * 2 ^ d)) F) (uDist : ProbComp (Fin t → F))
    (D : (Fin m → F) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let α ← ProbComp.uniform (Fin t → BitString d)
    let uBase ← uDist
    D (H *ᵥ regularSparseVec α uBase)

/-- Concrete regular-noise dual-LPN ideal (uniform-target) distinguishing game over a finite
nonempty type `F`. -/
@[expose] noncomputable def ringDualLPNIdeal {F : Type} [Fintype F] [Nonempty F] (m : ℕ)
    (D : (Fin m → F) → ProbComp Bool) : Game :=
  ProbComp.eval (ProbComp.uniform (Fin m → F) >>= D)

/-- Compressing single-point VOLE `w` tables `(if x = α i then uBase i else 0) * Δ + v i x`
across `t` blocks equals `(H *ᵥ regularSparseVec α uBase) k * Δ + (H *ᵥ packBlocks v) k`. -/
theorem packBlocks_singlePoint_w_eq {F : Type} [CommRing F] {m t d : ℕ}
    (H : Matrix (Fin m) (Fin (t * 2 ^ d)) F) (Δ : F) (α : Fin t → BitString d)
    (uBase : Fin t → F) (v : Fin t → BitString d → F) :
    H *ᵥ packBlocks (fun i x => (if x = α i then uBase i else 0) * Δ + v i x) =
      fun k => (H *ᵥ regularSparseVec α uBase) k * Δ + (H *ᵥ packBlocks v) k :=
  funext (silentVole_compress_valid H Δ α uBase (fun _ _ => rfl))

/-- Compressing single-point VOLE `v` tables `w i x - (if x = α i then uBase i else 0) * Δ`
across `t` blocks equals `(H *ᵥ packBlocks w) k - (H *ᵥ regularSparseVec α uBase) k * Δ`. -/
theorem packBlocks_singlePoint_v_eq {F : Type} [CommRing F] {m t d : ℕ}
    (H : Matrix (Fin m) (Fin (t * 2 ^ d)) F) (Δ : F) (α : Fin t → BitString d)
    (uBase : Fin t → F) (w : Fin t → BitString d → F) :
    H *ᵥ packBlocks (fun i x => w i x - (if x = α i then uBase i else 0) * Δ) =
      fun k => (H *ᵥ packBlocks w) k - (H *ᵥ regularSparseVec α uBase) k * Δ :=
  funext fun k => eq_sub_of_add_eq' (silentVole_compress_valid H Δ α uBase
    (v := fun i x => w i x - (if x = α i then uBase i else 0) * Δ) (w := w) (fun _ _ => by ring)
    k).symm

/-- Pushforward identity for `OracleComp.pi` post-composed coordinatewise with `pure ∘ g i`. -/
theorem eval_pi_bind_pure {k : ℕ} {α β : Type}
    (f : Fin k → ProbComp α) (g : Fin k → α → β) :
    ProbComp.eval (OracleComp.pi fun i => f i >>= fun a => pure (g i a)) =
      (ProbComp.eval (OracleComp.pi f)).map fun xs i => g i (xs i) := by
  simpa only [bind_pure_comp] using ProbComp.eval_pi_map f g

/-- Bounded `PMF`-mixture advantage step in `ℝ≥0`: when every branch advantage is bounded by
`f a ≤ B`, the mixture advantage is bounded by `∑' a, (p a).toNNReal * f a ≤ B` (certifying
`Summable` in `ℝ≥0` even over infinite index types `α`). -/
theorem advantage_bind_le_tsum_step {α : Type*} (p : PMF α) (g₁ g₂ : α → Game)
    {f : α → ℝ≥0} {B : ℝ≥0}
    (h : ∀ a, Game.advantage (g₁ a) (g₂ a) ≤ f a ∧ f a ≤ B) :
    Game.advantage (p.bind g₁) (p.bind g₂) ≤ ∑' a, (p a).toNNReal * f a ∧
      ∑' a, (p a).toNNReal * f a ≤ B := by
  have hB : ∑' a, p a * (f a : ℝ≥0∞) ≤ B :=
    (tsum_le_tsum fun a => mul_le_mul_right (ENNReal.coe_le_coe.mpr (h a).2) _).trans_eq
      (by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul])
  have hcoe : ((∑' a, (p a).toNNReal * f a : ℝ≥0) : ℝ≥0∞) = ∑' a, p a * (f a : ℝ≥0∞) :=
    (ENNReal.coe_tsum (by simpa only [Function.comp_def, ENNReal.toNNReal_mul,
        ENNReal.toNNReal_coe] using
      ENNReal.summable_toNNReal_of_tsum_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hB))).trans
      (tsum_congr fun a => by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (p.apply_ne_top a)])
  rw [← ENNReal.coe_le_coe, ← ENNReal.coe_le_coe, hcoe]
  exact ⟨(Game.coe_advantage_bind_le_tsum p g₁ g₂).trans
    (tsum_le_tsum fun a => mul_le_mul_right (ENNReal.coe_le_coe.mpr (h a).1) _), hB⟩

/-- Finite average of `ℝ≥0` quantities each bounded by `B` is at most `B`. -/
theorem avg_le_of_le {α : Type*} [Fintype α] (f : α → ℝ≥0) (B : ℝ≥0)
    (hf : ∀ a, f a ≤ B) : (∑ a : α, f a) / Fintype.card α ≤ B :=
  div_le_of_le_mul₀ zero_le zero_le
    ((Finset.sum_le_card_nsmul Finset.univ f B fun a _ => hf a).trans_eq (by simp [mul_comm]))

/-- Finite average of `[0, 1]`-valued `ℝ≥0` quantities is at most `1`. -/
theorem avg_le_one_of_le_one {α : Type*} [Fintype α] (f : α → ℝ≥0)
    (hf : ∀ a, f a ≤ 1) : (∑ a : α, f a) / Fintype.card α ≤ 1 :=
  avg_le_of_le f 1 hf

/-- Sum of `k` `ℝ≥0` quantities each bounded by `c` is at most `(k : ℝ≥0) * c`. -/
theorem sum_fin_le {k : ℕ} (f : Fin k → ℝ≥0) (c : ℝ≥0) (hf : ∀ a, f a ≤ c) :
    ∑ a, f a ≤ (k : ℝ≥0) * c :=
  (Finset.sum_le_card_nsmul Finset.univ f c fun a _ => hf a).trans_eq (by simp)

end CoreDefinitions

/-! ## 2. Shared Layer-2 Multi-Tree SPVOLE Reductions and Bounds -/

section MultiTreeConcrete

variable {F TrS2 TrR2 : Type} [CommRing F] {dPprf t m κ : ℕ}

/-- Single-tree real Layer-2 SPVOLE corrupted-sender block program. -/
@[expose] noncomputable def svSenderTreeReal
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLESenderView κ dPprf F TrR2 × (BitString dPprf → F)) := do
  let out ← spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (vBase i)
  return (out.senderView, out.w)

/-- Single-tree simulated Layer-2 SPVOLE corrupted-sender block program. -/
@[expose] noncomputable def svSenderTreeSim [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLESenderView κ dPprf F TrR2 × (BitString dPprf → F)) := do
  let viewS ← spvoleSenderSim G2 leaf simOT2R (α i) (uBase i) (vBase i)
  return (viewS, fun x => (if x = α i then uBase i else 0) * Δ + viewS.v x)

/-- Compresses `t` SPVOLE corrupted-sender tree outputs `(senderView, w)` via `H`. -/
@[expose] def svSenderCompress (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (Δ : F)
    (α : Fin t → BitString dPprf) (uBase : Fin t → F)
    (xs : Fin t → SPVOLESenderView κ dPprf F TrR2 × (BitString dPprf → F)) :
    VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) :=
  (⟨H *ᵥ regularSparseVec α uBase, H *ᵥ packBlocks (fun i => (xs i).1.v), Δ,
    H *ᵥ packBlocks (fun i => (xs i).2)⟩, fun i => (xs i).1)

/-- Layer-2 slot-`j` OT2-receiver distinguisher passing `Game.piSlotDistinguisher` across the `t`
SPVOLE trees into `spvoleToOTRecvDist`. -/
@[expose] noncomputable def svToLayer2OTRecvDist [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (D : VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) → ProbComp Bool)
    (j : Fin t) (s : BitString κ) : (Fin dPprf → BitString κ) × TrR2 → ProbComp Bool :=
  spvoleToOTRecvDist G2 leaf (wBase j) (α j) (uBase j) (vBase j)
    (Game.piSlotDistinguisher
      (svSenderTreeReal G2 leaf ot2 α uBase vBase wBase)
      (svSenderTreeSim G2 leaf simOT2R Δ α uBase vBase)
      (fun xs => D (svSenderCompress H Δ α uBase xs)) j) s

/-- Layer-2 slot-`j` selective PPRF distinguisher passing `Game.piSlotDistinguisher` across the
`t` SPVOLE trees into `spvoleToPPRFDist`. -/
@[expose] noncomputable def svToLayer2PPRFDist [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (D : VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) → ProbComp Bool)
    (j : Fin t) (p : PuncturedKey κ dPprf × BitString κ) : ProbComp Bool :=
  spvoleToPPRFDist G2 leaf simOT2R (wBase j) (α j) (uBase j) (vBase j)
    (Game.piSlotDistinguisher
      (svSenderTreeReal G2 leaf ot2 α uBase vBase wBase)
      (svSenderTreeSim G2 leaf simOT2R Δ α uBase vBase)
      (fun xs => D (svSenderCompress H Δ α uBase xs)) j) p

/-- Single-tree real Layer-2 SPVOLE corrupted-receiver block program. -/
@[expose] noncomputable def svRecvTreeReal
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLEReceiverView κ F TrS2 × (BitString dPprf → F)) := do
  let out ← spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (vBase i)
  return (out.receiverView, out.v)

/-- Single-tree simulated Layer-2 SPVOLE corrupted-receiver block program. -/
@[expose] noncomputable def svRecvTreeSim
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase wBase : Fin t → F) (i : Fin t) :
    ProbComp (SPVOLEReceiverView κ F TrS2 × (BitString dPprf → F)) := do
  let viewR ← spvoleReceiverSim G2 simOT2S (wBase i)
  return (viewR, fun x =>
    leaf (GGM.evalBits G2 viewR.rootSeed x) - (if x = α i then uBase i else 0) * Δ)

/-- Compresses `t` SPVOLE corrupted-receiver tree outputs `(receiverView, v)` via `H`. -/
@[expose] def svRecvCompress
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F) (Δ : F)
    (α : Fin t → BitString dPprf) (uBase : Fin t → F)
    (xs : Fin t → SPVOLEReceiverView κ F TrS2 × (BitString dPprf → F)) :
    VOLECorrelation F m × (Fin t → SPVOLEReceiverView κ F TrS2) :=
  (⟨H *ᵥ regularSparseVec α uBase, H *ᵥ packBlocks (fun i => (xs i).2), Δ,
    H *ᵥ packBlocks fun i x => leaf (GGM.evalBits G2 (xs i).1.rootSeed x)⟩,
    fun i => (xs i).1)

/-- Layer-2 slot-`j` OT2-sender distinguisher passing `Game.piSlotDistinguisher` across the `t`
SPVOLE trees into `spvoleToOTSenderDist`. -/
@[expose] noncomputable def svToLayer2OTSenderDist
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (D : VOLECorrelation F m × (Fin t → SPVOLEReceiverView κ F TrS2) → ProbComp Bool)
    (j : Fin t) (s : BitString κ) : TrS2 × (Fin dPprf → BitString κ) → ProbComp Bool :=
  spvoleToOTSenderDist G2 leaf (wBase j) (α j) (vBase j)
    (Game.piSlotDistinguisher
      (svRecvTreeReal G2 leaf ot2 α uBase vBase wBase)
      (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase)
      (fun xs => D (svRecvCompress G2 leaf H Δ α uBase xs)) j) s

/-- **Shared Layer-2 multi-tree SPVOLE compression correctness bound:** given a valid length-`t`
base correlation `hwBase : ∀ i, wBase i = uBase i * Δ + vBase i`, compressing `t` independent
`spvoleExec` trees via `H` violates `VOLECorrelation.Valid` with probability at most
`t * ot2.failProb`. -/
theorem spvole_multiTree_compress_fail_le
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    {Δ : F} {uBase vBase wBase : Fin t → F} (hwBase : ∀ i, wBase i = uBase i * Δ + vBase i)
    (α : Fin t → BitString dPprf) :
    (ProbComp.eval (OracleComp.pi fun i =>
        spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (vBase i))).toOuterMeasure
        {pOuts | ¬(VOLECorrelation.mk (H *ᵥ regularSparseVec α uBase)
          (H *ᵥ packBlocks (fun i => (pOuts i).v)) Δ
          (H *ᵥ packBlocks (fun i => (pOuts i).w))).Valid} ≤
      ((t : ℝ≥0) * ot2.failProb : ℝ≥0) := by
  let f i := spvoleExec G2 leaf ot2 (wBase i) (α i) (uBase i) (vBase i)
  rw [← PMF.toOuterMeasure_apply_inter_support]
  refine le_trans (MeasureTheory.measure_mono (t := ⋃ i : Fin t, (fun q : Fin t → _ => q i) ⁻¹'
      {out | ∃ x, out.w x ≠ out.u x * Δ + out.v x}) fun pOuts ⟨hbad, hmem⟩ => by
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hnone
    exact hbad (silentVole_compress_valid H Δ α uBase fun i x => by
      have hi := (ProbComp.mem_support_pi_iff _ _).mp hmem i
      supp_cases hi [f, spvoleExec] with ⟨_, _, _, hEq⟩
      simpa only [hEq] using hnone i x)) ((MeasureTheory.measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (g := fun _ : Fin t => (ot2.failProb : ℝ≥0∞)) fun i _ => by
    simpa only [← PMF.toOuterMeasure_map_apply, ProbComp.eval_pi_eq_piFin, PMF.piFin_map_eval] using
      spvoleExec_correct_prob G2 leaf ot2 (hwBase i) (α i)).trans_eq (by simp)

/-- **Shared Layer-2 multi-tree corrupted-sender bound:** over any finite commutative ring `F`
equipped with a leaf bijection `leafEquiv : BitString κ ≃ F` (forcing `|F| = 2 ^ κ`) and valid
base correlations `hwBase : ∀ i, wBase i = uBase i * Δ + vBase i`, replacing `t` real SPVOLE
trees by `t` `spvoleSenderSim` trees costs at most the sum over `j` of OT2-receiver advantage
(`svToLayer2OTRecvDist`) plus selective PPRF advantage (`svToLayer2PPRFDist`). -/
theorem svSender_multiTree_advantage_le [Fintype F]
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leafEquiv : BitString κ ≃ F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2R : (Fin dPprf → Bool) → (Fin dPprf → BitString κ) → ProbComp TrR2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (hwBase : ∀ i, wBase i = uBase i * Δ + vBase i)
    (D : VOLECorrelation F m × (Fin t → SPVOLESenderView κ dPprf F TrR2) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svSenderTreeReal G2 leafEquiv ot2 α uBase vBase wBase) >>=
        fun xs => D (svSenderCompress H Δ α uBase xs)))
      (ProbComp.eval (OracleComp.pi (svSenderTreeSim G2 leafEquiv simOT2R Δ α uBase vBase) >>=
        fun xs => D (svSenderCompress H Δ α uBase xs))) ≤
      ∑ j : Fin t,
        ((∑ s : BitString κ,
            ot2.corruptReceiverAdvantage simOT2R (spvoleLevelSums G2 dPprf s) (fun l => !(α j l))
              (svToLayer2OTRecvDist G2 leafEquiv ot2 simOT2R H Δ α uBase vBase wBase D j s)) /
          Fintype.card (BitString κ) +
        Game.advantage
          ((pprfRealDist G2 (α j)).bind fun p =>
            ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase vBase wBase
              D j p))
          ((pprfIdealDist G2 (α j)).bind fun p =>
            ProbComp.eval (svToLayer2PPRFDist G2 leafEquiv ot2 simOT2R H Δ α uBase vBase wBase
              D j p))) := by
  refine (Game.advantage_pi_le_sum _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [svSenderTreeReal, svSenderTreeSim, svToLayer2OTRecvDist, svToLayer2PPRFDist,
    bind_assoc, pure_bind] using
    spvoleExec_corruptSenderAdvantage_le G2 leafEquiv ot2 simOT2R (hwBase j) (α j) _

/-- **Shared Layer-2 multi-tree corrupted-receiver bound:** over any commutative ring `F` with
valid base correlations `hwBase : ∀ i, wBase i = uBase i * Δ + vBase i`, replacing `t` real
SPVOLE trees by `t` `spvoleReceiverSim` trees costs at most the sum over `j` of OT2-sender
advantage (`svToLayer2OTSenderDist`). -/
theorem svRecv_multiTree_advantage_le
    (G2 : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot2 : BaseOTScheme dPprf (BitString κ) TrS2 TrR2)
    (simOT2S : (Fin dPprf → Bool → BitString κ) → ProbComp TrS2)
    (H : Matrix (Fin m) (Fin (t * 2 ^ dPprf)) F)
    (Δ : F) (α : Fin t → BitString dPprf) (uBase vBase wBase : Fin t → F)
    (hwBase : ∀ i, wBase i = uBase i * Δ + vBase i)
    (D : VOLECorrelation F m × (Fin t → SPVOLEReceiverView κ F TrS2) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svRecvTreeReal G2 leaf ot2 α uBase vBase wBase) >>=
        fun xs => D (svRecvCompress G2 leaf H Δ α uBase xs)))
      (ProbComp.eval (OracleComp.pi (svRecvTreeSim G2 leaf simOT2S Δ α uBase wBase) >>=
        fun xs => D (svRecvCompress G2 leaf H Δ α uBase xs))) ≤
      ∑ j : Fin t,
        (∑ s : BitString κ,
          ot2.corruptSenderAdvantage simOT2S (spvoleLevelSums G2 dPprf s) (fun l => !(α j l))
            (svToLayer2OTSenderDist G2 leaf ot2 simOT2S H Δ α uBase vBase wBase D j s)) /
          Fintype.card (BitString κ) := by
  refine (Game.advantage_pi_le_sum _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [svRecvTreeReal, svRecvTreeSim, svToLayer2OTSenderDist, bind_assoc, pure_bind] using
    spvoleExec_corruptReceiverAdvantage_le G2 leaf ot2 simOT2S (hwBase j) (α j) _

end MultiTreeConcrete

/-! ## 3. Concrete Non-Vacuity Witnesses -/

section Witness

/-- Negative witness for `ringDualLPNReal` and `ringDualLPNIdeal`: the all-zero parity-check
matrix over `ZMod 2` has distinguishing advantage `1 / 2 > 0` against the test `u 0 = 0`. -/
private example :
    0 < Game.advantage
      (ringDualLPNReal (0 : Matrix (Fin 1) (Fin (1 * 2 ^ 1)) (ZMod 2))
        (ProbComp.uniform (Fin 1 → ZMod 2)) fun u => pure (decide (u 0 = 0)))
      (ringDualLPNIdeal 1 fun u : Fin 1 → ZMod 2 => pure (decide (u 0 = 0))) := by
  have hR : ringDualLPNReal (0 : Matrix (Fin 1) (Fin (1 * 2 ^ 1)) (ZMod 2))
      (ProbComp.uniform (Fin 1 → ZMod 2)) (fun u => pure (decide (u 0 = 0))) = PMF.pure true := by
    simp only [ringDualLPNReal, Matrix.zero_mulVec, Pi.zero_apply, decide_true, pmf_norm,
      ProbComp.eval_uniform, PMF.bind_const]
  have hI : ringDualLPNIdeal 1 (fun u : Fin 1 → ZMod 2 => pure (decide (u 0 = 0))) true =
      (2 : ℝ≥0∞)⁻¹ := by
    simp only [ringDualLPNIdeal, pmf_norm, ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
    rw [Fintype.sum_eq_single (0 : Fin 1 → ZMod 2) fun v hv => by
      simp [show v 0 ≠ 0 from fun h0 => hv (funext fun i => by fin_cases i; exact h0)]]
    simp
  rw [hR, Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability, hI]
  norm_num [PMF.pure_apply, ENNReal.toNNReal_ofNat]

/-- Positive `ZMod 2` witness exercising `svSender_multiTree_advantage_le` and
`svRecv_multiTree_advantage_le` with `t = 2` ideal-OT trees at depth `0` (exact advantage `0`). -/
private example (D_S : VOLECorrelation (ZMod 2) 2 ×
      (Fin 2 → SPVOLESenderView 1 0 (ZMod 2) Unit) → ProbComp Bool)
    (D_R : VOLECorrelation (ZMod 2) 2 ×
      (Fin 2 → SPVOLEReceiverView 1 (ZMod 2) Unit) → ProbComp Bool) :
    let G2 : PRG.Generator (BitString 1) (BitString (2 * 1)) :=
      ⟨fun s _ => s ⟨0, Nat.zero_lt_one⟩⟩
    let leafEquiv : BitString 1 ≃ ZMod 2 :=
      { toFun := fun s => if s 0 then 1 else 0
        invFun := fun x _ => decide (x = 1)
        left_inv := fun s => funext fun i => by fin_cases i; cases hs : s 0 <;> simp [hs]
        right_inv := fun x => by fin_cases x <;> rfl }
    let ot2 : BaseOTScheme 0 (BitString 1) Unit Unit := idealBaseOTScheme 0 () ()
    let H : Matrix (Fin 2) (Fin (2 * 2 ^ 0)) (ZMod 2) := 1
    let α : Fin 2 → BitString 0 := fun _ => Fin.elim0
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svSenderTreeReal G2 leafEquiv ot2 α 1 0 1) >>=
        fun xs => D_S (svSenderCompress H 1 α 1 xs)))
      (ProbComp.eval (OracleComp.pi (svSenderTreeSim G2 leafEquiv (fun _ _ => pure ()) 1 α 1 0) >>=
        fun xs => D_S (svSenderCompress H 1 α 1 xs))) = 0 ∧
    Game.advantage
      (ProbComp.eval (OracleComp.pi (svRecvTreeReal G2 leafEquiv ot2 α 1 0 1) >>=
        fun xs => D_R (svRecvCompress G2 leafEquiv H 1 α 1 xs)))
      (ProbComp.eval (OracleComp.pi (svRecvTreeSim G2 leafEquiv (fun _ => pure ()) 1 α 1 1) >>=
        fun xs => D_R (svRecvCompress G2 leafEquiv H 1 α 1 xs))) = 0 := by
  intro G2 leafEquiv ot2 H α
  have hotR : ∀ k γ D', ot2.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
    fun _ _ _ => by simp [ot2, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
  have hotS : ∀ k γ D', ot2.corruptSenderAdvantage (fun _ => pure ()) k γ D' = 0 :=
    fun _ _ _ => by simp [ot2, BaseOTScheme.corruptSenderAdvantage, idealBaseOTScheme]
  have hpprf : ∀ x : BitString 0, pprfRealDist G2 x = pprfIdealDist G2 x := fun x => by
    simp [pprfRealDist, pprfIdealDist, ggmPuncture, GGM.evalBits_zero, PMF.bind_const]
  refine ⟨le_antisymm ((svSender_multiTree_advantage_le G2 leafEquiv ot2 _ H 1 α 1 0 1
      (fun _ => by simp) D_S).trans_eq (by simp [hotR, hpprf])) zero_le,
    le_antisymm ((svRecv_multiTree_advantage_le G2 leafEquiv ot2 _ H 1 α 1 0 1
      (fun _ => by simp) D_R).trans_eq (by simp [hotS])) zero_le⟩

end Witness

end Cslib.Crypto.Protocols.VOLE
