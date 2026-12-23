/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.VoleItHSecurity
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Probability.PMF.Filter
import Mathlib.Tactic.NormNum

/-!
# Extended Challenge Grinding for Higher-Degree QuickSilver in VOLE-in-the-Head

Formalizes extended low-order zero-bit challenge grinding and its ideal-commitment 5-move
VOLE-in-the-Head soundness instantiations, building on
`CslibFrontier.Crypto.Protocols.FAEST.VoleItHSecurity`:

* **32-bit grinding-word predicate and mask:** `extraGrindingOk` checks that the low
  `min wExtra 32` bits of a `32`-bit little-endian word are `false` (saturating at `32` when
  `wExtra > 32`), with exact accepted-word count `2 ^ (32 - wExtra)` for `wExtra ≤ 32`
  (`extraGrindingOk_card`) and exact equivalence with the shift-safe `UInt32` bitmask
  `extraGrindingMask` (`extraGrindingMask_and_eq_zero_iff`; an inline private witness records the
  `wExtra = 32` modular shift-wrap hazard of naive `((1 : UInt32) <<< 32) - 1`).
* **Extended challenge decoder and escape bound:** `extraGrindingDecode` pairs `grindingDecode`
  with an independent `BitString wExtra` all-zero check (taking `BitString wExtra` directly rather
  than slicing a `BitString 32` word) to tighten the single-query degree-`d_zk` QuickSilver escape
  bound to `d_zk / 2 ^ (λ + wExtra)` (`extraGrindingDecode_qs_escape_le`). For example, at
  `d_zk = 32`, `λ = 128`, `wExtra = 2`, this yields `32 / 2 ^ 130 = 8 / 2 ^ 128 < 9 / 2 ^ 128`.
* **Ideal-commitment 5-move VOLEitH bounds:** instantiates `voleItHIdeal5MoveIOPWith_rbr_escape_le`
  (`voleItHIdeal5Move_extraGrinding_rbr_escape_le`) and
  `voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound`
  (`voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound`) with `extraGrindingDecode`.

## Scope

* **Ideal-commitment VOLEitH model:** `voleItHIdeal5Move_extraGrinding_rbr_escape_le` and
  `voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound` instantiate the ideal-commitment
  5-move IOP of `FAEST.VoleItHSecurity`, not full BAVC-backed VOLE-in-the-Head or FAEST signatures
  (#4987, #7068). In the ROM knowledge-soundness bound, `voleItHRel` restricts only `com.w` and
  does not couple `com.uTrees` to `(com.w, com.v)`, so no `IsUniversalHash` hypothesis on `H_vh`
  is assumed there (unlike `voleItHIdeal5Move_extraGrinding_rbr_escape_le`).
* **Single-shot and `UInt32` mask models:** `extraGrindingDecode_qs_escape_le` models single-shot
  verifier rejection on a uniform `(λ + wExtra)`-bit challenge (not a stateful XOF counter), and
  `extraGrindingDecode` takes `BitString wExtra` directly (not bridged here to `extraGrindingOk`
  on a `32`-bit word). Both `extraGrindingOk` and `extraGrindingMask` saturate at `32 ≤ wExtra`.
* **Source correspondence:** explicit-constant parameterizations motivated by [BaumBMRS2023]
  (locator not verified), [BaumEtAl2026FAEST], and [VoleMole2026] (the extra `wExtra`-bit grinding
  beyond `λ` bits is an extension beyond the pinned [VoleMole2026] revision `87af6871`; these
  constructions are not presented as cited theorem endpoints).

## Main definitions

* `Cslib.Crypto.FAEST.extraGrindingOk`: low-order `min wExtra 32`-bit zero predicate on
  `BitString 32`.
* `Cslib.Crypto.FAEST.extraGrindingMask`: shift-safe `32`-bit grinding bitmask on `UInt32`.
* `Cslib.Crypto.FAEST.extraGrindingDecode`: combined FAEST `grindingDecode` and `wExtra`-bit
  extended grinding challenge decoder.

## Main results

* `Cslib.Crypto.FAEST.extraGrindingOk_card`,
  `Cslib.Crypto.FAEST.extraGrindingMask_and_eq_zero_iff`: accepted word count `2 ^ (32 - wExtra)`
  (for `wExtra ≤ 32`) and exact `UInt32` bitmask equivalence.
* `Cslib.Crypto.FAEST.extraGrindingDecode_qs_escape_le`: single-query QuickSilver escape bound
  `d_zk / 2 ^ (λ + wExtra)`.
* `Cslib.Crypto.FAEST.voleItHIdeal5Move_extraGrinding_rbr_escape_le`,
  `Cslib.Crypto.FAEST.voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound`:
  ideal-commitment 5-move RBR escape and classical-ROM BCS knowledge-soundness bounds under
  `extraGrindingDecode`.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head*][BaumBMRS2023], CRYPTO 2023 (locator not verified).
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], Version 3.0
  (September 1, 2026), Section 2.1 (Challenge Grinding, printed/PDF pp. 7-8), Section 3.1
  (`w_grind` parameter, printed/PDF pp. 13-15), Section 5.5 (Challenge Decomposition
  `chall[λ - w_grind .. λ) = 0^{w_grind}`, printed/PDF pp. 33-34), Sections 8.2-8.3 (Signing
  32-bit counter grinding loop `ctr = 2^32 - 1` and Verification, printed/PDF pp. 64-67), and
  Section 10.9.4 (Claim 2 ZKHash check, `chall_3` grinding suffix, and Corollary 10.41,
  printed/PDF pp. 111-115).
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], GitHub repository
  `cloudflareresearch/vole-mole`, commit `87af6871f49d29f9613ee893485c50566ca7d620` (2026-11-18),
  `README.md` (PomFRIT, VOLE-IHAT, and VOLE-ACT post-quantum anonymous credentials over FAEST
  VOLE-in-the-Head).
-/

public section

open Cslib.ForMathlib.Fintype (card_filter_forall_mem_eq)

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped ENNReal

/-! ### 1. Extended Grinding Predicate, Cardinality, and `UInt32` Mask Safety -/

/-- Low-order `min wExtra 32`-bit zero predicate on a `32`-bit little-endian extended grinding
word. For `wExtra > 32`, the condition `i.val < wExtra` holds for every `i : Fin 32`, so the
predicate saturates and accepts only the all-zero word (matching `extraGrindingMask`). -/
@[expose] def extraGrindingOk (wExtra : ℕ) (extra : BitString 32) : Bool :=
  decide (∀ i : Fin 32, i.val < wExtra → extra i = false)

/-- Propositional characterization of `extraGrindingOk wExtra extra = true`. -/
theorem extraGrindingOk_eq_true_iff (wExtra : ℕ) (extra : BitString 32) :
    extraGrindingOk wExtra extra = true ↔ ∀ i : Fin 32, i.val < wExtra → extra i = false := by
  unfold extraGrindingOk
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Exact count of `32`-bit words passing `extraGrindingOk wExtra` when `wExtra ≤ 32`: fixing the
low `wExtra` coordinates to `false` leaves `32 - wExtra` unconstrained bits. -/
theorem extraGrindingOk_card {wExtra : ℕ} (hw : wExtra ≤ 32) :
    (Finset.univ.filter fun e : BitString 32 => extraGrindingOk wExtra e = true).card =
      2 ^ (32 - wExtra) := by
  let P : Finset (Fin 32) := Finset.univ.filter fun i : Fin 32 => (i : ℕ) < wExtra
  have hfilt : (Finset.univ.filter fun e : BitString 32 => extraGrindingOk wExtra e = true) =
      Finset.univ.filter fun e : Fin 32 → Bool => ∀ i ∈ P, e i = (fun _ => false) i := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extraGrindingOk_eq_true_iff, P]
  rw [hfilt, card_filter_forall_mem_eq P (fun _ => false), Fintype.card_bool,
    Finset.card_compl, Fintype.card_fin, Fin.card_filter_lt hw]

/-- Shift-safe `32`-bit grinding mask selecting the low `min wExtra 32` bits of a `UInt32`.
Explicitly saturating at `32 ≤ wExtra` avoids `UInt32` modular shift wraparound at `wExtra = 32`. -/
@[expose] def extraGrindingMask (wExtra : ℕ) : UInt32 :=
  if 32 ≤ wExtra then 0xFFFFFFFF else ((1 : UInt32) <<< UInt32.ofNat wExtra) - 1

private theorem toNat_extraGrindingMask (wExtra : ℕ) :
    (extraGrindingMask wExtra).toNat = 2 ^ min wExtra 32 - 1 := by
  by_cases hw : 32 ≤ wExtra
  · simp only [extraGrindingMask, hw, ↓reduceIte, Nat.min_eq_right hw]
    decide
  · have hlt : wExtra < 32 := Nat.lt_of_not_ge hw
    have hpow : 2 ^ wExtra < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlt
    have hpos : 0 < 2 ^ wExtra := Nat.two_pow_pos wExtra
    simp only [extraGrindingMask, hw, ↓reduceIte, Nat.min_eq_left hlt.le]
    have hshift : ((1 : UInt32) <<< UInt32.ofNat wExtra).toNat = 2 ^ wExtra := by
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_one, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (lt_trans hlt (by decide : 32 < 2 ^ 32)),
        Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow]
    have hle : (1 : UInt32) ≤ (1 : UInt32) <<< UInt32.ofNat wExtra := by
      rw [UInt32.le_iff_toNat_le, hshift, UInt32.toNat_one]; omega
    rw [UInt32.toNat_sub_of_le _ _ hle, hshift, UInt32.toNat_one]

/-- Masking the little-endian `UInt32` encoding of `extra : BitString 32` with
`extraGrindingMask wExtra` yields `0` if and only if `extraGrindingOk wExtra extra = true`. -/
theorem extraGrindingMask_and_eq_zero_iff (wExtra : ℕ) (extra : BitString 32) :
    (UInt32.ofNat (BitString.equivFin 32 extra : ℕ) &&& extraGrindingMask wExtra = 0) ↔
      extraGrindingOk wExtra extra = true := by
  have hval : (UInt32.ofNat (BitString.equivFin 32 extra : ℕ)).toNat =
      (BitString.equivFin 32 extra : ℕ) := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (BitString.equivFin 32 extra).isLt
  rw [← UInt32.toNat_inj, UInt32.toNat_and, UInt32.toNat_zero, hval,
    toNat_extraGrindingMask wExtra, extraGrindingOk_eq_true_iff]
  constructor
  · intro hzero i hi
    have hbit := congrArg (fun n : ℕ => n.testBit i.val) hzero
    simp only [Nat.testBit_and, Nat.zero_testBit, BitString.testBit_equivFin,
      Nat.testBit_two_pow_sub_one, Nat.lt_min, hi, i.isLt, and_self, decide_true,
      Bool.and_true] at hbit
    exact hbit
  · intro hok
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < min wExtra 32
    · have hk32 : k < 32 := lt_of_lt_of_le hk (Nat.min_le_right _ _)
      have hkw : k < wExtra := lt_of_lt_of_le hk (Nat.min_le_left _ _)
      simp only [BitString.testBit_equivFin extra ⟨k, hk32⟩, hok ⟨k, hk32⟩ hkw, Bool.false_and]
    · simp only [decide_eq_false hk, Bool.and_false]

/-! ### 2. Extended Challenge Decoder, Escape Bound, and Ideal-Commitment VOLEitH Soundness -/

/-- Combined final-challenge decoder checking FAEST `w_grind`-bit trailing grinding via
`grindingDecode` together with `wExtra` additional all-zero grinding bits supplied directly as a
`BitString wExtra` (not sliced from a `BitString 32` word). -/
@[expose] def extraGrindingDecode {F : Type}
    (pChal : ChallengeParams) (wExtra : ℕ) (ι : BitString pChal.nonGrindingBits ↪ F)
    (cd : BitString pChal.securityBits × BitString wExtra) : Option F :=
  if ∀ i : Fin wExtra, cd.2 i = false then
    grindingDecode pChal ι cd.1
  else none

/-- Single-query QuickSilver escape bound with `wExtra` extra grinding bits: for any degree-`≤ d_zk`
polynomial `P` with nonzero degree-`d_zk` coefficient and any claimed lower-degree reply vector
`a : Fin d_zk → F`, a uniform `(λ + wExtra)`-bit challenge passes both grinding checks and hits a
root of `P - qsPolySum d_zk a` with probability at most `d_zk / 2 ^ (λ + wExtra)`. -/
theorem extraGrindingDecode_qs_escape_le {F : Type} [Field F]
    {d_zk : ℕ} (pChal : ChallengeParams) (wExtra : ℕ)
    (ι : BitString pChal.nonGrindingBits ↪ F)
    {P : Polynomial F} (hdeg : P.natDegree ≤ d_zk) (hlead : P.coeff d_zk ≠ 0)
    (a : Fin d_zk → F) :
    (PMF.uniformOfFintype (BitString pChal.securityBits × BitString wExtra)).toOuterMeasure
      {cd | ∃ pt, extraGrindingDecode pChal wExtra ι cd = some pt ∧
        P.eval pt = qsPolySum d_zk a pt} ≤
      (d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra)) := by
  let s : Set (BitString pChal.securityBits) :=
    {c | ∃ h : grindingAccepted pChal c = true,
      P.eval (ι (grindingAcceptedEquiv pChal ⟨c, h⟩)) =
        qsPolySum d_zk a (ι (grindingAcceptedEquiv pChal ⟨c, h⟩))}
  have hsub : {cd : BitString pChal.securityBits × BitString wExtra |
      ∃ pt, extraGrindingDecode pChal wExtra ι cd = some pt ∧
        P.eval pt = qsPolySum d_zk a pt} ⊆ s ×ˢ {fun _ => false} := by
    rintro ⟨c₁, c₂⟩ ⟨pt, hdec, heval⟩
    simp only [extraGrindingDecode, grindingDecode] at hdec
    split_ifs at hdec with h2 h1
    · cases hdec
      exact ⟨⟨h1, heval⟩, funext h2⟩
  rw [← Probability.PMF.uniformOfFintype_prod]
  refine (MeasureTheory.measure_mono hsub).trans ?_
  rw [Probability.PMF.toOuterMeasure_bind_pair_prod, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  calc (PMF.uniformOfFintype (BitString pChal.securityBits)).toOuterMeasure s *
        ((2 : ℝ≥0∞) ^ wExtra)⁻¹
      ≤ ((d_zk : ℝ≥0∞) / (2 : ℝ≥0∞) ^ pChal.securityBits) * ((2 : ℝ≥0∞) ^ wExtra)⁻¹ := by
        gcongr
        exact toOuterMeasure_qsCheck_grinding_raw_le pChal ι hdeg hlead a
    _ = (d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, pow_add,
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH; #4987): per-round RBR escape bound
for `voleItHIdeal5MoveIOPWith` equipped with `extraGrindingDecode` (tracking both `uTrees`
consistency and `voleItHRel`), giving `max (max ε_vh |F|⁻¹) (d_zk / 2 ^ (λ + wExtra))`. -/
theorem voleItHIdeal5Move_extraGrinding_rbr_escape_le
    {F X Y K_vh : Type} [Field F] [Fintype F]
    [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams) (wExtra : ℕ)
    {H_vh : K_vh → X → Y} {ε_vh : ℝ≥0∞}
    (hU : IsUniversalHash (PMF.uniformOfFintype K_vh) H_vh ε_vh)
    (ι : BitString pChal.nonGrindingBits ↪ F) (x : VoleItHStmt F n t d_zk)
    (pref : List (OracleTable 0 (VoleItHSym F X Y n τ d_zk) ×
      VoleItHChal F K_vh t (BitString pChal.securityBits × BitString wExtra)))
    (π : OracleTable 0 (VoleItHSym F X Y n τ d_zk))
    (hdom : voleItHDoomedWith H_vh (extraGrindingDecode pChal wExtra ι) x pref) :
    (PMF.uniformOfFintype
        (VoleItHChal F K_vh t (BitString pChal.securityBits × BitString wExtra))).toOuterMeasure
        {c | ¬ voleItHGoodStepWith H_vh (extraGrindingDecode pChal wExtra ι) x pref π c} ≤
      max (max ε_vh (Fintype.card F : ℝ≥0∞)⁻¹)
        ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra))) :=
  voleItHIdeal5MoveIOPWith_rbr_escape_le hU (extraGrindingDecode pChal wExtra ι)
    (fun hdeg hlead a => extraGrindingDecode_qs_escape_le pChal wExtra ι hdeg hlead a)
    x pref π hdom

/-- Ideal-commitment-model step (not full BAVC-backed VOLEitH; #4987): 5-move classical-ROM
BCS knowledge-soundness bound for `voleItHIdeal5MoveIOPWith` equipped with `extraGrindingDecode`,
with `ε_rbr = max |F|⁻¹ (d_zk / 2 ^ (pChal.securityBits + wExtra))` and verifier Merkle-query cost
`q_V = 2` (at `d_zk = 32`, `pChal.securityBits = 128`, `wExtra = 2`, the QuickSilver escape term
is `32 / 2 ^ 130 = 8 / 2 ^ 128`). Because `voleItHRel` restricts only `com.w` and the
ideal-commitment model does not couple `com.uTrees` to `(com.w, com.v)`, no `IsUniversalHash`
assumption on `H_vh` is needed here (see `voleItHIdeal5Move_extraGrinding_rbr_escape_le` for the
`uTrees`-consistent RBR bound). -/
theorem voleItHIdeal5Move_extraGrinding_rom_knowledgeSoundness_bound
    {F X Y K_vh : Type} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Y] [DecidableEq K_vh] [Fintype K_vh] [Nonempty K_vh]
    {n t τ d_zk : ℕ} (pChal : ChallengeParams) (wExtra : ℕ)
    (H_vh : K_vh → X → Y) (ι : BitString pChal.nonGrindingBits ↪ F)
    (v0 : Fin n → F) (u0 : X)
    {encSym : VoleItHSym F X Y n τ d_zk → List Bool}
    {decSym : List Bool → VoleItHSym F X Y n τ d_zk}
    (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : VoleItHSym F X Y n τ d_zk) (σ : ℕ)
    {P : Cslib.OracleComp
      (BCSROMSpec (VoleItHStmt F n t d_zk)
        (VoleItHChal F K_vh t (BitString pChal.securityBits × BitString wExtra)))
      (VoleItHStmt F n t d_zk × BCSProof 2 (VoleItHSym F X Y n τ d_zk))}
    {t_MT t_FS : ℕ}
    (hMT : Cslib.OracleComp.IsCostBounded bcsMTCost P t_MT)
    (hFS : Cslib.OracleComp.IsCostBounded bcsFSCost P t_FS) :
    let ε_rbr : ℝ≥0∞ :=
      max (Fintype.card F : ℝ≥0∞)⁻¹
        ((d_zk : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + wExtra)))
    bcsKnowledgeSoundnessGame
        (voleItHIdeal5MoveIOPWith (t := t) (τ := τ) (d_zk := d_zk)
          H_vh (extraGrindingDecode pChal wExtra ι) v0 u0)
        voleItHRel voleItHIopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + 2 : ℕ) : ℝ≥0∞) * (ε_rbr + ((t_FS + 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / Fintype.card (VoleItHChal F K_vh t
            (BitString pChal.securityBits × BitString wExtra)))) +
        ((t_MT + 2 : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + 2) + 2 * (t_FS + 2) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  voleItHIdeal5MoveWith_rom_knowledgeSoundness_bound H_vh (extraGrindingDecode pChal wExtra ι)
    (fun hdeg hlead a => extraGrindingDecode_qs_escape_le pChal wExtra ι hdeg hlead a)
    v0 u0 hdec defaultSym σ hMT hFS

/-! ### 3. Concrete Non-Vacuity and Boundary Witnesses -/

section NonVacuity

-- Shift-wrap hazard witness at `wExtra = 32`: naive `((1 : UInt32) <<< 32) - 1` reduces the
-- shift count modulo `32` and evaluates to `0`, erroneously accepting the all-ones word rejected
-- by `extraGrindingOk 32`, whereas `extraGrindingMask 32 = 0xFFFFFFFF` rejects it.
private example :
    ((1 : UInt32) <<< 32) - 1 = 0 ∧
      extraGrindingMask 32 = 0xFFFFFFFF ∧
      extraGrindingOk 32 (fun _ => true) = false ∧
      UInt32.ofNat (BitString.equivFin 32 (fun _ => true) : ℕ) &&&
        (((1 : UInt32) <<< 32) - 1) = 0 ∧
      UInt32.ofNat (BitString.equivFin 32 (fun _ => true) : ℕ) &&&
        extraGrindingMask 32 ≠ 0 := by
  have hrej : extraGrindingOk 32 (fun _ => true) = false := by decide
  refine ⟨by decide, by decide, hrej, ?_, ?_⟩
  · rw [show ((1 : UInt32) <<< 32) - 1 = 0 by decide]; exact UInt32.and_zero
  · intro hzero
    have htrue := (extraGrindingMask_and_eq_zero_iff 32 (fun _ => true)).mp hzero
    rw [hrej] at htrue
    exact Bool.false_ne_true htrue

-- Non-vacuity and extra-bit rejection boundary witness for `extraGrindingDecode_qs_escape_le`
-- over `BinaryField 4` (`λ = 6`, `w_grind = 2`, `wExtra = 2`, `d_zk = 1`, `P = X`, `a = 0`).
private example :
    let pChal : ChallengeParams := ⟨6, 1, 2, by decide, by decide, by decide⟩
    let ι : BitString pChal.nonGrindingBits ↪ BinaryField 4 :=
      (BinaryField.equivBits (by decide : (4 : ℕ) ≠ 0)).symm.toEquiv.toEmbedding
    let lhs := (PMF.uniformOfFintype (BitString pChal.securityBits × BitString 2)).toOuterMeasure
      {cd | ∃ pt, extraGrindingDecode pChal 2 ι cd = some pt ∧
        (Polynomial.X : Polynomial (BinaryField 4)).eval pt = qsPolySum 1 0 pt}
    let rhs : ℝ≥0∞ := (1 : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (pChal.securityBits + 2))
    extraGrindingDecode pChal 2 ι (0, fun _ => true) = none ∧
      extraGrindingDecode pChal 2 ι (0, fun _ => false) = some 0 ∧
      0 < lhs ∧ lhs ≤ rhs ∧ rhs < 1 := by
  intro pChal ι lhs rhs
  have hacc0 : grindingAccepted pChal 0 = true := by decide
  have hdec0 : extraGrindingDecode pChal 2 ι (0, fun _ => false) = some 0 := by
    rw [extraGrindingDecode, ite_eq_left (fun _ => rfl), grindingDecode, dite_eq_left hacc0]
    exact congrArg some (show (BinaryField.equivBits (by decide : (4 : ℕ) ≠ 0)).symm 0 = 0 from
      map_zero _)
  have hrej : extraGrindingDecode pChal 2 ι (0, fun _ => true) = none := by
    rw [extraGrindingDecode, ite_eq_right (fun h => Bool.noConfusion (h 0))]
  have hlhs_pos : 0 < lhs := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr
      ⟨0, hdec0, by simp [qsPolySum]⟩))
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  refine ⟨hrej, hdec0, hlhs_pos, by
    simpa only [Nat.cast_one] using extraGrindingDecode_qs_escape_le (F := BinaryField 4)
      (d_zk := 1) pChal 2 ι (P := Polynomial.X) (by simp) (by simp) 0, ?_⟩
  dsimp only [rhs, pChal]; rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)

end NonVacuity

end Cslib.Crypto.FAEST
