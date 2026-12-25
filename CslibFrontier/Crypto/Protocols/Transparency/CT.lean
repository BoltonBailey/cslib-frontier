/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.Transparency.Common
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.TLog.PolyTime
import CslibFrontier.Crypto.Protocols.TLog.Security
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# RFC 9162 Certificate Transparency v2.0: Dynamic `SUBPROOF` Transitivity & Non-Equivocation

This module stacks directly on `CslibFrontier.Crypto.Protocols.TLog.MerkleLog` and
`CslibFrontier.Crypto.Protocols.TLog.Security` (reusing RFC 6962 / RFC 9162 `mth`,
`inclusionProof`, `verifyInclusion`, `consistencySubproof`, `consistencyProof`,
`verifyConsistency`, and their deterministic collision extractors read-only) to formalize:

1. **Structural `SUBPROOF` properties ([RFC9162], Section 2.1.4):** exact base-case normal forms
   (`consistencySubproof_zero`, `consistencySubproof_of_lt`, `consistencySubproof_self_true`,
   `consistencySubproof_self_false`) and the sharp logarithmic length bound
   `length_consistencySubproof_le` (`≤ Nat.log 2 (leaves.length - 1) + 2`).
2. **Append-only consistency transitivity (`verifyConsistency_trans_of_prefix`,
   `extractTransitivityCollision`, `ct_consistency_transitivity_or_collision`):**
   * Honest transitivity: if `L₁ <+: L₂` and `L₂ <+: L₃` with `0 < L₁.length`, then `L₁ <+: L₃`
     and `consistencyProof H toBytes L₃ L₁.length` verifies `mth L₁` against `mth L₃`.
   * Cryptographic transitivity under CRHF: if `verifyConsistency` accepts `(L₁, L₂, p₁₂)` and
     `(L₂, L₃, p₂₃)`, then either `L₁ <+: L₃` (with a verifying consistency proof) or
     `extractTransitivityCollision` outputs an explicit `H`-collision. Lifted to the probabilistic
     game `ctTransitivityGame` with zero-loss, uniform strict-PPT reduction
     `ctTransitivityBreakerToCollisionFinder` to `Cslib.Crypto.CollisionResistantForOn`.
3. **Leaf-level non-equivocation across consistent snapshots (`extractLeafEquivocationCollision`,
   `ctLeafEquivocationGame`, `CTLeafEquivocationFree`):** if two log snapshots `(L₁, L₂)` carry a
   verifying `SUBPROOF` consistency proof while opening the same index `i < L₁.length` via
   `verifyInclusion` to differing leaves `leaf₁ ≠ leaf₂`, `extractLeafEquivocationCollision`
   outputs an explicit `H`-collision. Lifted to the probabilistic game `ctLeafEquivocationGame`
   with zero-loss, uniform strict-PPT reduction `ctLeafEquivocatorToCollisionFinder` to
   `Cslib.Crypto.CollisionResistantForOn`.

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.extractTransitivityCollision`,
  `Cslib.Crypto.Protocols.Transparency.CTTransitivityOutput`,
  `Cslib.Crypto.Protocols.Transparency.encCTTransitivityOutput`,
  `Cslib.Crypto.Protocols.Transparency.CTTransitivityBreaker`,
  `Cslib.Crypto.Protocols.Transparency.isCTTransitivityBreak`,
  `Cslib.Crypto.Protocols.Transparency.ctTransitivityGame`,
  `Cslib.Crypto.Protocols.Transparency.CTTransitivitySound`,
  `Cslib.Crypto.Protocols.Transparency.ctTransitivityBreakerToCollisionFinder`: RFC 9162
  append-only consistency transitivity extractor, security game, and collision reduction.
* `Cslib.Crypto.Protocols.Transparency.extractLeafEquivocationCollision`,
  `Cslib.Crypto.Protocols.Transparency.CTLeafEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.encCTLeafEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.CTLeafEquivocator`,
  `Cslib.Crypto.Protocols.Transparency.isCTLeafEquivocation`,
  `Cslib.Crypto.Protocols.Transparency.ctLeafEquivocationGame`,
  `Cslib.Crypto.Protocols.Transparency.CTLeafEquivocationFree`,
  `Cslib.Crypto.Protocols.Transparency.ctLeafEquivocatorToCollisionFinder`: RFC 9162 leaf-level
  non-equivocation extractor, security game, and collision reduction.

## Main results

* `Cslib.Crypto.Protocols.Transparency.length_consistencySubproof_le`: sharp logarithmic bound on
  RFC 9162 `SUBPROOF` digest count.
* `Cslib.Crypto.Protocols.Transparency.verifyConsistency_trans_of_prefix`,
  `Cslib.Crypto.Protocols.Transparency.extractTransitivityCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.ct_consistency_transitivity_or_collision`: deterministic
  transitivity completeness and explicit collision dichotomy.
* `Cslib.Crypto.Protocols.Transparency.succProbability_ctTransitivityGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_ctTransitivityBreakerToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.ctTransitivitySound_of_collisionResistantForOn`: zero-loss,
  certified strict-PPT CRHF reduction for CT consistency transitivity.
* `Cslib.Crypto.Protocols.Transparency.extractLeafEquivocationCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.succProbability_ctLeafEquivocationGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_ctLeafEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.ctLeafEquivocationFree_of_collisionResistantForOn`:
  deterministic and certified strict-PPT CRHF reductions for CT leaf-level non-equivocation.

## References

* [B. Laurie, E. Messeri, R. Stradling, *Certificate Transparency Version 2.0*,
  RFC 9162][RFC9162], Sections 2.1.3 and 2.1.4.
* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Sections 2.1.1 and 2.1.2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.1-8.1.1 (Attack Game 8.1 and Definitions 8.1-8.2,
  printed pp. 290-291).
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### RFC 9162 `SUBPROOF` normal forms and logarithmic length bound -/

/-- `SUBPROOF(0, D[n], b) = []`. -/
@[simp, scoped grind =]
theorem consistencySubproof_zero {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) (complete : Bool) :
    consistencySubproof H toBytes 0 leaves complete = [] := by
  rw [consistencySubproof_eq]
  simp

/-- `SUBPROOF(m, D[n], b) = []` whenever `n < m`. -/
@[simp, scoped grind =]
theorem consistencySubproof_of_lt {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {first : ℕ} {leaves : List (List UInt8)} (h : leaves.length < first) (complete : Bool) :
    consistencySubproof H toBytes first leaves complete = [] := by
  rw [consistencySubproof_eq]
  simp [h]

/-- `SUBPROOF(n, D[n], true) = []` for `n > 0` ([RFC9162], Section 2.1.4.1). -/
@[simp, scoped grind =]
theorem consistencySubproof_self_true {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {leaves : List (List UInt8)} (hpos : 0 < leaves.length) :
    consistencySubproof H toBytes leaves.length leaves true = [] := by
  rw [consistencySubproof_eq]
  have hne : leaves.length ≠ 0 := by omega
  simp [hne]

/-- `SUBPROOF(n, D[n], false) = [MTH(D[n])]` for `n > 0` ([RFC9162], Section 2.1.4.1). -/
@[simp, scoped grind =]
theorem consistencySubproof_self_false {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {leaves : List (List UInt8)} (hpos : 0 < leaves.length) :
    consistencySubproof H toBytes leaves.length leaves false = [mth H toBytes leaves] := by
  rw [consistencySubproof_eq]
  have hne : leaves.length ≠ 0 := by omega
  simp [hne]

/-- Sharp logarithmic upper bound on RFC 9162 `SUBPROOF(first, leaves, complete)` digest count:
at most `Nat.log 2 (leaves.length - 1) + 2` digests (attained e.g. at `(first = 3, n = 7)`). -/
theorem length_consistencySubproof_le {D : Type*} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (first : ℕ) (leaves : List (List UInt8)) (complete : Bool) :
    (consistencySubproof H toBytes first leaves complete).length ≤
      Nat.log 2 (leaves.length - 1) + 2 := by
  induction hn : leaves.length using Nat.strong_induction_on
      generalizing first leaves complete with
  | ind n ih =>
    rw [consistencySubproof_eq]
    by_cases hbad : first = 0 ∨ leaves.length < first
    · simp [hbad]
    · simp only [hbad, ↓reduceIte]
      by_cases heq : first = leaves.length
      · simp only [heq, ↓reduceIte]
        cases complete <;> simp
      · simp only [heq, ↓reduceIte]
        have h2 : 2 ≤ n := by omega
        set k := largestPowerOfTwoLt leaves.length
        have hk_eq : k = 2 ^ Nat.log 2 (n - 1) := by
          simpa only [k, hn] using largestPowerOfTwoLt_eq_two_pow_log h2
        have hk_pos : 0 < k := by
          simpa only [k, hn] using largestPowerOfTwoLt_pos h2
        have hk_lt : k < n := by
          simpa only [k, hn] using largestPowerOfTwoLt_lt (by omega : 1 ≤ n)
        have h2k : n ≤ 2 * k := by
          simpa only [k, hn] using le_two_mul_largestPowerOfTwoLt h2
        by_cases hmk : first ≤ k
        · simp only [hmk, ↓reduceIte, List.length_append, List.length_singleton]
          have hlen_l : (leaves.take k).length = k := by rw [List.length_take, hn]; omega
          by_cases hk1 : k = 1
          · have hfeq : first = (leaves.take k).length := by omega
            have hpos_l : 0 < (leaves.take k).length := by omega
            cases complete
            · rw [hfeq, consistencySubproof_self_false H toBytes hpos_l]; simp
            · rw [hfeq, consistencySubproof_self_true H toBytes hpos_l]; simp
          · have hrec := ih k hk_lt first (leaves.take k) complete hlen_l
            have hlt : k - 1 < 2 ^ Nat.log 2 (n - 1) := by omega
            have hlog := Nat.log_lt_of_lt_pow (by omega : k - 1 ≠ 0) hlt
            omega
        · simp only [hmk, ↓reduceIte, List.length_append, List.length_singleton]
          have hlen_r : (leaves.drop k).length = n - k := by rw [List.length_drop, hn]
          by_cases hr1 : n - k = 1
          · have hf1 : first - k = 1 := by omega
            rw [hf1, ← hr1, ← hlen_r, consistencySubproof_eq]
            simp [hlen_r, hr1]
          · have hrec := ih (n - k) (by omega) (first - k) (leaves.drop k) false hlen_r
            have hlt : n - k - 1 < 2 ^ Nat.log 2 (n - 1) := by omega
            have hlog := Nat.log_lt_of_lt_pow (by omega : n - k - 1 ≠ 0) hlt
            omega

scoped grind_pattern length_consistencySubproof_le =>
  consistencySubproof H toBytes first leaves complete

/-! ### Append-only consistency transitivity -/

/-- **Honest append-only consistency transitivity**: if `L₁ <+: L₂` and `L₂ <+: L₃` with
`0 < L₁.length`, then `L₁ <+: L₃` and `consistencyProof H toBytes L₃ L₁.length` verifies
`mth L₁` against `mth L₃` whenever `H`-outputs have fixed serialized byte length. -/
theorem verifyConsistency_trans_of_prefix {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (hlen : ∃ ℓ, ∀ x, (toBytes (H x)).length = ℓ)
    {L₁ L₂ L₃ : List (List UInt8)} (hpos : 0 < L₁.length)
    (h12 : L₁ <+: L₂) (h23 : L₂ <+: L₃) :
    L₁ <+: L₃ ∧
      verifyConsistency H toBytes L₁.length L₃.length
        (mth H toBytes L₁) (mth H toBytes L₃) (consistencyProof H toBytes L₃ L₁.length) = true := by
  have h13 : L₁ <+: L₃ := h12.trans h23
  refine ⟨h13, ?_⟩
  obtain ⟨t, ht⟩ := h13
  have htake : L₃.take L₁.length = L₁ := by rw [← ht, List.take_left]
  have hle : L₁.length ≤ L₃.length := by rw [← ht, List.length_append]; omega
  simpa only [htake] using verifyConsistency_consistencyProof H toBytes hlen L₃ hpos hle

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from a
transitivity violation where `verifyConsistency` accepts `(L₁, L₂, p₁₂)` and `(L₂, L₃, p₂₃)` while
`L₁` is not a prefix of `L₃`. -/
@[expose] def extractTransitivityCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ L₃ : List (List UInt8)) (p₁₂ p₂₃ : List D) :
    Option (List UInt8 × List UInt8) :=
  if L₁ ≠ L₂.take L₁.length then
    extractConsistencyCollision H toBytes L₁ L₂ p₁₂
  else
    extractConsistencyCollision H toBytes L₂ L₃ p₂₃

/-- **Soundness of append-only consistency transitivity**: if `verifyConsistency` accepts both
`(L₁, L₂, p₁₂)` and `(L₂, L₃, p₂₃)` while `L₁ ≠ L₃.take L₁.length`, then
`extractTransitivityCollision` explicitly constructs an `H`-collision. -/
theorem extractTransitivityCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ L₃ : List (List UInt8)} {p₁₂ p₂₃ : List D}
    (h12 : verifyConsistency H toBytes L₁.length L₂.length
      (mth H toBytes L₁) (mth H toBytes L₂) p₁₂ = true)
    (h23 : verifyConsistency H toBytes L₂.length L₃.length
      (mth H toBytes L₂) (mth H toBytes L₃) p₂₃ = true)
    (hne : L₁ ≠ L₃.take L₁.length) :
    ∃ u v, extractTransitivityCollision H toBytes L₁ L₂ L₃ p₁₂ p₂₃ = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  have hle12 : L₁.length ≤ L₂.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₂.length < L₁.length)] at h12
  unfold extractTransitivityCollision
  by_cases hpre12 : L₁ ≠ L₂.take L₁.length
  · rw [ite_eq_left hpre12]
    exact extractConsistencyCollision_spec hpair h12 hpre12
  · rw [ite_eq_right hpre12]
    have heq12 : L₁ = L₂.take L₁.length := not_not.mp hpre12
    have hpre23 : L₂ ≠ L₃.take L₂.length := fun heq23 => hne (by
      conv_lhs => rw [heq12, heq23, List.take_take, Nat.min_eq_left hle12])
    exact extractConsistencyCollision_spec hpair h23 hpre23

/-- **Deterministic RFC 9162 transitivity dichotomy**: whenever `verifyConsistency` accepts
`(L₁, L₂, p₁₂)` and `(L₂, L₃, p₂₃)` (under `DigestPairInjective` and fixed digest byte length),
either `L₁ <+: L₃` and `consistencyProof H toBytes L₃ L₁.length` verifies `(L₁, L₃)`, or
`extractTransitivityCollision` produces an explicit `H`-collision. -/
theorem ct_consistency_transitivity_or_collision {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    (hlen : ∃ ℓ, ∀ x, (toBytes (H x)).length = ℓ)
    {L₁ L₂ L₃ : List (List UInt8)} {p₁₂ p₂₃ : List D}
    (h12 : verifyConsistency H toBytes L₁.length L₂.length
      (mth H toBytes L₁) (mth H toBytes L₂) p₁₂ = true)
    (h23 : verifyConsistency H toBytes L₂.length L₃.length
      (mth H toBytes L₂) (mth H toBytes L₃) p₂₃ = true) :
    (L₁ <+: L₃ ∧ verifyConsistency H toBytes L₁.length L₃.length
      (mth H toBytes L₁) (mth H toBytes L₃) (consistencyProof H toBytes L₃ L₁.length) = true) ∨
    (∃ u v, extractTransitivityCollision H toBytes L₁ L₂ L₃ p₁₂ p₂₃ = some (u, v) ∧
      u ≠ v ∧ H u = H v) := by
  have hpos1 : 0 < L₁.length := by
    by_contra h0
    have hz : L₁.length = 0 := by omega
    rw [hz, verifyConsistency_zero_left] at h12
    simp at h12
  have hle12 : L₁.length ≤ L₂.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₂.length < L₁.length)] at h12
  have hle23 : L₂.length ≤ L₃.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₃.length < L₂.length)] at h23
  by_cases h13 : L₁ = L₃.take L₁.length
  · left
    refine ⟨h13 ▸ List.take_prefix L₁.length L₃, ?_⟩
    simpa only [← h13] using
      verifyConsistency_consistencyProof H toBytes hlen L₃ hpos1 (hle12.trans hle23)
  · right
    exact extractTransitivityCollision_spec hpair h12 h23 h13

/-! ### Probabilistic game and CRHF reduction for CT consistency transitivity -/

/-- Output of an RFC 9162 consistency-transitivity adversary: three logs `firstLeaves`,
`middleLeaves`, `thirdLeaves`, and two claimed consistency proofs `proof₁₂`, `proof₂₃`. -/
@[ext]
structure CTTransitivityOutput (D : Type) where
  /-- Earliest log snapshot `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Intermediate log snapshot `L₂`. -/
  middleLeaves : List (List UInt8)
  /-- Latest log snapshot `L₃`. -/
  thirdLeaves : List (List UInt8)
  /-- Claimed consistency proof from `L₁` to `L₂`. -/
  proof₁₂ : List D
  /-- Claimed consistency proof from `L₂` to `L₃`. -/
  proof₂₃ : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `CTTransitivityOutput D`: framed logs `L₁, L₂, L₃` and consistency proofs
`proof₁₂, proof₂₃`. -/
enc_structure encCTTransitivityOutput (D : Type) (encD : D ↪ List Bool) :
    CTTransitivityOutput D where
  firstLeaves : (encList encUInt8List), middleLeaves : (encList encUInt8List),
  thirdLeaves : (encList encUInt8List), proof₁₂ : (encList encD), proof₂₃ : (encList encD)

/-- A CT consistency-transitivity adversary receives `(n, d)` and outputs a
`CTTransitivityOutput D`. -/
abbrev CTTransitivityBreaker (Param D : Type) :=
  ℕ → Param → ProbComp (CTTransitivityOutput D)

/-- Winning condition for the CT consistency-transitivity game: `verifyConsistency` accepts both
`(L₁, L₂, proof₁₂)` and `(L₂, L₃, proof₂₃)`, yet `L₁` is not a prefix of `L₃`. -/
@[expose] def isCTTransitivityBreak {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : CTTransitivityOutput D) : Bool :=
  decide (out.firstLeaves ≠ out.thirdLeaves.take out.firstLeaves.length) &&
    verifyConsistency H toBytes out.firstLeaves.length out.middleLeaves.length
      (mth H toBytes out.firstLeaves) (mth H toBytes out.middleLeaves) out.proof₁₂ &&
    verifyConsistency H toBytes out.middleLeaves.length out.thirdLeaves.length
      (mth H toBytes out.middleLeaves) (mth H toBytes out.thirdLeaves) out.proof₂₃

/-- Propositional characterization of `isCTTransitivityBreak`. -/
@[simp, scoped grind =]
theorem isCTTransitivityBreak_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : CTTransitivityOutput D} :
    isCTTransitivityBreak H toBytes out = true ↔
      out.firstLeaves ≠ out.thirdLeaves.take out.firstLeaves.length ∧
      verifyConsistency H toBytes out.firstLeaves.length out.middleLeaves.length
        (mth H toBytes out.firstLeaves) (mth H toBytes out.middleLeaves) out.proof₁₂ = true ∧
      verifyConsistency H toBytes out.middleLeaves.length out.thirdLeaves.length
        (mth H toBytes out.middleLeaves) (mth H toBytes out.thirdLeaves) out.proof₂₃ = true := by
  simp only [isCTTransitivityBreak, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **CT append-only consistency transitivity game**: draw `d ← setup n`, run `adversary n d`, and
accept when its output satisfies `isCTTransitivityBreak` under `byteHash H d`. -/
@[expose] noncomputable def ctTransitivityGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : CTTransitivityBreaker Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isCTTransitivityBreak (byteHash H d) toBytes out

/-- Asymptotic append-only consistency transitivity of RFC 9162 CT v2 logs: every uniform strict
PPT `CTTransitivityBreaker` wins `ctTransitivityGame` with negligible probability. -/
abbrev CTTransitivitySound {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (ctTransitivityGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encCTTransitivityOutput D encD)
        (fun p => adversary p.1 p.2))

/-- Explicit collision-finding reduction from a `CTTransitivityBreaker`: run `adversary n d` and
invoke `extractTransitivityCollision`. -/
def ctTransitivityBreakerToCollisionFinder {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : CTTransitivityBreaker Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractTransitivityCollision (byteHash H d) toBytes
      out.firstLeaves out.middleLeaves out.thirdLeaves out.proof₁₂ out.proof₂₃)

/-- **Zero-loss CT consistency-transitivity reduction**: for every security parameter `n` and
adversary, the transitivity-breaking probability is at most the `collisionGameFor` probability of
`ctTransitivityBreakerToCollisionFinder`. -/
theorem succProbability_ctTransitivityGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : CTTransitivityBreaker Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (ctTransitivityGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (ctTransitivityBreakerToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [ctTransitivityGame, collisionGameFor, Game.withSetup, collisionExperiment,
    ctTransitivityBreakerToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isCTTransitivityBreak (byteHash H d) toBytes out
  · simp
  · obtain ⟨hne, h12, h23⟩ := isCTTransitivityBreak_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractTransitivityCollision_spec (hpair d) h12 h23 hne)
    simp [hcol]

/-- **PPT efficiency witness for `ctTransitivityBreakerToCollisionFinder`**: uniform strict PPT
whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_ctTransitivityBreakerToCollisionFinder {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : CTTransitivityBreaker Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encCTTransitivityOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ctTransitivityBreakerToCollisionFinder H toBytes adversary p.1 p.2) := by
  refine hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (g := fun p : (ℕ × Param) × CTTransitivityOutput D =>
      extractTransitivityCollision (byteHash H p.1.2) toBytes
        p.2.firstLeaves p.2.middleLeaves p.2.thirdLeaves p.2.proof₁₂ p.2.proof₂₃) ?_)
  let encP := encProd (encProd encUnary encParam) (encCTTransitivityOutput D encD)
  have hcons := fun {L₁ L₂ : ((ℕ × Param) × CTTransitivityOutput D) → List (List UInt8)}
      {pr : ((ℕ × Param) × CTTransitivityOutput D) → List D}
      (h1 : ComputableInPolyTime L₁ encP (encList encUInt8List))
      (h2 : ComputableInPolyTime L₂ encP (encList encUInt8List))
      (hpr : ComputableInPolyTime pr encP (encList encD)) =>
    computableInPolyTime_extractConsistencyCollision (encIn := encP) hH hDlen htoBytes
      (d := fun p => p.1.2) (L₁ := L₁) (L₂ := L₂) (proof := pr) (by realize_ppt) h1 h2 hpr
  have _ := hcons (L₁ := fun p => p.2.firstLeaves) (L₂ := fun p => p.2.middleLeaves)
    (pr := fun p => p.2.proof₁₂) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ := hcons (L₁ := fun p => p.2.middleLeaves) (L₂ := fun p => p.2.thirdLeaves)
    (pr := fun p => p.2.proof₂₃) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [extractTransitivityCollision]

/-- **Asymptotic CT consistency transitivity from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain eventually containing all byte-aligned inputs,
`H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (byteHash H d) toBytes` holds for all `d`, then RFC 9162 consistency proofs
are asymptotically transitive (`CTTransitivitySound`). -/
theorem ctTransitivitySound_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    CTTransitivitySound encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (ctTransitivityBreakerToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_ctTransitivityBreakerToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_ctTransitivityGame_le_collisionGameFor setup H toBytes valid hpair
        adversary n hn

/-! ### Leaf-level non-equivocation across consistent CT snapshots -/

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from two
snapshots `(L₁, L₂)` linked by a verifying consistency proof `consProof` together with verifying
inclusion proofs `incProof₁`, `incProof₂` opening index `index < L₁.length` to distinct leaves
`leaf₁ ≠ leaf₂`. -/
def extractLeafEquivocationCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (L₁ L₂ : List (List UInt8)) (index : ℕ)
    (leaf₁ leaf₂ : List UInt8) (consProof incProof₁ incProof₂ : List D) :
    Option (List UInt8 × List UInt8) :=
  if leaf₁ ≠ L₁.getD index [] then
    extractInclusionCollision H toBytes L₁ index leaf₁ incProof₁
  else if leaf₂ ≠ L₂.getD index [] then
    extractInclusionCollision H toBytes L₂ index leaf₂ incProof₂
  else
    extractConsistencyCollision H toBytes L₁ L₂ consProof

/-- **Soundness of CT leaf-level non-equivocation**: whenever two trees `L₁`, `L₂` carry a valid
`SUBPROOF` consistency proof and open the same position `index < L₁.length` to differing leaves
`leaf₁ ≠ leaf₂`, `extractLeafEquivocationCollision` explicitly constructs an `H`-collision. -/
theorem extractLeafEquivocationCollision_spec {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {L₁ L₂ : List (List UInt8)} {index : ℕ} {leaf₁ leaf₂ : List UInt8}
    {consProof incProof₁ incProof₂ : List D}
    (hi₁ : index < L₁.length) (hne : leaf₁ ≠ leaf₂)
    (hcons : verifyConsistency H toBytes L₁.length L₂.length
      (mth H toBytes L₁) (mth H toBytes L₂) consProof = true)
    (hinc₁ : verifyInclusion H toBytes index L₁.length leaf₁ incProof₁ (mth H toBytes L₁) = true)
    (hinc₂ : verifyInclusion H toBytes index L₂.length leaf₂ incProof₂ (mth H toBytes L₂) = true) :
    ∃ u v, extractLeafEquivocationCollision H toBytes L₁ L₂ index leaf₁ leaf₂
        consProof incProof₁ incProof₂ = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  have hle : L₁.length ≤ L₂.length := by
    by_contra hlt
    simp [verifyConsistency_of_lt H toBytes (by omega : L₂.length < L₁.length)] at hcons
  have hi₂ : index < L₂.length := lt_of_lt_of_le hi₁ hle
  unfold extractLeafEquivocationCollision
  rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂]
  by_cases h1 : leaf₁ ≠ L₁[index]
  · rw [ite_eq_left h1]
    exact extractInclusionCollision_spec hpair hi₁ hinc₁ h1
  · rw [ite_eq_right h1]
    by_cases h2 : leaf₂ ≠ L₂[index]
    · rw [ite_eq_left h2]
      exact extractInclusionCollision_spec hpair hi₂ hinc₂ h2
    · rw [ite_eq_right h2]
      have hne_pre : L₁ ≠ L₂.take L₁.length := fun heq => by
        have hget : L₁.getD index [] = (L₂.take L₁.length).getD index [] :=
          congrArg (fun l => l.getD index []) heq
        rw [List.getD_eq_getElem _ _ hi₁,
          List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take] at hget
        exact hne ((not_not.mp h1).trans (hget.trans (not_not.mp h2).symm))
      exact extractConsistencyCollision_spec hpair hcons hne_pre

/-- Output of a CT leaf-level equivocation adversary: two snapshots `firstLeaves`, `secondLeaves`,
a target position `index`, two claimed distinct leaves `leaf₁`, `leaf₂`, a consistency proof, and
two inclusion proofs. -/
@[ext]
structure CTLeafEquivocationOutput (D : Type) where
  /-- Earlier log snapshot `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Later log snapshot `L₂`. -/
  secondLeaves : List (List UInt8)
  /-- Target leaf index (encoded in unary). -/
  index : ℕ
  /-- Claimed leaf at `index` in `L₁`. -/
  leaf₁ : List UInt8
  /-- Claimed distinct leaf at `index` in `L₂`. -/
  leaf₂ : List UInt8
  /-- Claimed RFC 9162 consistency proof between `L₁` and `L₂`. -/
  consProof : List D
  /-- Claimed inclusion proof for `leaf₁` in `L₁`. -/
  incProof₁ : List D
  /-- Claimed inclusion proof for `leaf₂` in `L₂`. -/
  incProof₂ : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `CTLeafEquivocationOutput D`. -/
enc_structure encCTLeafEquivocationOutput (D : Type) (encD : D ↪ List Bool) :
    CTLeafEquivocationOutput D where
  firstLeaves : (encList encUInt8List), secondLeaves : (encList encUInt8List),
  index : encUnary, leaf₁ : encUInt8List, leaf₂ : encUInt8List,
  consProof : (encList encD), incProof₁ : (encList encD), incProof₂ : (encList encD)

/-- A CT leaf-equivocation adversary receives `(n, d)` and outputs a
`CTLeafEquivocationOutput D`. -/
abbrev CTLeafEquivocator (Param D : Type) :=
  ℕ → Param → ProbComp (CTLeafEquivocationOutput D)

/-- Winning condition for the CT leaf-level non-equivocation game: `index < firstLeaves.length`,
`leaf₁ ≠ leaf₂`, `verifyConsistency` accepts `(firstLeaves, secondLeaves, consProof)`, and
`verifyInclusion` accepts both `(index, leaf₁, incProof₁)` against `mth firstLeaves` and
`(index, leaf₂, incProof₂)` against `mth secondLeaves`. -/
@[expose] def isCTLeafEquivocation {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : CTLeafEquivocationOutput D) : Bool :=
  decide (out.index < out.firstLeaves.length ∧ out.leaf₁ ≠ out.leaf₂) &&
    verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
      (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.consProof &&
    verifyInclusion H toBytes out.index out.firstLeaves.length out.leaf₁ out.incProof₁
      (mth H toBytes out.firstLeaves) &&
    verifyInclusion H toBytes out.index out.secondLeaves.length out.leaf₂ out.incProof₂
      (mth H toBytes out.secondLeaves)

/-- Propositional characterization of `isCTLeafEquivocation`. -/
@[simp, scoped grind =]
theorem isCTLeafEquivocation_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : CTLeafEquivocationOutput D} :
    isCTLeafEquivocation H toBytes out = true ↔
      out.index < out.firstLeaves.length ∧ out.leaf₁ ≠ out.leaf₂ ∧
      verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
        (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.consProof = true ∧
      verifyInclusion H toBytes out.index out.firstLeaves.length out.leaf₁ out.incProof₁
        (mth H toBytes out.firstLeaves) = true ∧
      verifyInclusion H toBytes out.index out.secondLeaves.length out.leaf₂ out.incProof₂
        (mth H toBytes out.secondLeaves) = true := by
  simp only [isCTLeafEquivocation, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **CT leaf-level non-equivocation game**: draw `d ← setup n`, run `adversary n d`, and accept
when its output satisfies `isCTLeafEquivocation` under `byteHash H d`. -/
@[expose] noncomputable def ctLeafEquivocationGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : CTLeafEquivocator Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isCTLeafEquivocation (byteHash H d) toBytes out

/-- Asymptotic leaf-level non-equivocation of RFC 9162 CT v2 logs: every uniform strict PPT
`CTLeafEquivocator` wins `ctLeafEquivocationGame` with negligible probability. -/
abbrev CTLeafEquivocationFree {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (ctLeafEquivocationGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encCTLeafEquivocationOutput D encD)
        (fun p => adversary p.1 p.2))

/-- Explicit collision-finding reduction from a `CTLeafEquivocator`: run `adversary n d` and invoke
`extractLeafEquivocationCollision`. -/
def ctLeafEquivocatorToCollisionFinder {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : CTLeafEquivocator Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractLeafEquivocationCollision (byteHash H d) toBytes
      out.firstLeaves out.secondLeaves out.index out.leaf₁ out.leaf₂
      out.consProof out.incProof₁ out.incProof₂)

/-- **Zero-loss CT leaf-level non-equivocation reduction**: for every security parameter `n` and
adversary, the leaf-equivocation probability is at most the `collisionGameFor` probability of
`ctLeafEquivocatorToCollisionFinder`. -/
theorem succProbability_ctLeafEquivocationGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : CTLeafEquivocator Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (ctLeafEquivocationGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (ctLeafEquivocatorToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [ctLeafEquivocationGame, collisionGameFor, Game.withSetup, collisionExperiment,
    ctLeafEquivocatorToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isCTLeafEquivocation (byteHash H d) toBytes out
  · simp
  · obtain ⟨hi, hne, hcons, hinc₁, hinc₂⟩ := isCTLeafEquivocation_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractLeafEquivocationCollision_spec (hpair d) hi hne hcons hinc₁ hinc₂)
    simp [hcol]

/-- **PPT efficiency witness for `ctLeafEquivocatorToCollisionFinder`**: uniform strict PPT whenever
`H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and `adversary` is
uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_ctLeafEquivocatorToCollisionFinder {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : CTLeafEquivocator Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encCTLeafEquivocationOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ctLeafEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) := by
  refine hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (g := fun p : (ℕ × Param) × CTLeafEquivocationOutput D =>
      extractLeafEquivocationCollision (byteHash H p.1.2) toBytes
        p.2.firstLeaves p.2.secondLeaves p.2.index p.2.leaf₁ p.2.leaf₂
        p.2.consProof p.2.incProof₁ p.2.incProof₂) ?_)
  let encP := encProd (encProd encUnary encParam) (encCTLeafEquivocationOutput D encD)
  have hinc := fun {L : ((ℕ × Param) × CTLeafEquivocationOutput D) → List (List UInt8)}
      {lf : ((ℕ × Param) × CTLeafEquivocationOutput D) → List UInt8}
      {pr : ((ℕ × Param) × CTLeafEquivocationOutput D) → List D}
      (hL : ComputableInPolyTime L encP (encList encUInt8List))
      (hlf : ComputableInPolyTime lf encP encUInt8List)
      (hpr : ComputableInPolyTime pr encP (encList encD)) =>
    computableInPolyTime_extractInclusionCollision (encIn := encP) hH hDlen htoBytes
      (d := fun p => p.1.2) (leaves := L) (index := fun p => p.2.index)
      (forgedLeaf := lf) (proof := pr) (by realize_ppt) hL (by realize_ppt) hlf hpr
  have _ := hinc (L := fun p => p.2.firstLeaves) (lf := fun p => p.2.leaf₁)
    (pr := fun p => p.2.incProof₁) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ := hinc (L := fun p => p.2.secondLeaves) (lf := fun p => p.2.leaf₂)
    (pr := fun p => p.2.incProof₂) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ := computableInPolyTime_extractConsistencyCollision (encIn := encP) hH hDlen htoBytes
    (d := fun p => p.1.2) (L₁ := fun p => p.2.firstLeaves) (L₂ := fun p => p.2.secondLeaves)
    (proof := fun p => p.2.consProof) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt)
  realize_ppt [extractLeafEquivocationCollision]

/-- **Asymptotic CT leaf-level non-equivocation from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain eventually containing all byte-aligned inputs,
`H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (byteHash H d) toBytes` holds for all `d`, then RFC 9162 logs are
asymptotically leaf-equivocation-free (`CTLeafEquivocationFree`). -/
theorem ctLeafEquivocationFree_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    CTLeafEquivocationFree encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (ctLeafEquivocatorToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_ctLeafEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_ctLeafEquivocationGame_le_collisionGameFor setup H toBytes valid hpair
        adversary n hn

end Cslib.Crypto.Protocols.Transparency
