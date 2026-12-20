/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.Protocol
public import CslibFrontier.Crypto.Protocols.Labrador.RecursiveBase
public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Probability
import CslibFrontier.Foundations.Algebra.UnitDiffVanishing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Final Rejection-Masked Opening Layer for Recursive LaBRADOR

Original two-round rejection-masked Σ-layer replacing the send-in-the-clear last level of
[BeullensSeiler2023] (locator not verified) over any `spec : SplittingRingSpec`, parameterized by
an arbitrary `RejectionMaskSpec` (`εRej : ℝ≥0` hook; `εRej = 0` for `uniformBoxMaskSpec`):

* Round 1: prover commits `t_i = A *ᵥ s_i` (unblinded); verifier sends
  `Ω : JLSeed mJl (r * (n * 64))` (`k = 1`).
* Round 2: prover samples mask `y ← mask.maskDist`, sends `(p, w, e0, e1, e'0, e'1, e'2, j0, j1)`,
  verifier sends `c : LabChallenge` (`k = 3`), prover outputs `z? ← mask.respond y (c • s)`.

**Honest non-ZK scope note**: this original layer is a **non-ZK** Argument of Knowledge termination
with a final-response rejection-masking hook. The messages `t, p, e0, e1, e'0, e'1, e'2, j0, j1`
are sent unmasked and leak witness information; `finalMasked_resp_closeTo` covers **only** the
final response marginal `Prod.snd = z?`, and `finalMasked_opening_closeTo` covers **only** the
erased-abort linear opening `(w, z?)` given `t` (where `w` is sent before `c`, so aborted runs
still reveal `w`, modeling restart / Fiat–Shamir-with-aborts), NOT full-transcript
`AllMsgs × Resp` HVZK.

Proves:
1. `finalMasked_acceptProb_ge`: multiplicative Markov-JL × rejection-sampling completeness.
2. `finalMaskedExtract_sound` & `finalMaskedProbExtract_*`: `[1, 3]`-tree special-soundness
   extraction (composing with `treeExtractWith`) yielding a valid `PrincipalRelationWit` at bound
   `βExt`, an explicit `IsEll2MSISSolution` on `A` (`472 * respL2Bound`), or a `t`-bound
   `FinalMaskedBreak.jlFail` (with `final_jlFail_omega_binding`), with `ℝ≥0∞` expected cost `≤ 3`.
3. `finalMasked_resp_closeTo` and `finalMasked_opening_closeTo`: response-marginal and
   erased-abort `(w, z?)`-opening simulation at distance `mask.εRej` (`0` for `uniformBoxMaskSpec`).

## Main definitions

* `FinalMaskIdx`, `FinalMaskedResp`, `FinalMaskedParams`, `FinalMaskedParams.respL2Bound`,
  `FinalMaskedParams.msisBound`, `jlSurvivalProb`, `FinalMaskedParams.survivalProb`,
  `FinalMaskedCRS`, `FinalMaskedMsg2`, `finalLift`, `finalMaskedShift`, `finalHonestT`,
  `finalHonestMsg2`, `finalMaskedCheckProp`, `finalMaskedVerify`, `finalMaskedRounds`,
  `finalMaskedCheck`, `finalMaskedProto`, `finalMaskedProver`, `FinalMaskedBreak`,
  `FinalMaskedBreak.Valid`, `finalMaskedExtract`, `finalMaskedSimOpening`,
  `finalMaskedProbExtract`.

## Main results

* `jlSurvivalProb_nonneg`, `jlSurvivalProb_pos`, `finalMaskedShift_abs_le`,
  `jlRound_acceptProb_ge`, `finalMasked_acceptProb_ge`, `final_jlFail_omega_binding`,
  `finalMaskedExtract_sound`, `finalMasked_resp_closeTo`, `finalMasked_opening_closeTo`,
  `finalMaskedProbExtract_sound`, `finalMaskedProbExtract_cost_le`,
  `finalMaskedProbExtract_prob_ge`, `finalMaskedProbExtract_expCostE_le`,
  `finalMaskedProbExtract_expCost_le`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [T. Attema, S. Fehr, and M. Klooß, *Fiat–Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], TCC 2022 (locator not verified).
* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009], ASIACRYPT 2009 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.TreeSpecialSound Cslib.Probability.ModularJL Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Matrix

/-! ## 1. Parameters, CRS, Messages, Verifier, and Protocol -/

/-- Index type for the flattened final-layer masking vector `y : Fin r × (Fin n × Fin 64) → ℤ`. -/
abbrev FinalMaskIdx (r n : ℕ) : Type := Fin r × (Fin n × Fin 64)

/-- Response type of the final masked-response layer (`none` denotes a rejection-sampling abort). -/
abbrev FinalMaskedResp (r n : ℕ) : Type := Option (FinalMaskIdx r n → ℤ)

/-- Parameters for the final masked-response layer on an `(r, n)` principal relation. -/
structure FinalMaskedParams (r n : ℕ) where
  /-- Ajtai commitment rank `κ` for the final-layer matrix `A`. -/
  κ : ℕ
  /-- Number of modular JL projection rows. -/
  mJl : ℕ
  /-- Squared integer JL projection norm threshold `B_p²`. -/
  bpSq : ℕ
  /-- Honest input witness `ℓ₂` bound. -/
  βHon : ℕ
  /-- Extracted (JL-slack) witness `ℓ₂` bound. -/
  βExt : ℕ
  /-- Parameterized rejection-sampling mask specification (with `εRej : ℝ≥0` hook). -/
  mask : RejectionMaskSpec (FinalMaskIdx r n)
  /-- Positive JL threshold (for Markov upper-tail completeness). -/
  hbp : 0 < bpSq
  /-- Secret shift `c • s` fits inside `mask.shiftBound` (`‖c‖₁ = 59`). -/
  hShift : 59 * βHon ≤ mask.shiftBound

/-- Ceiling-square-root per-vector `ℓ₂` upper bound `(Nat.sqrt (n * 64 - 1) + 1) * respBound`
implied by `|z| ≤ mask.respBound`. -/
@[expose] def FinalMaskedParams.respL2Bound {r n : ℕ} (fin : FinalMaskedParams r n) : ℕ :=
  (Nat.sqrt (n * 64 - 1) + 1) * fin.mask.respBound

/-- Explicit `ℓ₂` MSIS bound on the final-layer matrix `A` from `[1, 3]`-tree special soundness. -/
@[expose] def FinalMaskedParams.msisBound {r n : ℕ} (fin : FinalMaskedParams r n) : ℕ :=
  472 * fin.respL2Bound

/-- Single-level JL Markov survival factor `max 0 (1 - (mJl / 2) * βHon² / bpSq)`. -/
@[expose] noncomputable def jlSurvivalProb (mJl βHon bpSq : ℕ) : ℝ :=
  max 0 (1 - ((mJl : ℝ) / 2) * (βHon : ℝ) ^ 2 / (bpSq : ℝ))

/-- Multiplicative honest acceptance lower bound of the final masked-response layer. -/
@[expose] noncomputable def FinalMaskedParams.survivalProb {r n : ℕ}
    (fin : FinalMaskedParams r n) : ℝ :=
  jlSurvivalProb fin.mJl fin.βHon fin.bpSq * max 0 (1 - fin.mask.εAbort)

/-- `jlSurvivalProb` is nonnegative. -/
theorem jlSurvivalProb_nonneg (mJl βHon bpSq : ℕ) : 0 ≤ jlSurvivalProb mJl βHon bpSq :=
  le_max_left _ _

/-- `jlSurvivalProb` is strictly positive whenever `mJl * βHon² < 2 * bpSq`. -/
theorem jlSurvivalProb_pos {mJl βHon bpSq : ℕ} (h : mJl * βHon ^ 2 < 2 * bpSq) :
    0 < jlSurvivalProb mJl βHon bpSq := by
  have hbp : (0 : ℝ) < (bpSq : ℝ) := Nat.cast_pos.mpr (by omega)
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [sub_pos, div_lt_one hbp]
  cast_linarith

/-- Common reference string for the final masked-response layer. -/
structure FinalMaskedCRS (spec : SplittingRingSpec) {r n : ℕ} (fin : FinalMaskedParams r n) where
  /-- Final-layer Ajtai commitment matrix `A ∈ R_Q^{κ × n}`. -/
  matA : Matrix (Fin fin.κ) (Fin n) spec.Ring

/-- Second-round prover message of the final masked-response layer. -/
structure FinalMaskedMsg2 (spec : SplittingRingSpec) (r L K κ mJl : ℕ) where
  /-- Centered modular JL projection `p = Π · s mod Q`. -/
  p : Fin mJl → ℤ
  /-- Mask commitments `w_i = A *ᵥ y_i`. -/
  w : Fin r → Fin κ → spec.Ring
  /-- Degree-0 masking terms for the `L` full-ring constraints. -/
  e0 : Fin L → spec.Ring
  /-- Degree-1 masking terms for the `L` full-ring constraints. -/
  e1 : Fin L → spec.Ring
  /-- Degree-0 masking terms for the `K` constant-coefficient constraints. -/
  e'0 : Fin K → spec.Ring
  /-- Degree-1 masking terms for the `K` constant-coefficient constraints. -/
  e'1 : Fin K → spec.Ring
  /-- Degree-2 full-ring values for the `K` constant-coefficient constraints. -/
  e'2 : Fin K → spec.Ring
  /-- Degree-0 masking terms for the `mJl` JL linear forms. -/
  j0 : Fin mJl → spec.Ring
  /-- Degree-1 full-ring values for the `mJl` JL linear forms. -/
  j1 : Fin mJl → spec.Ring

/-- Curry a flat final-layer integer vector into `r` ring vectors `Fin n → spec.Ring`. -/
@[expose] def finalLift (spec : SplittingRingSpec) {r n : ℕ}
    (v : FinalMaskIdx r n → ℤ) : Fin r → Fin n → spec.Ring :=
  fun i => liftIntVec spec fun p => v (i, p)

/-- Secret shift `v = c • s` for final-layer rejection sampling. -/
@[expose] def finalMaskedShift {r n : ℕ} (c : LabChallenge)
    (sInt : Fin r → Fin n × Fin 64 → ℤ) : FinalMaskIdx r n → ℤ :=
  fun ip => ringMulVec c.val (sInt ip.1) ip.2

/-- Honest first-round commitment `t_i = A *ᵥ s_i` of the final masked-response layer. -/
@[expose] def finalHonestT {spec : SplittingRingSpec} {r n : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (wit : PrincipalRelationWit r n) : Fin r → Fin fin.κ → spec.Ring :=
  fun i => crs.matA *ᵥ wit.toRing spec i

/-- Honest second-round message of the final masked-response layer for mask `y` and JL seed `Ω`. -/
@[expose] def finalHonestMsg2 {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (wit : PrincipalRelationWit r n)
    (Ω : JLSeed fin.mJl (r * (n * 64))) (y : FinalMaskIdx r n → ℤ) :
    FinalMaskedMsg2 spec r L K fin.κ fin.mJl :=
  let sR := wit.toRing spec
  let yR := finalLift spec y
  { p := jlProject spec Ω wit.sInt
    w := fun i => crs.matA *ᵥ yR i
    e0 := fun f => evalQuad (stmt.a f) yR yR
    e1 := fun f => evalQuad (stmt.a f) yR sR + evalQuad (stmt.a f) sR yR + evalLin (stmt.φ f) yR
    e'0 := fun k => evalQuad (stmt.a' k) yR yR
    e'1 := fun k =>
      evalQuad (stmt.a' k) yR sR + evalQuad (stmt.a' k) sR yR + evalLin (stmt.φ' k) yR
    e'2 := fun k => evalConstraint (stmt.a' k) (stmt.φ' k) sR
    j0 := fun row => evalLin (jlRowPhi spec Ω row) yR
    j1 := fun row => evalLin (jlRowPhi spec Ω row) sR }

/-- Propositional verification predicate on a non-aborting final-layer transcript. -/
@[expose] def finalMaskedCheckProp {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64))) (m2 : FinalMaskedMsg2 spec r L K fin.κ fin.mJl)
    (c : LabChallenge) (z : FinalMaskIdx r n → ℤ) : Prop :=
  let zR := finalLift spec z
  let cR := c.toRing spec
  jlCheckOk spec fin.bpSq m2.p ∧
  (∀ ip, |z ip| ≤ (fin.mask.respBound : ℤ)) ∧
  (∀ i : Fin r, crs.matA *ᵥ zR i = m2.w i + cR • t i) ∧
  (∀ f : Fin L, evalQuad (stmt.a f) zR zR + cR * evalLin (stmt.φ f) zR =
    m2.e0 f + cR * m2.e1 f + cR ^ 2 * stmt.b f) ∧
  (∀ k : Fin K, (m2.e'2 k).coeffs 0 = stmt.b' k ∧
    evalQuad (stmt.a' k) zR zR + cR * evalLin (stmt.φ' k) zR =
      m2.e'0 k + cR * m2.e'1 k + cR ^ 2 * m2.e'2 k) ∧
  (∀ row : Fin fin.mJl, (m2.j1 row).coeffs 0 = (m2.p row : ZMod spec.modulus) ∧
    evalLin (jlRowPhi spec Ω row) zR = m2.j0 row + cR * m2.j1 row)

/-- Boolean verifier for the final masked-response layer (rejects `none` aborts). -/
@[expose] noncomputable def finalMaskedVerify {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64))) (m2 : FinalMaskedMsg2 spec r L K fin.κ fin.mJl)
    (c : LabChallenge) : FinalMaskedResp r n → Bool
  | none => false
  | some z => @decide (finalMaskedCheckProp crs stmt t Ω m2 c z) (Classical.propDecidable _)

/-- Two-round specification list for the final masked-response layer. -/
noncomputable abbrev finalMaskedRounds (spec : SplittingRingSpec) {r n : ℕ} (L K : ℕ)
    (fin : FinalMaskedParams r n) : List RoundSpec :=
  [⟨Fin r → Fin fin.κ → spec.Ring, JLSeed fin.mJl (r * (n * 64))⟩,
   ⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩]

/-- Full-transcript Boolean verifier for `finalMaskedRounds spec L K fin`. -/
@[expose] noncomputable def finalMaskedCheck {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) :
    AllMsgs (finalMaskedRounds spec L K fin) → AllChals (finalMaskedRounds spec L K fin) →
      FinalMaskedResp r n → Bool :=
  fun (t, m2, _) (Ω, c, _) resp => finalMaskedVerify crs stmt t Ω m2 c resp

/-- `MultiRoundProtocol` record for the final masked-response layer. -/
@[expose] noncomputable def finalMaskedProto {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin) :
    MultiRoundProtocol (PrincipalRelationStmt spec r n L K) where
  rounds := finalMaskedRounds spec L K fin
  Resp := FinalMaskedResp r n
  verify := finalMaskedCheck crs

/-- Honest 2-round `InteractiveProver` for the final masked-response layer. -/
@[expose] noncomputable def finalMaskedProver {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (wit : PrincipalRelationWit r n) :
    InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) :=
  .step PUnit (PMF.pure (finalHonestT crs wit, PUnit.unit)) fun _ Ω =>
    .step (FinalMaskIdx r n → ℤ)
      (fin.mask.maskDist.map fun y => (finalHonestMsg2 crs stmt wit Ω y, y))
      fun y c => .done (fin.mask.respond y (finalMaskedShift c wit.sInt))

/-! ## 2. Bilinear Expansion Lemmas and Final-Layer Completeness -/

private theorem evalLin_add_smul {R : Type*} [CommRing R] {r n : ℕ}
    (φ y s : Fin r → Fin n → R) (x : R) :
    evalLin φ (fun i => y i + x • s i) = evalLin φ y + x * evalLin φ s := by
  simp only [evalLin, dotProduct_add, dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

private theorem evalConstraint_add_smul {R : Type*} [CommRing R] {r n : ℕ}
    (a : Fin r → Fin r → R) (φ y s : Fin r → Fin n → R) (x : R) :
    evalQuad a (fun i => y i + x • s i) (fun i => y i + x • s i) +
        x * evalLin φ (fun i => y i + x • s i) =
      evalQuad a y y + x * (evalQuad a y s + evalQuad a s y + evalLin φ y) +
        x ^ 2 * evalConstraint a φ s := by
  have hQ : evalQuad a (fun i => y i + x • s i) (fun i => y i + x • s i) =
      evalQuad a y y + x * (evalQuad a y s + evalQuad a s y) + x ^ 2 * evalQuad a s s := by
    simp only [evalQuad, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hQ, evalLin_add_smul, evalConstraint]
  ring

private theorem finalLift_add_shift (spec : SplittingRingSpec) {r n : ℕ}
    (y : FinalMaskIdx r n → ℤ) (c : LabChallenge) (sInt : Fin r → Fin n × Fin 64 → ℤ) :
    finalLift spec (y + finalMaskedShift c sInt) =
      fun i => finalLift spec y i + c.toRing spec • liftIntVec spec (sInt i) := by
  funext i
  change liftIntVec spec ((fun p => y (i, p)) + ringMulVec c.val (sInt i)) = _
  rw [liftIntVec_add, liftIntVec_ringMulVec]
  rfl

/-- Honest shift `finalMaskedShift c wit.sInt` satisfies `‖v‖_∞ ≤ fin.mask.shiftBound`. -/
theorem finalMaskedShift_abs_le {r n : ℕ} (fin : FinalMaskedParams r n) (c : LabChallenge)
    {wit : PrincipalRelationWit r n} (hβ : wit.totalEll2Sq ≤ (fin.βHon : ℤ) ^ 2)
    (ip : FinalMaskIdx r n) :
    |finalMaskedShift c wit.sInt ip| ≤ (fin.mask.shiftBound : ℤ) := by
  have hi : polyVecEll2Sq (wit.sInt ip.1) ≤ (fin.βHon : ℤ) ^ 2 :=
    (Finset.single_le_sum (fun j _ => polyVecEll2Sq_nonneg (wit.sInt j))
      (Finset.mem_univ ip.1)).trans hβ
  have hmul : polyVecEll2Sq (ringMulVec c.val (wit.sInt ip.1)) ≤ ((59 * fin.βHon : ℕ) : ℤ) ^ 2 := by
    have h1 := ringMulVec_ell2Sq_le c.val (wit.sInt ip.1)
    rw [(challengeC193114_norms c.property).1] at h1
    calc polyVecEll2Sq (ringMulVec c.val (wit.sInt ip.1))
        ≤ (59 : ℤ) ^ 2 * polyVecEll2Sq (wit.sInt ip.1) := h1
      _ ≤ (59 : ℤ) ^ 2 * (fin.βHon : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = ((59 * fin.βHon : ℕ) : ℤ) ^ 2 := by push_cast; ring
  exact (abs_le_of_polyVecEll2Sq_le hmul ip.2).trans (by exact_mod_cast fin.hShift)

private theorem finalMasked_honest_check {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    {stmt : PrincipalRelationStmt spec r n L K} {wit : PrincipalRelationWit r n}
    (hrel : principalRelation spec stmt wit) (Ω : JLSeed fin.mJl (r * (n * 64)))
    (hjl : (∑ row : Fin fin.mJl, (jlProject spec Ω wit.sInt row) ^ 2) ≤ (fin.bpSq : ℤ))
    (y z : FinalMaskIdx r n → ℤ) (c : LabChallenge)
    (hz : z = y + finalMaskedShift c wit.sInt)
    (hbd : ∀ ip, |z ip| ≤ (fin.mask.respBound : ℤ)) :
    finalMaskedCheckProp crs stmt (finalHonestT crs wit) Ω
      (finalHonestMsg2 crs stmt wit Ω y) c z := by
  rcases hrel with ⟨hfull, hct, _, _⟩
  have hzR : finalLift spec z =
      fun i => finalLift spec y i + c.toRing spec • wit.toRing spec i := by
    rw [hz]
    exact finalLift_add_shift spec y c wit.sInt
  dsimp only [finalMaskedCheckProp, finalHonestMsg2, finalHonestT]
  rw [hzR]
  refine ⟨⟨hjl, jlProject_centered spec Ω wit.sInt⟩, hbd, fun i => ?_, fun f => ?_,
    fun k => ⟨hct k, ?_⟩, fun row => ⟨?_, ?_⟩⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  · rw [evalConstraint_add_smul, hfull f]
  · exact evalConstraint_add_smul _ _ _ _ _
  · exact (constCoeff_jlRowPhi_eq spec Ω row wit.sInt).trans (ZMod.coe_valMinAbs _).symm
  · exact evalLin_add_smul _ _ _ _

/-- Reusable JL-round Markov lower bound: if a continuation accepts with probability `≥ q`
whenever `∑ (jlProject Ω sInt row)² ≤ bpSq`, the uniform-`Ω` round accepts with probability
`≥ jlSurvivalProb mJl βHon bpSq * q`. -/
theorem jlRound_acceptProb_ge (spec : SplittingRingSpec) {r n mJl bpSq βHon : ℕ}
    (hbp : 0 < bpSq) {sInt : Fin r → Fin n × Fin 64 → ℤ}
    (hs : (∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (βHon : ℤ) ^ 2)
    {f : JLSeed mJl (r * (n * 64)) → ℝ} {q : ℝ} (hf0 : ∀ Ω, 0 ≤ f Ω)
    (hfq : ∀ Ω, (∑ row : Fin mJl, (jlProject spec Ω sInt row) ^ 2) ≤ (bpSq : ℤ) → q ≤ f Ω) :
    jlSurvivalProb mJl βHon bpSq * q ≤
      (∑ Ω : JLSeed mJl (r * (n * 64)), f Ω) /
        (Fintype.card (JLSeed mJl (r * (n * 64))) : ℝ) := by
  classical
  have hC : (0 : ℝ) < Fintype.card (JLSeed mJl (r * (n * 64))) :=
    Nat.cast_pos.mpr Fintype.card_pos
  by_cases hq : 0 ≤ q
  · have hpass := honest_jlCheckOk_prob_ge spec (mJl := mJl) hbp sInt hs
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hpass
    have hpass0 : 0 ≤ ((Finset.univ.filter fun Ω : JLSeed mJl (r * (n * 64)) =>
        Ω ∈ {Ω | jlCheckOk spec bpSq (jlProject spec Ω sInt)}).card : ℝ) /
        (Fintype.card (JLSeed mJl (r * (n * 64))) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hC.le
    have hcard : ((Finset.univ.filter fun Ω : JLSeed mJl (r * (n * 64)) =>
        Ω ∈ {Ω | jlCheckOk spec bpSq (jlProject spec Ω sInt)}).card : ℝ) =
        ∑ Ω : JLSeed mJl (r * (n * 64)),
          if (∑ row : Fin mJl, (jlProject spec Ω sInt row) ^ 2) ≤ (bpSq : ℤ)
            then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun Ω _ => by
        simp only [Set.mem_ofPred_eq]
        by_cases h : (∑ row : Fin mJl, (jlProject spec Ω sInt row) ^ 2) ≤ (bpSq : ℤ)
        · have hok : jlCheckOk spec bpSq (jlProject spec Ω sInt) :=
            ⟨h, jlProject_centered spec Ω sInt⟩
          simp only [hok, h, ↓reduceIte, Nat.cast_one]
        · have hnok : ¬ jlCheckOk spec bpSq (jlProject spec Ω sInt) := fun hok => h hok.1
          simp only [hnok, h, ↓reduceIte, Nat.cast_zero]
    have hsurv : jlSurvivalProb mJl βHon bpSq ≤ _ := max_le hpass0 hpass
    rw [hcard] at hsurv
    calc jlSurvivalProb mJl βHon bpSq * q
        ≤ _ * q := mul_le_mul_of_nonneg_right hsurv hq
      _ = (∑ Ω : JLSeed mJl (r * (n * 64)),
            (if (∑ row : Fin mJl, (jlProject spec Ω sInt row) ^ 2) ≤ (bpSq : ℤ)
              then (1 : ℝ) else 0) * q) /
            (Fintype.card (JLSeed mJl (r * (n * 64))) : ℝ) := by
          rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun Ω _ => by
          split_ifs with h
          · rw [one_mul]; exact hfq Ω h
          · rw [zero_mul]; exact hf0 Ω) hC.le
  · exact (mul_nonpos_of_nonneg_of_nonpos (jlSurvivalProb_nonneg _ _ _) (le_of_not_ge hq)).trans
      (div_nonneg (Finset.sum_nonneg fun Ω _ => hf0 Ω) hC.le)

/-- **Final-layer completeness**: `finalMaskedProver` accepts under `(finalMaskedProto crs).verify`
with probability at least `fin.survivalProb`. -/
theorem finalMasked_acceptProb_ge {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    {stmt : PrincipalRelationStmt spec r n L K} {wit : PrincipalRelationWit r n}
    (hrel : principalRelation spec stmt wit) (hβ : stmt.β ≤ fin.βHon) :
    fin.survivalProb ≤
      (finalMaskedProver crs stmt wit).acceptProb ((finalMaskedProto crs).verify stmt) := by
  have hwβ : wit.totalEll2Sq ≤ (fin.βHon : ℤ) ^ 2 := by
    rcases hrel with ⟨_, _, hnb, _⟩
    exact hnb.trans (by exact_mod_cast Nat.pow_le_pow_left hβ 2)
  dsimp only [finalMaskedProver, FinalMaskedParams.survivalProb, finalMaskedProto]
  rw [InteractiveProver.acceptProb_step_pure]
  refine jlRound_acceptProb_ge spec fin.hbp hwβ
    (fun _ => InteractiveProver.acceptProb_nonneg _ _) fun Ω hjl => ?_
  refine InteractiveProver.le_acceptProb_mask_round
    (finalHonestMsg2 crs stmt wit Ω)
    (fun y c z hz => ?_) (fun c => fin.mask.abort_le _ (finalMaskedShift_abs_le fin c hwβ))
  obtain ⟨hzeq, hzbd⟩ := fin.mask.respond_spec y (finalMaskedShift c wit.sInt) z hz
  dsimp only [finalMaskedProto, finalMaskedCheck, finalMaskedVerify]
  exact @decide_eq_true _ (Classical.propDecidable _)
    (finalMasked_honest_check crs hrel Ω hjl y z c hzeq hzbd)

/-! ## 3. Final-Layer `[1, 3]`-Tree Special-Soundness Extraction -/

/-- Break outcome of final-layer `[1, 3]`-tree extraction: MSIS on `A` or a `t`-bound JL lower-tail
failure retaining the commitment `t` and relaxed openings `sOps` (`final_jlFail_omega_binding`). -/
inductive FinalMaskedBreak (spec : SplittingRingSpec) {r n : ℕ} (fin : FinalMaskedParams r n) where
  /-- Short nonzero kernel vector for the final-layer matrix `A`. -/
  | msisA (u : Fin n → spec.Ring)
  /-- Centered witness bound to `t` via `sOps` exceeding `fin.βExt` yet passing JL under `Ω`. -/
  | jlFail (t : Fin r → Fin fin.κ → spec.Ring) (Ω : JLSeed fin.mJl (r * (n * 64)))
      (sOps : Fin r → RelaxedOpening spec n) (sInt : Fin r → Fin n × Fin 64 → ℤ)

/-- Validity predicate for `FinalMaskedBreak`. -/
@[expose] def FinalMaskedBreak.Valid {spec : SplittingRingSpec} {r n : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin) :
    FinalMaskedBreak spec fin → Prop
  | .msisA u => IsEll2MSISSolution spec fin.msisBound crs.matA u
  | .jlFail t Ω sOps sInt =>
      (∀ i : Fin r, (sOps i).Valid crs.matA (t i) 118 (2 * fin.respL2Bound)) ∧
      sInt = (fun i => centerLiftVec spec (sOps i).toVec) ∧
      IsJLFailure spec fin.bpSq fin.βExt Ω sInt

/-- **`Ω`-binding for `FinalMaskedBreak.jlFail`**: two valid final-layer `jlFail` witnesses under
the same first-round commitment `t` either share the exact same `sInt` or yield an
`IsEll2MSISSolution` on `crs.matA` of norm at most `fin.msisBound = 472 * fin.respL2Bound`. -/
theorem final_jlFail_omega_binding {spec : SplittingRingSpec} {r n : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    {t : Fin r → Fin fin.κ → spec.Ring} {Ω₁ Ω₂ : JLSeed fin.mJl (r * (n * 64))}
    {sOps₁ sOps₂ : Fin r → RelaxedOpening spec n}
    {sInt₁ sInt₂ : Fin r → Fin n × Fin 64 → ℤ}
    (h₁ : (FinalMaskedBreak.jlFail t Ω₁ sOps₁ sInt₁).Valid crs)
    (h₂ : (FinalMaskedBreak.jlFail t Ω₂ sOps₂ sInt₂).Valid crs) :
    sInt₁ = sInt₂ ∨
    ∃ u, IsEll2MSISSolution spec fin.msisBound crs.matA u := by
  rcases h₁ with ⟨hv₁, hs₁, _⟩
  rcases h₂ with ⟨hv₂, hs₂, _⟩
  by_cases heq : ∀ i : Fin r, (sOps₁ i).toVec = (sOps₂ i).toVec
  · exact Or.inl (by rw [hs₁, hs₂]; exact funext fun i => by rw [heq i])
  · obtain ⟨i, hi⟩ := not_forall.mp heq
    have hcol := relaxedOpening_collision_msis crs.matA (t i) (hv₁ i) (hv₂ i) hi
    exact Or.inr ⟨_, hcol.mono (by dsimp only [FinalMaskedParams.msisBound]; omega)⟩

private theorem polyVecEll2Sq_le_of_linf {n B : ℕ} {v : Fin n × Fin 64 → ℤ}
    (hv : ∀ p, |v p| ≤ (B : ℤ)) :
    polyVecEll2Sq v ≤ (((Nat.sqrt (n * 64 - 1) + 1) * B : ℕ) : ℤ) ^ 2 := by
  refine (polyVecEll2Sq_le_of_abs_le hv).trans ?_
  have hle : ((n * 64 : ℕ) : ℤ) ≤ ((Nat.sqrt (n * 64 - 1) + 1 : ℕ) : ℤ) ^ 2 := by
    have hlt : n * 64 - 1 < (Nat.sqrt (n * 64 - 1) + 1) ^ 2 := by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n * 64 - 1)
    exact_mod_cast (by omega : n * 64 ≤ (Nat.sqrt (n * 64 - 1) + 1) ^ 2)
  push_cast at hle ⊢
  nlinarith [sq_nonneg (B : ℤ)]

private theorem chal_toRing_sub_isUnit (spec : SplittingRingSpec)
    {chal : Fin 3 → LabChallenge} (hinj : Function.Injective chal) {a b : Fin 3} (hab : a ≠ b) :
    IsUnit ((chal a).toRing spec - (chal b).toRing spec) :=
  labChallenge_sub_isUnit spec fun e => hab (hinj e)

private theorem chal_sub_isUnit (spec : SplittingRingSpec)
    {chal : Fin 3 → LabChallenge} (hinj : Function.Injective chal) {a b : Fin 3} (hab : a ≠ b) :
    IsUnit (spec.ofIntPoly ((chal a).val - (chal b).val)) := by
  rw [spec.ofIntPoly_sub]
  exact chal_toRing_sub_isUnit spec hinj hab

private theorem mkMaskedDiffOp_valid {spec : SplittingRingSpec} {κ n B : ℕ}
    {A : Matrix (Fin κ) (Fin n) spec.Ring} {t w : Fin κ → spec.Ring}
    {c0 ca : LabChallenge} {z0 za : Fin n × Fin 64 → ℤ}
    (hd : IsUnit (spec.ofIntPoly (ca.val - c0.val)))
    (hb0 : ∀ p, |z0 p| ≤ (B : ℤ)) (hba : ∀ p, |za p| ≤ (B : ℤ))
    (hA0 : A *ᵥ liftIntVec spec z0 = w + c0.toRing spec • t)
    (hAa : A *ᵥ liftIntVec spec za = w + ca.toRing spec • t) :
    (RelaxedOpening.mk (ca.val - c0.val) (za - z0) hd).Valid
      A t 118 (2 * ((Nat.sqrt (n * 64 - 1) + 1) * B)) :=
  ⟨labChallenge_diff_l1_le ca c0,
   polyVecEll2Sq_sub_le (polyVecEll2Sq_le_of_linf hba) (polyVecEll2Sq_le_of_linf hb0),
   by
     rw [liftIntVec_sub, Matrix.mulVec_sub, hAa, hA0, add_sub_add_left_eq_sub, ← sub_smul,
       spec.ofIntPoly_sub]
     rfl⟩

private theorem final_affine_eq {spec : SplittingRingSpec} {n : ℕ}
    (chal : Fin 3 → LabChallenge) (z : Fin 3 → Fin n × Fin 64 → ℤ)
    (hdc1 : IsUnit (spec.ofIntPoly ((chal 1).val - (chal 0).val)))
    (heq : spec.ofIntPoly ((chal 1).val - (chal 0).val) • liftIntVec spec (z 2 - z 0) =
      spec.ofIntPoly ((chal 2).val - (chal 0).val) • liftIntVec spec (z 1 - z 0)) (a : Fin 3) :
    let opS : RelaxedOpening spec n := ⟨(chal 1).val - (chal 0).val, z 1 - z 0, hdc1⟩
    liftIntVec spec (z a) =
      (liftIntVec spec (z 0) - (chal 0).toRing spec • opS.toVec) +
      (chal a).toRing spec • opS.toVec := by
  intro opS
  have ha : spec.ofIntPoly ((chal 1).val - (chal 0).val) • liftIntVec spec (z a - z 0) =
      spec.ofIntPoly ((chal a).val - (chal 0).val) • liftIntVec spec (z 1 - z 0) := by
    fin_cases a
    · rw [liftIntVec_sub]
      simp
    · rfl
    · exact heq
  funext col
  apply hdc1.mul_left_cancel
  change (spec.ofIntPoly ((chal 1).val - (chal 0).val) • liftIntVec spec (z a)) col =
    (spec.ofIntPoly ((chal 1).val - (chal 0).val) •
      ((liftIntVec spec (z 0) - (chal 0).toRing spec • opS.toVec) +
        (chal a).toRing spec • opS.toVec)) col
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
  dsimp only [LabChallenge.toRing]
  rw [← spec.ofIntPoly_sub, smul_add, smul_comm (spec.ofIntPoly _), opS.denom_smul_toVec]
  dsimp only [opS]
  rw [← ha, liftIntVec_sub, smul_sub, add_sub_cancel]

private theorem quad_zero_of_chal3 {spec : SplittingRingSpec} {a0 a1 a2 : spec.Ring}
    {chal : Fin 3 → LabChallenge} (hinj : Function.Injective chal)
    (hz : ∀ k : Fin 3, a0 + a1 * (chal k).toRing spec + a2 * (chal k).toRing spec ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 :=
  quad_zero_of_three_unit_diff
    (chal_toRing_sub_isUnit spec hinj (by decide : (1 : Fin 3) ≠ 0))
    (chal_toRing_sub_isUnit spec hinj (by decide : (2 : Fin 3) ≠ 0))
    (chal_toRing_sub_isUnit spec hinj (by decide : (2 : Fin 3) ≠ 1))
    (hz 0) (hz 1) (hz 2)

private theorem final_quad_recover {spec : SplittingRingSpec} {r n : ℕ}
    {a : Fin r → Fin r → spec.Ring} {φ y s : Fin r → Fin n → spec.Ring}
    {e0 e1 e2 : spec.Ring} {chal : Fin 3 → LabChallenge} (hinj : Function.Injective chal)
    (hEq : ∀ k : Fin 3,
      evalQuad a (fun i => y i + (chal k).toRing spec • s i)
          (fun i => y i + (chal k).toRing spec • s i) +
        (chal k).toRing spec * evalLin φ (fun i => y i + (chal k).toRing spec • s i) =
      e0 + (chal k).toRing spec * e1 + (chal k).toRing spec ^ 2 * e2) :
    evalConstraint a φ s = e2 :=
  sub_eq_zero.mp (quad_zero_of_chal3
    (a0 := evalQuad a y y - e0)
    (a1 := (evalQuad a y s + evalQuad a s y + evalLin φ y) - e1)
    (a2 := evalConstraint a φ s - e2) hinj fun k => by
    have hk := hEq k
    rw [evalConstraint_add_smul, ← sub_eq_zero] at hk
    rw [← hk]
    ring).2.2

private theorem final_lin_recover {spec : SplittingRingSpec} {r n : ℕ}
    {φ y s : Fin r → Fin n → spec.Ring} {j0 j1 : spec.Ring}
    {chal : Fin 3 → LabChallenge} (hinj : Function.Injective chal)
    (hEq : ∀ k : Fin 3,
      evalLin φ (fun i => y i + (chal k).toRing spec • s i) =
        j0 + (chal k).toRing spec * j1) :
    evalLin φ s = j1 :=
  sub_eq_zero.mp (quad_zero_of_chal3
    (a0 := evalLin φ y - j0) (a1 := evalLin φ s - j1) (a2 := 0) hinj fun k => by
    have hk := hEq k
    rw [evalLin_add_smul, ← sub_eq_zero] at hk
    rw [zero_mul, add_zero, ← hk]
    ring).2.1

private def finalLeafZ {r n : ℕ} (t : TranscriptTree (FinalMaskedResp r n) [] [])
    (i : Fin r) (p : Fin n × Fin 64) : ℤ :=
  match t with | .leaf (some z) => z (i, p) | .leaf none => 0

private noncomputable def finalMaskedExtractCore {spec : SplittingRingSpec} {r n : ℕ}
    (fin : FinalMaskedParams r n) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64)))
    (chal : Fin 3 → LabChallenge) (inj : Function.Injective chal)
    (zOf : Fin 3 → Fin r → Fin n × Fin 64 → ℤ) :
    PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin :=
  let dc1 := (chal 1).val - (chal 0).val
  let dc2 := (chal 2).val - (chal 0).val
  have hdc1 : IsUnit (spec.ofIntPoly dc1) := chal_sub_isUnit spec inj (by decide : (1 : Fin 3) ≠ 0)
  if hcol : ∀ i : Fin r,
      spec.ofIntPoly dc1 • liftIntVec spec (zOf 2 i - zOf 0 i) =
      spec.ofIntPoly dc2 • liftIntVec spec (zOf 1 i - zOf 0 i) then
    let sOps : Fin r → RelaxedOpening spec n := fun i =>
      RelaxedOpening.mk dc1 (zOf 1 i - zOf 0 i) hdc1
    let sInt : Fin r → Fin n × Fin 64 → ℤ := fun i => centerLiftVec spec (sOps i).toVec
    if (∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (fin.βExt : ℤ) ^ 2 then .inl ⟨sInt⟩
    else .inr (.jlFail t Ω sOps sInt)
  else
    let i := Classical.choose (not_forall.mp hcol)
    have hdc2 : IsUnit (spec.ofIntPoly dc2) :=
      chal_sub_isUnit spec inj (by decide : (2 : Fin 3) ≠ 0)
    .inr (.msisA (liftIntVec spec (relaxedCollisionVec
      (RelaxedOpening.mk dc2 (zOf 2 i - zOf 0 i) hdc2)
      (RelaxedOpening.mk dc1 (zOf 1 i - zOf 0 i) hdc1))))

private noncomputable def finalMaskedExtractRound2 {spec : SplittingRingSpec} {r n L K : ℕ}
    (fin : FinalMaskedParams r n) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64))) :
    TranscriptTree (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3] →
      PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin
  | .node _ chal inj ch2 => finalMaskedExtractCore fin t Ω chal inj (fun a => finalLeafZ (ch2 a))

/-- `[1, 3]`-tree special-soundness extractor for the final masked-response layer. -/
noncomputable def finalMaskedExtract {spec : SplittingRingSpec} {r n L K : ℕ}
    (fin : FinalMaskedParams r n) :
    TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3] →
      PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin
  | .node t Ωs _ ch1 => finalMaskedExtractRound2 fin t (Ωs 0) (ch1 0)

private theorem finalMaskedExtractCore_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64))) (m2 : FinalMaskedMsg2 spec r L K fin.κ fin.mJl)
    (chal : Fin 3 → LabChallenge) (inj : Function.Injective chal)
    (zOf : Fin 3 → Fin r → Fin n × Fin 64 → ℤ)
    (hchk : ∀ a : Fin 3,
      finalMaskedCheckProp crs stmt t Ω m2 (chal a) (fun ip => zOf a ip.1 ip.2)) :
    match finalMaskedExtractCore fin t Ω chal inj zOf with
    | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
    | .inr brk => brk.Valid crs := by
  have hdc1 := chal_sub_isUnit spec inj (by decide : (1 : Fin 3) ≠ 0)
  have hV (a : Fin 3) (ha : IsUnit (spec.ofIntPoly ((chal a).val - (chal 0).val))) (i : Fin r) :
      (RelaxedOpening.mk ((chal a).val - (chal 0).val) (zOf a i - zOf 0 i) ha).Valid
        crs.matA (t i) 118 (2 * fin.respL2Bound) :=
    mkMaskedDiffOp_valid ha (fun p => (hchk 0).2.1 (i, p))
      (fun p => (hchk a).2.1 (i, p)) ((hchk 0).2.2.1 i) ((hchk a).2.2.1 i)
  dsimp only [finalMaskedExtractCore]
  by_cases hcol : ∀ i : Fin r,
      spec.ofIntPoly ((chal 1).val - (chal 0).val) • liftIntVec spec (zOf 2 i - zOf 0 i) =
      spec.ofIntPoly ((chal 2).val - (chal 0).val) • liftIntVec spec (zOf 1 i - zOf 0 i)
  · rw [dite_eq_left hcol]
    let sOps : Fin r → RelaxedOpening spec n := fun i =>
      RelaxedOpening.mk ((chal 1).val - (chal 0).val) (zOf 1 i - zOf 0 i) hdc1
    have hza (a : Fin 3) : finalLift spec (fun ip => zOf a ip.1 ip.2) =
        fun i => (liftIntVec spec (zOf 0 i) - (chal 0).toRing spec • (sOps i).toVec) +
          (chal a).toRing spec • (sOps i).toVec :=
      funext fun i => final_affine_eq chal (fun b => zOf b i) hdc1 (hcol i) a
    have hd := centerLift_principalRelation_or_isJLFailure (s := fun i => (sOps i).toVec)
      fin.βExt (hchk 0).1
      (fun f => final_quad_recover inj fun a => by simpa only [hza a] using (hchk a).2.2.2.1 f)
      (fun k => by
        rw [final_quad_recover (e0 := m2.e'0 k) (e1 := m2.e'1 k) (e2 := m2.e'2 k) inj fun a => by
          simpa only [hza a] using ((hchk a).2.2.2.2.1 k).2]
        exact ((hchk 0).2.2.2.2.1 k).1)
      (fun row => by
        rw [final_lin_recover (φ := jlRowPhi spec Ω row) (j0 := m2.j0 row) (j1 := m2.j1 row)
          inj fun a => by simpa only [hza a] using ((hchk a).2.2.2.2.2 row).2]
        exact ((hchk 0).2.2.2.2.2 row).1)
    split_ifs with hnorm
    · exact hd.1 hnorm
    · exact ⟨fun i => hV 1 hdc1 i, rfl, hd.2 hnorm⟩
  · rw [dite_eq_right hcol]
    set i := Classical.choose (not_forall.mp hcol)
    have hi := Classical.choose_spec (not_forall.mp hcol)
    have hdc2 := chal_sub_isUnit spec inj (by decide : (2 : Fin 3) ≠ 0)
    let op1 : RelaxedOpening spec n := ⟨(chal 1).val - (chal 0).val, zOf 1 i - zOf 0 i, hdc1⟩
    let op2 : RelaxedOpening spec n := ⟨(chal 2).val - (chal 0).val, zOf 2 i - zOf 0 i, hdc2⟩
    exact (relaxedOpening_collision_msis crs.matA (t i) (hV 2 hdc2 i) (hV 1 hdc1 i)
      (fun he => hi ((RelaxedOpening.toVec_eq_iff op2 op1).mp he))).mono
      (by dsimp only [FinalMaskedParams.msisBound]; omega)

/-- **Soundness of `finalMaskedExtract`**: every accepting `[1, 3]` tree for `finalMaskedProto crs`
yields either a valid `PrincipalRelationWit` at bound `fin.βExt`, an MSIS break on `crs.matA`, or a
JL failure. -/
theorem finalMaskedExtract_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (tr : TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3])
    (hAcc : tr.AllAccept ((finalMaskedProto crs).verify stmt)) :
    match finalMaskedExtract fin tr with
    | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
    | .inr brk => brk.Valid crs := by
  cases tr with | node t Ωs _ ch1 =>
  have h1 := hAcc 0
  change match finalMaskedExtractRound2 fin t (Ωs 0) (ch1 0) with
    | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
    | .inr brk => brk.Valid crs
  cases hc1 : ch1 0 with | node m2 chal inj ch2 =>
  rw [hc1] at h1
  let zOf : Fin 3 → Fin r → Fin n × Fin 64 → ℤ := fun a => finalLeafZ (ch2 a)
  refine finalMaskedExtractCore_sound crs stmt t (Ωs 0) m2 chal inj zOf fun a => ?_
  have ha := h1 a
  dsimp only [zOf, finalLeafZ]
  cases hca : ch2 a with | leaf oz =>
  rw [hca] at ha
  dsimp only [TranscriptTree.AllAccept, finalMaskedProto, finalMaskedCheck, finalMaskedVerify] at ha
  cases oz with
  | none => exact absurd ha Bool.false_ne_true
  | some z => exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp ha

/-! ## 4. Final-Response Marginal & Erased-Abort Linear-Opening Simulation (NOT Full HVZK) -/

/-- Final response marginal `Prod.snd = z?` of `finalMaskedProver` on any fixed challenge pair
`(Ω, c)` is `fin.mask.εRej`-close to the witness-independent `fin.mask.simDist`. This covers
**only** `z?`, NOT full-transcript `AllMsgs × Resp` HVZK (`t, p, e0..j1` are sent unmasked). -/
theorem finalMasked_resp_closeTo {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) {wit : PrincipalRelationWit r n}
    (hβ : wit.totalEll2Sq ≤ (fin.βHon : ℤ) ^ 2)
    (cs : AllChals (finalMaskedRounds spec L K fin)) :
    CloseTo (((finalMaskedProver crs stmt wit).runOnChals cs).map Prod.snd)
      fin.mask.simDist (fin.mask.εRej : ℝ≥0∞) := by
  rcases cs with ⟨Ω, c, _⟩
  have heq : ((finalMaskedProver crs stmt wit).runOnChals (Ω, c, PUnit.unit)).map Prod.snd =
      fin.mask.maskDist.bind fun y => fin.mask.respond y (finalMaskedShift c wit.sInt) := by
    change (((PMF.pure (finalHonestT crs wit, PUnit.unit)).bind fun p1 =>
        ((fin.mask.maskDist.map fun y => (finalHonestMsg2 crs stmt wit Ω y, y)).bind fun p2 =>
          ((fin.mask.respond p2.2 (finalMaskedShift c wit.sInt)).map fun r => (PUnit.unit, r)).map
            fun mr => ((p2.1, mr.1), mr.2)).map
          fun mr => ((p1.1, mr.1), mr.2)).map Prod.snd) = _
    simp only [PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind fin.mask.maskDist) (funext fun y => PMF.map_id _)
  exact heq ▸ fin.mask.close_to_sim _ (finalMaskedShift_abs_le fin c hβ)

/-- Witness-free simulator for the erased-abort final-layer linear opening `(w, z)` given the
commitment `t` and challenge `c`: draws `z? ← mask.simDist` and sets `w_i = A *ᵥ z_i - c • t_i`. -/
@[expose] noncomputable def finalMaskedSimOpening {spec : SplittingRingSpec} {r n : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (t : Fin r → Fin fin.κ → spec.Ring) (c : LabChallenge) :
    PMF (Option ((Fin r → Fin fin.κ → spec.Ring) × (FinalMaskIdx r n → ℤ))) :=
  fin.mask.simDist.map fun oz => oz.map fun z =>
    (fun i => crs.matA *ᵥ finalLift spec z i - c.toRing spec • t i, z)

/-- **Erased-abort simulation for the final-layer linear opening `(w, z?)` given `t`**: the
erased-abort projection `(m2.w, z?)` is `fin.mask.εRej`-close to `finalMaskedSimOpening` (exact `0`
for `uniformBoxMaskSpec`). Note that `w` is sent before the challenge `c`, so an aborted run still
reveals `w` to an interactive verifier; this erased-abort statement therefore models the restart or
Fiat–Shamir-with-aborts setting and covers **only** `(w, z?)` given `t`, NOT `t, p, e0..j1`. -/
theorem finalMasked_opening_closeTo {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) {wit : PrincipalRelationWit r n}
    (hβ : wit.totalEll2Sq ≤ (fin.βHon : ℤ) ^ 2)
    (Ω : JLSeed fin.mJl (r * (n * 64))) (c : LabChallenge) :
    CloseTo
      (((finalMaskedProver crs stmt wit).runOnChals (Ω, c, PUnit.unit)).map
        fun ((_, m2, _), resp) => resp.map fun z => (m2.w, z))
      (finalMaskedSimOpening crs (finalHonestT crs wit) c) (fin.mask.εRej : ℝ≥0∞) := by
  let v := finalMaskedShift c wit.sInt
  let recon : FinalMaskedResp r n →
      Option ((Fin r → Fin fin.κ → spec.Ring) × (FinalMaskIdx r n → ℤ)) :=
    fun oz => oz.map fun z =>
      (fun i => crs.matA *ᵥ finalLift spec z i - c.toRing spec • finalHonestT crs wit i, z)
  have hreal :
      (((finalMaskedProver crs stmt wit).runOnChals (Ω, c, PUnit.unit)).map
        fun ((_, m2, _), resp) => resp.map fun z => (m2.w, z)) =
      (fin.mask.maskDist.bind fun y => fin.mask.respond y v).map recon := by
    change (((PMF.pure (finalHonestT crs wit, PUnit.unit)).bind fun p1 =>
        ((fin.mask.maskDist.map fun y => (finalHonestMsg2 crs stmt wit Ω y, y)).bind fun p2 =>
          ((fin.mask.respond p2.2 v).map fun r => (PUnit.unit, r)).map
            fun mr => ((p2.1, mr.1), mr.2)).map
          fun mr => ((p1.1, mr.1), mr.2)).map fun ((_, m2, _), resp) =>
            resp.map fun z => (m2.w, z)) = _
    simp only [PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind fin.mask.maskDist) (funext fun y => ?_)
    simp only [PMF.map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun oz hoz => ?_
    cases oz with
    | none => rfl
    | some z =>
      obtain ⟨hzeq, _⟩ := fin.mask.respond_spec y v z hoz
      dsimp only [recon, Option.map, finalHonestMsg2, finalHonestT]
      congr 3
      funext i
      have hi : finalLift spec z i =
          finalLift spec y i + c.toRing spec • wit.toRing spec i := by
        rw [hzeq]
        exact congrFun (finalLift_add_shift spec y c wit.sInt) i
      rw [hi, Matrix.mulVec_add, Matrix.mulVec_smul, add_sub_cancel_right]
  rw [hreal]
  exact (fin.mask.close_to_sim v (finalMaskedShift_abs_le fin c hβ)).map recon

/-! ## 5. Probabilistic `[1, 3]` Extractor via `treeExtractWith` -/

/-- Probabilistic `[1, 3]` extractor for the final masked layer (instantiating `treeExtractWith` on
`finalMaskedProto crs` with `finalMaskedExtract fin`). -/
@[expose] noncomputable def finalMaskedProbExtract {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    PMF (Option (PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin) × ℕ) :=
  treeExtractWith (finalMaskedProto crs) (ks := [1, 3]) rfl
    (fun _ => finalMaskedExtract fin) stmt P

/-- Support soundness of `finalMaskedProbExtract`. -/
theorem finalMaskedProbExtract_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    {res : PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin} {d : ℕ}
    (hm : (some res, d) ∈ (finalMaskedProbExtract crs stmt P).support) :
    match res with
    | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
    | .inr brk => brk.Valid crs := by
  have h := treeExtractWith_sound (proto := finalMaskedProto crs) (ks := [1, 3])
    (R := fun s w => principalRelation spec { s with β := fin.βExt } w)
    (B := fun _ b => b.Valid crs)
    (fun s tr hAcc => by
      have hs := finalMaskedExtract_sound crs s tr hAcc
      cases htr : finalMaskedExtract fin tr <;> rw [htr] at hs <;> exact hs)
    hm
  cases res <;> exact h

/-- Hard worst-case cost cap for `finalMaskedProbExtract`. -/
theorem finalMaskedProbExtract_cost_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    {o : Option (PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin)} {d : ℕ}
    (hm : (o, d) ∈ (finalMaskedProbExtract crs stmt P).support) :
    d ≤ maxExtractRuns (finalMaskedRounds spec L K fin) :=
  treeExtractWith_cost_le hm

/-- Success probability of `finalMaskedProbExtract`: at least `acceptProb - 2 / |LabChallenge|`. -/
theorem finalMaskedProbExtract_prob_ge {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    P.acceptProb ((finalMaskedProto crs).verify stmt) - (2 : ℝ) / Fintype.card LabChallenge ≤
      extSuccProb (finalMaskedProbExtract crs stmt P) := by
  have hge := le_treeExtractWith_prob_sum (finalMaskedProto crs) (ks := [1, 3]) rfl
    (fun _ => finalMaskedExtract fin) stmt P
  have hke : knowledgeErrorSum (finalMaskedRounds spec L K fin) [1, 3] =
      (2 : ℝ) / Fintype.card LabChallenge := by
    simp only [knowledgeErrorSum, Nat.sub_self, Nat.cast_zero, zero_div, zero_add, add_zero,
      show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat]
  dsimp only [finalMaskedProto] at hge
  dsimp only [extSuccProb, finalMaskedProbExtract]
  rwa [hke] at hge

/-- `ℝ≥0∞`-valued expected run count of `finalMaskedProbExtract` is at most `3` (ruling out `⊤`). -/
theorem finalMaskedProbExtract_expCostE_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    extExpCostE (finalMaskedProbExtract crs stmt P) ≤ (3 : ℝ≥0∞) := by
  simpa only [extExpCostE, finalMaskedProbExtract, List.prod_cons, List.prod_nil, mul_one,
    one_mul, Nat.cast_ofNat] using
    treeExtractWith_expected_runs_ennreal_le (finalMaskedProto crs) (ks := [1, 3]) rfl
      (fun _ => finalMaskedExtract fin) stmt P

/-- Real-valued expected run count of `finalMaskedProbExtract` is at most `3`. -/
theorem finalMaskedProbExtract_expCost_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    extExpCost (finalMaskedProbExtract crs stmt P) ≤ 3 :=
  (ENNReal.toReal_mono (by norm_num) (finalMaskedProbExtract_expCostE_le crs stmt P)).trans_eq
    (by norm_num)

/-! ## 6. Non-Vacuity Witness over `lab62SplittingSpec` -/

-- Concrete non-vacuous witness over `lab62SplittingSpec` (`r = 1, n = 1, L = 1, K = 1`) with
-- nonzero unit witness `s = 1`, `A = 1`, `a = φ = 1`, `b = 2`, verifying positive completeness
-- survival and extraction success probabilities and an accepting `[1, 3]` tree.
private example :
    let spec := lab62SplittingSpec
    let fin : FinalMaskedParams 1 1 :=
      { κ := 1, mJl := 2, bpSq := 4, βHon := 1, βExt := 4
        mask := uniformBoxMaskSpec (FinalMaskIdx 1 1) (2 * 64 * 59) 59 (by omega)
        hbp := by omega, hShift := by simp }
    let crs : FinalMaskedCRS spec fin := ⟨1⟩
    let stmt : PrincipalRelationStmt spec 1 1 1 1 :=
      { a := fun _ _ _ => 1, φ := fun _ _ _ => 1, b := fun _ => 2
        a' := fun _ _ _ => 1, φ' := fun _ _ _ => 1, b' := fun _ => 2, β := 1 }
    let wit : PrincipalRelationWit 1 1 := ⟨fun _ p => if p.2 = 0 then 1 else 0⟩
    let P := finalMaskedProver crs stmt wit
    0 < fin.survivalProb ∧
    fin.survivalProb ≤ P.acceptProb ((finalMaskedProto crs).verify stmt) ∧
    0 < extSuccProb (finalMaskedProbExtract crs stmt P) ∧
    (∃ tr : TranscriptTree (FinalMaskedResp 1 1) (finalMaskedRounds spec 1 1 fin) [1, 3],
      match finalMaskedExtract fin tr with
      | .inl w => principalRelation spec { stmt with β := fin.βExt } w
      | .inr b => b.Valid crs) := by
  intro spec fin crs stmt wit P
  have hw1 : wit.toRing spec 0 0 = 1 := by
    ext k
    simp only [PrincipalRelationWit.toRing, liftIntVec, SplittingRingSpec.ofIntPoly,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_one, wit, Fin.ext_iff,
      Fin.val_zero]
    split_ifs <;> simp
  have hrel : principalRelation spec stmt wit :=
    ⟨fun _ => by
      simp [evalConstraint, evalQuad, evalLin, dotProduct, stmt, hw1, one_add_one_eq_two],
     fun _ => by
      simp [evalConstraint, evalQuad, evalLin, dotProduct, stmt, hw1, one_add_one_eq_two],
     by
      dsimp only [PrincipalRelationWit.totalEll2Sq, polyVecEll2Sq, wit, stmt]
      decide,
     fun _ p => by
      have hQ : (4096 : ℤ) < spec.modulus := by exact_mod_cast spec.modulus_gt_4096
      by_cases hp : p.2 = 0
      · simp only [wit, hp, ↓reduceIte, abs_one, mul_one]
        omega
      · simp [wit, hp]⟩
  have hjl : (1 / 2 : ℝ) < jlSurvivalProb 2 1 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hab : fin.mask.εAbort < 1 / 2 :=
    uniformBoxMaskSpec_epsAbort_lt_half (FinalMaskIdx 1 1) (by omega)
      (by rw [show Fintype.card (FinalMaskIdx 1 1) = 64 by decide])
  have hsurv : (1 / 4 : ℝ) < fin.survivalProb := by
    dsimp only [FinalMaskedParams.survivalProb]
    nlinarith [jlSurvivalProb_nonneg 2 1 4, le_max_right (0 : ℝ) (1 - fin.mask.εAbort)]
  have hacc := finalMasked_acceptProb_ge crs hrel le_rfl
  have hex := finalMaskedProbExtract_prob_ge crs stmt P
  have hC : (8 : ℝ) < Fintype.card LabChallenge := by
    rw [Fintype.card_coe]
    exact_mod_cast lt_trans (by norm_num : 8 < 2 ^ 135) challengeC193114_card.2
  have hke : (2 : ℝ) / Fintype.card LabChallenge < 1 / 4 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
  obtain ⟨c0, _, c1, _, c2, _, h01, h02, h12⟩ :=
    (Finset.two_lt_card (s := (Finset.univ : Finset LabChallenge))).mp (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact lt_trans (by norm_num : 2 < 2 ^ 135) challengeC193114_card.2)
  let chal : Fin 3 → LabChallenge := ![c0, c1, c2]
  have hinj : Function.Injective chal := fun a b hab' => by
    fin_cases a <;> fin_cases b <;> simp_all [chal]
  let Ω0 : JLSeed 2 (1 * (1 * 64)) := fun _ _ => (false, false)
  have hjl0 : (∑ row : Fin 2, (jlProject spec Ω0 wit.sInt row) ^ 2) ≤ (4 : ℤ) := by
    simp [jlProject, jlMatOfSeed, Ω0, cbd1OfBoolPair]
  obtain ⟨tr, htrAcc⟩ :
      ∃ tr : TranscriptTree (FinalMaskedResp 1 1) (finalMaskedRounds spec 1 1 fin) [1, 3],
        tr.AllAccept ((finalMaskedProto crs).verify stmt) :=
    ⟨.node (finalHonestT crs wit) (fun _ => Ω0) (fun a b _ => Subsingleton.elim a b) fun _ =>
        .node (finalHonestMsg2 crs stmt wit Ω0 0) chal hinj fun a =>
          .leaf (some (finalMaskedShift (chal a) wit.sInt)),
      fun _ a => @decide_eq_true _ (Classical.propDecidable _)
        (finalMasked_honest_check crs hrel Ω0 hjl0 0 (finalMaskedShift (chal a) wit.sInt) (chal a)
          (zero_add _).symm fun ip =>
            (finalMaskedShift_abs_le fin (chal a) hrel.2.2.1 ip).trans (by simp [fin]))⟩
  exact ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hsurv, hacc,
    lt_of_lt_of_le (sub_pos.mpr (lt_trans hke (lt_of_lt_of_le hsurv hacc))) hex,
    ⟨tr, by
      have h := finalMaskedExtract_sound crs stmt tr htrAcc
      cases hx : finalMaskedExtract fin tr <;> simpa [hx] using h⟩⟩

end Cslib.Crypto.Protocols.Labrador
