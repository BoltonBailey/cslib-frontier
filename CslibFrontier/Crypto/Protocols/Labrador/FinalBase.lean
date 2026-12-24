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
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.BindFork
import CslibFrontier.Foundations.Algebra.UnitDiffVanishing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast

/-!
# Final Rejection-Masked Opening Layer for Recursive LaBRADOR

Original two-round rejection-masked Σ-layer replacing the send-in-the-clear last level of
[BeullensSeiler2023] (locator not verified) over any `spec : SplittingRingSpec`, parameterized by
an arbitrary `RejectionMaskSpec` (`εRej : ℝ≥0` hook; `εRej = 0` for `uniformBoxMaskSpec`):

* Round 1: prover commits `t_i = A *ᵥ s_i` (unblinded); verifier sends
  `Ω : JLSeed mJl (r * (n * 64))` (`k = 1`).
* Round 2: prover samples mask `y ← mask.maskDist`, sends `(p, w, e0, e1, e'0, e'1, e'2, j0, j1)`,
  verifier sends `c : LabChallenge` (`k = 3`), prover outputs `z? ← mask.respond y (c • s)`.

**Honest non-ZK and extractor scope note**: this original layer is a **non-ZK**
termination layer with an unconditional `PMF`-level witness-or-MSIS extractor and a
final-response rejection-masking hook:
* The messages `t, p, e0, e1, e'0, e'1, e'2, j0, j1` are sent unmasked and leak witness
  information; `finalMasked_resp_closeTo` covers **only** the final response marginal
  `Prod.snd = z?`, and `finalMasked_opening_closeTo` covers **only** the erased-abort linear
  opening `(w, z?)` given `t` (where `w` is sent before `c`, so aborted runs still reveal `w`,
  modeling restart or Fiat-Shamir with aborts), NOT full-transcript `AllMsgs × Resp` HVZK.
* `extSuccProb (finalMaskedProbExtract crs stmt P)` in `finalMaskedProbExtract_prob_ge` counts any
  `some` extraction result of the single-JL-run `[1, 3]` extractor, including `.inr (.msisA _)` and
  `.inr (.jlFail ..)` alongside `.inl wit`. Every `.jlFail` is anchored via
  `FinalMaskedBreak.Valid` to the transcript's round-1 commitment `t` (in
  `(finalFirstMsgDist P).support`) and verifier JL challenge `Ω` (`finalMaskedExtract_jlFail_eq`,
  `finalMaskedExtract_sound`, `finalMaskedProbExtract_sound`).
* `finalMaskedBindExtract` composes round-1 sampling, `[3]`-tree round-2 extraction, and
  `collideRelaxedOpenings` through `TreeSpecialSound.bindFork` across uniform JL challenges `Ω` to
  eliminate `.jlFail` entirely: every `some` outcome is either a genuine `PrincipalRelationWit` at
  bound `fin.βExt` (`.inl wit`) or an explicit `IsEll2MSISSolution` on `crs.matA` (`.inr u`), with
  unconditional extraction probability at least `acceptProb - 2 / |LabChallenge| - jlTail`
  (`finalMaskedBindExtract_prob_ge`, and `- 1 / 2^180` at `mJl = 512, γ = 5/2` via
  `finalMaskedBindExtract_m512_prob_ge`), `ℝ≥0∞` / `ℝ` expected run count at most `6`
  (`finalMaskedBindExtract_expCostE_le`, `finalMaskedBindExtract_expCost_le`), and hard worst-case
  cost cap `maxExtractRuns` (`finalMaskedBindExtract_cost_le`, ruling out `⊤`), with no
  non-constructive `∃ u` disjunct.
* `finalMaskedProbExtract` and `finalMaskedBindExtract` are `PMF`-level extractors over
  `InteractiveProver`; they are not yet machine/PPT-certified or packaged as a computational PPT
  Module-SIS reduction.

Proves:
1. `finalMasked_acceptProb_ge`: multiplicative Markov-JL × rejection-sampling completeness.
2. `finalMaskedExtract_sound` & `finalMaskedProbExtract_*`: single-JL-run `[1, 3]`-tree
   special-soundness extraction yielding a valid `PrincipalRelationWit` at bound `βExt`, an
   explicit `IsEll2MSISSolution` on `A` (`472 * respL2Bound`), or a `(t, Ω)`-anchored
   `FinalMaskedBreak.jlFail` (with shared collision extractor `collideRelaxedOpenings` and
   `final_jlFail_omega_binding`), with `ℝ≥0∞` expected cost `≤ 3`.
3. `finalMaskedBindExtract_*`: binding-forking extraction via `TreeSpecialSound.bindFork` +
   `collideRelaxedOpenings` (scanning for a second succeeding JL seed: expected at most `2`
   sub-extractor calls, up to `|JLSeed|` JL seeds in the worst case), eliminating `.jlFail`
   completely and returning either a genuine `PrincipalRelationWit` or an explicit
   `IsEll2MSISSolution` on `crs.matA` with probability `≥ acceptProb - 2 / |LabChallenge| - jlTail`
   (`- 1 / 2^180` at `mJl = 512, γ = 5/2`), hard worst-case cost cap `maxExtractRuns`, and
   `ℝ≥0∞` / `ℝ` expected cost `≤ 6`.
4. `finalMasked_resp_closeTo` and `finalMasked_opening_closeTo`: response-marginal and
   erased-abort `(w, z?)`-opening simulation at distance `mask.εRej` (`0` for `uniformBoxMaskSpec`).

## Main definitions

* `FinalMaskIdx`, `FinalMaskedResp`, `FinalMaskedParams`, `FinalMaskedParams.respL2Bound`,
  `FinalMaskedParams.msisBound`, `jlSurvivalProb`, `FinalMaskedParams.survivalProb`,
  `FinalMaskedCRS`, `FinalMaskedMsg2`, `finalLift`, `finalMaskedShift`, `finalHonestT`,
  `finalHonestMsg2`, `finalMaskedCheckProp`, `finalMaskedVerify`, `finalMaskedRounds`,
  `finalMaskedCheck`, `finalMaskedProto`, `finalRound2Proto`, `finalMaskedProver`,
  `FinalMaskedBreak`, `FinalMaskedBreak.Valid`, `finalTreeCommit`, `finalTreeJLSeed`,
  `finalMaskedExtract`, `finalMaskedSimOpening`, `mkFinalTree`, `finalFirstMsgDist`,
  `finalMaskedProbExtract`, `finalMaskedBindExtract`.

## Main results

* `jlSurvivalProb_nonneg`, `jlSurvivalProb_pos`, `finalMaskedShift_abs_le`,
  `jlRound_acceptProb_ge`, `finalMasked_acceptProb_ge`, `final_jlFail_omega_binding`,
  `finalMaskedExtract_jlFail_eq`, `finalMaskedExtract_sound`, `finalMasked_resp_closeTo`,
  `finalMasked_opening_closeTo`, `finalMaskedProbExtract_sound`, `finalMaskedProbExtract_cost_le`,
  `finalMaskedProbExtract_prob_ge`, `finalMaskedProbExtract_expCostE_le`,
  `finalMaskedProbExtract_expCost_le`, `finalMaskedBindExtract_sound`,
  `finalMaskedBindExtract_cost_le`, `finalMaskedBindExtract_expCostE_le`,
  `finalMaskedBindExtract_expCost_le`, `finalMaskedBindExtract_prob_ge`,
  `finalMaskedBindExtract_m512_prob_ge`.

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

/-- Second-round `MultiRoundProtocol` slice of `finalMaskedProto crs` conditioned on round-1
commitment `t` and verifier JL challenge `Ω`. -/
@[expose] noncomputable def finalRound2Proto {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (t : Fin r → Fin fin.κ → spec.Ring) (Ω : JLSeed fin.mJl (r * (n * 64))) :
    MultiRoundProtocol (PrincipalRelationStmt spec r n L K) where
  rounds := [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩]
  Resp := FinalMaskedResp r n
  verify s := fun (m2, _) (c, _) resp => finalMaskedVerify crs s t Ω m2 c resp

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

/-- Anchored validity predicate for `FinalMaskedBreak` against the expected round-1 commitment `t`
and verifier JL challenge `Ω`: either an `IsEll2MSISSolution` on `crs.matA` (`.msisA`), or a
`.jlFail` anchored to `(t, Ω)` (`t' = t ∧ Ω' = Ω`) whose relaxed openings `sOps` open `t` to a
centered witness `sInt` triggering `IsJLFailure` under `Ω`. -/
@[expose] def FinalMaskedBreak.Valid {spec : SplittingRingSpec} {r n : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (t : Fin r → Fin fin.κ → spec.Ring) (Ω : JLSeed fin.mJl (r * (n * 64))) :
    FinalMaskedBreak spec fin → Prop
  | .msisA u => IsEll2MSISSolution spec fin.msisBound crs.matA u
  | .jlFail t' Ω' sOps sInt =>
      t' = t ∧ Ω' = Ω ∧
      (∀ i : Fin r, (sOps i).Valid crs.matA (t i) 118 (2 * fin.respL2Bound)) ∧
      sInt = (fun i => centerLiftVec spec (sOps i).toVec) ∧
      IsJLFailure spec fin.bpSq fin.βExt Ω sInt

/-- **Constructive `Ω`-binding for `FinalMaskedBreak.jlFail`**: two anchored `jlFail` breaks under
the same round-1 commitment `t` either share the exact same centered witness `sInt` or
`collideRelaxedOpenings` extracts an explicit `IsEll2MSISSolution` on `crs.matA` of norm at most
`fin.msisBound = 472 * fin.respL2Bound`. -/
theorem final_jlFail_omega_binding {spec : SplittingRingSpec} {r n : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    {t t₁' t₂' : Fin r → Fin fin.κ → spec.Ring}
    {Ω₁ Ω₂ Ω₁' Ω₂' : JLSeed fin.mJl (r * (n * 64))}
    {sOps₁ sOps₂ : Fin r → RelaxedOpening spec n}
    {sInt₁ sInt₂ : Fin r → Fin n × Fin 64 → ℤ}
    (h₁ : (FinalMaskedBreak.jlFail t₁' Ω₁' sOps₁ sInt₁).Valid crs t Ω₁)
    (h₂ : (FinalMaskedBreak.jlFail t₂' Ω₂' sOps₂ sInt₂).Valid crs t Ω₂) :
    sInt₁ = sInt₂ ∨
    ∃ u, collideRelaxedOpenings sOps₁ sOps₂ = some u ∧
      IsEll2MSISSolution spec fin.msisBound crs.matA u := by
  rcases h₁ with ⟨_, _, hv₁, hs₁, _⟩
  rcases h₂ with ⟨_, _, hv₂, hs₂, _⟩
  cases hc : collideRelaxedOpenings sOps₁ sOps₂ with
  | none =>
    have heq := congrFun (collideRelaxedOpenings_eq_none hc)
    exact Or.inl (by rw [hs₁, hs₂]; exact funext fun i => by rw [heq i])
  | some u =>
    exact Or.inr ⟨u, rfl,
      (collideRelaxedOpenings_sound hv₁ hv₂ hc).mono
        (by dsimp only [FinalMaskedParams.msisBound]; omega)⟩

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
  refine funext fun col => hdc1.mul_left_cancel (congrFun (by
    change spec.ofIntPoly opS.denom • liftIntVec spec (z a) = spec.ofIntPoly opS.denom •
      (liftIntVec spec (z 0) - (chal 0).toRing spec • opS.toVec + (chal a).toRing spec • opS.toVec)
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul, LabChallenge.toRing, LabChallenge.toRing,
      ← spec.ofIntPoly_sub, smul_add, smul_comm (spec.ofIntPoly _), opS.denom_smul_toVec,
      ← ha, liftIntVec_sub, smul_sub, add_sub_cancel]) col)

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

private def finalMaskedExtractOpsCore {spec : SplittingRingSpec} {r n : ℕ}
    (chal : Fin 3 → LabChallenge) (inj : Function.Injective chal)
    (zOf : Fin 3 → Fin r → Fin n × Fin 64 → ℤ) :
    (Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring) :=
  let hdc1 := chal_sub_isUnit spec inj (by decide : (1 : Fin 3) ≠ 0)
  let hdc2 := chal_sub_isUnit spec inj (by decide : (2 : Fin 3) ≠ 0)
  let sOps₁ : Fin r → RelaxedOpening spec n :=
    fun i => ⟨(chal 1).val - (chal 0).val, zOf 1 i - zOf 0 i, hdc1⟩
  let sOps₂ : Fin r → RelaxedOpening spec n :=
    fun i => ⟨(chal 2).val - (chal 0).val, zOf 2 i - zOf 0 i, hdc2⟩
  match collideRelaxedOpenings sOps₁ sOps₂ with
  | none => .inl sOps₁
  | some u => .inr u

private def finalMaskedExtractOpsRound2 {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} :
    TranscriptTree (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3] →
      (Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring)
  | .node _ chal inj ch2 => finalMaskedExtractOpsCore chal inj (fun a => finalLeafZ (ch2 a))

private noncomputable def finalMaskedExtractRound2 {spec : SplittingRingSpec} {r n L K : ℕ}
    (fin : FinalMaskedParams r n) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64)))
    (tr2 : TranscriptTree (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3]) :
    PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin :=
  match finalMaskedExtractOpsRound2 tr2 with
  | .inl sOps =>
    let sInt : Fin r → Fin n × Fin 64 → ℤ := fun i => centerLiftVec spec (sOps i).toVec
    if (∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (fin.βExt : ℤ) ^ 2 then .inl ⟨sInt⟩
    else .inr (.jlFail t Ω sOps sInt)
  | .inr u => .inr (.msisA u)

/-- First-round commitment `t` at the root of a `[1, 3]` final-layer transcript tree. -/
@[expose] def finalTreeCommit {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} :
    TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3] →
      Fin r → Fin fin.κ → spec.Ring
  | .node t _ _ _ => t

/-- Root-commitment projection on a `.node` `[1, 3]` transcript tree. -/
@[simp] theorem finalTreeCommit_node {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (t : Fin r → Fin fin.κ → spec.Ring)
    (Ωs : Fin 1 → JLSeed fin.mJl (r * (n * 64))) (hinj : Function.Injective Ωs)
    (ch1 : Fin 1 → TranscriptTree (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3]) :
    finalTreeCommit (.node t Ωs hinj ch1) = t :=
  rfl

/-- First-round verifier JL challenge `Ωs 0` at the root of a `[1, 3]` final-layer transcript
tree. -/
@[expose] def finalTreeJLSeed {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} :
    TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3] →
      JLSeed fin.mJl (r * (n * 64))
  | .node _ Ωs _ _ => Ωs 0

/-- Root-JL-challenge projection on a `.node` `[1, 3]` transcript tree. -/
@[simp] theorem finalTreeJLSeed_node {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (t : Fin r → Fin fin.κ → spec.Ring)
    (Ωs : Fin 1 → JLSeed fin.mJl (r * (n * 64))) (hinj : Function.Injective Ωs)
    (ch1 : Fin 1 → TranscriptTree (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3]) :
    finalTreeJLSeed (.node t Ωs hinj ch1) = Ωs 0 :=
  rfl

/-- `[1, 3]`-tree special-soundness extractor for the final masked-response layer. -/
noncomputable def finalMaskedExtract {spec : SplittingRingSpec} {r n L K : ℕ}
    (fin : FinalMaskedParams r n) :
    TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3] →
      PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin
  | .node t Ωs _ ch1 => finalMaskedExtractRound2 fin t (Ωs 0) (ch1 0)

/-- Every `.jlFail` returned by `finalMaskedExtract` is anchored to the transcript tree's round-1
commitment `finalTreeCommit tr` and verifier JL challenge `finalTreeJLSeed tr`, with `sInt` equal to
the centered lift of `(sOps ·).toVec`. -/
theorem finalMaskedExtract_jlFail_eq {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n}
    {tr : TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3]}
    {t' : Fin r → Fin fin.κ → spec.Ring} {Ω' : JLSeed fin.mJl (r * (n * 64))}
    {sOps : Fin r → RelaxedOpening spec n} {sInt : Fin r → Fin n × Fin 64 → ℤ}
    (h : finalMaskedExtract fin tr = .inr (.jlFail t' Ω' sOps sInt)) :
    t' = finalTreeCommit tr ∧ Ω' = finalTreeJLSeed tr ∧
      sInt = fun i => centerLiftVec spec (sOps i).toVec := by
  cases tr with | node t Ωs _ ch1 =>
  change finalMaskedExtractRound2 fin t (Ωs 0) (ch1 0) = _ at h
  dsimp only [finalMaskedExtractRound2] at h
  cases hx : finalMaskedExtractOpsRound2 (ch1 0) with
  | inl ops =>
    rw [hx] at h
    dsimp only at h
    split_ifs at h with hnorm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := FinalMaskedBreak.jlFail.inj (Sum.inr.inj h)
    exact ⟨rfl, rfl, rfl⟩
  | inr u =>
    rw [hx] at h
    cases h

private def FinalRound2BundleValid {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64))) (sOps : Fin r → RelaxedOpening spec n) : Prop :=
  (∀ i : Fin r, (sOps i).Valid crs.matA (t i) 118 (2 * fin.respL2Bound)) ∧
  let sInt : Fin r → Fin n × Fin 64 → ℤ := fun i => centerLiftVec spec (sOps i).toVec
  ((∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (fin.βExt : ℤ) ^ 2 →
    principalRelation spec { stmt with β := fin.βExt } ⟨sInt⟩) ∧
  (¬ (∑ i : Fin r, polyVecEll2Sq (sInt i)) ≤ (fin.βExt : ℤ) ^ 2 →
    IsJLFailure spec fin.bpSq fin.βExt Ω sInt)

private theorem finalMaskedExtractOpsCore_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64))) (m2 : FinalMaskedMsg2 spec r L K fin.κ fin.mJl)
    (chal : Fin 3 → LabChallenge) (inj : Function.Injective chal)
    (zOf : Fin 3 → Fin r → Fin n × Fin 64 → ℤ)
    (hchk : ∀ a : Fin 3,
      finalMaskedCheckProp crs stmt t Ω m2 (chal a) (fun ip => zOf a ip.1 ip.2)) :
    match finalMaskedExtractOpsCore chal inj zOf with
    | .inl sOps => FinalRound2BundleValid crs stmt t Ω sOps
    | .inr u => IsEll2MSISSolution spec fin.msisBound crs.matA u := by
  have hdc1 := chal_sub_isUnit spec inj (by decide : (1 : Fin 3) ≠ 0)
  have hdc2 := chal_sub_isUnit spec inj (by decide : (2 : Fin 3) ≠ 0)
  have hV (a : Fin 3) (ha : IsUnit (spec.ofIntPoly ((chal a).val - (chal 0).val))) (i : Fin r) :
      (RelaxedOpening.mk ((chal a).val - (chal 0).val) (zOf a i - zOf 0 i) ha).Valid
        crs.matA (t i) 118 (2 * fin.respL2Bound) :=
    mkMaskedDiffOp_valid ha (fun p => (hchk 0).2.1 (i, p))
      (fun p => (hchk a).2.1 (i, p)) ((hchk 0).2.2.1 i) ((hchk a).2.2.1 i)
  let sOps₁ : Fin r → RelaxedOpening spec n :=
    fun i => ⟨(chal 1).val - (chal 0).val, zOf 1 i - zOf 0 i, hdc1⟩
  let sOps₂ : Fin r → RelaxedOpening spec n :=
    fun i => ⟨(chal 2).val - (chal 0).val, zOf 2 i - zOf 0 i, hdc2⟩
  dsimp only [finalMaskedExtractOpsCore]
  cases hc : collideRelaxedOpenings sOps₁ sOps₂ with
  | none =>
    have heq := congrFun (collideRelaxedOpenings_eq_none hc)
    have hza (a : Fin 3) : finalLift spec (fun ip => zOf a ip.1 ip.2) =
        fun i => (liftIntVec spec (zOf 0 i) - (chal 0).toRing spec • (sOps₁ i).toVec) +
          (chal a).toRing spec • (sOps₁ i).toVec :=
      funext fun i => final_affine_eq chal (fun b => zOf b i) hdc1
        ((RelaxedOpening.toVec_eq_iff (sOps₂ i) (sOps₁ i)).mp (heq i)) a
    refine ⟨fun i => hV 1 hdc1 i, centerLift_principalRelation_or_isJLFailure
      (s := fun i => (sOps₁ i).toVec) fin.βExt (hchk 0).1
      (fun f => final_quad_recover inj fun a => by simpa only [hza a] using (hchk a).2.2.2.1 f)
      (fun k => by
        rw [final_quad_recover (e0 := m2.e'0 k) (e1 := m2.e'1 k) (e2 := m2.e'2 k) inj fun a => by
          simpa only [hza a] using ((hchk a).2.2.2.2.1 k).2]
        exact ((hchk 0).2.2.2.2.1 k).1)
      (fun row => by
        rw [final_lin_recover (φ := jlRowPhi spec Ω row) (j0 := m2.j0 row) (j1 := m2.j1 row)
          inj fun a => by simpa only [hza a] using ((hchk a).2.2.2.2.2 row).2]
        exact ((hchk 0).2.2.2.2.2 row).1)⟩
  | some u =>
    exact (collideRelaxedOpenings_sound (hV 1 hdc1) (hV 2 hdc2) hc).mono
      (by dsimp only [FinalMaskedParams.msisBound]; omega)

private theorem finalMaskedExtractOpsRound2_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64)))
    (tr2 : TranscriptTree (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3])
    (hAcc : tr2.AllAccept ((finalRound2Proto crs t Ω).verify stmt)) :
    match finalMaskedExtractOpsRound2 tr2 with
    | .inl sOps => FinalRound2BundleValid crs stmt t Ω sOps
    | .inr u => IsEll2MSISSolution spec fin.msisBound crs.matA u := by
  cases tr2 with | node m2 chal inj ch2 =>
  refine finalMaskedExtractOpsCore_sound crs stmt t Ω m2 chal inj (fun a => finalLeafZ (ch2 a))
    fun a => ?_
  have ha := hAcc a
  dsimp only [finalLeafZ]
  cases hca : ch2 a with | leaf oz =>
  rw [hca] at ha
  dsimp only [TranscriptTree.AllAccept, finalRound2Proto, finalMaskedVerify] at ha
  cases oz with
  | none => exact absurd ha Bool.false_ne_true
  | some z => exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp ha

/-- **Soundness of `finalMaskedExtract`**: every accepting `[1, 3]` tree `tr` for
`finalMaskedProto crs` yields either a valid `PrincipalRelationWit` at bound `fin.βExt`, an MSIS
break on `crs.matA`, or a `.jlFail` anchored via `FinalMaskedBreak.Valid` to `tr`'s round-1
commitment `finalTreeCommit tr` and verifier JL challenge `finalTreeJLSeed tr`. -/
theorem finalMaskedExtract_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (tr : TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3])
    (hAcc : tr.AllAccept ((finalMaskedProto crs).verify stmt)) :
    match finalMaskedExtract fin tr with
    | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
    | .inr brk => brk.Valid crs (finalTreeCommit tr) (finalTreeJLSeed tr) := by
  cases tr with | node t Ωs _ ch1 =>
  have h := finalMaskedExtractOpsRound2_sound crs stmt t (Ωs 0) (ch1 0) (hAcc 0)
  change match finalMaskedExtractRound2 fin t (Ωs 0) (ch1 0) with
    | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
    | .inr brk => brk.Valid crs t (Ωs 0)
  dsimp only [finalMaskedExtractRound2]
  cases hx : finalMaskedExtractOpsRound2 (ch1 0) with
  | inl sOps =>
    rw [hx] at h
    dsimp only
    split_ifs with hnorm
    · exact h.2.1 hnorm
    · exact ⟨rfl, rfl, h.1, rfl, h.2.2 hnorm⟩
  | inr u =>
    rw [hx] at h
    exact h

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

/-! ## 5. Probabilistic Extraction (`finalMaskedProbExtract` and `bindFork` Reduction) -/

/-- Assemble a `[1, 3]` final-layer `TranscriptTree` from round-1 `(t, Ω)` and a `[3]` round-2
subtree. -/
@[expose] noncomputable def mkFinalTree {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64)))
    (tr2 : TranscriptTree (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3]) :
    TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3] :=
  .node t (fun _ => Ω) (fun a b _ => Subsingleton.elim a b) fun _ => tr2

/-- Round-1 commitment marginal `PMF` of an `InteractiveProver` on `finalMaskedRounds`. -/
@[expose] noncomputable def finalFirstMsgDist {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} :
    InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) →
      PMF (Fin r → Fin fin.κ → spec.Ring)
  | .step _ first _ => first.map Prod.fst

/-- Single-JL-run probabilistic `[1, 3]` extractor for the final masked layer: runs the prover's
first round `first`, samples a uniform JL challenge `Ω`, and applies `[3]`-tree extraction
(`treeExtractWith`) on the second round. For the binding-forking extractor (scanning for a second
succeeding JL seed: expected at most `2` sub-extractor calls, up to `|JLSeed|` JL seeds in the
worst case) eliminating `.jlFail` completely, see `finalMaskedBindExtract`. This `PMF`-level
extractor over `InteractiveProver` is not yet machine/PPT-certified. -/
@[expose] noncomputable def finalMaskedProbExtract {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) :
    InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) →
      PMF (Option (PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin) × ℕ)
  | .step _ first next =>
    first.bind fun p =>
      (PMF.uniformOfFintype (JLSeed fin.mJl (r * (n * 64)))).bind fun Ω =>
        treeExtractWith (finalRound2Proto crs p.1 Ω) (ks := [3]) rfl
          (fun _ tr2 => finalMaskedExtract fin (mkFinalTree p.1 Ω tr2)) stmt (next p.2 Ω)

/-- Unfolding equation for `finalMaskedProbExtract` on an `InteractiveProver.step` prover. -/
@[simp] theorem finalMaskedProbExtract_step {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (State : Type)
    (first : PMF ((Fin r → Fin fin.κ → spec.Ring) × State))
    (next : State → JLSeed fin.mJl (r * (n * 64)) →
      InteractiveProver (FinalMaskedResp r n)
        [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩]) :
    finalMaskedProbExtract crs stmt (.step State first next) =
      first.bind fun p =>
        (PMF.uniformOfFintype (JLSeed fin.mJl (r * (n * 64)))).bind fun Ω =>
          treeExtractWith (finalRound2Proto crs p.1 Ω) (ks := [3]) rfl
            (fun _ tr2 => finalMaskedExtract fin (mkFinalTree p.1 Ω tr2)) stmt (next p.2 Ω) :=
  rfl

private theorem step_run_map_eq {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    ((InteractiveProver.step State first next).run.map fun (ms, cs, r) => check ms cs r) =
      first.bind fun p => (PMF.uniformOfFintype hd.Chal).bind fun c =>
        (next p.2 c).run.map fun (ms, cs, r) => check (p.1, ms) (c, cs) r := by
  simp only [InteractiveProver.run, monad_bind_eq_bind, monad_pure_eq_pure, PMF.map_bind,
    PMF.pure_map]
  rfl

private theorem pmf_apply_le_add_ofReal {α : Type} {p q : PMF α} {x : α} {err : ℝ}
    (herr : 0 ≤ err) (h : (p x).toReal ≤ (q x).toReal + err) :
    p x ≤ q x + ENNReal.ofReal err := by
  have hof := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ENNReal.ofReal_add ENNReal.toReal_nonneg herr,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at hof

private theorem toReal_sub_le_of_le_add_ofReal {a b : ℝ≥0∞} {err : ℝ}
    (hb : b ≠ ⊤) (herr : 0 ≤ err) (h : a ≤ b + ENNReal.ofReal err) :
    a.toReal - err ≤ b.toReal := by
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herr] at htr
  linarith

/-- Anchored support soundness of `finalMaskedProbExtract`: every `some res` in the support comes
from an accepting `[1, 3]` transcript tree `tr` whose round-1 commitment lies in
`(finalFirstMsgDist P).support`, yielding either a valid `PrincipalRelationWit` at bound `fin.βExt`
or a `FinalMaskedBreak` valid and anchored at `(finalTreeCommit tr, finalTreeJLSeed tr)`. -/
theorem finalMaskedProbExtract_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    {res : PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin} {d : ℕ}
    (hm : (some res, d) ∈ (finalMaskedProbExtract crs stmt P).support) :
    ∃ tr : TranscriptTree (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) [1, 3],
      finalTreeCommit tr ∈ (finalFirstMsgDist P).support ∧
      tr.AllAccept ((finalMaskedProto crs).verify stmt) ∧
      finalMaskedExtract fin tr = res ∧
      match res with
      | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
      | .inr brk => brk.Valid crs (finalTreeCommit tr) (finalTreeJLSeed tr) := by
  cases P with | step State first next =>
  rw [finalMaskedProbExtract_step] at hm
  simp only [PMF.mem_support_bind_iff] at hm
  obtain ⟨⟨t, st⟩, hp, Ω, _, hsub⟩ := hm
  simp only [treeExtractWith, PMF.mem_support_map_iff] at hsub
  obtain ⟨⟨ot, _⟩, htr, hEq⟩ := hsub
  obtain ⟨hOpt, _⟩ := Prod.mk.inj hEq
  cases ot with
  | none => cases hOpt
  | some tr2 =>
    simp only [Option.map_some, Option.some.injEq] at hOpt
    have hAcc : (mkFinalTree t Ω tr2).AllAccept ((finalMaskedProto crs).verify stmt) :=
      fun _ => treeExtract_sound htr
    have hs := finalMaskedExtract_sound crs stmt (mkFinalTree t Ω tr2) hAcc
    have hmem : t ∈ (first.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(t, st), hp, rfl⟩
    refine ⟨mkFinalTree t Ω tr2, hmem, hAcc, hOpt, ?_⟩
    rw [hOpt] at hs
    cases res <;> exact hs

/-- Hard worst-case cost cap for `finalMaskedProbExtract`. -/
theorem finalMaskedProbExtract_cost_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    {o : Option (PrincipalRelationWit r n ⊕ FinalMaskedBreak spec fin)} {d : ℕ}
    (hm : (o, d) ∈ (finalMaskedProbExtract crs stmt P).support) :
    d ≤ maxExtractRuns (finalMaskedRounds spec L K fin) := by
  cases P with | step State first next =>
  rw [finalMaskedProbExtract_step] at hm
  simp only [PMF.mem_support_bind_iff] at hm
  obtain ⟨⟨t, st⟩, _, Ω, _, hsub⟩ := hm
  have hd := treeExtractWith_cost_le hsub
  have hpos : 1 ≤ Fintype.card (JLSeed fin.mJl (r * (n * 64))) := Fintype.card_pos
  dsimp only [finalRound2Proto, finalMaskedRounds, maxExtractRuns] at hd ⊢
  exact hd.trans (Nat.le_mul_of_pos_left _ hpos)

private theorem round2_treeExtractWith_prob_ge {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} {α β : Type} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    (Ω : JLSeed fin.mJl (r * (n * 64)))
    (ext : PrincipalRelationStmt spec r n L K →
      TranscriptTree (FinalMaskedResp r n)
        [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩] [3] → α ⊕ β)
    (P2 : InteractiveProver (FinalMaskedResp r n)
      [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩]) :
    P2.acceptProb ((finalRound2Proto crs t Ω).verify stmt) - (2 : ℝ) / Fintype.card LabChallenge ≤
      extSuccProb (treeExtractWith (finalRound2Proto crs t Ω) (ks := [3]) rfl ext stmt P2) := by
  simpa only [finalRound2Proto, extSuccProb, knowledgeErrorSum, add_zero,
    show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat] using
    le_treeExtractWith_prob_sum (finalRound2Proto crs t Ω) (ks := [3]) rfl ext stmt P2

/-- Combined `some`-outcome probability of `finalMaskedProbExtract`: at least
`acceptProb - 2 / |LabChallenge|`. Note that `extSuccProb` here counts `.inr (.msisA _)` and
`.inr (.jlFail ..)` alongside `.inl wit`; see `finalMaskedBindExtract_prob_ge` and
`finalMaskedBindExtract_m512_prob_ge` for the `.jlFail`-free binding-forking witness-or-MSIS
extractor (scanning for a second succeeding JL seed: expected at most `2` sub-extractor calls, up
to `|JLSeed|` JL seeds in the worst case). -/
theorem finalMaskedProbExtract_prob_ge {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    P.acceptProb ((finalMaskedProto crs).verify stmt) - (2 : ℝ) / Fintype.card LabChallenge ≤
      extSuccProb (finalMaskedProbExtract crs stmt P) := by
  cases P with | step State first next =>
  let err : ℝ := (2 : ℝ) / Fintype.card LabChallenge
  have herr : 0 ≤ err := by positivity
  have hext : (finalMaskedProbExtract crs stmt (.step State first next)).map
      (fun r => r.1.isSome) =
      first.bind fun p => (PMF.uniformOfFintype (JLSeed fin.mJl (r * (n * 64)))).bind fun Ω =>
        (treeExtractWith (finalRound2Proto crs p.1 Ω) (ks := [3]) rfl
          (fun _ tr2 => finalMaskedExtract fin (mkFinalTree p.1 Ω tr2)) stmt (next p.2 Ω)).map
          (fun r => r.1.isSome) := by
    rw [finalMaskedProbExtract_step]
    simp only [PMF.map_bind]
  have hle : ((InteractiveProver.step State first next).run.map
        fun (ms, cs, r) => (finalMaskedProto crs).verify stmt ms cs r) true ≤
      ((finalMaskedProbExtract crs stmt (.step State first next)).map (fun r => r.1.isSome)) true +
        ENNReal.ofReal err := by
    rw [step_run_map_eq first next ((finalMaskedProto crs).verify stmt), hext]
    refine bind_apply_le_add_const_on_support first true fun p _ =>
      bind_apply_le_add_const_on_support _ true fun Ω _ =>
        pmf_apply_le_add_ofReal herr (sub_le_iff_le_add.mp (round2_treeExtractWith_prob_ge crs stmt
          p.1 Ω (fun _ tr2 => finalMaskedExtract fin (mkFinalTree p.1 Ω tr2)) (next p.2 Ω)))
  exact toReal_sub_le_of_le_add_ofReal (PMF.apply_ne_top _ _) herr hle

/-- `ℝ≥0∞`-valued expected run count of `finalMaskedProbExtract` is at most `3` (ruling out `⊤`). -/
theorem finalMaskedProbExtract_expCostE_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    extExpCostE (finalMaskedProbExtract crs stmt P) ≤ (3 : ℝ≥0∞) := by
  cases P with | step State first next =>
  rw [finalMaskedProbExtract_step, extExpCostE_bind]
  refine tsum_mul_le_of_forall_le first fun p => ?_
  rw [extExpCostE_bind]
  refine tsum_mul_le_of_forall_le _ fun Ω => ?_
  simpa only [extExpCostE, List.prod_cons, List.prod_nil, mul_one, Nat.cast_ofNat] using
    treeExtractWith_expected_runs_ennreal_le (finalRound2Proto crs p.1 Ω) (ks := [3]) rfl
      (fun _ tr2 => finalMaskedExtract fin (mkFinalTree p.1 Ω tr2)) stmt (next p.2 Ω)

/-- Real-valued expected run count of `finalMaskedProbExtract` is at most `3`. -/
theorem finalMaskedProbExtract_expCost_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    extExpCost (finalMaskedProbExtract crs stmt P) ≤ 3 :=
  (ENNReal.toReal_mono (by norm_num) (finalMaskedProbExtract_expCostE_le crs stmt P)).trans_eq
    (by norm_num)

private noncomputable def finalOpsIsGood {spec : SplittingRingSpec} {r n : ℕ}
    (fin : FinalMaskedParams r n) (sOps : Fin r → RelaxedOpening spec n) : Bool :=
  decide ((∑ i : Fin r, polyVecEll2Sq (centerLiftVec spec (sOps i).toVec)) ≤ (fin.βExt : ℤ) ^ 2)

private noncomputable def finalBindRound2Sub {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    {State : Type}
    (next : State → JLSeed fin.mJl (r * (n * 64)) →
      InteractiveProver (FinalMaskedResp r n)
        [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩])
    (st : State) (Ω : JLSeed fin.mJl (r * (n * 64))) :
    PMF (Option ((Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring)) × ℕ) :=
  treeExtractWith (finalRound2Proto crs t Ω) (ks := [3]) rfl
    (fun _ tr2 => finalMaskedExtractOpsRound2 tr2) stmt (next st Ω)

private noncomputable def finalBindRound2Fork {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    {State : Type}
    (next : State → JLSeed fin.mJl (r * (n * 64)) →
      InteractiveProver (FinalMaskedResp r n)
        [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩])
    (st : State) :
    PMF (Option ((Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring)) × ℕ) :=
  bindFork (finalBindRound2Sub crs stmt t next st) (finalOpsIsGood fin) collideRelaxedOpenings

private noncomputable def finalBindMapOut (spec : SplittingRingSpec) {r n : ℕ} :
    Option ((Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring)) →
      Option (PrincipalRelationWit r n ⊕ (Fin n → spec.Ring)) :=
  Option.map (Sum.map (fun sOps => ⟨fun i => centerLiftVec spec (sOps i).toVec⟩) id)

private theorem finalBindRound2Sub_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    {State : Type}
    (next : State → JLSeed fin.mJl (r * (n * 64)) →
      InteractiveProver (FinalMaskedResp r n)
        [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩])
    (st : State) (Ω : JLSeed fin.mJl (r * (n * 64)))
    (res : (Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring)) (d : ℕ) :
    (some res, d) ∈ (finalBindRound2Sub crs stmt t next st Ω).support →
      match res with
      | .inl sOps => FinalRound2BundleValid crs stmt t Ω sOps
      | .inr u => IsEll2MSISSolution spec fin.msisBound crs.matA u := by
  intro hm
  have h := treeExtractWith_sound
    (R := fun s sOps => FinalRound2BundleValid crs s t Ω sOps)
    (B := fun _ u => IsEll2MSISSolution spec fin.msisBound crs.matA u)
    (fun s tr2 hAcc2 => by
      have hs := finalMaskedExtractOpsRound2_sound crs s t Ω tr2 hAcc2
      cases hx : finalMaskedExtractOpsRound2 tr2 <;> rw [hx] at hs <;> exact hs) hm
  cases res <;> exact h

private theorem finalBindRound2Sub_cost_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (t : Fin r → Fin fin.κ → spec.Ring)
    {State : Type}
    (next : State → JLSeed fin.mJl (r * (n * 64)) →
      InteractiveProver (FinalMaskedResp r n)
        [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩])
    (st : State) (Ω : JLSeed fin.mJl (r * (n * 64)))
    (o : Option ((Fin r → RelaxedOpening spec n) ⊕ (Fin n → spec.Ring))) (d : ℕ)
    (hm : (o, d) ∈ (finalBindRound2Sub crs stmt t next st Ω).support) :
    d ≤ maxExtractRuns (finalRound2Proto (L := L) (K := K) crs t Ω).rounds :=
  treeExtractWith_cost_le hm

/-- Binding-forking extractor for the final masked layer: samples round 1 from `first`, then
composes round-2 `[3]`-tree extraction and `collideRelaxedOpenings` with
`TreeSpecialSound.bindFork` across uniform JL seeds `Ω` (scanning for a second succeeding JL seed:
expected at most `2` sub-extractor calls, up to `|JLSeed|` JL seeds in the worst case) to eliminate
`.jlFail` completely, outputting either a valid `PrincipalRelationWit` (`.inl wit`) or an explicit
`IsEll2MSISSolution` on `crs.matA` (`.inr u`). This `PMF`-level extractor over `InteractiveProver`
is not yet machine/PPT-certified. Kept opaque behind `finalMaskedBindExtract_sound`,
`finalMaskedBindExtract_cost_le`, `finalMaskedBindExtract_expCostE_le`,
`finalMaskedBindExtract_expCost_le`, `finalMaskedBindExtract_prob_ge`, and
`finalMaskedBindExtract_m512_prob_ge`. -/
noncomputable def finalMaskedBindExtract {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) :
    InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin) →
      PMF (Option (PrincipalRelationWit r n ⊕ (Fin n → spec.Ring)) × ℕ)
  | .step _ first next =>
    first.bind fun p =>
      (finalBindRound2Fork crs stmt p.1 next p.2).map fun r => (finalBindMapOut spec r.1, r.2)

private theorem finalMaskedBindExtract_step {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K) (State : Type)
    (first : PMF ((Fin r → Fin fin.κ → spec.Ring) × State))
    (next : State → JLSeed fin.mJl (r * (n * 64)) →
      InteractiveProver (FinalMaskedResp r n)
        [⟨FinalMaskedMsg2 spec r L K fin.κ fin.mJl, LabChallenge⟩]) :
    finalMaskedBindExtract crs stmt (.step State first next) =
      first.bind fun p =>
        (finalBindRound2Fork crs stmt p.1 next p.2).map fun r => (finalBindMapOut spec r.1, r.2) :=
  rfl

/-- Support soundness of `finalMaskedBindExtract`: every `(some res, d)` in the support yields
either a genuine `PrincipalRelationWit` at bound `fin.βExt` (`.inl wit`) or an explicit
`IsEll2MSISSolution` on `crs.matA` of norm at most `fin.msisBound` (`.inr u`), with zero `.jlFail`
branch. -/
theorem finalMaskedBindExtract_sound {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    {res : PrincipalRelationWit r n ⊕ (Fin n → spec.Ring)} {d : ℕ} :
    (some res, d) ∈ (finalMaskedBindExtract crs stmt P).support →
      match res with
      | .inl wit => principalRelation spec { stmt with β := fin.βExt } wit
      | .inr u => IsEll2MSISSolution spec fin.msisBound crs.matA u := by
  intro hm
  cases P with | step State first next =>
  rw [finalMaskedBindExtract_step] at hm
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
  obtain ⟨⟨t, st⟩, _, ⟨o, d'⟩, hbf, hEq⟩ := hm
  obtain ⟨hOpt, _⟩ := Prod.mk.inj hEq
  cases o with
  | none => cases hOpt
  | some raw =>
    have hs := bindFork_sound
      (P := fun Ω sOps => FinalRound2BundleValid crs stmt t Ω sOps)
      (Q := fun sOps =>
        principalRelation spec { stmt with β := fin.βExt }
          ⟨fun i => centerLiftVec spec (sOps i).toVec⟩)
      (R := IsEll2MSISSolution spec fin.msisBound crs.matA)
      (fun Ω r d hr => by
        have h := finalBindRound2Sub_sound crs stmt t next st Ω r d hr
        cases r <;> exact h)
      (fun _ sOps hP hg => hP.2.1 (of_decide_eq_true hg))
      (fun _ _ _ _ _ hP0 _ hP1 _ hc =>
        (collideRelaxedOpenings_sound hP0.1 hP1.1 hc).mono
          (by dsimp only [FinalMaskedParams.msisBound]; omega)) hbf
    cases raw with
    | inl sOps =>
      simp only [finalBindMapOut, Option.map_some, Sum.map_inl, Option.some.injEq] at hOpt
      rw [← hOpt]
      exact hs
    | inr u =>
      simp only [finalBindMapOut, Option.map_some, Sum.map_inr, id_eq, Option.some.injEq] at hOpt
      rw [← hOpt]
      exact hs

/-- Hard worst-case cost cap for `finalMaskedBindExtract`. -/
theorem finalMaskedBindExtract_cost_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    {o : Option (PrincipalRelationWit r n ⊕ (Fin n → spec.Ring))} {d : ℕ}
    (hm : (o, d) ∈ (finalMaskedBindExtract crs stmt P).support) :
    d ≤ maxExtractRuns (finalMaskedRounds spec L K fin) := by
  cases P with | step State first next =>
  rw [finalMaskedBindExtract_step] at hm
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
  obtain ⟨⟨t, st⟩, _, ⟨o', d'⟩, hbf, hEq⟩ := hm
  rw [← (Prod.mk.inj hEq).2]
  exact (bindFork_cost_le (finalBindRound2Sub_cost_le crs stmt t next st) hbf).trans_eq rfl

/-- `ℝ≥0∞`-valued expected run count of `finalMaskedBindExtract` is at most `6` (ruling out
`⊤`). -/
theorem finalMaskedBindExtract_expCostE_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    extExpCostE (finalMaskedBindExtract crs stmt P) ≤ (6 : ℝ≥0∞) := by
  cases P with | step State first next =>
  rw [finalMaskedBindExtract_step, extExpCostE_bind]
  refine tsum_mul_le_of_forall_le first fun p => ?_
  rw [extExpCostE_map_eq]
  have hfin : extExpCostE (finalBindRound2Fork crs stmt p.1 next p.2) ≠ ⊤ :=
    extExpCostE_ne_top fun _ _ hm =>
      bindFork_cost_le (finalBindRound2Sub_cost_le crs stmt p.1 next p.2) hm
  have hreal : extExpCost (finalBindRound2Fork crs stmt p.1 next p.2) ≤ 6 := by
    have hbf := bindFork_expCost_le (finalOpsIsGood fin) collideRelaxedOpenings
      (finalBindRound2Sub_cost_le crs stmt p.1 next p.2)
    have hsub (Ω : JLSeed fin.mJl (r * (n * 64))) :
        extExpCost (finalBindRound2Sub crs stmt p.1 next p.2 Ω) ≤ 3 := by
      have hSubE : extExpCostE (finalBindRound2Sub crs stmt p.1 next p.2 Ω) ≤ (3 : ℝ≥0∞) := by
        simpa only [finalBindRound2Sub, extExpCostE, List.prod_cons, List.prod_nil, mul_one,
          Nat.cast_ofNat] using
          treeExtractWith_expected_runs_ennreal_le (finalRound2Proto crs p.1 Ω) (ks := [3]) rfl
            (fun _ tr2 => finalMaskedExtractOpsRound2 tr2) stmt (next p.2 Ω)
      exact (ENNReal.toReal_mono (by norm_num) hSubE).trans_eq (by norm_num)
    have havg : (𝔼 Ω : JLSeed fin.mJl (r * (n * 64)),
        extExpCost (finalBindRound2Sub crs stmt p.1 next p.2 Ω)) ≤ 3 :=
      (Finset.expect_le_expect fun Ω _ => hsub Ω).trans_eq
        (Finset.expect_const Finset.univ_nonempty _)
    dsimp only [finalBindRound2Fork]
    linarith
  simpa only [ENNReal.ofReal_ofNat] using
    (ENNReal.le_ofReal_iff_toReal_le hfin (by norm_num)).mpr hreal

/-- Real-valued expected run count of `finalMaskedBindExtract` is at most `6` (with finite
`ℝ≥0∞` expected cost bounded by `6` via `finalMaskedBindExtract_expCostE_le` and hard worst-case
cost cap `maxExtractRuns` via `finalMaskedBindExtract_cost_le`, ruling out `⊤`). -/
theorem finalMaskedBindExtract_expCost_le {spec : SplittingRingSpec} {r n L K : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin)) :
    extExpCost (finalMaskedBindExtract crs stmt P) ≤ 6 :=
  (ENNReal.toReal_mono (by norm_num) (finalMaskedBindExtract_expCostE_le crs stmt P)).trans_eq
    (by norm_num)

/-- **Unconditional witness-or-MSIS extraction probability lower bound for
`finalMaskedBindExtract`**: composing round-1 sampling, round-2 `[3]`-tree extraction, and
`collideRelaxedOpenings` via `TreeSpecialSound.bindFork` yields either a genuine
`PrincipalRelationWit` at bound `fin.βExt` or an explicit `IsEll2MSISSolution` on `crs.matA`
(`finalMaskedBindExtract_sound`) with probability at least
`acceptProb - 2 / |LabChallenge| - jlTailBound` and expected cost at most `6`
(`finalMaskedBindExtract_expCostE_le`, `finalMaskedBindExtract_expCost_le`), with zero `.jlFail`
branch and zero non-constructive `∃ u` disjunct. -/
theorem finalMaskedBindExtract_prob_ge {spec : SplittingRingSpec} {r n L K k B₀ : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    {γ δ tA tB : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (htA : 0 < tA) (htB : 0 < tB)
    (hnowrap : 4 * (r * (n * 64)) * B₀ < spec.modulus)
    (hbpLe : (fin.bpSq : ℝ) ≤ (Real.sqrt (fin.mJl / 2) * (fin.βExt : ℝ) / γ) ^ 2)
    (hBp : (Real.sqrt (fin.mJl / 2) * (fin.βExt : ℝ) / γ) ^ 2 ≤ ((k : ℝ) + 1) * (B₀ : ℝ) ^ 2) :
    P.acceptProb ((finalMaskedProto crs).verify stmt) - (2 : ℝ) / Fintype.card LabChallenge -
        max ((∑ j ∈ Finset.range (k + 1), (Nat.choose fin.mJl j : ℝ)) / (2 : ℝ) ^ fin.mJl)
          (rhoHS γ δ tA tB ^ fin.mJl) ≤
      extSuccProb (finalMaskedBindExtract crs stmt P) := by
  classical
  have hβ : 0 < fin.βExt := Nat.pos_of_ne_zero fun h0 => by
    simp only [h0, Nat.cast_zero, mul_zero, zero_div, sq] at hbpLe
    linarith [Nat.cast_pos (α := ℝ).mpr fin.hbp]
  cases P with | step State first next =>
  let X := JLSeed fin.mJl (r * (n * 64))
  let εJL : ℝ := max ((∑ j ∈ Finset.range (k + 1), (Nat.choose fin.mJl j : ℝ)) / (2 : ℝ) ^ fin.mJl)
    (rhoHS γ δ tA tB ^ fin.mJl)
  let err : ℝ := (2 : ℝ) / Fintype.card LabChallenge + εJL
  have herr : 0 ≤ err := add_nonneg (by positivity) (le_max_of_le_left (by positivity))
  rw [sub_sub]
  refine toReal_sub_le_of_le_add_ofReal (PMF.apply_ne_top _ _) herr ?_
  rw [step_run_map_eq first next ((finalMaskedProto crs).verify stmt), finalMaskedBindExtract_step,
    PMF.map_bind]
  refine bind_apply_le_add_const_on_support first true fun p _ => pmf_apply_le_add_ofReal herr ?_
  simp only [PMF.map_comp, Function.comp_def, finalBindMapOut, Option.isSome_map]
  let bad (sOps : Fin r → RelaxedOpening spec n) : Finset X := Finset.univ.filter fun Ω : X =>
    Ω ∈ {Ω | IsJLFailure spec fin.bpSq fin.βExt Ω (fun i => centerLiftVec spec (sOps i).toVec)}
  have hCpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hbf := le_bindFork_prob (finalBindRound2Sub crs stmt p.1 next p.2) (finalOpsIsGood fin)
    collideRelaxedOpenings (P := fun Ω sOps => FinalRound2BundleValid crs stmt p.1 Ω sOps)
    bad (Nat.floor (εJL * (Fintype.card X : ℝ)))
    (fun Ω sOps d hm => finalBindRound2Sub_sound crs stmt p.1 next p.2 Ω (.inl sOps) d hm)
    (fun _ sOps₀ _ _ => by
      have h1 := jlFailure_prob_le spec hγ hδ htA htB hβ hnowrap hbpLe hBp
        (fun i => centerLiftVec spec (sOps₀ i).toVec)
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at h1
      convert Nat.le_floor ((div_le_iff₀ hCpos).mp h1))
    (fun _ _ h0 hbad =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.2.2 (of_decide_eq_false hbad)⟩)
    (fun _ sOps₀ _ sOps₁ _ hbad h1 hnotBad => Option.isSome_iff_ne_none.mpr fun hnone => by
      have hsEq : (fun i => centerLiftVec spec (sOps₁ i).toVec) =
          (fun i => centerLiftVec spec (sOps₀ i).toVec) :=
        funext fun i => by rw [congrFun (collideRelaxedOpenings_eq_none hnone) i]
      exact hnotBad (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hsEq ▸ h1.2.2 (hsEq ▸ of_decide_eq_false hbad)⟩))
  have hBmax : (Nat.floor (εJL * (Fintype.card X : ℝ)) : ℝ) / Fintype.card X ≤ εJL :=
    (div_le_iff₀ hCpos).mpr (Nat.floor_le (by positivity))
  have havg : (𝔼 Ω : X, (next p.2 Ω).acceptProb ((finalRound2Proto crs p.1 Ω).verify stmt)) -
      (2 : ℝ) / Fintype.card LabChallenge ≤
      𝔼 Ω : X, extSuccProb (finalBindRound2Sub crs stmt p.1 next p.2 Ω) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset X)) Finset.univ_nonempty
      ((2 : ℝ) / Fintype.card LabChallenge), ← Finset.expect_sub_distrib]
    exact Finset.expect_le_expect fun Ω _ =>
      round2_treeExtractWith_prob_ge crs stmt p.1 Ω (fun _ tr2 => finalMaskedExtractOpsRound2 tr2)
        (next p.2 Ω)
  rw [toReal_uniformOfFintype_bind_apply]
  change (𝔼 Ω : X, (next p.2 Ω).acceptProb ((finalRound2Proto crs p.1 Ω).verify stmt)) ≤
    extSuccProb (finalBindRound2Fork crs stmt p.1 next p.2) + err
  dsimp only [finalBindRound2Fork, err] at hbf ⊢
  linarith

/-- **Concrete `mJl = 512, γ = 5/2` witness-or-MSIS extraction probability lower bound for
`finalMaskedBindExtract`**: derived directly from `finalMaskedBindExtract_prob_ge` and
`modular_jl_m512_gamma_5_2_bound_lt`, every `some` output is either a valid `PrincipalRelationWit`
or an explicit `IsEll2MSISSolution` on `crs.matA`, with extraction probability at least
`acceptProb - 2 / |LabChallenge| - 1 / 2^180` and expected cost at most `6`
(`finalMaskedBindExtract_expCostE_le`, `finalMaskedBindExtract_expCost_le`). -/
theorem finalMaskedBindExtract_m512_prob_ge {spec : SplittingRingSpec} {r n L K B₀ : ℕ}
    {fin : FinalMaskedParams r n} (crs : FinalMaskedCRS spec fin)
    (stmt : PrincipalRelationStmt spec r n L K)
    (P : InteractiveProver (FinalMaskedResp r n) (finalMaskedRounds spec L K fin))
    (hm : fin.mJl = 512)
    (hnowrap : 4 * (r * (n * 64)) * B₀ < spec.modulus)
    (hbpLe : (fin.bpSq : ℝ) ≤ (Real.sqrt (512 / 2 : ℝ) * (fin.βExt : ℝ) / (5 / 2 : ℝ)) ^ 2)
    (hBp : (Real.sqrt (512 / 2 : ℝ) * (fin.βExt : ℝ) / (5 / 2 : ℝ)) ^ 2 ≤ 41 * (B₀ : ℝ) ^ 2) :
    P.acceptProb ((finalMaskedProto crs).verify stmt) - (2 : ℝ) / Fintype.card LabChallenge -
        1 / (2 : ℝ) ^ 180 ≤
      extSuccProb (finalMaskedBindExtract crs stmt P) := by
  have hbpLe' : (fin.bpSq : ℝ) ≤ (Real.sqrt (fin.mJl / 2) * (fin.βExt : ℝ) / (5 / 2 : ℝ)) ^ 2 := by
    simpa only [hm, Nat.cast_ofNat] using hbpLe
  have hBp' : (Real.sqrt (fin.mJl / 2) * (fin.βExt : ℝ) / (5 / 2 : ℝ)) ^ 2 ≤
      ((40 : ℕ) + 1 : ℝ) * (B₀ : ℝ) ^ 2 := by
    rw [hm, Nat.cast_ofNat]
    exact hBp.trans_eq (by norm_num)
  have hgen := finalMaskedBindExtract_prob_ge (k := 40) (B₀ := B₀) (γ := 5 / 2) (δ := 71 / 100)
    (tA := 33 / 10) (tB := 11 / 10) crs stmt P (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hnowrap hbpLe' hBp'
  rw [hm] at hgen
  linarith [modular_jl_m512_gamma_5_2_bound_lt]

/-! ## 6. Non-Vacuity and Boundary Witnesses over `lab62SplittingSpec` -/

private noncomputable abbrev finalWitnessParams : FinalMaskedParams 1 1 where
  κ := 1
  mJl := 2
  bpSq := 4
  βHon := 1
  βExt := 4
  mask := uniformBoxMaskSpec (FinalMaskIdx 1 1) (2 * 64 * 59) 59 (by norm_num)
  hbp := by omega
  hShift := by simp only [uniformBoxMaskSpec_shiftBound, mul_one, le_rfl]

private noncomputable abbrev finalCompressingParams : FinalMaskedParams 1 2 where
  κ := 1
  mJl := 512
  bpSq := 1024
  βHon := 1
  βExt := 8
  mask := uniformBoxMaskSpec (FinalMaskIdx 1 2) (2 * 128 * 59) 59 (by norm_num)
  hbp := by omega
  hShift := by simp only [uniformBoxMaskSpec_shiftBound, mul_one, le_rfl]

private def halfUnitDenom : Fin 64 → ℤ := fun k => if k = 0 then 2 else 0

private theorem ofIntPoly_halfUnitDenom :
    lab62SplittingSpec.ofIntPoly halfUnitDenom = 2 := by
  ext k
  simp only [SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
    Negacyclic.coeffs_ofNat, halfUnitDenom, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> simp only [Int.cast_ofNat, Int.cast_zero]

private noncomputable def halfUnitOpening : RelaxedOpening lab62SplittingSpec 1 where
  denom := halfUnitDenom
  num := fun p => if p = (0, 0) then 1 else 0
  isUnit_denom := ofIntPoly_halfUnitDenom ▸ lab62SplittingSpec.two_isUnit

private noncomputable abbrev finalCompressingCRS :
    FinalMaskedCRS lab62SplittingSpec finalCompressingParams :=
  ⟨Matrix.of fun _ _ => 1⟩

private noncomputable abbrev finalCompressingStmt :
    PrincipalRelationStmt lab62SplittingSpec 1 2 1 1 :=
  { a := fun _ _ _ => 1, φ := fun _ _ _ => 1, b := fun _ => 2
    a' := fun _ _ _ => 1, φ' := fun _ _ _ => 1, b' := fun _ => 2, β := 1 }

private def finalCompressingWit : PrincipalRelationWit 1 2 :=
  ⟨fun _ p => if p = (0, 0) then 1 else 0⟩

private theorem finalCompressing_accept_gt :
    (3 / 8 : ℝ) < finalCompressingParams.survivalProb ∧
    finalCompressingParams.survivalProb ≤
      (finalMaskedProver finalCompressingCRS finalCompressingStmt finalCompressingWit).acceptProb
        ((finalMaskedProto finalCompressingCRS).verify finalCompressingStmt) := by
  have hw0 : finalCompressingWit.toRing lab62SplittingSpec 0 0 = 1 := by
    ext k
    simp only [PrincipalRelationWit.toRing, liftIntVec, SplittingRingSpec.ofIntPoly,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_one, finalCompressingWit,
      Prod.mk.injEq, true_and, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
  have hw1 : finalCompressingWit.toRing lab62SplittingSpec 0 1 = 0 := by
    ext k
    simp only [PrincipalRelationWit.toRing, liftIntVec, SplittingRingSpec.ofIntPoly,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_zero, Pi.zero_apply,
      finalCompressingWit, ite_eq_right (show ((1 : Fin 2), k) ≠ (0, 0) by simp), Int.cast_zero]
  have hrel : principalRelation lab62SplittingSpec finalCompressingStmt finalCompressingWit :=
    ⟨fun _ => by
       simp only [evalConstraint, evalQuad, evalLin, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
         hw0, hw1, mul_one, mul_zero, add_zero, one_add_one_eq_two],
     fun _ => by
       simp only [evalConstraint, evalQuad, evalLin, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
         hw0, hw1, mul_one, mul_zero, add_zero, one_add_one_eq_two, Negacyclic.coeffs_ofNat,
         Fin.val_zero, ↓reduceIte],
     by
       rw [PrincipalRelationWit.totalEll2Sq, Fin.sum_univ_one, polyVecEll2Sq,
         Finset.sum_eq_single (0, 0) (fun p _ hp => by
           simp only [finalCompressingWit, ite_eq_right hp, zero_pow (by decide : 2 ≠ 0)])
           (fun h => absurd (Finset.mem_univ _) h)]
       norm_num [finalCompressingWit, finalCompressingStmt],
     fun _ p => by
       have hQ : (4096 : ℤ) < lab62SplittingSpec.modulus := by
         exact_mod_cast lab62SplittingSpec.modulus_gt_4096
       by_cases hp : p = (0, 0) <;>
         simp only [finalCompressingWit, hp, ↓reduceIte, abs_one, abs_zero, mul_one, mul_zero] <;>
         omega⟩
  have hab : finalCompressingParams.mask.εAbort < 1 / 2 :=
    uniformBoxMaskSpec_epsAbort_lt_half (FinalMaskIdx 1 2) (by omega)
      (by
        simp only [FinalMaskIdx, Fintype.card_prod, Fintype.card_fin]
        omega)
  have hjl : (3 / 4 : ℝ) ≤ jlSurvivalProb 512 1 1024 :=
    le_trans (by norm_num) (le_max_right _ _)
  exact ⟨by
      dsimp only [FinalMaskedParams.survivalProb, finalCompressingParams]
      nlinarith [le_max_right (0 : ℝ) (1 - finalCompressingParams.mask.εAbort)],
    finalMasked_acceptProb_ge finalCompressingCRS hrel le_rfl⟩

-- Positive completeness and `mJl = 512, γ = 5/2` binding-forking extraction witness over
-- `lab62SplittingSpec` on the strictly compressing `1 × 2` matrix `A = [1, 1]` (`n = 2 > 1 = κ`):
-- proves `1 / 8 < lhs512 ≤ extSuccProb (finalMaskedBindExtract crs stmt P)` with expected cost
-- `≤ 6`, hard cost cap, and support soundness (witness or explicit MSIS, zero `.jlFail` branch).
private example :
    let spec := lab62SplittingSpec
    let fin := finalCompressingParams
    let crs := finalCompressingCRS
    let stmt := finalCompressingStmt
    let P := finalMaskedProver crs stmt finalCompressingWit
    let lhs512 := P.acceptProb ((finalMaskedProto crs).verify stmt) -
      (2 : ℝ) / Fintype.card LabChallenge - 1 / (2 : ℝ) ^ 180
    (0 < fin.survivalProb ∧ fin.survivalProb ≤ P.acceptProb ((finalMaskedProto crs).verify stmt)) ∧
    0 < extSuccProb (finalMaskedProbExtract crs stmt P) ∧
    ((1 / 8 : ℝ) < lhs512 ∧ lhs512 ≤ extSuccProb (finalMaskedBindExtract crs stmt P)) ∧
    extExpCost (finalMaskedBindExtract crs stmt P) ≤ 6 ∧
    (∀ res d, (some res, d) ∈ (finalMaskedBindExtract crs stmt P).support →
      d ≤ maxExtractRuns (finalMaskedRounds spec 1 1 fin) ∧
      match res with
      | .inl w => principalRelation spec { stmt with β := fin.βExt } w
      | .inr u => IsEll2MSISSolution spec fin.msisBound crs.matA u) := by
  intro spec fin crs stmt P lhs512
  obtain ⟨hsurv, hacc⟩ := finalCompressing_accept_gt
  have hC : (16 : ℝ) < Fintype.card LabChallenge := by
    rw [Fintype.card_coe]
    exact_mod_cast lt_trans (by norm_num : 16 < 2 ^ 135) challengeC193114_card.2
  have hke : (2 : ℝ) / Fintype.card LabChallenge < 1 / 8 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)
  have h180 : (1 : ℝ) / (2 : ℝ) ^ 180 < 1 / 8 := by norm_num
  have h512 := finalMaskedBindExtract_m512_prob_ge (B₀ := 8) crs stmt P rfl
    (by have := spec.modulus_gt_4096; omega)
    (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num [fin, finalCompressingParams])
    (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num [fin, finalCompressingParams])
  exact ⟨⟨by linarith, hacc⟩,
    lt_of_lt_of_le (by linarith) (finalMaskedProbExtract_prob_ge crs stmt P),
    ⟨by dsimp only [lhs512]; linarith, h512⟩,
    finalMaskedBindExtract_expCost_le crs stmt P,
    fun res _ hm => ⟨finalMaskedBindExtract_cost_le crs stmt P hm, by
      have hs := finalMaskedBindExtract_sound crs stmt P hm
      cases res <;> exact hs⟩⟩

-- General `finalMaskedBindExtract_prob_ge` witness (`γ = 5/2, δ = 71/100, tA = 33/10, tB = 11/10,
-- k = 0`) on the same compressing `1 × 2` matrix `A = [1, 1]` (`n = 2 > 1 = κ`), reusing
-- `rhoHS_5_2_le`: proves a strictly positive lower bound
-- `1 / 8 < lhsGen ≤ extSuccProb (finalMaskedBindExtract crs stmt P)`.
private example :
    let crs := finalCompressingCRS
    let stmt := finalCompressingStmt
    let P := finalMaskedProver crs stmt finalCompressingWit
    let lhsGen := P.acceptProb ((finalMaskedProto crs).verify stmt) -
      (2 : ℝ) / Fintype.card LabChallenge -
      max ((1 : ℝ) / (2 : ℝ) ^ 512)
        (rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) ^ 512)
    (1 / 8 : ℝ) < lhsGen ∧
    lhsGen ≤ extSuccProb (finalMaskedBindExtract crs stmt P) := by
  intro crs stmt P lhsGen
  obtain ⟨hsurv, hacc⟩ := finalCompressing_accept_gt
  have hC : (16 : ℝ) < Fintype.card LabChallenge := by
    rw [Fintype.card_coe]
    exact_mod_cast lt_trans (by norm_num : 16 < 2 ^ 135) challengeC193114_card.2
  have hke : (2 : ℝ) / Fintype.card LabChallenge < 1 / 8 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 8)).mpr (by linarith)
  have hgen := finalMaskedBindExtract_prob_ge (k := 0) (B₀ := 52) (γ := 5 / 2) (δ := 71 / 100)
    (tA := 33 / 10) (tB := 11 / 10) crs stmt P (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [lab62SplittingSpec_modulus]; decide)
    (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num [finalCompressingParams])
    (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num [finalCompressingParams])
  have hrho : rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) ^ 512 < 1 / 8 :=
    (pow_le_pow_left₀ (le_trans (by positivity) (le_max_left _ _)) rhoHS_5_2_le 512).trans_lt
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 9 ≤ 512)).trans_lt
        (by norm_num))
  have hmax : max ((1 : ℝ) / (2 : ℝ) ^ 512)
      (rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) ^ 512) < 1 / 8 :=
    max_lt (one_div_lt_one_div_of_lt (by norm_num)
      ((by norm_num : (8 : ℝ) < (2 : ℝ) ^ 4).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega : 4 ≤ 512)))) hrho
  dsimp only [finalCompressingParams] at hgen
  rw [show (∑ j ∈ Finset.range (0 + 1), (Nat.choose 512 j : ℝ)) / (2 : ℝ) ^ 512 =
    1 / (2 : ℝ) ^ 512 by norm_num] at hgen
  exact ⟨by dsimp only [lhsGen]; linarith, hgen⟩

-- Explicit short-kernel MSIS witness (`u = ![1, -1]`) on the same compressing `1 × 2` matrix
-- `A = [1, 1]` (`n = 2 > 1 = κ`), confirming `∃ u, IsEll2MSISSolution` holds on `A` while both
-- `finalMaskedBindExtract_*` witnesses above remain strictly positive with zero `∃ u` disjunct.
private example :
    let spec := lab62SplittingSpec
    let fin := finalCompressingParams
    let crs := finalCompressingCRS
    ∃ u, IsEll2MSISSolution spec fin.msisBound crs.matA u := by
  intro spec fin crs
  let v : Fin 2 × Fin 64 → ℤ := fun p => if p = (0, 0) then 1 else if p = (1, 0) then -1 else 0
  have hv0 : liftIntVec spec v 0 = 1 := by
    ext k
    simp only [liftIntVec, SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly,
      Int.coe_castRingHom, Negacyclic.coeffs_one, v, Prod.mk.injEq, true_and,
      show (0 : Fin 2) ≠ 1 by decide, false_and, ↓reduceIte, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
  have hv1 : liftIntVec spec v 1 = -1 := by
    ext k
    simp only [liftIntVec, SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly,
      Int.coe_castRingHom, Negacyclic.coeffs_neg, Negacyclic.coeffs_one, Pi.neg_apply, v,
      Prod.mk.injEq, show (1 : Fin 2) ≠ 0 by decide, false_and, true_and, ↓reduceIte, Fin.ext_iff,
      Fin.val_zero]
    split_ifs <;> simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_zero]
  refine ⟨liftIntVec spec v,
    fun hz => by
      have h0 := congrArg (fun x : Fin 2 → spec.Ring => (x 0).coeffs 0) hz
      simp only [hv0, Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte, Pi.zero_apply,
        Negacyclic.coeffs_zero, one_ne_zero] at h0,
    funext fun _ => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, crs, Matrix.of_apply, hv0, hv1,
        mul_one, mul_neg, add_neg_cancel, Pi.zero_apply],
    v, rfl, ?_⟩
  have h2 : polyVecEll2Sq v = 2 := by
    rw [polyVecEll2Sq, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.sum_eq_single (0 : Fin 64) (fun k _ hk => by
        simp only [v, Prod.mk.injEq, true_and, hk, show (0 : Fin 2) ≠ 1 by decide, false_and,
          ↓reduceIte, zero_pow (by decide : 2 ≠ 0)]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (0 : Fin 64) (fun k _ hk => by
        simp only [v, Prod.mk.injEq, show (1 : Fin 2) ≠ 0 by decide, false_and, true_and, hk,
          ↓reduceIte, zero_pow (by decide : 2 ≠ 0)]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [v, ↓reduceIte, Prod.mk.injEq, show (1 : Fin 2) ≠ 0 by decide, false_and]
    norm_num
  have hrb : 1 ≤ fin.mask.respBound := by
    dsimp only [fin, finalCompressingParams]
    rw [uniformBoxMaskSpec_respBound]
    omega
  have hB : 2 ≤ fin.msisBound := by
    dsimp only [FinalMaskedParams.msisBound, FinalMaskedParams.respL2Bound]
    nlinarith [Nat.zero_le (Nat.sqrt (2 * 64 - 1))]
  rw [h2]
  nlinarith [show (2 : ℤ) ≤ fin.msisBound from by exact_mod_cast hB]

-- Positive `[1, 3]` tree extraction witness over `lab62SplittingSpec` (`A = 1, s = 0, b = 0`):
-- constructs an accepting `[1, 3]` tree `tr` (`tr.AllAccept`), exercises `finalTreeCommit_node`
-- and `finalTreeJLSeed_node`, and proves `finalMaskedExtract` returns `.inl w` with
-- `principalRelation` because `A = 1` rules out `.msisA` and `.jlFail`.
private example :
    let spec := lab62SplittingSpec
    let fin := finalWitnessParams
    let crs : FinalMaskedCRS spec fin := ⟨1⟩
    let stmt : PrincipalRelationStmt spec 1 1 1 1 :=
      { a := fun _ _ _ => 1, φ := fun _ _ _ => 1, b := fun _ => 0
        a' := fun _ _ _ => 1, φ' := fun _ _ _ => 1, b' := fun _ => 0, β := 1 }
    ∃ tr : TranscriptTree (FinalMaskedResp 1 1) (finalMaskedRounds spec 1 1 fin) [1, 3],
      tr.AllAccept ((finalMaskedProto crs).verify stmt) ∧
      ∃ w, finalMaskedExtract fin tr = .inl w ∧
        principalRelation spec { stmt with β := fin.βExt } w := by
  intro spec fin crs stmt
  let wit : PrincipalRelationWit 1 1 := ⟨0⟩
  have hw0 : wit.toRing spec = 0 := funext fun _ => funext fun _ => by
    ext k
    simp only [PrincipalRelationWit.toRing, liftIntVec, SplittingRingSpec.ofIntPoly,
      Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, wit, Pi.zero_apply, Int.cast_zero,
      Negacyclic.coeffs_zero]
  have hrel : principalRelation spec stmt wit :=
    ⟨fun _ => by simp only [evalConstraint, evalQuad, evalLin, hw0, Pi.zero_apply, dotProduct_zero,
        mul_zero, Finset.sum_const_zero, add_zero, stmt],
     fun _ => by simp only [evalConstraint, evalQuad, evalLin, hw0, Pi.zero_apply, dotProduct_zero,
        mul_zero, Finset.sum_const_zero, add_zero, Negacyclic.coeffs_zero, stmt],
     by simp [PrincipalRelationWit.totalEll2Sq, polyVecEll2Sq, wit],
     fun _ _ => by simp [wit]⟩
  obtain ⟨c0, _, c1, _, c2, _, h01, h02, h12⟩ :=
    (Finset.two_lt_card (s := (Finset.univ : Finset LabChallenge))).mp (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact lt_trans (by norm_num : 2 < 2 ^ 135) challengeC193114_card.2)
  let Ω0 : JLSeed 2 (1 * (1 * 64)) := fun _ _ => (false, false)
  have hjl0 : (∑ row : Fin 2, (jlProject spec Ω0 wit.sInt row) ^ 2) ≤ (4 : ℤ) := by
    simp [jlProject, jlMatOfSeed, Ω0, cbd1OfBoolPair]
  obtain ⟨tr, htrT, _, htrAcc⟩ :
      ∃ tr : TranscriptTree (FinalMaskedResp 1 1) (finalMaskedRounds spec 1 1 fin) [1, 3],
        finalTreeCommit tr = finalHonestT crs wit ∧
        finalTreeJLSeed tr = Ω0 ∧
        tr.AllAccept ((finalMaskedProto crs).verify stmt) :=
    ⟨mkFinalTree (finalHonestT crs wit) Ω0
      (.node (finalHonestMsg2 crs stmt wit Ω0 0) ![c0, c1, c2]
        (fun a b hab' => by fin_cases a <;> fin_cases b <;> simp_all)
        fun a => .leaf (some (finalMaskedShift (![c0, c1, c2] a) wit.sInt))),
      finalTreeCommit_node _ _ _ _, finalTreeJLSeed_node _ _ _ _, by
      intro _ a
      exact @decide_eq_true _ (Classical.propDecidable _)
        (finalMasked_honest_check crs hrel Ω0 hjl0 0
          (finalMaskedShift (![c0, c1, c2] a) wit.sInt) (![c0, c1, c2] a) (zero_add _).symm
          fun ip => (finalMaskedShift_abs_le fin (![c0, c1, c2] a) hrel.2.2.1 ip).trans
            (by norm_num [fin, finalWitnessParams]))⟩
  refine ⟨tr, htrAcc, ?_⟩
  have hs := finalMaskedExtract_sound crs stmt tr htrAcc
  cases hx : finalMaskedExtract fin tr with
  | inl w => exact ⟨w, rfl, by rwa [hx] at hs⟩
  | inr brk =>
    rw [hx] at hs
    cases brk with
    | msisA u => exact (hs.1 (Matrix.one_mulVec u ▸ hs.2.1)).elim
    | jlFail t' Ω' sOps sInt =>
      rcases hs with ⟨_, _, hv, rfl, _, hbig, _⟩
      have hv0 : liftIntVec spec (sOps 0).num = 0 := by
        simpa only [htrT, crs, finalHonestT, Matrix.one_mulVec, hw0, Pi.zero_apply, smul_zero]
          using (hv 0).2.2
      have hvec : (sOps 0).toVec = 0 := funext fun col => (sOps 0).isUnit_denom.mul_left_cancel
        (by simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero] using
          congrFun ((sOps 0).denom_smul_toVec.trans hv0) col)
      rw [Fin.sum_univ_one] at hbig
      dsimp only at hbig
      rw [hvec] at hbig
      exact absurd hbig (by simp [polyVecEll2Sq, centerLiftVec])

-- Boundary witness over `lab62SplittingSpec`: `halfUnitOpening` (`2⁻¹ • e₀`) genuinely satisfies
-- `FinalMaskedBreak.Valid crs tBogus Ω₀` at its own `(tBogus, Ω₀)`, demonstrating non-vacuity of
-- the negative anchoring test below.
private example :
    let spec := lab62SplittingSpec
    let fin := finalWitnessParams
    let crs : FinalMaskedCRS spec fin := ⟨1⟩
    let sOps : Fin 1 → RelaxedOpening spec 1 := fun _ => halfUnitOpening
    let tBogus : Fin 1 → Fin 1 → spec.Ring := fun i => crs.matA *ᵥ (sOps i).toVec
    let sInt : Fin 1 → Fin 1 × Fin 64 → ℤ := fun i => centerLiftVec spec (sOps i).toVec
    let Ω₀ : JLSeed 2 (1 * (1 * 64)) := fun _ _ => (false, false)
    (FinalMaskedBreak.jlFail tBogus Ω₀ sOps sInt).Valid crs tBogus Ω₀ := by
  intro spec fin crs sOps tBogus sInt Ω₀
  have hopV : ∀ i : Fin 1, (sOps i).Valid crs.matA (tBogus i) 118 (2 * fin.respL2Bound) :=
    fun i => ⟨by decide, by
      have h1 : polyVecEll2Sq (sOps i).num = 1 := by decide
      have hrb : 1 ≤ fin.mask.respBound := by
        dsimp only [fin, finalWitnessParams]
        rw [uniformBoxMaskSpec_respBound]
        omega
      have hpos : 1 ≤ 2 * fin.respL2Bound := by
        dsimp only [FinalMaskedParams.respL2Bound]
        nlinarith [Nat.zero_le (Nat.sqrt (1 * 64 - 1))]
      rw [h1]
      exact one_le_pow₀ (by exact_mod_cast hpos),
      by simp only [crs, tBogus, Matrix.one_mulVec, (sOps i).denom_smul_toVec]⟩
  have hgt : 4 < |sInt 0 (0, 0)| := by
    by_contra hlt
    have hle := not_lt.mp hlt
    have hmul := congrArg (fun v => (v 0).coeffs 0) (sOps 0).denom_smul_toVec
    rw [show (sOps 0).toVec = liftIntVec spec (sInt 0) from
      (liftIntVec_centerLiftVec spec _).symm] at hmul
    change (spec.ofIntPoly halfUnitDenom * liftIntVec spec (sInt 0) 0).coeffs 0 =
      (liftIntVec spec halfUnitOpening.num 0).coeffs 0 at hmul
    rw [ofIntPoly_halfUnitDenom] at hmul
    simp only [two_mul, Negacyclic.coeffs_add, Pi.add_apply, liftIntVec,
      SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
      halfUnitOpening, ↓reduceIte, Int.cast_one] at hmul
    have hz : (0 : ZMod spec.modulus) = ((2 * sInt 0 (0, 0) - 1 : ℤ) : ZMod spec.modulus) := by
      push_cast
      rw [← sub_eq_zero.mpr hmul]
      ring
    have hQ : (4096 : ℤ) < spec.modulus := by exact_mod_cast spec.modulus_gt_4096
    have hbd : 2 * |2 * sInt 0 (0, 0) - 1| ≤ (spec.modulus : ℤ) := by
      rcases abs_cases (sInt 0 (0, 0)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (2 * sInt 0 (0, 0) - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hv := spec.valMinAbs_eq_of_zmod_eq hz hbd
    rw [ZMod.valMinAbs_zero] at hv
    omega
  have hsq : (4 : ℤ) ^ 2 < sInt 0 (0, 0) ^ 2 := by
    rw [← sq_abs (sInt 0 (0, 0))]
    exact pow_lt_pow_left₀ hgt (by norm_num) (by decide)
  have hbig : (4 : ℤ) ^ 2 < ∑ i : Fin 1, polyVecEll2Sq (sInt i) :=
    lt_of_lt_of_le hsq (by
      rw [Fin.sum_univ_one]
      exact Finset.single_le_sum (fun q _ => sq_nonneg (sInt 0 q)) (Finset.mem_univ (0, 0)))
  refine ⟨rfl, rfl, hopV, rfl, fun i p => centerLiftVec_centered spec (sOps i).toVec p, hbig, ?_⟩
  simp [jlProject, jlMatOfSeed, Ω₀, cbd1OfBoolPair, fin]

-- Negative witness over `lab62SplittingSpec`: a `.jlFail` with mismatched commitment
-- `tBogus ≠ tHon` or mismatched verifier JL challenge `Ω₀ ≠ Ω₁` fails `FinalMaskedBreak.Valid`
-- and cannot be emitted by `finalMaskedExtract` (`finalMaskedExtract_jlFail_eq`).
private example :
    let spec := lab62SplittingSpec
    let fin := finalWitnessParams
    let crs : FinalMaskedCRS spec fin := ⟨1⟩
    let sOps : Fin 1 → RelaxedOpening spec 1 := fun _ => halfUnitOpening
    let tBogus : Fin 1 → Fin 1 → spec.Ring := fun i => crs.matA *ᵥ (sOps i).toVec
    let tHon : Fin 1 → Fin 1 → spec.Ring := fun _ _ => 1
    let sInt : Fin 1 → Fin 1 × Fin 64 → ℤ := fun i => centerLiftVec spec (sOps i).toVec
    let Ω₀ : JLSeed 2 (1 * (1 * 64)) := fun _ _ => (false, false)
    let Ω₁ : JLSeed 2 (1 * (1 * 64)) := fun _ _ => (true, false)
    let brk := FinalMaskedBreak.jlFail tBogus Ω₀ sOps sInt
    ¬ brk.Valid crs tHon Ω₀ ∧
    ¬ brk.Valid crs tBogus Ω₁ ∧
    (∀ tr : TranscriptTree (FinalMaskedResp 1 1) (finalMaskedRounds spec 1 1 fin) [1, 3],
      finalTreeCommit tr = tHon → finalMaskedExtract fin tr ≠ .inr brk) ∧
    (∀ tr : TranscriptTree (FinalMaskedResp 1 1) (finalMaskedRounds spec 1 1 fin) [1, 3],
      finalTreeJLSeed tr = Ω₁ → finalMaskedExtract fin tr ≠ .inr brk) := by
  intro spec fin crs sOps tBogus tHon sInt Ω₀ Ω₁ brk
  have htNe : tBogus ≠ tHon := fun he => by
    have hmul := congrArg (fun v => (v 0).coeffs 0) (sOps 0).denom_smul_toVec
    have h0 := congrFun he 0
    dsimp only [crs, tBogus] at h0
    rw [Matrix.one_mulVec] at h0
    rw [h0] at hmul
    change (spec.ofIntPoly halfUnitDenom * tHon 0 0).coeffs 0 =
      (liftIntVec spec halfUnitOpening.num 0).coeffs 0 at hmul
    rw [ofIntPoly_halfUnitDenom] at hmul
    simp only [tHon, mul_one, Negacyclic.coeffs_ofNat, Fin.val_zero, liftIntVec,
      SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
      halfUnitOpening, ↓reduceIte, Int.cast_one] at hmul
    have h1 := congrArg (· - (1 : ZMod spec.modulus)) hmul
    rw [show (2 : ZMod spec.modulus) - 1 = 1 by ring, sub_self] at h1
    exact one_ne_zero h1
  have hΩNe : Ω₀ ≠ Ω₁ := fun he =>
    Bool.false_ne_true (congrArg Prod.fst (congrFun (congrFun he 0) 0))
  exact ⟨fun h => htNe h.1, fun h => hΩNe h.2.1,
    fun tr htr hext => htNe ((finalMaskedExtract_jlFail_eq hext).1.trans htr),
    fun tr htr hext => hΩNe ((finalMaskedExtract_jlFail_eq hext).2.1.trans htr)⟩

-- Constructive collision witness over `lab62SplittingSpec`: two disagreeing relaxed openings of
-- `t = 0` under `A = 0` make `collideRelaxedOpenings` output `some u` with `IsEll2MSISSolution`.
private example :
    let fin := finalWitnessParams
    let op₀ : RelaxedOpening lab62SplittingSpec 1 :=
      { halfUnitOpening with num := 0 }
    let op₁ : RelaxedOpening lab62SplittingSpec 1 := halfUnitOpening
    ∃ u, collideRelaxedOpenings (r := 1) (fun _ => op₀) (fun _ => op₁) = some u ∧
      IsEll2MSISSolution lab62SplittingSpec fin.msisBound
        (0 : Matrix (Fin 1) (Fin 1) lab62SplittingSpec.Ring) u := by
  intro fin op₀ op₁
  have hcol : (collideRelaxedOpenings (r := 1) (fun _ => op₀) (fun _ => op₁)).isSome = true := by
    rw [Option.isSome_iff_ne_none]
    intro hnone
    have heq := congrFun (collideRelaxedOpenings_eq_none hnone) 0
    have hnum : liftIntVec lab62SplittingSpec op₁.num = liftIntVec lab62SplittingSpec op₀.num := by
      rw [← op₁.denom_smul_toVec, ← op₀.denom_smul_toVec, heq]
    have hc0 := congrArg (fun v => (v 0).coeffs 0) hnum
    simp only [liftIntVec, SplittingRingSpec.ofIntPoly, Negacyclic.coeffs_mapPoly,
      Int.coe_castRingHom, op₁, op₀, halfUnitOpening, Pi.zero_apply, ↓reduceIte, Int.cast_one,
      Int.cast_zero, one_ne_zero] at hc0
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hcol
  have hrb : 1 ≤ fin.mask.respBound := by
    dsimp only [fin, finalWitnessParams]
    rw [uniformBoxMaskSpec_respBound]
    omega
  have hpos : 1 ≤ 2 * fin.respL2Bound := by
    dsimp only [FinalMaskedParams.respL2Bound]
    nlinarith [Nat.zero_le (Nat.sqrt (1 * 64 - 1))]
  have hv₀ : op₀.Valid (0 : Matrix (Fin 1) (Fin 1) lab62SplittingSpec.Ring) 0 118
      (2 * fin.respL2Bound) :=
    ⟨by decide, by
      have h0 : polyVecEll2Sq op₀.num = 0 := by decide
      rw [h0]
      exact sq_nonneg _,
      by simp only [Matrix.zero_mulVec, smul_zero]⟩
  have hv₁ : op₁.Valid (0 : Matrix (Fin 1) (Fin 1) lab62SplittingSpec.Ring) 0 118
      (2 * fin.respL2Bound) :=
    ⟨by decide, by
      have h1 : polyVecEll2Sq op₁.num = 1 := by decide
      rw [h1]
      exact one_le_pow₀ (by exact_mod_cast hpos),
      by simp only [Matrix.zero_mulVec, smul_zero]⟩
  exact ⟨u, hu,
    (collideRelaxedOpenings_sound (t := fun _ => 0) (fun _ => hv₀) (fun _ => hv₁) hu).mono
      (by dsimp only [FinalMaskedParams.msisBound]; omega)⟩

end Cslib.Crypto.Protocols.Labrador
