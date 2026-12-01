/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.PRGLeafSeparation
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Guessing.Leakage
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Probability.PMF.Uniform

/-!
# Chosen-witness identification and unbounded PRG-leaf soundness

Chosen-witness exact-opening recovery and unbounded-extractor soundness are different goals. For a
fixed satisfiable statement an extractor can return any one valid witness as a constant,
independently of the proof. This need not identify the witness actually chosen by the prover. Nor
does uniqueness of a preimage imply efficient inversion.

## Main definitions

* `exactOpeningGame`: a hidden-bit game in which the extractor sees the trace, statement and proof.
* `prgProverView`: joint `(trace, proof)` distribution of `prgLeafProver` run from empty oracle
  tables against `voleithMemoize`.
* `PRGTargetList`: record holding one shared `iv` and `Qout` submitted tweak/image target pairs.
* `prgAmbiguous`, `prgBatchAmbiguous`: two-distinct-key ambiguity at a single target and
  existentially across the entire submitted `PRGTargetList`.
* `almostInjectiveBadProb`: finite analogue of [BaumEtAl2026FAESTer], Definition 27 (printed p. 18).
  The adversary outputs one IV and a fixed-length list of tweak/image pairs, not preimages.
* `prgPreimage`, `prgCanonicalRows`, `prgUnboundedWitness`: choose a preimage if one exists,
  expand its seed output, and decode the corrected sum. A missing image has candidate row zero.
* `prgTargetsOfFS`: extract the fixed-length `PRGTargetList` from a pre-challenge FS request.
* `prgResponseProof`: attach challenge-dependent leaf openings to a fixed pre-challenge FS request.
* `prgUnboundedFailureGame`: sample the whole FS request before an independent challenge, then
  allow randomized, challenge-dependent openings (verified via `prgVerifyAt` from
  `PRGLeafSeparation`). No postchallenge change to the request is made.

## Main results

* `exactOpening_half_bounds`: equal visible distributions give success at most one half and
  failure at least one half for identifying one of two distinct chosen witnesses.
* `prgProverView_eq`: characterizes `prgProverView` as the uniform-challenge pushforward of
  `prgLeafProofOfDelta` with an empty leaf log and single FS entry; consumed by follow-up #7068
  chosen-witness view reductions.
* `prgExactOpening_half_bounds`: specializes `exactOpening_half_bounds` to `prgProverView` when
  prover proofs agree across all challenges (fixed-hidden-index case for injective encodings);
  consumed by #7068 separation witnesses contrasting identification with existential soundness.
* `prgLeafVerify_at_recorded_challenge`: bridges the flat game's `prgVerifyAt` (from
  `PRGLeafSeparation`) to `prgLeafVerify` without modifying oracle logs once the FS cache records
  `(r, z)`, derived from `prgLeafVerify_runWith_of_delta`; consumed by the next #7068 step lifting
  flat soundness to oracle-level Fiat-Shamir verification.
* `prgAccepted_canonical_check`: off ambiguity across the entire submitted list, the ordinary
  verifier's accepted rows are exactly the verifier projection of the canonical rows.
* `prgUnboundedFailure_le`: the flat one-challenge soundness error is at most the finite
  ambiguity probability plus the fixed-row VOLE relation error. This step toward #7068 and
  #4987 is not the full extractable-binding theorem of [BaumEtAl2026FAESTer], Section 3.3,
  Lemma 32 (printed pp. 25–26): no tree hashes, `H4` programming, or multi-commitment oracle game.

## References

* [C. Baum et al., *Shorter, Tighter, FAESTer: Optimizations and Improved (QROM) Analysis for
  VOLE-in-the-Head Signatures* (ePrint 2026/164)][BaumEtAl2026FAESTer], Section 3 (Figure 4, p. 17;
  Definition 27, p. 18) and Section 3.3 (p. 24; Lemmas 32–33, pp. 25–26).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto.FAEST
open scoped ENNReal NNReal

section Recovery

variable {Trace Stmt Proof Wit : Type} [DecidableEq Wit]

/-- A fair hidden bit selects the execution. The extractor receives the complete designated
view and a common statement, and wins only by returning the witness actually selected. -/
@[expose] noncomputable def exactOpeningGame (stmt : Stmt) (w : Bool → Wit)
    (view : Bool → PMF (Trace × Proof)) (ext : Trace → Stmt → Proof → Option Wit) : PMF Bool := do
  let b ← PMF.uniformOfFintype Bool
  let (tr, prf) ← view b
  return decide (ext tr stmt prf = some (w b))

/-- Identification step toward #7068: any extractor on a common visible distribution is correct
for at most one of the two distinct choices per view. This is not an existential knowledge lower
bound, and the statement does not assume that an extractor lacks the public statement. -/
theorem exactOpening_half_bounds (stmt : Stmt) (w : Bool → Wit) (view : Bool → PMF (Trace × Proof))
    (hw : w false ≠ w true) (hv : view false = view true)
    (ext : Trace → Stmt → Proof → Option Wit) :
    exactOpeningGame stmt w view ext true ≤ (2 : ℝ≥0∞)⁻¹ ∧
    (2 : ℝ≥0∞)⁻¹ ≤ exactOpeningGame stmt w view ext false := by
  have hview (b : Bool) : view b = view false := by cases b <;> simp [hv]
  have he : exactOpeningGame stmt w view ext = (view false).bind fun p =>
      (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.pure (ext p.1 stmt p.2)).map fun z => decide (z = some (w b)) := by
    unfold exactOpeningGame
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hview]
    rw [PMF.bind_comm]
    refine congrArg ((view false).bind) (funext fun p => ?_)
    refine congrArg ((PMF.uniformOfFintype Bool).bind) (funext fun b => ?_)
    rw [PMF.pure_map]
  have htrue : exactOpeningGame stmt w view ext true ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [he]
    refine Probability.PMF.bind_apply_le_on_support _ fun p _ => ?_
    refine (Probability.PMF.bind_le_card_mul_of_fiber_subsingleton (PMF.uniformOfFintype Bool)
      (fun _ => ()) (fun _ => PMF.pure (ext p.1 stmt p.2)) (fun b z => z = some (w b))
      (mass := (2 : ℝ≥0∞)⁻¹) (fun b => by simp [PMF.uniformOfFintype_apply]) ?_).trans_eq
      (by simp)
    intro _ z a ha b hb
    cases a <;> cases b <;> simp_all [hw.symm]
  have hsum := Probability.PMF.apply_true_add_apply_false (exactOpeningGame stmt w view ext)
  have hadd : exactOpeningGame stmt w view ext true + (2 : ℝ≥0∞)⁻¹ ≤
      exactOpeningGame stmt w view ext true + exactOpeningGame stmt w view ext false := by
    rw [hsum, ← ENNReal.inv_two_add_inv_two]
    exact add_le_add htrue le_rfl
  exact ⟨htrue, (ENNReal.add_le_add_iff_left (PMF.apply_ne_top _ _)).mp hadd⟩

end Recovery

section ProverView

variable {d sdLen comLen rowLen : ℕ} {Key IV Stmt Msg Chal Wit : Type}
variable [DecidableEq Key] [DecidableEq IV] [DecidableEq Stmt] [DecidableEq Msg]
    [Fintype Chal] [Nonempty Chal]
variable (leaf : Key → IV → Fin (2 ^ d) → LeafOutput sdLen comLen)
    (expand : BitString sdLen → BitString rowLen) (encode : Wit → BitString rowLen)
    (hide : Chal → Fin (2 ^ d))
    (pre : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → Msg)
    (dummy : Key) (iv : IV) (stmt : Stmt)

/-- Run the actual local prover from empty tables. Expose both the full leaf and FS trace as
well as the proof, so an extractor limited to just the leaf trace is also covered. -/
noncomputable def prgProverView (keys : Fin (2 ^ d) → Key) (w : Wit) :
    PMF (VOLEITHTraceState d sdLen comLen rowLen Stmt Key IV Msg Chal ×
      VOLEITHProof d comLen rowLen Key IV Msg) :=
  (ProbOracleComp.runWith voleithMemoize
    (prgLeafProver expand leaf encode hide pre dummy iv keys stmt w) ([], [])).map Prod.swap

/-- The sole hash query fixes the proof; there are no leaf queries. -/
theorem prgProverView_eq (keys : Fin (2 ^ d) → Key) (w : Wit) :
    prgProverView leaf expand encode hide pre dummy iv stmt keys w =
      (PMF.uniformOfFintype Chal).map fun z =>
        let p := prgLeafProofOfDelta expand leaf encode hide pre dummy iv keys w z
        (([], [(p.fsQuery stmt, z)]), p) := by
  unfold prgProverView
  rw [prgLeafProver_runWith_eq_map, PMF.map_comp]
  rfl

/-- Same-statement identification step (#7068): if the two genuine prover proofs agree for
every challenge of the chosen experiment, even seeing both complete query logs cannot identify
the chosen witness with probability above one half. For injective `encode`, `hp` and `hw` force
`hide` to be constant, so this covers only the fixed-hidden-index experiment. Equality at only one
challenge of a larger random challenge space is insufficient. -/
theorem prgExactOpening_half_bounds [DecidableEq Wit]
    (keys : Bool → Fin (2 ^ d) → Key) (w : Bool → Wit) (hw : w false ≠ w true)
    (hp : ∀ z, prgLeafProofOfDelta expand leaf encode hide pre dummy iv (keys false) (w false) z =
      prgLeafProofOfDelta expand leaf encode hide pre dummy iv (keys true) (w true) z)
    (ext : VOLEITHTraceState d sdLen comLen rowLen Stmt Key IV Msg Chal → Stmt →
      VOLEITHProof d comLen rowLen Key IV Msg → Option Wit) :
    let view b := prgProverView leaf expand encode hide pre dummy iv stmt (keys b) (w b)
    exactOpeningGame stmt w view ext true ≤ (2 : ℝ≥0∞)⁻¹ ∧
      (2 : ℝ≥0∞)⁻¹ ≤ exactOpeningGame stmt w view ext false := by
  apply exactOpening_half_bounds _ _ _ hw _ ext
  simp only [prgProverView_eq, hp]

end ProverView

section Ambiguity
variable {Key IV Tweak Image : Type}

/-- Exactly `Qout` submitted tweak/image targets sharing one IV, modeling the adversary output in
[BaumEtAl2026FAESTer], Definition 27 (printed p. 18). -/
structure PRGTargetList (IV Tweak Image : Type) (Qout : ℕ) where
  /-- Common initialization vector shared across all submitted targets. -/
  iv : IV
  /-- Fixed-length list of tweak/image target pairs submitted under `iv`. -/
  targets : Vector (Tweak × Image) Qout

/-- A target is ambiguous if two distinct keys map to it for this IV and tweak. -/
@[expose] def prgAmbiguous (g : Key → IV → Tweak → Image) (iv : IV) (twk : Tweak) (y : Image) :=
  ∃ k k', k ≠ k' ∧ g k iv twk = y ∧ g k' iv twk = y

/-- Existential winning condition over the entire submitted list, not just a hidden index. -/
@[expose] def prgBatchAmbiguous {Qout : ℕ} (g : Key → IV → Tweak → Image)
    (out : PRGTargetList IV Tweak Image Qout) :=
  ∃ j : Fin Qout, prgAmbiguous g out.iv out.targets[j].1 out.targets[j].2

/-- Concrete output-law advantage for one finite key space and output count, following
[BaumEtAl2026FAESTer], Definition 27, printed p. 18. No PPT or negligibility assertion. -/
@[expose] noncomputable def almostInjectiveBadProb {Qout : ℕ}
    (g : Key → IV → Tweak → Image) (A : PMF (PRGTargetList IV Tweak Image Qout)) : ℝ≥0∞ :=
  A.toOuterMeasure {out | prgBatchAmbiguous g out}

/-- Exhaustively select a preimage from the full finite key space, returning `none` outside
its image. No efficient running-time guarantee is intended. -/
noncomputable def prgPreimage [Fintype Key] [DecidableEq Image]
    (g : Key → IV → Tweak → Image) (iv : IV) (twk : Tweak) (y : Image) : Option Key :=
  let candidates := Finset.univ.filter fun k => g k iv twk = y
  if h : candidates.Nonempty then some h.choose else none

/-- Unique-image inversion step: an actual opening is recovered off ambiguity. -/
theorem prgPreimage_eq_of_open [Fintype Key] [DecidableEq Image]
    (g : Key → IV → Tweak → Image) {iv twk y k} (h : g k iv twk = y)
    (hu : ¬prgAmbiguous g iv twk y) : prgPreimage g iv twk y = some k := by
  unfold prgPreimage
  let s := Finset.univ.filter fun j => g j iv twk = y
  have hs : s.Nonempty := ⟨k, by simpa [s] using h⟩
  rw [dite_eq_left hs]
  apply congrArg some
  by_contra hne
  exact hu ⟨_, k, hne, (Finset.mem_filter.mp hs.choose_spec).2, h⟩

/-- Missing images are detected rather than silently treated as keys. -/
theorem prgPreimage_none_iff [Fintype Key] [DecidableEq Image]
    (g : Key → IV → Tweak → Image) (iv : IV) (twk : Tweak) (y : Image) :
    prgPreimage g iv twk y = none ↔ ∀ k, g k iv twk ≠ y := by
  simp [prgPreimage, ← Finset.ne_empty_iff_nonempty, Finset.filter_eq_empty_iff]

end Ambiguity

section FlatGame
variable {d sdLen comLen rowLen : ℕ} {Key IV Stmt Msg Chal Wit Aux : Type}

/-- Extract the fixed-length Definition 27 submission from a pre-challenge FS request. -/
@[expose] def prgTargetsOfFS (r : FSQuery d comLen rowLen Stmt IV Msg) :
    PRGTargetList IV (Fin (2 ^ d)) (BitString comLen) (2 ^ d) :=
  { iv := r.iv, targets := Vector.ofFn fun i => (i, r.coms i) }

variable (leaf : Key → IV → Fin (2 ^ d) → LeafOutput sdLen comLen)
    (expand : BitString sdLen → BitString rowLen)

/-- Fix all candidate rows from public committed data before the challenge: retain the selected
preimage's `seedOut` on success, or use a zero candidate row when no preimage exists. -/
@[expose] noncomputable def prgCanonicalRows [Fintype Key]
    (r : FSQuery d comLen rowLen Stmt IV Msg) : Fin (2 ^ d) → BitString rowLen := fun i =>
  (prgPreimage (fun k v j => (leaf k v j).com) r.iv i (r.coms i)).elim 0
    (fun k => expand (leaf k r.iv i).seedOut)

/-- Unbounded prospective witness for the whole first message. -/
@[expose] noncomputable def prgUnboundedWitness [Fintype Key] (decode : BitString rowLen → Wit)
    (r : FSQuery d comLen rowLen Stmt IV Msg) : Wit :=
  decode (r.dCorr + (FAEST.convertExpandedRows d (prgCanonicalRows leaf expand r)).u)

/-- Only the openings can depend on the challenge, not `stmt`, commitments or corrections. -/
def prgResponseProof (r : FSQuery d comLen rowLen Stmt IV Msg)
    (keys : Fin (2 ^ d) → Key) : VOLEITHProof d comLen rowLen Key IV Msg :=
  ⟨r.iv, r.coms, r.dCorr, r.preMsg, keys⟩

variable (hide : Chal → Fin (2 ^ d))
    (check : Stmt → (Fin d → BitString rowLen) → BitString rowLen → Msg → Chal → Bool)

/-- Execution step: answering the actual `prgLeafVerify` hash query with `z` agrees with the
fixed-challenge verifier `prgVerifyAt` from `PRGLeafSeparation` and does not change either oracle
log. -/
theorem prgLeafVerify_at_recorded_challenge [DecidableEq Stmt] [DecidableEq IV] [DecidableEq Msg]
    [DecidableEq Key] [Fintype Chal] [Nonempty Chal] (r : FSQuery d comLen rowLen Stmt IV Msg)
    (z : Chal) (keys : Fin (2 ^ d) → Key) (tr : LeafTrace d sdLen comLen Key IV) :
    ProbOracleComp.runWith voleithMemoize
        (prgLeafVerify expand leaf hide check r.stmt (prgResponseProof r keys)) (tr, [(r, z)]) =
      PMF.pure (prgVerifyAt expand leaf hide check r z keys, tr, [(r, z)]) :=
  prgLeafVerify_runWith_of_delta expand leaf hide check r.stmt (prgResponseProof r keys)
    tr [(r, z)] z (by change List.lookup r [(r, z)] = some z; simp)

/-- Soundness step: on a nonambiguous batch, every *opened* coordinate passing its check must
agree with the fixed canonical row. The hidden coordinate is unnecessary for this equality. -/
theorem prgAccepted_canonical_check [Fintype Key] (r : FSQuery d comLen rowLen Stmt IV Msg)
    (z : Chal) (keys : Fin (2 ^ d) → Key)
    (hgood : ¬prgBatchAmbiguous (fun k v j => (leaf k v j).com) (prgTargetsOfFS r))
    (ha : prgVerifyAt expand leaf hide check r z keys = true) :
    check r.stmt (FAEST.convertExpandedRows d (FAEST.verifierRows (prgCanonicalRows leaf expand r)
      (hide z))).columns r.dCorr r.preMsg z = true := by
  unfold prgVerifyAt prgLeafOpenRows at ha
  split_ifs at ha with hopen
  · have he : (fun i : Fin (2 ^ d) => if i = 0 then 0 else
        expand (leaf (keys (FAEST.xorIndex i (hide z))) r.iv (FAEST.xorIndex i (hide z))).seedOut) =
        FAEST.verifierRows (prgCanonicalRows leaf expand r) (hide z) := by
      funext i
      by_cases hi : i = 0
      · simp [hi, FAEST.verifierRows]
      · let j := FAEST.xorIndex i (hide z)
        have hu : ¬prgAmbiguous (fun k v i => (leaf k v i).com) r.iv j (r.coms j) := by
          intro hamb
          exact hgood ⟨j, by simpa [prgTargetsOfFS] using hamb⟩
        have hk := prgPreimage_eq_of_open _ ((hopen i).resolve_left hi) hu
        simp only [FAEST.verifierRows, hi, ↓reduceIte, prgCanonicalRows]
        rw [show FAEST.xorIndex i (hide z) = j from rfl, hk]
        rfl
    simpa only [← he] using ha

/-- Failure in a flat game with an arbitrary joint first-stage law, one independent uniform
challenge, then adversarial randomized openings. -/
@[expose] noncomputable def prgUnboundedFailureGame [Fintype Key] [Fintype Chal] [Nonempty Chal]
    (decode : BitString rowLen → Wit) (rel : Stmt → Wit → Bool) (first : PMF Aux)
    (request : Aux → FSQuery d comLen rowLen Stmt IV Msg)
    (respond : Aux → Chal → PMF (Fin (2 ^ d) → Key)) : PMF Bool := do
  let a ← first
  let r := request a
  let z ← PMF.uniformOfFintype Chal
  let keys ← respond a z
  return prgVerifyAt expand leaf hide check r z keys && !rel r.stmt
    (prgUnboundedWitness leaf expand decode r)

/-- Bounded conditional step toward #7068 and #4987: charge the finite any-target ambiguity
probability plus the underlying fixed-row challenge error. This does not assume the extraction
bound; the submitted list is exactly the actual commitments at all indices. -/
theorem prgUnboundedFailure_le [Fintype Key] [Fintype Chal] [Nonempty Chal]
    (decode : BitString rowLen → Wit) (rel : Stmt → Wit → Bool) {ε : ℝ≥0}
    (hs : VOLEITHSoundnessError decode hide rel check ε) (first : PMF Aux)
    (request : Aux → FSQuery d comLen rowLen Stmt IV Msg)
    (respond : Aux → Chal → PMF (Fin (2 ^ d) → Key)) :
    (prgUnboundedFailureGame leaf expand hide check decode rel first request respond).toOuterMeasure
        {true} ≤ almostInjectiveBadProb (fun k v j => (leaf k v j).com)
          (first.map (prgTargetsOfFS ∘ request)) + ε := by
  classical
  unfold prgUnboundedFailureGame almostInjectiveBadProb
  rw [PMF.toOuterMeasure_map_apply]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  apply Probability.PMF.toOuterMeasure_bind_le_add
  intro a _ hgood
  let r := request a
  let rows := prgCanonicalRows leaf expand r
  let lucky : Set Chal := {z | check r.stmt (FAEST.convertExpandedRows d
    (FAEST.verifierRows rows (hide z))).columns r.dCorr r.preMsg z = true ∧
      rel r.stmt (prgUnboundedWitness leaf expand decode r) = false}
  have hγ : (PMF.uniformOfFintype Chal).toOuterMeasure lucky ≤ ε := by
    by_cases hrel : rel r.stmt (prgUnboundedWitness leaf expand decode r) = false
    · exact (MeasureTheory.measure_mono (s := lucky) (t := {z | check r.stmt
          (FAEST.convertExpandedRows d
          (FAEST.verifierRows rows (hide z))).columns r.dCorr r.preMsg z = true})
          (fun _ h => h.1)).trans (hs r.stmt rows r.dCorr r.preMsg hrel)
    · simp [lucky, hrel]
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ lucky _ 0 ?_).trans (by simpa using hγ)
  intro z _ hz
  apply Probability.PMF.toOuterMeasure_bind_le
  intro keys
  have hh : ¬(prgVerifyAt expand leaf hide check r z keys = true ∧
      rel r.stmt (prgUnboundedWitness leaf expand decode r) = false) :=
    fun h => hz ⟨prgAccepted_canonical_check leaf expand hide check r z keys hgood h.1, h.2⟩
  simpa [r, PMF.toOuterMeasure_pure_apply] using hh

end FlatGame

end Cslib.Crypto.Protocols.VOLE
