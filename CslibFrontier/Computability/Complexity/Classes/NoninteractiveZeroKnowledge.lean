/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.SBP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime -- shake: keep
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel -- shake: keep
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Set.Finite.List

/-!
# Noninteractive statistical and perfect zero knowledge

A common random string is sampled uniformly at the length prescribed for the instance. The
computationally unrestricted prover uses the string and its own randomized distribution (`PMF`) to
send one proof, and a deterministic polynomial-time verifier decides whether it accepts. The
verifier sees the common string and the proof as two consecutive blocks of predetermined lengths,
as for the library's Arthur–Merlin verifier. The fixed-length convention permits padding proofs.

The experiment records the common string, proof and decision together. The instance indexes
the experiment, so it can be omitted from the transcript. Following
[Dixon, Gayen, Pavan and Vinodchandran][DixonGayenPavanVinodchandran2020], Definitions 2.2–2.3,
printed pp. 5–6 (Definition 2.2 sets the proof-system conventions on p. 5 and Definition 2.3 gives
the simulator condition on p. 6), a strict polynomial-time simulator receives only the instance and
outputs either a transcript (`some t`) or failure (`none`, representing `⊥`), failing with
probability at most `1 / 2` on yes-instances. Conditioned on non-failure, perfect zero knowledge
(`PromiseNIPZK`) asks for exact equality with the honest transcript distribution on yes-instances
(enabling non-dyadic distributions such as `1 / n!` or `1 / 3` via rejection sampling), while
statistical zero knowledge (`PromiseNISZK`) allows an error negligible in the encoded instance
length (permitting `≤ 1 / 2` failure probability in `PromiseNISZK` is equivalent to abort-free
statistical simulation via polynomial repetition). Both variants use completeness and soundness
errors at most one third.

A bounded-error problem has a trivial noninteractive proof: the verifier reads the common string
as the coins of the bounded-error solver and the proof is empty, so a simulator sampling the
common string itself reproduces the transcript with zero failure probability
(`Cslib.Complexity.PromiseBPP_subset_PromiseNIPZK`).

## Main definitions

* `Cslib.Complexity.CRSProtocol`: the common-random-string experiment and its proof obligations.
* `Cslib.Complexity.CRSTranscriptSimulator`: a strict polynomial-time optional-transcript sampler,
  with raw law `runRaw` and non-failure-conditioned law `conditioned`.
* `Cslib.Complexity.PromiseNISZK` and `Cslib.Complexity.PromiseNIPZK`: the promise classes.
* `Cslib.Complexity.NISZK` and `Cslib.Complexity.NIPZK`: their language specializations.

## Main results

* `Cslib.Complexity.PromiseNIPZK_subset_PromiseNISZK`, `Cslib.Complexity.NIPZK_subset_NISZK`:
  perfect simulation is statistical simulation.
* `Cslib.Complexity.PromiseBPP_subset_PromiseNIPZK`, `Cslib.Complexity.BPP_subset_NIPZK`:
  `BPP ⊆ NIPZK`, with the common string as the verifier's coins.
* `Cslib.Complexity.PromiseNISZK_subset_PromiseAM`, `Cslib.Complexity.NISZK_subset_AM`:
  `NISZK ⊆ AM`, viewing the common random string as Arthur's coins and the proof as Merlin's
  reply.
* `Cslib.Complexity.NISZK_subset_coAM`, `Cslib.Complexity.NISZK_subset_SigmaP_two`:
  `NISZK ⊆ coAM ⊆ Σ₂ᵖ`, reducing the complement to `StatisticalDifference (2 / 3) (5 / 12)` via
  four-trial simulator retry and [Sahai–Vadhan polarization][SahaiVadhan2003], then applying
  `AM ⊆ Π₂ᵖ` ([Babai1985], [BabaiMoran1988]).
* `Cslib.Complexity.compl_mem_SBP_of_mem_NIPZK`, `Cslib.Complexity.NIPZK_subset_PP`:
  `NIPZK ⊆ coSBP ⊆ PP` ([DixonGayenPavanVinodchandran2020], Theorem 1; [Gill1977]), combining
  four-trial simulator rejection and collision `#P` counts via Cauchy–Schwarz.

## References

* [P. Dixon, S. Gayen, A. Pavan, N. V. Vinodchandran, *Perfect Zero Knowledge: New Upperbounds
  and Relativized Separations*][DixonGayenPavanVinodchandran2020]
* [A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*][SahaiVadhan2003]
* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [J. Gill, *Computational complexity of probabilistic Turing machines*][Gill1977]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Probability
open scoped NNReal ENNReal

variable {α : Type}

/-- The transcript observed at a fixed instance of a common-random-string protocol. -/
structure CRSTranscript where
  /-- The publicly sampled common random string. -/
  commonString : List Bool
  /-- The message sent by the prover. -/
  proof : List Bool
  /-- The verifier's acceptance bit. -/
  accepted : Bool

/-- Encode the framed common string, the framed proof, and the final decision bit. -/
enc_structure encCRSTranscript : CRSTranscript where
  commonString : encBits, proof : encBits, accepted : encBool

/-- A noninteractive proof protocol over one uniform common random string.
The honest prover is computationally unbounded and may sample its proof from an arbitrary discrete
distribution (`PMF`), including non-dyadic distributions. -/
structure CRSProtocol (enc : α ↪ List Bool) where
  /-- The common random string length as a polynomial in the encoded instance length. -/
  commonLength : Polynomial ℕ
  /-- The proof length as a polynomial in the encoded instance length. -/
  proofLength : Polynomial ℕ
  /-- The decision on an instance and the common string concatenated with the proof. -/
  verify : α × List Bool → Bool
  /-- On the permitted input lengths, this certificate gives polynomial time in the instance. -/
  computableInPolyTime_verify : ComputableInPolyTime verify (encProd enc encBits) encBool
  /-- Sample one proof given the instance and the sampled common randomness. -/
  respond : (a : α) → (Fin (commonLength.eval (enc a).length) → Bool) →
    PMF (Fin (proofLength.eval (enc a).length) → Bool)

namespace CRSProtocol

variable {enc : α ↪ List Bool}

/-- Sample the shared coins, then the honest prover's randomized proof, and retain the full
transcript. -/
@[expose] noncomputable def transcript (P : CRSProtocol enc) (a : α) : PMF CRSTranscript :=
  (PMF.uniformOfFintype (Fin (P.commonLength.eval (enc a).length) → Bool)).bind fun common =>
    (P.respond a common).map fun proof =>
      let r := List.ofFn common
      let w := List.ofFn proof
      ⟨r, w, P.verify (a, r ++ w)⟩

/-- The honest experiment accepts yes-instances with probability at least two thirds.
On no-instances at most one third of the shared strings admit any accepting proof. This
soundness condition takes the best possible response separately at each shared string. -/
@[expose] def Solves (P : CRSProtocol enc) (A : PromiseProblem α) : Prop :=
  (∀ a ∈ A.yes, 2 / 3 ≤ ((P.transcript a).map CRSTranscript.accepted) true) ∧
    ∀ a ∈ A.no,
      BoundedErrorAt enc P.commonLength (arthurMerlinSlice enc P.proofLength P.verify) a false

end CRSProtocol

/-- A strict randomized polynomial-time algorithm for emitting an optional transcript (`none`
representing simulator failure `⊥`) from an instance
([DixonGayenPavanVinodchandran2020, Definitions 2.2–2.3, printed pp. 5–6]). -/
structure CRSTranscriptSimulator (enc : α ↪ List Bool) where
  /-- The number of uniformly sampled private bits. -/
  coinLength : Polynomial ℕ
  /-- The optional transcript evaluated on the instance and its private bits (`none` = `⊥`). -/
  sample : α × List Bool → Option CRSTranscript
  /-- The sampler is a native polynomial-time function of the instance and the private bits. -/
  computableInPolyTime_sample :
    ComputableInPolyTime sample (encProd enc encBits) (encSilentOption encCRSTranscript)

/-- The simulator's raw output law (including failure `none`), with only the instance as input. -/
@[expose] noncomputable def CRSTranscriptSimulator.runRaw {enc : α ↪ List Bool}
    (S : CRSTranscriptSimulator enc) (a : α) : PMF (Option CRSTranscript) :=
  (PMF.uniformOfFintype (Fin (S.coinLength.eval (enc a).length) → Bool)).map
    fun r => S.sample (a, List.ofFn r)

/-- The simulator's output law conditioned on non-failure (`Option.isSome`), defined whenever its
failure probability is at most `1 / 2`. -/
noncomputable def CRSTranscriptSimulator.conditioned {enc : α ↪ List Bool}
    (S : CRSTranscriptSimulator enc) (a : α) (habort : S.runRaw a none ≤ 1 / 2) :
    PMF CRSTranscript :=
  ⟨fun t => S.runRaw a (some t) * (1 - S.runRaw a none)⁻¹, by
    have hlt : S.runRaw a none < 1 := habort.trans_lt (by norm_num)
    have hne0 : 1 - S.runRaw a none ≠ 0 := (tsub_pos_iff_lt.mpr hlt).ne'
    have htop : 1 - S.runRaw a none ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hopt : S.runRaw a none + ∑' t, S.runRaw a (some t) = 1 :=
      (tsum_option_eq (S.runRaw a)).symm.trans (S.runRaw a).tsum_coe
    have hsum : ∑' t, S.runRaw a (some t) = 1 - S.runRaw a none := by
      rw [← hopt, ENNReal.add_sub_cancel_left ((S.runRaw a).apply_ne_top none)]
    exact CompleteLattice.summable.hasSum_iff.mpr
      (by rw [ENNReal.tsum_mul_right, hsum, ENNReal.mul_inv_cancel hne0 htop])⟩

@[simp] theorem CRSTranscriptSimulator.conditioned_apply {enc : α ↪ List Bool}
    (S : CRSTranscriptSimulator enc) (a : α) (habort : S.runRaw a none ≤ 1 / 2)
    (t : CRSTranscript) :
    S.conditioned a habort t = S.runRaw a (some t) * (1 - S.runRaw a none)⁻¹ := by rfl

/-- Noninteractive perfect zero knowledge for promise problems
([DixonGayenPavanVinodchandran2020, Definitions 2.2–2.3, printed pp. 5–6]): the simulator fails
(`none`) with probability at most `1 / 2` on yes-instances, and conditioned on non-failure its
output equals the honest transcript distribution. -/
@[expose] def PromiseNIPZK (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {A | ∃ (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc),
    P.Solves A ∧ ∀ a ∈ A.yes, ∃ habort : S.runRaw a none ≤ 1 / 2,
      S.conditioned a habort = P.transcript a}

/-- Noninteractive statistical zero knowledge for promise problems
([DixonGayenPavanVinodchandran2020, Definitions 2.2–2.3, printed pp. 5–6]). One negligible error
bound holds uniformly across all yes-instances of each encoded length; permitting failure
probability at most `1 / 2` is equivalent to abort-free statistical simulation via polynomial
repetition. -/
@[expose] def PromiseNISZK (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {A | ∃ (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) (error : ℕ → ℝ≥0),
    P.Solves A ∧ Cslib.Crypto.Negligible error ∧
      ∀ a ∈ A.yes, ∃ habort : S.runRaw a none ≤ 1 / 2,
        CloseTo (S.conditioned a habort) (P.transcript a) (error (enc a).length)}

/-- Languages with noninteractive perfect zero-knowledge proofs. -/
@[expose] def NIPZK (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseNIPZK enc}

/-- Languages with noninteractive statistical zero-knowledge proofs. -/
@[expose] def NISZK (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseNISZK enc}

/-- Perfect simulation gives statistical simulation with zero error. -/
theorem PromiseNIPZK_subset_PromiseNISZK (enc : α ↪ List Bool) :
    PromiseNIPZK enc ⊆ PromiseNISZK enc := by
  rintro A ⟨P, S, hP, hS⟩
  refine ⟨P, S, fun _ => 0, hP, Cslib.Crypto.negligible_zero, fun a ha => ?_⟩
  obtain ⟨habort, heq⟩ := hS a ha
  exact ⟨habort, by simpa only [heq, ENNReal.coe_zero] using CloseTo.refl (P.transcript a)⟩

/-- Every noninteractive perfect zero-knowledge language is statistically zero knowledge. -/
theorem NIPZK_subset_NISZK (enc : α ↪ List Bool) : NIPZK enc ⊆ NISZK enc :=
  fun _ hA => PromiseNIPZK_subset_PromiseNISZK enc hA

/-- **`PromiseBPP ⊆ PromiseNIPZK`**: the verifier decides alone, reading the common random string
as the coins of a bounded-error solver, and the proof is empty. The simulator samples the
common string itself without failing and outputs the honest transcript, so the simulation is
perfect. This is the standard observation that bounded-error problems have trivial noninteractive
proofs, under the definitions of
[Dixon, Gayen, Pavan and Vinodchandran][DixonGayenPavanVinodchandran2020], Definitions 2.2–2.3. -/
theorem PromiseBPP_subset_PromiseNIPZK (enc : α ↪ List Bool) :
    PromiseBPP enc ⊆ PromiseNIPZK enc := by
  rintro Q ⟨p, V, hV, hQ⟩
  let proof : CRSProtocol enc :=
    { commonLength := p, proofLength := 0, verify := V, computableInPolyTime_verify := hV
      respond := fun _ _ => PMF.pure fun _ => false }
  have hmk : ComputableInPolyTime (fun x : α × List Bool => CRSTranscript.mk x.2 [] (V x))
      (encProd enc encBits) encCRSTranscript := by fun_prop
  let sim : CRSTranscriptSimulator enc :=
    { coinLength := p, sample := fun x => some ⟨x.2, [], V x⟩
      computableInPolyTime_sample :=
        ((OptionEncoding.some (enc₁ := encCRSTranscript)
          (enc := encSilentOption encCRSTranscript)).computableInPolyTime).comp hmk }
  have hreal (a : α) : proof.transcript a =
      (PMF.uniformOfFintype (Fin (p.eval (enc a).length) → Bool)).map
        fun r => ⟨List.ofFn r, [], V (a, List.ofFn r)⟩ := by
    simp only [CRSProtocol.transcript, proof, Polynomial.eval_zero, List.ofFn_zero, List.append_nil]
    exact (congrArg _ (funext fun _ => PMF.pure_map _ _)).trans (PMF.bind_pure_comp _ _)
  have hraw (a : α) : sim.runRaw a = (proof.transcript a).map some := by
    rw [hreal, CRSTranscriptSimulator.runRaw, PMF.map_comp]
    rfl
  refine ⟨proof, sim, ⟨fun a ha => ?_, fun a ha => ?_⟩, fun a _ => ?_⟩
  · rw [hreal, PMF.map_comp, Probability.PMF.uniformOfFintype_map_apply,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, ← mul_div_assoc,
      ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm _ (2 : ℝ≥0∞), mul_comm _ (3 : ℝ≥0∞)]
    exact_mod_cast (hQ a).1 ha
  · exact ((hQ a).2 ha).congr fun r => by simp [arthurMerlinSlice, proof]
  · have hnone : sim.runRaw a none = 0 := by simp [hraw]
    refine ⟨by simp [hnone], ?_⟩
    ext t
    rw [CRSTranscriptSimulator.conditioned_apply, hnone, tsub_zero, inv_one, mul_one, hraw,
      Probability.PMF.map_apply_of_injective _ (Option.some_injective _)]

/-- **`BPP ⊆ NIPZK`**: a bounded-error decider, run on the common random string, is a
noninteractive proof with an empty proof and a perfect simulator. -/
theorem BPP_subset_NIPZK (enc : α ↪ List Bool) : BPP enc ⊆ NIPZK enc :=
  fun _ hA => PromiseBPP_subset_PromiseNIPZK enc hA

/-- **`PromiseNISZK ⊆ PromiseAM`**: viewing the common random string as Arthur's public coin
string and the prover's proof as Merlin's reply yields an Arthur–Merlin protocol for every
promise problem in `PromiseNISZK`. -/
theorem PromiseNISZK_subset_PromiseAM (enc : α ↪ List Bool) :
    PromiseNISZK enc ⊆ PromiseAM enc := by
  rintro A ⟨P, -, -, hSolves, -, -⟩
  refine ⟨P.commonLength, P.proofLength, P.verify, P.computableInPolyTime_verify, fun a =>
    ⟨fun ha => ?_, fun ha => hSolves.2 a ha⟩⟩
  have hacc := hSolves.1 a ha
  set m := P.commonLength.eval (enc a).length
  have htrans : ((P.transcript a).map CRSTranscript.accepted) true =
      ∑ r : Fin m → Bool, (2 ^ m : ℝ≥0∞)⁻¹ *
        ((P.respond a r).map fun proof => P.verify (a, List.ofFn r ++ List.ofFn proof)) true := by
    rw [CRSProtocol.transcript, PMF.map_bind, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, PMF.map_comp]
    rfl
  have hle : ((P.transcript a).map CRSTranscript.accepted) true ≤
      ((Finset.univ.filter fun r : Fin m → Bool =>
        arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = true).card : ℝ≥0∞) /
        (2 ^ m : ℝ≥0∞) := by
    rw [htrans, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = true
    · rw [ite_eq_left hr]
      simpa only [mul_one] using mul_le_mul_right ((P.respond a r).map _ |>.coe_le_one true)
        (2 ^ m : ℝ≥0∞)⁻¹
    · rw [ite_eq_right hr]
      have hzero : ((P.respond a r).map fun proof =>
          P.verify (a, List.ofFn r ++ List.ofFn proof)) true = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.2 fun proof => ?_
        have hfalse : P.verify (a, List.ofFn r ++ List.ofFn proof) ≠ true := fun htrue => by
          apply hr
          simp only [arthurMerlinSlice, decide_eq_true_eq]
          exact ⟨proof, htrue⟩
        rw [ite_eq_right (Ne.symm hfalse)]
      rw [hzero, mul_zero]
  have hdiv : (2 / 3 : ℝ≥0∞) ≤
      ((Finset.univ.filter fun r : Fin m → Bool =>
        arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = true).card : ℝ≥0∞) /
        (2 ^ m : ℝ≥0∞) :=
    hacc.trans hle
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, ← mul_div_assoc,
    ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm _ (2 : ℝ≥0∞),
    mul_comm _ (3 : ℝ≥0∞)] at hdiv
  exact_mod_cast hdiv

/-- **`NISZK ⊆ AM`**: every noninteractive statistical zero-knowledge language admits a
two-message Arthur–Merlin protocol, with the common random string as Arthur's public coins and
the proof as Merlin's message. -/
theorem NISZK_subset_AM (enc : α ↪ List Bool) : NISZK enc ⊆ AM enc := fun _ hA =>
  ofSet_mem_PromiseAM.mp (PromiseNISZK_subset_PromiseAM enc hA)

section RetryAndInclusions

open Cslib Circuits Circuits.Boolean Finset
open scoped Cslib.Probability.PMF

variable {enc : α ↪ List Bool}

/-! ### Shared simulator retry and common-random-string marginal lemmas -/

private def retrySample (S : CRSTranscriptSimulator enc) :
    ℕ → α → List Bool → Option CRSTranscript
  | 0, _, _ => none
  | t + 1, a, u =>
    let c := S.coinLength.eval (enc a).length
    (S.sample (a, u.take c)).elim (retrySample S t a (u.drop c)) some

private theorem retrySample_append (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α)
    {u v : List Bool} (hu : u.length = t * S.coinLength.eval (enc a).length) :
    retrySample S t a (u ++ v) = retrySample S t a u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    have hle : S.coinLength.eval (enc a).length ≤ u.length := by
      rw [hu, Nat.succ_mul]
      omega
    simp only [retrySample, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
    rw [ih (by rw [List.length_drop, hu, Nat.succ_mul]; omega)]

private theorem computableInPolyTime_retrySample (S : CRSTranscriptSimulator enc) :
    ∀ t : ℕ, ComputableInPolyTime (fun p : α × List Bool => retrySample S t p.1 p.2)
      (encProd enc encBits) (encSilentOption encCRSTranscript)
  | 0 => ComputableInPolyTime.const none
  | t + 1 => by
    have hsample := S.computableInPolyTime_sample
    have ih := computableInPolyTime_retrySample S t
    exact ComputableInPolyTime.optionElimWithInput (by polytime) (by polytime)
      ((ComputableInPolyTime.optionSome encCRSTranscript).comp
        (ComputableInPolyTime.snd _ encCRSTranscript))

private def isValidTranscript (P : CRSProtocol enc) (a : α) (t : CRSTranscript) : Bool :=
  decide (t.commonString.length = P.commonLength.eval (enc a).length) &&
    decide (t.proof.length = P.proofLength.eval (enc a).length) &&
      P.verify (a, t.commonString ++ t.proof)

private theorem isValidTranscript_of_mem_support {P : CRSProtocol enc} {a : α}
    {t : CRSTranscript} (ht : t ∈ (P.transcript a).support) :
    isValidTranscript P a t = t.accepted := by
  supp_cases ht [CRSProtocol.transcript] with ⟨common, proof, _, rfl⟩
  simp only [isValidTranscript, List.length_ofFn, decide_true, Bool.true_and]

private theorem arthurMerlinSlice_of_isValid {P : CRSProtocol enc} {a : α}
    {t : CRSTranscript} (hv : isValidTranscript P a t = true) :
    arthurMerlinSlice enc P.proofLength P.verify (a, t.commonString) = true := by
  simp only [isValidTranscript, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨_, hplen⟩, hver⟩ := hv
  simp only [arthurMerlinSlice, decide_eq_true_eq]
  exact ⟨BitString.ofList _ t.proof, by rw [BitString.ofFn_ofList hplen]; exact hver⟩

private theorem runRaw_some_eq (S : CRSTranscriptSimulator enc) (a : α)
    (habort : S.runRaw a none ≤ 1 / 2) (tr : CRSTranscript) :
    S.runRaw a (some tr) = (1 - S.runRaw a none) * S.conditioned a habort tr := by
  have h1q0 : 1 - S.runRaw a none ≠ 0 :=
    (tsub_pos_iff_lt.mpr (habort.trans_lt (by norm_num))).ne'
  have h1qtop : 1 - S.runRaw a none ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  rw [CRSTranscriptSimulator.conditioned_apply, mul_comm (1 - _), mul_assoc,
    ENNReal.inv_mul_cancel h1q0 h1qtop, mul_one]

private theorem pow_four_runRaw_none_le (S : CRSTranscriptSimulator enc) {a : α}
    (habort : S.runRaw a none ≤ 1 / 2) : (S.runRaw a none) ^ 4 ≤ 1 / 16 := by
  calc (S.runRaw a none) ^ 4 ≤ (1 / 2 : ℝ≥0∞) ^ 4 := by gcongr
    _ = 1 / 16 := by
      rw [one_div, one_div, ← ENNReal.inv_pow]
      norm_num

private theorem map_commonString_transcript (P : CRSProtocol enc) (a : α) :
    (P.transcript a).map CRSTranscript.commonString =
      (PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map List.ofFn := by
  dsimp only [CRSProtocol.transcript]
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1 with common : 1
  rw [PMF.map_comp]
  exact PMF.map_const _ (List.ofFn common)

private noncomputable def retryDist (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α) :
    PMF (Option CRSTranscript) :=
  (PMF.uniformOfFintype (BitString (t * S.coinLength.eval (enc a).length))).map
    fun x => retrySample S t a (List.ofFn x)

private theorem retryDist_succ (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α) :
    retryDist S (t + 1) a =
      (S.runRaw a).bind fun o => o.elim (retryDist S t a) (fun tr => PMF.pure (some tr)) := by
  set c := S.coinLength.eval (enc a).length
  have hlen : (t + 1) * c = c + t * c := by ring
  let e : BitString c × BitString (t * c) ≃ BitString ((t + 1) * c) :=
    (Fin.appendEquiv c (t * c)).trans (Equiv.piCongrLeft' _ (finCongr hlen.symm))
  have hrel : retryDist S (t + 1) a =
      (PMF.uniformOfFintype (BitString c × BitString (t * c))).map fun p =>
        retrySample S (t + 1) a (List.ofFn p.1 ++ List.ofFn p.2) := by
    dsimp only [retryDist]
    relabel_uniform ← e with p
    refine congrArg (retrySample S (t + 1) a) ?_
    rw [← List.ofFn_fin_append]
    refine List.ext_getElem (by simp only [List.length_ofFn]; exact hlen) fun i hi _ => ?_
    simp only [List.getElem_ofFn, e, Equiv.trans_apply, Fin.appendEquiv_apply,
      Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply, Fin.cast_mk]
  rw [hrel, ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, CRSTranscriptSimulator.runRaw,
    PMF.bind_map]
  congr 1 with u : 1
  rw [PMF.map_comp]
  have hstep : ∀ v : BitString (t * c), retrySample S (t + 1) a (List.ofFn u ++ List.ofFn v) =
      (S.sample (a, List.ofFn u)).elim (retrySample S t a (List.ofFn v)) some := fun v => by
    simp only [retrySample, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  simp only [Function.comp_def, hstep]
  cases S.sample (a, List.ofFn u) with
  | none => rfl
  | some tr => exact PMF.map_const _ (some tr)

private theorem retryDist_apply_some (S : CRSTranscriptSimulator enc) (a : α)
    (habort : S.runRaw a none ≤ 1 / 2) (t : ℕ) (tr : CRSTranscript) :
    (1 - (S.runRaw a none) ^ t) * S.conditioned a habort tr = retryDist S t a (some tr) := by
  induction t with
  | zero =>
    have h0 : retryDist S 0 a = PMF.pure none := PMF.map_const _ none
    rw [pow_zero, tsub_self, zero_mul, h0, PMF.pure_apply_of_ne _ _ (Option.some_ne_none tr)]
  | succ t ih =>
    rw [retryDist_succ, PMF.bind_apply, tsum_option_eq]
    have hsome : (∑' x : CRSTranscript, S.runRaw a (some x) *
        (Option.elim (some x) (retryDist S t a) (fun y => PMF.pure (some y))) (some tr)) =
        S.runRaw a (some tr) := by
      rw [tsum_eq_single tr]
      · simp only [Option.elim_some, PMF.pure_apply_self, mul_one]
      · intro x hx
        simp only [Option.elim_some,
          PMF.pure_apply_of_ne _ _ ((Option.some_injective _).ne hx.symm), mul_zero]
    rw [Option.elim_none, hsome, ← ih, runRaw_some_eq S a habort tr, ← mul_assoc, ← add_mul]
    congr 1
    have hqle : S.runRaw a none ≤ 1 := habort.trans (by norm_num)
    have hqne : S.runRaw a none ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqle
    have hqt : (S.runRaw a none) ^ t ≤ 1 := pow_le_one₀ zero_le hqle
    have hqt1 : (S.runRaw a none) ^ (t + 1) ≤ 1 := pow_le_one₀ zero_le hqle
    have htop1 : (1 : ℝ≥0∞) - (S.runRaw a none) ^ (t + 1) ≠ ⊤ :=
      ENNReal.sub_ne_top ENNReal.one_ne_top
    have htop2 : S.runRaw a none * (1 - (S.runRaw a none) ^ t) + (1 - S.runRaw a none) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hqne (ENNReal.sub_ne_top ENNReal.one_ne_top),
        ENNReal.sub_ne_top ENNReal.one_ne_top⟩
    rw [← ENNReal.toReal_eq_toReal_iff' htop1 htop2]
    ennreal_to_real
    ring

private theorem closeTo_retryDist (S : CRSTranscriptSimulator enc) (a : α)
    (habort : S.runRaw a none ≤ 1 / 2) (t : ℕ) :
    CloseTo (retryDist S t a) ((S.conditioned a habort).map some) ((S.runRaw a none) ^ t) := by
  refine CloseTo.of_one_sub_mul_le fun o => ?_
  cases o with
  | none =>
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun _ => by simp only [reduceCtorEq, ite_false]),
      mul_zero]
    exact zero_le
  | some tr =>
    rw [Probability.PMF.map_apply_of_injective _ (Option.some_injective _),
      retryDist_apply_some S a habort t tr]

private def retryHitCount (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α)
    (Q : CRSTranscript → Bool) : ℕ :=
  #{u : BitString (t * S.coinLength.eval (enc a).length) |
    (retrySample S t a (List.ofFn u)).elim false Q = true}

private theorem retryHitCount_div_eq (S : CRSTranscriptSimulator enc) (t : ℕ) {a : α}
    (habort : S.runRaw a none ≤ 1 / 2) (Q : CRSTranscript → Bool) :
    (retryHitCount S t a Q : ℝ≥0∞) / (2 ^ (t * S.coinLength.eval (enc a).length) : ℕ) =
      (1 - (S.runRaw a none) ^ t) * (S.conditioned a habort).toOuterMeasure {x | Q x = true} := by
  classical
  have hlhs : (retryDist S t a).toOuterMeasure (some '' {x | Q x = true}) =
      (retryHitCount S t a Q : ℝ≥0∞) / (2 ^ (t * S.coinLength.eval (enc a).length) : ℕ) := by
    rw [retryDist, PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype,
      BitString.card, ← div_eq_mul_inv]
    congr 3
    refine filter_congr fun u _ => ?_
    cases h : retrySample S t a (List.ofFn u) <;>
      simp [Set.mem_preimage, Set.mem_image, h]
  rw [← hlhs, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left,
    tsum_option_eq]
  rw [Set.indicator_of_notMem (show none ∉ some '' {x | Q x = true} from
    fun ⟨_, _, h⟩ => Option.some_ne_none _ h), zero_add]
  congr 1 with tr : 1
  simp only [Set.indicator_apply, Set.mem_image, Option.some.injEq, exists_eq_right,
    Set.mem_ofPred_eq, ← retryDist_apply_some S a habort t tr, mul_ite, mul_zero]

/-! ### `NISZK ⊆ coAM ⊆ Σ₂ᵖ` via statistical difference polarization -/

private def sdConst (b : Bool) : SDInstance :=
  ⟨0, 1, Circuit.oneGate (Op.const b) Fin.elim0, Circuit.oneGate (Op.const false) Fin.elim0⟩

private theorem outputDist_oneGate_const (b : Bool) :
    (Circuit.oneGate (σ := signature) (n := 0) (Op.const b) Fin.elim0).outputDist interpretation =
      PMF.pure (fun _ : Fin 1 => b) := by
  rw [Circuit.outputDist, show (Circuit.oneGate (σ := signature) (n := 0)
    (Op.const b) Fin.elim0).eval interpretation =
    Function.const _ (fun _ : Fin 1 => b) from funext fun _ => funext fun _ => rfl, PMF.map_const]

private theorem distance_sdConst_true : (sdConst true).distance = 1 := by
  dsimp only [SDInstance.distance, sdConst]
  rw [outputDist_oneGate_const, outputDist_oneGate_const, PMF.dist_pure_left,
    PMF.pure_apply_of_ne _ _ (fun h => Bool.false_ne_true (congrFun h 0).symm), ENNReal.toReal_zero,
    sub_zero]

private theorem distance_sdConst_false : (sdConst false).distance = 0 :=
  dist_self _

private def postList (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) : List Bool :=
  let m := P.commonLength.eval (enc a).length
  o.elim (List.replicate (m + 1) false) fun t =>
    if isValidTranscript P a t then true :: t.commonString else List.replicate (m + 1) false

private theorem length_postList (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) :
    (postList P a o).length = P.commonLength.eval (enc a).length + 1 := by
  cases o with
  | none => simp only [postList, Option.elim_none, List.length_replicate]
  | some t =>
    dsimp only [postList, Option.elim_some]
    split_ifs with h
    · simp only [isValidTranscript, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.length_cons, h.1.1]
    · simp only [List.length_replicate]

private theorem computableInPolyTime_postList (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) :
    ComputableInPolyTime (fun p : α × List Bool => postList P p.1 (retrySample S 4 p.1 p.2))
      (encProd enc encBits) encBits := by
  have hfirst := computableInPolyTime_retrySample S 4
  have hver := P.computableInPolyTime_verify
  have hcond : ComputableInPolyTime
      (fun q : (α × List Bool) × CRSTranscript => isValidTranscript P q.1.1 q.2)
      (encProd (encProd enc encBits) encCRSTranscript) encBool := by polytime [isValidTranscript]
  exact ComputableInPolyTime.optionElimWithInput hfirst (by polytime)
    (hcond.ite' (by polytime) (by polytime))

private def postBitString (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) :
    BitString (P.commonLength.eval (enc a).length + 1) :=
  BitString.ofList (P.commonLength.eval (enc a).length + 1) (postList P a o)

private theorem postList_head_true {P : CRSProtocol enc} {a : α} {o : Option CRSTranscript}
    (h : postBitString P a o 0 = true) :
    ∃ t, isValidTranscript P a t = true ∧
      List.ofFn (Fin.tail (postBitString P a o)) = t.commonString := by
  cases o with
  | none => simp [postBitString, BitString.ofList, postList] at h
  | some t =>
    by_cases hv : isValidTranscript P a t = true
    · have hof := BitString.ofFn_ofList (length_postList P a (some t))
      change List.ofFn (postBitString P a (some t)) = postList P a (some t) at hof
      rw [List.ofFn_succ, postList, Option.elim_some, ite_eq_left hv] at hof
      exact ⟨t, hv, (List.cons.inj hof).2⟩
    · simp [postBitString, BitString.ofList, postList, hv] at h

private theorem transcript_map_postBitString_closeTo (P : CRSProtocol enc) {a : α}
    (hacc : 2 / 3 ≤ ((P.transcript a).map CRSTranscript.accepted) true) :
    CloseTo ((P.transcript a).map (fun t => postBitString P a (some t)))
      ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
        (Fin.cons true)) (1 / 3) := by
  let m := P.commonLength.eval (enc a).length
  let f : List Bool → BitString (m + 1) := fun w => BitString.ofList (m + 1) (true :: w)
  have hclose := CloseTo.map_of_bad (P.transcript a) {t | t.accepted = false}
    (fun t => postBitString P a (some t)) (fun t => f t.commonString) fun t ht hnbad => by
      have hval : isValidTranscript P a t = true := by
        rw [isValidTranscript_of_mem_support ht]
        simpa only [Set.mem_ofPred_eq, Bool.not_eq_false] using hnbad
      simp only [postBitString, postList, Option.elim_some, ite_eq_left hval, f]
      rfl
  have hmap : (P.transcript a).map (fun t => f t.commonString) =
      (PMF.uniformOfFintype (BitString m)).map (Fin.cons true) := by
    rw [show (fun t : CRSTranscript => f t.commonString) = f ∘ CRSTranscript.commonString from rfl,
      ← PMF.map_comp, map_commonString_transcript, PMF.map_comp]
    congr 1
    funext common j
    cases j using Fin.cases with
    | zero => rfl
    | succ k => simp [f, BitString.ofList, m, k.isLt]
  rw [hmap] at hclose
  refine hclose.mono ?_
  have hcompl : {t : CRSTranscript | t.accepted = false} = {t | t.accepted = true}ᶜ := by
    ext t
    simp
  rw [hcompl, Probability.PMF.toOuterMeasure_compl, ← Probability.PMF.map_apply_eq_toOuterMeasure]
  have hne : ((P.transcript a).map CRSTranscript.accepted) true ≠ ⊤ := PMF.apply_ne_top _ _
  have hle1 : ((P.transcript a).map CRSTranscript.accepted) true ≤ 1 := PMF.coe_le_one _ _
  ennreal_to_real at hacc ⊢
  linarith

private theorem dist_le_of_yes (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    {ε : ℝ≥0} (hacc : 2 / 3 ≤ ((P.transcript a).map CRSTranscript.accepted) true)
    (habort : S.runRaw a none ≤ 1 / 2)
    (hsim : CloseTo (S.conditioned a habort) (P.transcript a) ε)
    (hε : (ε : ℝ) ≤ 1 / 48) :
    dist ((retryDist S 4 a).map (postBitString P a))
      ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
        (Fin.cons true)) ≤ 5 / 12 := by
  refine (closeTo_ofReal_iff_dist_le (by norm_num)).mp ?_
  have h1 := ((closeTo_retryDist S a habort 4).mono (pow_four_runRaw_none_le S habort)).map
    (postBitString P a)
  have hε' : (ε : ℝ≥0∞) ≤ 1 / 48 := by
    ennreal_to_real
    exact hε
  have h2 : CloseTo (((S.conditioned a habort).map some).map (postBitString P a))
      ((P.transcript a).map (fun t => postBitString P a (some t))) (1 / 48) := by
    simpa only [PMF.map_comp, Function.comp_def] using
      ((hsim.map some).mono hε').map (postBitString P a)
  game_trans using [h1, h2, transcript_map_postBitString_closeTo P hacc]
  ennreal_to_real
  norm_num

private theorem le_dist_of_no (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (hsound : BoundedErrorAt enc P.commonLength (arthurMerlinSlice enc P.proofLength P.verify)
      a false) :
    (2 / 3 : ℝ) ≤
      dist ((retryDist S 4 a).map (postBitString P a))
        ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
          (Fin.cons true)) := by
  classical
  let m := P.commonLength.eval (enc a).length
  let GoodY : BitString (m + 1) → Prop :=
    fun y => y 0 = true → arthurMerlinSlice enc P.proofLength P.verify
      (a, List.ofFn (Fin.tail y)) = true
  have hsupp : ∀ y ∈ ((retryDist S 4 a).map (postBitString P a)).support, GoodY y := by
    intro y hy hhead
    obtain ⟨o, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨t, hv, htail⟩ := postList_head_true hhead
    rw [htail]
    exact arthurMerlinSlice_of_isValid hv
  have hbound := (closeTo_iff_ofReal_dist_le.mpr (le_refl (ENNReal.ofReal
    (dist ((retryDist S 4 a).map (postBitString P a))
      ((PMF.uniformOfFintype (BitString m)).map (Fin.cons true)))))).symm
  have hbound := hbound.toOuterMeasure_not_le_of_support hsupp
  have hunif : (2 / 3 : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (BitString m)).map (Fin.cons true)).toOuterMeasure {y | ¬GoodY y} := by
    rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype,
      BitString.card, ← div_eq_mul_inv]
    have hfilt : (univ.filter fun r : BitString m => r ∈ Fin.cons true ⁻¹' {y | ¬GoodY y}) =
        univ.filter fun r : BitString m =>
          arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = false := by
      refine filter_congr fun r _ => ?_
      simp [GoodY]
    rw [hfilt]
    have hreal : (2 : ℝ) * (2 ^ m : ℕ) ≤ 3 * (univ.filter fun r : BitString m =>
        arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = false).card := by
      exact_mod_cast hsound
    ennreal_to_real
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hle := hunif.trans hbound
  ennreal_to_real at hle
  exact hle

private theorem outputDist_simCircuit (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (a : α) (C : Circuit signature (4 * S.coinLength.eval (enc a).length +
      P.commonLength.eval (enc a).length) (P.commonLength.eval (enc a).length + 1))
    (heval : ∀ x j, C.eval interpretation x j =
      (postList P a (retrySample S 4 a (List.ofFn x))).getD j.val false) :
    C.outputDist interpretation = (retryDist S 4 a).map (postBitString P a) := by
  rw [Circuit.outputDist]
  conv_rhs =>
    rw [retryDist, PMF.map_comp, ← Probability.PMF.uniformOfFintype_prod_map_fst
      (β := BitString (P.commonLength.eval (enc a).length)), PMF.map_comp]
  relabel_uniform ← (Fin.appendEquiv (4 * S.coinLength.eval (enc a).length)
    (P.commonLength.eval (enc a).length)) with p
  funext j
  rw [heval, show List.ofFn ((Fin.appendEquiv _ _) p) = List.ofFn p.1 ++ List.ofFn p.2 from
    List.ofFn_fin_append p.1 p.2, retrySample_append S 4 a List.length_ofFn]
  rfl

private theorem outputDist_unifCircuit (c m : ℕ)
    (C : Circuit signature (4 * c + m) (m + 1))
    (heval : ∀ x j, C.eval interpretation x j =
      (true :: (List.ofFn x).drop (4 * c)).getD j.val false) :
    C.outputDist interpretation =
      (PMF.uniformOfFintype (BitString m)).map (Fin.cons true) := by
  rw [Circuit.outputDist]
  conv_rhs =>
    rw [← Probability.PMF.uniformOfFintype_prod_map_snd (α := BitString (4 * c)), PMF.map_comp]
  relabel_uniform ← (Fin.appendEquiv (4 * c) m) with p
  funext j
  rw [heval, show List.ofFn ((Fin.appendEquiv (4 * c) m) p) = List.ofFn p.1 ++ List.ofFn p.2 from
    List.ofFn_fin_append p.1 p.2, List.drop_left' List.length_ofFn]
  cases j using Fin.cases with
  | zero => rfl
  | succ k => simp [k.isLt]

private theorem compl_mem_ReducibleToSD_of_mem_NISZK {A : Set α} (hA : A ∈ NISZK enc) :
    Aᶜ ∈ ReducibleToSD enc := by
  classical
  obtain ⟨P, S, error, ⟨hcomp, hsound⟩, hneg, hsim⟩ := hA
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (hneg.eventually_le_inv_polynomial (p := fun _ => 48) (by fun_prop) fun _ => by decide)
  have hshortFin : {a : α | (enc a).length < n₀ ∧ a ∉ A}.Finite :=
    ((List.finite_length_lt Bool n₀).preimage enc.injective.injOn).subset fun _ h => h.1
  let shortList : List (List Bool) := hshortFin.toFinset.toList.map enc
  let N (a : α) : ℕ := 4 * S.coinLength.eval (enc a).length + P.commonLength.eval (enc a).length
  let M (a : α) : ℕ := P.commonLength.eval (enc a).length + 1
  have hN : ComputableInPolyTime N enc encUnary := by polytime
  have hM : ComputableInPolyTime M enc encUnary := by polytime
  obtain ⟨C₁, hC₁code, hC₁eval⟩ :=
    CircuitValue.exists_uniformCircuitFamily hN hM (computableInPolyTime_postList P S)
  obtain ⟨C₂, hC₂code, hC₂eval⟩ := CircuitValue.exists_uniformCircuitFamily hN hM
    (by polytime : ComputableInPolyTime
      (fun p : α × List Bool => true :: p.2.drop (4 * S.coinLength.eval (enc p.1).length))
      (encProd enc encBits) encBits)
  let mainInst (a : α) : SDInstance := ⟨N a, M a, C₁ a, C₂ a⟩
  let red (a : α) : SDInstance :=
    if decide ((enc a).length < n₀) then sdConst (decide (enc a ∈ shortList)) else mainInst a
  have hred : ComputableInPolyTime red enc encSDInstance := by
    have hmain : ComputableInPolyTime mainInst enc encSDInstance :=
      (by polytime : ComputableInPolyTime (fun a => ((N a, M a), ((C₁ a).code, (C₂ a).code)))
        enc (encProd (encProd encUnary encUnary) (encProd encCode encCode))).of_enc_eq
        fun a => encSDInstance_apply (mainInst a)
    have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits := .of_eq fun _ => rfl
    exact (by polytime : ComputableInPolyTime (fun a => decide ((enc a).length < n₀))
        enc encBool).ite' ((ComputableInPolyTime.of_finite sdConst).comp (by fun_prop)) hmain
  have hmem_short (a : α) (hlt : (enc a).length < n₀) : enc a ∈ shortList ↔ a ∉ A := by
    simp only [shortList, List.mem_map, Set.Finite.mem_toFinset, Finset.mem_toList,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨b, hb, heq⟩ => enc.injective heq ▸ hb.2, fun ha => ⟨a, ⟨hlt, ha⟩, rfl⟩⟩
  have hdist_main (a : α) (hlt : ¬(enc a).length < n₀) :
      (red a).distance = dist ((retryDist S 4 a).map (postBitString P a))
        ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
          (Fin.cons true)) := by
    rw [show red a = mainInst a from ite_eq_right (by simpa only [decide_eq_true_eq] using hlt)]
    dsimp only [SDInstance.distance, mainInst]
    rw [outputDist_simCircuit P S a (C₁ a) (hC₁eval a),
      outputDist_unifCircuit _ _ (C₂ a) (hC₂eval a)]
  refine (mem_PromiseReducibleToSD_iff_polyTimeReducible (hi := 2 / 3) (lo := 5 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr ⟨red, hred, fun a ha => ?_,
      fun a ha => ?_⟩
  · rw [mem_yes_statisticalDifference]
    by_cases hlt : (enc a).length < n₀
    · rw [show red a = sdConst true by simp [red, hlt, (hmem_short a hlt).mpr ha],
        distance_sdConst_true]
      norm_num
    · rw [hdist_main a hlt]
      exact le_dist_of_no P S (hsound a ha)
  · rw [mem_no_statisticalDifference (by norm_num)]
    have ha' : a ∈ A := Set.notMem_compl_iff.mp ha
    by_cases hlt : (enc a).length < n₀
    · rw [show red a = sdConst false by
        simp [red, hlt, mt (hmem_short a hlt).mp (not_not.mpr ha')], distance_sdConst_false]
      norm_num
    · rw [hdist_main a hlt]
      obtain ⟨habort, hclose⟩ := hsim a ha'
      exact dist_le_of_yes P S (hcomp a ha') habort hclose
        (by simpa only [Nat.cast_ofNat] using hn₀ (enc a).length (Nat.le_of_not_lt hlt))

/-- **`NISZK ⊆ coAM`** ([SahaiVadhan2003]): for any language in `NISZK`, its complement reduces
in polynomial time to `StatisticalDifference (2 / 3) (5 / 12)` via four-trial simulator sampling
and Sahai–Vadhan polarization, hence lies in `AM` by `reducibleToSD_subset_AM`. -/
public theorem NISZK_subset_coAM : NISZK enc ⊆ coAM enc := fun _ hA =>
  reducibleToSD_subset_AM (compl_mem_ReducibleToSD_of_mem_NISZK hA)

/-- **`NISZK ⊆ Σ₂ᵖ`**: from `NISZK ⊆ coAM` (`NISZK_subset_coAM`), `AM ⊆ Π₂ᵖ`
(`AM_subset_PiP_two`, [Babai1985], [BabaiMoran1988]), and quantifier duality
(`compl_mem_PiP_iff`). -/
public theorem NISZK_subset_SigmaP_two : NISZK enc ⊆ SigmaP 2 enc := fun _ hA =>
  compl_mem_PiP_iff.mp (AM_subset_PiP_two (NISZK_subset_coAM hA))

/-! ### `NIPZK ⊆ coSBP ⊆ PP` via rejection and collision counting -/

private def crsOf (o : Option CRSTranscript) : List Bool :=
  o.elim [] CRSTranscript.commonString

private def accVerifier (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (x : α × List Bool) : Bool :=
  (retrySample S 4 x.1 x.2).elim false (isValidTranscript P x.1)

private def colVerifier (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (x : α × List Bool) : Bool :=
  let k := 4 * S.coinLength.eval (enc x.1).length
  let o1 := retrySample S 4 x.1 (x.2.take k)
  let o2 := retrySample S 4 x.1 (x.2.drop k)
  o1.elim false (isValidTranscript P x.1) && o2.elim false (isValidTranscript P x.1) &&
    decide (crsOf o1 = crsOf o2)

private theorem computableInPolyTime_isValid_elim (P : CRSProtocol enc)
    {g : α × List Bool → Option CRSTranscript}
    (hg : ComputableInPolyTime g (encProd enc encBits) (encSilentOption encCRSTranscript)) :
    ComputableInPolyTime (fun p : α × List Bool => (g p).elim false (isValidTranscript P p.1))
      (encProd enc encBits) encBool := by
  have hver := P.computableInPolyTime_verify
  exact ComputableInPolyTime.optionElimWithInput hg (ComputableInPolyTime.const false)
    (by polytime [isValidTranscript])

private theorem computableInPolyTime_crsOf {g : α × List Bool → Option CRSTranscript}
    (hg : ComputableInPolyTime g (encProd enc encBits) (encSilentOption encCRSTranscript)) :
    ComputableInPolyTime (fun x => crsOf (g x)) (encProd enc encBits) encBits :=
  ComputableInPolyTime.optionElimWithInput hg (ComputableInPolyTime.const []) (by polytime)

private theorem computableInPolyTime_colVerifier (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) :
    ComputableInPolyTime (colVerifier P S) (encProd enc encBits) encBool := by
  have hretry := computableInPolyTime_retrySample S 4
  have ho1 : ComputableInPolyTime (fun x : α × List Bool =>
      retrySample S 4 x.1 (x.2.take (4 * S.coinLength.eval (enc x.1).length)))
      (encProd enc encBits) (encSilentOption encCRSTranscript) := by polytime
  have ho2 : ComputableInPolyTime (fun x : α × List Bool =>
      retrySample S 4 x.1 (x.2.drop (4 * S.coinLength.eval (enc x.1).length)))
      (encProd enc encBits) (encSilentOption encCRSTranscript) := by polytime
  have hv1 := computableInPolyTime_isValid_elim P ho1
  have hv2 := computableInPolyTime_isValid_elim P ho2
  have heq := ComputableInPolyTime.decide_eq' (computableInPolyTime_crsOf ho1)
    (computableInPolyTime_crsOf ho2)
  polytime [colVerifier]

private def fiberPred (P : CRSProtocol enc) (a : α)
    (r : BitString (P.commonLength.eval (enc a).length)) (t : CRSTranscript) : Bool :=
  isValidTranscript P a t && decide (t.commonString = List.ofFn r)

private def fiberCount (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) (a : α)
    (r : BitString (P.commonLength.eval (enc a).length)) : ℕ :=
  retryHitCount S 4 a (fiberPred P a r)

private theorem elim_fiberPred_eq (P : CRSProtocol enc) (a : α)
    (r : BitString (P.commonLength.eval (enc a).length)) (o : Option CRSTranscript) :
    o.elim false (fiberPred P a r) =
      (o.elim false (isValidTranscript P a) && decide (crsOf o = List.ofFn r)) := by
  cases o <;> rfl

private theorem acceptCount_accVerifier_eq_retry (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) (a : α) :
    acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) =
      retryHitCount S 4 a (isValidTranscript P a) := by
  have hev : (4 * S.coinLength).eval (enc a).length = 4 * S.coinLength.eval (enc a).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  rw [hev]
  rfl

private theorem valid_crsOf_length {P : CRSProtocol enc} {a : α} {o : Option CRSTranscript}
    (h : o.elim false (isValidTranscript P a) = true) :
    (crsOf o).length = P.commonLength.eval (enc a).length := by
  cases o with
  | none => simp at h
  | some t =>
    simp only [Option.elim_some, isValidTranscript, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1

private theorem acceptCount_accVerifier_eq_sum (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) (a : α) :
    acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) =
      ∑ r : BitString (P.commonLength.eval (enc a).length), fiberCount P S a r := by
  set m := P.commonLength.eval (enc a).length
  rw [acceptCount_accVerifier_eq_retry]
  dsimp only [retryHitCount, fiberCount]
  simp_rw [card_filter, elim_fiberPred_eq]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  set o := retrySample S 4 a (List.ofFn u)
  by_cases hv : o.elim false (isValidTranscript P a) = true
  · let r0 : BitString m := BitString.ofList m (crsOf o)
    have hr0 : List.ofFn r0 = crsOf o := BitString.ofFn_ofList (valid_crsOf_length hv)
    rw [ite_eq_left hv, sum_eq_single r0]
    · simp [hv, hr0]
    · intro r _ hne
      have hneq : crsOf o ≠ List.ofFn r :=
        fun h => hne (List.ofFn_injective (h.symm.trans hr0.symm))
      simp [hneq]
    · intro hm
      exact (hm (mem_univ r0)).elim
  · simp [hv]

private theorem colIndicator_eq_sum (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (a : α) (u v : BitString (4 * S.coinLength.eval (enc a).length)) :
    (if colVerifier P S (a, List.ofFn u ++ List.ofFn v) = true then 1 else 0) =
      ∑ r : BitString (P.commonLength.eval (enc a).length),
        (if (retrySample S 4 a (List.ofFn u)).elim false (fiberPred P a r) = true then 1 else 0) *
        (if (retrySample S 4 a (List.ofFn v)).elim false (fiberPred P a r) = true
          then 1 else 0) := by
  set m := P.commonLength.eval (enc a).length
  simp only [colVerifier, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    elim_fiberPred_eq]
  set o1 := retrySample S 4 a (List.ofFn u)
  set o2 := retrySample S 4 a (List.ofFn v)
  by_cases hv1 : o1.elim false (isValidTranscript P a) = true
  · let r0 : BitString m := BitString.ofList m (crsOf o1)
    have hr0 : List.ofFn r0 = crsOf o1 := BitString.ofFn_ofList (valid_crsOf_length hv1)
    rw [sum_eq_single r0]
    · simp only [hv1, hr0, Bool.true_and, decide_true, ↓reduceIte, one_mul,
        eq_comm (a := crsOf o2)]
    · intro r _ hne
      have hneq : crsOf o1 ≠ List.ofFn r :=
        fun h => hne (List.ofFn_injective (h.symm.trans hr0.symm))
      simp [hneq]
    · intro hm
      exact (hm (mem_univ r0)).elim
  · simp [hv1]

private theorem acceptCount_colVerifier_eq_sum_sq (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) (a : α) :
    acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length) =
      ∑ r : BitString (P.commonLength.eval (enc a).length), (fiberCount P S a r) ^ 2 := by
  set c := S.coinLength.eval (enc a).length
  have h8 : (8 * S.coinLength).eval (enc a).length = 4 * c + 4 * c := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  rw [h8, acceptCount, card_filter, BitString.sum_ofFn_append (4 * c) (4 * c)
    (fun l => if colVerifier P S (a, l) = true then 1 else 0)]
  simp_rw [colIndicator_eq_sum P S a]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  dsimp only [fiberCount, retryHitCount]
  rw [pow_two, card_filter, sum_mul]
  refine sum_congr rfl fun u _ => (mul_sum _ _ _).symm

private theorem yes_accept_bound (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (hacc : 2 / 3 ≤ ((P.transcript a).map CRSTranscript.accepted) true)
    (habort : S.runRaw a none ≤ 1 / 2) (hpzk : S.conditioned a habort = P.transcript a) :
    5 * 2 ^ (4 * S.coinLength.eval (enc a).length) ≤
      8 * acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) := by
  set D := 2 ^ (4 * S.coinLength.eval (enc a).length)
  have hdiv : (retryHitCount S 4 a (isValidTranscript P a) : ℝ≥0∞) / (D : ℕ) =
      (1 - (S.runRaw a none) ^ 4) * ((P.transcript a).map CRSTranscript.accepted) true := by
    rw [retryHitCount_div_eq S 4 habort, hpzk, Probability.PMF.map_apply_eq_toOuterMeasure]
    exact congrArg _ (Probability.PMF.toOuterMeasure_congr_on_support _ fun t ht => by
      simp only [Set.mem_ofPred_eq, isValidTranscript_of_mem_support ht])
  have h4 := pow_four_runRaw_none_le S habort
  have hle1 : (S.runRaw a none) ^ 4 ≤ 1 := h4.trans (by norm_num)
  have hne : ((P.transcript a).map CRSTranscript.accepted) true ≠ ⊤ := PMF.apply_ne_top _ _
  rw [acceptCount_accVerifier_eq_retry]
  ennreal_to_real at h4 hacc hdiv
  have h58 : (5 / 8 : ℝ) * D ≤ retryHitCount S 4 a (isValidTranscript P a) :=
    (le_div_iff₀ (by positivity)).mp (by nlinarith)
  exact_mod_cast (by linarith : (5 : ℝ) * D ≤ 8 * retryHitCount S 4 a (isValidTranscript P a))

private theorem yes_collision_bound (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (habort : S.runRaw a none ≤ 1 / 2) (hpzk : S.conditioned a habort = P.transcript a) :
    2 ^ P.commonLength.eval (enc a).length *
        acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length) ≤
      (2 ^ (4 * S.coinLength.eval (enc a).length)) ^ 2 := by
  set D := 2 ^ (4 * S.coinLength.eval (enc a).length)
  set M := 2 ^ P.commonLength.eval (enc a).length
  have hfib (r : BitString (P.commonLength.eval (enc a).length)) : M * fiberCount P S a r ≤ D := by
    have hle : (fiberCount P S a r : ℝ≥0∞) / (D : ℕ) ≤ (M : ℝ≥0∞)⁻¹ := by
      rw [fiberCount, retryHitCount_div_eq S 4 habort, hpzk]
      refine (mul_le_mul tsub_le_self
        (d := ((P.transcript a).map CRSTranscript.commonString) (List.ofFn r)) ?_
        zero_le zero_le).trans_eq ?_
      · rw [Probability.PMF.map_apply_eq_toOuterMeasure]
        exact (P.transcript a).toOuterMeasure.mono fun t ht =>
          of_decide_eq_true ((Bool.and_eq_true _ _).mp ht).2
      · rw [one_mul, map_commonString_transcript,
          Probability.PMF.map_apply_of_injective _ List.ofFn_injective,
          PMF.uniformOfFintype_apply, BitString.card]
    exact_mod_cast (by
      ennreal_to_real at hle
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity)] at hle
      linarith : (M : ℝ) * fiberCount P S a r ≤ D)
  rw [acceptCount_colVerifier_eq_sum_sq, mul_sum]
  have hsum : ∑ r, M * fiberCount P S a r ^ 2 ≤ D * ∑ r, fiberCount P S a r :=
    (mul_sum univ (fiberCount P S a) D).symm ▸ sum_le_sum fun r _ => by nlinarith [hfib r]
  rw [← acceptCount_accVerifier_eq_sum] at hsum
  nlinarith [show acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length) ≤ D by
    simpa only [D, Polynomial.eval_mul, Polynomial.eval_ofNat] using acceptCount_le_two_pow]

private theorem no_bound (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (hsound : BoundedErrorAt enc P.commonLength (arthurMerlinSlice enc P.proofLength P.verify)
      a false) :
    3 * (acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length)) ^ 2 ≤
      2 ^ P.commonLength.eval (enc a).length *
        acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length) := by
  set m := P.commonLength.eval (enc a).length
  let Good : Finset (BitString m) :=
    univ.filter fun r => arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = true
  have hzero : ∀ r ∉ Good, fiberCount P S a r = 0 := fun r hr =>
    card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun u _ h => by
      cases hu : retrySample S 4 a (List.ofFn u) with
      | none => simp [hu] at h
      | some t =>
        simp only [hu, Option.elim_some, fiberPred, Bool.and_eq_true, decide_eq_true_eq] at h
        exact hr (mem_filter.mpr ⟨mem_univ r, h.2 ▸ arthurMerlinSlice_of_isValid h.1⟩)
  have hcs : (∑ r ∈ Good, fiberCount P S a r) ^ 2 ≤
      Good.card * ∑ r ∈ Good, fiberCount P S a r ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := Good) (f := fun r => (fiberCount P S a r : ℤ))
  rw [acceptCount_accVerifier_eq_sum, acceptCount_colVerifier_eq_sum_sq,
    ← sum_subset (subset_univ Good) fun r _ hr => hzero r hr,
    ← sum_subset (subset_univ Good) fun r _ hr => by simp [hzero r hr]]
  exact (Nat.mul_le_mul_left 3 hcs).trans <|
    (mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right _ (boundedErrorAt_false_iff.mp hsound))

private theorem gap_arithmetic {D M acc col : ℕ} (hD : 0 < D) (hacc_le : acc ≤ D) :
    let f1 := 27 ^ 19 * 5 ^ 22 * D ^ 16 * (D - acc) ^ 22
    let f2 := 2 ^ 22 * 25 ^ 19 * M ^ 19 * col ^ 19
    let T := 2 ^ 22 * 27 ^ 19 * D ^ 38
    (3 * acc ^ 2 ≤ M * col → T ≤ f1 + f2) ∧
      (5 * D ≤ 8 * acc → M * col ≤ D ^ 2 → 2 * (f1 + f2) < T) := by
  intro f1 f2 T
  refine ⟨fun hno => ?_, fun hacc hcol => ?_⟩
  · by_cases h : 5 * acc < 3 * D
    · exact (calc T = 27 ^ 19 * D ^ 16 * (2 * D) ^ 22 := by ring
        _ ≤ 27 ^ 19 * D ^ 16 * (5 * (D - acc)) ^ 22 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 22)
        _ = f1 := by ring).trans (Nat.le_add_right f1 f2)
    · have hsq : (3 * D) ^ 2 ≤ (5 * acc) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt h) 2
      exact (calc T = 2 ^ 22 * (27 * D ^ 2) ^ 19 := by ring
        _ ≤ 2 ^ 22 * (25 * (M * col)) ^ 19 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith only [hsq, hno]) 19)
        _ = f2 := by ring).trans (Nat.le_add_left f2 f1)
  · have hlt {a b c : ℕ} (hab : a < b) (hc : 0 < c) := Nat.mul_lt_mul_of_pos_right hab hc
    have h1 : 4 * f1 < T := Nat.lt_of_mul_lt_mul_left (a := 8 ^ 22) <| by
      have hp : (8 * (D - acc)) ^ 22 ≤ (3 * D) ^ 22 := Nat.pow_le_pow_left (by omega) 22
      calc 8 ^ 22 * (4 * f1) = 4 * 27 ^ 19 * 5 ^ 22 * D ^ 16 * (8 * (D - acc)) ^ 22 := by ring
        _ ≤ 4 * 27 ^ 19 * 5 ^ 22 * D ^ 16 * (3 * D) ^ 22 := by gcongr
        _ = 4 * 15 ^ 22 * (27 ^ 19 * D ^ 38) := by ring
        _ < 16 ^ 22 * (27 ^ 19 * D ^ 38) := hlt (by norm_num) (by positivity)
        _ = 8 ^ 22 * T := by ring
    have h2 : 4 * f2 < T := by
      calc 4 * f2 = 4 * 2 ^ 22 * 25 ^ 19 * (M * col) ^ 19 := by ring
        _ ≤ 4 * 2 ^ 22 * 25 ^ 19 * (D ^ 2) ^ 19 := by gcongr
        _ = 4 * 25 ^ 19 * (2 ^ 22 * D ^ 38) := by ring
        _ < 27 ^ 19 * (2 ^ 22 * D ^ 38) := hlt (by norm_num) (by positivity)
        _ = T := by ring
    omega

private theorem sharpP_term (a m b n : ℕ) (p : Polynomial ℕ) {g : α → ℕ}
    (hg : g ∈ SharpP enc) (k : ℕ) :
    (fun x => a ^ m * b ^ n * 2 ^ p.eval (enc x).length * g x ^ k) ∈ SharpP enc :=
  SharpP.mul_mem
    (SharpP.mul_mem
      (SharpP.mul_mem (SharpP.pow_mem (SharpP.natCast_mem a) m)
        (SharpP.pow_mem (SharpP.natCast_mem b) n))
      (SharpP.two_pow_mem p))
    (SharpP.pow_mem hg k)

private theorem two_pow_eval_mul (k s n : ℕ) (p : Polynomial ℕ) :
    2 ^ ((Polynomial.C (k * s) * p).eval n) = (2 ^ (k * p.eval n)) ^ s := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, ← pow_mul]
  congr 1
  ring

/-- **`NIPZK ⊆ coSBP`** ([DixonGayenPavanVinodchandran2020], Theorem 1): for every language `A`
in `NIPZK`, its complement `Aᶜ` belongs to `SBP`. Four-trial simulation drives the simulator's
abort probability to at most `1 / 16` while preserving exact common-string uniformity on yes-inputs;
adding fixed powers of the rejecting count and collision count separates `Aᶜ` from `A` by a factor
of two in `#P`. -/
public theorem compl_mem_SBP_of_mem_NIPZK {A : Set α} (hA : A ∈ NIPZK enc) : Aᶜ ∈ SBP enc := by
  obtain ⟨P, S, ⟨hcomp, hsound⟩, hpzk⟩ := hA
  have hacc_pt : ComputableInPolyTime (accVerifier P S) (encProd enc encBits) encBool :=
    computableInPolyTime_isValid_elim P (computableInPolyTime_retrySample S 4)
  let rej a := acceptCount (fun x => !accVerifier P S x) a ((4 * S.coinLength).eval (enc a).length)
  let col a := acceptCount (colVerifier P S) a ((8 * S.coinLength).eval (enc a).length)
  let f a := 27 ^ 19 * 5 ^ 22 * 2 ^ ((Polynomial.C (4 * 16) * S.coinLength).eval (enc a).length) *
      rej a ^ 22 + 2 ^ 22 * 25 ^ 19 *
      2 ^ ((Polynomial.C (1 * 19) * P.commonLength).eval (enc a).length) * col a ^ 19
  let T a := 2 ^ 22 * 27 ^ 19 * 2 ^ ((Polynomial.C (4 * 38) * S.coinLength).eval (enc a).length)
  refine ⟨f, SharpP.add_mem
    (sharpP_term 27 19 5 22 _ ⟨4 * S.coinLength, _, by fun_prop, fun _ => rfl⟩ 22)
    (sharpP_term 2 22 25 19 _
      ⟨8 * S.coinLength, _, computableInPolyTime_colVerifier P S, fun _ => rfl⟩ 19),
    T, (((ComputableInPolyTime.const 2).binary_pow' (.const 22)).binary_mul'
      ((ComputableInPolyTime.const 27).binary_pow' (.const 19))).binary_mul'
      ((ComputableInPolyTime.const 2).binary_pow' (by polytime)), fun a => ?_⟩
  set D := 2 ^ (4 * S.coinLength.eval (enc a).length)
  set acc := acceptCount (accVerifier P S) a ((4 * S.coinLength).eval (enc a).length)
  have h4 : (4 * S.coinLength).eval (enc a).length = 4 * S.coinLength.eval (enc a).length := by
    simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hrej_eq : rej a = D - acc := by simpa only [rej, acc, D, h4] using acceptCount_not _ _ _
  have hgap := gap_arithmetic (D := D) (M := 2 ^ P.commonLength.eval (enc a).length) (acc := acc)
    (col := col a) (Nat.two_pow_pos _) (by simpa only [acc, D, h4] using acceptCount_le_two_pow)
  simp only [f, T, two_pow_eval_mul 4 16, two_pow_eval_mul 1 19, two_pow_eval_mul 4 38, one_mul,
    hrej_eq]
  refine ⟨fun ha => hgap.1 (no_bound P S (hsound a ha)), fun ha => ?_⟩
  obtain ⟨habort, hcond⟩ := hpzk a (Set.notMem_compl_iff.mp ha)
  exact hgap.2 (yes_accept_bound P S (hcomp a (Set.notMem_compl_iff.mp ha)) habort hcond)
    (yes_collision_bound P S habort hcond)

/-- **`NIPZK ⊆ PP`**: from `NIPZK ⊆ coSBP` (`compl_mem_SBP_of_mem_NIPZK`,
[DixonGayenPavanVinodchandran2020], Theorem 1), `SBP ⊆ PP` (`SBP_subset_PP`), and closure of `PP`
under complement (`compl_mem_PP`, [Gill1977]). -/
public theorem NIPZK_subset_PP : NIPZK enc ⊆ PP enc := fun _ hA => by
  simpa only [compl_compl] using compl_mem_PP (SBP_subset_PP (compl_mem_SBP_of_mem_NIPZK hA))

end RetryAndInclusions

end Cslib.Complexity
