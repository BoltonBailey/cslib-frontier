/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Map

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

end Cslib.Complexity
