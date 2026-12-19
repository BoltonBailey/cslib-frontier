/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Computability.Interactive.StrategyEffect
public import CslibFrontier.Computability.Interactive.ThreeMove
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Algebra
public import CslibFrontier.Crypto.Protocols.VOLE.MulCheck
public import CslibFrontier.Crypto.Protocols.VOLE.World
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Masked degree-`d` QuickSilver protocol: full-view simulation and batched soundness

This module defines the masked degree-`d` QuickSilver VOLE check protocol `qsMaskedCheck` in the
cached ideal correlation world `voleWorld F (n + (d - 1))` and proves its completeness, exact
full-view simulation for honest and adaptive receivers, and single-shot / batched soundness bounds:

* Honest completeness (`qsMaskedCheckReply_correct`, `qsMaskedCheck_complete`) and exact
  single-execution full-view simulation (`qsMaskedCheckView_eq_simulate`,
  `qsMaskedCheckReceiverView_eq_simulate`) for all `d ≥ 1` over arbitrary finite commutative rings
  using `(d - 1)` fresh VOLE masks and a straight-line witness-free simulator whose efficiency is
  uncertified (matching `VOLE.MaskedMulCheck`; no reset, concurrent-session, VOLE-in-the-head,
  plain-model, or malicious-verifier ZK claim).
* Univariate root-counting and challenge-embedding soundness (`card_filter_qsCheck_le`,
  `toOuterMeasure_qsCheck_le_of_embedding`, `toOuterMeasure_qsCheck_le`), scalar-power batching
  (`toOuterMeasure_qsHomogScalarBatch_le`, error `t / |F| + d / |C|`), and independent-weight
  batching (`toOuterMeasure_qsHomogLinearBatch_le`, `toOuterMeasure_qsMaskedCheckValue_le`, error
  `1 / |F| + (1 - 1 / |F|) * (d / |C|)`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.qsMaskedCheckSpec`, `qsMaskedCheckReply`, `qsMaskedCheckValue`,
  `QSMaskedCheckAccepts`, `qsMaskedCheck`, `qsMaskedCheckView`, `qsConsReply`,
  `qsMaskedCheckSimulate`, `qsMaskedCheckReceiverView`, `qsMaskedCheckReceiverSimulate`:
  ideal-world masked degree-`d` QuickSilver protocol and honest/adaptive-receiver simulators.

## Main results

* `Cslib.Crypto.Protocols.VOLE.qsMaskedCheckReply_correct`,
  `Cslib.Crypto.Protocols.VOLE.qsMaskedCheck_output`,
  `Cslib.Crypto.Protocols.VOLE.qsMaskedCheckSimulate_accepts`,
  `Cslib.Crypto.Protocols.VOLE.qsMaskedCheck_complete`,
  `Cslib.Crypto.Protocols.VOLE.qsMaskedCheckView_eq`,
  `Cslib.Crypto.Protocols.VOLE.qsMaskedCheckView_eq_simulate`,
  `Cslib.Crypto.Protocols.VOLE.eval_interpret_voleReceiver`,
  `Cslib.Crypto.Protocols.VOLE.qsMaskedCheckReceiverView_eq_simulate`,
  `Cslib.Crypto.Protocols.VOLE.qsMaskedCheckReceiverSimulate_accepts`: verifier output law,
  perfect completeness, cached-share receiver interpretation, and exact single-execution
  ideal-world full-view simulation for honest and adaptive receivers (`d ≥ 1`, fresh masks,
  simulator efficiency uncertified).
* `Cslib.Crypto.Protocols.VOLE.card_filter_qsCheck_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_qsCheck_le_of_embedding`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_qsCheck_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_qsHomogScalarBatch_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_qsHomogLinearBatch_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_qsMaskedCheckValue_le`: degree-`d`
  challenge-embedding, scalar-power, and independent-weight single-shot soundness bounds.

## References

* [YangSarkarWengWang2021] (locator not verified)
* [BaumBMRS2023Eprint]
* [BaumEtAl2023FAEST]
* [BaumEtAl2026FAEST]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Interactive Interactive.Spec Probability
open scoped BigOperators ENNReal Matrix

/-! ### Honest- and Adaptive-Receiver View Simulation for Masked Degree-`d` QuickSilver -/

section MaskedZK

variable {F ι : Type} {n d : ℕ}

/-- Three-move interaction specification for masked degree-`d` QuickSilver checks: wire
corrections, public batch weights, then the `d` masked lower coefficients. -/
abbrev qsMaskedCheckSpec (F ι : Type) (n d : ℕ) : Spec :=
  threeMoveSpec (Fin n → F) (ι → F) (Fin d → F)

variable [CommRing F] [Fintype ι]

/-- Honest reply coefficients `0 .. d - 1` of the masked batched degree-`d` constraint polynomial.
Setup wires `0 .. n - 1` commit the witness, while setup coordinates `n .. n + (d - 1) - 1`
provide the `(d - 1)` VOLE masks. -/
@[expose] noncomputable def qsMaskedCheckReply (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (w : Fin n → F) (u v : Fin (n + (d - 1)) → F) (r : ι → F) : Fin d → F :=
  let v_w : Fin n → F := fun i => v (Fin.castAdd (d - 1) i)
  let u_m : Fin (d - 1) → F := fun k => u (Fin.natAdd n k)
  let v_m : Fin (d - 1) → F := fun k => v (Fin.natAdd n k)
  fun j => (∑ i, r i * (qsHomogPoly d (constraints i) w v_w).coeff j.val) +
    qsMaskCoeff d u_m v_m j

/-- Receiver's scalar evaluation of the batched homogenized constraints plus the `(d - 1)` mask
tags. -/
@[expose] noncomputable def qsMaskedCheckValue (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (delta : F) (q : Fin (n + (d - 1)) → F) (d_corr : Fin n → F) (r : ι → F) : F :=
  let q_w : Fin n → F := fun i => q (Fin.castAdd (d - 1) i)
  let q_m : Fin (d - 1) → F := fun k => q (Fin.natAdd n k)
  let adjusted := voleAdjustReceiver q_w d_corr delta
  (∑ i, r i * qsHomogVerifierValue d (constraints i) delta adjusted) +
    qsMaskValue d q_m delta

/-- Verification predicate for a masked degree-`d` QuickSilver transcript. -/
abbrev QSMaskedCheckAccepts (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F) :
    F × (Fin (n + (d - 1)) → F) → Transcript (qsMaskedCheckSpec F ι n d) → Prop :=
  fun (delta, q) (d_corr, r, reply, ()) =>
    qsMaskedCheckValue d constraints delta q d_corr r = qsPolySum d reply delta

/-- Algebraic completeness of `qsMaskedCheckReply` under any valid `VOLECorrelation` of length
`n + (d - 1)` for any degree-`≤ d` constraint family vanishing on `w`. -/
theorem qsMaskedCheckReply_correct (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (hdeg : ∀ i, (constraints i).totalDegree ≤ d) (w : Fin n → F)
    (c : VOLECorrelation F (n + (d - 1))) (hc : c.Valid) (r : ι → F)
    (hzero : ∀ i, MvPolynomial.eval w (constraints i) = 0) :
    qsMaskedCheckValue d constraints c.delta c.w
        (voleCommitWitness w (fun i => c.u (Fin.castAdd (d - 1) i))) r =
      qsPolySum d (qsMaskedCheckReply d constraints w c.u c.v r) c.delta := by
  let c_w : VOLECorrelation F n :=
    ⟨fun i => c.u (Fin.castAdd (d - 1) i), fun i => c.v (Fin.castAdd (d - 1) i), c.delta,
      fun i => c.w (Fin.castAdd (d - 1) i)⟩
  have hcw : c_w.Valid := fun i => hc (Fin.castAdd (d - 1) i)
  have hmask : qsPolySum d (qsMaskCoeff d (fun k => c.u (Fin.natAdd n k))
      (fun k => c.v (Fin.natAdd n k))) c.delta =
      qsMaskValue d (fun k => c.w (Fin.natAdd n k)) c.delta :=
    qsPolySum_qsMaskCoeff_eq_qsMaskValue d _ _ _ c.delta fun k => hc (Fin.natAdd n k)
  rw [qsMaskedCheckValue]
  change (∑ i, r i * qsHomogVerifierValue d (constraints i) c_w.delta
      (voleAdjustReceiver c_w.w (voleCommitWitness w c_w.u) c_w.delta)) +
      qsMaskValue d (fun k => c.w (Fin.natAdd n k)) c.delta = _
  simp_rw [qsHomogVerifierValue_complete (hdeg _) w c_w hcw (hzero _)]
  rw [← hmask]
  simp only [qsPolySum, qsMaskedCheckReply, c_w, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm)

variable [Fintype F] [DecidableEq F] [DecidableEq ι]

/-- Public-coin role-local reduction for masked degree-`d` QuickSilver checks in `voleWorld`. -/
@[expose] noncomputable def qsMaskedCheck (d : ℕ)
    (constraints : ι → MvPolynomial (Fin n) F) :
    Reduction (voleSenderSpec F (n + (d - 1))) (voleReceiverSpec F (n + (d - 1)))
      (qsMaskedCheckSpec F ι n d) Unit (Fin n → F) Unit Unit where
  prover _ w := do
    let (u, v) ← ProbOracleComp.query ()
    return (show ProbOracleComp (voleSenderSpec F (n + (d - 1)))
      ((Fin n → F) × ((ι → F) → ProbOracleComp (voleSenderSpec F (n + (d - 1)))
        (ProbOracleComp (voleSenderSpec F (n + (d - 1))) ((Fin d → F) × (Unit × Unit))))) from
      pure (voleCommitWitness w (fun i => u (Fin.castAdd (d - 1) i)), fun r => pure
        (pure (qsMaskedCheckReply d constraints w u v r, ((), ())))))
  verifier := {
    samplers := (ProbComp.uniform (ι → F), ())
    decide := fun _ challenges => do
      let (delta, q) ← OracleComp.query
        (spec := voleReceiverSpec F (n + (d - 1)) ⊕ₒ msgSpec (qsMaskedCheckSpec F ι n d))
        (.inl ())
      let d_corr : Fin n → F ← OracleComp.query
        (spec := voleReceiverSpec F (n + (d - 1)) ⊕ₒ msgSpec (qsMaskedCheckSpec F ι n d))
        (.inr (.inl ()))
      let reply : Fin d → F ← OracleComp.query
        (spec := voleReceiverSpec F (n + (d - 1)) ⊕ₒ msgSpec (qsMaskedCheckSpec F ι n d))
        (.inr (.inr (.inl ())))
      return if qsMaskedCheckValue d constraints delta q d_corr challenges.1 =
          qsPolySum d reply delta then some () else none }

/-- The reduction's verifier reads its cached receiver share and checks
`QSMaskedCheckAccepts` on the transcript. -/
theorem qsMaskedCheck_output (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (t : Transcript (qsMaskedCheckSpec F ι n d)) :
    (qsMaskedCheck d constraints).verifier.output
      (oP := voleSenderSpec F (n + (d - 1))) () t = (do
      let (delta, q) ← ProbOracleComp.query
        (spec := voleSenderSpec F (n + (d - 1)) ⊕ₒ voleReceiverSpec F (n + (d - 1))) (.inr ())
      return if QSMaskedCheckAccepts d constraints (delta, q) t then some () else none) := by
  unfold Verifier.output qsMaskedCheck
  rw [OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler]
  congr 1

/-- Full honest receiver view `(receiverShare, transcript)` in `voleWorld F (n + (d - 1))`. -/
@[expose] noncomputable def qsMaskedCheckView (d : ℕ)
    (constraints : ι → MvPolynomial (Fin n) F) (w : Fin n → F) :
    PMF ((F × (Fin (n + (d - 1)) → F)) × Transcript (qsMaskedCheckSpec F ι n d)) :=
  (voleWorld F (n + (d - 1))).eval do
    let receiver ← ProbOracleComp.query (.inr ())
    let result ← (qsMaskedCheck d constraints).run () w
    return (receiver, result.transcript)

/-- Assemble the full `Fin d` reply from its constant coefficient and `d - 1` higher
coefficients when `1 ≤ d`. -/
@[expose] def qsConsReply (d : ℕ) (c0 : F) (hi : Fin (d - 1) → F) : Fin d → F :=
  fun j => if hj : j.val = 0 then c0 else hi ⟨j.val - 1, by omega⟩

omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
private theorem qsPolySum_qsConsReply {d : ℕ} (hd : 1 ≤ d) (c0 : F) (hi : Fin (d - 1) → F)
    (delta : F) :
    qsPolySum d (qsConsReply d c0 hi) delta =
      c0 + ∑ k : Fin (d - 1), hi k * delta ^ (k.val + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [qsPolySum, Fin.sum_univ_succ]
  simp only [qsConsReply, Fin.val_zero, ↓reduceDIte, pow_zero, mul_one, Fin.val_succ,
    Nat.succ_ne_zero, add_tsub_cancel_right]
  rfl

omit [CommRing F] [Fintype ι] [Fintype F] [DecidableEq F] [DecidableEq ι] in
private theorem qsConsReply_eta {d : ℕ} (hd : 1 ≤ d) (reply : Fin d → F) :
    qsConsReply d (reply ⟨0, hd⟩) (fun k : Fin (d - 1) => reply ⟨k.val + 1, by omega⟩) = reply := by
  funext j
  by_cases hj : j.val = 0
  · simp only [qsConsReply, hj, ↓reduceDIte]
    exact congrArg reply (Fin.ext hj.symm)
  · simp only [qsConsReply, hj, ↓reduceDIte]
    exact congrArg reply (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)))

/-- Witness-free simulator for the complete honest receiver share and public transcript, for every
constraint degree `d ≥ 1`. -/
noncomputable def qsMaskedCheckSimulate (d : ℕ)
    (constraints : ι → MvPolynomial (Fin n) F) :
    ProbComp ((F × (Fin (n + (d - 1)) → F)) × Transcript (qsMaskedCheckSpec F ι n d)) := do
  let delta ← ProbComp.uniform F
  let q ← ProbComp.uniform (Fin (n + (d - 1)) → F)
  let d_corr ← ProbComp.uniform (Fin n → F)
  let r ← ProbComp.uniform (ι → F)
  let hiReply ← ProbComp.uniform (Fin (d - 1) → F)
  let c0 := qsMaskedCheckValue d constraints delta q d_corr r -
    ∑ k : Fin (d - 1), hiReply k * delta ^ (k.val + 1)
  return ((delta, q), (d_corr, (r, (qsConsReply d c0 hiReply, ()))))

omit [DecidableEq F] in
/-- Every simulated view satisfies `QSMaskedCheckAccepts` when `1 ≤ d`. -/
theorem qsMaskedCheckSimulate_accepts {d : ℕ} (hd : 1 ≤ d)
    (constraints : ι → MvPolynomial (Fin n) F)
    {view : (F × (Fin (n + (d - 1)) → F)) × Transcript (qsMaskedCheckSpec F ι n d)}
    (hv : view ∈ (ProbComp.eval (qsMaskedCheckSimulate d constraints)).support) :
    QSMaskedCheckAccepts d constraints view.1 view.2 := by
  supp_cases hv [qsMaskedCheckSimulate] with ⟨delta, q, d_corr, r, hiReply, rfl⟩
  change qsMaskedCheckValue d constraints delta q d_corr r =
    qsPolySum d (qsConsReply d _ hiReply) delta
  rw [qsPolySum_qsConsReply hd]
  ring

private theorem interpret_qsMaskedCheck_run (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (w : Fin n → F) (c : VOLECorrelation F (n + (d - 1))) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle
        (OracleComp.sumHandler (fun _ => PMF.pure c.senderView)
          (fun _ => PMF.pure c.receiverView)))
      ((qsMaskedCheck d constraints).run () w) = (do
      let r ← PMF.uniformOfFintype (ι → F)
      let t : Transcript (qsMaskedCheckSpec F ι n d) :=
        (voleCommitWitness w (fun i => c.u (Fin.castAdd (d - 1) i)),
          (r, (qsMaskedCheckReply d constraints w c.u c.v r, ())))
      let out := if QSMaskedCheckAccepts d constraints c.receiverView t then some () else none
      return ⟨t, out, ((), ())⟩) := by
  simp only [Reduction.run, Verifier.execute, qsMaskedCheck_output]
  simp only [qsMaskedCheck, liftProver, runStrategy, qsMaskedCheckSpec, threeMoveSpec,
    interp_norm, pmf_norm, OracleComp.interpret_interpret, OracleComp.sumHandler,
    VOLECorrelation.senderView, VOLECorrelation.receiverView]
  change (ProbComp.eval (ProbComp.uniform (ι → F))).bind _ = _
  rw [ProbComp.eval_uniform]
  rfl

/-- Perfect completeness of `qsMaskedCheck d constraints` in `voleWorld F (n + (d - 1))` for any
degree-`≤ d` constraint family. -/
theorem qsMaskedCheck_complete (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (hdeg : ∀ i, (constraints i).totalDegree ≤ d) :
    (qsMaskedCheck d constraints).Complete (voleWorld F (n + (d - 1)))
      (fun _ w => ∀ i, MvPolynomial.eval w (constraints i) = 0) Interactive.Accept 0 := by
  intro statement w h
  cases statement
  have hrun : (voleWorld F (n + (d - 1))).eval ((qsMaskedCheck d constraints).run () w) =
      (do
        let c ← voleIdealDist F (n + (d - 1))
        let r ← PMF.uniformOfFintype (ι → F)
        return ⟨(voleCommitWitness w (fun i => c.u (Fin.castAdd (d - 1) i)),
          (r, (qsMaskedCheckReply d constraints w c.u c.v r, ()))),
            some (), ((), ())⟩) := by
    rw [voleWorld_eval]
    refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
    rw [interpret_qsMaskedCheck_run]
    simp only [VOLECorrelation.receiverView, QSMaskedCheckAccepts,
      qsMaskedCheckReply_correct d constraints hdeg w c (valid_of_mem_support_voleIdealDist hc)
        _ h, ite_true]
  rw [hrun]
  simp [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Interactive.Accept]

theorem qsMaskedCheckView_eq (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (w : Fin n → F) :
    qsMaskedCheckView d constraints w = (do
      let c ← voleIdealDist F (n + (d - 1))
      let r ← PMF.uniformOfFintype (ι → F)
      return (c.receiverView, (voleCommitWitness w (fun i => c.u (Fin.castAdd (d - 1) i)),
        (r, (qsMaskedCheckReply d constraints w c.u c.v r, ()))))) := by
  unfold qsMaskedCheckView
  rw [voleWorld_eval]
  simp only [interp_norm, pmf_norm, interpret_qsMaskedCheck_run]

/-- Reparametrize the sender's VOLE vectors `(u, v)` before the receiver's challenge into the
receiver tags `q`, public witness corrections `d_corr`, and the `d - 1` fresh sender mask
coordinates `u_m`, leaving `u_m` uniform conditional on the entire receiver-visible prefix. -/
private def qsMaskedPrefixEquiv (d : ℕ) (w : Fin n → F) (delta : F) :
    ((Fin (n + (d - 1)) → F) × (Fin (n + (d - 1)) → F)) ≃
      ((Fin (n + (d - 1)) → F) × (Fin n → F) × (Fin (d - 1) → F)) where
  toFun uv :=
    ((voleSample uv.1 uv.2 delta).w,
      voleCommitWitness w (fun i => uv.1 (Fin.castAdd (d - 1) i)),
      fun k => uv.1 (Fin.natAdd n k))
  invFun qdb :=
    let u : Fin (n + (d - 1)) → F := Fin.append (w - qdb.2.1) qdb.2.2
    (u, fun j => qdb.1 j - u j * delta)
  left_inv uv := by
    rcases uv with ⟨u, v⟩
    have hu : Fin.append (w - voleCommitWitness w (fun i => u (Fin.castAdd (d - 1) i)))
        (fun k => u (Fin.natAdd n k)) = u := by
      funext x
      cases x using Fin.addCases with
      | left i => simp [voleCommitWitness]
      | right k => simp
    refine Prod.ext hu (funext fun j => ?_)
    dsimp only [voleSample]
    rw [hu]
    ring
  right_inv qdb := by
    rcases qdb with ⟨q, d_corr, b⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun i => ?_) (funext fun k => ?_))
    · dsimp only [voleSample]
      ring
    · simp [voleCommitWitness]
    · simp

omit [Fintype ι] [Fintype F] [DecidableEq F] [DecidableEq ι] in
private theorem receiverView_qsMaskedPrefixEquiv_symm (d : ℕ) (w : Fin n → F) (delta : F)
    (q : Fin (n + (d - 1)) → F) (d_corr : Fin n → F) (b : Fin (d - 1) → F) :
    (voleSample ((qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)).1
      ((qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)).2 delta).receiverView = (delta, q) :=
  congrArg (delta, ·)
    (congrArg Prod.fst ((qsMaskedPrefixEquiv d w delta).apply_symm_apply (q, d_corr, b)))

omit [Fintype ι] [Fintype F] [DecidableEq F] [DecidableEq ι] in
private theorem commit_qsMaskedPrefixEquiv_symm (d : ℕ) (w : Fin n → F) (delta : F)
    (q : Fin (n + (d - 1)) → F) (d_corr : Fin n → F) (b : Fin (d - 1) → F) :
    voleCommitWitness w
      (fun i => ((qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)).1
        (Fin.castAdd (d - 1) i)) = d_corr :=
  congrArg (·.2.1) ((qsMaskedPrefixEquiv d w delta).apply_symm_apply (q, d_corr, b))

omit [DecidableEq F] [DecidableEq ι] in
private theorem uniform_qsMaskedPrefix {α : Type} (d : ℕ) (w : Fin n → F) (delta : F)
    (f : (Fin (n + (d - 1)) → F) → (Fin (n + (d - 1)) → F) → PMF α) :
    ((PMF.uniformOfFintype (Fin (n + (d - 1)) → F)).bind fun u =>
      (PMF.uniformOfFintype (Fin (n + (d - 1)) → F)).bind fun v => f u v) =
      ((PMF.uniformOfFintype (Fin (n + (d - 1)) → F)).bind fun q =>
        (PMF.uniformOfFintype (Fin n → F)).bind fun d_corr =>
          (PMF.uniformOfFintype (Fin (d - 1) → F)).bind fun b =>
            let uv := (qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)
            f uv.1 uv.2) := by
  relabel_uniform (qsMaskedPrefixEquiv d w delta).symm

omit [DecidableEq F] [DecidableEq ι] in
private theorem uniform_qsMaskedReply {α : Type} {d : ℕ} (hd : 1 ≤ d)
    (constraints : ι → MvPolynomial (Fin n) F) (hdeg : ∀ i, (constraints i).totalDegree ≤ d)
    (w : Fin n → F) (delta : F) (q : Fin (n + (d - 1)) → F) (d_corr : Fin n → F) (r : ι → F)
    (hzero : ∀ i, MvPolynomial.eval w (constraints i) = 0)
    (f : (Fin d → F) → PMF α) :
    ((PMF.uniformOfFintype (Fin (d - 1) → F)).bind fun b =>
      let uv := (qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)
      f (qsMaskedCheckReply d constraints w uv.1 uv.2 r)) =
      ((PMF.uniformOfFintype (Fin (d - 1) → F)).bind fun hiReply =>
        let c0 := qsMaskedCheckValue d constraints delta q d_corr r -
          ∑ k : Fin (d - 1), hiReply k * delta ^ (k.val + 1)
        f (qsConsReply d c0 hiReply)) := by
  relabel_uniform (fun b : Fin (d - 1) → F =>
    let uv := (qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)
    fun k : Fin (d - 1) =>
      qsMaskedCheckReply d constraints w uv.1 uv.2 r ⟨k.val + 1, by omega⟩)
    with b
  · intro b₁ b₂ hhi
    have hm_ind (bound : ℕ) : ∀ k : Fin (d - 1), (d - 1) - k.val ≤ bound → b₁ k = b₂ k := by
      induction bound with
      | zero => exact fun k _ => absurd k.isLt (by omega)
      | succ step ih =>
        intro k hk
        have hhi_k := congrFun hhi k
        simp only [qsMaskedCheckReply, qsMaskCoeff, Nat.succ_pos, ↓reduceDIte,
          Nat.add_sub_cancel, qsMaskedPrefixEquiv, Equiv.coe_fn_symm_mk,
          Fin.append_left, Fin.append_right] at hhi_k
        by_cases hk_lt : k.val + 1 < d - 1
        · have hb_next := ih ⟨k.val + 1, hk_lt⟩ (by dsimp only; omega)
          simp only [hk_lt, ↓reduceDIte, hb_next] at hhi_k
          exact add_left_cancel (add_left_cancel hhi_k)
        · simp only [hk_lt, ↓reduceDIte, zero_add] at hhi_k
          exact add_left_cancel hhi_k
    exact funext fun k => hm_ind (d - 1) k (Nat.sub_le _ _)
  · let uv := (qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)
    let rep : Fin d → F := qsMaskedCheckReply d constraints w uv.1 uv.2 r
    have hc := qsMaskedCheckReply_correct d constraints hdeg w
      (voleSample uv.1 uv.2 delta) (valid_voleSample _ _ _) r hzero
    have hw : (voleSample uv.1 uv.2 delta).w = q :=
      congrArg Prod.fst ((qsMaskedPrefixEquiv d w delta).apply_symm_apply (q, d_corr, b))
    rw [hw, voleSample, commit_qsMaskedPrefixEquiv_symm] at hc
    have hsum : qsPolySum d rep delta =
        rep ⟨0, hd⟩ + ∑ k : Fin (d - 1), rep ⟨k.val + 1, by omega⟩ * delta ^ (k.val + 1) := by
      simpa only [qsConsReply_eta hd rep] using
        qsPolySum_qsConsReply hd (rep ⟨0, hd⟩) (fun k : Fin (d - 1) => rep ⟨k.val + 1, by omega⟩)
          delta
    have hc0 : qsMaskedCheckValue d constraints delta q d_corr r -
        ∑ k : Fin (d - 1), rep ⟨k.val + 1, by omega⟩ * delta ^ (k.val + 1) = rep ⟨0, hd⟩ :=
      sub_eq_iff_eq_add.mpr (by rw [hc, hsum, add_comm])
    exact congrArg f ((qsConsReply_eta hd rep).symm.trans (congrArg (qsConsReply d · _) hc0.symm))

/-- Exact simulation of the entire honest receiver view in `voleWorld F (n + (d - 1))` for any
degree `d ≥ 1` and any degree-`≤ d` constraint family over a finite commutative ring. The view
includes the receiver's private key and tags, all witness corrections, the public batch weights,
and all `d` masked reply coefficients. -/
theorem qsMaskedCheckView_eq_simulate {d : ℕ} (hd : 1 ≤ d)
    (constraints : ι → MvPolynomial (Fin n) F) (hdeg : ∀ i, (constraints i).totalDegree ≤ d)
    (w : Fin n → F) (hzero : ∀ i, MvPolynomial.eval w (constraints i) = 0) :
    qsMaskedCheckView d constraints w = ProbComp.eval (qsMaskedCheckSimulate d constraints) := by
  rw [qsMaskedCheckView_eq]
  simp only [pmf_norm, voleIdealDist, qsMaskedCheckSimulate, ProbComp.eval_uniform]
  pmf_swap with delta r
  rw [uniform_qsMaskedPrefix d w delta]
  congr 1 with q : 1
  congr 1 with d_corr : 1
  simp_rw [receiverView_qsMaskedPrefixEquiv_symm, voleSample, commit_qsMaskedPrefixEquiv_symm]
  exact uniform_qsMaskedReply hd constraints hdeg w delta q d_corr r hzero fun reply =>
    PMF.pure ((delta, q), (d_corr, (r, (reply, ()))))

/-- Full adaptive receiver view in `voleWorld F (n + (d - 1))` against an arbitrary role-local
receiver strategy `V`. The receiver may read its private setup share, sample private coins, choose
weights depending on its share, corrections, coins, and auxiliary input `z`, retain state, and
re-read its cached share after the reply and during termination. -/
@[expose] noncomputable def qsMaskedCheckReceiverView {Aux View : Type} (d : ℕ)
    (constraints : ι → MvPolynomial (Fin n) F)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + (d - 1)))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + (d - 1))))
        (qsMaskedCheckSpec F ι n d) View))
    (w : Fin n → F) (z : Aux) :
    PMF ((F × (Fin (n + (d - 1)) → F)) × Transcript (qsMaskedCheckSpec F ι n d) × View) :=
  (voleWorld F (n + (d - 1))).eval do
    let share ← ProbOracleComp.query (.inr ())
    let v ← liftVerifier (V z)
    let p ← liftProver ((qsMaskedCheck d constraints).prover () w)
    let (transcript, _, view) ← runAgainst (qsMaskedCheckSpec F ι n d)
      (ProverStrategy.hoist liftProver _ p) (VerifierStrategy.hoist liftVerifier _ v)
    return (share, transcript, view)

/-- Witness-free adaptive-receiver simulator for degree-`d` masked QuickSilver checks (`d ≥ 1`),
running the receiver's own initialization and captured continuations against a cached uniform
share. Corrections are delivered before the receiver chooses weights, and the `d - 1` higher
reply coefficients are sampled uniformly only after the weights and continuation are fixed. -/
@[expose] noncomputable def qsMaskedCheckReceiverSimulate {Aux View : Type} (d : ℕ)
    (constraints : ι → MvPolynomial (Fin n) F)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + (d - 1)))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + (d - 1))))
        (qsMaskedCheckSpec F ι n d) View))
    (z : Aux) :
    ProbComp ((F × (Fin (n + (d - 1)) → F)) × Transcript (qsMaskedCheckSpec F ι n d) × View) := do
  let delta ← ProbComp.uniform F
  let q ← ProbComp.uniform (Fin (n + (d - 1)) → F)
  let run := fun {α : Type} (program : ProbOracleComp (voleReceiverSpec F (n + (d - 1))) α) =>
    OracleComp.interpret (OracleComp.sumHandler OracleComp.query (fun _ => pure (delta, q))) program
  let v ← run (V z)
  let d_corr ← ProbComp.uniform (Fin n → F)
  let challenge ← run (v d_corr)
  let (r, continuation) ← run challenge
  let hiReply ← ProbComp.uniform (Fin (d - 1) → F)
  let c0 := qsMaskedCheckValue d constraints delta q d_corr r -
    ∑ k : Fin (d - 1), hiReply k * delta ^ (k.val + 1)
  let reply := qsConsReply d c0 hiReply
  let terminal ← run (continuation reply)
  let view ← run terminal
  return ((delta, q), (d_corr, r, reply, ()), view)

omit [CommRing F] [Fintype ι] [Fintype F] [DecidableEq F] [DecidableEq ι] in
/-- Evaluating a role-local `voleReceiverSpec` program with every setup query answered by a
fixed cached `share` maps private coin draws to `ProbComp.unifOracle` and setup queries to
`PMF.pure share`. -/
theorem eval_interpret_voleReceiver {m : ℕ} {α : Type} (share : F × (Fin m → F))
    (program : ProbOracleComp (voleReceiverSpec F m) α) :
    ProbComp.eval (OracleComp.interpret
      (OracleComp.sumHandler OracleComp.query (fun _ => pure share)) program) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun _ => PMF.pure share)) program := by
  change ProbComp.eval (OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifFin (fun _ => pure share)) program) = _
  rw [ProbOracleComp.eval_interpret]
  simp

private noncomputable def qsReceiverLaw (share : F × (Fin (n + (d - 1)) → F)) {α : Type}
    (program : ProbOracleComp (voleReceiverSpec F (n + (d - 1))) α) : PMF α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
    (fun _ => PMF.pure share)) program

private theorem qsMaskedCheckReceiverView_eq {Aux View : Type} (d : ℕ)
    (constraints : ι → MvPolynomial (Fin n) F)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + (d - 1)))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + (d - 1))))
        (qsMaskedCheckSpec F ι n d) View))
    (w : Fin n → F) (z : Aux) :
    qsMaskedCheckReceiverView d constraints V w z = (do
      let c ← voleIdealDist F (n + (d - 1))
      let v ← qsReceiverLaw c.receiverView (V z)
      let d_corr := voleCommitWitness w (fun i => c.u (Fin.castAdd (d - 1) i))
      let challenge ← qsReceiverLaw c.receiverView (v d_corr)
      let (r, continuation) ← qsReceiverLaw c.receiverView challenge
      let reply := qsMaskedCheckReply d constraints w c.u c.v r
      let terminal ← qsReceiverLaw c.receiverView (continuation reply)
      let view ← qsReceiverLaw c.receiverView terminal
      return (c.receiverView, (d_corr, r, reply, ()), view)) := by
  unfold qsMaskedCheckReceiverView
  rw [voleWorld_eval]
  simp only [pmf_norm, interp_norm, VOLECorrelation.senderView, interpret_liftVerifier]
  congr 1 with c : 1
  simp [qsReceiverLaw, qsMaskedCheck, liftProver, ProbOracleComp.query, OracleComp.sumHandler,
    runAgainst, ProverStrategy.hoist, VerifierStrategy.hoist, qsMaskedCheckSpec, threeMoveSpec,
    interpret_liftVerifier, PMF.map, Function.comp_def]

omit [DecidableEq F] [DecidableEq ι] in
private theorem qsMaskedCheckReceiverSimulate_eq {Aux View : Type} (d : ℕ)
    (constraints : ι → MvPolynomial (Fin n) F)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + (d - 1)))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + (d - 1))))
        (qsMaskedCheckSpec F ι n d) View))
    (z : Aux) :
    ProbComp.eval (qsMaskedCheckReceiverSimulate d constraints V z) = (do
      let delta ← PMF.uniformOfFintype F
      let q ← PMF.uniformOfFintype (Fin (n + (d - 1)) → F)
      let v ← qsReceiverLaw (delta, q) (V z)
      let d_corr ← PMF.uniformOfFintype (Fin n → F)
      let challenge ← qsReceiverLaw (delta, q) (v d_corr)
      let (r, continuation) ← qsReceiverLaw (delta, q) challenge
      let hiReply ← PMF.uniformOfFintype (Fin (d - 1) → F)
      let c0 := qsMaskedCheckValue d constraints delta q d_corr r -
        ∑ k : Fin (d - 1), hiReply k * delta ^ (k.val + 1)
      let reply := qsConsReply d c0 hiReply
      let terminal ← qsReceiverLaw (delta, q) (continuation reply)
      let view ← qsReceiverLaw (delta, q) terminal
      return ((delta, q), (d_corr, r, reply, ()), view)) := by
  simp [qsMaskedCheckReceiverSimulate, ProbComp.eval_bind, ProbComp.eval_uniform,
    eval_interpret_voleReceiver, qsReceiverLaw, PMF.map, Function.comp_def]

/-- Exact simulation of the full adaptive receiver view in `voleWorld F (n + (d - 1))` for any
degree `d ≥ 1` and any degree-`≤ d` constraint family over a finite commutative ring, against any
role-local receiver strategy `V`. The equality preserves the receiver's private setup share, full
public transcript, and arbitrary terminal view, including pre-challenge state and post-reply
cached-share reads. -/
theorem qsMaskedCheckReceiverView_eq_simulate {Aux View : Type} {d : ℕ} (hd : 1 ≤ d)
    (constraints : ι → MvPolynomial (Fin n) F) (hdeg : ∀ i, (constraints i).totalDegree ≤ d)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + (d - 1)))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + (d - 1))))
        (qsMaskedCheckSpec F ι n d) View))
    (w : Fin n → F) (z : Aux)
    (hzero : ∀ i, MvPolynomial.eval w (constraints i) = 0) :
    qsMaskedCheckReceiverView d constraints V w z =
      ProbComp.eval (qsMaskedCheckReceiverSimulate d constraints V z) := by
  rw [qsMaskedCheckReceiverView_eq, qsMaskedCheckReceiverSimulate_eq]
  simp only [pmf_norm, voleIdealDist]
  pmf_swap with delta
  rw [uniform_qsMaskedPrefix d w delta]
  simp_rw [receiverView_qsMaskedPrefixEquiv_symm, voleSample, commit_qsMaskedPrefixEquiv_symm]
  pmf_swap with q v d_corr challenge pair
  rcases pair with ⟨r, continuation⟩
  exact uniform_qsMaskedReply hd constraints hdeg w delta q d_corr r hzero fun reply =>
    (qsReceiverLaw (delta, q) (continuation reply)).bind fun terminal =>
      (qsReceiverLaw (delta, q) terminal).bind fun view =>
        PMF.pure ((delta, q), (d_corr, r, reply, ()), view)

omit [DecidableEq F] [DecidableEq ι] in
/-- Every adaptively simulated transcript satisfies `QSMaskedCheckAccepts` when `1 ≤ d`, even
when the weights were chosen adaptively from the share, corrections, and private coins. -/
theorem qsMaskedCheckReceiverSimulate_accepts {Aux View : Type} {d : ℕ} (hd : 1 ≤ d)
    (constraints : ι → MvPolynomial (Fin n) F)
    (V : Aux → ProbOracleComp (voleReceiverSpec F (n + (d - 1)))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec F (n + (d - 1))))
        (qsMaskedCheckSpec F ι n d) View))
    (z : Aux)
    {share : F × (Fin (n + (d - 1)) → F)}
    {transcript : Transcript (qsMaskedCheckSpec F ι n d)} {view : View}
    (hv : (share, transcript, view) ∈
      (ProbComp.eval (qsMaskedCheckReceiverSimulate d constraints V z)).support) :
    QSMaskedCheckAccepts d constraints share transcript := by
  rw [qsMaskedCheckReceiverSimulate_eq] at hv
  supp_cases hv
  change qsMaskedCheckValue d constraints _ _ _ _ = qsPolySum d (qsConsReply d _ _) _
  rw [qsPolySum_qsConsReply hd]
  ring

end MaskedZK

/-! ### Soundness over Challenge Embeddings and Batched Constraints -/

section Soundness

variable {F : Type} [Field F]

/-- Residual difference polynomial `P - ∑ k < d, a k * X ^ k` tested by degree-`d` QuickSilver. -/
private noncomputable def qsDiffPoly (d : ℕ) (P : Polynomial F) (a : Fin d → F) :
    Polynomial F :=
  P - ∑ k : Fin d, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)

private theorem eval_qsDiffPoly (d : ℕ) (P : Polynomial F) (a : Fin d → F) (delta : F) :
    (qsDiffPoly d P a).eval delta = P.eval delta - qsPolySum d a delta := by
  simp only [qsDiffPoly, qsPolySum, Polynomial.eval_sub, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem coeff_qsDiffPoly_top (d : ℕ) (P : Polynomial F) (a : Fin d → F) :
    (qsDiffPoly d P a).coeff d = P.coeff d := by
  rw [qsDiffPoly, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  refine sub_eq_self.mpr (Finset.sum_eq_zero fun k _ => ?_)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h => (Nat.ne_of_gt k.isLt h).elim, mul_zero]

private theorem qsDiffPoly_ne_zero (d : ℕ) (P : Polynomial F) (a : Fin d → F)
    (hne : P.coeff d ≠ 0) :
    qsDiffPoly d P a ≠ 0 :=
  fun h => hne ((coeff_qsDiffPoly_top d P a).symm.trans (by simp [h]))

private theorem natDegree_qsDiffPoly_le {d : ℕ} {P : Polynomial F} (hdeg : P.natDegree ≤ d)
    (a : Fin d → F) :
    (qsDiffPoly d P a).natDegree ≤ d := by
  nat_degree [qsDiffPoly]

/-- For any injective challenge map `ι : C ↪ F` and any polynomial `P` of degree at most `d` with
nonzero degree-`d` coefficient, at most `d` challenges satisfy `P.eval (ι c) = qsPolySum d a (ι c)`.
-/
theorem card_filter_qsCheck_le {C : Type} [Fintype C] [DecidableEq F]
    {d : ℕ} (ι : C ↪ F) {P : Polynomial F} (hdeg : P.natDegree ≤ d) (hne : P.coeff d ≠ 0)
    (a : Fin d → F) :
    (Finset.univ.filter fun c : C => P.eval (ι c) = qsPolySum d a (ι c)).card ≤ d :=
  (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (qsDiffPoly_ne_zero d P a hne)
    ι.injective.injOn fun c hc => by
      simpa only [eval_qsDiffPoly, sub_eq_zero] using (Finset.mem_filter.mp hc).2).trans
    (natDegree_qsDiffPoly_le hdeg a)

/-- **Degree-`d` QuickSilver soundness over an arbitrary challenge embedding `ι : C ↪ F`**: a fixed
degree-`≤ d` polynomial with nonzero degree-`d` coefficient passes against an arbitrary reply `a`
for a uniform challenge in `C` with probability at most `d / |C|`. -/
theorem toOuterMeasure_qsCheck_le_of_embedding {C : Type} [Fintype C] [Nonempty C]
    {d : ℕ} (ι : C ↪ F) {P : Polynomial F} (hdeg : P.natDegree ≤ d) (hne : P.coeff d ≠ 0)
    (a : Fin d → F) :
    (PMF.uniformOfFintype C).toOuterMeasure {c | P.eval (ι c) = qsPolySum d a (ι c)} ≤
      (d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
  gcongr
  exact_mod_cast card_filter_qsCheck_le ι hdeg hne a

/-- Full-field specialization (`ι = Function.Embedding.refl F`) giving error at most `d / |F|`. -/
theorem toOuterMeasure_qsCheck_le [Fintype F] {d : ℕ} {P : Polynomial F}
    (hdeg : P.natDegree ≤ d) (hne : P.coeff d ≠ 0) (a : Fin d → F) :
    (PMF.uniformOfFintype F).toOuterMeasure {delta | P.eval delta = qsPolySum d a delta} ≤
      (d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  toOuterMeasure_qsCheck_le_of_embedding (Function.Embedding.refl F) hdeg hne a

private theorem toOuterMeasure_qsHomogSum_bind_le [DecidableEq F] {C ι : Type}
    [Fintype C] [Nonempty C] [Fintype ι] {n d : ℕ} (ι_C : C ↪ F)
    (constraints : ι → MvPolynomial (Fin n) F)
    (hdeg : ∀ i, (constraints i).totalDegree ≤ d) (w v : Fin n → F) (weights : ι → F)
    (hne : ∑ i : ι, weights i * MvPolynomial.eval w (constraints i) ≠ 0)
    (replies : PMF (Fin d → F)) :
    (replies.bind fun reply => (PMF.uniformOfFintype C).bind fun c =>
      PMF.pure (decide ((∑ i : ι, Polynomial.C (weights i) *
        qsHomogPoly d (constraints i) w v).eval (ι_C c) =
          qsPolySum d reply (ι_C c)))).toOuterMeasure {true} ≤
      (d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  classical
  let P_batch : Polynomial F :=
    ∑ i : ι, Polynomial.C (weights i) * qsHomogPoly d (constraints i) w v
  have hdeg_b : P_batch.natDegree ≤ d := by
    have _ (i : ι) := natDegree_qsHomogPoly_le (hdeg i) w v
    nat_degree
  have hne_b : P_batch.coeff d ≠ 0 := by
    simpa only [P_batch, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      coeff_qsHomogPoly_eq_eval (hdeg _) w v] using hne
  refine PMF.toOuterMeasure_bind_le replies _ {true} fun reply => ?_
  change ((PMF.uniformOfFintype C).map fun c =>
      decide (P_batch.eval (ι_C c) = qsPolySum d reply (ι_C c))).toOuterMeasure {true} ≤ _
  rw [PMF.toOuterMeasure_map_apply]
  exact (MeasureTheory.measure_mono fun c hc => of_decide_eq_true hc).trans
    (toOuterMeasure_qsCheck_le_of_embedding ι_C hdeg_b hne_b reply)

/-- Scalar-batched arbitrary-degree QuickSilver soundness: given `t` degree-`≤ d` multivariate
constraints `constraints`, scalar challenge `chi ← uniformOfFintype F`, adaptive reply
`a chi`, and hidden key `c ← uniformOfFintype C` via `ι : C ↪ F`, any false witness passes with
probability at most `t / |F| + d / |C|`, generalizing the `d = 2` scalar-challenge check in
`VOLE.MulCheck` to any `d`. -/
theorem toOuterMeasure_qsHomogScalarBatch_le [Fintype F] [DecidableEq F] {C : Type}
    [Fintype C] [Nonempty C] {n t d : ℕ} (ι : C ↪ F)
    (constraints : Fin t → MvPolynomial (Fin n) F)
    (hdeg : ∀ i, (constraints i).totalDegree ≤ d) (w v : Fin n → F)
    (hfalse : ∃ i, MvPolynomial.eval w (constraints i) ≠ 0)
    (a : F → PMF (Fin d → F)) :
    (do
      let chi ← PMF.uniformOfFintype F
      let reply ← a chi
      let c ← PMF.uniformOfFintype C
      let P_batch := ∑ i : Fin t,
        Polynomial.C (quickSilverWeight chi i) * qsHomogPoly d (constraints i) w v
      return decide (P_batch.eval (ι c) = qsPolySum d reply (ι c))).toOuterMeasure {true} ≤
      (t : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + (d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞) := by
  let pre : Set F :=
    {chi | ∑ i : Fin t, quickSilverWeight chi i * MvPolynomial.eval w (constraints i) ≠ 0}
  refine (PMF.toOuterMeasure_bind_failure_le (PMF.uniformOfFintype F) _ pre {true}
    ((d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) fun chi _ hchi =>
      toOuterMeasure_qsHomogSum_bind_le ι constraints hdeg w v (quickSilverWeight chi)
        hchi (a chi)).trans ?_
  gcongr
  simpa only [pre, Set.compl_ofPred, not_not] using
    toOuterMeasure_quickSilverWeight_sum_eq_zero_le
      (fun i => MvPolynomial.eval w (constraints i)) hfalse

/-- Independent-weight arbitrary-degree QuickSilver soundness: given fixed degree-`≤ d`
constraints, witness/mask vectors `(w, v)` violating at least one constraint, uniform independent
weights `r ← uniformOfFintype (ι → F)`, adaptive reply `a r`, and hidden key
`c ← uniformOfFintype C` via `ι_C : C ↪ F`, any false witness passes with probability at most
`1 / |F| + (1 - 1 / |F|) * (d / |C|)`. -/
theorem toOuterMeasure_qsHomogLinearBatch_le [Fintype F] [DecidableEq F] {C ι : Type}
    [Fintype C] [Nonempty C] [Fintype ι] [DecidableEq ι] {n d : ℕ} (ι_C : C ↪ F)
    (constraints : ι → MvPolynomial (Fin n) F)
    (hdeg : ∀ i, (constraints i).totalDegree ≤ d) (w v : Fin n → F)
    (hfalse : ∃ i, MvPolynomial.eval w (constraints i) ≠ 0)
    (a : (ι → F) → PMF (Fin d → F)) :
    (do
      let r ← PMF.uniformOfFintype (ι → F)
      let reply ← a r
      let c ← PMF.uniformOfFintype C
      let P_batch := ∑ i : ι, Polynomial.C (r i) * qsHomogPoly d (constraints i) w v
      return decide (P_batch.eval (ι_C c) = qsPolySum d reply (ι_C c))).toOuterMeasure {true} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * ((d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) :=
  toOuterMeasure_uniform_linearBatch_le (fun i => MvPolynomial.eval w (constraints i)) hfalse _
    {true} fun r hr => toOuterMeasure_qsHomogSum_bind_le ι_C constraints hdeg w v r hr (a r)

/-- Single-shot independent-weight soundness of `qsMaskedCheckValue`: for any fixed sender VOLE
vectors `(u, v)` and correction `d_corr : Fin n → F` whose effective committed witness
`w' i := u (Fin.castAdd (d - 1) i) + d_corr i` violates at least one constraint, an adaptive
prover receiving uniform weights `r ← uniformOfFintype (ι → F)` and verified against an
independent hidden key `c ← uniformOfFintype C` via `ι_C : C ↪ F` (where `q := fun j =>
u j * ι_C c + v j`) passes with probability at most `1 / |F| + (1 - 1 / |F|) * (d / |C|)`. -/
theorem toOuterMeasure_qsMaskedCheckValue_le [Fintype F] [DecidableEq F] {C ι : Type}
    [Fintype C] [Nonempty C] [Fintype ι] [DecidableEq ι] {n d : ℕ} (ι_C : C ↪ F)
    (constraints : ι → MvPolynomial (Fin n) F)
    (hdeg : ∀ i, (constraints i).totalDegree ≤ d)
    (u v : Fin (n + (d - 1)) → F) (d_corr : Fin n → F)
    (hfalse : ∃ i, MvPolynomial.eval (fun j => u (Fin.castAdd (d - 1) j) + d_corr j)
      (constraints i) ≠ 0)
    (a : (ι → F) → PMF (Fin d → F)) :
    (do
      let r ← PMF.uniformOfFintype (ι → F)
      let reply ← a r
      let c ← PMF.uniformOfFintype C
      let q : Fin (n + (d - 1)) → F := fun j => u j * ι_C c + v j
      return decide (qsMaskedCheckValue d constraints (ι_C c) q d_corr r =
        qsPolySum d reply (ι_C c))).toOuterMeasure {true} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * ((d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) := by
  let w' : Fin n → F := fun j => u (Fin.castAdd (d - 1) j) + d_corr j
  let v_w : Fin n → F := fun j => v (Fin.castAdd (d - 1) j)
  let mask : Fin d → F :=
    qsMaskCoeff d (fun k => u (Fin.natAdd n k)) (fun k => v (Fin.natAdd n k))
  have hval (r : ι → F) (c : C) (reply : Fin d → F) :
      (qsMaskedCheckValue d constraints (ι_C c) (fun j => u j * ι_C c + v j) d_corr r =
        qsPolySum d reply (ι_C c)) ↔
      ((∑ i : ι, Polynomial.C (r i) * qsHomogPoly d (constraints i) w' v_w).eval (ι_C c) =
        qsPolySum d (reply - mask) (ι_C c)) := by
    have hadj : voleAdjustReceiver (fun j => u (Fin.castAdd (d - 1) j) * ι_C c +
        v (Fin.castAdd (d - 1) j)) d_corr (ι_C c) = fun j => w' j * ι_C c + v_w j :=
      funext fun j => by
        dsimp only [voleAdjustReceiver, w', v_w]
        ring
    change (∑ i : ι, r i * qsHomogVerifierValue d (constraints i) (ι_C c) _) +
        qsMaskValue d _ (ι_C c) = qsPolySum d reply (ι_C c) ↔ _
    simp only [hadj, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      eval_qsHomogPoly]
    rw [qsMaskValue, ← qsPolySum_qsMaskCoeff]
    simp only [qsPolySum, mask, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, eq_sub_iff_add_eq]
  refine le_of_eq_of_le (congrArg (PMF.toOuterMeasure · {true}) ?_)
    (toOuterMeasure_qsHomogLinearBatch_le ι_C constraints hdeg w' v_w hfalse
      fun r => (a r).map fun rep => rep - mask)
  simp only [pmf_norm]
  pmf_swap with r reply c
  exact congrArg PMF.pure (decide_eq_decide.mpr (hval r c reply))

end Soundness

end Cslib.Crypto.Protocols.VOLE
