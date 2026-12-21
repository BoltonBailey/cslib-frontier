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
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SumRing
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
  dsimp only [qsMaskedCheckValue]
  rw [← qsPolySum_qsMaskCoeff_eq_qsMaskValue d (fun k => c.u (Fin.natAdd n k))
      (fun k => c.v (Fin.natAdd n k)) _ c.delta fun k => hc (Fin.natAdd n k)]
  simp_rw [fun i => qsHomogVerifierValue_complete (hdeg i) w
    ⟨fun j => c.u (Fin.castAdd (d - 1) j), fun j => c.v (Fin.castAdd (d - 1) j), c.delta,
      fun j => c.w (Fin.castAdd (d - 1) j)⟩ (fun j => hc _) (hzero i)]
  sum_ring [qsPolySum, qsMaskedCheckReply]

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
  simp only [Verifier.output, qsMaskedCheck, interp_norm]
  rfl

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
  simp only [qsPolySum, Fin.sum_univ_succ, qsConsReply, Fin.val_zero, ↓reduceDIte, pow_zero,
    mul_one, Fin.val_succ, Nat.succ_ne_zero, add_tsub_cancel_right]
  rfl

omit [CommRing F] [Fintype ι] [Fintype F] [DecidableEq F] [DecidableEq ι] in
private theorem qsConsReply_eta {d : ℕ} (hd : 1 ≤ d) (reply : Fin d → F) :
    qsConsReply d (reply ⟨0, hd⟩) (fun k : Fin (d - 1) => reply ⟨k.val + 1, by omega⟩) = reply := by
  funext j
  simp only [qsConsReply]
  split_ifs <;> exact congrArg reply (Fin.ext (by grind))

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
  simp only [QSMaskedCheckAccepts, qsPolySum_qsConsReply hd]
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
    interp_norm, pmf_norm, OracleComp.interpret_interpret, VOLECorrelation.senderView,
    VOLECorrelation.receiverView, ProbComp.eval_uniform]
  rfl

/-- Perfect completeness of `qsMaskedCheck d constraints` in `voleWorld F (n + (d - 1))` for any
degree-`≤ d` constraint family. -/
theorem qsMaskedCheck_complete (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (hdeg : ∀ i, (constraints i).totalDegree ≤ d) :
    (qsMaskedCheck d constraints).Complete (voleWorld F (n + (d - 1)))
      (fun _ w => ∀ i, MvPolynomial.eval w (constraints i) = 0) Interactive.Accept 0 := by
  intro ⟨⟩ w h
  rw [voleWorld_eval, PMF.monad_bind_eq_bind]
  refine (PMF.toOuterMeasure_bind_failure_le _ _ Set.univ _ 0 fun c hc _ => ?_).trans_eq (by simp)
  rw [interpret_qsMaskedCheck_run]
  simp [VOLECorrelation.receiverView, QSMaskedCheckAccepts,
    qsMaskedCheckReply_correct d constraints hdeg w c (valid_of_mem_support_voleIdealDist hc)
      _ h, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Interactive.Accept]

theorem qsMaskedCheckView_eq (d : ℕ) (constraints : ι → MvPolynomial (Fin n) F)
    (w : Fin n → F) :
    qsMaskedCheckView d constraints w = (do
      let c ← voleIdealDist F (n + (d - 1))
      let r ← PMF.uniformOfFintype (ι → F)
      return (c.receiverView, (voleCommitWitness w (fun i => c.u (Fin.castAdd (d - 1) i)),
        (r, (qsMaskedCheckReply d constraints w c.u c.v r, ()))))) := by
  simp only [qsMaskedCheckView, voleWorld_eval, interp_norm, pmf_norm, interpret_qsMaskedCheck_run]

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
  congrArg (fun p => p.snd.fst) ((qsMaskedPrefixEquiv d w delta).apply_symm_apply (q, d_corr, b))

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
    funext k
    generalize hm : d - 1 - k.val = m
    induction m generalizing k with
    | zero => omega
    | succ step ih =>
      have hk := congrFun hhi k
      simp only [qsMaskedCheckReply, qsMaskCoeff, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
        qsMaskedPrefixEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right] at hk
      split_ifs at hk with hlt
      · rw [ih ⟨k.val + 1, hlt⟩ (by grind)] at hk
        exact add_left_cancel (add_left_cancel hk)
      · exact add_left_cancel (by simpa only [zero_add] using hk)
  · let uv := (qsMaskedPrefixEquiv d w delta).symm (q, d_corr, b)
    have hc := qsMaskedCheckReply_correct d constraints hdeg w
      (voleSample uv.1 uv.2 delta) (valid_voleSample _ _ _) r hzero
    rw [show (voleSample uv.1 uv.2 delta).w = q from
        congrArg Prod.fst ((qsMaskedPrefixEquiv d w delta).apply_symm_apply (q, d_corr, b)),
      voleSample, commit_qsMaskedPrefixEquiv_symm,
      ← qsConsReply_eta hd (qsMaskedCheckReply d constraints w uv.1 uv.2 r),
      qsPolySum_qsConsReply hd] at hc
    exact congrArg f <| (qsConsReply_eta hd _).symm.trans <|
      congrArg (qsConsReply d · _) (by linear_combination -hc)

/-- Exact simulation of the entire honest receiver view in `voleWorld F (n + (d - 1))` for any
degree `d ≥ 1` and any degree-`≤ d` constraint family over a finite commutative ring. The view
includes the receiver's private key and tags, all witness corrections, the public batch weights,
and all `d` masked reply coefficients. -/
theorem qsMaskedCheckView_eq_simulate {d : ℕ} (hd : 1 ≤ d)
    (constraints : ι → MvPolynomial (Fin n) F) (hdeg : ∀ i, (constraints i).totalDegree ≤ d)
    (w : Fin n → F) (hzero : ∀ i, MvPolynomial.eval w (constraints i) = 0) :
    qsMaskedCheckView d constraints w = ProbComp.eval (qsMaskedCheckSimulate d constraints) := by
  simp only [qsMaskedCheckView_eq, pmf_norm, voleIdealDist, qsMaskedCheckSimulate,
    ProbComp.eval_uniform]
  pmf_swap with delta r
  rw [uniform_qsMaskedPrefix d w delta]
  simp_rw [receiverView_qsMaskedPrefixEquiv_symm, voleSample, commit_qsMaskedPrefixEquiv_symm]
  pmf_swap with q d_corr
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
  simpa only [ProbComp.eval_pure] using ProbOracleComp.eval_interpret (fun _ => pure share) program

private noncomputable def qsReceiverLaw (share : F × (Fin (n + (d - 1)) → F)) {α : Type}
    (program : ProbOracleComp (voleReceiverSpec F (n + (d - 1))) α) : PMF α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
    (fun _ => PMF.pure share)) program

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
  simp [voleWorld_eval, pmf_norm, interp_norm, VOLECorrelation.senderView, qsMaskedCheck,
    liftProver, ProbOracleComp.query, runAgainst, ProverStrategy.hoist, VerifierStrategy.hoist,
    qsMaskedCheckSpec, threeMoveSpec, interpret_liftVerifier, qsReceiverLaw, PMF.map]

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
  exact uniform_qsMaskedReply hd constraints hdeg w delta q d_corr pair.1 hzero fun reply =>
    (qsReceiverLaw (delta, q) (pair.2 reply)).bind fun terminal =>
      (qsReceiverLaw (delta, q) terminal).bind fun view =>
        PMF.pure ((delta, q), (d_corr, pair.1, reply, ()), view)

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
  simp only [QSMaskedCheckAccepts, qsPolySum_qsConsReply hd]
  ring

end MaskedZK

/-! ### Soundness over Challenge Embeddings and Batched Constraints -/

section Soundness

variable {F : Type} [Field F]

/-- For any injective challenge map `ι : C ↪ F` and any polynomial `P` of degree at most `d` with
nonzero degree-`d` coefficient, at most `d` challenges satisfy `P.eval (ι c) = qsPolySum d a (ι c)`.
-/
theorem card_filter_qsCheck_le {C : Type} [Fintype C] [DecidableEq F]
    {d : ℕ} (ι : C ↪ F) {P : Polynomial F} (hdeg : P.natDegree ≤ d) (hne : P.coeff d ≠ 0)
    (a : Fin d → F) :
    (Finset.univ.filter fun c : C => P.eval (ι c) = qsPolySum d a (ι c)).card ≤ d := by
  let Q : Polynomial F := P - ∑ k : Fin d, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)
  have hQne : Q ≠ 0 := fun h => hne <| by
    simpa only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero,
      show ∀ k : Fin d, (d = (k : ℕ)) = False from fun k => eq_false (Nat.ne_of_gt k.isLt),
      ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero] using congrArg (·.coeff d) h
  refine (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hQne ι.injective.injOn fun c hc =>
    ?_).trans (by nat_degree [Q])
  simpa only [Q, qsPolySum, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] using
    (Finset.mem_filter.mp hc).2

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
  refine PMF.toOuterMeasure_bind_le replies _ {true} fun reply => ?_
  change ((PMF.uniformOfFintype C).map _).toOuterMeasure {true} ≤ _
  simpa only [PMF.toOuterMeasure_map_apply, Set.preimage, Set.mem_singleton_iff,
    decide_eq_true_eq] using toOuterMeasure_qsCheck_le_of_embedding ι_C
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_qsHomogPoly_le (hdeg i) w v))
      (by simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        coeff_qsHomogPoly_eq_eval (hdeg _) w v] using hne) reply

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
  refine (PMF.toOuterMeasure_bind_failure_le (PMF.uniformOfFintype F) _
    {chi | ∑ i : Fin t, quickSilverWeight chi i * MvPolynomial.eval w (constraints i) ≠ 0} {true}
    ((d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) fun chi _ hchi =>
      toOuterMeasure_qsHomogSum_bind_le ι constraints hdeg w v (quickSilverWeight chi)
        hchi (a chi)).trans (add_le_add ?_ le_rfl)
  simpa only [Set.compl_ofPred, not_not] using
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
  let mask := qsMaskCoeff d (fun k => u (Fin.natAdd n k)) (fun k => v (Fin.natAdd n k))
  refine le_of_eq_of_le (congrArg (PMF.toOuterMeasure · {true}) ?_)
    (toOuterMeasure_qsHomogLinearBatch_le ι_C constraints hdeg
      (fun j => u (Fin.castAdd (d - 1) j) + d_corr j)
      (fun j => v (Fin.castAdd (d - 1) j)) hfalse fun r => (a r).map (· - mask))
  simp only [pmf_norm]
  pmf_swap with r reply c
  refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
  have hadj : voleAdjustReceiver (fun j => u (Fin.castAdd (d - 1) j) * ι_C c +
      v (Fin.castAdd (d - 1) j)) d_corr (ι_C c) =
      fun j => (u (Fin.castAdd (d - 1) j) + d_corr j) * ι_C c + v (Fin.castAdd (d - 1) j) :=
    funext fun j => by rw [voleAdjustReceiver, add_right_comm, ← add_mul]
  simp only [qsMaskedCheckValue, hadj, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, eval_qsHomogPoly, qsMaskValue, ← qsPolySum_qsMaskCoeff, qsPolySum, mask,
    Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, eq_sub_iff_add_eq]

end Soundness

end Cslib.Crypto.Protocols.VOLE
