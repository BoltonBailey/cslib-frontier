/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Computability.Interactive.ThreeMove
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck
public import CslibFrontier.Crypto.Protocols.VOLE.World
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Full honest receiver views of masked VOLE multiplication checks

One fresh ideal VOLE coordinate blinds both affine reply coefficients. All wire corrections are
sent before the verifier's uniform public vector of weights. The mask coordinate receives no
correction and is used once. The prover accesses only the sender setup oracle; the receiver's
key and tags remain private. The full receiver view includes that private share and every public
message, not just the affine reply.

This module specializes the arbitrary-degree QuickSilver protocol `qsMaskedCheck` from
`VOLE.HigherDegreeCheck` to `d = 2` on multiplication-gate constraints
`maskedMulCheckConstraints`, presenting the `Fin 2 → F` reply vector as the affine pair
`(slope, const)` via `qsReplyPairEquiv`. The computable formulas `maskedMulCheckReply` and
`maskedMulCheckValue` are retained and proved equal to their degree-`2` `HigherDegreeCheck`
counterparts over every commutative ring; all completeness, simulation, and soundness theorems
follow directly from `VOLE.HigherDegreeCheck`.

This is the masking step in [BaumEtAl2023FAEST], §2.3.2, printed pp.12–13, adapted to full-field
wires and independent vector weights. The source uses subfield wires and scalar-power batching.
The result concerns one honest execution in an ideal correlation world; it does not establish
malicious-verifier ZK, VOLE-in-the-head security, or a certified efficient implementation.

## Main definitions

* `qsReplyPairEquiv`, `qsTranscriptToMasked`, `maskedMulCheckConstraints`: degree-`2` adapter
  between `qsMaskedCheckSpec F ι n 2` and `maskedMulCheckSpec F ι n`.
* `maskedMulCheckSpec`, `maskedMulCheck`: the correction/challenge/reply interaction,
  instantiating `qsMaskedCheck 2`.
* `maskedMulCheckView`: the complete view in the cached ideal VOLE world, instantiating
  `qsMaskedCheckView 2`.
* `maskedMulCheckSimulate`: a witness-free simulator for that view, instantiating
  `qsMaskedCheckSimulate 2`.
* `MaskedMulCheckAccepts`: the receiver's masked verification equation on a share and transcript.

## Main results

* `maskedMulCheckValue_eq_qsMaskedCheckValue`, `maskedMulCheckReply_eq_qsMaskedCheckReply`,
  `maskedMulCheckAccepts_iff_qsMaskedCheckAccepts`: exact `d = 2` specialization bridges.
* `maskedMulCheck_complete`: completeness of the actual reduction in the ideal world.
* `maskedMulCheckView_eq_run`: agreement of `maskedMulCheckView` with direct `maskedMulCheck`
  execution in `voleWorld`.
* `maskedMulCheckView_eq_simulate`: exact simulation of the entire honest receiver view.
* `maskedMulCheckView_closeTo_simulate`: the corresponding zero-error closeness statement.
* `maskedMulCheckSimulate_accepts`: every simulated view satisfies verification.
* `toOuterMeasure_maskedMulCheckValue_le`: independent-weight soundness specializing
  `toOuterMeasure_qsMaskedCheckValue_le` at `d = 2`.

The honest-view law needs only a finite commutative ring. Soundness bounds require a field.

## References

* [C. Baum et al., *FAEST: Algorithm Specifications*, version 1.0][BaumEtAl2023FAEST]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Probability Interactive Interactive.Spec
open scoped BigOperators ENNReal

variable {F ι : Type} {n : ℕ}

/-- Wire corrections, public weights, then the blinded affine coefficients. This specializes
the existing three-round message shape; it does not assert Sigma-protocol security properties. -/
abbrev maskedMulCheckSpec (F ι : Type) (n : ℕ) : Spec :=
  threeMoveSpec (Fin n → F) (ι → F) (F × F)

/-- Equivalence between degree-`2` QuickSilver reply vectors indexed by degree (`0` constant,
`1` linear) and affine pairs `(slope, const)` representing `slope * Δ + const`. -/
@[expose] def qsReplyPairEquiv {R : Type} : (Fin 2 → R) ≃ R × R where
  toFun reply := (reply 1, reply 0)
  invFun ab j := if j.val = 0 then ab.2 else ab.1
  left_inv reply := by
    funext j
    fin_cases j <;> rfl
  right_inv _ := rfl

/-- Translate a degree-`2` `qsMaskedCheckSpec` transcript into a `maskedMulCheckSpec` transcript
by reindexing its `Fin 2 → F` reply as `(reply 1, reply 0)`. -/
@[expose] def qsTranscriptToMasked (t : Transcript (qsMaskedCheckSpec F ι n 2)) :
    Transcript (maskedMulCheckSpec F ι n) :=
  let (d, r, reply, ()) := t
  (d, r, qsReplyPairEquiv reply, ())

section Ring

variable [CommRing F]

/-- Degree-`2` multivariate polynomial constraints `X (left i) * X (right i) - X (output i)` for
a family of multiplication gates. -/
@[expose] noncomputable def maskedMulCheckConstraints (left right output : ι → Fin n) :
    ι → MvPolynomial (Fin n) F :=
  fun i => qsMulGatePoly (left i) (right i) (output i)

/-- Every multiplication-gate constraint has total degree at most `2`. -/
theorem totalDegree_maskedMulCheckConstraints_le (left right output : ι → Fin n) (i : ι) :
    (maskedMulCheckConstraints (F := F) left right output i).totalDegree ≤ 2 :=
  totalDegree_qsMulGatePoly_le (left i) (right i) (output i)

/-- A wire assignment vanishes on a multiplication-gate constraint iff the gate equation holds. -/
theorem eval_maskedMulCheckConstraints_eq_zero_iff (left right output : ι → Fin n)
    (w : Fin n → F) (i : ι) :
    MvPolynomial.eval w (maskedMulCheckConstraints left right output i) = 0 ↔
      w (left i) * w (right i) = w (output i) := by
  simp [maskedMulCheckConstraints, qsMulGatePoly, sub_eq_zero]

/-- Evaluating a degree-`2` QuickSilver reply vector at `delta` gives the affine form
`reply 1 * delta + reply 0`. -/
private theorem qsPolySum_two_eq (reply : Fin 2 → F) (delta : F) :
    qsPolySum 2 reply delta = reply 1 * delta + reply 0 := by
  simp only [qsPolySum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  ring

private theorem fin_natAdd_zero_eq_last (m : ℕ) :
    Fin.natAdd m (0 : Fin 1) = Fin.last m :=
  Fin.ext (Nat.add_zero m)

variable [Fintype ι]

/-- Honest reply, using the final setup coordinate only as a fresh affine mask.
The public index maps identify the two inputs and output of each multiplication gate. -/
@[expose] def maskedMulCheckReply (left right output : ι → Fin n) (w : Fin n → F)
    (u v : Fin (n + 1) → F) (r : ι → F) : F × F :=
  ((∑ i, r i * voleMulCrossTerm (w (left i)) (v (left i).castSucc)
      (w (right i)) (v (right i).castSucc) (v (output i).castSucc)) + u (Fin.last n),
    (∑ i, r i * voleMulConstTerm (v (left i).castSucc) (v (right i).castSucc)) +
      v (Fin.last n))

/-- The receiver's weighted check, including the tag of the fresh mask coordinate. -/
@[expose] def maskedMulCheckValue (left right output : ι → Fin n) (delta : F)
    (q : Fin (n + 1) → F) (d : Fin n → F) (r : ι → F) : F :=
  let adjusted := voleAdjustReceiver (Fin.init q) d delta
  (∑ i, r i * (adjusted (left i) * adjusted (right i) - adjusted (output i) * delta)) +
    q (Fin.last n)

/-- The receiver's masked verification equation on its private share `(delta, q)` and a
transcript `(d, r, (a, b), ())` of corrections, weights and reply:
`maskedMulCheckValue left right output delta q d r = a * delta + b`. -/
abbrev MaskedMulCheckAccepts (left right output : ι → Fin n) :
    F × (Fin (n + 1) → F) → Transcript (maskedMulCheckSpec F ι n) → Prop :=
  fun (delta, q) (d, r, (a, b), ()) =>
    maskedMulCheckValue left right output delta q d r = a * delta + b

/-- `maskedMulCheckValue` coincides with `qsMaskedCheckValue 2` on
`maskedMulCheckConstraints`. -/
theorem maskedMulCheckValue_eq_qsMaskedCheckValue (left right output : ι → Fin n) (delta : F)
    (q : Fin (n + 1) → F) (d : Fin n → F) (r : ι → F) :
    maskedMulCheckValue left right output delta q d r =
      qsMaskedCheckValue 2 (maskedMulCheckConstraints left right output) delta q d r := by
  simp only [maskedMulCheckValue, qsMaskedCheckValue, maskedMulCheckConstraints,
    qsHomogVerifierValue_qsMulGatePoly, qsMaskValue]
  have hmask : (∑ k : Fin (2 - 1), q (Fin.natAdd n k) * delta ^ (k : ℕ)) = q (Fin.last n) := by
    change (∑ k : Fin 1, q (Fin.natAdd n k) * delta ^ (k : ℕ)) = q (Fin.last n)
    simp [fin_natAdd_zero_eq_last]
  rw [hmask]
  rfl

/-- `maskedMulCheckReply` coincides with `qsReplyPairEquiv` applied to `qsMaskedCheckReply 2` on
`maskedMulCheckConstraints`. -/
theorem maskedMulCheckReply_eq_qsMaskedCheckReply (left right output : ι → Fin n)
    (w : Fin n → F) (u v : Fin (n + 1) → F) (r : ι → F) :
    maskedMulCheckReply left right output w u v r =
      qsReplyPairEquiv
        (qsMaskedCheckReply 2 (maskedMulCheckConstraints left right output) w u v r) := by
  have hcast : ∀ i : Fin n, Fin.castAdd (2 - 1) i = i.castSucc := fun _ => rfl
  refine Prod.ext ?_ ?_
  · simp only [maskedMulCheckReply, qsReplyPairEquiv, Equiv.coe_fn_mk, qsMaskedCheckReply,
      maskedMulCheckConstraints, qsHomogPoly_qsMulGatePoly, qsMaskCoeff, Fin.val_one,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C, hcast]
    simp [fin_natAdd_zero_eq_last]
  · simp only [maskedMulCheckReply, qsReplyPairEquiv, Equiv.coe_fn_mk, qsMaskedCheckReply,
      maskedMulCheckConstraints, qsHomogPoly_qsMulGatePoly, qsMaskCoeff, Fin.val_zero,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C, hcast]
    simp [fin_natAdd_zero_eq_last]

/-- Verification acceptance for `maskedMulCheck` matches `QSMaskedCheckAccepts 2` under
`qsTranscriptToMasked`. -/
theorem maskedMulCheckAccepts_iff_qsMaskedCheckAccepts (left right output : ι → Fin n)
    (share : F × (Fin (n + 1) → F)) (t : Transcript (qsMaskedCheckSpec F ι n 2)) :
    MaskedMulCheckAccepts left right output share (qsTranscriptToMasked t) ↔
      QSMaskedCheckAccepts 2 (maskedMulCheckConstraints left right output) share t := by
  rcases share with ⟨delta, q⟩
  rcases t with ⟨d, r, reply, ⟨⟩⟩
  simp only [qsTranscriptToMasked, MaskedMulCheckAccepts, QSMaskedCheckAccepts, qsReplyPairEquiv,
    Equiv.coe_fn_mk, maskedMulCheckValue_eq_qsMaskedCheckValue, qsPolySum_two_eq]

/-- Adding the fresh VOLE mask preserves honest completeness at every receiver key, directly
specializing `qsMaskedCheckReply_correct` at `d = 2`. -/
theorem maskedMulCheckReply_correct (left right output : ι → Fin n) (w : Fin n → F)
    (c : VOLECorrelation F (n + 1)) (hc : c.Valid) (r : ι → F)
    (h : ∀ i, w (left i) * w (right i) = w (output i)) :
    maskedMulCheckValue left right output c.delta c.w (voleCommitWitness w (Fin.init c.u)) r =
      (maskedMulCheckReply left right output w c.u c.v r).1 * c.delta +
        (maskedMulCheckReply left right output w c.u c.v r).2 := by
  rw [maskedMulCheckValue_eq_qsMaskedCheckValue, maskedMulCheckReply_eq_qsMaskedCheckReply]
  change qsMaskedCheckValue 2 (maskedMulCheckConstraints left right output) c.delta c.w
      (voleCommitWitness w (fun i => c.u (Fin.castAdd (2 - 1) i))) r = _
  simp only [qsReplyPairEquiv, Equiv.coe_fn_mk, ← qsPolySum_two_eq]
  exact qsMaskedCheckReply_correct 2 (maskedMulCheckConstraints left right output)
    (totalDegree_maskedMulCheckConstraints_le left right output) w c hc r
    fun i => (eval_maskedMulCheckConstraints_eq_zero_iff left right output w i).mpr (h i)

variable [Fintype F] [DecidableEq F] [DecidableEq ι]

/-- The actual public-coin reduction, obtained by specializing `qsMaskedCheck 2` to
`maskedMulCheckConstraints` and reindexing the final `Fin 2 → F` reply via `qsReplyPairEquiv`. -/
@[expose] noncomputable def maskedMulCheck (left right output : ι → Fin n) :
    Reduction (voleSenderSpec F (n + 1)) (voleReceiverSpec F (n + 1))
      (maskedMulCheckSpec F ι n) Unit (Fin n → F) Unit Unit where
  prover stmt w := do
    let p ← (qsMaskedCheck 2 (maskedMulCheckConstraints left right output)).prover stmt w
    return (show ProbOracleComp (voleSenderSpec F (n + 1))
      ((Fin n → F) × ((ι → F) → ProbOracleComp (voleSenderSpec F (n + 1))
        (ProbOracleComp (voleSenderSpec F (n + 1)) ((F × F) × (Unit × Unit))))) from do
      let (d, next) ← p
      return (d, fun r => do
        let final ← next r
        return (do
          let (reply, out) ← final
          return (qsReplyPairEquiv reply, out))))
  verifier := {
    samplers := (qsMaskedCheck 2 (maskedMulCheckConstraints left right output)).verifier.samplers
    decide := fun stmt challenges =>
      let spec := voleReceiverSpec F (n + 1) ⊕ₒ msgSpec (maskedMulCheckSpec F ι n)
      let translate :
          (q : Unit ⊕ MsgQuery (qsMaskedCheckSpec F ι n 2)) →
            OracleComp spec
              ((voleReceiverSpec F (n + (2 - 1)) ⊕ₒ msgSpec (qsMaskedCheckSpec F ι n 2)) q)
        | .inl () => OracleComp.query (spec := spec) (.inl ())
        | .inr (.inl ()) => OracleComp.query (spec := spec) (.inr (.inl ()))
        | .inr (.inr (.inl ())) => do
            let ab ← OracleComp.query (spec := spec) (.inr (.inr (.inl ())))
            return qsReplyPairEquiv.symm ab
        | .inr (.inr (.inr e)) => Empty.elim e
      OracleComp.interpret translate
        ((qsMaskedCheck 2 (maskedMulCheckConstraints left right output)).verifier.decide
          stmt challenges) }

/-- The reduction's actual verifier reads its private setup share and applies the masked check
to the two prover messages and the public challenge. -/
theorem maskedMulCheck_output (left right output : ι → Fin n)
    (t : Transcript (maskedMulCheckSpec F ι n)) :
    (maskedMulCheck left right output).verifier.output
      (oP := voleSenderSpec F (n + 1)) () t = (do
      let (delta, q) ← ProbOracleComp.query
        (spec := voleSenderSpec F (n + 1) ⊕ₒ voleReceiverSpec F (n + 1)) (.inr ())
      return if MaskedMulCheckAccepts left right output (delta, q) t then some () else none) := by
  rcases t with ⟨d, r, ab, ⟨⟩⟩
  let tQs : Transcript (qsMaskedCheckSpec F ι n 2) := (d, r, qsReplyPairEquiv.symm ab, ())
  have hcomp :
      (maskedMulCheck left right output).verifier.output
        (oP := voleSenderSpec F (n + 1)) () (d, r, ab, ()) =
      (qsMaskedCheck 2 (maskedMulCheckConstraints left right output)).verifier.output
        (oP := voleSenderSpec F (n + 1)) () tQs := by
    unfold Verifier.output maskedMulCheck
    rw [OracleComp.interpret_interpret]
    congr 1
    funext q
    rcases q with ⟨⟩ | (q | (q | e))
    · simp [OracleComp.sumHandler]
    · cases q
      simp [OracleComp.sumHandler, Transcript.answer, OracleInterface.full, tQs]
    · cases q
      let spec := voleReceiverSpec F (n + 1) ⊕ₒ msgSpec (maskedMulCheckSpec F ι n)
      change OracleComp.interpret _ (do
        let ab ← OracleComp.query (spec := spec) (.inr (.inr (.inl ())))
        pure (qsReplyPairEquiv.symm ab)) = _
      rw [OracleComp.interpret_bind, OracleComp.interpret_query]
      simp [OracleComp.sumHandler, Transcript.answer, OracleInterface.full, tQs]; rfl
    · exact e.elim
  rw [hcomp, qsMaskedCheck_output]
  congr 1 with ⟨delta, q⟩
  have hiff := maskedMulCheckAccepts_iff_qsMaskedCheckAccepts left right output (delta, q) tQs
  simp only [tQs, qsTranscriptToMasked, Equiv.apply_symm_apply] at hiff
  simp only [hiff, tQs]

private theorem maskedMulCheck_eval_run (left right output : ι → Fin n) (w : Fin n → F) :
    (voleWorld F (n + 1)).eval ((maskedMulCheck left right output).run () w) =
      ((voleWorld F (n + 1)).eval
        ((qsMaskedCheck 2 (maskedMulCheckConstraints left right output)).run () w)).map
        fun (t, out, res) => (qsTranscriptToMasked t, out, res) := by
  simp only [voleWorld_eval, Reduction.run, Verifier.execute, maskedMulCheck_output,
    qsMaskedCheck_output, PMF.map_bind, pmf_norm, interp_norm]
  congr 1 with c : 1
  simp only [maskedMulCheck, qsMaskedCheck, liftProver, runStrategy, maskedMulCheckSpec,
    qsMaskedCheckSpec, threeMoveSpec, interp_norm, pmf_norm,
    VOLECorrelation.senderView, ProbOracleComp.query, OracleComp.sumHandler]
  congr 1 with r : 1
  have hiff := maskedMulCheckAccepts_iff_qsMaskedCheckAccepts left right output
    (c.receiverView.1, c.receiverView.2)
    (voleCommitWitness w (fun i => c.u (Fin.castAdd (2 - 1) i)), r,
      qsMaskedCheckReply 2 (maskedMulCheckConstraints left right output) w c.u c.v r, ())
  simp only [qsTranscriptToMasked] at hiff ⊢
  simp only [hiff]

/-- Full honest receiver view, directly specializing `qsMaskedCheckView 2` via
`qsTranscriptToMasked`. See `maskedMulCheckView_eq_run` for equality with direct execution of
`maskedMulCheck` in `voleWorld`. -/
@[expose] noncomputable def maskedMulCheckView (left right output : ι → Fin n) (w : Fin n → F) :
    PMF ((F × (Fin (n + 1) → F)) × Transcript (maskedMulCheckSpec F ι n)) :=
  (qsMaskedCheckView 2 (maskedMulCheckConstraints left right output) w).map
    fun (receiver, t) => (receiver, qsTranscriptToMasked t)

/-- `maskedMulCheckView` matches running `maskedMulCheck` directly in `voleWorld F (n + 1)`. -/
theorem maskedMulCheckView_eq_run (left right output : ι → Fin n) (w : Fin n → F) :
    maskedMulCheckView left right output w =
      (voleWorld F (n + 1)).eval do
        let receiver ← ProbOracleComp.query (.inr ())
        let result ← (maskedMulCheck left right output).run () w
        return (receiver, result.1) := by
  simp only [maskedMulCheckView, qsMaskedCheckView, voleWorld_eval, Reduction.run,
    Verifier.execute, maskedMulCheck_output, qsMaskedCheck_output, PMF.map_bind, pmf_norm,
    interp_norm]
  congr 1 with c : 1
  simp only [maskedMulCheck, qsMaskedCheck, liftProver, runStrategy, maskedMulCheckSpec,
    qsMaskedCheckSpec, threeMoveSpec, interp_norm, pmf_norm,
    VOLECorrelation.senderView, ProbOracleComp.query, OracleComp.sumHandler,
    qsTranscriptToMasked]

/-- Witness-free simulation of the receiver's complete private share and public transcript,
directly specializing `qsMaskedCheckSimulate 2` via `qsTranscriptToMasked`. -/
@[expose] noncomputable def maskedMulCheckSimulate (left right output : ι → Fin n) :
    ProbComp ((F × (Fin (n + 1) → F)) × Transcript (maskedMulCheckSpec F ι n)) :=
  (fun (receiver, t) => (receiver, qsTranscriptToMasked t)) <$>
    qsMaskedCheckSimulate 2 (maskedMulCheckConstraints left right output)

omit [DecidableEq F] in
/-- Every simulated view satisfies the receiver's masked verification equation. -/
theorem maskedMulCheckSimulate_accepts (left right output : ι → Fin n)
    {view : (F × (Fin (n + 1) → F)) × Transcript (maskedMulCheckSpec F ι n)}
    (hv : view ∈ (ProbComp.eval (maskedMulCheckSimulate left right output)).support) :
    MaskedMulCheckAccepts left right output view.1 view.2 := by
  rw [maskedMulCheckSimulate, ProbComp.eval_map, PMF.mem_support_map_iff] at hv
  obtain ⟨⟨share, t⟩, ht, rfl⟩ := hv
  exact (maskedMulCheckAccepts_iff_qsMaskedCheckAccepts left right output share t).mpr
    (qsMaskedCheckSimulate_accepts (by decide : 1 ≤ 2)
      (maskedMulCheckConstraints left right output) ht)

/-- The actual honest execution accepts every satisfying wire assignment, in the same ideal
world used for the full-view simulation. -/
theorem maskedMulCheck_complete (left right output : ι → Fin n) :
    (maskedMulCheck left right output).Complete (voleWorld F (n + 1))
      (fun _ w => ∀ i, w (left i) * w (right i) = w (output i)) Interactive.Accept 0 := by
  intro statement w h
  cases statement
  rw [maskedMulCheck_eval_run, PMF.toOuterMeasure_map_apply]
  exact qsMaskedCheck_complete 2 (maskedMulCheckConstraints left right output)
    (totalDegree_maskedMulCheckConstraints_le left right output) () w
    fun i => (eval_maskedMulCheckConstraints_eq_zero_iff left right output w i).mpr (h i)

/-- Expanding the actual role-separated execution exposes exactly one ideal setup sample and
one subsequent public challenge. No sender-private data is included in the output view. -/
theorem maskedMulCheckView_eq (left right output : ι → Fin n) (w : Fin n → F) :
    maskedMulCheckView left right output w = (do
      let c ← voleIdealDist F (n + 1)
      let r ← PMF.uniformOfFintype (ι → F)
      return (c.receiverView, (voleCommitWitness w (Fin.init c.u),
        (r, (maskedMulCheckReply left right output w c.u c.v r, ()))))) := by
  rw [maskedMulCheckView, qsMaskedCheckView_eq]
  simp only [pmf_norm, qsTranscriptToMasked, maskedMulCheckReply_eq_qsMaskedCheckReply]
  rfl

/-- Perfect simulation of the full honest receiver view in the cached ideal VOLE world.
Every selected multiplication constraint must hold. Public parameters are the wire count, gate
index type and three index maps; the simulator receives no witness. The equality includes the
receiver's private key and raw tags, all public corrections, the public weights and both reply
coefficients. This is an exact semantic view law, not a plain-model or malicious-verifier ZK
claim. -/
theorem maskedMulCheckView_eq_simulate (left right output : ι → Fin n) (w : Fin n → F)
    (h : ∀ i, w (left i) * w (right i) = w (output i)) :
    maskedMulCheckView left right output w =
      ProbComp.eval (maskedMulCheckSimulate left right output) := by
  rw [maskedMulCheckView, maskedMulCheckSimulate, ProbComp.eval_map,
    qsMaskedCheckView_eq_simulate (by decide : 1 ≤ 2)
      (maskedMulCheckConstraints left right output)
      (totalDegree_maskedMulCheckConstraints_le left right output) w
      fun i => (eval_maskedMulCheckConstraints_eq_zero_iff left right output w i).mpr (h i)]

/-- No event on the complete receiver view distinguishes the honest execution from simulation. -/
theorem maskedMulCheckView_closeTo_simulate (left right output : ι → Fin n) (w : Fin n → F)
    (h : ∀ i, w (left i) * w (right i) = w (output i)) :
    CloseTo (maskedMulCheckView left right output w)
      (ProbComp.eval (maskedMulCheckSimulate left right output)) 0 := by
  rw [maskedMulCheckView_eq_simulate left right output w h]
  exact CloseTo.refl _

end Ring

section Field

/-- Single-shot independent-weight soundness of `maskedMulCheckValue` over any challenge embedding
`ι_C : C ↪ F`, directly specializing `toOuterMeasure_qsMaskedCheckValue_le` at `d = 2`. -/
theorem toOuterMeasure_maskedMulCheckValue_le [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : Type} [Fintype C] [Nonempty C] (ι_C : C ↪ F)
    (left right output : ι → Fin n) (u v : Fin (n + 1) → F) (d : Fin n → F)
    (hfalse : ∃ i, (Fin.init u + d) (left i) * (Fin.init u + d) (right i) ≠
      (Fin.init u + d) (output i))
    (a : (ι → F) → PMF (F × F)) :
    (do
      let r ← PMF.uniformOfFintype (ι → F)
      let ab ← a r
      let c ← PMF.uniformOfFintype C
      let q : Fin (n + 1) → F := fun j => u j * ι_C c + v j
      return decide (maskedMulCheckValue left right output (ι_C c) q d r =
        ab.1 * ι_C c + ab.2)).toOuterMeasure {true} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card C : ℝ≥0∞)) := by
  obtain ⟨i₀, hi₀⟩ := hfalse
  have hfalse' : ∃ i, MvPolynomial.eval (fun j => u (Fin.castAdd (2 - 1) j) + d j)
      (maskedMulCheckConstraints left right output i) ≠ 0 :=
    ⟨i₀, fun h0 => hi₀ ((eval_maskedMulCheckConstraints_eq_zero_iff left right output
      (Fin.init u + d) i₀).mp h0)⟩
  have hbound := toOuterMeasure_qsMaskedCheckValue_le (d := 2) ι_C
    (maskedMulCheckConstraints left right output)
    (totalDegree_maskedMulCheckConstraints_le left right output)
    u v d hfalse' (fun r => (a r).map qsReplyPairEquiv.symm)
  simp only [Nat.cast_ofNat] at hbound
  refine le_of_eq_of_le (congrArg (PMF.toOuterMeasure · {true}) ?_) hbound
  simp only [pmf_norm, maskedMulCheckValue_eq_qsMaskedCheckValue, qsPolySum_two_eq,
    qsReplyPairEquiv, Equiv.coe_fn_symm_mk, Fin.val_one, Fin.val_zero, one_ne_zero, ↓reduceIte]

end Field

end Cslib.Crypto.Protocols.VOLE
