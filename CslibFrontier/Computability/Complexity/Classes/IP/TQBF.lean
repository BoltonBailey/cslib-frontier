/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Verifier
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import Mathlib.Algebra.Field.ZMod

/-!
# `TQBF` has an interactive proof

The machine verifier of `Cslib.Complexity.QBFProtocol.verifier` against a word prover behaves
exactly as the token-stream verifier `Cslib.Complexity.QBFProtocol.verifyAt` over `ZMod p`
against the typed prover that decodes the replies of the word prover to the messages encoding its
queries (`Cslib.Complexity.QBFProtocol.runWith_verdict`): the machine keeps every point and value
as the values below `p` of the points and values of the protocol, and every check of the machine
modulo `p` is the check of the protocol in `ZMod p`. Hence, on a closed formula, the verifier
accepts with the probability that the protocol accepts the claim that the arithmetization has
value `1` at the origin (`Cslib.Complexity.QBFProtocol.acceptProb_verifier_eq`).

**Soundness.** The samples give every residue probability at most `2 / p`, every round has degree
at most `D = 2 * size ψ`, and the arithmetization has at most `(size ψ + 1) * size ψ` operators, so
on a false closed formula every prover is accepted with probability at most
`(size ψ + 1) * size ψ * D * 2 / p ≤ 1 / 3`, as `p > 12 * size ψ ^ 2 * (size ψ + 1)`; a formula
with a free variable is rejected (`Cslib.Complexity.QBFProtocol.acceptProb_verifier_le`).

**Completeness.** The honest prover (`Cslib.Complexity.QBFProtocol.honestProver`) decodes the
subformula and the point from each message and encodes the honest reply, and is accepted with
probability `1` on every true closed formula
(`Cslib.Complexity.QBFProtocol.acceptProb_verifier_honestProver`).

Together with `Cslib.Complexity.QBFProtocol.isOraclePPTOn_verifier`, `TQBF ∈ IP`
(`Cslib.Complexity.TQBF_mem_IP`), with perfect completeness.

## Main definitions

* `Cslib.Complexity.QBFProtocol.verdict`: the verdict of the machine after a number of steps.
* `Cslib.Complexity.QBFProtocol.typedRespond`: the typed prover of a word prover.
* `Cslib.Complexity.QBFProtocol.honestProver`: the honest prover.

## Main results

* `Cslib.Complexity.QBFProtocol.runWith_verdict`: the machine simulates the protocol.
* `Cslib.Complexity.QBFProtocol.acceptProb_verifier_le`: soundness error `1 / 3`.
* `Cslib.Complexity.QBFProtocol.acceptProb_verifier_honestProver`: perfect completeness.
* `Cslib.Complexity.QBFProtocol.isInteractiveProof_verifier`: the interactive proof.
* `Cslib.Complexity.TQBF_mem_IP`: `TQBF ∈ IP`.

## References

* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 8.3][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity.QBFProtocol

open Polynomial (evalCoeffListMod natCast_evalCoeffListMod evalCoeffListMod_lt_modulus)

open Cslib.Logic.PL Polynomial Turing.MultiTapeTM Cslib.Probability
open Cslib.ProbOracleComp (runWith acceptProbWith)
open Machine
open scoped ENNReal

variable {S : Type}

/-! ### Verdicts of the machine -/

/-- The verdict of the machine after `n` steps from the state `st`. -/
noncomputable def verdict (I : LoopInput) (st : VState) (n : ℕ) : FunctionOracleComp Unit Bool :=
  VState.passed <$> OracleComp.iterate n (Machine.step I) st

private theorem verdict_succ (I : LoopInput) (st : VState) (n : ℕ) :
    verdict I st (n + 1) = Machine.step I st >>= fun st' => verdict I st' n := by
  rw [verdict, OracleComp.iterate_succ_bind, map_bind]
  rfl

/-- After a failed check the machine stays put and rejects. -/
private theorem verdict_of_passed_eq_false (I : LoopInput) {st : VState} (h : st.passed = false)
    (n : ℕ) :
    verdict I st n = pure false := by
  rw [verdict, OracleComp.iterate_eq_pure _ _ _ (by simp [Machine.step, h]), map_pure, h]

/-- Without tokens the machine stays put and accepts when every check passed. -/
theorem verdict_nil (I : LoopInput) (St : List Claim) (n : ℕ) :
    verdict I ⟨[], St, true⟩ n = pure true := by
  rw [verdict, OracleComp.iterate_eq_pure _ _ _ (by simp [Machine.step]), map_pure]

/-! ### The typed prover of a word prover -/

/-- The samples of the protocol: those of the machine, in `ZMod p`. -/
noncomputable def samplerOf (I : LoopInput) : ProbComp (ZMod I.modulus) :=
  (fun n : ℕ => (n : ZMod I.modulus)) <$> sampleMod I.modulus

/-- The message of the machine for a query of the protocol. -/
noncomputable def queryMessage (I : LoopInput) (q : QueryAt (ZMod I.modulus)) : List Bool :=
  encProd (encList encArithToken) encPt (q.formula.tokens ++ q.rest, canonPt I.xs q.point)

/-- The reply of the machine to a word, in `ZMod p`. -/
def decodeTyped (I : LoopInput) (word : List Bool) : List (ZMod I.modulus) :=
  (decodeReply I.modulus I.degree (word.take (replyLimit I.modulus I.degree))).map Nat.cast

/-- The typed prover of a word prover: the decoded reply of the word prover to the message of
the machine for the query. -/
noncomputable def typedRespond (I : LoopInput)
    (respond : Unit × List Bool → StateT S PMF (List Bool)) :
    QueryAt (ZMod I.modulus) → StateT S PMF (List (ZMod I.modulus)) :=
  fun q s => (respond ((), queryMessage I q) s).map fun y => (decodeTyped I y.1, y.2)

/-! ### The machine simulates the protocol -/

section Simulation

variable (respond : Unit × List Bool → StateT S PMF (List Bool)) (I : LoopInput)

private theorem val_natCast_of_lt {n : ℕ} (hn : n < I.modulus) :
    ((n : ZMod I.modulus)).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

private theorem step_cons (t : ArithQBF.Kind × ℕ) (ts : List (ArithQBF.Kind × ℕ))
    (St : List Claim) :
    Machine.step I ⟨t :: ts, St, true⟩ = stepAt t.1 ⟨I, ⟨t :: ts, St, true⟩⟩ := by
  simp only [Machine.step, List.isEmpty_cons, Bool.not_false, Bool.and_self, ↓reduceIte,
    List.headD_cons]

attribute [local simp] StepData.xs StepData.modulus StepData.degree StepData.tokens
  StepData.head StepData.top StepData.below replyOf step_cons

private theorem runWith_verdict_ask_ite
    {e : ArithQBF ℕ} {rest : List (ArithQBF.Kind × ℕ)} {r : ℕ → ZMod I.modulus}
    {c : ZMod I.modulus} {St : List Claim} {m n : ℕ} {s : S}
    {checkM : List Bool → Prop} [DecidablePred checkM]
    {nextM : List Bool → FunctionOracleComp Unit VState}
    {checkP : List (ZMod I.modulus) → Prop} [DecidablePred checkP]
    {nextP : List (ZMod I.modulus) →
      ProbOracleComp (fun _ : QueryAt (ZMod I.modulus) => List (ZMod I.modulus)) Bool}
    (hlen : e.tokens.length = n + 1)
    (hstep : Machine.step I ⟨e.tokens ++ rest, ⟨canonPt I.xs r, c.val⟩ :: St, true⟩ =
      ask ⟨I, ⟨e.tokens ++ rest, ⟨canonPt I.xs r, c.val⟩ :: St, true⟩⟩ >>= fun w =>
        if checkM w then nextM w
        else pure (reject ⟨I, ⟨e.tokens ++ rest, ⟨canonPt I.xs r, c.val⟩ :: St, true⟩⟩))
    (hiff : ∀ w, checkM w ↔ checkP ((decodeReply I.modulus I.degree w).map Nat.cast))
    (hpass : ∀ w s', checkP ((decodeReply I.modulus I.degree w).map Nat.cast) →
      (runWith respond (nextM w) s').bind (fun x => runWith respond (verdict I x.1 (n + m)) x.2) =
        (runWith (typedRespond I respond)
          (nextP ((decodeReply I.modulus I.degree w).map Nat.cast)) s').bind
          fun x => if x.1 then runWith respond (verdict I ⟨rest, St, true⟩ m) x.2
            else PMF.pure (false, x.2)) :
    runWith respond (verdict I ⟨e.tokens ++ rest, ⟨canonPt I.xs r, c.val⟩ :: St, true⟩
        (e.tokens.length + m)) s =
    (runWith (typedRespond I respond)
      (ProbOracleComp.query ⟨e, rest, r⟩ >>= fun l => if checkP l then nextP l else pure false)
      s).bind fun x => if x.1 then runWith respond (verdict I ⟨rest, St, true⟩ m) x.2
        else PMF.pure (false, x.2) := by
  rw [hlen, Nat.add_right_comm n 1 m, verdict_succ, ProbOracleComp.runWith_bind, hstep,
    ProbOracleComp.runWith_bind, ask, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map, PMF.bind_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    typedRespond, PMF.bind_map, PMF.bind_bind]
  change (respond ((), queryMessage I ⟨e, rest, r⟩) s).bind _ = _
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, decodeTyped, StepData.modulus,
    StepData.degree]
  by_cases h : checkP
      ((decodeReply I.modulus I.degree (y.1.take (replyLimit I.modulus I.degree))).map Nat.cast)
  · simp only [(hiff _).2 h, h, ↓reduceIte]
    exact hpass _ _ h
  · simp only [mt (hiff _).1 h, h, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind,
      reject, verdict_of_passed_eq_false I (st := ⟨_, _, false⟩) rfl, Bool.false_eq_true]

private theorem runWith_verdict_single (t : ArithQBF.Kind × ℕ) (rest : List (ArithQBF.Kind × ℕ))
    (r : ℕ → ZMod I.modulus) (c : ZMod I.modulus) (St : List Claim) (m : ℕ) (s : S)
    (b : Bool)
    (hstep : Machine.step I ⟨t :: rest, ⟨canonPt I.xs r, c.val⟩ :: St, true⟩ =
      pure ⟨rest, St, b⟩) :
    runWith respond (verdict I ⟨[t] ++ rest, ⟨canonPt I.xs r, c.val⟩ :: St, true⟩
        ([t].length + m)) s =
      (runWith (typedRespond I respond) (pure b) s).bind
        fun x => if x.1 then runWith respond (verdict I ⟨rest, St, true⟩ m) x.2
          else PMF.pure (false, x.2) := by
  rw [List.length_singleton, Nat.add_comm 1 m, verdict_succ, ProbOracleComp.runWith_bind,
    List.singleton_append, hstep, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure,
    PMF.pure_bind, PMF.pure_bind]
  cases b <;> simp [verdict_of_passed_eq_false, ProbOracleComp.runWith_pure]

/-- **The machine simulates the protocol.** From a state whose remaining tokens are those of `e`
followed by `rest`, and whose top claim holds the values below `p` of a point `r` on the variables
of `xs` and of a claimed value `c`, the machine checks `e` as the token-stream verifier checks the
claim that `e` has value `c` at `r`, against the typed prover of the word prover, and then goes on
with `rest` and the claims below. -/
theorem runWith_verdict (e : ArithQBF ℕ) (he : ∀ w ∈ e.vars, w ∈ I.xs)
    (rest : List (ArithQBF.Kind × ℕ)) (r : ℕ → ZMod I.modulus) (c : ZMod I.modulus)
    (St : List Claim) (m : ℕ) (s : S) :
    runWith respond (verdict I ⟨e.tokens ++ rest, ⟨canonPt I.xs r, c.val⟩ :: St, true⟩
        (e.tokens.length + m)) s =
      (runWith (typedRespond I respond) (verifyAt (samplerOf I) I.degree e rest r c) s).bind
        fun x => if x.1 then runWith respond (verdict I ⟨rest, St, true⟩ m) x.2
          else PMF.pure (false, x.2) := by
  induction e generalizing rest r c St m s with
  | var w =>
    exact runWith_verdict_single respond I _ rest r c St m s _ <| by
      simp [stepAt, lookupPt_canonPt r (he w (List.mem_singleton_self w)), mod_eq_val_mod_iff]
  | top | bot =>
    exact runWith_verdict_single respond I _ rest r c St m s _ <| by
      simp [-Nat.zero_mod, stepAt, mod_eq_val_mod_iff, decide_eq_decide.2 eq_comm]
  | not e ih =>
    rw [ArithQBF.tokens, List.length_cons, Nat.add_right_comm _ 1 m, verdict_succ,
      ProbOracleComp.runWith_bind]
    simp [stepAt, ProbOracleComp.runWith_pure, verifyAt, normPt_canonPt, ← val_one_sub, ih he]
  | bin o e₁ e₂ ih₁ ih₂ =>
    have hst (a) : stepAt (connKind o) a = ask a >>= fun w => pure (binNext o a w) := by
      cases o <;> rfl
    rw [verifyAt]
    refine runWith_verdict_ask_ite respond I (n := e₁.tokens.length + e₂.tokens.length)
      (by simp [tokens_bin])
      (by
        simp only [tokens_bin, List.cons_append, step_cons, hst, binNext, apply_ite pure]
        rfl)
      (fun w => by
        simp [-Nat.cast_zero, mod_eq_val_mod_iff, natCast_connectiveMod,
          ← Nat.cast_zero (R := ZMod I.modulus)]) fun w s' _ => ?_
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, StepData.modulus, StepData.degree,
      StepData.xs, StepData.top, StepData.below, StepData.tokens, List.headD_cons, List.tail_cons,
      List.append_assoc, normPt_canonPt, replyOf, ← Nat.cast_zero (R := ZMod I.modulus),
      List.getD_map, Nat.add_assoc]
    rw [← val_natCast_of_lt I (getD_decodeReply_lt I.degree w 0),
      ← val_natCast_of_lt I (getD_decodeReply_lt I.degree w 1),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ih₁ (fun v hv => he v (List.mem_append_left _ hv)),
      ProbOracleComp.runWith_bind, PMF.bind_bind]
    refine congrArg _ (funext fun z => ?_)
    cases z.1
    · simp [ProbOracleComp.runWith_pure]
    · exact ih₂ (fun v hv => he v (List.mem_append_right _ hv)) _ _ _ _ _ _
  | op o v e ih =>
    have hst (a) : stepAt (opKind o) a = ask a >>= opCont o a := by cases o <;> rfl
    have htk (w) : ((decodeReply I.modulus I.degree w).map (Nat.cast : ℕ → ZMod I.modulus)).take
        (I.degree + 1) = _ := List.take_of_length_le (by rw [List.length_map, length_decodeReply])
    rw [verifyAt]
    refine runWith_verdict_ask_ite respond I (n := e.tokens.length) (by simp [tokens_op])
      (by
        simp only [tokens_op, List.cons_append, step_cons, hst]
        rfl)
      (fun w => by
        simp [htk, opCheck, lookupPt_canonPt r (he v List.mem_cons_self), mod_eq_val_mod_iff,
          natCast_operatorMod, natCast_evalCoeffListMod, Polynomial.eval_ofCoeffList])
      fun w s' _ => ?_
    rw [htk, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp, PMF.bind_map,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, samplerOf, ProbComp.eval_map,
      PMF.map_comp, PMF.bind_map, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun n _ => ?_
    have hval : evalCoeffListMod I.modulus n (decodeReply I.modulus I.degree w) =
        (evalCoeffList (n : ZMod I.modulus)
          ((decodeReply I.modulus I.degree w).map Nat.cast)).val :=
      (val_natCast_of_lt I (evalCoeffListMod_lt_modulus _ _)).symm.trans <|
        congrArg ZMod.val (by rw [natCast_evalCoeffListMod, Polynomial.eval_ofCoeffList])
    simpa [opNext, updatePt_canonPt, hval, samplerOf] using
      ih (fun u hu => he u (List.mem_cons_of_mem v hu)) _ _ _ _ _ _

end Simulation

/-! ### The verifier on a formula -/

section Formula

variable (ψ : QBF ℕ)

/-- The variables of a formula are linearized by the machine. -/
private theorem mem_linVars {ψ : QBF ℕ} {v : ℕ} (hv : v ∈ ψ.vars) : v ∈ linVars ψ := by
  induction ψ with
  | var _ | top | bot => simp_all [linVars, QBF.vars, QBF.tokens]
  | not _ ih => exact List.mem_cons_of_mem _ (ih hv)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | ex _ _ ih | all _ _ ih =>
    simp only [linVars, QBF.vars, QBF.tokens, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at *
    grind

/-- The arithmetic formula checked by the machine on `ψ`. -/
def arithOf : ArithQBF ℕ := ψ.arithmetize (linVars ψ)

/-- The modulus of the machine's input is the modulus of the formula. -/
theorem modulus_loopInput : (loopInput ψ).modulus = modulus ψ :=
  Nat.sub_add_cancel (prime_modulus ψ).1.one_lt.le

local instance : Fact ((loopInput ψ).modulus).Prime := ⟨modulus_loopInput ψ ▸ (prime_modulus ψ).1⟩

/-- The variables of the arithmetization are among the variables of the machine's input. -/
theorem vars_arithOf {w : ℕ} (hw : w ∈ (arithOf ψ).vars) : w ∈ (loopInput ψ).xs :=
  (QBF.mem_vars_arithmetize hw).elim mem_linVars id

/-- The rounds of the arithmetization have degree at most the degree bound of the machine. -/
theorem maxRoundDegree_arithOf : (arithOf ψ).maxRoundDegree ≤ (loopInput ψ).degree :=
  (QBF.maxRoundDegree_arithmetize_le fun _ => mem_linVars).trans_eq
    (by rw [loopInput, degreeBound, QBF.length_tokens])

/-- The tokens of the machine's input are those of the arithmetization. -/
theorem tokens_arithOf : (arithOf ψ).tokens = (loopInput ψ).tokens :=
  QBF.tokens_arithmetize _ _

/-- **The verifier against a word prover is the protocol against its typed prover**: on a closed
formula, the machine accepts with the probability that the token-stream verifier accepts the
claim that the arithmetization has value `1` at the origin. -/
theorem acceptProb_verifier_eq (hψ : ψ.Closed) (P : Prover Unit) :
    Complexity.acceptProb (verifier ψ) P = acceptProbWith (typedRespond (loopInput ψ) P.respond)
      (verifyAt (samplerOf (loopInput ψ)) (loopInput ψ).degree (arithOf ψ) [] 0 1) P.init := by
  have : Fact (1 < (loopInput ψ).modulus) :=
    ⟨(Fact.out (p := ((loopInput ψ).modulus).Prime)).one_lt⟩
  have hrun := runWith_verdict P.respond (loopInput ψ) (arithOf ψ) (fun _ => vars_arithOf ψ)
    [] 0 1 [] 0 P.init
  rw [show (fun x : Bool × P.State => if x.1 then runWith P.respond
        (verdict (loopInput ψ) ⟨[], [], true⟩ 0) x.2 else PMF.pure (false, x.2)) = PMF.pure from
      funext fun ⟨b, _⟩ => by cases b <;> simp [verdict_nil, ProbOracleComp.runWith_pure],
    PMF.bind_pure, Nat.add_zero] at hrun
  rw [acceptProb_eq_acceptProbWith, verifier, decide_eq_true hψ, ite_eq_left rfl]
  simpa only [acceptProbWith, loop, loopFrom, verdict, ClaimInput.init, originClaim,
    tokens_arithOf, canonPt, Pi.zero_apply, ZMod.val_zero, ZMod.val_one, List.append_nil] using
    congrArg (fun μ => (μ.map Prod.fst) true) hrun

/-- The samples of the protocol give every residue probability at most `2 / p`. -/
theorem eval_samplerOf_le (I : LoopInput) (z : ZMod I.modulus) :
    ProbComp.eval (samplerOf I) z ≤ 2 / I.modulus := by
  rw [samplerOf, ProbComp.eval_map,
    Probability.PMF.map_apply_eq_of_unique _ (ZMod.natCast_zmod_val z) fun n hsupp hn => by
      rw [← hn, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_mem_support_sampleMod hsupp)]]
  exact eval_sampleMod_le _

/-- **Soundness of the verifier**: on a formula outside `TQBF`, every prover is accepted with
probability at most `1 / 3`. -/
theorem acceptProb_verifier_le (hψ : ψ ∉ TQBF) (P : Prover Unit) :
    Complexity.acceptProb (verifier ψ) P ≤ 1 / 3 := by
  by_cases hclosed : ψ.Closed
  · rw [acceptProb_verifier_eq ψ hclosed]
    refine (acceptProb_verifyAt_le (samplerOf (loopInput ψ)) (loopInput ψ).degree
      (eval_samplerOf_le (loopInput ψ)) _ _ (maxRoundDegree_arithOf ψ) (by
        simp [arithOf, QBF.eval_arithmetize_zero _ hclosed (fun _ => false),
          Bool.eq_false_iff.2 fun h => hψ ⟨hclosed, h⟩]) P.init).trans <|
      ENNReal.mul_two_div_le_one_third (Nat.succ_ne_zero _) ?_
    have hops : (arithOf ψ).ops ≤ (ψ.size + 1) * ψ.size := by
      simpa only [arithOf, linVars, List.length_map, QBF.length_tokens] using
        QBF.ops_arithmetize_le (linVars ψ) ψ
    have hbound : 12 * ψ.size ^ 2 * (ψ.size + 1) < (loopInput ψ).modulus := by
      simpa only [primeBound, QBF.length_tokens, ← modulus_loopInput ψ] using lt_modulus ψ
    rw [show (loopInput ψ).degree = 2 * ψ.size from QBF.length_tokens ψ ▸ rfl]
    nlinarith
  · simp [verifier, hclosed, Complexity.acceptProb, Prover.run_pure]

end Formula

/-! ### The honest prover -/

theorem honestReplyAt_congr {F : Type} [CommRing F] (D : ℕ) {e : ArithQBF ℕ} {r r' : ℕ → F}
    (h : ∀ w ∈ e.vars, r w = r' w) : honestReplyAt D e r = honestReplyAt D e r' := by
  cases e with
  | bin _ e₁ e₂ =>
    simp only [honestReplyAt, ArithQBF.eval_congr e₁ fun w hw => h w (List.mem_append_left _ hw),
      ArithQBF.eval_congr e₂ fun w hw => h w (List.mem_append_right _ hw)]
  | op _ v e =>
    simp only [honestReplyAt,
      ArithQBF.restrict_congr e v fun w hw => h w (List.mem_cons_of_mem v hw)]
  | _ => rfl

/-- The reply of the honest prover to a message of the machine on `ψ`: the encoding of the honest
reply to the query of the protocol that the message encodes. -/
noncomputable def honestWord (ψ : QBF ℕ) (message : List Bool) : List Bool :=
  Function.extend (queryMessage (loopInput ψ))
    (fun q => encodeReply (loopInput ψ).modulus
      ((honestReplyAt (loopInput ψ).degree q.formula q.point).map ZMod.val))
    (fun _ => []) message

/-- The honest prover on `ψ`, which keeps no state. -/
noncomputable def honestProver (ψ : QBF ℕ) : Prover Unit :=
  Prover.stateless fun q => honestWord ψ q.2

/-- Messages determine the subformula and the point on the variables of `xs`. -/
private theorem eq_of_queryMessage_eq {I : LoopInput} {q q' : QueryAt (ZMod I.modulus)}
    (h : queryMessage I q = queryMessage I q') :
    q.formula = q'.formula ∧ ∀ x ∈ I.xs, q.point x = q'.point x := by
  have h' := Prod.ext_iff.1 ((encProd (encList encArithToken) encPt).injective h)
  exact ⟨(ArithQBF.tokens_append_inj h'.1).1, fun x hx =>
    ZMod.val_injective _ (Prod.ext_iff.1 (List.map_inj_left.1 h'.2 x hx)).2⟩

/-- The entries of a decoded honest reply. -/
theorem getD_decoded {p : ℕ} [NeZero p] (D : ℕ) (L : List (ZMod p)) (hL : L.length ≤ D + 1)
    (i : ℕ) : (((List.range (D + 1)).map fun i => (L.map ZMod.val).getD i 0).map
      (Nat.cast : ℕ → ZMod p)).getD i 0 = L.getD i 0 := by
  by_cases hi : i < D + 1
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_map,
      List.getElem_range, ← Nat.cast_zero (R := ZMod p),
      ← List.getD_map (f := (Nat.cast : ℕ → ZMod p)), List.map_map]
    simp [Function.comp_def]
  · have hge : D + 1 ≤ i := Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ (by simpa only [List.length_map, List.length_range] using hge),
      List.getD_eq_default _ _ (hL.trans hge)]

variable (ψ : QBF ℕ)

/-- The degree bound of the machine is at least `1`. -/
theorem one_le_degree : 1 ≤ (loopInput ψ).degree :=
  Nat.succ_le_of_lt (Nat.mul_pos zero_lt_two (List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)))

private theorem length_honestReplyAt_le (e : ArithQBF ℕ)
    (r : ℕ → ZMod (loopInput ψ).modulus) :
    (honestReplyAt (loopInput ψ).degree e r).length ≤ (loopInput ψ).degree + 1 := by
  have := one_le_degree ψ
  cases e <;> simp only [honestReplyAt, length_coeffsBelow, List.length_cons, List.length_nil] <;>
    omega

/-- The stateless TQBF prover's answer always fits the prefix read by the verifier, including
on words which do not encode an arithmetized subformula. -/
theorem length_honestWord_le (msg : List Bool) :
    (honestWord ψ msg).length ≤ replyLimit (loopInput ψ).modulus (loopInput ψ).degree := by
  classical
  unfold honestWord Function.extend
  split
  · exact length_encodeReply_le
      (fun _ ha => Exists.elim (List.mem_map.mp ha) fun _ hb => hb.2 ▸ ZMod.val_lt _)
      (by simpa only [List.length_map] using length_honestReplyAt_le ψ _ _)
  · simp

/-- The typed prover of the honest prover agrees with the honest replies. -/
private theorem agreesAt_honest (e : ArithQBF ℕ) (rest : List (ArithQBF.Kind × ℕ))
    (r : ℕ → ZMod (loopInput ψ).modulus) (he : ∀ w ∈ e.vars, w ∈ (loopInput ψ).xs) :
    AgreesAt (loopInput ψ).degree
      (decodeTyped (loopInput ψ) (honestWord ψ (queryMessage (loopInput ψ) ⟨e, rest, r⟩))) e r := by
  classical
  have hex : ∃ q : QueryAt (ZMod (loopInput ψ).modulus),
      queryMessage (loopInput ψ) q = queryMessage (loopInput ψ) ⟨e, rest, r⟩ := ⟨_, rfl⟩
  obtain ⟨h₁, h₂⟩ := eq_of_queryMessage_eq hex.choose_spec
  have hlen := length_honestReplyAt_le ψ e r
  have hdec : decodeTyped (loopInput ψ) (honestWord ψ (queryMessage (loopInput ψ) ⟨e, rest, r⟩)) =
      ((List.range ((loopInput ψ).degree + 1)).map fun i =>
        ((honestReplyAt (loopInput ψ).degree e r).map ZMod.val).getD i 0).map Nat.cast := by
    rw [honestWord, Function.extend_def, dite_eq_left hex,
      show honestReplyAt (loopInput ψ).degree hex.choose.formula hex.choose.point =
        honestReplyAt (loopInput ψ).degree e r from
        h₁ ▸ honestReplyAt_congr _ fun w hw => h₂ w (he w hw),
      decodeTyped, decodeReply_encodeReply]
    · exact fun _ ha => Exists.elim (List.mem_map.1 ha) fun _ hb => hb.2 ▸ ZMod.val_lt _
    · simpa only [List.length_map] using hlen
  have hget (i : ℕ) := hdec ▸ getD_decoded _ _ hlen i
  cases e with
  | bin _ e₁ e₂ => exact ⟨hget 0, hget 1⟩
  | op _ v e =>
    refine (List.take_of_length_le (by simp [hdec])).trans
      (List.ext_getElem (by simp [hdec, length_coeffsBelow]) fun i h₁ h₂ => ?_)
    rw [← List.getD_eq_getElem _ _ h₁, hget i, honestReplyAt, List.getD_eq_getElem _ _ h₂]
  | _ => trivial

/-- **Completeness of the verifier**: on a true closed formula, the honest prover is accepted with
probability `1`. -/
theorem acceptProb_verifier_honestProver (hψ : ψ ∈ TQBF) :
    Complexity.acceptProb (verifier ψ) (honestProver ψ) = 1 := by
  rw [acceptProb_verifier_eq ψ hψ.1, acceptProbWith]
  have htyped : typedRespond (loopInput ψ) (honestProver ψ).respond = fun q s =>
      PMF.pure (decodeTyped (loopInput ψ) (honestWord ψ (queryMessage (loopInput ψ) q)), s) :=
    funext₂ fun _ _ => PMF.pure_map _ _
  have heval : (arithOf ψ).eval 0 = (1 : ZMod (loopInput ψ).modulus) := by
    simp [arithOf, QBF.eval_arithmetize_zero _ hψ.1 (fun _ => false), hψ.2]
  rw [htyped]
  dsimp only [honestProver, Prover.stateless]
  rw [← heval,
    run_verifyAt_of_agreesAt (samplerOf (loopInput ψ)) (loopInput ψ).degree _ (loopInput ψ).xs
      (fun q hq => agreesAt_honest ψ q.formula q.rest q.point hq) (arithOf ψ)
      (fun _ => vars_arithOf ψ) (maxRoundDegree_arithOf ψ) [] 0 (),
    PMF.pure_map, PMF.pure_apply_self]

/-- **The interactive proof for `TQBF`**, with perfect completeness and soundness error `1 / 3`. -/
theorem isInteractiveProof_verifier : IsInteractiveProof verifier TQBF 1 (1 / 3) where
  complete ψ hψ := ⟨honestProver ψ, (acceptProb_verifier_honestProver ψ hψ).ge⟩
  sound ψ hψ P := acceptProb_verifier_le ψ hψ P

end Cslib.Complexity.QBFProtocol

namespace Cslib.Complexity

/-- **`TQBF` has an interactive proof** [Shamir][Shamir1992], [Shen][Shen1992]. -/
theorem TQBF_mem_IP : TQBF ∈ IP encQBF :=
  mem_IP_of QBFProtocol.isOraclePPTOn_verifier QBFProtocol.isInteractiveProof_verifier
    (ENNReal.div_le_of_le_mul (by norm_num)) le_rfl

end Cslib.Complexity
