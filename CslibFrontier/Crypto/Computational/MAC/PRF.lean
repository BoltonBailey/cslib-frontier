/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC.Scheme
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Canonical PRF-based MACs and Boneh–Shoup Theorem 6.2

Constructs deterministic MACs from keyed function families (`prfMACOver`, `prfMAC`), provides the
shared channel-aware logging handler `macChannelLogHandlerOn`, deterministic signing oracle
`macChannelSigningOracleOn`, and MAC-to-PRF reduction `macToPrfOnDistinguisher`, and proves
[Boneh and Shoup, Section 6.3, Theorem 6.2][BonehShoup2023].

## Main definitions

* `Cslib.Crypto.prfMACOver`, `Cslib.Crypto.prfMAC`: canonical deterministic MACs constructed from a
  keyed function family ([Boneh and Shoup, Section 6.3][BonehShoup2023]).
* `Cslib.Crypto.macChannelLogHandlerOn`, `Cslib.Crypto.macChannelSigningOracleOn`: query logging
  and deterministic tagging on oracle channels with a caller-chosen log entry.
* `Cslib.Crypto.macLogHandlerOn`, `Cslib.Crypto.macToPrfOnDistinguisher`,
  `Cslib.Crypto.macToPrfDistinguisher`: domain-parameterized and fixed-length MAC-to-PRF
  reductions.

## Main results

* `Cslib.Crypto.isQueryBounded_macChannelLogHandlerOn`,
  `isOraclePPTOn_run_macChannelLogHandlerOn`, `eval_run_macChannelLogHandlerOn`: query-bound,
  strict oracle-PPT, and deterministic-oracle joint-law certificates for the channel log handler.
* `Cslib.Crypto.eval_sufCmaGame_prfMAC`, `sufCma_prfMAC_iff_eufCma`,
  `eval_sufOneTimeGame_prfMAC`, `oneTimeSUFCMA_prfMAC_iff_oneTimeEUFCMA`: unique-tag SUF/EUF
  equivalences for `prfMAC`.
* `Cslib.Crypto.isOraclePPT_macToPrfOnDistinguisher`, `isQueryBounded_macToPrfOnDistinguisher`,
  `queriesSatisfy_macToPrfOnDistinguisher`, `eval_prfRealGameOn_macToPrfOnDistinguisher`,
  `succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le`, `succProbability_macEufCmaGameOn_le`,
  `succProbability_sufCmaGame_prfMACOver_le`, `succProbability_sufCmaGame_prfMAC_le`: quantitative
  PRF-to-MAC forgery reduction ([Boneh and Shoup, Theorem 6.2][BonehShoup2023]).
* `Cslib.Crypto.PseudorandomFunctionOver.sufCma_prfMACOver`,
  `Cslib.Crypto.PseudorandomFunction.sufCma_prfMAC`, `oneTimeSUFCMA_prfMAC`, `eufCma_prfMAC`,
  `oneTimeEUFCMA_prfMAC`: asymptotic MAC security from uniform PRFs.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 6,
  Section 6.3 (Theorem 6.2).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986].
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Deterministic MAC from a keyed family with `n`-bit keys and `msgLen n`-bit messages.
Signing returns the family's full output on well-formed messages, and verification compares
that output with the supplied tag. Malformed messages receive `[]` and always fail verification.
This is the word-model construction in [BonehShoup2023], v0.6, §6.3, printed p. 223. -/
noncomputable def prfMACOver (msgLen : ℕ → ℕ)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) : MACScheme where
  msgLen := msgLen
  msgLen_polyTime := hmsgLen
  keyGen n := BitString.sampleList n
  sign sk msg := pure (prfOracle family (msgLen sk.length) sk msg)
  verify sk msg tag := (msg.length == msgLen sk.length) && (family sk msg == tag)
  keyGen_ppt := by exact isPPTOn_sampleList
  sign_ppt := by realize_ppt [prfOracle]
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro n sk hsk msg hmsg tag htag
    rw [BitString.eval_sampleList] at hsk
    have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList hsk
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    simp [prfOracle, hskLen, hmsg]

/-- `prfMACOver` specialized to equal message and key widths. -/
noncomputable abbrev prfMAC (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) : MACScheme :=
  prfMACOver id ComputableInPolyTime.id' family hpoly

/-- Open stateful handler on oracle channels `K` forwarding `valid n`-admissible signing requests
to the external oracle on the same channel (truncating the reply to `outLen n` bits) and
prepending `record request` to the query log; invalid requests receive `[]` without querying or
recording. `macLogHandlerOn` is the single-channel case whose log entry is the message. -/
def macChannelLogHandlerOn {K L : Type} (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (record : K × List Bool → L) (n : ℕ) (request : K × List Bool) :
    StateT (List L) (FunctionOracleComp K) (List Bool) :=
  fun queried =>
    if valid n request.2 then
      (fun tag => (tag, record request :: queried)) <$>
        (List.take (outLen n) <$> ProbOracleComp.query request)
    else
      pure ([], queried)

/-- Open stateful handler forwarding `valid n`-admissible MAC signing requests to the external
PRF/random-function oracle (truncating the reply to `outLen n` bits) and recording the queried
message in the query log; invalid requests receive `[]` without querying or recording
([Boneh and Shoup, Section 6.3, Theorem 6.2][BonehShoup2023]). -/
def macLogHandlerOn (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (request : Unit × List Bool) :
    StateT (List (List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  macChannelLogHandlerOn valid outLen Prod.snd n request

/-- One activation of `macChannelLogHandlerOn` makes at most one external query. -/
theorem isQueryBounded_macChannelLogHandlerOn {K L : Type} (valid : ℕ → List Bool → Bool)
    (outLen : ℕ → ℕ) (record : K × List Bool → L) (n : ℕ) (request : K × List Bool)
    (queried : List L) :
    (macChannelLogHandlerOn valid outLen record n request queried).IsQueryBounded 1 := by
  unfold macChannelLogHandlerOn
  split_ifs
  · simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · exact OracleComp.IsCostBounded.pure ([], queried) 1

/-- Running a strict oracle-PPT program against `macChannelLogHandlerOn` is uniformly strict
oracle-PPT in the unary security parameter and auxiliary input. The channel encoding `encK`, the
log-entry encoding `encL` and the map `aux` applied to the auxiliary input are the caller's. -/
theorem isOraclePPTOn_run_macChannelLogHandlerOn {K L α : Type} [DecidableEq K]
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (encK : K ↪ List Bool) {encL : L ↪ List Bool} {record : K × List Bool → L}
    (hrecord : ComputableInPolyTime record (encProd encK encBits) encL)
    {encOut : α ↪ List Bool} {program : ℕ → List Bool → FunctionOracleComp K α}
    (hprogram : IsOraclePPT encOut program)
    {aux : List Bool → List Bool} (haux : ComputableInPolyTime aux encBits encBits) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encOut (encList encL))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (macChannelLogHandlerOn valid outLen record caller.1))
          (program caller.1 (aux caller.2))).run []) := by
  have : Finite K := hprogram.on.finite_operations
  let _ : Fintype K := Fintype.ofFinite K
  let opMax : ℕ := Finset.univ.sup fun k : K => (encK k).length
  obtain ⟨c, d, hrec⟩ := hrecord.polyBounded_length.exists_le
  refine hprogram.run_interpret_preprocess_open_of_cons_le
    (operationEncoding := encK) (entryEncoding := encL)
    (handler := fun caller => macChannelLogHandlerOn valid outLen record caller.1)
    (prepare := fun caller : ℕ × List Bool => (caller.1, aux caller.2)) (initial := fun _ => [])
    (entryBound := fun _ query => c * (2 * opMax + query.length + 2 + 1) ^ d)
    (by realize_ppt) (by realize_ppt [macChannelLogHandlerOn]) (by realize_ppt) (by growth_poly) ?_
  intro caller request queried result hresult
  unfold macChannelLogHandlerOn at hresult
  split_ifs at hresult
  · obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have hop : (encK request.1).length ≤ opMax :=
      Finset.le_sup (f := fun k : K => (encK k).length) (Finset.mem_univ request.1)
    refine Or.inr ⟨record request, rfl, (hrec request).trans (Nat.mul_le_mul_left c ?_)⟩
    gcongr
    enc_len
  · exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hresult))

/-- Running an oracle-PPT forger against `macLogHandlerOn valid` is uniformly strict oracle-PPT in
the unary security parameter and auxiliary input whenever `valid` is computable in polynomial time
on `(1ⁿ, msg)` and `outLen` is computable in polynomial time on unary inputs. -/
theorem isOraclePPTOn_run_macLogHandlerOn {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (encProd encUnary encBits) encForgeryLog
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (macLogHandlerOn valid outLen caller.1))
          (adversary caller.1 [])).run []) :=
  isOraclePPTOn_run_macChannelLogHandlerOn hvalid houtLen (encFinEnum Unit)
    (record := Prod.snd) (.snd _ _) hadversary (aux := fun _ => []) (.const [])

/-- Run a MAC forger with `macLogHandlerOn valid` and check its final candidate tag with one
external PRF query if the message is valid and fresh. This is the domain-restricted wrapper
from [BonehShoup2023], Section 6.3, Theorem 6.2, printed p. 224. -/
def macToPrfOnDistinguisher (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger) :
    OracleDistinguisher :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macLogHandlerOn valid outLen n))
      (adversary n [])).run []
    let ((msg, tag), queried) := out
    if valid n msg && !queried.contains msg then
      (· == tag) <$> (List.take (outLen n) <$> ProbOracleComp.query ((), msg))
    else
      pure false

/-- `macToPrfOnDistinguisher valid outLen adversary` is uniform strict oracle PPT whenever
`valid` is computable in polynomial time on `(1ⁿ, msg)`, `outLen` is polynomial time on unary
inputs, and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_macToPrfOnDistinguisher {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun (n, msg) => valid n msg)
      (encProd encUnary encBits) encBool)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (macToPrfOnDistinguisher valid outLen adversary) := by
  have _ := isOraclePPTOn_run_macLogHandlerOn hvalid houtLen hadversary
  realize_ppt [macToPrfOnDistinguisher]

/-- A forger making at most `Q` signing queries yields a PRF distinguisher making at most `Q + 1`
queries (`Q` signing queries plus one verification query). -/
theorem isQueryBounded_macToPrfOnDistinguisher (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger)
    {n Q : ℕ} (hQ : (adversary n []).IsQueryBounded Q) :
    (macToPrfOnDistinguisher valid outLen adversary n []).IsQueryBounded (Q + 1) := by
  unfold macToPrfOnDistinguisher
  refine (ProbOracleComp.IsCostBounded.run_interpret
    (isQueryBounded_macChannelLogHandlerOn valid outLen Prod.snd n) hQ []).bind
    fun ⟨⟨msg, tag⟩, queried⟩ => ?_
  dsimp only
  split_ifs
  · rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · exact OracleComp.IsCostBounded.pure false 1

/-- The MAC-to-PRF reduction forwards only requests admitted by its message guard. -/
theorem queriesSatisfy_macToPrfOnDistinguisher (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger) (n : ℕ) (aux : List Bool) :
    (macToPrfOnDistinguisher valid outLen adversary n aux).QueriesSatisfy
      (fun req => valid n req.2 = true) := by
  classical
  unfold macToPrfOnDistinguisher
  refine OracleComp.QueriesSatisfy.bind (OracleComp.IsCostBounded.run_interpret
    (cost := fun _ => 0) (fun q st => by
      rcases q with k | req
      · exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
          (fun a => OracleComp.QueriesSatisfy.pure (a, st))
      · simp only [StateT.run, macLogHandlerOn, macChannelLogHandlerOn]
        split_ifs with hv
        · simp only [OracleComp.isCostBounded_map_iff]
          exact ProbOracleComp.QueriesSatisfy.query hv
        · exact OracleComp.IsCostBounded.pure ([], st) 0)
    (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) (adversary n [])) [])
    fun ⟨⟨msg, tag⟩, queried⟩ => ?_
  dsimp only
  split_ifs with h
  · simp only [OracleComp.queriesSatisfy_map_iff]
    exact ProbOracleComp.QueriesSatisfy.query (Bool.and_eq_true_iff.mp h).1
  · exact OracleComp.QueriesSatisfy.pure false

/-- PRF distinguisher obtained from a MAC forger on `n`-bit messages by specializing
`macToPrfOnDistinguisher` to the domain of `prfMAC`. -/
def macToPrfDistinguisher (adversary : Forger) : OracleDistinguisher :=
  macToPrfOnDistinguisher (fun n msg => msg.length == n) id adversary

/-- `macToPrfDistinguisher` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_macToPrfDistinguisher {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (macToPrfDistinguisher adversary) :=
  isOraclePPT_macToPrfOnDistinguisher (by realize_ppt) ComputableInPolyTime.id' hadversary

/-- Query-count step for the length-preserving word case of [BonehShoup2023], Theorem 6.2,
printed p. 224. A forger with at most `Q` signing queries gives a distinguisher with at most
`Q + 1` PRF queries, including the final candidate-tag check. -/
theorem isQueryBounded_macToPrfDistinguisher {adversary : Forger} {n Q : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q) :
    (macToPrfDistinguisher adversary n []).IsQueryBounded (Q + 1) :=
  isQueryBounded_macToPrfOnDistinguisher (fun n msg => msg.length == n) id adversary hQ

/-- Log-recording tagging oracle on oracle channels `K` for a deterministic tag map: a
`valid n`-admissible request returns `tag request` and prepends `record request` to the log, while
an invalid request receives `[]` without recording. `macSigningOracleOn` is the single-channel
case whose log entry is the message. -/
def macChannelSigningOracleOn {K L : Type} (valid : ℕ → List Bool → Bool)
    (tag : K × List Bool → List Bool) (record : K × List Bool → L) (n : ℕ)
    (request : K × List Bool) : StateT (List L) ProbComp (List Bool) :=
  fun queried =>
    if valid n request.2 then
      pure (tag request, record request :: queried)
    else
      pure ([], queried)

/-- Message-logging tagging oracle for a deterministic keyed family `tagFamily` on `valid n`: valid
messages return `tagFamily sk msg` and record `msg`, while invalid requests receive `[]` without
recording. -/
def macSigningOracleOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) :=
  macChannelSigningOracleOn valid (fun request => tagFamily sk request.2) Prod.snd n request

/-- Ordinary (fresh-message) adaptive chosen-message experiment on message domain `valid`: sample
`sk ← BitString.sampleList n`, run `adversary n []` with `macSigningOracleOn`, and accept a valid
message `msg` never queried to the tagging oracle together with `tag = tagFamily sk msg`. -/
noncomputable def macEufCmaGameOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← BitString.sampleList n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (macSigningOracleOn valid tagFamily n sk))
    (adversary n [])).run []
  let ((msg, tag), queried) := out
  return valid n msg && !queried.contains msg && (tagFamily sk msg == tag)

/-- **The log handler against a deterministic oracle is the signing oracle.** If the external
oracle answers every request with the fixed word `oracle request`, of at most `outLen n` bits on
`valid n`-admissible requests, then running a program through `macChannelLogHandlerOn` has the
joint law of result and log of running it against `macChannelSigningOracleOn` with tag map
`oracle`: truncation to `outLen n` bits changes nothing. -/
theorem eval_run_macChannelLogHandlerOn {K L α : Type}
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} (record : K × List Bool → L) (n : ℕ)
    (oracle : K × List Bool → List Bool)
    (hlen : ∀ request, valid n request.2 = true → (oracle request).length ≤ outLen n)
    (prog : FunctionOracleComp K α) (queried : List L) :
    ProbComp.eval (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin (fun request => pure (oracle request)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (macChannelLogHandlerOn valid outLen record n))
        prog).run queried)) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (macChannelSigningOracleOn valid oracle record n)) prog).run queried) := by
  have hfst := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_readOnly
    (fun request (_ : Unit) => PMF.pure (oracle request))
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macChannelLogHandlerOn valid outLen record n))
      prog).run queried) ())
  simp only [PMF.map_comp, Function.comp_def, PMF.pure_map] at hfst
  rw [show (fun x : α × List L => x) = id from rfl, PMF.map_id] at hfst
  simp only [ProbOracleComp.eval_interpret, ProbComp.eval_pure]
  rw [← OracleComp.evalWith_eq_interpret, ← hfst, ProbOracleComp.eval_run_interpret_eq_runWith]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_run_interpret_map
    (macChannelLogHandlerOn valid outLen record n)
    (fun request (u : Unit) => PMF.pure (oracle request, u))
    (fun q s => ProbComp.eval (macChannelSigningOracleOn valid oracle record n q s))
    id (fun _ => ()) (fun request queried' => by
      rw [ProbOracleComp.runWith_eq_run_interpret]
      dsimp only [StateT.run]
      cases hv : valid n request.2
      · simp only [macChannelLogHandlerOn, macChannelSigningOracleOn, hv, Bool.false_eq_true,
          ↓reduceIte, OracleComp.interpret_pure, ProbComp.eval_pure]
        dsimp only [Pure.pure, StateT.pure]
        simp only [PMF.pure_map]
      · simp only [macChannelLogHandlerOn, macChannelSigningOracleOn, hv, ↓reduceIte,
          Functor.map_map, OracleComp.interpret_map, ProbOracleComp.interpret_query,
          ProbComp.eval_pure]
        dsimp only [Functor.map, StateT.map]
        simp only [List.take_of_length_le (hlen request hv), id_eq, pmf_norm])
    prog queried)).trans ?_
  rw [PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext fun _ => rfl : _ = id)).trans (PMF.map_id _)

/-- Against a deterministic guarded reply function, the MAC-to-PRF distinguisher accepts
exactly when the forger run with the corresponding signing oracle returns a valid fresh
message with the correct tag. The reply length bound makes truncation immaterial. -/
theorem eval_run_macToPrfOnDistinguisher
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    (adversary : Forger) (n : ℕ) (tag : List Bool → List Bool)
    (hLength : ∀ msg, valid n msg = true → (tag msg).length ≤ outLen n) :
    ProbComp.eval ((macToPrfOnDistinguisher valid outLen adversary n []).run
      (fun req => pure (if valid n req.2 then tag req.2 else []))) =
      (ProbComp.eval (((adversary n []).runState
        (macChannelSigningOracleOn valid (fun req => tag req.2) Prod.snd n)).run [])).map
        (fun ((msg, reply), log) => valid n msg && !log.contains msg && (tag msg == reply)) := by
  simp only [macToPrfOnDistinguisher, ProbOracleComp.run_bind, ProbComp.eval_bind]
  let oracle (req : Unit × List Bool) := if valid n req.2 then tag req.2 else []
  have hSigning : macChannelSigningOracleOn valid oracle Prod.snd n =
      macChannelSigningOracleOn valid (fun req : Unit × List Bool => tag req.2) Prod.snd n := by
    funext req log
    cases hv : valid n req.2 <;> simp [macChannelSigningOracleOn, oracle, hv]
  have hRun := eval_run_macChannelLogHandlerOn (valid := valid) (outLen := outLen) Prod.snd n oracle
    (fun req hv => by simp [oracle, hv, hLength req.2 hv])
    (adversary n []) []
  change ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (macLogHandlerOn valid outLen n)) (adversary n []) |>.run []).run
      (fun req => pure (oracle req))) = _ at hRun
  rw [hSigning] at hRun
  rw [hRun, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun ⟨⟨msg, reply⟩, log⟩ => ?_)
  by_cases h : (valid n msg && !log.contains msg) = true
  · obtain ⟨hv, hf⟩ := Bool.and_eq_true_iff.mp h
    simp only [↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, hv,
      List.take_of_length_le (hLength msg hv), ProbComp.eval_pure, hf, Bool.true_and,
      Function.comp_apply]
  · simp only [Function.comp_apply, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_pure, ProbComp.eval_pure, Bool.false_and]

/-- Against `prfRealGameOn valid tagFamily`, `macToPrfOnDistinguisher valid outLen adversary`
has the exact output law of `macEufCmaGameOn valid tagFamily adversary`. -/
theorem eval_prfRealGameOn_macToPrfOnDistinguisher
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {tagFamily : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, valid key.length query = true →
      (tagFamily key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval
      (prfRealGameOn valid tagFamily (macToPrfOnDistinguisher valid outLen adversary) n) =
      ProbComp.eval (macEufCmaGameOn valid tagFamily adversary n) := by
  simp only [prfRealGameOn, macEufCmaGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hskLen := BitString.length_of_mem_support_uniformList hsk
  unfold macSigningOracleOn
  simpa only [prfOracleOn, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    ProbOracleComp.runState, Function.comp_def] using
    eval_run_macToPrfOnDistinguisher adversary n (tagFamily sk) fun msg hv =>
      hskLen ▸ (hlen sk msg (hskLen.symm ▸ hv)).le

private theorem eval_macEufCmaGameOn_length_eq
    {inLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (macEufCmaGameOn (fun m msg => msg.length == inLen m) family adversary n) =
      ProbComp.eval ((prfMACOver inLen hinLen family hpoly).eufCmaGame adversary n) := by
  simp only [macEufCmaGameOn, MACScheme.eufCmaGame, ProbComp.eval_bind, prfMACOver]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList
    (by rwa [BitString.eval_sampleList] at hsk)
  have horacle : macSigningOracleOn (fun m msg => msg.length == inLen m) family n sk =
      (prfMACOver inLen hinLen family hpoly).signingOracle n sk := by
    funext request queried
    by_cases hv : request.2.length = inLen n <;>
      simp [macSigningOracleOn, macChannelSigningOracleOn, MACScheme.signingOracle,
        SignatureScheme.signingOracleOn, prfMACOver, prfOracle, hskLen, hv]
  rw [horacle]
  refine PMF.bind_congr_on_support _ _ _ fun out _ => ?_
  by_cases hmsg : out.1.1.length == inLen n <;> simp [hskLen, hmsg]

/-- The PRF reduction and the EUF-CMA game for the scheduled MAC have the same real-game law
when the external PRF replies have width `outLen n`. -/
theorem eval_prfRealGame_macToPrfOnDistinguisher_over
    {inLen outLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (prfRealGame inLen family
      (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary) n) =
      ProbComp.eval ((prfMACOver inLen hinLen family hpoly).eufCmaGame adversary n) := by
  rw [← eval_prfRealGameOn_length_eq,
    eval_prfRealGameOn_macToPrfOnDistinguisher
      (fun key query h => hlen key query (beq_iff_eq.mp h)),
    eval_macEufCmaGameOn_length_eq hinLen hpoly]

/-- Running `macToPrfDistinguisher adversary` in `prfRealGame id family` has the EUF-CMA law
for the length-preserving `prfMAC family`. -/
theorem eval_prfRealGame_macToPrfDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n) =
      ProbComp.eval ((prfMAC family hpoly).eufCmaGame adversary n) :=
  eval_prfRealGame_macToPrfOnDistinguisher_over (outLen := id)
    ComputableInPolyTime.id' hpoly hlen adversary n

private noncomputable def prfIdealLogOracleOn
    (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ) (n : ℕ) (q : Unit × List Bool) :
    StateT (List (List Bool) × List (List Bool × List Bool)) PMF (List Bool) :=
  fun state =>
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun request s => (cachedRandomFunctionOracle (valid n) (outLen n) request.2 s).eval))
      ((macLogHandlerOn valid outLen n q).run state.1)).run state.2).map
        (fun result => (result.1.1, result.1.2, result.2))

private theorem prfIdealLogOracleOn_inv (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (adversary : Forger) (n : ℕ) {result : List Bool × List Bool}
    {state : List (List Bool) × List (List Bool × List Bool)}
    (hmem : (result, state) ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (prfIdealLogOracleOn valid outLen n))
      (adversary n [])).run ([], [])).support) :
    ∀ entry ∈ state.2, entry.1 ∈ state.1 := by
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
  refine ProbOracleComp.runWith_invariant (prfIdealLogOracleOn valid outLen n)
    (fun s => ∀ entry ∈ s.2, entry.1 ∈ s.1)
    (fun ⟨⟨⟩, msg⟩ ⟨queried, cache⟩ hstate _ ⟨queried', cache'⟩ hstep => ?_)
    (adversary n []) ([], []) (by simp) result state hmem
  cases hv : valid n msg
  · simp only [prfIdealLogOracleOn, macLogHandlerOn, macChannelLogHandlerOn, StateT.run, hv,
      Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure] at hstep
    dsimp only [Pure.pure, StateT.pure] at hstep
    supp_cases hstep
    exact hstate
  · simp only [prfIdealLogOracleOn, macLogHandlerOn, macChannelLogHandlerOn, StateT.run, hv,
      ↓reduceIte, Functor.map_map, OracleComp.interpret_map,
      ProbOracleComp.interpret_query] at hstep
    dsimp only [Functor.map, StateT.map, StateT.run] at hstep
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hstep
    supp_cases hstep with ⟨_, ⟨⟨v, nextCache⟩, hans, rfl⟩, -, hq, hc⟩
    dsimp only at hq hc
    subst hq
    subst hc
    have htail : ∀ e ∈ cache, e.1 ∈ msg :: queried :=
      fun e he => List.mem_cons_of_mem _ (hstate e he)
    rcases cachedSamplerOracle_cache_of_mem_support hans with hnext | ⟨-, -, hnext⟩ <;>
      dsimp only at hnext ⊢ <;> rw [hnext]
    · exact htail
    · exact List.forall_mem_cons.mpr ⟨List.mem_cons_self, htail⟩

/-- In the domain-restricted ideal game, the final tag guess succeeds with probability at
most `1 / 2 ^ outLen n`. The fresh candidate message misses the reply cache. -/
theorem succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le
    (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ) (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (macToPrfOnDistinguisher valid outLen adversary) n)) ≤
      (1 : ℝ≥0) / 2 ^ outLen n := by
  let post : (List Bool × List Bool) × List (List Bool) × List (List Bool × List Bool) →
      PMF Bool := fun ⟨(msg, tag), queried, cache⟩ =>
    if valid n msg && !queried.contains msg then
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun request s => (cachedRandomFunctionOracle (valid n) (outLen n) request.2 s).eval))
        ((· == tag) <$> (List.take (outLen n) <$> ProbOracleComp.query ((), msg)))).run cache).map
        Prod.fst
    else
      PMF.pure false
  have heval : ProbComp.eval
        (prfIdealGameOn valid outLen (macToPrfOnDistinguisher valid outLen adversary) n) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (prfIdealLogOracleOn valid outLen n))
        (adversary n [])).run ([], [])).bind post := by
    rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret]
    dsimp only [macToPrfOnDistinguisher, prfIdealLogOracleOn]
    simp only [OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.run_interpret_run_interpret, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨(msg, tag), queried, cache⟩ _ => ?_
    dsimp only [post]
    split_ifs <;> simp [OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
  ennreal_to_nnreal [heval, Game.succProbability] using
    PMF.bind_apply_le_on_support (c := (1 : ℝ≥0∞) / 2 ^ outLen n) (f := post) _ fun p hmem => by
      rcases p with ⟨⟨msg, tag⟩, queried, cache⟩
      have hinv := prfIdealLogOracleOn_inv valid outLen adversary n hmem
      dsimp only [post]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        have hmiss : cache.lookup msg = none := List.lookup_eq_none_iff.mpr fun e he =>
          bne_iff_ne.mpr fun heq => Bool.false_ne_true
            (hcond.2.symm.trans (List.contains_iff_mem.mpr (heq.symm ▸ hinv e he)))
        simp only [Functor.map_map, OracleComp.interpret_map, StateT.run_map,
          ProbOracleComp.interpret_query, cachedRandomFunctionOracle, cachedSamplerOracle,
          hcond.1, ↓reduceIte, ProbComp.eval_memoize, BitString.eval_sampleList, pmf_norm]
        dsimp only [StateT.run]
        rw [memoize, hmiss, BitString.uniformList]
        simp only [← PMF.bind_pure_comp, pmf_norm, List.length_ofFn, le_refl,
          List.take_of_length_le]
        refine (PMF.uniformOfFintype_bind_pure_apply_true_le (E := fun x => List.ofFn x == tag)
          fun a ha b hb => List.ofFn_injective
            ((beq_iff_eq.mp ha).trans (beq_iff_eq.mp hb).symm)).trans_eq ?_
        simp
      · simp

/-- The ideal-game tag guessing bound for length-preserving word PRFs. -/
theorem succProbability_prfIdealGame_macToPrfDistinguisher_le (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher adversary) n)) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  rw [← eval_prfIdealGameOn_length_eq]
  exact succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le
    (fun m msg => msg.length == m) id adversary n

private theorem unique_tag_prfMACOver
    {family : List Bool → List Bool → List Bool}
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ∀ n sk, sk ∈ (ProbComp.eval ((prfMACOver inLen hinLen family hpoly).keyGen n)).support →
      ∀ msg, msg.length = inLen n → ∀ tag tag',
      (prfMACOver inLen hinLen family hpoly).verify sk msg tag = true →
      tag' ∈ (ProbComp.eval ((prfMACOver inLen hinLen family hpoly).sign sk msg)).support →
      tag' = tag := by
  intro n sk hsk msg hmsg tag tag' hver htag'
  dsimp [prfMACOver] at hsk hver htag'
  have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList
    (by rwa [BitString.eval_sampleList] at hsk)
  simp only [Bool.and_eq_true, beq_iff_eq, PMF.mem_support_pure_iff, prfOracle, hskLen, hmsg,
    ↓reduceIte] at hver htag'
  exact htag'.trans hver.2

/-- Because `prfMAC` is deterministic with a unique valid tag per `(sk, msg)`, its strong
fresh-pair `sufCmaGame` distribution is identical to its fresh-message `eufCmaGame`
distribution. -/
theorem eval_sufCmaGame_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((prfMAC family hpoly).sufCmaGame adversary n) =
      ProbComp.eval ((prfMAC family hpoly).eufCmaGame adversary n) :=
  (prfMAC family hpoly).eval_sufCmaGame_eq_eufCmaGame_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly) adversary n

/-- For `prfMAC`, strong unforgeability (`SUFCMA`) and fresh-message unforgeability (`EUFCMA`)
coincide. -/
theorem sufCma_prfMAC_iff_eufCma
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    (prfMAC family hpoly).SUFCMA ↔ (prfMAC family hpoly).EUFCMA :=
  (prfMAC family hpoly).sufCma_iff_eufCma_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly)

/-- Because `prfMAC` is deterministic with a unique valid tag per `(sk, msg)`, its strong
one-time fresh-pair `sufOneTimeGame` distribution is identical to its one-time fresh-message
`eufOneTimeGame` distribution. -/
theorem eval_sufOneTimeGame_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((prfMAC family hpoly).sufOneTimeGame adversary n) =
      ProbComp.eval ((prfMAC family hpoly).eufOneTimeGame adversary n) :=
  (prfMAC family hpoly).eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly) adversary n

/-- For `prfMAC`, strong one-time unforgeability (`OneTimeSUFCMA`) and fresh-message one-time
unforgeability (`OneTimeEUFCMA`) coincide. -/
theorem oneTimeSUFCMA_prfMAC_iff_oneTimeEUFCMA
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    (prfMAC family hpoly).OneTimeSUFCMA ↔ (prfMAC family hpoly).OneTimeEUFCMA :=
  (prfMAC family hpoly).oneTimeSUFCMA_iff_oneTimeEUFCMA_of_unique_tag
    (unique_tag_prfMACOver (inLen := id) ComputableInPolyTime.id' hpoly)

/-- Running `macToPrfDistinguisher adversary` in `prfRealGame id family` produces the exact same
Boolean distribution as the strong SUF-CMA experiment for `prfMAC family`. -/
theorem eval_prfRealGame_macToPrfDistinguisher_eq_sufCmaGame
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n) =
      ProbComp.eval ((prfMAC family hpoly).sufCmaGame adversary n) := by
  rw [eval_sufCmaGame_prfMAC hpoly adversary n]
  exact eval_prfRealGame_macToPrfDistinguisher hpoly hlen adversary n

/-- For a deterministic tag family on `valid n`, fresh-message forgery success is at most
the reduction's PRF advantage plus the reciprocal of the tag-space size. -/
theorem succProbability_macEufCmaGameOn_le
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {tagFamily : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, valid key.length query = true →
      (tagFamily key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    let reduction := macToPrfOnDistinguisher valid outLen adversary
    Game.succProbability (ProbComp.eval (macEufCmaGameOn valid tagFamily adversary n)) ≤
      Game.advantage (ProbComp.eval (prfRealGameOn valid tagFamily reduction n))
        (ProbComp.eval (prfIdealGameOn valid outLen reduction n)) + (1 : ℝ≥0) / 2 ^ outLen n := by
  intro reduction
  rw [← eval_prfRealGameOn_macToPrfOnDistinguisher hlen adversary n, ← Game.advantage_pure_false]
  refine (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl ?_)
  simpa only [Game.advantage_pure_false] using
    succProbability_prfIdealGameOn_macToPrfOnDistinguisher_le valid outLen adversary n

/-- Scheduled word-model step of [BonehShoup2023], v0.6, Theorem 6.2, printed p. 224.
The fresh-pair forgery probability is bounded by the PRF advantage plus the reciprocal
of the tag-space size. The reduction's query count is certified by
`isQueryBounded_macToPrfOnDistinguisher`. -/
theorem succProbability_sufCmaGame_prfMACOver_le
    {inLen outLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (adversary : Forger) (n : ℕ) :
    let reduction := macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary
    Game.succProbability
        (ProbComp.eval ((prfMACOver inLen hinLen family hpoly).sufCmaGame adversary n)) ≤
      Game.advantage (ProbComp.eval (prfRealGame inLen family reduction n))
        (ProbComp.eval (prfIdealGame inLen outLen reduction n)) + (1 : ℝ≥0) / 2 ^ outLen n := by
  intro reduction
  rw [(prfMACOver inLen hinLen family hpoly).eval_sufCmaGame_eq_eufCmaGame_of_unique_tag
      (unique_tag_prfMACOver hinLen hpoly) adversary n,
    ← eval_macEufCmaGameOn_length_eq hinLen hpoly,
    ← eval_prfRealGameOn_length_eq, ← eval_prfIdealGameOn_length_eq]
  exact succProbability_macEufCmaGameOn_le
    (fun key query h => hlen key query (beq_iff_eq.mp h)) adversary n

/-- Step of `succProbability_sufCmaGame_prfMAC_le`, the bound of
[Boneh and Shoup, Theorem 6.2][BonehShoup2023], not the cited result: its fresh-message form. For
every adaptive MAC forger `adversary` and every security parameter `n`, the EUF-CMA forgery
probability against `prfMAC family` is at most the PRF distinguishing advantage of
`macToPrfDistinguisher adversary` plus `1 / 2 ^ n`. -/
theorem succProbability_eufCmaGame_prfMAC_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval ((prfMAC family hpoly).eufCmaGame adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n))
        (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher adversary) n)) +
      (1 : ℝ≥0) / 2 ^ n := by
  rw [← eval_sufCmaGame_prfMAC hpoly adversary n]
  exact succProbability_sufCmaGame_prfMACOver_le (outLen := id)
    ComputableInPolyTime.id' hpoly hlen adversary n

/-- **Quantitative PRF-to-SUF-CMA forgery bound** [Boneh and Shoup, Theorem 6.2][BonehShoup2023]:
for every adaptive MAC forger `adversary` and every security parameter `n`, the strong SUF-CMA
forgery probability against `prfMAC family` is at most the PRF distinguishing advantage of
`macToPrfDistinguisher adversary` plus `1 / 2 ^ n`. -/
theorem succProbability_sufCmaGame_prfMAC_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval ((prfMAC family hpoly).sufCmaGame adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher adversary) n))
        (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher adversary) n)) +
      (1 : ℝ≥0) / 2 ^ n :=
  succProbability_sufCmaGame_prfMACOver_le (outLen := id)
    ComputableInPolyTime.id' hpoly hlen adversary n

/-- Scheduled word-model step of the PRF-to-MAC implication in [BonehShoup2023], v0.6,
Theorem 6.2, printed p. 224. Uniform keys have width `n`, messages and tags have widths
`inLen n` and `outLen n`, and the reciprocal of the tag-space size is negligible.
Deterministic tagging equates the fresh-pair and fresh-message games. -/
theorem PseudorandomFunctionOver.sufCma_prfMACOver
    {inLen outLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunctionOver inLen outLen family)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (htag : Negligible (fun n => (1 : ℝ≥0) / 2 ^ outLen n)) :
    (prfMACOver inLen hinLen family hprf.polyTime).SUFCMA := by
  apply MACScheme.SUFCMA.of_negligible
  intro adversary hadversary
  have hdist := hprf.secure
    (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary)
    (isOraclePPT_macToPrfOnDistinguisher (by realize_ppt) (hprf.outLen_polyTime hinLen) hadversary)
  negligible using fun n =>
    succProbability_sufCmaGame_prfMACOver_le hinLen hprf.polyTime hprf.length_eq adversary n

/-- Step of `PseudorandomFunction.sufCma_prfMAC` ([Boneh and Shoup, Theorem 6.2][BonehShoup2023]),
not the cited result: every uniform `PseudorandomFunction` yields an `EUFCMA`-secure `MACScheme`,
the fresh-message form of the theorem's conclusion. -/
theorem PseudorandomFunction.eufCma_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).EUFCMA :=
  (hprf.sufCma_prfMACOver ComputableInPolyTime.id' (by negligible)).eufCma

/-- **PRF-to-SUF-CMA security theorem** [Boneh and Shoup, Theorem 6.2][BonehShoup2023]:
every uniform `PseudorandomFunction` yields a strongly unforgeable (`SUFCMA`) `MACScheme`. -/
theorem PseudorandomFunction.sufCma_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).SUFCMA :=
  hprf.sufCma_prfMACOver ComputableInPolyTime.id' (by negligible)

/-- Every uniform `PseudorandomFunction` also yields a `OneTimeEUFCMA`-secure `MACScheme`. -/
theorem PseudorandomFunction.oneTimeEUFCMA_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).OneTimeEUFCMA :=
  hprf.eufCma_prfMAC.oneTimeEUFCMA

/-- Every uniform `PseudorandomFunction` also yields a strongly one-time unforgeable
(`OneTimeSUFCMA`) `MACScheme`. -/
theorem PseudorandomFunction.oneTimeSUFCMA_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).OneTimeSUFCMA :=
  hprf.sufCma_prfMAC.oneTimeSUFCMA

end Cslib.Crypto
