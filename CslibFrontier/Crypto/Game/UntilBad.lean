/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Game hops that are identical until bad

Two games that run one program against stateful handlers that agree until a bad state, followed by
the same final step, have advantage at most the probability of reaching a bad state
(`OracleComp.IdenticalUntilBad.advantage_le`, [BonehShoup2023], Theorem 4.7). This is the
two-sided difference lemma `OracleComp.IdenticalUntilBad.abs_sub_le` in the form that composes
with `Game.advantage_triangle`.

When a `FunctionOracleComp Unit` program interacts with a secret-dependent stateless deterministic
oracle `o₁ τ` whose replies agree with a secret-independent clean oracle `o₂` unless a per-query
bad predicate `isBad τ req` holds (with secret-dependent continuation `next τ`),
`Game.runStatelessOracle_bind_le` and `Game.advantage_runStatelessOracle_bind_le` bound the
resulting `μ.bind` acceptance-probability difference and `Game.advantage` by `Q * δ` (respectively
`Q / q` when each query hits a bad secret with probability at most `q⁻¹`).

## Main definitions

* `Cslib.Crypto.Game.runStatelessOracle`: run a `FunctionOracleComp Unit α` against a stateless
  deterministic function oracle `o : List Bool → List Bool` and feed its output to
  `next : α → Game`.
* `Cslib.Crypto.Game.finderPhase2Oracle`, `Cslib.Crypto.Game.runFinderOracle`: stateful witness
  finder oracle handler that answers with `o₂` while recording `some (extract req)` whenever
  `isBad req` holds.

## Main results

* `Cslib.OracleComp.IdenticalUntilBad.advantage_le`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.advantage_le`: the advantage of an identical-until-bad
  hop (for `OracleComp` and `ProbOracleComp.runWith`).
* `Cslib.Crypto.Game.runStatelessOracle_pure`,
  `Cslib.Crypto.Game.runStatelessOracle_query_inl`,
  `Cslib.Crypto.Game.runStatelessOracle_query_inr`,
  `Cslib.Crypto.Game.bind_runStatelessOracle_comm`,
  `Cslib.Crypto.Game.advantage_runStatelessOracle_le_of_support`: structural and mixture laws for
  `runStatelessOracle`.
* `Cslib.Crypto.Game.run_bind_le_of_stateless`,
  `Cslib.Crypto.Game.advantage_run_bind_le_of_stateless`,
  `Cslib.Crypto.Game.runStatelessOracle_bind_le`,
  `Cslib.Crypto.Game.advantage_runStatelessOracle_bind_le`: stateless-oracle until-bad bounds with a
  secret-dependent continuation and a secret-independent clean oracle (for arbitrary
  `ProbOracleComp` and specialized to `FunctionOracleComp Unit`).
* `Cslib.Crypto.Game.runStatelessOracle_le_runFinderOracle`: stateless-oracle until-bad bound into
  a witness-finding game (`runFinderOracle`).
* `Cslib.Crypto.Game.advantage_uniform_bind_of_eq_of_ne`: single-exceptional-point advantage bound
  `1 / q` for two `ZMod q`-indexed game families.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7.
-/

@[expose] public section

namespace Cslib.OracleComp.IdenticalUntilBad

open Crypto

variable {ι σ α : Type} {spec : ι → Type} {first second : (q : ι) → StateT σ PMF (spec q)}
  {bad : σ → Prop}

/-- **The difference lemma** ([BonehShoup2023], Theorem 4.7): games that run a program against
handlers agreeing until a bad state, followed by the same final step, have advantage at most the
probability of reaching a bad state. -/
theorem advantage_le (h : IdenticalUntilBad first second bad) (program : OracleComp spec α)
    (s : σ) (next : α × σ → Game) :
    (Game.advantage (((interpret first program).run s).bind next)
        (((interpret second program).run s).bind next) : ℝ) ≤
      (((interpret first program).run s).toOuterMeasure {x | bad x.2}).toReal := by
  rw [Game.coe_advantage]
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using
    h.abs_sub_le program s next true

end Cslib.OracleComp.IdenticalUntilBad

namespace Cslib.ProbOracleComp.IdenticalUntilBad

open Crypto

variable {Query State α : Type} {spec : Query → Type}
  {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}

/-- **The difference lemma** ([BonehShoup2023], Theorem 4.7) for `ProbOracleComp.runWith`: games
that run a randomized oracle program against external handlers agreeing until `bad`, followed by the
same final step `next`, have distinguishing advantage at most the probability of reaching `bad`. -/
theorem advantage_le (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Game.advantage ((ProbOracleComp.runWith first program s).bind next)
        ((ProbOracleComp.runWith second program s).bind next) : ℝ) ≤
      ((ProbOracleComp.runWith first program s).toOuterMeasure {x | bad x.2}).toReal := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.advantage_le h program s next

end Cslib.ProbOracleComp.IdenticalUntilBad

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Run a `FunctionOracleComp Unit α` against a stateless deterministic oracle
`o : List Bool → List Bool` and feed its output to `next : α → Game`. -/
noncomputable def runStatelessOracle {α : Type} (o : List Bool → List Bool)
    (prog : FunctionOracleComp Unit α) (next : α → Game) : Game :=
  (ProbComp.eval ((prog.runState fun req (s : Unit) => pure (o req.2, s)).run ())).bind
    fun out => next out.1

/-- Running a pure value against a stateless oracle immediately invokes `next`. -/
@[simp]
theorem runStatelessOracle_pure {α : Type} (o : List Bool → List Bool)
    (a : α) (next : α → Game) :
    runStatelessOracle o (pure a) next = next a := by
  simp [runStatelessOracle]

/-- A private coin sample in `runStatelessOracle` averages over a uniform `Fin (m + 1)` draw. -/
theorem runStatelessOracle_query_inl {α : Type} (o : List Bool → List Bool)
    (m : ℕ)
    (k : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inl m) →
      OracleComp (probOracleSpec (fun _ : Unit × List Bool => List Bool)) α)
    (next : α → Game) :
    runStatelessOracle o (OracleComp.query (Sum.inl m) >>= k) next =
      (PMF.uniformOfFintype (Fin (m + 1))).bind
        (fun x => runStatelessOracle o (k x) next) := by
  simp [runStatelessOracle, ProbOracleComp.runState, OracleComp.sumHandler, StateT.run_bind,
    ProbComp.eval_bind, PMF.bind_bind]

/-- An external query in `runStatelessOracle` feeds `o req.2` directly to the continuation. -/
theorem runStatelessOracle_query_inr {α : Type} (o : List Bool → List Bool)
    (req : Unit × List Bool)
    (k : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inr req) →
      OracleComp (probOracleSpec (fun _ : Unit × List Bool => List Bool)) α)
    (next : α → Game) :
    runStatelessOracle o (OracleComp.query (Sum.inr req) >>= k) next =
      runStatelessOracle o (k (o req.2)) next := by
  rw [runStatelessOracle, ProbOracleComp.runState, OracleComp.interpret_bind,
    OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_bind]
  rfl

/-- **General stateless oracle until-bad bound**: if `prog : ProbOracleComp (fun _ : Query => R) α`
makes at most `Q` oracle queries, `o₁ τ req` agrees with `o₂ req` whenever `isBad τ req = false`,
and for every `req` the `μ`-probability of `isBad τ req = true` is at most `δ`, then replacing
`o₁ τ` by `o₂` (with continuation `next τ`) changes the probability of each outcome `b : Bool` by
at most `Q * δ`. -/
theorem run_bind_le_of_stateless {Query R T α : Type} (μ : PMF T)
    (o₁ : T → Query → R) (o₂ : Query → R)
    (isBad : T → Query → Bool) (next : T → α → Game)
    {Q : ℕ} {δ : ℝ≥0∞}
    {prog : ProbOracleComp (fun _ : Query => R) α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, (∑' τ, μ τ * if isBad τ req then (1 : ℝ≥0∞) else 0) ≤ δ)
    (b : Bool) :
    ((μ.bind fun τ => (ProbComp.eval (prog.run fun req => pure (o₁ τ req))).bind (next τ)) b ≤
      (μ.bind fun τ => (ProbComp.eval (prog.run fun req => pure (o₂ req))).bind (next τ)) b +
        (Q : ℝ≥0∞) * δ) ∧
    ((μ.bind fun τ => (ProbComp.eval (prog.run fun req => pure (o₂ req))).bind (next τ)) b ≤
      (μ.bind fun τ => (ProbComp.eval (prog.run fun req => pure (o₁ τ req))).bind (next τ)) b +
        (Q : ℝ≥0∞) * δ) := by
  induction hq with
  | pure a Q =>
    simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind]
    exact ⟨le_self_add, le_self_add⟩
  | liftBind q k Q _ ih =>
    rcases q with m | req
    · simp only [Sum.elim_inl, Nat.add_zero]
      have hinl (o : T → Query → R) :
          (μ.bind fun τ =>
            (ProbComp.eval (ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= k)
              fun req => pure (o τ req))).bind (next τ)) =
          (PMF.uniformOfFintype (Fin (m + 1))).bind fun x => μ.bind fun τ =>
            (ProbComp.eval (ProbOracleComp.run (k x) fun req => pure (o τ req))).bind (next τ) := by
        simp only [ProbOracleComp.run, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_bind]
        exact PMF.bind_comm μ (PMF.uniformOfFintype (Fin (m + 1))) _
      rw [hinl o₁, hinl (fun _ => o₂)]
      exact ⟨PMF.bind_apply_le_add_const_on_support _ _ fun x _ => (ih x).1,
        PMF.bind_apply_le_add_const_on_support _ _ fun x _ => (ih x).2⟩
    · simp only [Sum.elim_inr, ProbOracleComp.run, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.sumHandler, pure_bind]
      have hstep (f g : T → Game) (hfg : ∀ τ, isBad τ req = false → f τ = g τ) :
          (μ.bind f) b ≤ (μ.bind g) b + δ := by
        simp only [PMF.bind_apply]
        calc ∑' τ, μ τ * f τ b
            ≤ ∑' τ, (μ τ * g τ b + μ τ * if isBad τ req then 1 else 0) :=
              tsum_le_tsum fun τ => by
                cases hb : isBad τ req
                · simp [hfg τ hb]
                · simp only [↓reduceIte, mul_one]
                  exact le_add_of_le_right (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _))
          _ = (∑' τ, μ τ * g τ b) + ∑' τ, μ τ * if isBad τ req then 1 else 0 := tsum_add
          _ ≤ (∑' τ, μ τ * g τ b) + δ := add_le_add le_rfl (hbad req)
      let run (τ : T) (x : R) :=
        (ProbComp.eval (ProbOracleComp.run (k x) fun q => pure (o₁ τ q))).bind (next τ)
      have hstep1 := hstep (fun τ => run τ (o₁ τ req)) (fun τ => run τ (o₂ req))
        fun τ hb => congrArg (run τ) (hagree τ req hb)
      have hstep2 := hstep (fun τ => run τ (o₂ req)) (fun τ => run τ (o₁ τ req))
        fun τ hb => congrArg (run τ) (hagree τ req hb).symm
      rw [show ((Q + 1 : ℕ) : ℝ≥0∞) * δ = (Q : ℝ≥0∞) * δ + δ by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]]
      exact ⟨(hstep1.trans (add_le_add (ih (o₂ req)).1 le_rfl)).trans_eq (add_assoc _ _ _),
        ((ih (o₂ req)).2.trans (add_le_add hstep2 le_rfl)).trans_eq (by ac_rfl)⟩

/-- `Game.advantage` corollary of `run_bind_le_of_stateless` when `δ = (q : ℝ≥0∞)⁻¹`. -/
theorem advantage_run_bind_le_of_stateless {Query R T α : Type} (μ : PMF T)
    (o₁ : T → Query → R) (o₂ : Query → R)
    (isBad : T → Query → Bool) (next : T → α → Game)
    {Q q : ℕ} [NeZero q]
    {prog : ProbOracleComp (fun _ : Query => R) α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, (∑' τ, μ τ * if isBad τ req then (1 : ℝ≥0∞) else 0) ≤ (q : ℝ≥0∞)⁻¹) :
    Game.advantage
      (μ.bind fun τ => (ProbComp.eval (prog.run fun req => pure (o₁ τ req))).bind (next τ))
      (μ.bind fun τ => (ProbComp.eval (prog.run fun req => pure (o₂ req))).bind (next τ)) ≤
      (Q : ℝ≥0) / (q : ℝ≥0) := by
  have h := run_bind_le_of_stateless μ o₁ o₂ isBad next hq hagree hbad true
  have hne : (Q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top Q)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hadv := Game.advantage_le_of_apply_le hne h.1 h.2
  ennreal_to_real at hadv
  rw [← div_eq_mul_inv] at hadv
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_div, NNReal.coe_natCast] using hadv)

/-- Running a stateless oracle via `runStatelessOracle` equals running `prog` directly against
`fun req => pure (o req.2)` and binding the continuation `next`. -/
theorem runStatelessOracle_eq_run {α : Type} (o : List Bool → List Bool)
    (prog : FunctionOracleComp Unit α) (next : α → Game) :
    runStatelessOracle o prog next =
      (ProbComp.eval (prog.run fun req => pure (o req.2))).bind next := by
  unfold runStatelessOracle
  have hhandler :
      (fun (req : Unit × List Bool) (s : Unit) =>
        (pure (o req.2, s) : ProbComp (List Bool × Unit))) =
      fun req => StateT.lift (pure (o req.2)) := by
    funext req s
    simp [StateT.lift]
  rw [hhandler, ProbOracleComp.runState_lift, ProbComp.eval_map, PMF.bind_map]
  rfl

/-- **Stateless oracle until-bad bound**: if `prog` makes at most `Q` oracle queries, `o₁ τ req`
agrees with `o₂ req` whenever `isBad τ req = false`, and for every `req` the `μ`-probability of
`isBad τ req = true` is at most `δ`, then replacing `o₁ τ` by `o₂` (with continuation `next τ`)
changes the probability of each outcome `b : Bool` by at most `Q * δ`. -/
theorem runStatelessOracle_bind_le {T α : Type} (μ : PMF T)
    (o₁ : T → List Bool → List Bool) (o₂ : List Bool → List Bool)
    (isBad : T → List Bool → Bool) (next : T → α → Game)
    {Q : ℕ} {δ : ℝ≥0∞}
    {prog : FunctionOracleComp Unit α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, (∑' τ, μ τ * if isBad τ req then (1 : ℝ≥0∞) else 0) ≤ δ)
    (b : Bool) :
    ((μ.bind fun τ => runStatelessOracle (o₁ τ) prog (next τ)) b ≤
      (μ.bind fun τ => runStatelessOracle o₂ prog (next τ)) b + (Q : ℝ≥0∞) * δ) ∧
    ((μ.bind fun τ => runStatelessOracle o₂ prog (next τ)) b ≤
      (μ.bind fun τ => runStatelessOracle (o₁ τ) prog (next τ)) b + (Q : ℝ≥0∞) * δ) := by
  simp_rw [runStatelessOracle_eq_run]
  exact run_bind_le_of_stateless (Query := Unit × List Bool) (R := List Bool) μ
    (fun τ req => o₁ τ req.2) (fun req => o₂ req.2)
    (fun τ req => isBad τ req.2) next hq (fun τ req => hagree τ req.2) (fun req => hbad req.2) b

/-- `Game.advantage` corollary of `runStatelessOracle_bind_le` when `δ = (q : ℝ≥0∞)⁻¹`. -/
theorem advantage_runStatelessOracle_bind_le {T α : Type} (μ : PMF T)
    (o₁ : T → List Bool → List Bool) (o₂ : List Bool → List Bool)
    (isBad : T → List Bool → Bool) (next : T → α → Game)
    {Q q : ℕ} [NeZero q]
    {prog : FunctionOracleComp Unit α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, (∑' τ, μ τ * if isBad τ req then (1 : ℝ≥0∞) else 0) ≤ (q : ℝ≥0∞)⁻¹) :
    Game.advantage
      (μ.bind fun τ => runStatelessOracle (o₁ τ) prog (next τ))
      (μ.bind fun τ => runStatelessOracle o₂ prog (next τ)) ≤
      (Q : ℝ≥0) / (q : ℝ≥0) := by
  simp_rw [runStatelessOracle_eq_run]
  exact advantage_run_bind_le_of_stateless (Query := Unit × List Bool) (R := List Bool) μ
    (fun τ req => o₁ τ req.2) (fun req => o₂ req.2)
    (fun τ req => isBad τ req.2) next hq (fun τ req => hagree τ req.2) (fun req => hbad req.2)

/-- An independent outer `PMF.bind` commutes with `runStatelessOracle`. -/
theorem bind_runStatelessOracle_comm {α β : Type} (μ : PMF β)
    (o : List Bool → List Bool) (prog : FunctionOracleComp Unit α) (next : β → α → Game) :
    (μ.bind fun b => runStatelessOracle o prog (next b)) =
      runStatelessOracle o prog (fun a => μ.bind fun b => next b a) := by
  unfold runStatelessOracle
  exact PMF.bind_comm μ _ _

/-- Support-restricted continuation bound for `runStatelessOracle`. -/
theorem advantage_runStatelessOracle_le_of_support {α : Type}
    (o : List Bool → List Bool) (prog : FunctionOracleComp Unit α)
    (next₁ next₂ : α → Game) {ε : ℝ≥0}
    (h : ∀ out ∈ (ProbComp.eval
      ((prog.runState fun req (s : Unit) => pure (o req.2, s)).run ())).support,
      Game.advantage (next₁ out.1) (next₂ out.1) ≤ ε) :
    Game.advantage (runStatelessOracle o prog next₁) (runStatelessOracle o prog next₂) ≤ ε :=
  advantage_bind_le_of_support _ _ _ h

/-- Two `ZMod q`-indexed game families that agree outside a single point `x₀` have `Game.advantage`
at most `1 / q` under `PMF.uniformOfFintype (ZMod q)`. -/
theorem advantage_uniform_bind_of_eq_of_ne {q : ℕ} [NeZero q] (x₀ : ZMod q)
    (g₁ g₂ : ZMod q → Game) (heq : ∀ x ≠ x₀, g₁ x = g₂ x) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind g₁)
      ((PMF.uniformOfFintype (ZMod q)).bind g₂) ≤ 1 / (q : ℝ≥0) := by
  let err : ZMod q → Game := fun x => PMF.pure (decide (x = x₀))
  have hadv := advantage_bind_le_succProbability_bind (PMF.uniformOfFintype (ZMod q)) g₁ g₂ err
    fun x => by
      by_cases hx : x = x₀
      · simp only [err, hx, decide_true, PMF.pure_apply, ↓reduceIte]
        exact ⟨le_add_of_le_right (PMF.coe_le_one _ _),
          le_add_of_le_right (PMF.coe_le_one _ _)⟩
      · rw [heq x hx]
        exact ⟨le_self_add, le_self_add⟩
  refine hadv.trans_eq ?_
  simp only [Game.succProbability, err, PMF.bind_apply, PMF.pure_apply, true_eq_decide_iff,
    mul_ite, mul_one, mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]

/-- Stateful oracle handler that replies with `o₂ request.2` and updates its `Option (List Bool)`
state to `some (extract request.2)` whenever `isBad request.2` holds. -/
def finderPhase2Oracle (o₂ : List Bool → List Bool) (isBad : List Bool → Bool)
    (extract : List Bool → List Bool) (request : Unit × List Bool) :
    StateT (Option (List Bool)) ProbComp (List Bool) :=
  fun s => pure (o₂ request.2, if isBad request.2 then some (extract request.2) else s)

/-- Run `prog` against `finderPhase2Oracle` starting from `s : Option (List Bool)` and test whether
the final state satisfies `isGood`. -/
noncomputable def runFinderOracle {α : Type} (o₂ : List Bool → List Bool)
    (isBad : List Bool → Bool) (extract : List Bool → List Bool)
    (prog : FunctionOracleComp Unit α) (s : Option (List Bool))
    (isGood : List Bool → Bool) : Game :=
  (ProbComp.eval ((prog.runState (finderPhase2Oracle o₂ isBad extract)).run s)).bind
    fun out => PMF.pure (out.2.elim false isGood)

/-- Running a pure value against `finderPhase2Oracle` returns whether the initial state `s`
satisfies `isGood`. -/
@[simp]
theorem runFinderOracle_pure {α : Type} (o₂ : List Bool → List Bool)
    (isBad : List Bool → Bool) (extract : List Bool → List Bool)
    (a : α) (s : Option (List Bool)) (isGood : List Bool → Bool) :
    runFinderOracle o₂ isBad extract (pure a) s isGood = PMF.pure (s.elim false isGood) := by
  simp [runFinderOracle]

/-- A private coin sample in `runFinderOracle` averages over a uniform `Fin (m + 1)` draw. -/
theorem runFinderOracle_query_inl {α : Type} (o₂ : List Bool → List Bool)
    (isBad : List Bool → Bool) (extract : List Bool → List Bool)
    (m : ℕ)
    (k : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inl m) →
      OracleComp (probOracleSpec (fun _ : Unit × List Bool => List Bool)) α)
    (s : Option (List Bool)) (isGood : List Bool → Bool) :
    runFinderOracle o₂ isBad extract (OracleComp.query (Sum.inl m) >>= k) s isGood =
      (PMF.uniformOfFintype (Fin (m + 1))).bind
        (fun x => runFinderOracle o₂ isBad extract (k x) s isGood) := by
  simp [runFinderOracle, ProbOracleComp.runState, OracleComp.sumHandler, StateT.run_bind,
    ProbComp.eval_bind, PMF.bind_bind]

/-- An external query in `runFinderOracle` replies with `o₂ req.2` and latches `extract req.2` when
`isBad req.2` holds. -/
theorem runFinderOracle_query_inr {α : Type} (o₂ : List Bool → List Bool)
    (isBad : List Bool → Bool) (extract : List Bool → List Bool)
    (req : Unit × List Bool)
    (k : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inr req) →
      OracleComp (probOracleSpec (fun _ : Unit × List Bool => List Bool)) α)
    (s : Option (List Bool)) (isGood : List Bool → Bool) :
    runFinderOracle o₂ isBad extract (OracleComp.query (Sum.inr req) >>= k) s isGood =
      runFinderOracle o₂ isBad extract (k (o₂ req.2))
        (if isBad req.2 then some (extract req.2) else s) isGood := by
  rw [runFinderOracle, ProbOracleComp.runState, OracleComp.interpret_bind,
    OracleComp.interpret_query,
    OracleComp.sumHandler_inr, StateT.run_bind]
  rfl

/-- Once `s` satisfies `s.elim false isGood = true`, `runFinderOracle` succeeds with
probability `1`. -/
theorem runFinderOracle_true_of_good {α : Type} (o₂ : List Bool → List Bool)
    (isBad : List Bool → Bool) (extract : List Bool → List Bool)
    (isGood : List Bool → Bool)
    (hbad_good : ∀ req, isBad req = true → isGood (extract req) = true)
    (prog : FunctionOracleComp Unit α) :
    ∀ (s : Option (List Bool)), s.elim false isGood = true →
      runFinderOracle o₂ isBad extract prog s isGood true = 1 := by
  induction prog using OracleComp.induction with
  | pure a => exact fun s hs => by simp [hs]
  | query_bind q k ih =>
    intro s hs
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | req
    · rw [runFinderOracle_query_inl, PMF.bind_apply]
      simp_rw [ih _ s hs, mul_one, PMF.tsum_coe]
    · rw [runFinderOracle_query_inr]
      cases hb : isBad req.2
      · exact ih _ s hs
      · exact ih _ _ (hbad_good req.2 hb)

/-- **Finder-oracle until-bad bound**: if `o₁ req = o₂ req` whenever `isBad req = false` and every
query with `isBad req = true` satisfies `isGood (extract req) = true`, then the difference between
`runStatelessOracle o₁ prog next` and `runStatelessOracle o₂ prog next` is bounded by the
probability that `runFinderOracle o₂ isBad extract prog none isGood` outputs `true`. -/
theorem runStatelessOracle_le_runFinderOracle {α : Type}
    (o₁ o₂ : List Bool → List Bool) (isBad : List Bool → Bool)
    (extract : List Bool → List Bool) (isGood : List Bool → Bool)
    (hagree : ∀ req, isBad req = false → o₁ req = o₂ req)
    (hbad_good : ∀ req, isBad req = true → isGood (extract req) = true)
    (prog : FunctionOracleComp Unit α) (next : α → Game) (b : Bool) :
    (runStatelessOracle o₁ prog next b ≤
      runStatelessOracle o₂ prog next b +
        runFinderOracle o₂ isBad extract prog none isGood true) ∧
    (runStatelessOracle o₂ prog next b ≤
      runStatelessOracle o₁ prog next b +
        runFinderOracle o₂ isBad extract prog none isGood true) := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp only [runStatelessOracle_pure, runFinderOracle_pure]
    exact ⟨le_self_add, le_self_add⟩
  | query_bind q k ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | req
    · rw [runStatelessOracle_query_inl, runStatelessOracle_query_inl, runFinderOracle_query_inl]
      simp only [PMF.bind_apply]
      exact ⟨(tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (ih x).1 zero_le).trans_eq
          (by simp only [mul_add, tsum_add]),
        (tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (ih x).2 zero_le).trans_eq
          (by simp only [mul_add, tsum_add])⟩
    · rw [runStatelessOracle_query_inr, runStatelessOracle_query_inr, runFinderOracle_query_inr]
      cases hb : isBad req.2
      · simpa only [Bool.false_eq_true, ↓reduceIte, hagree req.2 hb] using ih (o₂ req.2)
      · simp only [↓reduceIte, runFinderOracle_true_of_good o₂ isBad extract isGood hbad_good
          (k (o₂ req.2)) (some (extract req.2)) (hbad_good req.2 hb)]
        exact ⟨le_add_of_le_right (PMF.coe_le_one _ _),
          le_add_of_le_right (PMF.coe_le_one _ _)⟩

end Cslib.Crypto.Game
