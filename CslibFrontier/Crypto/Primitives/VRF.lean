/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Tactic.PMFSwap

/-!
# Verifiable Random Functions (Micali–Rabin–Vadhan Interface & Guessing Reduction)

This module defines the generic interface for Verifiable Random Functions (VRFs) following
Micali, Rabin, and Vadhan (FOCS 1999) and [BonehShoup2023], Exercise 13.20, together with both
selective and full two-stage adaptive pseudorandomness games (allowing evaluation oracle queries
both **before** and **after** receiving the challenge output `y*`) and the exact factor-`|X|`
adaptive-to-selective guessing reduction on any finite nonempty domain `X`.

## Main definitions

* `Cslib.Crypto.VRF`: VRF scheme carrier (`keyGen`, `eval`, `verify`).
* `Cslib.Crypto.VRF.CompleteOn`, `Cslib.Crypto.VRF.UniqueOn`,
  `Cslib.Crypto.VRF.StronglyUniqueOn`: completeness, output uniqueness, and strong (output and
  proof) uniqueness predicates.
* `Cslib.Crypto.VRF.runGuard`, `Cslib.Crypto.VRF.runWithout`, `Cslib.Crypto.VRF.runLogged`:
  forbidden-point guarded and query-logging runners for `ProbOracleComp`.
* `Cslib.Crypto.VRF.SelectiveAdversary`, `Cslib.Crypto.VRF.AdaptiveAdversary`,
  `Cslib.Crypto.VRF.adaptiveToSelective`: selective and two-stage adaptive VRF distinguishers
  (with evaluation oracle access in both `phase1` and `phase2`) and the target-guessing wrapper.
* `Cslib.Crypto.VRF.selectiveExperiment`, `Cslib.Crypto.VRF.selectiveGame`,
  `Cslib.Crypto.VRF.selectiveAdvantage`, `Cslib.Crypto.VRF.adaptiveExperiment`,
  `Cslib.Crypto.VRF.adaptiveGame`, `Cslib.Crypto.VRF.adaptiveAdvantage`: selective and adaptive
  VRF pseudorandomness experiments, games, and distinguishing advantages.

## Main results

* `Cslib.Crypto.VRF.adaptiveGame_eq_card_mul_avg_selectiveGame`,
  `Cslib.Crypto.VRF.adaptiveAdvantage_eq_card_mul_avg_selective`: exact information-theoretic
  guessing reduction linking adaptive advantage on any finite nonempty domain `X` to `|X|` times
  the uniform-target selective advantage.

## Scope

This module defines the typed VRF interface and proves the exact information-theoretic
adaptive-to-selective guessing identity for arbitrary `ProbOracleComp` adversaries without
word-level encodings or PPT runtime bounds. For the pairing-based Dodis–Yampolskiy VRF
instantiation and its two-stage `q`-DBDHI reductions, see
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.TwoStage` (and
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security` for the word-level strict-PPT
pre-challenge-only reduction).

## References

* S. Micali, M. O. Rabin, and S. P. Vadhan, *Verifiable Random Functions*, FOCS 1999,
  pp. 120–130.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 13.20.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability
open scoped NNReal

/-- A Verifiable Random Function (VRF) scheme (Micali–Rabin–Vadhan, FOCS 1999; [BonehShoup2023],
Exercise 13.20) with public keys `PK`, secret keys `SK`, domain `X`, range `Y`, and proofs
`Proof`. -/
structure VRF (PK SK X Y Proof : Type) where
  /-- Probabilistic key generation producing a public/secret key pair `(pk, sk)`. -/
  keyGen : ProbComp (PK × SK)
  /-- Deterministic evaluation producing the pseudorandom value `y` and proof `π`. -/
  eval : SK → X → Y × Proof
  /-- Deterministic verification checking whether `π` certifies `y` at input `x` under `pk`. -/
  verify : PK → X → Y → Proof → Bool

namespace VRF

variable {PK SK X Y Proof : Type}

/-- Completeness of a VRF on all key pairs in the support of `keyGen` and all inputs satisfying
`Valid sk x`. -/
@[expose] def CompleteOn (vrf : VRF PK SK X Y Proof) (Valid : SK → X → Prop) : Prop :=
  ∀ pk sk, (pk, sk) ∈ (ProbComp.eval vrf.keyGen).support →
    ∀ x, Valid sk x →
      let ⟨y, π⟩ := vrf.eval sk x
      vrf.verify pk x y π = true

/-- Output uniqueness of a VRF: for every public key satisfying `ValidPK pk` and every input `x`,
at most one output `y` has a verifying proof. -/
@[expose] def UniqueOn (vrf : VRF PK SK X Y Proof) (ValidPK : PK → Prop) : Prop :=
  ∀ pk, ValidPK pk → ∀ x y₁ y₂ π₁ π₂,
    vrf.verify pk x y₁ π₁ = true → vrf.verify pk x y₂ π₂ = true → y₁ = y₂

/-- Strong uniqueness (unique output and unique proof) of a VRF for every public key satisfying
`ValidPK pk`. -/
@[expose] def StronglyUniqueOn (vrf : VRF PK SK X Y Proof) (ValidPK : PK → Prop) : Prop :=
  ∀ pk, ValidPK pk → ∀ x y₁ y₂ π₁ π₂,
    vrf.verify pk x y₁ π₁ = true → vrf.verify pk x y₂ π₂ = true → y₁ = y₂ ∧ π₁ = π₂

/-- Strong uniqueness implies standard VRF output uniqueness. -/
theorem StronglyUniqueOn.uniqueOn {vrf : VRF PK SK X Y Proof} {ValidPK : PK → Prop}
    (h : vrf.StronglyUniqueOn ValidPK) : vrf.UniqueOn ValidPK :=
  fun pk hpk x y₁ y₂ π₁ π₂ h₁ h₂ => (h pk hpk x y₁ y₂ π₁ π₂ h₁ h₂).1

/-! ### Guarded and query-logging oracle runners -/

/-- Run an oracle program against an oracle defined on `X \ {forbid}`, aborting immediately with
`none` if `forbid` is ever queried. -/
@[expose] def runGuard [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R)
    (prog : ProbOracleComp (fun _ : X => R) α) : ProbComp (Option α) :=
  OptionT.run <|
    OracleComp.interpret
      (OracleComp.sumHandler
        (m := OptionT ProbComp)
        (fun n => OptionT.lift (ProbComp.unifFin n))
        (fun x => if h : x = forbid then OptionT.mk (pure none) else OptionT.lift (O ⟨x, h⟩)))
      prog

/-- Run a Boolean oracle program against an oracle on `X \ {forbid}`, returning `false` if `forbid`
is ever queried. -/
@[expose] def runWithout [DecidableEq X] {R : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R)
    (prog : ProbOracleComp (fun _ : X => R) Bool) : ProbComp Bool :=
  (·.getD false) <$> runGuard forbid O prog

/-- Run an oracle program against a deterministic oracle `O`, prepending every queried point onto
the query log `qs` via `ProbOracleComp.runState`. -/
@[expose] def runLogged {R α : Type} (O : X → R)
    (prog : ProbOracleComp (fun _ : X => R) α) (qs : List X) : ProbComp (α × List X) :=
  (prog.runState fun x log => pure (O x, x :: log)).run qs

private theorem runGuard_pure [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R) (a : α) :
    runGuard forbid O (pure a) = pure (some a) := rfl

/-- Binding a continuation after a guarded oracle run short-circuits on `none`. -/
theorem runGuard_bind [DecidableEq X] {R α β : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R)
    (prog : ProbOracleComp (fun _ : X => R) α)
    (next : α → ProbOracleComp (fun _ : X => R) β) :
    runGuard forbid O (prog >>= next) =
      runGuard forbid O prog >>= fun
        | none => pure none
        | some a => runGuard forbid O (next a) := by
  simp only [runGuard, OracleComp.interpret_bind, OptionT.run_bind, Option.elimM]
  congr 1
  funext o
  cases o <;> rfl

/-- A guarded oracle run commutes with uniform sampling steps. -/
theorem runGuard_sample_unifFin_bind [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : X => R) α) :
    runGuard forbid O (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) =
      ProbComp.unifFin n >>= fun i => runGuard forbid O (cont i) := by
  rw [runGuard_bind]
  simp only [runGuard, ProbOracleComp.sample_unifFin, OracleComp.interpret_query,
    OptionT.run_lift, bind_assoc, pure_bind]

/-- A guarded oracle run returns `none` if `x = forbid` and otherwise queries `O ⟨x, h⟩`. -/
theorem runGuard_query_bind [DecidableEq X] {R α : Type} (forbid : X)
    (O : {x : X // x ≠ forbid} → ProbComp R) (x : X)
    (cont : R → ProbOracleComp (fun _ : X => R) α) :
    runGuard forbid O (ProbOracleComp.query x >>= cont) =
      if h : x = forbid then pure none else O ⟨x, h⟩ >>= fun r => runGuard forbid O (cont r) := by
  rw [runGuard_bind]
  simp only [runGuard, ProbOracleComp.query, OracleComp.interpret_query, OracleComp.sumHandler]
  split_ifs with h
  · simp only [OptionT.run_mk, pure_bind]
  · simp only [OptionT.run_lift, bind_assoc, pure_bind]

private theorem eval_runLogged_guard_eq_runGuard [DecidableEq X] {R α : Type} (forbid : X)
    (O : X → R) (prog : ProbOracleComp (fun _ : X => R) α) (qs : List X) :
    (ProbComp.eval (runLogged O prog qs)).bind
        (fun ⟨a, log⟩ => if forbid ∈ log then PMF.pure none else PMF.pure (some a)) =
      if forbid ∈ qs then PMF.pure none
      else ProbComp.eval (runGuard forbid (fun x => pure (O x.val)) prog) := by
  induction prog using ProbOracleComp.induction generalizing qs with
  | pure a =>
    simp only [runLogged, ProbOracleComp.runState_pure, StateT.run_pure, runGuard_pure,
      ProbComp.eval_pure, PMF.pure_bind]
  | sample_bind n cont ih =>
    simp only [runLogged, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at ih ⊢
    rw [runGuard_sample_unifFin_bind, ProbComp.eval_bind, PMF.bind_bind]
    split_ifs with hqs
    · trans (ProbComp.eval (ProbComp.unifFin n)).bind fun _ => PMF.pure none
      · congr 1
        funext i
        simp only [ih i qs, hqs, ↓reduceIte]
      · exact PMF.bind_const _ _
    · rw [ProbComp.eval_bind]
      congr 1
      funext i
      simp only [ih i qs, hqs, ↓reduceIte]
  | query_bind x cont ih =>
    simp only [runLogged, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      StateT.run_bind] at ih ⊢
    dsimp only [StateT.run] at ih ⊢
    rw [pure_bind, runGuard_query_bind]
    dsimp only
    rw [ih (O x) (x :: qs)]
    by_cases hqs : forbid ∈ qs
    · have hmem : forbid ∈ x :: qs := List.mem_cons_of_mem x hqs
      simp only [hqs, hmem, ↓reduceIte]
    · simp only [hqs, ↓reduceIte]
      by_cases hx : x = forbid
      · subst hx
        simp
      · have hnotmem : forbid ∉ x :: qs := by simp [hqs, Ne.symm hx]
        simp [hx, hnotmem]

/-- Post-filtering a query-logged run against `forbid ∉ log` agrees with `runWithout forbid`. -/
theorem eval_runLogged_filter_eq_runWithout [DecidableEq X] {R : Type} (forbid : X)
    (O : X → R) (prog : ProbOracleComp (fun _ : X => R) Bool) (qs : List X) :
    (ProbComp.eval (runLogged O prog qs)).bind
        (fun ⟨b, log⟩ => PMF.pure (b && decide (forbid ∉ log))) =
      if forbid ∈ qs then PMF.pure false
      else ProbComp.eval (runWithout forbid (fun x => pure (O x.val)) prog) := by
  have h := congrArg (PMF.map (·.getD false))
    (eval_runLogged_guard_eq_runGuard forbid O prog qs)
  rw [PMF.map_bind] at h
  have hlhs :
      (fun p : Bool × List X =>
        (if forbid ∈ p.2 then PMF.pure (none : Option Bool) else PMF.pure (some p.1)).map
          (·.getD false)) =
      (fun ⟨b, log⟩ => PMF.pure (b && decide (forbid ∉ log))) := by
    funext ⟨b, log⟩
    by_cases hmem : forbid ∈ log <;> simp [hmem]
  rw [hlhs] at h
  rw [h]
  split_ifs with hmem
  · simp
  · simp only [runWithout, ProbComp.eval_map]

/-! ### Selective and two-stage adaptive adversaries and games -/

/-- A selective VRF distinguisher: given public key `pk` and challenge output `y*` for a fixed
target `x*`, it has oracle access to VRF evaluations on `X \ {x*}` and outputs a bit. -/
abbrev SelectiveAdversary (PK X Y Proof : Type) : Type :=
  PK → Y → ProbOracleComp (fun _ : X => Y × Proof) Bool

/-- A full two-stage adaptive VRF distinguisher: `phase1` queries the evaluation oracle and picks a
challenge input `x*` with saved state `st`; `phase2` receives `y*` and `st`, continues querying the
evaluation oracle (post-challenge), and outputs a bit. -/
structure AdaptiveAdversary (PK X Y Proof : Type) where
  /-- State carried from `phase1` to `phase2`. -/
  State : Type
  /-- Pre-challenge stage: given `pk` and oracle access to `eval`, output `(x*, st)`. -/
  phase1 : PK → ProbOracleComp (fun _ : X => Y × Proof) (X × State)
  /-- Post-challenge stage: given `(y*, st)` and oracle access to `eval`, output a bit. -/
  phase2 : Y → State → ProbOracleComp (fun _ : X => Y × Proof) Bool

/-- Turn an adaptive VRF adversary into a selective VRF adversary targeting `xStar`: runs `phase1`
and aborts with `false` unless `phase1` selects `xStar`, in which case it runs `phase2`. -/
@[expose] def adaptiveToSelective [DecidableEq X] (xStar : X)
    (A : AdaptiveAdversary PK X Y Proof) : SelectiveAdversary PK X Y Proof :=
  fun pk yStar => do
    let ⟨x, st⟩ ← A.phase1 pk
    if x = xStar then A.phase2 yStar st else pure false

/-- Selective VRF pseudorandomness experiment (`isRandom = false` gives the real VRF output at
`xStar`; `isRandom = true` gives a uniform output `ProbComp.uniform Y`). Any oracle query to `xStar`
immediately aborts with `false`. -/
@[expose] noncomputable def selectiveExperiment [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool) (xStar : X)
    (A : SelectiveAdversary PK X Y Proof) : ProbComp Bool := do
  let ⟨pk, sk⟩ ← vrf.keyGen
  let yStar ← if isRandom then ProbComp.uniform Y else pure (vrf.eval sk xStar).1
  runWithout xStar (fun x => pure (vrf.eval sk x.val)) (A pk yStar)

/-- Selective VRF pseudorandomness game distribution (`PMF Bool`). -/
@[expose] noncomputable def selectiveGame [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool) (xStar : X)
    (A : SelectiveAdversary PK X Y Proof) : Game :=
  ProbComp.eval (vrf.selectiveExperiment isRandom xStar A)

/-- Selective VRF distinguishing advantage of `A` at target `xStar`. -/
@[expose] noncomputable def selectiveAdvantage [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (xStar : X)
    (A : SelectiveAdversary PK X Y Proof) : ℝ≥0 :=
  Game.advantage (vrf.selectiveGame false xStar A) (vrf.selectiveGame true xStar A)

/-- Full two-stage adaptive VRF pseudorandomness experiment (`isRandom = false` gives the real VRF
output at `A`'s chosen `x*`; `isRandom = true` gives a uniform output `ProbComp.uniform Y`). If `A`
queries `x*` in either `phase1` or `phase2`, the experiment returns `false`. -/
@[expose] noncomputable def adaptiveExperiment [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool)
    (A : AdaptiveAdversary PK X Y Proof) : ProbComp Bool := do
  let ⟨pk, sk⟩ ← vrf.keyGen
  let ⟨⟨xStar, st⟩, qs₁⟩ ← runLogged (vrf.eval sk) (A.phase1 pk) []
  let yStar ← if isRandom then ProbComp.uniform Y else pure (vrf.eval sk xStar).1
  let ⟨b, qs₂⟩ ← runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁
  pure (b && decide (xStar ∉ qs₂))

/-- Adaptive VRF pseudorandomness game distribution (`PMF Bool`). -/
@[expose] noncomputable def adaptiveGame [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool)
    (A : AdaptiveAdversary PK X Y Proof) : Game :=
  ProbComp.eval (vrf.adaptiveExperiment isRandom A)

/-- Adaptive VRF distinguishing advantage of `A`. -/
@[expose] noncomputable def adaptiveAdvantage [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (A : AdaptiveAdversary PK X Y Proof) : ℝ≥0 :=
  Game.advantage (vrf.adaptiveGame false A) (vrf.adaptiveGame true A)

/-! ### Exact adaptive-to-selective guessing reduction -/

private theorem mul_bind_apply_eq {α β : Type} (c : ENNReal) (p : PMF α)
    (f g : α → PMF β) (b : β) (h : ∀ a, c * f a b = g a b) :
    c * (p.bind f) b = (p.bind g) b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, mul_left_comm c, h]

private theorem bind_filter_ne_eq_pure_false [DecidableEq X] {xStar xGuess : X}
    (hx : xStar ≠ xGuess) (p : PMF (Bool × List X)) :
    p.bind (fun ⟨b, qs⟩ => PMF.pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs))) =
      PMF.pure false := by
  have h : (fun (⟨b, qs⟩ : Bool × List X) =>
      PMF.pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs))) =
    fun _ => PMF.pure false := by
    funext ⟨b, qs⟩
    simp [hx]
  rw [h, PMF.bind_const]

private theorem eval_adaptive_at_fixedY [DecidableEq X]
    (vrf : VRF PK SK X Y Proof) (pk : PK) (sk : SK) (xGuess : X) (yStar : Y)
    (A : AdaptiveAdversary PK X Y Proof) :
    (ProbComp.eval (runLogged (vrf.eval sk) (A.phase1 pk) [])).bind
      (fun ⟨⟨xStar, st⟩, qs₁⟩ =>
        (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁)).bind
          fun ⟨b, qs₂⟩ => PMF.pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs₂))) =
    ProbComp.eval (runWithout xGuess (fun x => pure (vrf.eval sk x.val))
      (adaptiveToSelective xGuess A pk yStar)) := by
  have hstep1 :
      (fun (⟨⟨xStar, st⟩, qs₁⟩ : (X × A.State) × List X) =>
        (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁)).bind
          fun ⟨b, qs₂⟩ =>
            PMF.pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs₂))) =
      (fun (⟨p, qs₁⟩ : (X × A.State) × List X) =>
        (if xGuess ∈ qs₁ then PMF.pure (none : Option (X × A.State))
          else PMF.pure (some p)).bind fun
          | none => PMF.pure false
          | some ⟨x, st⟩ =>
            if x = xGuess then
              ProbComp.eval (runWithout xGuess (fun q => pure (vrf.eval sk q.val))
                (A.phase2 yStar st))
            else PMF.pure false) := by
    funext ⟨⟨xStar, st⟩, qs₁⟩
    dsimp only
    by_cases hx : xStar = xGuess
    · subst hx
      simp only [decide_true, Bool.and_true, eval_runLogged_filter_eq_runWithout]
      split_ifs <;> simp
    · rw [bind_filter_ne_eq_pure_false hx]
      split_ifs <;> simp [hx]
  rw [hstep1, ← PMF.bind_bind, eval_runLogged_guard_eq_runGuard]
  simp only [List.not_mem_nil, ↓reduceIte, runWithout, adaptiveToSelective, runGuard_bind,
    ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
  congr 1
  funext opt
  cases opt with
  | none => simp
  | some p =>
    dsimp only
    split_ifs
    · rfl
    · simp [runGuard_pure]

private theorem eval_adaptive_at_eq_selective [DecidableEq X] [Fintype Y] [Nonempty Y]
    (vrf : VRF PK SK X Y Proof) (isRandom : Bool) (pk : PK) (sk : SK) (xGuess : X)
    (A : AdaptiveAdversary PK X Y Proof) :
    ((ProbComp.eval (runLogged (vrf.eval sk) (A.phase1 pk) [])).bind fun ⟨⟨xStar, st⟩, qs₁⟩ =>
      (if isRandom then PMF.uniformOfFintype Y else PMF.pure (vrf.eval sk xStar).1).bind
        fun yStar =>
          (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁)).bind
            fun ⟨b, qs₂⟩ => PMF.pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs₂))) =
      (if isRandom then PMF.uniformOfFintype Y else PMF.pure (vrf.eval sk xGuess).1).bind
        fun yStar =>
          ProbComp.eval (runWithout xGuess (fun x => pure (vrf.eval sk x.val))
            (adaptiveToSelective xGuess A pk yStar)) := by
  cases isRandom with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    rw [← eval_adaptive_at_fixedY vrf pk sk xGuess (vrf.eval sk xGuess).1 A]
    congr 1
    funext ⟨⟨xStar, st⟩, qs₁⟩
    by_cases hx : xStar = xGuess
    · subst hx
      rfl
    · simp only [bind_filter_ne_eq_pure_false hx]
  | true =>
    simp only [↓reduceIte]
    pmf_swap with yStar
    exact eval_adaptive_at_fixedY vrf pk sk xGuess yStar A

/-- Exact probability identity for the guessing reduction: the adaptive game acceptance probability
equals `|X|` times the acceptance probability of the uniform-target selective game. -/
theorem adaptiveGame_eq_card_mul_avg_selectiveGame [DecidableEq X] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (vrf : VRF PK SK X Y Proof) (isRandom : Bool)
    (A : AdaptiveAdversary PK X Y Proof) :
    Game.succProbability (vrf.adaptiveGame isRandom A) =
      (Fintype.card X : ℝ≥0) *
        Game.succProbability
          ((PMF.uniformOfFintype X).bind fun xStar =>
            vrf.selectiveGame isRandom xStar (adaptiveToSelective xStar A)) := by
  apply ENNReal.coe_injective
  simp only [Game.succProbability, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  have hcard_ne : (Fintype.card X : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card X : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  symm
  unfold selectiveGame selectiveExperiment adaptiveGame adaptiveExperiment
  simp only [ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine mul_bind_apply_eq _ _ _ _ _ fun ⟨pk, sk⟩ => ?_
  dsimp only
  have hif : ∀ (x : X) (f : Y → ProbComp Bool),
      ProbComp.eval (if isRandom then ProbComp.uniform Y >>= f else pure (vrf.eval sk x).1 >>= f) =
        (if isRandom then PMF.uniformOfFintype Y else PMF.pure (vrf.eval sk x).1).bind
          fun y => ProbComp.eval (f y) := fun x f => by
    cases isRandom <;> simp
  simp only [hif, ProbComp.eval_bind, ProbComp.eval_pure]
  have hsel : ∀ xGuess : X,
      ((if isRandom then PMF.uniformOfFintype Y else PMF.pure (vrf.eval sk xGuess).1).bind
        fun yStar => ProbComp.eval (runWithout xGuess (fun x => pure (vrf.eval sk x.val))
          (adaptiveToSelective xGuess A pk yStar))) = _ :=
    fun xGuess => (eval_adaptive_at_eq_selective vrf isRandom pk sk xGuess A).symm
  simp_rw [hsel]
  rw [show ((PMF.uniformOfFintype X).bind fun xGuess =>
      (ProbComp.eval (runLogged (vrf.eval sk) (A.phase1 pk) [])).bind fun ⟨⟨xStar, st⟩, qs₁⟩ =>
        (if isRandom then PMF.uniformOfFintype Y else PMF.pure (vrf.eval sk xStar).1).bind
          fun yStar => (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁)).bind
            fun ⟨b, qs₂⟩ => PMF.pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs₂))) =
      (ProbComp.eval (runLogged (vrf.eval sk) (A.phase1 pk) [])).bind fun ⟨⟨xStar, st⟩, qs₁⟩ =>
        (if isRandom then PMF.uniformOfFintype Y else PMF.pure (vrf.eval sk xStar).1).bind
          fun yStar => (ProbComp.eval (runLogged (vrf.eval sk) (A.phase2 yStar st) qs₁)).bind
            fun ⟨b, qs₂⟩ => (PMF.uniformOfFintype X).bind fun xGuess =>
              PMF.pure (b && decide (xStar = xGuess) && decide (xStar ∉ qs₂)) by pmf_swap]
  refine mul_bind_apply_eq _ _ _ _ _ fun ⟨⟨xStar, st⟩, qs₁⟩ =>
    mul_bind_apply_eq _ _ _ _ _ fun yStar =>
      mul_bind_apply_eq _ _ _ _ _ fun ⟨b, qs₂⟩ => ?_
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ENNReal.tsum_mul_left]
  rw [tsum_eq_single xStar]
  · simp only [decide_true, Bool.and_true, ← mul_assoc,
      ENNReal.mul_inv_cancel hcard_ne hcard_top, one_mul]
  · intro xGuess hx
    simp [Ne.symm hx]

/-- **Generic adaptive-to-selective VRF guessing reduction**: over any finite nonempty domain `X`,
the full two-stage adaptive distinguishing advantage equals `|X|` times the distinguishing
advantage of the uniform-target selective game. -/
theorem adaptiveAdvantage_eq_card_mul_avg_selective [DecidableEq X] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (vrf : VRF PK SK X Y Proof)
    (A : AdaptiveAdversary PK X Y Proof) :
    vrf.adaptiveAdvantage A =
      (Fintype.card X : ℝ≥0) *
        Game.advantage
          ((PMF.uniformOfFintype X).bind fun xStar =>
            vrf.selectiveGame false xStar (adaptiveToSelective xStar A))
          ((PMF.uniformOfFintype X).bind fun xStar =>
            vrf.selectiveGame true xStar (adaptiveToSelective xStar A)) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, adaptiveAdvantage, Game.coe_advantage, Game.coe_advantage,
    adaptiveGame_eq_card_mul_avg_selectiveGame vrf false A,
    adaptiveGame_eq_card_mul_avg_selectiveGame vrf true A,
    NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]

end VRF

end Cslib.Crypto
