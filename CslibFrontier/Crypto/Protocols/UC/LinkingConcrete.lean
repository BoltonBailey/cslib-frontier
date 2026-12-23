/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Linking
public import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Concrete UC machine-linking query-budget algebra

This module develops concrete-security (`Game.IndistinguishableWithin` and `Game.SuccWithin`)
machine-linking algebra, exact multiplicative query-budget composition, and
closeness-through-linking transfers on top of `UC.Linking`, `UC.MachineClosenessConcrete`, and
`Game.Concrete`.

## Model and scope

All statements here live in the statistical, unbounded-local-computation interactive machine model
(`UC.Machine`, #11047), tracking two explicit resource notions:

* **External queries only (`Machine.IsExtQueryBounded`, `machineWithinQueries`)**, built on
  `ProbOracleComp.IsQueryBounded` where private random samples (including `M.init`) cost `0`.
  External query budgets compose with the exact multiplicative bound `qM * qZ` on `M.link` and
  `qA * qP` on `A.comp P`, and `max qM 1` under `Machine.liftLeft` / `Machine.liftRight`.
* **Total calls (`Machine.IsBounded`, `machineWithinCalls`)**, built on
  `OracleComp.IsQueryBounded` where private random samples and external queries each cost `1`,
  yielding the pointwise call-budget formula `qM + qZ * (qM + 1)` via `Machine.isQueryBounded_link`.

These concrete game adapters, `Machine.liftLeft`, exact external-query linking bounds, and
closeness-through-linking transfers are original library infrastructure building on `UC.Linking`,
`UC.MachineClosenessConcrete`, and `Game.Concrete`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.liftLeftProgram`,
  `Cslib.Crypto.Protocols.UC.Machine.liftLeft`: left-port lifting of programs and machines past an
  arbitrary right-port interface `R` (symmetric counterpart to `Machine.liftRight`).
* `Cslib.Crypto.Protocols.UC.Machine.IsExtQueryBounded`: per-activation external-query budget
  ignoring private random samples.
* `Cslib.Crypto.Protocols.UC.Machine.LinkMapsWithin`: resource-mapping closure of a wrapper
  machine under `Machine.link`.
* `Cslib.Crypto.Protocols.UC.machineLinkGame`: concrete two-sided `Game` adapter
  `((M κ).run (D κ)).eval`.
* `Cslib.Crypto.Protocols.UC.machineWinGame`: concrete one-sided `Game` adapter evaluating a
  winning predicate `win κ a s` on the caller output and final machine state (so `Game.SuccWithin`
  admits genuine `< 1` bounds even for unrestricted query-bounded callers).
* `Cslib.Crypto.Protocols.UC.machineWithinQueries`,
  `Cslib.Crypto.Protocols.UC.machineWithinCalls`: concrete external-query and total-call
  admissibility predicates for oracle program families.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.runFrom_liftLeft_liftLeftProgram`,
  `Cslib.Crypto.Protocols.UC.Machine.liftLeft_id`,
  `Cslib.Crypto.Protocols.UC.Machine.liftLeft_comp`,
  `Cslib.Crypto.Protocols.UC.Machine.isBounded_liftLeft`,
  `Cslib.Crypto.Protocols.UC.Machine.isBounded_liftRight_max`: algebra and tight `max t 1` call
  budgets for left- and right-port lifting.
* `Cslib.Crypto.Protocols.UC.Machine.isExtQueryBounded_runFrom`,
  `Cslib.Crypto.Protocols.UC.Machine.isExtQueryBounded_link`,
  `Cslib.Crypto.Protocols.UC.Machine.IsExtQueryBounded.comp`,
  `Cslib.Crypto.Protocols.UC.Machine.isExtQueryBounded_liftLeft`,
  `Cslib.Crypto.Protocols.UC.Machine.isExtQueryBounded_liftRight`: exact multiplicative `qM * qZ`
  external-query budget algebra for machine runs, links, composition, and port lifting.
* `Cslib.Crypto.Protocols.UC.Machine.link_comp_assoc`,
  `Cslib.Crypto.Protocols.UC.Machine.run_comp_assoc`,
  `Cslib.Crypto.Protocols.UC.Machine.run_id_comp`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_map_state`,
  `Cslib.Crypto.Protocols.UC.Machine.comp_right_eval_run_map_state`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_eq_of_isQueryBounded_zero`,
  `Cslib.Crypto.Protocols.UC.Machine.eval_run_eq_of_probQueryBounded_one`,
  `Cslib.Crypto.Protocols.UC.machineWinGame_comp`,
  `Cslib.Crypto.Protocols.UC.machineWinGame_map_state`,
  `Cslib.Crypto.Protocols.UC.machineWinGame_comp_assoc`: exact machine/game linking,
  associativity, unit, state-map transport, and `0`-query invariance laws.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_comp`,
  `Cslib.Crypto.Protocols.UC.succWithin_comp`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_comp_queries`,
  `Cslib.Crypto.Protocols.UC.succWithin_comp_queries`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_comp_calls`,
  `Cslib.Crypto.Protocols.UC.succWithin_comp_calls`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_comp_of_closeTo_handle`: concrete
  closeness-through-linking transfers at exact scaled budget `qM * qZ` (and total-call budget
  `qM + qZ * (qM + 1)`).

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: package-algebra linking and composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

namespace Machine

open OracleComp (sumHandler)

variable {ιI ιJ ιK ιE ιL ιR ιL₁ ιL₂ : Type}
  {I : ιI → Type} {J : ιJ → Type} {K : ιK → Type} {E : ιE → Type}
  {L : ιL → Type} {R : ιR → Type} {L₁ : ιL₁ → Type} {L₂ : ιL₂ → Type} {α β : Type}

/-! ### Lifting left-port programs and machines over an arbitrary right port -/

section LiftLeft

/-- Lift a program on `L` to a program on `L ⊕ₒ R`, preserving private samples. -/
@[expose] def liftLeftProgram (R : ιR → Type) (program : ProbOracleComp L α) :
    ProbOracleComp (L ⊕ₒ R) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (L ⊕ₒ R)) (Sum.inl k))
      fun q => ProbOracleComp.query (Sum.inl q))
    program

/-- Lifting a pure return leaves it unchanged. -/
@[simp] theorem liftLeftProgram_pure (R : ιR → Type) (a : α) :
    liftLeftProgram R (pure a : ProbOracleComp L α) = pure a := rfl

/-- Lifting commutes with sequencing. -/
@[simp] theorem liftLeftProgram_bind (R : ιR → Type) (program : ProbOracleComp L α)
    (next : α → ProbOracleComp L β) :
    liftLeftProgram R (program >>= next) =
      liftLeftProgram R program >>= fun a => liftLeftProgram R (next a) :=
  OracleComp.interpret_bind _ _ _

/-- Lifting commutes with postprocessing. -/
@[simp] theorem liftLeftProgram_map (R : ιR → Type) (f : α → β) (program : ProbOracleComp L α) :
    liftLeftProgram R (f <$> program) = f <$> liftLeftProgram R program :=
  OracleComp.interpret_map _ _ _

/-- A left-port query becomes a query on the left branch of `L ⊕ₒ R`. -/
@[simp] theorem liftLeftProgram_query (R : ιR → Type) (q : ιL) :
    liftLeftProgram R (ProbOracleComp.query (spec := L) q) =
      ProbOracleComp.query (spec := L ⊕ₒ R) (.inl q) :=
  OracleComp.interpret_query _ _

/-- Private samples are unchanged by left-port lifting. -/
@[simp] theorem liftLeftProgram_sample (R : ιR → Type) (program : ProbComp α) :
    liftLeftProgram R (ProbOracleComp.sample (spec := L) program) =
      ProbOracleComp.sample program := by
  simp only [liftLeftProgram, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm

/-- Lifting past `R` preserves the total-call budget of a program. -/
theorem isQueryBounded_liftLeftProgram (R : ιR → Type) {program : ProbOracleComp L α} {m : ℕ}
    (h : OracleComp.IsQueryBounded program m) :
    OracleComp.IsQueryBounded (liftLeftProgram R program) m := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  cases q <;> exact OracleComp.IsCostBounded.query _

/-- Lifting past `R` preserves the external-query budget of a program. -/
theorem isExtQueryBounded_liftLeftProgram (R : ιR → Type) {program : ProbOracleComp L α} {m : ℕ}
    (h : ProbOracleComp.IsQueryBounded program m) :
    ProbOracleComp.IsQueryBounded (liftLeftProgram R program) m := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  cases q with
  | inl k => exact OracleComp.IsCostBounded.query (Sum.inl k)
  | inr q => exact ProbOracleComp.IsQueryBounded.query (Sum.inl q)

/-- Lift a machine `M` from `L → E` to `L ⊕ₒ R → E ⊕ₒ R`, running left-port activations through
`liftLeftProgram R` and forwarding right-port queries unchanged. -/
@[expose] def liftLeft (R : ιR → Type) (M : Machine L E) : Machine (L ⊕ₒ R) (E ⊕ₒ R) where
  State := M.State
  init := M.init
  handle
    | .inl q => fun s => liftLeftProgram R ((M.handle q).run s)
    | .inr p => StateT.lift (ProbOracleComp.query (spec := L ⊕ₒ R) (Sum.inr p))

/-- Running a left-lifted program against a left-lifted machine equals lifting the run against the
inner machine. -/
theorem runFrom_liftLeft_liftLeftProgram (R : ιR → Type) (S : Machine L₂ L₁)
    (program : ProbOracleComp L₁ α) (s : S.State) :
    (liftLeft R S).runFrom (liftLeftProgram R program) s =
      liftLeftProgram R (S.runFrom program s) := by
  induction program using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | e
    · change (liftLeft R S).runFrom
          (liftLeftProgram R (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) s =
        liftLeftProgram R (S.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s)
      uc_norm [liftLeftProgram_bind, liftLeftProgram_sample, liftLeftProgram_map]
      exact bind_congr fun a => ih a s
    · change (liftLeft R S).runFrom (liftLeftProgram R (ProbOracleComp.query e >>= cont)) s =
        liftLeftProgram R (S.runFrom (ProbOracleComp.query e >>= cont) s)
      uc_norm [liftLeftProgram_bind, liftLeftProgram_query]
      exact bind_congr fun x => ih x.1 x.2

/-- Linking a left-lifted program against a left-lifted machine equals lifting the link. -/
theorem link_liftLeft_liftLeftProgram (R : ιR → Type) (S : Machine L₂ L₁)
    (program : ProbOracleComp L₁ α) :
    (liftLeft R S).link (liftLeftProgram R program) = liftLeftProgram R (S.link program) := by
  simp only [link, liftLeftProgram_bind, liftLeftProgram_sample]
  refine bind_congr fun (s : S.State) => ?_
  exact (congrArg (Prod.fst <$> ·) (runFrom_liftLeft_liftLeftProgram R S program s)).trans
    (liftLeftProgram_map R Prod.fst (S.runFrom program s)).symm

/-- Linking a right-lifted program against a right-lifted machine equals lifting the link. -/
theorem link_liftRight_liftRightProgram {ιR₁ ιR₂ : Type} {R₁ : ιR₁ → Type} {R₂ : ιR₂ → Type}
    (L : ιL → Type) (S : Machine R₂ R₁) (program : ProbOracleComp R₁ α) :
    (liftRight L S).link (liftRightProgram L program) = liftRightProgram L (S.link program) := by
  simp only [link, liftRightProgram_bind, liftRightProgram_sample]
  refine bind_congr fun (s : S.State) => ?_
  exact (congrArg (Prod.fst <$> ·) (runFrom_liftRight_liftRightProgram L S program s)).trans
    (liftRightProgram_map L Prod.fst (S.runFrom program s)).symm

/-- Left-lifting the forwarding machine yields the forwarding machine on the combined interface. -/
@[simp] theorem liftLeft_id {L : ιL → Type} (R : ιR → Type) :
    liftLeft R (Machine.id L) = Machine.id (L ⊕ₒ R) := by
  simp only [liftLeft, Machine.id]
  congr 1 with q s : 2
  rcases q with q | _
  · change liftLeftProgram R ((fun a => (a, s)) <$> ProbOracleComp.query q) = _
    rw [liftLeftProgram_map, liftLeftProgram_query]
    rfl
  · rfl

/-- Left-lifting a composition is composing the left-lifted machines. -/
theorem liftLeft_comp (R : ιR → Type) (A : Machine L₁ E) (S : Machine L₂ L₁) :
    liftLeft R (A.comp S) = (liftLeft R A).comp (liftLeft R S) := by
  simp only [liftLeft, Machine.comp]
  congr 1 with q ⟨sA, sS⟩ : 2
  rcases q with e | p
  · change liftLeftProgram R (Equiv.prodAssoc _ _ _ <$> S.runFrom ((A.handle e).run sA) sS) =
      Equiv.prodAssoc _ _ _ <$> (liftLeft R S).runFrom
        (liftLeftProgram R ((A.handle e).run sA)) sS
    rw [runFrom_liftLeft_liftLeftProgram, liftLeftProgram_map]
    rfl
  · change StateT.run (StateT.lift (ProbOracleComp.query (spec := L₂ ⊕ₒ R) (Sum.inr p))) (sA, sS) =
      Equiv.prodAssoc _ _ _ <$> (liftLeft R S).runFrom
        (StateT.run (StateT.lift (ProbOracleComp.query (spec := L₁ ⊕ₒ R) (Sum.inr p))) sA) sS
    rw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp]
    uc_norm

/-- Left-lifting a machine with per-activation total-call budget `t` yields tight budget
`max t 1` (forwarded right-port queries make one call, so `t ≥ 1` incurs zero overhead). -/
theorem isBounded_liftLeft (R : ιR → Type) {M : Machine L E} {t : ℕ} (h : M.IsBounded t) :
    (liftLeft R M).IsBounded (max t 1) := by
  refine ⟨h.1.mono (le_max_left t 1), fun q s => ?_⟩
  cases q with
  | inl q => exact (isQueryBounded_liftLeftProgram R (h.2 q s)).mono (le_max_left t 1)
  | inr p =>
    change OracleComp.IsQueryBounded ((fun a => (a, s)) <$> ProbOracleComp.query _) _
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (le_max_right t 1))

/-- Tight `max t 1` total-call budget for `Machine.liftRight` (strictly tighter than `t + 1` for
all `t ≥ 1`). -/
theorem isBounded_liftRight_max (L : ιL → Type) {M : Machine R E} {t : ℕ} (h : M.IsBounded t) :
    (liftRight L M).IsBounded (max t 1) := by
  refine ⟨h.1.mono (le_max_left t 1), fun q s => ?_⟩
  cases q with
  | inl p =>
    change OracleComp.IsQueryBounded ((fun a => (a, s)) <$> ProbOracleComp.query _) _
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (le_max_right t 1))
  | inr q => exact (isQueryBounded_liftRightProgram L (h.2 q s)).mono (le_max_left t 1)

end LiftLeft

/-! ### Exact external-query budget algebra (`IsExtQueryBounded`) -/

/-- Every activation of `M`, from every state, makes at most `qM` external queries to `I` on every
execution path. Private random samples (including `M.init`) are not counted. -/
@[expose] def IsExtQueryBounded (M : Machine I E) (qM : ℕ) : Prop :=
  ∀ q s, ProbOracleComp.IsQueryBounded ((M.handle q).run s) qM

/-- Enlarging an external-query budget preserves `IsExtQueryBounded`. -/
theorem IsExtQueryBounded.mono {M : Machine I E} {qM qM' : ℕ} (h : M.IsExtQueryBounded qM)
    (hle : qM ≤ qM') : M.IsExtQueryBounded qM' :=
  fun q s => (h q s).mono hle

/-- Every total-call budget `Machine.IsBounded` implies the same external-query budget. -/
theorem IsBounded.isExtQueryBounded {M : Machine I E} {t : ℕ} (h : M.IsBounded t) :
    M.IsExtQueryBounded t :=
  fun q s => (h.2 q s).of_le fun c => by cases c <;> simp

/-- The forwarding machine makes one external query per activation. -/
theorem isExtQueryBounded_id (E : ιE → Type) : (Machine.id E).IsExtQueryBounded 1 :=
  (isBounded_id E).isExtQueryBounded

/-- Running a `qZ`-query program against a `qM`-query machine makes at most `qM * qZ` external
queries (exact multiplicative scaling, with zero private-coin overhead). -/
theorem isExtQueryBounded_runFrom {M : Machine I J} {qM qZ : ℕ} (hM : M.IsExtQueryBounded qM)
    {program : ProbOracleComp J α} (hprog : ProbOracleComp.IsQueryBounded program qZ)
    (s : M.State) :
    ProbOracleComp.IsQueryBounded (M.runFrom program s) (qM * qZ) := by
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ => qM) program (qM * qZ) := by
    rw [Nat.mul_comm]
    exact hprog.mul_of_le fun q => by cases q <;> simp
  exact ProbOracleComp.IsCostBounded.run_interpret hM hcost s

/-- Linking a `qZ`-query program against a `qM`-query machine makes at most `qM * qZ` external
queries (exact multiplicative scaling: `M.init` draws only private coins and makes `0` external
queries). -/
theorem isExtQueryBounded_link {M : Machine I J} {qM qZ : ℕ} (hM : M.IsExtQueryBounded qM)
    {program : ProbOracleComp J α} (hprog : ProbOracleComp.IsQueryBounded program qZ) :
    ProbOracleComp.IsQueryBounded (M.link program) (qM * qZ) := by
  rw [link]
  have h := (ProbOracleComp.IsQueryBounded.sample (spec := I) M.init).bind fun s =>
    (OracleComp.isCostBounded_map_iff Prod.fst _ _).mpr (isExtQueryBounded_runFrom hM hprog s)
  simpa only [Nat.zero_add] using h

/-- Composing a `qA`-query machine on top of a `qP`-query machine yields exact per-activation
external-query budget `qA * qP`. -/
theorem IsExtQueryBounded.comp {A : Machine J E} {P : Machine I J} {qA qP : ℕ}
    (hA : A.IsExtQueryBounded qA) (hP : P.IsExtQueryBounded qP) :
    (A.comp P).IsExtQueryBounded (qA * qP) := by
  intro q s
  rw [Nat.mul_comm]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (isExtQueryBounded_runFrom hP (hA q s.1) s.2)

/-- Left-lifting a `qM`-query machine preserves external-query budget `max qM 1`. -/
theorem isExtQueryBounded_liftLeft (R : ιR → Type) {M : Machine L E} {qM : ℕ}
    (h : M.IsExtQueryBounded qM) : (liftLeft R M).IsExtQueryBounded (max qM 1) := by
  intro q s
  cases q with
  | inl q => exact (isExtQueryBounded_liftLeftProgram R (h q s)).mono (le_max_left qM 1)
  | inr p =>
    change ProbOracleComp.IsQueryBounded ((fun a => (a, s)) <$> ProbOracleComp.query _) _
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (le_max_right qM 1))

/-- Right-lifting a `qM`-query machine preserves external-query budget `max qM 1`. -/
theorem isExtQueryBounded_liftRight (L : ιL → Type) {M : Machine R E} {qM : ℕ}
    (h : M.IsExtQueryBounded qM) : (liftRight L M).IsExtQueryBounded (max qM 1) := by
  intro q s
  cases q with
  | inl p =>
    change ProbOracleComp.IsQueryBounded ((fun a => (a, s)) <$> ProbOracleComp.query _) _
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.IsQueryBounded.query _).mono (le_max_right qM 1))
  | inr q =>
    refine ((h q s).interpret fun k => ?_).mono (le_max_left qM 1)
    cases k with
    | inl _ => exact OracleComp.IsCostBounded.query _
    | inr _ => exact OracleComp.IsCostBounded.query _

/-! ### Additional linking, state-map, and zero-query evaluation laws -/

/-- Linking is associative on threefold machine compositions. -/
theorem link_comp_assoc (A : Machine K E) (B : Machine J K) (P : Machine I J)
    (program : ProbOracleComp E α) :
    ((A.comp B).comp P).link program = (A.comp (B.comp P)).link program := by
  rw [link_comp, link_comp, link_comp, link_comp]

/-- Running a program against a threefold closed composition is associative. -/
theorem run_comp_assoc (A : Machine K E) (B : Machine J K) (P : Machine OracleSpec.empty J)
    (program : ProbOracleComp E α) :
    ((A.comp B).comp P).run program = (A.comp (B.comp P)).run program :=
  congrArg closeProgram (link_comp_assoc A B P program)

/-- Composing a closed machine on the outside with the forwarding machine leaves runs unchanged. -/
theorem run_id_comp (P : Machine OracleSpec.empty E) (program : ProbOracleComp E α) :
    ((Machine.id E).comp P).run program = P.run program := by
  rw [run_comp, link_id]

/-- A state representation `f` that pushes forward `M₂.init.eval` to `M₁.init.eval` and commutes
with every activation yields identical evaluated output distributions on every program. -/
theorem eval_run_map_state (M₁ M₂ : Machine OracleSpec.empty E) (f : M₂.State → M₁.State)
    (hinit : M₁.init.eval = M₂.init.eval.map f)
    (hstep : ∀ q s, (M₁.handle q).run (f s) = Prod.map _root_.id f <$> (M₂.handle q).run s)
    (program : ProbOracleComp E α) :
    (M₁.run program).eval = (M₂.run program).eval := by
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine congrArg (M₂.init.eval.bind) (funext fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [runFrom_map_state M₁ M₂ f hstep, closeEval_map, PMF.map_comp]
  rfl

/-- State-map equivalence on the outer machine `A₁, A₂` transports across right composition with
any shared inner machine `P`. -/
theorem comp_right_eval_run_map_state (A₁ A₂ : Machine J E) (P : Machine OracleSpec.empty J)
    (f : A₂.State → A₁.State)
    (hinit : A₁.init.eval = A₂.init.eval.map f)
    (hstep : ∀ q s, (A₁.handle q).run (f s) = Prod.map _root_.id f <$> (A₂.handle q).run s)
    (program : ProbOracleComp E α) :
    ((A₁.comp P).run program).eval = ((A₂.comp P).run program).eval := by
  refine eval_run_map_state (A₁.comp P) (A₂.comp P) (Prod.map f _root_.id) ?_ ?_ program
  · change (P.init >>= fun sP => A₁.init >>= fun sA => pure (sA, sP)).eval =
      PMF.map (Prod.map f _root_.id)
        (P.init >>= fun sP => A₂.init >>= fun sA => pure (sA, sP)).eval
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, hinit, PMF.map_bind, PMF.bind_map,
      PMF.pure_map]
    rfl
  · intro q ⟨sA, sP⟩
    change Equiv.prodAssoc _ _ _ <$> P.runFrom ((A₁.handle q).run (f sA)) sP =
      Prod.map _root_.id (Prod.map f _root_.id) <$>
        (Equiv.prodAssoc _ _ _ <$> P.runFrom ((A₂.handle q).run sA) sP)
    rw [hstep q sA, runFrom_map, Functor.map_map, Functor.map_map]
    rfl

/-- Any program making `0` external queries produces the exact same output distribution against any
two closed machines sharing the same exported interface. -/
theorem eval_run_eq_of_isQueryBounded_zero (M₁ M₂ : Machine OracleSpec.empty E)
    {program : ProbOracleComp E α} (h : ProbOracleComp.IsQueryBounded program 0) :
    (M₁.run program).eval = (M₂.run program).eval := by
  obtain ⟨s₁₀, _⟩ := PMF.support_nonempty M₁.init.eval
  obtain ⟨s₂₀, _⟩ := PMF.support_nonempty M₂.init.eval
  have hrun (s₁ : M₁.State) (s₂ : M₂.State) :=
    ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero
      (fun q st => closeEval ((M₁.handle q).run st))
      (fun q st => closeEval ((M₂.handle q).run st)) h s₁ s₂
  rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
  simp only [fun s₁ => hrun s₁ s₂₀, fun s₂ => (hrun s₁₀ s₂).symm.trans (hrun s₁₀ s₂₀),
    PMF.bind_const]

/-- Two pure-init closed machines whose single-query marginals agree induce identical distributions
on every `1`-external-query program (`ProbOracleComp.IsQueryBounded · 1`, allowing arbitrary
private coins). -/
theorem eval_run_eq_of_probQueryBounded_one (M₁ M₂ : Machine OracleSpec.empty E)
    (s₁₀ : M₁.State) (s₂₀ : M₂.State)
    (hi₁ : M₁.init = pure s₁₀) (hi₂ : M₂.init = pure s₂₀)
    (h1 : ∀ q,
      (closeEval ((M₁.handle q).run s₁₀)).map Prod.fst =
        (closeEval ((M₂.handle q).run s₂₀)).map Prod.fst)
    {prog : ProbOracleComp E α} (hp : ProbOracleComp.IsQueryBounded prog 1) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  have hrun : ∀ {n : ℕ} {p : ProbOracleComp E α},
      ProbOracleComp.IsQueryBounded p n → n ≤ 1 →
      (closeEval (M₁.runFrom p s₁₀)).map Prod.fst =
        (closeEval (M₂.runFrom p s₂₀)).map Prod.fst := by
    intro n p hn hle
    induction hn with
    | pure a m => simp
    | liftBind q cont m hcont ih =>
      rcases q with k | qE
      · simp only [Sum.elim_inl, Nat.add_zero] at hle
        uc_norm! [runFrom_query_inl]
        exact congrArg (PMF.bind _) (funext fun a => ih a hle)
      · simp only [Sum.elim_inr] at hle
        obtain rfl : m = 0 := by omega
        uc_norm
        have hf : ∀ (M : Machine OracleSpec.empty E) (s₀ : M.State),
            ((closeEval ((M.handle qE).run s₀)).bind fun y =>
              (closeEval (M.runFrom (cont y.1) y.2)).map Prod.fst) =
            ((closeEval ((M.handle qE).run s₀)).map Prod.fst).bind fun r =>
              (closeEval (M₁.runFrom (cont r) s₁₀)).map Prod.fst := fun M s₀ => by
          rw [PMF.bind_map]
          congr 1 with y : 1
          rw [Function.comp_apply, closeEval_runFrom, closeEval_runFrom]
          exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ (hcont y.1) y.2 s₁₀
        rw [hf M₁ s₁₀, hf M₂ s₂₀, h1 qE]
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval, hi₁, hi₂]
  simpa only [ProbComp.eval_pure, PMF.pure_bind] using hrun hp le_rfl

end Machine

/-! ### Concrete linked-machine games and resource predicates -/

variable {ιJ ιK ιE ιL ιR : Type}
  {J : ιJ → Type} {K : ιK → Type} {E : ιE → Type} {L : ιL → Type} {R : ιR → Type} {α : Type}

/-- Concrete distinguishing game obtained by running a Boolean oracle program family `D` against a
closed interactive machine family `M`. Definitionally compatible with
`Machine.indistinguishableWithin_run`. -/
@[expose] noncomputable def machineLinkGame (M : ℕ → Machine OracleSpec.empty E)
    (D : ℕ → ProbOracleComp E Bool) (κ : ℕ) : Game :=
  ((M κ).run (D κ)).eval

/-- Concrete one-sided winning game obtained by running an oracle program family `D` against a
closed interactive machine family `M` and applying a winning predicate `win κ a s` to the output
`a` and final machine state `s`. -/
@[expose] noncomputable def machineWinGame (M : ℕ → Machine OracleSpec.empty E)
    (win : ∀ κ, α → (M κ).State → Bool) (D : ℕ → ProbOracleComp E α) (κ : ℕ) : Game :=
  (M κ).init.eval.bind fun s =>
    (Machine.closeEval ((M κ).runFrom (D κ) s)).map fun x => win κ x.1 x.2

/-- Concrete external-query budget predicate on oracle program families: at security parameter `κ`,
`D κ` makes at most `qZ` external queries on every path (private random samples cost `0`). -/
@[expose] def machineWithinQueries (κ qZ : ℕ) (D : ℕ → ProbOracleComp E α) : Prop :=
  ProbOracleComp.IsQueryBounded (D κ) qZ

/-- Concrete total-call budget predicate on oracle program families: at security parameter `κ`,
`D κ` makes at most `qZ` calls in total (counting both external queries and private random
samples) on every path. -/
@[expose] def machineWithinCalls (κ qZ : ℕ) (D : ℕ → ProbOracleComp E α) : Prop :=
  OracleComp.IsQueryBounded (D κ) qZ

/-- Every total-call bound implies the same external-query bound. -/
theorem machineWithinCalls_imp_queries {κ qZ : ℕ} {D : ℕ → ProbOracleComp E α}
    (h : machineWithinCalls κ qZ D) : machineWithinQueries κ qZ D :=
  h.of_le fun q => by cases q <;> simp

/-- Composing a wrapper `A` onto a closed machine `P` preserves one-sided winning predicates that
depend on the caller's output and `P`'s final state by absorbing `A` into the caller via
`A.link`. -/
theorem machineWinGame_comp (A : ℕ → Machine J E) (P : ℕ → Machine OracleSpec.empty J)
    (win : ∀ κ, α → (P κ).State → Bool) (D : ℕ → ProbOracleComp E α) (κ : ℕ) :
    machineWinGame (fun κ => (A κ).comp (P κ)) (fun κ a s => win κ a s.2) D κ =
      machineWinGame P win (fun κ' => (A κ').link (D κ')) κ := by
  simp only [machineWinGame]
  change ((P κ).init >>= fun sP => (A κ).init >>= fun sA => pure (sA, sP)).eval.bind
      (fun s => (Machine.closeEval (((A κ).comp (P κ)).runFrom (D κ) s)).map
        fun x => win κ x.1 x.2.2) =
    (P κ).init.eval.bind fun sP =>
      (Machine.closeEval ((P κ).runFrom ((A κ).link (D κ)) sP)).map fun x => win κ x.1 x.2
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (P κ).init.eval.bind (funext fun sP => ?_)
  rw [Machine.link, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
    Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
  refine congrArg (A κ).init.eval.bind (funext fun sA => ?_)
  uc_norm [Machine.runFrom_comp]

/-- State-map equivalence transports `machineWinGame` by pulling back the winning predicate along
`f`. -/
theorem machineWinGame_map_state (M₁ M₂ : ℕ → Machine OracleSpec.empty E)
    (f : ∀ κ, (M₂ κ).State → (M₁ κ).State)
    (hinit : ∀ κ, (M₁ κ).init.eval = (M₂ κ).init.eval.map (f κ))
    (hstep : ∀ κ q s, ((M₁ κ).handle q).run (f κ s) =
      Prod.map _root_.id (f κ) <$> ((M₂ κ).handle q).run s)
    (win : ∀ κ, α → (M₁ κ).State → Bool) (D : ℕ → ProbOracleComp E α) (κ : ℕ) :
    machineWinGame M₁ win D κ = machineWinGame M₂ (fun κ a s => win κ a (f κ s)) D κ := by
  simp only [machineWinGame, hinit κ, PMF.bind_map]
  refine congrArg (M₂ κ).init.eval.bind (funext fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [Machine.runFrom_map_state (M₁ κ) (M₂ κ) (f κ) (hstep κ), Machine.closeEval_map, PMF.map_comp]
  rfl

/-- Threefold associativity of machine composition for `machineWinGame` with inner-state winning
predicates. -/
theorem machineWinGame_comp_assoc (A : ℕ → Machine K E) (B : ℕ → Machine J K)
    (P : ℕ → Machine OracleSpec.empty J) (win : ∀ κ, α → (P κ).State → Bool)
    (D : ℕ → ProbOracleComp E α) (κ : ℕ) :
    machineWinGame (fun κ => ((A κ).comp (B κ)).comp (P κ)) (fun κ a s => win κ a s.2) D κ =
      machineWinGame (fun κ => (A κ).comp ((B κ).comp (P κ)))
        (fun κ a ⟨_, _, sP⟩ => win κ a sP) D κ := by
  have hL := machineWinGame_comp (fun κ => (A κ).comp (B κ)) P win D κ
  have hR1 : machineWinGame (fun κ => (A κ).comp ((B κ).comp (P κ)))
      (fun κ a ⟨_, _, sP⟩ => win κ a sP) D κ =
      machineWinGame (fun κ => (B κ).comp (P κ)) (fun κ a s => win κ a s.2)
        (fun κ' => (A κ').link (D κ')) κ :=
    machineWinGame_comp A (fun κ => (B κ).comp (P κ)) (fun κ a s => win κ a s.2) D κ
  have hR2 := machineWinGame_comp B P win (fun κ' => (A κ').link (D κ')) κ
  rw [hL, hR1, hR2]
  simp only [Machine.link_comp]

/-! ### Concrete closeness-through-linking transfers -/

section ClosenessTransfer

/-- Wrapper family `A` maps `TargetWithin κ r` callers into `SourceWithin κ (mapRes κ r)`
callers when absorbed via `Machine.link`. -/
@[expose] def Machine.LinkMapsWithin {SourceResource TargetResource : Type*}
    (A : ℕ → Machine J E)
    (TargetWithin : ℕ → TargetResource → (ℕ → ProbOracleComp E α) → Prop)
    (SourceWithin : ℕ → SourceResource → (ℕ → ProbOracleComp J α) → Prop)
    (mapRes : ℕ → TargetResource → SourceResource) : Prop :=
  ∀ κ r D, TargetWithin κ r D →
    SourceWithin κ (mapRes κ r) (fun κ' => (A κ').link (D κ'))

/-- The forwarding machine preserves any resource predicate with the identity map. -/
theorem Machine.LinkMapsWithin.id {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbOracleComp E α) → Prop) :
    Machine.LinkMapsWithin (fun _ => Machine.id E) Within Within (fun _ r => r) := by
  intro κ r D hD
  simpa only [Machine.link_id] using hD

/-- Resource-mapping closure composes along machine composition (`Machine.link_comp`). -/
theorem Machine.LinkMapsWithin.comp {R₁ R₂ R₃ : Type*}
    {A : ℕ → Machine K E} {B : ℕ → Machine J K}
    {W₃ : ℕ → R₃ → (ℕ → ProbOracleComp E α) → Prop}
    {W₂ : ℕ → R₂ → (ℕ → ProbOracleComp K α) → Prop}
    {W₁ : ℕ → R₁ → (ℕ → ProbOracleComp J α) → Prop}
    {mapA : ℕ → R₃ → R₂} {mapB : ℕ → R₂ → R₁}
    (hA : Machine.LinkMapsWithin A W₃ W₂ mapA)
    (hB : Machine.LinkMapsWithin B W₂ W₁ mapB) :
    Machine.LinkMapsWithin (fun κ => (A κ).comp (B κ)) W₃ W₁ (fun κ r => mapB κ (mapA κ r)) := by
  intro κ r D hD
  simpa only [Machine.link_comp] using hB κ (mapA κ r) _ (hA κ r D hD)

/-- Any wrapper family with per-activation external-query budget `qM κ` maps
`machineWithinQueries` with exact multiplicative scaling `qM κ * qZ`. -/
theorem Machine.LinkMapsWithin.queries {A : ℕ → Machine J E} {qM : ℕ → ℕ}
    (hA : ∀ κ, (A κ).IsExtQueryBounded (qM κ)) :
    Machine.LinkMapsWithin (α := α) A machineWithinQueries machineWithinQueries
      (fun κ qZ => qM κ * qZ) :=
  fun κ _ _ hD => Machine.isExtQueryBounded_link (hA κ) hD

/-- Any wrapper family with per-activation total-call budget `qM κ` maps `machineWithinCalls`
with pointwise scaling `qM κ + qZ * (qM κ + 1)`. -/
theorem Machine.LinkMapsWithin.calls {A : ℕ → Machine J E} {qM : ℕ → ℕ}
    (hA : ∀ κ, (A κ).IsBounded (qM κ)) :
    Machine.LinkMapsWithin (α := α) A machineWithinCalls machineWithinCalls
      (fun κ qZ => qM κ + qZ * (qM κ + 1)) :=
  fun κ _ _ hD => Machine.isQueryBounded_link (hA κ) hD

/-- **General concrete closeness-through-linking transfer.** If closed machine families `P₁, P₂`
are `(SourceWithin, ε)`-indistinguishable and wrapper `A` satisfies
`Machine.LinkMapsWithin A TargetWithin SourceWithin mapRes`, then `A.comp P₁` and `A.comp P₂` are
`(TargetWithin, fun κ r => ε κ (mapRes κ r))`-indistinguishable. -/
theorem indistinguishableWithin_comp {SourceResource TargetResource : Type*}
    (A : ℕ → Machine J E) {P₁ P₂ : ℕ → Machine OracleSpec.empty J}
    {SourceWithin : ℕ → SourceResource → (ℕ → ProbOracleComp J Bool) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → ProbOracleComp E Bool) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (h : Game.IndistinguishableWithin (machineLinkGame P₁) (machineLinkGame P₂) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hlink : Machine.LinkMapsWithin A TargetWithin SourceWithin mapRes) :
    Game.IndistinguishableWithin
      (machineLinkGame (fun κ => (A κ).comp (P₁ κ)))
      (machineLinkGame (fun κ => (A κ).comp (P₂ κ)))
      TargetWithin (fun κ r => ε κ (mapRes κ r)) := by
  simpa only [one_mul, add_zero] using
    h.of_reduction (fun D κ => (A κ).link (D κ)) mapRes (fun _ _ => 1) (fun _ _ => 0)
      (fun κ r D hD => hlink κ r D hD)
      fun κ _ D _ => by simp only [machineLinkGame, Machine.run_comp, one_mul, add_zero, le_refl]

/-- **General concrete one-sided `SuccWithin` transfer through machine linking** for inner-state
winning predicates `win`. -/
theorem succWithin_comp {SourceResource TargetResource : Type*}
    (A : ℕ → Machine J E) {P : ℕ → Machine OracleSpec.empty J}
    (win : ∀ κ, α → (P κ).State → Bool)
    {SourceWithin : ℕ → SourceResource → (ℕ → ProbOracleComp J α) → Prop}
    {TargetWithin : ℕ → TargetResource → (ℕ → ProbOracleComp E α) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (h : Game.SuccWithin (machineWinGame P win) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hlink : Machine.LinkMapsWithin A TargetWithin SourceWithin mapRes) :
    Game.SuccWithin (machineWinGame (fun κ => (A κ).comp (P κ)) (fun κ a s => win κ a s.2))
      TargetWithin (fun κ r => ε κ (mapRes κ r)) := by
  simpa only [one_mul, add_zero] using
    h.of_reduction (fun D κ => (A κ).link (D κ)) mapRes (fun _ _ => 1) (fun _ _ => 0)
      (fun κ r D hD => hlink κ r D hD)
      fun κ _ D _ => by simp only [machineWinGame_comp, one_mul, add_zero, le_refl]

/-- **Exact `qM * qZ` external-query closeness transfer through linking.** Composing any wrapper
family `A` with per-activation external-query budget `qM κ` preserves concrete indistinguishability
with exact scaled query budget `qM κ * qZ`. -/
theorem indistinguishableWithin_comp_queries (A : ℕ → Machine J E)
    {P₁ P₂ : ℕ → Machine OracleSpec.empty J} {qM : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hA : ∀ κ, (A κ).IsExtQueryBounded (qM κ))
    (h : Game.IndistinguishableWithin (machineLinkGame P₁) (machineLinkGame P₂)
      machineWithinQueries ε) :
    Game.IndistinguishableWithin
      (machineLinkGame (fun κ => (A κ).comp (P₁ κ)))
      (machineLinkGame (fun κ => (A κ).comp (P₂ κ)))
      machineWithinQueries (fun κ qZ => ε κ (qM κ * qZ)) :=
  indistinguishableWithin_comp A h (fun κ qZ => qM κ * qZ) (Machine.LinkMapsWithin.queries hA)

/-- **Exact `qM * qZ` external-query `SuccWithin` transfer through linking.** -/
theorem succWithin_comp_queries (A : ℕ → Machine J E) {P : ℕ → Machine OracleSpec.empty J}
    (win : ∀ κ, α → (P κ).State → Bool) {qM : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hA : ∀ κ, (A κ).IsExtQueryBounded (qM κ))
    (h : Game.SuccWithin (machineWinGame P win) machineWithinQueries ε) :
    Game.SuccWithin (machineWinGame (fun κ => (A κ).comp (P κ)) (fun κ a s => win κ a s.2))
      machineWithinQueries (fun κ qZ => ε κ (qM κ * qZ)) :=
  succWithin_comp A win h (fun κ qZ => qM κ * qZ) (Machine.LinkMapsWithin.queries hA)

/-- **Total-call (`machineWithinCalls`) closeness transfer through linking** at exact pointwise
call budget `qM κ + qZ * (qM κ + 1)` (`Machine.isQueryBounded_link`). -/
theorem indistinguishableWithin_comp_calls (A : ℕ → Machine J E)
    {P₁ P₂ : ℕ → Machine OracleSpec.empty J} {qM : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hA : ∀ κ, (A κ).IsBounded (qM κ))
    (h : Game.IndistinguishableWithin (machineLinkGame P₁) (machineLinkGame P₂)
      machineWithinCalls ε) :
    Game.IndistinguishableWithin
      (machineLinkGame (fun κ => (A κ).comp (P₁ κ)))
      (machineLinkGame (fun κ => (A κ).comp (P₂ κ)))
      machineWithinCalls (fun κ qZ => ε κ (qM κ + qZ * (qM κ + 1))) :=
  indistinguishableWithin_comp A h (fun κ qZ => qM κ + qZ * (qM κ + 1))
    (Machine.LinkMapsWithin.calls hA)

/-- **Total-call (`machineWithinCalls`) `SuccWithin` transfer through linking.** -/
theorem succWithin_comp_calls (A : ℕ → Machine J E) {P : ℕ → Machine OracleSpec.empty J}
    (win : ∀ κ, α → (P κ).State → Bool) {qM : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hA : ∀ κ, (A κ).IsBounded (qM κ))
    (h : Game.SuccWithin (machineWinGame P win) machineWithinCalls ε) :
    Game.SuccWithin (machineWinGame (fun κ => (A κ).comp (P κ)) (fun κ a s => win κ a s.2))
      machineWithinCalls (fun κ qZ => ε κ (qM κ + qZ * (qM κ + 1))) :=
  succWithin_comp A win h (fun κ qZ => qM κ + qZ * (qM κ + 1))
    (Machine.LinkMapsWithin.calls hA)

/-- **Per-activation statistical replacement composed through a query-bounded wrapper.** Combining
`Machine.indistinguishableWithin_run` with `indistinguishableWithin_comp_queries` gives error
`δ κ + (qM κ * qZ) * ε κ` for `A.comp P₁` vs `A.comp P₂`. -/
theorem indistinguishableWithin_comp_of_closeTo_handle (A : ℕ → Machine J E)
    (P₁ P₂ : ℕ → Machine OracleSpec.empty J) (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State)
    {qM : ℕ → ℕ} {δ ε : ℕ → ℝ≥0}
    (hA : ∀ κ, (A κ).IsExtQueryBounded (qM κ))
    (hinit : ∀ κ, CloseTo ((P₁ κ).init.eval.map (rep κ)) (P₂ κ).init.eval (δ κ))
    (hstep : ∀ κ q s, CloseTo
      ((Machine.closeEval (((P₁ κ).handle q).run s)).map (Prod.map _root_.id (rep κ)))
      (Machine.closeEval (((P₂ κ).handle q).run (rep κ s))) (ε κ)) :
    Game.IndistinguishableWithin
      (machineLinkGame (fun κ => (A κ).comp (P₁ κ)))
      (machineLinkGame (fun κ => (A κ).comp (P₂ κ)))
      machineWithinQueries (fun κ qZ => δ κ + (qM κ * qZ : ℕ) * ε κ) :=
  indistinguishableWithin_comp_queries A hA
    (Machine.indistinguishableWithin_run P₁ P₂ rep hinit hstep)

end ClosenessTransfer

end Cslib.Crypto.Protocols.UC
