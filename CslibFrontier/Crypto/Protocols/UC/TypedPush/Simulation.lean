/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Vector.Perm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Tactic.SuppCases

/-!
# Stuttering Simulation and Node Reindexing for `UC.TypedPush`

This module generalizes the 1-step state re-encoding relation `StateSim`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/Link.lean`) to stuttering burst simulations and
node-index equivalences over `TypedSystem`:

1. **Stuttering Burst Simulation (`BurstSim`)**: couples single steps of `S₁` against bounded
   `1..k`-step stuttering bursts of `S₂` via coupled transitions (`BurstSim.step_of_eq`), yielding
   fuel-scaled output lower bounds (`eval_runFrom_burst_le`, `eval_run_burst_le`), reverse upper
   bounds (`eval_runFrom_burst_upper_le`), and exact `Option Bool` output-distribution equality for
   factor-`1` simulations (`eval_run_burst_eq_of_one`).
2. **Node Reindexing (`reindexSystem`)**: transports `Wiring` and `TypedSystem` across any node
   equivalence `e : Node₁ ≃ Node₂` (`reindexDest`, `reindexWiring`, `reindexSystem`), proving
   exact distribution invariance (`eval_run_reindexSystem`, `eval_exec_reindexSystem`), together
   with signature-congruence transport helpers.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.SysCfg`: combined scheduler and system state.
* `Cslib.Crypto.Protocols.UC.TypedPush.BurstStepMatch`, `BurstSim`: stuttering `1..k`-step
  simulation relation and step-coupling predicate.
* `Cslib.Crypto.Protocols.UC.TypedPush.piTypedEval`: joint `PMF` of independent `FinEnum`-indexed
  `ProbComp` computations pulled back along `FinEnum.equiv`.
* `Cslib.Crypto.Protocols.UC.TypedPush.reindexDest`, `reindexWiring`, `reindexSystem`: transport
  of wires and systems across `e : Node₁ ≃ Node₂`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.BurstSim.step_of_eq`, `eval_runFrom_burst_le`,
  `eval_runFrom_burst_upper_le`, `eval_run_burst_le`, `eval_run_burst_eq_of_one`: stuttering-burst
  probability bounds and factor-`1` equivalence.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_reindexSystem`, `eval_exec_reindexSystem`: exact
  distribution invariance under node reindexing.

## Interface lemmas

Transport and signature-congruence helpers for reindexed `Wiring` and `TypedSystem`:
`reindexDest_toEnv_heq`, `reindexDest_toNode_heq`, `run_congr_sig`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability
open scoped ENNReal

/-! ### Stuttering burst simulation -/

section StutteringSimulation

/-- Combined scheduler and component configuration of a `TypedSystem`. -/
abbrev SysCfg {Node : Type} {envSig : PortSig} {nodeSig : Node → PortSig}
    (S : TypedSystem envSig nodeSig) : Type :=
  SchedulerState envSig nodeSig × SystemState S

variable {Node₁ Node₂ : Type} [DecidableEq Node₁] [DecidableEq Node₂]
  {eSig₁ : PortSig} {nSig₁ : Node₁ → PortSig} {eSig₂ : PortSig} {nSig₂ : Node₂ → PortSig}

/-- Single-step stuttering-burst coupling obligation matching one undecided step of `S₁` against
a `1..k`-step burst of `S₂` starting from `(x₁, x₂)` with respect to `Rel`. -/
@[expose, reducible] def BurstStepMatch {S₁ : TypedSystem eSig₁ nSig₁}
    {S₂ : TypedSystem eSig₂ nSig₂} (k : ℕ) (Rel : SysCfg S₁ → SysCfg S₂ → Prop)
    (x₁ : SysCfg S₁) (x₂ : SysCfg S₂) : Prop :=
  ∃ μ : PMF (SysCfg S₁ × SysCfg S₂),
    (∀ y ∈ μ.support, Rel y.1 y.2) ∧
    μ.map Prod.fst = (step S₁ x₁.1 x₁.2).eval ∧
    (∀ m ≥ k, ∀ b,
      ((μ.map Prod.snd).bind fun y₂ =>
        ((runFrom S₂ (m - k) y₂.1 y₂.2).eval.map (·.1.output))) (some b) ≤
        ((runFrom S₂ m x₂.1 x₂.2).eval.map (·.1.output)) (some b)) ∧
    (∀ m ≥ 1, ∀ b,
      ((runFrom S₂ m x₂.1 x₂.2).eval.map (·.1.output)) (some b) ≤
        ((μ.map Prod.snd).bind fun y₂ =>
          ((runFrom S₂ (m - 1) y₂.1 y₂.2).eval.map (·.1.output))) (some b))

/-- Stuttering step-burst simulation from `S₁` to `S₂` with maximum burst factor `k`: each
undecided step of `S₁` is matched by a coupling `μ` supported on `Rel` whose `S₂`-marginal advances
`S₂` by at least `1` and at most `k` steps with respect to decided output probabilities. -/
structure BurstSim (S₁ : TypedSystem eSig₁ nSig₁) (S₂ : TypedSystem eSig₂ nSig₂) (k : ℕ) :
    Type where
  /-- Simulation relation on paired configurations. -/
  Rel : SysCfg S₁ → SysCfg S₂ → Prop
  /-- Related configurations agree on their scheduler output bit. -/
  output_eq : ∀ {x₁ x₂}, Rel x₁ x₂ → x₁.1.output = x₂.1.output
  /-- Coupled single step of `S₁` matched by a `1..k`-step burst of `S₂`. -/
  step_match : ∀ {x₁ x₂}, Rel x₁ x₂ → x₁.1.output = none → BurstStepMatch k Rel x₁ x₂

variable {S₁ : TypedSystem eSig₁ nSig₁} {S₂ : TypedSystem eSig₂ nSig₂}

/-- Exact `1`-step coupling helper discharging `BurstSim.step_match` for any burst bound `k ≥ 1`. -/
theorem BurstSim.step_of_eq {k : ℕ} (hk : 1 ≤ k) (Rel : SysCfg S₁ → SysCfg S₂ → Prop)
    {x₁ : SysCfg S₁} {x₂ : SysCfg S₂} (μ : PMF (SysCfg S₁ × SysCfg S₂))
    (hRel : ∀ y ∈ μ.support, Rel y.1 y.2) (hFst : μ.map Prod.fst = (step S₁ x₁.1 x₁.2).eval)
    (hSnd : μ.map Prod.snd = (step S₂ x₂.1 x₂.2).eval) :
    BurstStepMatch k Rel x₁ x₂ := by
  refine ⟨μ, hRel, hFst, ?_, ?_⟩
  all_goals
    intro m hm b
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [runFrom_succ, ProbComp.eval_bind, PMF.map_bind, hSnd]
  · exact PMF.bind_apply_mono_on_support _ _ fun y _ => eval_runFrom_some_mono S₂ (by omega) _ _ b
  · exact le_rfl

private theorem burst_runFrom_output_some_eq {k : ℕ} (bs : BurstSim S₁ S₂ k)
    {x₁ : SysCfg S₁} {x₂ : SysCfg S₂} (hrel : bs.Rel x₁ x₂) {c : Bool} (ho : x₁.1.output = some c)
    (f₁ f₂ : ℕ) (b : Bool) :
    ((runFrom S₁ f₁ x₁.1 x₁.2).eval.map (·.1.output)) (some b) =
      ((runFrom S₂ f₂ x₂.1 x₂.2).eval.map (·.1.output)) (some b) := by
  have ho2 : x₂.1.output = x₁.1.output := (bs.output_eq hrel).symm
  rw [runFrom_of_output_isSome S₁ _ (by simp only [ho, Option.isSome_some]),
    runFrom_of_output_isSome S₂ _ (by simp only [ho2, ho, Option.isSome_some])]
  simp only [ProbComp.eval_pure, PMF.pure_map, ho2]

/-- Lower bound along a `BurstSim`: `n` steps of `S₁` are dominated by `n * k` steps of `S₂`. -/
theorem eval_runFrom_burst_le {k : ℕ} (bs : BurstSim S₁ S₂ k) (n : ℕ)
    {x₁ : SysCfg S₁} {x₂ : SysCfg S₂} (hrel : bs.Rel x₁ x₂) (b : Bool) :
    ((runFrom S₁ n x₁.1 x₁.2).eval.map (·.1.output)) (some b) ≤
      ((runFrom S₂ (n * k) x₂.1 x₂.2).eval.map (·.1.output)) (some b) := by
  induction n generalizing x₁ x₂ with
  | zero =>
    cases ho : x₁.1.output with
    | some _ => exact (burst_runFrom_output_some_eq bs hrel ho 0 (0 * k) b).le
    | none =>
      simp only [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, ho,
        reduceCtorEq, ↓reduceIte, zero_le]
  | succ n ih =>
    cases ho : x₁.1.output with
    | some _ => exact (burst_runFrom_output_some_eq bs hrel ho (n + 1) ((n + 1) * k) b).le
    | none =>
      obtain ⟨μ, hRel, hFst, hLower, _⟩ := bs.step_match hrel ho
      have h1 : ((runFrom S₁ (n + 1) x₁.1 x₁.2).eval.map (·.1.output)) (some b) ≤
          ((μ.map Prod.snd).bind fun x₂ => ((runFrom S₂ ((n + 1) * k - k) x₂.1 x₂.2).eval.map
            (·.1.output))) (some b) := by
        rw [runFrom_succ, ProbComp.eval_bind, PMF.map_bind, ← hFst, PMF.bind_map, PMF.bind_map]
        refine PMF.bind_apply_mono_on_support _ _ fun y hy => ?_
        simpa only [Function.comp_apply, Nat.succ_mul, Nat.add_sub_cancel] using ih (hRel y hy)
      exact h1.trans (hLower ((n + 1) * k) (Nat.le_mul_of_pos_left k (Nat.succ_pos n)) b)

/-- Reverse upper bound along a `BurstSim`: `m` steps of `S₂` are dominated by `m` steps of
`S₁`. -/
theorem eval_runFrom_burst_upper_le {k : ℕ} (bs : BurstSim S₁ S₂ k) (m : ℕ)
    {x₁ : SysCfg S₁} {x₂ : SysCfg S₂} (hrel : bs.Rel x₁ x₂) (b : Bool) :
    ((runFrom S₂ m x₂.1 x₂.2).eval.map (·.1.output)) (some b) ≤
      ((runFrom S₁ m x₁.1 x₁.2).eval.map (·.1.output)) (some b) := by
  induction m generalizing x₁ x₂ with
  | zero =>
    cases ho : x₁.1.output with
    | some _ => exact (burst_runFrom_output_some_eq bs hrel ho 0 0 b).symm.le
    | none =>
      have ho2 : x₂.1.output = none := (bs.output_eq hrel).symm.trans ho
      simp only [runFrom_zero, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply, ho2,
        reduceCtorEq, ↓reduceIte, zero_le]
  | succ m ih =>
    cases ho : x₁.1.output with
    | some _ => exact (burst_runFrom_output_some_eq bs hrel ho (m + 1) (m + 1) b).symm.le
    | none =>
      obtain ⟨μ, hRel, hFst, _, hUpper⟩ := bs.step_match hrel ho
      refine (hUpper (m + 1) (Nat.succ_pos m) b).trans ?_
      rw [runFrom_succ, ProbComp.eval_bind, PMF.map_bind, ← hFst, PMF.bind_map, PMF.bind_map]
      exact PMF.bind_apply_mono_on_support _ _ fun y hy => ih (hRel y hy)

/-- Closed-system `run` probability inequalities from a coupled initial distribution and
`BurstSim`. -/
theorem eval_run_burst_le [FinEnum Node₁] [FinEnum Node₂] {k : ℕ} (bs : BurstSim S₁ S₂ k)
    (aux : List Bool)
    (hInit : ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval) :
    (∀ n b, (run S₁ aux n).eval (some b) ≤ (run S₂ aux (n * k)).eval (some b)) ∧
    (∀ m b, (run S₂ aux m).eval (some b) ≤ (run S₁ aux m).eval (some b)) := by
  obtain ⟨μ₀, hRel₀, hFst, hSnd⟩ := hInit
  refine ⟨fun n b => ?_, fun m b => ?_⟩
  all_goals
    rw [eval_run, eval_run, ← hFst, ← hSnd, PMF.bind_map, PMF.bind_map]
    exact PMF.bind_apply_mono_on_support _ _ fun st hst => by
      first
      | exact eval_runFrom_burst_le bs _ (hRel₀ st hst) b
      | exact eval_runFrom_burst_upper_le bs _ (hRel₀ st hst) b

/-- A `BurstSim S₁ S₂ 1` with coupled initializers induces exact `Option Bool` `run` equality at
every fuel. -/
theorem eval_run_burst_eq_of_one [FinEnum Node₁] [FinEnum Node₂] (bs : BurstSim S₁ S₂ 1)
    (aux : List Bool) (fuel : ℕ)
    (hInit : ∃ μ₀ : PMF (SystemState S₁ × SystemState S₂),
      (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
        (SchedulerState.initial aux, st.2)) ∧
      μ₀.map Prod.fst = (initSystem S₁).eval ∧ μ₀.map Prod.snd = (initSystem S₂).eval) :
    (run S₁ aux fuel).eval = (run S₂ aux fuel).eval := by
  have hle := eval_run_burst_le bs aux hInit
  exact PMF.ext_of_apply_some fun b =>
    le_antisymm (by simpa only [Nat.mul_one] using hle.1 fuel b) (hle.2 fuel b)

end StutteringSimulation

/-! ### `FinEnum`-indexed initialization equivalence helper -/

section PiTypedEval

private theorem cast_pi_eq {α γ : Type} {δ : γ → Type} {f : α → γ} (v : (a : α) → δ (f a))
    {a₁ a₂ : α} (ha : a₁ = a₂) {c : γ} (h₁ : f a₁ = c) (h₂ : f a₂ = c) :
    cast (congrArg δ h₁) (v a₁) = cast (congrArg δ h₂) (v a₂) :=
  ha ▸ rfl

private theorem cast_cast_pi_eq {ι α : Type} {β : α → Type} {g : ι → α}
    (v : (k : ι) → β (g k)) {k₁ k₂ : ι} (hk : k₁ = k₂)
    {y₁ y₂ z : α} (h₁ : y₁ = z) (h₂ : g k₁ = y₁) (h₃ : y₂ = z) (h₄ : g k₂ = y₂) :
    cast (congrArg β h₁) (cast (congrArg β h₂) (v k₁)) =
      cast (congrArg β h₃) (cast (congrArg β h₄) (v k₂)) := by
  subst hk h₂ h₄ h₁
  rfl

/-- Joint evaluation distribution of an independent family of `ProbComp` computations indexed by a
`FinEnum` node type, pulling `OracleComp.pi` back along `FinEnum.equiv`. -/
@[expose] noncomputable def piTypedEval {Node : Type} [FinEnum Node] {β : Node → Type}
    (f : (i : Node) → ProbComp (β i)) : PMF ((i : Node) → β i) :=
  (ProbComp.eval (OracleComp.pi fun k : Fin (FinEnum.card Node) =>
    f ((FinEnum.equiv (α := Node)).symm k))).map fun vec i =>
      cast (congrArg β ((FinEnum.equiv (α := Node)).symm_apply_apply i)) (vec (FinEnum.equiv i))

private theorem eval_initSystem_eq_piTypedEval {Node : Type} [FinEnum Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) :
    (initSystem S).eval =
      S.env.init.eval.bind fun e₀ =>
        (piTypedEval fun i => (S.comp i).init).map (SystemState.mk e₀) := by
  rw [eval_initSystem]
  refine congrArg S.env.init.eval.bind (funext fun e₀ => ?_)
  rw [piTypedEval, PMF.map_comp]
  rfl

private theorem eval_piTypedEval_equiv {Node₁ Node₂ : Type} [FinEnum Node₁] [FinEnum Node₂]
    (e : Node₁ ≃ Node₂) {β : Node₂ → Type} (f : (j : Node₂) → ProbComp (β j)) :
    piTypedEval f =
      (piTypedEval fun i => f (e i)).map fun n j =>
        cast (congrArg β (e.apply_symm_apply j)) (n (e.symm j)) := by
  let eFin : Fin (FinEnum.card Node₁) ≃ Fin (FinEnum.card Node₂) :=
    (FinEnum.equiv (α := Node₁)).symm.trans (e.trans FinEnum.equiv)
  have heFin : (fun k => e ((FinEnum.equiv (α := Node₁)).symm (eFin.symm k))) =
      fun k => (FinEnum.equiv (α := Node₂)).symm k := funext fun k => by
    simp only [eFin, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  have hidx' : ∀ j, eFin.symm (FinEnum.equiv j) = FinEnum.equiv (e.symm j) := fun j => by
    simp only [eFin, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [piTypedEval, ← ProbComp.eval_pi_subst f heFin,
    ← ProbComp.eval_pi_fin_equiv (fun k => f (e ((FinEnum.equiv (α := Node₁)).symm k))) eFin.symm,
    piTypedEval, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  exact congrArg
    (PMF.map · (ProbComp.eval (OracleComp.pi fun k => f (e ((FinEnum.equiv (α := Node₁)).symm k)))))
    (funext fun vec => funext fun j =>
      cast_cast_pi_eq vec (hidx' j) ((FinEnum.equiv (α := Node₂)).symm_apply_apply j)
        (congrFun heFin (FinEnum.equiv j)) (e.apply_symm_apply j)
        (congrArg e ((FinEnum.equiv (α := Node₁)).symm_apply_apply (e.symm j))))

end PiTypedEval

/-! ### Node reindexing and signature congruence -/

section Reindexing

variable {Node₁ Node₂ : Type} (e : Node₁ ≃ Node₂) {envSig : PortSig}

private def reindexDestAux {nodeSig : Node₁ → PortSig} {msg : Type}
    (j : Node₂) (dst : Node₁) (h : dst = e.symm j)
    (q : (nodeSig dst).InPort) (hq : (nodeSig dst).inMsg q = msg) :
    WireDest envSig (fun x => nodeSig (e.symm x)) msg :=
  Eq.ndrec (motive := fun x =>
    (q : (nodeSig x).InPort) → (nodeSig x).inMsg q = msg →
      WireDest envSig (fun y => nodeSig (e.symm y)) msg)
    (fun q hq => WireDest.toNode j q hq) h.symm q hq

/-- Reindex a `WireDest` along a node equivalence `e : Node₁ ≃ Node₂` (`reindexDest_toEnv_heq`
and `reindexDest_toNode_heq` characterize its behavior heterogeneously). -/
def reindexDest {nodeSig : Node₁ → PortSig} {msg : Type} :
    WireDest envSig nodeSig msg → WireDest envSig (fun j => nodeSig (e.symm j)) msg
  | .toEnv q h => .toEnv q h
  | .toNode dst q h => reindexDestAux e (e dst) dst (e.symm_apply_apply dst).symm q h

private theorem reindexDestAux_heq {nodeSig₁ : Node₁ → PortSig} {nodeSig₂ : Node₂ → PortSig}
    (hSig : (fun j => nodeSig₁ (e.symm j)) = nodeSig₂) {msg : Type}
    {j : Node₂} {dst : Node₁} {h : dst = e.symm j}
    {q₁ : (nodeSig₁ dst).InPort} {q₂ : (nodeSig₂ j).InPort}
    {h₁ : (nodeSig₁ dst).inMsg q₁ = msg} {h₂ : (nodeSig₂ j).inMsg q₂ = msg}
    (hq : HEq q₁ q₂) :
    HEq (reindexDestAux e (envSig := envSig) j dst h q₁ h₁)
      (WireDest.toNode (envSig := envSig) j q₂ h₂) := by
  subst hSig h
  cases eq_of_heq hq
  rfl

/-- Heterogeneous equality equating `reindexDest` on `.toEnv` with `WireDest.toEnv` under `hSig`. -/
theorem reindexDest_toEnv_heq {nodeSig₁ : Node₁ → PortSig} {nodeSig₂ : Node₂ → PortSig}
    (hSig : (fun j => nodeSig₁ (e.symm j)) = nodeSig₂) {msg : Type}
    {q : envSig.InPort} {h₁ h₂ : envSig.inMsg q = msg} :
    HEq (reindexDest e (WireDest.toEnv (nodeSig := nodeSig₁) q h₁))
      (WireDest.toEnv (nodeSig := nodeSig₂) q h₂) :=
  hSig ▸ HEq.rfl

/-- Heterogeneous equality equating `reindexDest` on `.toNode` with `WireDest.toNode` under
`hSig` and `he : e dst = j`. -/
theorem reindexDest_toNode_heq {nodeSig₁ : Node₁ → PortSig} {nodeSig₂ : Node₂ → PortSig}
    (hSig : (fun j => nodeSig₁ (e.symm j)) = nodeSig₂) {msg : Type}
    {j : Node₂} {dst : Node₁} (he : e dst = j)
    {q₁ : (nodeSig₁ dst).InPort} {q₂ : (nodeSig₂ j).InPort}
    {h₁ : (nodeSig₁ dst).inMsg q₁ = msg} {h₂ : (nodeSig₂ j).inMsg q₂ = msg}
    (hq : HEq q₁ q₂) :
    HEq (reindexDest e (WireDest.toNode (envSig := envSig) dst q₁ h₁))
      (WireDest.toNode (envSig := envSig) j q₂ h₂) := by
  subst hSig he
  exact reindexDestAux_heq e rfl (h := (e.symm_apply_apply dst).symm) hq

/-- Reindex the component role type of a `Wiring` along an equivalence `e : Node₁ ≃ Node₂`. -/
@[expose] def reindexWiring {nodeSig : Node₁ → PortSig}
    (W : Wiring envSig nodeSig) : Wiring envSig (fun j => nodeSig (e.symm j)) where
  fromEnv p := reindexDest e (W.fromEnv p)
  fromNode j p := reindexDest e (W.fromNode (e.symm j) p)

/-- Reindex the component role type of a `TypedSystem` along `e : Node₁ ≃ Node₂`. -/
@[expose, reducible] def reindexSystem {nodeSig : Node₁ → PortSig}
    (S : TypedSystem envSig nodeSig) : TypedSystem envSig (fun j => nodeSig (e.symm j)) where
  env := S.env
  comp j := S.comp (e.symm j)
  wiring := reindexWiring e S.wiring

section ReindexHelpers

variable {nodeSig : Node₁ → PortSig}

private def reindexNodeTokAux (j : Node₂) (i : Node₁) (h : i = e.symm j)
    (inp : PortInput (nodeSig i)) : ActiveToken envSig (fun x => nodeSig (e.symm x)) :=
  Eq.ndrec (motive := fun x => PortInput (nodeSig x) →
      ActiveToken envSig (fun y => nodeSig (e.symm y)))
    (fun inp => ActiveToken.node j inp) h.symm inp

private def reindexToken :
    ActiveToken envSig nodeSig → ActiveToken envSig (fun j => nodeSig (e.symm j))
  | .env d => .env d
  | .node i inp => reindexNodeTokAux e (e i) i (e.symm_apply_apply i).symm inp

private theorem reindexNodeTokAux_eq (j : Node₂) (i : Node₁) (h : i = e.symm j)
    (inp : PortInput (nodeSig i)) :
    reindexNodeTokAux (envSig := envSig) e j i h inp =
      ActiveToken.node (envSig := envSig) j
        (cast (congrArg (fun x => PortInput (nodeSig x)) h) inp) := by
  subst h
  rfl

private theorem reindexToken_ofDestAux {msg : Type} (j : Node₂) (dst : Node₁)
    (hd : dst = e.symm j) (q : (nodeSig dst).InPort) (h : (nodeSig dst).inMsg q = msg)
    (m : msg) :
    reindexToken (envSig := envSig) e (ActiveToken.ofDest (.toNode dst q h) m) =
      ActiveToken.ofDest (envSig := envSig) (reindexDestAux e j dst hd q h) m := by
  subst hd h
  simp [reindexDestAux, ActiveToken.ofDest, reindexToken, reindexNodeTokAux_eq]

private theorem reindexToken_ofDest {msg : Type} (d : WireDest envSig nodeSig msg) (m : msg) :
    reindexToken e (ActiveToken.ofDest d m) = ActiveToken.ofDest (reindexDest e d) m := by
  cases d with
  | toEnv _ _ => rfl
  | toNode dst q h => exact reindexToken_ofDestAux e (e dst) dst (e.symm_apply_apply dst).symm q h m

private def reindexSysState {S : TypedSystem envSig nodeSig} (st : SystemState S) :
    SystemState (reindexSystem e S) where
  env := st.env
  node j := st.node (e.symm j)

@[reducible] private def ReindexCfgRel {S : TypedSystem envSig nodeSig}
    (x₁ : SysCfg (reindexSystem e S)) (x₂ : SysCfg S) : Prop :=
  x₁.1.token = reindexToken e x₂.1.token ∧
    (∀ i, i ∈ x₂.1.halted ↔ e i ∈ x₁.1.halted) ∧
    x₁.1.output = x₂.1.output ∧ x₁.2 = reindexSysState e x₂.2

@[reducible] private def ReindexStepMatch [DecidableEq Node₁] [DecidableEq Node₂]
    (S : TypedSystem envSig nodeSig) (ts : SchedulerState envSig nodeSig) (st : SystemState S)
    (ts' : SchedulerState envSig (fun j => nodeSig (e.symm j))) : Prop :=
  ∃ μ : PMF (SysCfg (reindexSystem e S) × SysCfg S),
    (∀ y ∈ μ.support, ReindexCfgRel e y.1 y.2) ∧
    μ.map Prod.fst = (step (reindexSystem e S) ts' (reindexSysState e st)).eval ∧
    μ.map Prod.snd = (step S ts st).eval

private theorem reindexNode_step_aux [DecidableEq Node₁] [DecidableEq Node₂]
    (S : TypedSystem envSig nodeSig) (ts : SchedulerState envSig nodeSig) (st : SystemState S)
    (ts' : SchedulerState envSig (fun j => nodeSig (e.symm j)))
    (hh : ∀ x, x ∈ ts.halted ↔ e x ∈ ts'.halted)
    (j : Node₂) (i : Node₁) (hj : e.symm j = i) (inp : PortInput (nodeSig i))
    (inp' : PortInput (nodeSig (e.symm j)))
    (hinp : inp' = cast (congrArg (fun x => PortInput (nodeSig x)) hj.symm) inp)
    (hOut : ts.output = none) (ho' : ts'.output = none)
    (hTok : ts.token = .node i inp) (ht'' : ts'.token = .node j inp') (hi : i ∉ ts.halted) :
    ReindexStepMatch e S ts st ts' := by
  subst hj hinp
  have hjnot : j ∉ ts'.halted := fun h =>
    hi ((hh (e.symm j)).mpr (by rwa [e.apply_symm_apply]))
  let f : PushOutcome (nodeSig (e.symm j)) × (S.comp (e.symm j)).State →
      SysCfg (reindexSystem e S) × SysCfg S := fun ⟨out, s'⟩ =>
    ((ts'.stepNode (reindexWiring e S.wiring) j out,
      (reindexSysState e st).updateNode j s'),
      (ts.stepNode S.wiring (e.symm j) out, st.updateNode (e.symm j) s'))
  refine ⟨((S.comp (e.symm j)).handle inp' (st.node (e.symm j))).eval.map f,
    fun y hy => ?_, ?_, ?_⟩
  · supp_cases hy with ⟨⟨out, s'⟩, -, rfl⟩
    dsimp only [f]
    refine ⟨?_, fun k => by
        cases out <;> simp only [typed_push_simps, Finset.mem_insert, hh k, Equiv.eq_symm_apply],
      by cases out <;> simp only [typed_push_simps, ho', hOut], ?_⟩
    · cases out with
      | yield | halt => rfl
      | emit q msg =>
        simpa only [typed_push_simps, reindexWiring] using
          (reindexToken_ofDest e (S.wiring.fromNode (e.symm j) q) msg).symm
    · refine congrArg (SystemState.mk (S := reindexSystem e S) st.env) (funext fun r => ?_)
      by_cases hr : r = j
      · subst hr
        simp only [reindexSysState, Function.update_self, typed_push_simps]
      · simp only [reindexSysState, Function.update_of_ne hr,
          SystemState.updateNode_node_ne _ (e.symm.injective.ne hr)]
  · uc_norm [step_node_of_not_mem_halted _ ho' ht'' hjnot, reindexSystem, reindexSysState]
  · uc_norm [step_node_of_not_mem_halted S hOut hTok hi]

private theorem reindexNode_step_eq [DecidableEq Node₁] [DecidableEq Node₂]
    (S : TypedSystem envSig nodeSig) (ts : SchedulerState envSig nodeSig) (st : SystemState S)
    (ts' : SchedulerState envSig (fun j => nodeSig (e.symm j)))
    (hh : ∀ i, i ∈ ts.halted ↔ e i ∈ ts'.halted)
    (i : Node₁) (inp : PortInput (nodeSig i))
    (hOut : ts.output = none) (ho' : ts'.output = none)
    (hTok : ts.token = .node i inp) (ht' : ts'.token = reindexToken e (.node i inp))
    (hi : i ∉ ts.halted) :
    ReindexStepMatch e S ts st ts' :=
  reindexNode_step_aux e S ts st ts' hh (e i) i (e.symm_apply_apply i) inp
    (cast (congrArg (fun x => PortInput (nodeSig x)) (e.symm_apply_apply i).symm) inp) rfl hOut
    ho' hTok (ht'.trans (reindexNodeTokAux_eq e (e i) i (e.symm_apply_apply i).symm inp)) hi

private theorem reindex_step_eq [DecidableEq Node₁] [DecidableEq Node₂]
    (S : TypedSystem envSig nodeSig) (ts : SchedulerState envSig nodeSig) (st : SystemState S)
    (ts' : SchedulerState envSig (fun j => nodeSig (e.symm j)))
    (hts : ts'.token = reindexToken e ts.token) (hh : ∀ i, i ∈ ts.halted ↔ e i ∈ ts'.halted)
    (hOut : ts.output = none) (ho' : ts'.output = none) :
    ReindexStepMatch e S ts st ts' := by
  cases hTok : ts.token with
  | env d =>
    have ht' : ts'.token = .env d := hts.trans (hTok ▸ rfl)
    let f : EnvOutcome envSig × S.env.State → SysCfg (reindexSystem e S) × SysCfg S :=
      fun ⟨out, e'⟩ => ((ts'.stepEnv (reindexWiring e S.wiring) out,
        { reindexSysState e st with env := e' }),
        (ts.stepEnv S.wiring out, { st with env := e' }))
    refine ⟨(S.env.handle d st.env).eval.map f, fun y hy => ?_, ?_, ?_⟩
    · supp_cases hy with ⟨⟨out, e'⟩, -, rfl⟩
      dsimp only [f]
      refine ⟨?_, fun k => by cases out <;> simp only [typed_push_simps, hh k],
        by cases out <;> simp only [typed_push_simps, ho', hOut], rfl⟩
      cases out with
      | decide _ =>
        simp only [typed_push_simps, ht', hTok]
        rfl
      | emit p msg =>
        simpa only [typed_push_simps, reindexWiring] using
          (reindexToken_ofDest e (S.wiring.fromEnv p) msg).symm
    · uc_norm [step_env _ ho' ht', reindexSystem, reindexSysState]
    · uc_norm [step_env S hOut hTok]
  | node i inp =>
    have ht' : ts'.token = reindexToken e (.node i inp) := hts.trans (hTok ▸ rfl)
    by_cases hi : i ∈ ts.halted
    · have ht'' : ts'.token = .node (e i) (cast (congrArg (fun x => PortInput (nodeSig x))
          (e.symm_apply_apply i).symm) inp) :=
        ht'.trans (reindexNodeTokAux_eq e (e i) i (e.symm_apply_apply i).symm inp)
      refine ⟨PMF.pure (({ ts' with token := .env .resume }, reindexSysState e st),
          ({ ts with token := .env .resume }, st)), fun y hy => ?_, ?_, ?_⟩
      · supp_cases hy
        exact ⟨rfl, hh, ho'.trans hOut.symm, rfl⟩
      · uc_norm [step_node_of_mem_halted _ ho' ht'' ((hh i).mp hi)]
      · uc_norm [step_node_of_mem_halted S hOut hTok hi]
    · exact reindexNode_step_eq e S ts st ts' hh i inp hOut ho' hTok ht' hi

end ReindexHelpers

end Reindexing

/-- Reindexing nodes along `e : Node₁ ≃ Node₂` preserves the exact output distribution of `run`. -/
theorem eval_run_reindexSystem {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
    [DecidableEq Node₂] [FinEnum Node₂] (e : Node₁ ≃ Node₂)
    {envSig : PortSig} {nodeSig : Node₁ → PortSig}
    (S : TypedSystem envSig nodeSig) (aux : List Bool) (fuel : ℕ) :
    (run (reindexSystem e S) aux fuel).eval = (run S aux fuel).eval := by
  let bs : BurstSim (reindexSystem e S) S 1 :=
    { Rel := ReindexCfgRel e
      output_eq := fun h => h.2.2.1
      step_match := fun {x₁ x₂} h hOut' => by
        rcases x₁ with ⟨ts', st'⟩
        rcases x₂ with ⟨ts, st⟩
        rcases h with ⟨ht, hh, ho', rfl⟩
        obtain ⟨μ, hRel, hFst, hSnd⟩ :=
          reindex_step_eq e S ts st ts' ht hh (ho'.symm.trans hOut') hOut'
        exact BurstSim.step_of_eq (le_refl 1) (ReindexCfgRel e)
          (x₁ := (ts', reindexSysState e st)) (x₂ := (ts, st)) μ hRel hFst hSnd }
  let μ₀ : PMF (SystemState (reindexSystem e S) × SystemState S) :=
    (S.env.init.eval.bind fun e₀ => (piTypedEval fun j => (S.comp (e.symm j)).init).map fun n =>
      ((⟨e₀, n⟩ : SystemState (reindexSystem e S)),
        ⟨e₀, fun i => cast (congrArg (fun x => (S.comp x).State)
          (e.symm_apply_apply i)) (n (e i))⟩))
  refine eval_run_burst_eq_of_one bs aux fuel ⟨μ₀, fun st hst => ?_, ?_, ?_⟩
  · supp_cases hst [μ₀] with ⟨e₀, -, n, -, rfl⟩
    refine ⟨rfl, fun _ => by simp only [SchedulerState.initial, Finset.notMem_empty], rfl,
      congrArg (SystemState.mk (S := reindexSystem e S) e₀) (funext fun j => ?_)⟩
    exact (cast_pi_eq (δ := fun x : Node₁ => (S.comp x).State) (f := e.symm)
      n (e.apply_symm_apply j) (e.symm_apply_apply (e.symm j)) rfl).symm
  · uc_norm [μ₀, eval_initSystem_eq_piTypedEval]
  · uc_norm [μ₀, eval_initSystem_eq_piTypedEval S]
    refine congrArg S.env.init.eval.bind (funext fun e₀ => ?_)
    rw [eval_piTypedEval_equiv e.symm (fun i => (S.comp i).init), PMF.map_comp]
    exact congrArg (PMF.map · (piTypedEval fun j => (S.comp (e.symm j)).init))
      (funext fun n => congrArg (SystemState.mk (S := S) e₀) (funext fun i => by
        dsimp only [Function.comp_apply]
        exact cast_pi_eq (δ := fun x : Node₁ => (S.comp x).State) (f := e.symm)
          n (a₁ := e i) (a₂ := e.symm.symm i) rfl
          (e.symm_apply_apply i) (e.symm.apply_symm_apply i)))

/-- Reindexing nodes along `e : Node₁ ≃ Node₂` preserves the Boolean distribution of `exec`. -/
theorem eval_exec_reindexSystem {Node₁ Node₂ : Type} [DecidableEq Node₁] [FinEnum Node₁]
    [DecidableEq Node₂] [FinEnum Node₂] (e : Node₁ ≃ Node₂)
    {envSig : PortSig} {nodeSig : Node₁ → PortSig}
    (S : TypedSystem envSig nodeSig) (aux : List Bool) (fuel : ℕ) :
    (exec (reindexSystem e S) aux fuel).eval = (exec S aux fuel).eval := by
  rw [eval_exec, eval_exec, eval_run_reindexSystem]

/-- Transport `run S₁ aux fuel = run S₂ aux fuel` across a pointwise signature equality
`nodeSig₁ = nodeSig₂` when environments, components, and wirings coincide heterogeneously. -/
theorem run_congr_sig {Node : Type} [DecidableEq Node] [FinEnum Node]
    {envSig : PortSig} {nodeSig₁ nodeSig₂ : Node → PortSig}
    (hSig : nodeSig₁ = nodeSig₂)
    (S₁ : TypedSystem envSig nodeSig₁) (S₂ : TypedSystem envSig nodeSig₂)
    (hEnv : S₁.env = S₂.env)
    (hComp : ∀ i, HEq (S₁.comp i) (S₂.comp i))
    (hFromEnv : ∀ q, HEq (S₁.wiring.fromEnv q) (S₂.wiring.fromEnv q))
    (hFromNode : ∀ i (p₁ : (nodeSig₁ i).OutPort) (p₂ : (nodeSig₂ i).OutPort),
      HEq p₁ p₂ → HEq (S₁.wiring.fromNode i p₁) (S₂.wiring.fromNode i p₂))
    (aux : List Bool) (fuel : ℕ) :
    run S₁ aux fuel = run S₂ aux fuel := by
  subst hSig
  rcases S₁ with ⟨e₁, c₁, ⟨fe₁, fn₁⟩⟩
  rcases S₂ with ⟨e₂, c₂, ⟨fe₂, fn₂⟩⟩
  dsimp only at hEnv hComp hFromEnv hFromNode
  have : c₁ = c₂ := funext fun i => eq_of_heq (hComp i)
  have : fe₁ = fe₂ := funext fun q => eq_of_heq (hFromEnv q)
  have : fn₁ = fn₂ := funext fun i => funext fun p => eq_of_heq (hFromNode i p p HEq.rfl)
  subst_vars
  rfl

end Cslib.Crypto.Protocols.UC.TypedPush
