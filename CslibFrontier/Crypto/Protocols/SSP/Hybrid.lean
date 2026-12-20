/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# State-separating proofs: hybrid arguments over parallel sessions

The multi-session hybrid argument of state-separating proofs. To bound the advantage in
distinguishing `m` real sessions `parFin real` from `m` ideal sessions `parFin ideal`, replace the
sessions one at a time. The hop that replaces the session `j₀` is exactly a single-session
experiment: a reduction package runs every other session itself, each on its own persistent state,
and forwards the session `j₀` to the package under attack. Summing the hops bounds the
multi-session advantage by the sum of the single-session advantages.

The second half treats sessions sharing a global package `G`, as in universal composability with
global setup: the sessions import the interface of `G`, the environment also queries `G` directly,
and the reduction routes the queries of the sessions it runs itself to `G` through its own import.
Each hop is then a single-session experiment in which the environment also has direct access to
`G`.

## Main definitions

* `Cslib.Crypto.Protocols.SSP.hybridReduction`, `Cslib.Crypto.Protocols.SSP.hybridReductionDep`:
  run all sessions but `j₀`, forwarding the session `j₀` to the package they are composed with.
  The coordinate-wise hybrid family `Cslib.Crypto.Game.hybridFamily` lives in
  `CslibFrontier/Crypto/Game/Hybrid.lean`.
* `Cslib.Crypto.Protocols.SSP.hybridDistinguisher`,
  `Cslib.Crypto.Protocols.SSP.hybridDistinguisherDep`: the single-session distinguisher of a hop.
* `Cslib.Crypto.Protocols.SSP.globalWorld`: sessions sharing a global package.
* `Cslib.Crypto.Protocols.SSP.eucWorld`: one session with direct access to a global package.
* `Cslib.Crypto.Protocols.SSP.globalReduction`, `Cslib.Crypto.Protocols.SSP.globalDistinguisher`:
  the reduction and the single-session distinguisher of a hop with a global package.

## Main results

* `Cslib.Crypto.Protocols.SSP.eval_run_hybridReduction_comp`,
  `Cslib.Crypto.Protocols.SSP.eval_run_hybridReductionDep_comp`: the reduction composed with a
  package `Q` behaves as the sessions with `Q` in the forwarded slot.
* `Cslib.Crypto.Protocols.SSP.advantage_hybridFamily_succ`,
  `Cslib.Crypto.Protocols.SSP.advantage_hybridFamilyDep_succ`: each hop is a single-session
  advantage.
* `Cslib.Crypto.Protocols.SSP.advantage_parFin_le_sum`,
  `Cslib.Crypto.Protocols.SSP.advantage_parFinDep_le_sum`: the multi-session hybrid bounds.
* `Cslib.Crypto.Protocols.SSP.advantage_globalWorld_hybridFamily_succ`,
  `Cslib.Crypto.Protocols.SSP.advantage_globalWorld_le_sum`: the same with a global package.
* `Cslib.Crypto.Protocols.SSP.isBounded_globalReduction`,
  `Cslib.Crypto.Protocols.SSP.isQueryBounded_globalDistinguisher`: call-budget bounds `m * t + 1`
  and `m * t + 1 + qA * (m * t + 2)` for `globalReduction` and `globalDistinguisher`.

## References

* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]
-/

public section

namespace Cslib.Crypto.Protocols.SSP

open UC Cslib.Crypto.Game
open OracleComp (sumHandler)

variable {ιE : Type} {E : ιE → Type} {α : Type}

/-- State simulation through a sequential composition: `A.comp P` gives every program the same
output distribution as the closed package `M` when each pair of states of `A` and `P` is
represented by a state of `M`, compatibly with initialization and with every activation of `A` run
against `P`. -/
private theorem eval_run_comp_eq_of_represent {ιJ : Type} {J : ιJ → Type} (A : Machine J E)
    (P : Machine OracleSpec.empty J) (M : Machine OracleSpec.empty E)
    (represent : A.State → P.State → M.State)
    (init : (P.init.eval.bind fun sP => A.init.eval.bind fun sA => PMF.pure (represent sA sP)) =
      M.init.eval)
    (step : ∀ q sA sP, (Machine.closeProgram (P.runFrom ((A.handle q).run sA) sP)).eval.map
        (fun x => (x.1.1, represent x.1.2 x.2)) =
      (Machine.closeProgram ((M.handle q).run (represent sA sP))).eval)
    (program : ProbOracleComp E α) : ((A.comp P).run program).eval = (M.run program).eval := by
  refine eval_run_eq_of_represent (A.comp P) M (fun s => represent s.1 s.2) ?_ ?_ program
  · rw [← init]
    change PMF.map (fun (s : A.State × P.State) => represent s.1 s.2)
      (ProbComp.eval (P.init >>= fun sP => A.init >>= fun sA => pure (sA, sP))) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  · intro q s
    change PMF.map (fun x : E q × A.State × P.State => (x.1, represent x.2.1 x.2.2))
      (Machine.closeProgram (Equiv.prodAssoc (E q) A.State P.State <$>
        P.runFrom ((A.handle q).run s.1) s.2)).eval = _
    rw [Machine.closeProgram_map, ProbComp.eval_map, PMF.map_comp]
    exact step q s.1 s.2

/-! ### Filling in one coordinate -/

section Glue

variable {m : ℕ} {β : Fin m → Type} {j₀ : Fin m}

/-- Complete a tuple indexed by the coordinates other than `j₀` with a value at `j₀`. -/
private def glue (r : (j : Fin m) → j ≠ j₀ → β j) (t : β j₀) : (j : Fin m) → β j :=
  fun j => if h : j = j₀ then h ▸ t else r j h

@[local grind =] private theorem glue_self (r : (j : Fin m) → j ≠ j₀ → β j)
    (t : β j₀) : glue r t j₀ = t :=
  dite_eq_left rfl

@[local grind =] private theorem glue_of_ne (r : (j : Fin m) → j ≠ j₀ → β j)
    (t : β j₀) {j : Fin m} (h : j ≠ j₀) : glue r t j = r j h :=
  dite_eq_right h

private theorem update_glue_self (r : (j : Fin m) → j ≠ j₀ → β j) (t t' : β j₀) :
    Function.update (glue r t) j₀ t' = glue r t' := by
  funext j
  grind [Function.update_apply]

private theorem update_glue_of_ne (r : (j : Fin m) → j ≠ j₀ → β j) (t : β j₀)
    {j : Fin m} (hj : j ≠ j₀) (s : β j) :
    Function.update (glue r t) j s = glue (Function.update r j fun _ => s) t := by
  funext i
  rcases eq_or_ne i j₀ with rfl | hi
  · grind [Function.update_apply]
  · rcases eq_or_ne i j with rfl | hij
    · simp [glue_of_ne, hi]
    · simp [glue_of_ne, hi, hij]

private theorem glue_const (r : (j : Fin m) → β j) (t : β j₀) :
    glue (fun j _ => r j) t = Function.update r j₀ t := by
  funext j
  grind [Function.update_apply]

private theorem isCostBounded_exceptInit {m : ℕ} (j₀ : Fin m)
    {α : {j : Fin m // j ≠ j₀} → Type}
    {initF : (i : {j : Fin m // j ≠ j₀}) → ProbComp (α i)} {t : ℕ}
    (hinit : ∀ i, (initF i).IsQueryBounded t) :
    (OracleComp.pi (α := fun j => (h : j ≠ j₀) → α ⟨j, h⟩) fun j : Fin m =>
      if h : j = j₀ then pure fun h' => absurd h h'
      else (fun (s : α ⟨j, h⟩) (_ : j ≠ j₀) => s) <$> initF ⟨j, h⟩).IsQueryBounded (m * t + 1) := by
  refine (OracleComp.isCostBounded_pi fun j => ?_).mono (Nat.le_succ _)
  by_cases h : j = j₀
  · rw [dite_eq_left h]
    exact .pure _ _
  · rw [dite_eq_right h]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hinit ⟨j, h⟩)

/-- Sampling the coordinates other than `j₀` of a product of independent programs, then the
coordinate `j₀`, samples the product. -/
private theorem eval_bind_pi_except {m : ℕ} {β : Fin m → Type} {γ : Type}
    (p : (j : Fin m) → ProbComp (β j)) (j₀ : Fin m) (k : ((j : Fin m) → β j) → PMF γ) :
    (p j₀).eval.bind (fun t => (ProbComp.eval (OracleComp.pi (α := fun j => j ≠ j₀ → β j)
      fun j => if h : j = j₀ then pure fun h' => absurd h h' else (fun s _ => s) <$> p j)).bind
        fun r => k (glue r t)) = (ProbComp.eval (OracleComp.pi p)).bind k := by
  have hinit : ProbComp.eval (OracleComp.pi (α := fun j => j ≠ j₀ → β j)
      fun j => if h : j = j₀ then pure fun h' => absurd h h' else (fun s _ => s) <$> p j) =
      (ProbComp.eval (OracleComp.pi p)).map fun r j _ => r j := by
    refine (ProbComp.eval_pi_congr fun j => ?_).trans
      (ProbComp.eval_pi_map (β := fun j => j ≠ j₀ → β j) p fun j (s : β j) (_ : j ≠ j₀) => s)
    by_cases h : j = j₀
    · rw [dite_eq_left h, ProbComp.eval_pure, ProbComp.eval_map]
      exact (PMF.map_const _ _).symm.trans
        (congrArg (PMF.map · _) (funext fun _ => funext fun h' => absurd h h'))
    · rw [dite_eq_right h]
  rw [hinit]
  simp only [PMF.bind_map, Function.comp_def, glue_const]
  conv_rhs => rw [← ProbComp.eval_bind_pi_update p j₀]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

end Glue

/-! ### Hybrid families and heterogeneous hybrid reduction -/

section DepStateful

private theorem isBounded_hybridFamily {m : ℕ} {ιI : Type} {I : ιI → Type}
    {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {real ideal : (j : Fin m) → Machine I (E j)} {k t : ℕ}
    (hreal : ∀ j, (real j).IsBounded t) (hideal : ∀ j, (ideal j).IsBounded t) (j : Fin m) :
    (hybridFamily real ideal k j).IsBounded t := by
  dsimp only [hybridFamily]
  split_ifs <;> [exact hideal j; exact hreal j]

variable {m : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}

/-- The reduction for session `j₀` of `m` heterogeneous sessions: runs `F ⟨j, h⟩` locally for
`j ≠ j₀` and forwards session `j₀` queries to the composed package of interface `E j₀`. -/
@[expose] def hybridReductionDep (j₀ : Fin m)
    (F : (i : {j : Fin m // j ≠ j₀}) → Machine OracleSpec.empty (E i.val)) :
    Machine (E j₀) (depSessionSpec E) where
  State := (j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩).State
  init := OracleComp.pi fun j =>
    if h : j = j₀ then pure fun h' => absurd h h' else (fun s (_ : j ≠ j₀) => s) <$> (F ⟨j, h⟩).init
  handle
    | ⟨j, e⟩, r =>
      if h : j = j₀ then
        match j, h, e with
        | _, rfl, e => (fun a => (a, r)) <$> ProbOracleComp.query (spec := E j₀) e
      else (fun x => (x.1, Function.update r j fun _ => x.2)) <$>
        ProbOracleComp.sample (Machine.closeProgram (((F ⟨j, h⟩).handle e).run (r j h)))

private theorem hybridReductionDep_handle_self (j₀ : Fin m)
    (F : (i : {j : Fin m // j ≠ j₀}) → Machine OracleSpec.empty (E i.val)) (e : ι j₀)
    (r : (hybridReductionDep j₀ F).State) :
    ((hybridReductionDep j₀ F).handle ⟨j₀, e⟩).run r =
      (fun (a : E j₀ e) =>
          ((a, r) : depSessionSpec E ⟨j₀, e⟩ × (hybridReductionDep j₀ F).State)) <$>
        ProbOracleComp.query (spec := E j₀) e :=
  dite_eq_left rfl

private theorem hybridReductionDep_handle_of_ne {j₀ : Fin m}
    (F : (i : {j : Fin m // j ≠ j₀}) → Machine OracleSpec.empty (E i.val)) {j : Fin m}
    (h : j ≠ j₀) (e : ι j) (r : (hybridReductionDep j₀ F).State) :
    ((hybridReductionDep j₀ F).handle ⟨j, e⟩).run r =
      (fun x => ((x.1, Function.update r j fun _ => x.2) :
          depSessionSpec E ⟨j, e⟩ × (hybridReductionDep j₀ F).State)) <$>
        ProbOracleComp.sample (Machine.closeProgram (((F ⟨j, h⟩).handle e).run (r j h))) :=
  dite_eq_right h

private theorem eval_run_hybridReductionDep_comp_self
    (G : (j : Fin m) → Machine OracleSpec.empty (E j)) (j₀ : Fin m)
    (A : ProbOracleComp (depSessionSpec E) α) :
    (((hybridReductionDep j₀ fun i => G i.val).comp (G j₀)).run A).eval =
      ((parFinDep G).run A).eval := by
  refine eval_run_comp_eq_of_represent (hybridReductionDep j₀ fun i => G i.val) (G j₀) (parFinDep G)
    (fun r t => glue (β := fun j => (G j).State) r t) ?_ ?_ A
  · exact (eval_bind_pi_except (fun j => (G j).init) j₀ PMF.pure).trans (PMF.bind_pure _)
  · rintro ⟨j, e⟩ r t
    rw [parFinDep_handle G j e (glue (β := fun j => (G j).State) r t)]
    by_cases h : j = j₀
    · subst h
      simp only [hybridReductionDep_handle_self, Machine.runFrom_map, Machine.runFrom_query,
        glue_self (β := fun j => (G j).State) r t,
        update_glue_self (β := fun j => (G j).State) r t, Machine.closeProgram_map,
        ProbComp.eval_map, PMF.map_comp]
      rfl
    · simp only [hybridReductionDep_handle_of_ne _ h, Machine.runFrom_map, Machine.runFrom_sample,
        glue_of_ne (β := fun j => (G j).State) r t h,
        update_glue_of_ne (β := fun j => (G j).State) r t h, Machine.closeProgram_map,
        Machine.closeProgram_sample, ProbComp.eval_map, PMF.map_comp]
      rfl

/-- **Heterogeneous hybrid reduction.** Running sessions `j ≠ j₀` with `G j` and composing with
`Q` at slot `j₀` behaves as `parFinDep (Function.update G j₀ Q)`. -/
theorem eval_run_hybridReductionDep_comp (G : (j : Fin m) → Machine OracleSpec.empty (E j))
    (j₀ : Fin m) (Q : Machine OracleSpec.empty (E j₀))
    (A : ProbOracleComp (depSessionSpec E) α) :
    (((hybridReductionDep j₀ fun i => G i.val).comp Q).run A).eval =
      ((parFinDep (Function.update G j₀ Q)).run A).eval := by
  have hF : (fun i : {j : Fin m // j ≠ j₀} => G i.val) =
      fun i : {j : Fin m // j ≠ j₀} => Function.update G j₀ Q i.val :=
    funext fun i => (Function.update_of_ne i.property Q G).symm
  simpa only [Function.update_self, ← hF] using
    eval_run_hybridReductionDep_comp_self (Function.update G j₀ Q) j₀ A

/-- The single-session distinguisher of hop `j₀` for heterogeneous sessions. -/
@[expose] def hybridDistinguisherDep (real ideal : (j : Fin m) → Machine OracleSpec.empty (E j))
    (A : ProbOracleComp (depSessionSpec E) Bool) (j₀ : Fin m) : ProbOracleComp (E j₀) Bool :=
  (hybridReductionDep j₀ fun i => hybridFamily real ideal j₀.val i.val).link A

/-- **Heterogeneous hybrid hop.** -/
theorem advantage_hybridFamilyDep_succ (real ideal : (j : Fin m) → Machine OracleSpec.empty (E j))
    (A : ProbOracleComp (depSessionSpec E) Bool) (j₀ : Fin m) :
    advantage A (parFinDep (hybridFamily real ideal j₀.val))
        (parFinDep (hybridFamily real ideal (j₀.val + 1))) =
      advantage (hybridDistinguisherDep real ideal A j₀) (real j₀) (ideal j₀) := by
  rw [hybridDistinguisherDep, ← advantage_comp]
  exact advantage_congr
    (by rw [eval_run_hybridReductionDep_comp _ j₀ (real j₀), update_hybridFamily_real])
    (by rw [eval_run_hybridReductionDep_comp _ j₀ (ideal j₀), update_hybridFamily_ideal])

/-- **Heterogeneous multi-session hybrid bound.** -/
theorem advantage_parFinDep_le_sum (real ideal : (j : Fin m) → Machine OracleSpec.empty (E j))
    (A : ProbOracleComp (depSessionSpec E) Bool) :
    advantage A (parFinDep real) (parFinDep ideal) ≤
      ∑ j : Fin m, advantage (hybridDistinguisherDep real ideal A j) (real j) (ideal j) := by
  have h := advantage_le_sum_range A (fun k => parFinDep (hybridFamily real ideal k)) m
  simp only [hybridFamily_zero, hybridFamily_self, ← Fin.sum_univ_eq_sum_range] at h
  exact h.trans_eq (Finset.sum_congr rfl fun j _ => advantage_hybridFamilyDep_succ real ideal A j)

private theorem isBounded_map_query {ιI α : Type} {I : ιI → Type}
    {q : ιI} {f : I q → α} {n : ℕ} (hn : 1 ≤ n) :
    OracleComp.IsQueryBounded (f <$> ProbOracleComp.query (spec := I) q) n :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr ((OracleComp.IsCostBounded.query _).mono hn)

/-- Call budget of the heterogeneous hybrid reduction for session `j₀`. -/
theorem isBounded_hybridReductionDep (j₀ : Fin m)
    (F : (i : {j : Fin m // j ≠ j₀}) → Machine OracleSpec.empty (E i.val)) {t : ℕ}
    (hF : ∀ j, (F j).IsBounded t) : (hybridReductionDep j₀ F).IsBounded (m * t + 1) := by
  refine ⟨isCostBounded_exceptInit j₀ fun i => (hF i).1, fun ⟨j, e⟩ r => ?_⟩
  rcases eq_or_ne j j₀ with rfl | h
  · rw [hybridReductionDep_handle_self]
    exact isBounded_map_query (Nat.le_add_left 1 _)
  · rw [hybridReductionDep_handle_of_ne F h]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((Machine.isQueryBounded_sample
        (Machine.isQueryBounded_closeProgram ((hF ⟨j, h⟩).2 e (r j h)))).mono
        (Nat.le_succ_of_le (Nat.le_mul_of_pos_left t j₀.pos)))

/-- Query budget of the heterogeneous single-session distinguisher at hop `j₀`. -/
theorem isQueryBounded_hybridDistinguisherDep
    (real ideal : (j : Fin m) → Machine OracleSpec.empty (E j))
    {A : ProbOracleComp (depSessionSpec E) Bool} (j₀ : Fin m) {t qA : ℕ}
    (hreal : ∀ j, (real j).IsBounded t) (hideal : ∀ j, (ideal j).IsBounded t)
    (hA : A.IsQueryBounded qA) :
    (hybridDistinguisherDep real ideal A j₀).IsQueryBounded (m * t + 1 + qA * (m * t + 2)) :=
  Machine.isQueryBounded_link
    (isBounded_hybridReductionDep j₀ _ fun j => isBounded_hybridFamily hreal hideal j.val) hA

end DepStateful

/-! ### The hybrid reduction -/

section Stateful

/-- The reduction for the session `j₀` of `m` sessions: it runs the closed packages `F j` of the
sessions `j ≠ j₀` itself, each on its own state, and forwards the queries to the session `j₀` to
the package it is composed with. -/
@[expose] def hybridReduction {m : ℕ} (j₀ : Fin m)
    (F : {j : Fin m // j ≠ j₀} → Machine OracleSpec.empty E) : Machine E (sessionSpec m E) :=
  prodOfDep (hybridReductionDep (E := fun _ => E) j₀ F)

private theorem eval_run_hybridReduction_comp_eq_dep {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (j₀ : Fin m) (F : {j : Fin m // j ≠ j₀} → Machine OracleSpec.empty E)
    (Q : Machine OracleSpec.empty E) (A : ProbOracleComp (sessionSpec m E) α) :
    (((hybridReduction j₀ F).comp Q).run A).eval =
      (((hybridReductionDep (E := fun _ => E) j₀ F).comp Q).run (sessionToDepProg A)).eval :=
  eval_run_prodOfDep ((hybridReductionDep (E := fun _ => E) j₀ F).comp Q) A

/-- **Hybrid reduction.** The reduction for the session `j₀`, running the sessions `j ≠ j₀` with
`G j` and composed with a closed package `Q`, behaves as the sessions `G` with the session `j₀`
replaced by `Q`. -/
theorem eval_run_hybridReduction_comp {m : ℕ} (G : Fin m → Machine OracleSpec.empty E)
    (j₀ : Fin m) (Q : Machine OracleSpec.empty E) (A : ProbOracleComp (sessionSpec m E) α) :
    (((hybridReduction j₀ fun i => G i.val).comp Q).run A).eval =
      ((parFin (Function.update G j₀ Q)).run A).eval := by
  rw [eval_run_hybridReduction_comp_eq_dep, eval_run_parFin_eq_dep]
  exact eval_run_hybridReductionDep_comp (E := fun _ => E) G j₀ Q (sessionToDepProg A)

/-- The single-session distinguisher of the hop at the session `j₀`: it runs `A` against the
reduction whose sessions below `j₀` are ideal and whose sessions above `j₀` are real. -/
@[expose] def hybridDistinguisher {m : ℕ} (real ideal : Fin m → Machine OracleSpec.empty E)
    (A : ProbOracleComp (sessionSpec m E) Bool) (j₀ : Fin m) : ProbOracleComp E Bool :=
  (hybridReduction j₀ fun i => hybridFamily real ideal j₀.val i.val).link A

private theorem advantage_hybridDistinguisher_eq_dep {m : ℕ}
    (real ideal : Fin m → Machine OracleSpec.empty E)
    (A : ProbOracleComp (sessionSpec m E) Bool) (j₀ : Fin m) :
    advantage (hybridDistinguisher real ideal A j₀) (real j₀) (ideal j₀) =
      advantage (hybridDistinguisherDep real ideal (sessionToDepProg A) j₀) (real j₀)
        (ideal j₀) := by
  rw [hybridDistinguisher, hybridDistinguisherDep, ← advantage_comp, ← advantage_comp]
  simp only [advantage, Experiment.advantage, eval_run_hybridReduction_comp_eq_dep]

/-- **Hybrid hop.** Replacing the session `j₀` of the hybrid is exactly distinguishing the real
package of that session from the ideal one, by the single-session distinguisher. -/
theorem advantage_hybridFamily_succ {m : ℕ} (real ideal : Fin m → Machine OracleSpec.empty E)
    (A : ProbOracleComp (sessionSpec m E) Bool) (j₀ : Fin m) :
    advantage A (parFin (hybridFamily real ideal j₀.val))
        (parFin (hybridFamily real ideal (j₀.val + 1))) =
      advantage (hybridDistinguisher real ideal A j₀) (real j₀) (ideal j₀) := by
  rw [advantage_hybridDistinguisher_eq_dep, ← advantage_hybridFamilyDep_succ]
  simp only [advantage, Experiment.advantage, eval_run_parFin_eq_dep]

/-- **Multi-session hybrid bound.** The advantage in distinguishing `m` real sessions from `m`
ideal sessions is at most the sum, over the sessions, of the advantage of the single-session
distinguisher of the hop at that session. -/
theorem advantage_parFin_le_sum {m : ℕ} (real ideal : Fin m → Machine OracleSpec.empty E)
    (A : ProbOracleComp (sessionSpec m E) Bool) :
    advantage A (parFin real) (parFin ideal) ≤
      ∑ j : Fin m, advantage (hybridDistinguisher real ideal A j) (real j) (ideal j) := by
  have h := advantage_parFinDep_le_sum real ideal (sessionToDepProg A)
  simp only [advantage, Experiment.advantage, eval_run_parFin_eq_dep] at ⊢
  refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  exact (advantage_hybridDistinguisher_eq_dep real ideal A j).symm

/-- The hybrid reduction for session `j₀` of `m` sessions, each with call budget `t`, has call
budget `m * t + 1`. -/
theorem isBounded_hybridReduction {m : ℕ} (j₀ : Fin m)
    (F : {j : Fin m // j ≠ j₀} → Machine OracleSpec.empty E) {t : ℕ}
    (hF : ∀ j, (F j).IsBounded t) : (hybridReduction j₀ F).IsBounded (m * t + 1) :=
  isBounded_prodOfDep (isBounded_hybridReductionDep (E := fun _ => E) j₀ F hF)

/-- The single-session distinguisher of hop `j₀`, linking an adversary with query budget `qA`
against `m` real/ideal packages of call budget `t`, has query budget
`m * t + 1 + qA * (m * t + 2)`. -/
theorem isQueryBounded_hybridDistinguisher {m : ℕ}
    (real ideal : Fin m → Machine OracleSpec.empty E)
    {A : ProbOracleComp (sessionSpec m E) Bool} (j₀ : Fin m) {t qA : ℕ}
    (hreal : ∀ j, (real j).IsBounded t) (hideal : ∀ j, (ideal j).IsBounded t)
    (hA : A.IsQueryBounded qA) :
    (hybridDistinguisher real ideal A j₀).IsQueryBounded (m * t + 1 + qA * (m * t + 2)) :=
  Machine.isQueryBounded_link (isBounded_hybridReduction j₀ _ fun j =>
    isBounded_hybridFamily (E := fun _ => E) hreal hideal j.val) hA

end Stateful

/-! ### Sessions sharing a global package -/

section Global

variable {ιI : Type} {I : ιI → Type}

/-- A program querying the interface `I`, as a program querying the right summand of `E ⊕ₒ I`;
its private coins stay private. -/
@[expose] def liftInr (program : ProbOracleComp I α) : ProbOracleComp (E ⊕ₒ I) α :=
  OracleComp.interpret (spec := probOracleSpec I)
    (sumHandler (fun n => OracleComp.query (spec := probOracleSpec (E ⊕ₒ I)) (Sum.inl n))
      fun i => ProbOracleComp.query (spec := E ⊕ₒ I) (Sum.inr i)) program

private theorem id_handle (i : ιI) (u : (Machine.id I).State) :
    ((Machine.id I).handle i).run u = (fun a => (a, u)) <$> ProbOracleComp.query (spec := I) i := by
  rw [← Machine.runFrom_query, Machine.runFrom_id]

/-- A relabelled program run against a package placed beside the forwarding package only reaches
the forwarding package, so it runs unchanged and leaves the state untouched. -/
theorem runFrom_par_id_liftInr (Q : Machine I E) (program : ProbOracleComp I α)
    (s : (par Q (Machine.id I)).State) :
    (par Q (Machine.id I)).runFrom (liftInr program) s = (fun a => (a, s)) <$> program := by
  rw [Machine.runFrom, liftInr, OracleComp.interpret_interpret]
  calc _ = (OracleComp.interpret (fun q => StateT.lift (OracleComp.query q)) program).run s := by
        refine congrArg (fun h => StateT.run (OracleComp.interpret h program) s)
          (funext fun q => ?_)
        cases q with
        | inl n =>
          simp only [OracleComp.interpret_query, Machine.handler, ProbOracleComp.sample,
            ProbComp.unifFin, OracleComp.sumHandler, OracleComp.substitute_query]
        | inr i =>
          funext s'
          change (par Q (Machine.id I)).runFrom (ProbOracleComp.query (spec := E ⊕ₒ I) (.inr i))
              s' = ProbOracleComp.query (spec := I) i >>= fun a =>
            pure ((a, s') : (E ⊕ₒ I) (.inr i) × (par Q (Machine.id I)).State)
          rw [Machine.runFrom_query, par_handle_inr, id_handle]
          exact (Functor.map_map _ _ _).trans (bind_pure_comp _ _).symm
    _ = _ := by rw [OracleComp.run_interpret_lift, OracleComp.interpret_query_eq_self]

/-- The sessions `P j` sharing the global package `G`, which the environment also queries
directly. -/
@[expose] def globalWorld {m : ℕ} (P : Fin m → Machine I E) (G : Machine OracleSpec.empty I) :
    Machine OracleSpec.empty (sessionSpec m E ⊕ₒ I) :=
  (par (parFin P) (Machine.id I)).comp G

/-- One session `Q` with the global package `G`, which the environment also queries directly. -/
@[expose] def eucWorld (Q : Machine I E) (G : Machine OracleSpec.empty I) :
    Machine OracleSpec.empty (E ⊕ₒ I) :=
  (par Q (Machine.id I)).comp G

/-- The reduction for the session `j₀` of `m` sessions sharing a global package: it runs the
packages `F j` of the sessions `j ≠ j₀` itself, routing their queries to the global package
through the right summand of its import, and forwards both the queries to the session `j₀` and the
direct queries to the global package. -/
@[expose] def globalReduction {m : ℕ} (j₀ : Fin m) (F : {j : Fin m // j ≠ j₀} → Machine I E) :
    Machine (E ⊕ₒ I) (sessionSpec m E ⊕ₒ I) where
  State := (j : Fin m) → (h : j ≠ j₀) → (F ⟨j, h⟩).State
  init := OracleComp.pi fun j =>
    if h : j = j₀ then pure fun h' => absurd h h' else (fun s (_ : j ≠ j₀) => s) <$> (F ⟨j, h⟩).init
  handle
    | .inl q, r =>
      if h : q.1 = j₀ then (fun a => (a, r)) <$> ProbOracleComp.query (Sum.inl q.2)
      else (fun x => (x.1, Function.update r q.1 fun _ => x.2)) <$>
        liftInr (E := E) (((F ⟨q.1, h⟩).handle q.2).run (r q.1 h))
    | .inr i, r => (fun a => (a, r)) <$> ProbOracleComp.query (Sum.inr i)

/-- The reduction forwards a query to the session `j₀`. -/
private theorem globalReduction_handle_inl_self {m : ℕ} (j₀ : Fin m)
    (F : {j : Fin m // j ≠ j₀} → Machine I E) (e : ιE) (r : (globalReduction j₀ F).State) :
    ((globalReduction j₀ F).handle (.inl (j₀, e))).run r =
      (fun (a : (E ⊕ₒ I) (.inl e)) =>
          ((a, r) : (sessionSpec m E ⊕ₒ I) (.inl (j₀, e)) × (globalReduction j₀ F).State)) <$>
        ProbOracleComp.query (spec := E ⊕ₒ I) (.inl e) :=
  dite_eq_left rfl

/-- The reduction answers a query to a session `j ≠ j₀` itself, on the state of that session,
routing the queries of that session to the global package. -/
private theorem globalReduction_handle_inl_of_ne {m : ℕ} {j₀ : Fin m}
    (F : {j : Fin m // j ≠ j₀} → Machine I E) {j : Fin m} (h : j ≠ j₀) (e : ιE)
    (r : (globalReduction j₀ F).State) :
    ((globalReduction j₀ F).handle (.inl (j, e))).run r =
      (fun x => ((x.1, Function.update r j fun _ => x.2) :
          (sessionSpec m E ⊕ₒ I) (.inl (j, e)) × (globalReduction j₀ F).State)) <$>
        liftInr (E := E) (((F ⟨j, h⟩).handle e).run (r j h)) :=
  dite_eq_right h

/-- The reduction forwards a direct query to the global package. -/
private theorem globalReduction_handle_inr {m : ℕ} (j₀ : Fin m)
    (F : {j : Fin m // j ≠ j₀} → Machine I E) (i : ιI) (r : (globalReduction j₀ F).State) :
    ((globalReduction j₀ F).handle (.inr i)).run r =
      (fun (a : (E ⊕ₒ I) (.inr i)) =>
          ((a, r) : (sessionSpec m E ⊕ₒ I) (.inr i) × (globalReduction j₀ F).State)) <$>
        ProbOracleComp.query (spec := E ⊕ₒ I) (.inr i) :=
  rfl

/-- State simulation on a composed outer machine `A.comp P` transports across right composition
with a closed package `G`. -/
private theorem eval_run_comp_right_of_represent {ιJ ιK : Type} {J : ιJ → Type} {K : ιK → Type}
    (A : Machine K J) (P : Machine I K) (M : Machine I J) (G : Machine OracleSpec.empty I)
    (rep : A.State → P.State → M.State)
    (hinit : (P.init.eval.bind fun sP => A.init.eval.bind fun sA => PMF.pure (rep sA sP)) =
      M.init.eval)
    (hstep : ∀ q sA sP, (M.handle q).run (rep sA sP) =
      (fun x => (x.1.1, rep x.1.2 x.2)) <$> P.runFrom ((A.handle q).run sA) sP)
    (prog : ProbOracleComp J α) :
    (((A.comp P).comp G).run prog).eval = ((M.comp G).run prog).eval := by
  refine eval_run_eq_of_represent ((A.comp P).comp G) (M.comp G)
    (fun s => (rep s.1.1 s.1.2, s.2)) ?_ ?_ prog
  · change PMF.map (fun s : (A.State × P.State) × G.State => (rep s.1.1 s.1.2, s.2))
        (ProbComp.eval (G.init >>= fun g =>
          (P.init >>= fun sP => A.init >>= fun sA => pure (sA, sP)) >>= fun s => pure (s, g))) =
      ProbComp.eval (G.init >>= fun g => M.init >>= fun s => pure (s, g))
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ← hinit, PMF.map_bind, PMF.bind_bind,
      PMF.pure_bind, PMF.pure_map]
  · intro q ⟨⟨sA, sP⟩, g⟩
    change PMF.map
        (fun x : J q × (A.State × P.State) × G.State => (x.1, rep x.2.1.1 x.2.1.2, x.2.2))
        (Machine.closeProgram (Equiv.prodAssoc _ _ _ <$>
          G.runFrom (Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP) g)).eval =
      (Machine.closeProgram (Equiv.prodAssoc _ _ _ <$>
        G.runFrom ((M.handle q).run (rep sA sP)) g)).eval
    rw [hstep q sA sP, Machine.runFrom_map, Machine.runFrom_map, Machine.closeProgram_map,
      Machine.closeProgram_map, Machine.closeProgram_map, Machine.closeProgram_map,
      ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map,
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl

/-- The reduction for the session `j₀`, running the sessions `j ≠ j₀` with `P j` and composed with
the single-session world of `P j₀`, behaves as the sessions `P` sharing the global package. -/
private theorem eval_run_globalReduction_comp_self {m : ℕ} (P : Fin m → Machine I E)
    (G : Machine OracleSpec.empty I) (j₀ : Fin m) (A : ProbOracleComp (sessionSpec m E ⊕ₒ I) α) :
    (((globalReduction j₀ fun i => P i.val).comp (eucWorld (P j₀) G)).run A).eval =
      ((globalWorld P G).run A).eval := by
  rw [eucWorld, Machine.run_comp, Machine.run_comp, ← Machine.link_comp, ← Machine.run_comp]
  let rep (r : (globalReduction j₀ fun i => P i.val).State)
      (s : (par (P j₀) (Machine.id I)).State) : (par (parFin P) (Machine.id I)).State :=
    (glue (β := fun j => (P j).State) r s.1, s.2)
  refine eval_run_comp_right_of_represent (globalReduction j₀ fun i => P i.val)
    (par (P j₀) (Machine.id I)) (par (parFin P) (Machine.id I)) G rep ?_ ?_ A
  · simp only [par, parFin, parFinDep, prodOfDep, Machine.id, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact eval_bind_pi_except (fun j => (P j).init) j₀ fun s => PMF.pure (s, PUnit.unit)
  · rintro (⟨j, e⟩ | i) r s
    · rw [par_handle_inl, parFin_handle]
      rcases eq_or_ne j j₀ with rfl | h
      · rw [globalReduction_handle_inl_self, Machine.runFrom_map, Machine.runFrom_query,
          par_handle_inl, Functor.map_map, Functor.map_map]
        simp only [rep, glue_self (β := fun j => (P j).State) r s.1,
          update_glue_self (β := fun j => (P j).State) r s.1, Functor.map_map]
        rfl
      · rw [globalReduction_handle_inl_of_ne _ h, Machine.runFrom_map, runFrom_par_id_liftInr,
          Functor.map_map, Functor.map_map]
        simp only [rep, glue_of_ne (β := fun j => (P j).State) r s.1 h,
          update_glue_of_ne (β := fun j => (P j).State) r s.1 h, Functor.map_map]
        rfl
    · rw [par_handle_inr, globalReduction_handle_inr, Machine.runFrom_map, Machine.runFrom_query,
        par_handle_inr, id_handle, Functor.map_map, Functor.map_map]
      rfl

/-- **Hybrid reduction with a global package.** The reduction for the session `j₀`, running the
sessions `j ≠ j₀` with `P j` and composed with the single-session world of `Q`, behaves as the
sessions `P` with the session `j₀` replaced by `Q`, sharing the global package. -/
theorem eval_run_globalReduction_comp {m : ℕ} (P : Fin m → Machine I E)
    (G : Machine OracleSpec.empty I) (j₀ : Fin m) (Q : Machine I E)
    (A : ProbOracleComp (sessionSpec m E ⊕ₒ I) α) :
    (((globalReduction j₀ fun i => P i.val).comp (eucWorld Q G)).run A).eval =
      ((globalWorld (Function.update P j₀ Q) G).run A).eval := by
  have hF : (fun i : {j : Fin m // j ≠ j₀} => P i.val) = fun i => Function.update P j₀ Q i.val :=
    funext fun i => (Function.update_of_ne i.property Q P).symm
  simpa only [Function.update_self, ← hF] using
    eval_run_globalReduction_comp_self (Function.update P j₀ Q) G j₀ A

/-- The single-session distinguisher of the hop at the session `j₀` with a global package: it runs
`A` against the reduction whose sessions below `j₀` are ideal and whose sessions above `j₀` are
real. -/
@[expose] def globalDistinguisher {m : ℕ} (real ideal : Fin m → Machine I E)
    (A : ProbOracleComp (sessionSpec m E ⊕ₒ I) Bool) (j₀ : Fin m) : ProbOracleComp (E ⊕ₒ I) Bool :=
  (globalReduction j₀ fun i => hybridFamily real ideal j₀.val i.val).link A

/-- **Hybrid hop with a global package.** Replacing the session `j₀` of the hybrid is exactly
distinguishing the single-session worlds of the real and the ideal package of that session. -/
theorem advantage_globalWorld_hybridFamily_succ {m : ℕ} (real ideal : Fin m → Machine I E)
    (G : Machine OracleSpec.empty I) (A : ProbOracleComp (sessionSpec m E ⊕ₒ I) Bool)
    (j₀ : Fin m) :
    advantage A (globalWorld (hybridFamily real ideal j₀.val) G)
        (globalWorld (hybridFamily real ideal (j₀.val + 1)) G) =
      advantage (globalDistinguisher real ideal A j₀) (eucWorld (real j₀) G)
        (eucWorld (ideal j₀) G) := by
  rw [globalDistinguisher, ← advantage_comp]
  exact advantage_congr
    (by rw [eval_run_globalReduction_comp _ G j₀ (real j₀), update_hybridFamily_real])
    (by rw [eval_run_globalReduction_comp _ G j₀ (ideal j₀), update_hybridFamily_ideal])

/-- **Hybrid bound with a global package.** The advantage in distinguishing `m` real sessions from
`m` ideal sessions sharing the global package `G` is at most the sum, over the sessions, of the
advantage of the single-session distinguisher of the hop at that session, which also has direct
access to `G`. -/
theorem advantage_globalWorld_le_sum {m : ℕ} (real ideal : Fin m → Machine I E)
    (G : Machine OracleSpec.empty I) (A : ProbOracleComp (sessionSpec m E ⊕ₒ I) Bool) :
    advantage A (globalWorld real G) (globalWorld ideal G) ≤
      ∑ j : Fin m, advantage (globalDistinguisher real ideal A j) (eucWorld (real j) G)
        (eucWorld (ideal j) G) := by
  have h := advantage_le_sum_range A (fun k => globalWorld (hybridFamily real ideal k) G) m
  simp only [hybridFamily_zero, hybridFamily_self, ← Fin.sum_univ_eq_sum_range] at h
  exact h.trans_eq
    (Finset.sum_congr rfl fun j _ => advantage_globalWorld_hybridFamily_succ real ideal G A j)

/-- The global-setup hybrid reduction for session `j₀` of `m` sessions, each with call budget `t`,
has call budget `m * t + 1`. -/
theorem isBounded_globalReduction {m : ℕ} (j₀ : Fin m)
    (F : {j : Fin m // j ≠ j₀} → Machine I E) {t : ℕ}
    (hF : ∀ j, (F j).IsBounded t) : (globalReduction j₀ F).IsBounded (m * t + 1) := by
  refine ⟨isCostBounded_exceptInit j₀ fun i => (hF i).1, fun q r => ?_⟩
  rcases q with ⟨j, e⟩ | i
  · rcases eq_or_ne j j₀ with rfl | h
    · rw [globalReduction_handle_inl_self]
      exact isBounded_map_query (Nat.le_add_left 1 _)
    · rw [globalReduction_handle_inl_of_ne F h]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((Machine.isQueryBounded_liftRightProgram E ((hF ⟨j, h⟩).2 e (r j h))).mono
          (Nat.le_succ_of_le (Nat.le_mul_of_pos_left t j₀.pos)))
  · rw [globalReduction_handle_inr]
    exact isBounded_map_query (Nat.le_add_left 1 _)

/-- The single-session distinguisher of hop `j₀` sharing a global package `G` has query budget
`m * t + 1 + qA * (m * t + 2)`. -/
theorem isQueryBounded_globalDistinguisher {m : ℕ} (real ideal : Fin m → Machine I E)
    {A : ProbOracleComp (sessionSpec m E ⊕ₒ I) Bool} (j₀ : Fin m) {t qA : ℕ}
    (hreal : ∀ j, (real j).IsBounded t) (hideal : ∀ j, (ideal j).IsBounded t)
    (hA : OracleComp.IsQueryBounded A qA) :
    OracleComp.IsQueryBounded (globalDistinguisher real ideal A j₀)
      (m * t + 1 + qA * (m * t + 2)) :=
  Machine.isQueryBounded_link (isBounded_globalReduction j₀ _ fun j =>
    isBounded_hybridFamily (E := fun _ => E) hreal hideal j.val) hA

end Global

end Cslib.Crypto.Protocols.SSP
