/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Lazy-vs-Eager Single-Draw Sampling for Stateful Oracle Handlers

Generic lazy-vs-eager single-draw pre-sampling rules for stateful PMF handlers run via
`Cslib.ProbOracleComp.runWith` (distinct from the stateless oracle pre-sampling in
`CslibFrontier.Languages.Probabilistic.Presample`).

## Main definitions

* `Cslib.ProbOracleComp.presampleRelate`: relational coupling pairing an oracle state `s` with a
  value recovered via `read s` (if already drawn) or freshly sampled from `dR`.

## Interface lemmas

* `Cslib.ProbOracleComp.presampleRelate_fst_eq`: every pair in the support of `presampleRelate`
  retains `s` in its first coordinate.
* `Cslib.ProbOracleComp.presample_pure_step`, `Cslib.ProbOracleComp.presample_draw_step`,
  `Cslib.ProbOracleComp.presample_indep_step`, `Cslib.ProbOracleComp.presample_map_indep`,
  `Cslib.ProbOracleComp.presample_coord_ne`, `Cslib.ProbOracleComp.presample_coord_self`:
  single-step pre-sampling helpers for pure `read`-preserving steps, single-draw recovery steps,
  general `read`-preserving transitions, mapped transitions, and per-coordinate slot updates on
  `ι → σ`.

## Main results

* `Cslib.ProbOracleComp.runWith_presample_state`: lifting a single-step pre-sampling commutation to
  full adaptive `ProbOracleComp` executions via `runWith`, retaining the final state.
* `Cslib.ProbOracleComp.runWith_presample`: output-marginal specialization projecting `Prod.fst`.
-/

public section

namespace Cslib.ProbOracleComp

open Probability

/-- Couple a handler state `s` with a single parameter drawn lazily from `dR` on first access,
recovering it via `read s` once recorded. -/
@[expose] noncomputable def presampleRelate {State R : Type} (dR : PMF R)
    (read : State → Option R) (s : State) : PMF (State × R) :=
  match read s with
  | none => dR.map (s, ·)
  | some r => PMF.pure (s, r)

/-- Every pair in the support of `presampleRelate d₀ read s` retains `s` in its first coordinate. -/
theorem presampleRelate_fst_eq {State R : Type} {d₀ : PMF R} {read : State → Option R}
    {s s' : State} {r : R} (hm : (s', r) ∈ (presampleRelate d₀ read s).support) : s' = s := by
  cases h : read s <;> simp only [presampleRelate, h, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
  · exact hm.choose_spec.2.1.symm
  · exact hm.1

/-- Shared lazy-vs-eager single-draw pre-sampling rule for stateful PMF handlers, retaining the
final state alongside the program's output. -/
theorem runWith_presample_state {Query α State R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (read : State → Option R) (s₀ : State) (h₀ : read s₀ = none)
    (hstep : ∀ q s,
      (step dR q s).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind fun p =>
        (step (PMF.pure p.2) q p.1).map fun (x : spec q × State) => (x.1, (x.2, p.2)))
    (prog : ProbOracleComp spec α) :
    ProbOracleComp.runWith (step dR) prog s₀ =
      dR.bind fun r => ProbOracleComp.runWith (step (PMF.pure r)) prog s₀ := by
  let f₂ : (q : Query) → StateT (State × R) PMF (spec q) :=
    fun q p => (step (PMF.pure p.2) q p.1).map fun x => (x.1, (x.2, p.2))
  have hproj := congrArg (PMF.map fun x : α × (State × R) => (x.1, x.2.1))
    (runWith_simulation (step dR) f₂ (presampleRelate dR read) hstep prog s₀)
  have hfst (s : State) : (presampleRelate dR read s).map Prod.fst = PMF.pure s := by
    cases h : read s
    · rw [presampleRelate, h, PMF.map_comp]
      exact PMF.map_const dR s
    · simp only [presampleRelate, h, PMF.pure_map]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    show ∀ p : α × State, (presampleRelate dR read p.2).map (fun x => (p.1, x.1)) = PMF.pure p
      from fun p => by
        simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map (p.1, ·)) (hfst p.2),
    PMF.bind_pure] at hproj
  rw [presampleRelate, h₀, PMF.bind_map] at hproj
  exact hproj.trans (congrArg dR.bind (funext fun r =>
    runWith_map_state_of_invariant f₂ (step (PMF.pure r)) Prod.fst (fun p => p.2 = r)
      (fun q p hp _ p' hm => by
        obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff ..).mp hm
        exact (Prod.mk.inj (Prod.mk.inj heq).2).2 ▸ hp)
      (fun q ⟨s, r'⟩ hp => hp ▸ (PMF.map_comp ..).trans (PMF.map_id _))
      prog (s₀, r) rfl))

/-- Shared lazy-vs-eager single-draw pre-sampling rule for stateful PMF handlers. -/
theorem runWith_presample {Query α State R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (read : State → Option R) (s₀ : State) (h₀ : read s₀ = none)
    (hstep : ∀ q s,
      (step dR q s).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind fun p =>
        (step (PMF.pure p.2) q p.1).map fun (x : spec q × State) => (x.1, (x.2, p.2)))
    (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (step dR) prog s₀).map Prod.fst =
      dR.bind fun r => (ProbOracleComp.runWith (step (PMF.pure r)) prog s₀).map Prod.fst := by
  rw [runWith_presample_state step dR read s₀ h₀ hstep prog, PMF.map_bind]

/-- Single-step pre-sampling helper for a general transition `m` whose support leaves `read`
invariant and whose switched handler commutes `r` out untouched. -/
theorem presample_indep_step {α State R : Type} {d₀ : PMF R} {read : State → Option R}
    {s : State} (m : PMF (α × State)) {g : State × R → PMF (α × (State × R))}
    (hread : ∀ a s', (a, s') ∈ m.support → read s' = read s)
    (hg : ∀ r, g (s, r) = m.map fun p => (p.1, (p.2, r))) :
    m.bind (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      (presampleRelate d₀ read s).bind g := by
  cases h : read s with
  | none =>
    rw [PMF.bind_congr_on_support m _ (fun p => d₀.map fun r => (p.1, p.2, r)) fun ⟨a, s'⟩ hm => by
        simp only [presampleRelate, hread a s' hm, h, pmf_norm]]
    simp only [presampleRelate, h, pmf_norm, hg, PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  | some r =>
    rw [PMF.bind_congr_on_support m _ (fun p => PMF.pure (p.1, p.2, r)) fun ⟨a, s'⟩ hm => by
        simp only [presampleRelate, hread a s' hm, h, pmf_norm]]
    simp only [presampleRelate, h, pmf_norm, hg, PMF.map, Function.comp_def]

/-- Single-step pre-sampling helper for pure transitions that leave `read` invariant. -/
theorem presample_pure_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {a : α} {s s' : State} {g : State × R → PMF (α × (State × R))}
    (hread : read s' = read s) (hg : ∀ r, g (s, r) = PMF.pure (a, (s', r))) :
    (PMF.pure (a, s')).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g :=
  presample_indep_step (PMF.pure (a, s'))
    (fun _ _ hm => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ hread)
    fun r => by rw [PMF.pure_map, hg r]

/-- Single-step pre-sampling helper for the unique step that draws from `dR` and records the
result so `read` recovers it. -/
theorem presample_draw_step {α State R : Type} {dR : PMF R} {read : State → Option R}
    {s : State} {out : R → α × State} {g : State × R → PMF (α × (State × R))}
    (hnone : read s = none) (hsome : ∀ r, read (out r).2 = some r)
    (hg : ∀ r, g (s, r) = PMF.pure ((out r).1, ((out r).2, r))) :
    (dR.map out).bind (fun p => (presampleRelate dR read p.2).map (p.1, ·)) =
      (presampleRelate dR read s).bind g := by
  simp only [presampleRelate, hnone, pmf_norm, hg]
  exact congrArg dR.bind (funext fun r => by simp only [hsome r, PMF.pure_map])

/-- Single-step pre-sampling helper for a mapped transition `m.map fun t => (res t, upd t s)`
whose update preserves `read s`. -/
theorem presample_map_indep {α τ State R : Type} {d₀ : PMF R}
    (read : State → Option R) {s : State} (m : PMF τ)
    (res : τ → α) (upd : τ → State → State)
    (hread : ∀ t, read (upd t s) = read s)
    {g : State × R → PMF (α × (State × R))}
    (hg : ∀ r, g (s, r) = (m.map fun t => (res t, upd t s)).map fun x => (x.1, (x.2, r))) :
    (m.map fun t => (res t, upd t s)).bind
        (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      (presampleRelate d₀ read s).bind g :=
  presample_indep_step _ (fun _ _ hm => by
    obtain ⟨t, _, heq⟩ := (PMF.mem_support_map_iff ..).mp hm
    exact (Prod.mk.inj heq).2 ▸ hread t) hg

/-- Updating coordinate `j ≠ j₀` of `ι → σ` preserves `fun st => read (st j₀)` and commutes with
single-draw pre-sampling at `j₀`. -/
theorem presample_coord_ne {α ι σ τ R : Type} [DecidableEq ι] {d₀ : PMF R}
    (read : σ → Option R) {j j₀ : ι} (hj : j ≠ j₀) (st : ι → σ)
    (m : PMF (α × τ)) (wrap : τ → σ)
    {g : (ι → σ) × R → PMF (α × ((ι → σ) × R))}
    (hg : ∀ r, g (st, r) =
      (m.map fun p => (p.1, Function.update st j (wrap p.2))).map fun x => (x.1, (x.2, r))) :
    (m.map fun p => (p.1, Function.update st j (wrap p.2))).bind
        (fun p => (presampleRelate d₀ (fun s => read (s j₀)) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (fun s => read (s j₀)) st).bind g :=
  presample_map_indep (fun (s : ι → σ) => read (s j₀)) m (fun p => p.1)
    (fun p s => Function.update s j (wrap p.2))
    (fun p => congrArg read (Function.update_of_ne (Ne.symm hj) (wrap p.2) st)) hg

/-- Lifting a single-slot pre-sampling step on `τ` into coordinate `j₀` of `ι → σ`, where
`proj : σ → τ` reads slot `j₀`, `wrap : τ → σ` writes it back, and `slotRead` agrees with
`read ∘ proj` on wrapped and arbitrary states. -/
theorem presample_coord_self {α ι σ τ R : Type} [DecidableEq ι] {d₀ : PMF R}
    (slotRead : σ → Option R) (read : τ → Option R) (proj : σ → τ) (wrap : τ → σ)
    (hwrap : ∀ t, slotRead (wrap t) = read t) (hproj : ∀ s, slotRead s = read (proj s))
    (j₀ : ι) (st : ι → σ) (f : PMF R → τ → PMF (α × τ))
    (hf : (f d₀ (proj (st j₀))).bind
        (fun p => (presampleRelate d₀ read p.2).map (p.1, ·)) =
      (presampleRelate d₀ read (proj (st j₀))).bind fun p =>
        (f (PMF.pure p.2) p.1).map fun x => (x.1, (x.2, p.2))) :
    ((f d₀ (proj (st j₀))).map fun p =>
        (p.1, Function.update st j₀ (wrap p.2))).bind
        (fun p => (presampleRelate d₀ (fun s => slotRead (s j₀)) p.2).map (p.1, ·)) =
      (presampleRelate d₀ (fun s => slotRead (s j₀)) st).bind fun p =>
        ((f (PMF.pure p.2) (proj (p.1 j₀))).map fun q =>
            (q.1, Function.update p.1 j₀ (wrap q.2))).map
          fun x => (x.1, (x.2, p.2)) := by
  have hrel (s' : τ) :
      presampleRelate d₀ (fun s => slotRead (s j₀)) (Function.update st j₀ (wrap s')) =
        (presampleRelate d₀ read s').map fun y => (Function.update st j₀ (wrap y.1), y.2) := by
    simp only [presampleRelate, Function.update_self, hwrap]
    cases read s' <;> simp only [pmf_norm]
  have hst : presampleRelate d₀ (fun s => slotRead (s j₀)) st =
      (presampleRelate d₀ read (proj (st j₀))).map fun y => (st, y.2) := by
    simp only [presampleRelate, hproj]
    cases read (proj (st j₀)) <;> simp only [pmf_norm]
  simpa only [pmf_norm, hrel, hst] using
    (congrArg (PMF.map fun z : α × τ × R =>
        (z.1, (Function.update st j₀ (wrap z.2.1), z.2.2))) hf).trans <| by
      simp only [PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨s', r⟩ hm => by
        obtain rfl := presampleRelate_fst_eq hm
        simp only [pmf_norm]

end Cslib.ProbOracleComp
