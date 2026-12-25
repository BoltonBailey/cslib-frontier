/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete approximate state-kernel intertwining, UC bounds, and sharpness

`CslibFrontier.Crypto.Protocols.UC.KernelIntertwine` proves exact (`0`-error) state-kernel
intertwining over an invariant `Inv`, and
`CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete` proves concrete `q * ε` closeness
along a deterministic state projection `rep : M₁.State → M₂.State`. This module unifies and
generalizes both to **heterogeneous-state approximate `δ`-close kernels**
`K : M₁.State → PMF M₂.State` along a preserved invariant `Inv : M₁.State → Prop`:

* **Approximate `δ`-kernel intertwining (`Machine.closeTo_closeEval_runFrom_kernel`,
  `Machine.closeTo_eval_run_kernel`):** if `M₁.init.eval.bind K` is `ε₀`-close to `M₂.init.eval`,
  `Inv` holds on `M₁.init.eval.support` and is preserved by `M₁.handle`, and every `M₁` activation
  followed by `K` is `δ`-close to `K` followed by `M₂` along `Inv`, then every program making at
  most `N` external queries (`ProbOracleComp.IsQueryBounded`) achieves concrete `CloseTo` distance
  `ε₀ + N * δ` (private random samples cost `0`).
* **Concrete `Game.IndistinguishableWithin` and UC emulation transfers:** exact `0`-error kernels
  lift to `Game.IndistinguishableWithin` over arbitrary `{Resource : Type*}` and arbitrary `Within`
  without query bounds (`kernel_exact_indistinguishableWithin`,
  `kernel_ucDummy_exact_indistinguishableWithin`) and to `EmulatesDummyWithin` with `0` error
  (`emulatesDummyWithin_of_kernel_eq`), while approximate `δ`-close kernels lift to
  `kernel_indistinguishableWithin` (`ε₀ κ + q * δ κ`), `kernel_ucDummy_indistinguishableWithin`
  under `ucWithinCalls`, `kernel_ucGame_indistinguishableWithin` under `ucAbsorbBound`, and
  `emulatesDummyWithin_of_kernel_closeTo`.
* **Sharpness separations:** `kernelAmpLeft` (`State := Unit`) and `kernelAmpRight L`
  (`State := Fin (2 ^ L)`) share an exact `0`-close initial kernel `kernelAmpKernel L` and
  `(1 / 2 ^ L)`-close step kernel, yet the `q`-query distinguisher `kernelAmpDist q` attains exact
  advantage `1 - (1 - 1 / 2 ^ L) ^ q` (`advantage_kernelAmp_eq`), matching the `q * δ` scaling of
  `kernel_indistinguishableWithin` at `L = 1, q = 2` (`3 / 4 > 1 / 2`) and `L = 2, q = 3`
  (`37 / 64 > 1 / 2`). Two `1`-query separations (`advantage_kernelMismatch_eq_one`,
  `advantage_kernelInitMismatch_eq_one`) show that neither initial alignment nor step alignment can
  be dropped.

## Model and scope

All UC transfers operate in `cslib-frontier`'s statistical, unbounded-local-computation,
call-bounded, static-corruption, pull-only UC port model (#6043, #11047). Machine-level query
bounds use `ProbOracleComp.IsQueryBounded` (charging `1` per external query and `0` per private
sample), while UC environment bounds use `ucWithinCalls` (`OracleComp.IsQueryBounded`, charging `1`
per external query and `1` per private sample) and `EmulatesDummyWithin`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.kernelAmpLeft`, `Cslib.Crypto.Protocols.UC.kernelAmpRight`,
  `Cslib.Crypto.Protocols.UC.kernelAmpKernel`, `Cslib.Crypto.Protocols.UC.kernelAmpDist`:
  heterogeneous-state amplification witness and `q`-query distinguisher.
* `Cslib.Crypto.Protocols.UC.kernelMismatchRight`,
  `Cslib.Crypto.Protocols.UC.kernelInitMismatchRight`: `1`-query kernel-mismatch witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.closeTo_closeEval_runFrom_kernel`,
  `Cslib.Crypto.Protocols.UC.Machine.closeTo_eval_run_kernel`,
  `Cslib.Crypto.Protocols.UC.Machine.mem_runFrom_map_fst`,
  `Cslib.Crypto.Protocols.UC.Machine.comp_step_map`: invariant-guarded approximate `δ`-kernel
  intertwining bounds (`N * δ`, `ε₀ + N * δ`) and `runFrom` output/state mapping lemmas.
* `Cslib.Crypto.Protocols.UC.kernel_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.kernel_indistinguishableWithin`: exact (`0`-error, arbitrary `Within`)
  and approximate (`ε₀ κ + q * δ κ`) machine `Game.IndistinguishableWithin` transfers.
* `Cslib.Crypto.Protocols.UC.closeTo_closeEval_corruptRouter_kernel`: static-corruption routing
  preserves `δ`-approximate kernel intertwining.
* `Cslib.Crypto.Protocols.UC.kernel_ucDummy_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.kernel_ucDummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.kernel_ucGame_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_of_kernel_eq`,
  `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_of_kernel_closeTo`: concrete UC `Game` and
  `EmulatesDummyWithin` kernel transfers.
* `Cslib.Crypto.Protocols.UC.advantage_kernelAmp_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_kernelMismatch_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_kernelInitMismatch_eq_one`: exact sharpness separations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework whose
  machines and static-corruption routing this library models. The approximate kernel bounds and
  sharpness witnesses here are original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Approximate `δ`-kernel intertwining for closed machines -/

namespace Machine

variable {ιE : Type} {E : ιE → Type} {α : Type}

theorem closeTo_closeEval_runFrom_kernel (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₁.State → Prop) (K : M₁.State → PMF M₂.State) {δ : ℝ≥0∞}
    (step : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      CloseTo
        ((closeEval ((M₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁).bind fun s₂ => closeEval ((M₂.handle q).run s₂)) δ)
    (keep : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      ∀ y ∈ (closeEval ((M₁.handle q).run s₁)).support, Inv y.2)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : prog.IsQueryBounded N)
    (s₁ : M₁.State) (hs : Inv s₁) :
    CloseTo
      ((closeEval (M₁.runFrom prog s₁)).bind fun y => (K y.2).map (y.1, ·))
      ((K s₁).bind fun s₂ => closeEval (M₂.runFrom prog s₂))
      (N * δ) := by
  have h := OracleComp.closeTo_run_interpret_simulation_of_invariant
    (Sum.elim (fun _ => 0) fun _ => 1)
    (fun q t => (closeProgram (M₁.handler q t)).eval)
    (fun q t => (closeProgram (M₂.handler q t)).eval)
    K Inv δ (fun q t ht a s' hx => ?_) (fun q t ht => ?_) prog hN s₁ hs
  · simpa only [closeEval_runFrom_eq_interpret] using h
  · rcases q with k | q
    · change (a, s') ∈ (closeEval ((M₁.handler (.inl k)).run t)).support at hx
      supp_cases hx [closeEval_handler_coin M₁]
      exact ht
    · exact keep q t ht (a, s') hx
  · rcases q with k | q
    · have hcomm :
          ((closeEval ((M₁.handler (.inl k)).run t)).bind fun y => (K y.2).map (y.1, ·)) =
            (K t).bind fun s₂ => closeEval ((M₂.handler (.inl k)).run s₂) := by
        simp only [closeEval_handler_coin M₁, closeEval_handler_coin M₂, pmf_norm]
        pmf_swap
      simp only [Sum.elim_inl, Nat.cast_zero, zero_mul]
      exact hcomm ▸ CloseTo.refl _
    · simp only [Sum.elim_inr, Nat.cast_one, one_mul]
      exact step q t ht

/-- **Approximate `δ`-kernel intertwining for `Machine.run`.** If in addition `M₁.init.eval.bind K`
is `ε₀`-close to `M₂.init.eval` (`hinit`) and every supported initial state of `M₁` satisfies `Inv`
(`hinitInv`), then any `N`-query-bounded program has `ε₀ + N * δ`-close outcome distributions on
`M₁` and `M₂`. -/
theorem closeTo_eval_run_kernel (M₁ M₂ : Machine OracleSpec.empty E)
    (Inv : M₁.State → Prop) (K : M₁.State → PMF M₂.State) {ε₀ δ : ℝ≥0∞}
    (hinit : CloseTo (M₁.init.eval.bind K) M₂.init.eval ε₀)
    (hinitInv : ∀ s₁ ∈ M₁.init.eval.support, Inv s₁)
    (step : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      CloseTo
        ((closeEval ((M₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁).bind fun s₂ => closeEval ((M₂.handle q).run s₂)) δ)
    (keep : ∀ (q : ιE) (s₁ : M₁.State), Inv s₁ →
      ∀ y ∈ (closeEval ((M₁.handle q).run s₁)).support, Inv y.2)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : prog.IsQueryBounded N) :
    CloseTo (M₁.run prog).eval (M₂.run prog).eval (ε₀ + N * δ) := by
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval, add_comm]
  have hm : ∀ s₁,
      ((closeEval (M₁.runFrom prog s₁)).bind fun y => (K y.2).map (y.1, ·)).map Prod.fst =
        (closeEval (M₁.runFrom prog s₁)).map Prod.fst := fun s₁ => by
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const]
  have h₁ : CloseTo
      (M₁.init.eval.bind fun s₁ => (closeEval (M₁.runFrom prog s₁)).map Prod.fst)
      ((M₁.init.eval.bind K).bind fun s₂ => (closeEval (M₂.runFrom prog s₂)).map Prod.fst)
      (N * δ) := by
    rw [PMF.bind_bind]
    refine CloseTo.bind_right M₁.init.eval fun s₁ hs₁ => ?_
    have hrun := (closeTo_closeEval_runFrom_kernel M₁ M₂ Inv K step keep hN s₁
      (hinitInv s₁ hs₁)).map Prod.fst
    rw [hm s₁, PMF.map_bind] at hrun
    exact hrun
  have h₂ := hinit.bind_left fun s₂ => (closeEval (M₂.runFrom prog s₂)).map Prod.fst
  exact h₁.trans h₂

/-- Mapping the first component of a `ProbOracleComp` result preserves state trajectories in the
closed support of `Machine.runFrom`. -/
theorem mem_runFrom_map_fst {ι R1 R2 S : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (g : R1 → R2) (p : ProbOracleComp E (R1 × S))
    (sub : M.State) {r2 : R2} {s' : S} {sub' : M.State}
    (h : ((r2, s'), sub') ∈
      (closeEval (M.runFrom ((fun a => (g a.1, a.2)) <$> p) sub)).support) :
    ∃ r1, ((r1, s'), sub') ∈ (closeEval (M.runFrom p sub)).support := by
  rw [runFrom_map, closeEval_map, PMF.mem_support_map_iff] at h
  obtain ⟨⟨⟨r1, s0⟩, sub0⟩, hm, heq⟩ := h
  cases heq
  exact ⟨r1, hm⟩

/-- Post-composing a program's second output component with `f` commutes through `closeEval` and
`Equiv.prodAssoc` via a single-state deterministic pushforward. -/
theorem comp_step_map {ι R S1 S2 : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (f : S1 → S2)
    {p1 : ProbOracleComp E (R × S1)} {p2 : ProbOracleComp E (R × S2)}
    (hp : p2 = Prod.map _root_.id f <$> p1) (sub : M.State) :
    (closeEval (Equiv.prodAssoc R S1 M.State <$> M.runFrom p1 sub)).bind
        (fun (r, s₁, sub') => (PMF.pure (f s₁, sub')).map (r, ·)) =
      closeEval (Equiv.prodAssoc R S2 M.State <$> M.runFrom p2 sub) := by
  rw [hp, runFrom_map, closeEval_map, closeEval_map, closeEval_map]
  simp only [PMF.pure_map, PMF.map_comp]
  change PMF.map _ (PMF.map _ _) = _
  rw [PMF.map_comp]
  rfl

end Machine

/-! ### Concrete `Game.IndistinguishableWithin` and UC emulation transfers -/

/-- **Exact (`0`-error) kernel intertwining as `Game.IndistinguishableWithin`:** over arbitrary
`{Resource : Type*}` and arbitrary admissibility predicate `Within`, two closed machine families
related by an exact state kernel `K` on an invariant `Inv` have advantage `0` for every
distinguisher with no query bound. -/
theorem kernel_exact_indistinguishableWithin {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : ℕ → Machine OracleSpec.empty E)
    (Inv : ∀ κ, (M₁ κ).State → Prop) (K : ∀ κ, (M₁ κ).State → PMF (M₂ κ).State)
    (init : ∀ κ, (M₁ κ).init.eval.bind (K κ) = (M₂ κ).init.eval)
    (hinitInv : ∀ κ, ∀ s₁ ∈ (M₁ κ).init.eval.support, Inv κ s₁)
    (step : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      ((Machine.closeEval (((M₁ κ).handle q).run s₁)).bind fun y => (K κ y.2).map (y.1, ·)) =
        (K κ s₁).bind fun s₂ => Machine.closeEval (((M₂ κ).handle q).run s₂))
    (keep : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      ∀ y ∈ (Machine.closeEval (((M₁ κ).handle q).run s₁)).support, Inv κ y.2)
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbOracleComp E Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp E Bool) κ => ((M₁ κ).run (D κ)).eval)
      (fun D κ => ((M₂ κ).run (D κ)).eval) Within (fun _ _ => 0) := fun κ _ D _ => by
  dsimp only
  rw [← Machine.eval_run_eq_of_kernel (M₂ κ) (M₁ κ) (Inv κ) (K κ)
    (fun q s₁ hs => (step κ q s₁ hs).symm) (keep κ) (init κ).symm (hinitInv κ) (D κ)]
  simp

/-- **Approximate `δ`-kernel intertwining as `Game.IndistinguishableWithin`:** for Boolean
distinguishers making at most `q` external queries (`ProbOracleComp.IsQueryBounded`),
`Machine.closeTo_eval_run_kernel` yields concrete advantage bound `ε₀ κ + q * δ κ`. -/
theorem kernel_indistinguishableWithin {ιE : Type} {E : ιE → Type}
    (M₁ M₂ : ℕ → Machine OracleSpec.empty E)
    (Inv : ∀ κ, (M₁ κ).State → Prop) (K : ∀ κ, (M₁ κ).State → PMF (M₂ κ).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ, CloseTo ((M₁ κ).init.eval.bind (K κ)) (M₂ κ).init.eval (ε₀ κ))
    (hinitInv : ∀ κ, ∀ s₁ ∈ (M₁ κ).init.eval.support, Inv κ s₁)
    (step : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      CloseTo
        ((Machine.closeEval (((M₁ κ).handle q).run s₁)).bind fun y => (K κ y.2).map (y.1, ·))
        ((K κ s₁).bind fun s₂ => Machine.closeEval (((M₂ κ).handle q).run s₂)) (δ κ))
    (keep : ∀ κ (q : ιE) (s₁ : (M₁ κ).State), Inv κ s₁ →
      ∀ y ∈ (Machine.closeEval (((M₁ κ).handle q).run s₁)).support, Inv κ y.2) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp E Bool) κ => ((M₁ κ).run (D κ)).eval)
      (fun D κ => ((M₂ κ).run (D κ)).eval)
      (fun κ q (D : ℕ → ProbOracleComp E Bool) => (D κ).IsQueryBounded q)
      (fun κ q => ε₀ κ + q * δ κ) := fun κ q D hD => by
  have h := Machine.closeTo_eval_run_kernel (M₁ κ) (M₂ κ) (Inv κ) (K κ) (hinit κ)
    (hinitInv κ) (step κ) (keep κ) hD
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using h)

section Protocols

variable {n : ℕ} {In Out NetQ NetR : Type}

private theorem closeEval_corruptRouter_inl_mem (C : Finset (Fin n))
    (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    {i : Fin n} (hi : i ∈ C) (x : In) (s : P.State) :
    Machine.closeEval (((corruptRouter C P).handle (.inl (i, x))).run s) =
      PMF.pure (none, s) := by
  uc_norm [corruptRouter_handle_inl_of_mem C P hi]

private theorem keep_corruptRouter_of_keep (C : Finset (Fin n))
    (P₁ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (Inv : P₁.State → Prop)
    (keep : ∀ q (s₁ : P₁.State), Inv s₁ →
      ∀ y ∈ (Machine.closeEval ((P₁.handle q).run s₁)).support, Inv y.2)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s₁ : P₁.State) (hs : Inv s₁)
    {y : protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) q × P₁.State}
    (hy : y ∈ (Machine.closeEval (((corruptRouter C P₁).handle q).run s₁)).support) :
    Inv y.2 := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · uc_norm [closeEval_corruptRouter_inl_mem C P₁ hi] at hy
      exact (PMF.mem_support_pure_iff _ _).mp hy ▸ hs
    · uc_norm [corruptRouter_handle_inl_of_notMem C P₁ hi] at hy
      exact keep (.inl (i, x)) s₁ hs ⟨y.1, y.2⟩ hy
  · by_cases hi : i ∈ C
    · uc_norm [closeEval_corruptRouter_inr_inl_mem C P₁ hi] at hy
      rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨r, hr, rfl⟩
      exact keep _ s₁ hs r hr
    · uc_norm [closeEval_corruptRouter_inr_inl_notMem C P₁ hi] at hy
      exact (PMF.mem_support_pure_iff _ _).mp hy ▸ hs
  · uc_norm [closeEval_corruptRouter_inr_inr C P₁ q] at hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨r, hr, rfl⟩
    exact keep _ s₁ hs r hr

private theorem corruptRouter_kernel_pure (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (K : P₁.State → PMF P₂.State) (s₁ : P₁.State)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ)
    (x : protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) q)
    (hL : Machine.closeEval (((corruptRouter C P₁).handle q).run s₁) = PMF.pure (x, s₁))
    (hR : ∀ s₂, Machine.closeEval (((corruptRouter C P₂).handle q).run s₂) = PMF.pure (x, s₂)) :
    ((Machine.closeEval (((corruptRouter C P₁).handle q).run s₁)).bind
        fun y => (K y.2).map (y.1, ·)) =
      (K s₁).bind fun s₂ => Machine.closeEval (((corruptRouter C P₂).handle q).run s₂) := by
  uc_norm! [hL, hR]

private theorem corruptRouter_kernel_map (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (K : P₁.State → PMF P₂.State) (s₁ : P₁.State)
    (q' : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (q : (Fin n × In) ⊕ NetQ)
    (f : protocolSpec n In Out NetQ NetR q →
      protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) q')
    (hL : Machine.closeEval (((corruptRouter C P₁).handle q').run s₁) =
      (Machine.closeEval ((P₁.handle q).run s₁)).map fun p => (f p.1, p.2))
    (hR : ∀ s₂, Machine.closeEval (((corruptRouter C P₂).handle q').run s₂) =
      (Machine.closeEval ((P₂.handle q).run s₂)).map fun p => (f p.1, p.2)) :
    (((Machine.closeEval (((corruptRouter C P₁).handle q').run s₁)).bind
        fun y => (K y.2).map (y.1, ·)) =
      ((Machine.closeEval ((P₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·)).map
        fun p => (f p.1, p.2)) ∧
      (((K s₁).bind fun s₂ => Machine.closeEval (((corruptRouter C P₂).handle q').run s₂)) =
        ((K s₁).bind fun s₂ => Machine.closeEval ((P₂.handle q).run s₂)).map
          fun p => (f p.1, p.2)) :=
  ⟨by uc_norm! [hL], by uc_norm! [hR]⟩

/-- Static-corruption routing `corruptRouter C` preserves approximate `δ`-kernel intertwining. -/
theorem closeTo_closeEval_corruptRouter_kernel (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (Inv : P₁.State → Prop) (K : P₁.State → PMF P₂.State) {δ : ℝ≥0∞}
    (step : ∀ q (s₁ : P₁.State), Inv s₁ →
      CloseTo
        ((Machine.closeEval ((P₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·))
        ((K s₁).bind fun s₂ => Machine.closeEval ((P₂.handle q).run s₂)) δ)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s₁ : P₁.State) (hs : Inv s₁) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle q).run s₁)).bind
        fun y => (K y.2).map (y.1, ·))
      ((K s₁).bind fun s₂ => Machine.closeEval (((corruptRouter C P₂).handle q).run s₂)) δ := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_kernel_pure C P₁ P₂ K s₁ (.inl (i, x)) none
        (closeEval_corruptRouter_inl_mem C P₁ hi x s₁)
        (fun s₂ => closeEval_corruptRouter_inl_mem C P₂ hi x s₂)]
      exact (CloseTo.refl _).mono zero_le
    · uc_norm [corruptRouter_handle_inl_of_notMem C _ hi]
      exact step _ s₁ hs
  · by_cases hi : i ∈ C
    · obtain ⟨hL, hR⟩ := corruptRouter_kernel_map C P₁ P₂ K s₁ (.inr (.inl (i, x))) (.inl (i, x))
        (Sum.inl (β := NetR)) (closeEval_corruptRouter_inr_inl_mem C P₁ hi x s₁)
        (fun s₂ => closeEval_corruptRouter_inr_inl_mem C P₂ hi x s₂)
      exact hL.symm ▸ hR.symm ▸ (step (.inl (i, x)) s₁ hs).map _
    · rw [corruptRouter_kernel_pure C P₁ P₂ K s₁ (.inr (.inl (i, x))) (Sum.inl none)
        (closeEval_corruptRouter_inr_inl_notMem C P₁ hi x s₁)
        (fun s₂ => closeEval_corruptRouter_inr_inl_notMem C P₂ hi x s₂)]
      exact (CloseTo.refl _).mono zero_le
  · obtain ⟨hL, hR⟩ := corruptRouter_kernel_map C P₁ P₂ K s₁ (.inr (.inr q)) (.inr q)
      (Sum.inr (α := Option Out)) (closeEval_corruptRouter_inr_inr C P₁ q s₁)
      (fun s₂ => closeEval_corruptRouter_inr_inr C P₂ q s₂)
    exact hL.symm ▸ hR.symm ▸ (step (.inr q) s₁ hs).map _

private theorem eq_closeEval_corruptRouter_kernel (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (Inv : P₁.State → Prop) (K : P₁.State → PMF P₂.State)
    (step : ∀ q (s₁ : P₁.State), Inv s₁ →
      ((Machine.closeEval ((P₁.handle q).run s₁)).bind fun y => (K y.2).map (y.1, ·)) =
        (K s₁).bind fun s₂ => Machine.closeEval ((P₂.handle q).run s₂))
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s₁ : P₁.State) (hs : Inv s₁) :
    ((Machine.closeEval (((corruptRouter C P₁).handle q).run s₁)).bind
        fun y => (K y.2).map (y.1, ·)) =
      (K s₁).bind fun s₂ => Machine.closeEval (((corruptRouter C P₂).handle q).run s₂) :=
  eq_of_closeTo_zero <| closeTo_closeEval_corruptRouter_kernel C P₁ P₂ Inv K
    (fun q' s₁' hs' => step q' s₁' hs' ▸ CloseTo.refl _) q s₁ hs

/-- **Exact (`0`-error) UC dummy-adversary `Game.IndistinguishableWithin` transfer:** protocols
related by an exact state kernel on an invariant `Inv` are `0`-indistinguishable in `ucDummyGame`
against arbitrary `{Resource : Type*}` and arbitrary `Within`, with no query bound. -/
theorem kernel_ucDummy_exact_indistinguishableWithin {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    (init : ∀ κ C, (π₁ κ C).init.eval.bind (K κ C) = (π₂ κ C).init.eval)
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·)) =
        (K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2)
    {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) → Prop) :
    Game.IndistinguishableWithin (ucDummyGame π₁) (ucDummyGame π₂)
      Within (fun _ _ => 0) := fun κ _ test _ => by
  have heq := Machine.eval_run_eq_of_kernel
    (corruptRouter test.corrupted (π₂ κ test.corrupted))
    (corruptRouter test.corrupted (π₁ κ test.corrupted))
    (Inv κ test.corrupted) (K κ test.corrupted)
    (fun q s₁ hs => (eq_closeEval_corruptRouter_kernel test.corrupted (π₁ κ test.corrupted)
      (π₂ κ test.corrupted) (Inv κ test.corrupted) (K κ test.corrupted)
      (step κ test.corrupted) q s₁ hs).symm)
    (fun q s₁ hs y hy => keep_corruptRouter_of_keep test.corrupted (π₁ κ test.corrupted)
      (Inv κ test.corrupted) (keep κ test.corrupted) q s₁ hs hy)
    (init κ test.corrupted).symm (hinitInv κ test.corrupted) (test.env κ test.aux)
  rw [ucDummyGame, ucDummyGame, ucGame, ucGame, exec_dummyAdversary, exec_dummyAdversary, heq]
  simp

/-- **Exact (`0`-error) UC `EmulatesDummyWithin` realization from a state kernel:** the dummy
adversary serves as its own `1`-call simulator with error `0`. -/
theorem emulatesDummyWithin_of_kernel_eq {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    (init : ∀ κ C, (π₁ κ C).init.eval.bind (K κ C) = (π₂ κ C).init.eval)
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·)) =
        (K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2) :
    EmulatesDummyWithin π₁ π₂ 1 (fun _ _ => 0) :=
  emulatesDummyWithin_of_game (dummyAdversary_polyBounded n _ _)
    (kernel_ucDummy_exact_indistinguishableWithin Inv K init hinitInv step keep ucWithinCalls)

/-- **Concrete `ucWithinCalls` UC dummy-adversary kernel transfer:** protocols with `ε₀ κ`-close
initial states and `δ κ`-close activations along invariant `Inv` and kernel `K` achieve
`ε₀ κ + qZ * δ κ` advantage under `ucWithinCalls`. -/
theorem kernel_ucDummy_indistinguishableWithin {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.bind (K κ C)) (π₂ κ C).init.eval (ε₀ κ))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      CloseTo
        ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
        ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) (δ κ))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2) :
    Game.IndistinguishableWithin (ucDummyGame π₁) (ucDummyGame π₂)
      ucWithinCalls (fun κ qZ => ε₀ κ + qZ * δ κ) := fun κ qZ test hZ => by
  have hN : ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
    hZ.of_le fun q => by cases q <;> simp
  rw [ucDummyGame, ucDummyGame, ucGame, ucGame, exec_dummyAdversary, exec_dummyAdversary]
  exact kernel_indistinguishableWithin
    (fun κ' => corruptRouter test.corrupted (π₁ κ' test.corrupted))
    (fun κ' => corruptRouter test.corrupted (π₂ κ' test.corrupted))
    (fun κ' => Inv κ' test.corrupted) (fun κ' => K κ' test.corrupted)
    (fun κ' => hinit κ' test.corrupted) (fun κ' => hinitInv κ' test.corrupted)
    (fun κ' => closeTo_closeEval_corruptRouter_kernel test.corrupted
      (π₁ κ' test.corrupted) (π₂ κ' test.corrupted)
      (Inv κ' test.corrupted) (K κ' test.corrupted) (step κ' test.corrupted))
    (fun κ' q s₁ hs y hy => keep_corruptRouter_of_keep test.corrupted (π₁ κ' test.corrupted)
      (Inv κ' test.corrupted) (keep κ' test.corrupted) q s₁ hs hy)
    κ qZ (fun κ' => test.env κ' test.aux) hN

/-- **Concrete `ucWithinCalls` UC general-adversary kernel transfer:** for any adversary `A` with
per-activation call budget `qA κ`, `ucGame π₁ A` and `ucGame π₂ A` are indistinguishable within
`ε₀ κ + ucAbsorbBound qZ (qA κ) * δ κ` under `ucWithinCalls`. -/
theorem kernel_ucGame_indistinguishableWithin {π₁ π₂ : Protocol n In Out NetQ NetR}
    {AdvQ AdvR : Type}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.bind (K κ C)) (π₂ κ C).init.eval (ε₀ κ))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      CloseTo
        ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
        ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) (δ κ))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) {qA : ℕ → ℕ}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    Game.IndistinguishableWithin (ucGame π₁ A) (ucGame π₂ A)
      ucWithinCalls (fun κ qZ => ε₀ κ + ucAbsorbBound qZ (qA κ) * δ κ) := by
  intro κ qZ test hZ
  have hreal := kernel_ucDummy_indistinguishableWithin Inv K hinit hinitInv step keep κ
    (ucAbsorbBound qZ (qA κ)) ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩
    (Machine.isQueryBounded_link
      (Machine.isBounded_liftRight (partySpec n In Out) (hA κ test.corrupted)) hZ)
  dsimp only [ucDummyGame, ucGame] at hreal
  rw [ucGame, ucGame, exec_eq_exec_dummy π₁, exec_eq_exec_dummy π₂]
  exact hreal

/-- **Concrete `EmulatesDummyWithin` from approximate `δ`-kernel intertwining:** in the statistical,
call-bounded port model (#6043, #11047), `π₁` realizes `π₂` with `dummyAdversary` (`1` call) and
concrete distinguishing loss `ε₀ κ + pZ.eval κ * δ κ`. -/
theorem emulatesDummyWithin_of_kernel_closeTo {π₁ π₂ : Protocol n In Out NetQ NetR}
    (Inv : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → Prop)
    (K : ∀ κ (C : Finset (Fin n)), (π₁ κ C).State → PMF (π₂ κ C).State)
    {ε₀ δ : ℕ → ℝ≥0}
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.bind (K κ C)) (π₂ κ C).init.eval (ε₀ κ))
    (hinitInv : ∀ κ C, ∀ s₁ ∈ (π₁ κ C).init.eval.support, Inv κ C s₁)
    (step : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      CloseTo
        ((Machine.closeEval (((π₁ κ C).handle q).run s₁)).bind fun y => (K κ C y.2).map (y.1, ·))
        ((K κ C s₁).bind fun s₂ => Machine.closeEval (((π₂ κ C).handle q).run s₂)) (δ κ))
    (keep : ∀ κ C q (s₁ : (π₁ κ C).State), Inv κ C s₁ →
      ∀ y ∈ (Machine.closeEval (((π₁ κ C).handle q).run s₁)).support, Inv κ C y.2) :
    EmulatesDummyWithin π₁ π₂ 1 (fun pZ κ => ε₀ κ + pZ.eval κ * δ κ) :=
  emulatesDummyWithin_of_game (dummyAdversary_polyBounded n _ _)
    (kernel_ucDummy_indistinguishableWithin Inv K hinit hinitInv step keep)

end Protocols

/-! ### Minimal-query concrete sharpness separations -/

section Sharpness

private instance (L : ℕ) : NeZero (2 ^ L) := ⟨pow_ne_zero L (by decide)⟩

/-- Deterministic single-state machine (`State := Unit`) returning `false` on every query. -/
@[expose] def kernelAmpLeft : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Unit
  init := pure ()
  handle _ s := pure (false, s)

/-- Heterogeneous-state probabilistic machine (`State := Fin (2 ^ L)`) that pre-samples a fresh
uniform state at initialization and on every query, outputting `decide (s = 0)`. -/
@[expose] noncomputable def kernelAmpRight (L : ℕ) :
    Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Fin (2 ^ L)
  init := ProbComp.uniform (Fin (2 ^ L))
  handle _ s := do
    let next ← ProbOracleComp.sample (ProbComp.uniform (Fin (2 ^ L)))
    return (decide (s = 0), next)

/-- Uniform heterogeneous state kernel mapping `Unit` to `PMF.uniformOfFintype (Fin (2 ^ L))`. -/
@[expose] noncomputable def kernelAmpKernel (L : ℕ) : Unit → PMF (Fin (2 ^ L)) :=
  fun _ => PMF.uniformOfFintype (Fin (2 ^ L))

/-- Explicit `q`-query distinguisher taking the logical OR of `q` oracle replies. -/
@[expose] def kernelAmpDist : ℕ → ProbOracleComp (fun _ : Unit => Bool) Bool
  | 0 => pure false
  | q + 1 => do
    let b ← ProbOracleComp.query ()
    let rest ← kernelAmpDist q
    return (b || rest)

/-- `kernelAmpDist q` makes at most `q` external queries on every path. -/
theorem kernelAmpDist_isQueryBounded (q : ℕ) : (kernelAmpDist q).IsQueryBounded q := by
  induction q with
  | zero => exact OracleComp.IsCostBounded.pure false 0
  | succ q ih =>
    simpa only [kernelAmpDist, bind_pure_comp, Nat.add_comm 1 q] using
      (ProbOracleComp.IsQueryBounded.query ()).bind fun b =>
        (OracleComp.isCostBounded_map_iff (b || ·) (kernelAmpDist q) q).mpr ih

/-- Initial distributions of `kernelAmpLeft` and `kernelAmpRight L` align with zero error under
`kernelAmpKernel L`. -/
theorem kernelAmp_init_eq (L : ℕ) :
    kernelAmpLeft.init.eval.bind (kernelAmpKernel L) = (kernelAmpRight L).init.eval := by
  simp only [kernelAmpLeft, kernelAmpRight, kernelAmpKernel, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind]

private theorem closeEval_kernelAmpLeft_handle (s₁ : Unit) :
    Machine.closeEval ((kernelAmpLeft.handle ()).run s₁) = PMF.pure (false, s₁) := rfl

private theorem closeEval_kernelAmpRight_handle (L : ℕ) (s₂ : Fin (2 ^ L)) :
    Machine.closeEval (((kernelAmpRight L).handle ()).run s₂) =
      (PMF.uniformOfFintype (Fin (2 ^ L))).map fun next => (decide (s₂ = 0), next) := by
  dsimp only [kernelAmpRight]
  simp only [StateT.run, Machine.closeEval_sample, ProbComp.eval_uniform, bind_pure_comp,
    Machine.closeEval_map]

/-- Each step of `kernelAmpLeft` and `kernelAmpRight L` satisfies `δ`-kernel closeness with
`δ = 1 / 2 ^ L`. -/
theorem closeTo_kernelAmp_step (L : ℕ) (s₁ : Unit) :
    CloseTo
      ((Machine.closeEval ((kernelAmpLeft.handle ()).run s₁)).bind
        fun y => (kernelAmpKernel L y.2).map (y.1, ·))
      ((kernelAmpKernel L s₁).bind fun s₂ =>
        Machine.closeEval (((kernelAmpRight L).handle ()).run s₂))
      (((1 : ℝ≥0) / (2 : ℝ≥0) ^ L : ℝ≥0) : ℝ≥0∞) := by
  have hL :
      ((Machine.closeEval ((kernelAmpLeft.handle ()).run s₁)).bind
        fun y => (kernelAmpKernel L y.2).map (y.1, ·)) =
      (PMF.pure false).bind fun b => (PMF.uniformOfFintype (Fin (2 ^ L))).map (b, ·) := by
    uc_norm [closeEval_kernelAmpLeft_handle, kernelAmpKernel]
  have hR :
      ((kernelAmpKernel L s₁).bind fun s₂ =>
        Machine.closeEval (((kernelAmpRight L).handle ()).run s₂)) =
      ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s => decide (s = 0)).bind
        fun b => (PMF.uniformOfFintype (Fin (2 ^ L))).map (b, ·) := by
    uc_norm [kernelAmpKernel, closeEval_kernelAmpRight_handle]
  refine hL.symm ▸ hR.symm ▸ CloseTo.bind_left (CloseTo.symm (closeTo_pure_iff.mpr ?_)) _
  rw [show ({false}ᶜ : Set Bool) = {true} by
      ext b
      cases b <;> simp,
    PMF.toOuterMeasure_apply_singleton, PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply,
    Fintype.card_fin, one_div, ENNReal.coe_inv (pow_ne_zero L (by norm_num)), ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  push_cast
  rfl

private theorem eval_runFrom_kernelAmpDist_succ
    (M : Machine OracleSpec.empty (fun _ : Unit => Bool)) (q : ℕ) (s : M.State) :
    (Machine.closeEval (M.runFrom (kernelAmpDist (q + 1)) s)).map Prod.fst =
      (Machine.closeEval ((M.handle ()).run s)).bind fun x =>
        ((Machine.closeEval (M.runFrom (kernelAmpDist q) x.2)).map Prod.fst).map (x.1 || ·) := by
  dsimp only [kernelAmpDist]
  uc_norm

private theorem eval_kernelAmpLeft_eq_pure_false (q : ℕ) :
    (kernelAmpLeft.run (kernelAmpDist q)).eval = PMF.pure false := by
  have hrun : ∀ s : Unit,
      (Machine.closeEval (kernelAmpLeft.runFrom (kernelAmpDist q) s)).map Prod.fst =
        PMF.pure false := by
    induction q with
    | zero =>
      intro s
      uc_norm [kernelAmpDist]
    | succ q ih =>
      intro s
      uc_norm! [eval_runFrom_kernelAmpDist_succ, closeEval_kernelAmpLeft_handle, ih s]
  have hinit : kernelAmpLeft.init = pure () := rfl
  rw [Machine.eval_run_eq_bind_closeEval]
  uc_norm [hinit, hrun ()]

private theorem eval_kernelAmpRight_apply_false (L q : ℕ) :
    ((kernelAmpRight L).run (kernelAmpDist q)).eval false =
      (((1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ L) ^ q : ℝ≥0) : ℝ≥0∞) := by
  have hinit : (kernelAmpRight L).init = ProbComp.uniform (Fin (2 ^ L)) := rfl
  induction q with
  | zero =>
    rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [kernelAmpDist, hinit, PMF.bind_const]
    simp
  | succ q ih =>
    have hL :
        ((kernelAmpRight L).run (kernelAmpDist (q + 1))).eval =
          ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s => decide (s = 0)).bind
            fun b => ((kernelAmpRight L).run (kernelAmpDist q)).eval.map (b || ·) := by
      rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
      uc_norm! [hinit, eval_runFrom_kernelAmpDist_succ, closeEval_kernelAmpRight_handle,
        ProbComp.eval_uniform]
    have hp :
        ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s => decide (s = 0)) false =
          (((1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ L : ℝ≥0) : ℝ≥0∞) := by
      have hsum := Cslib.Probability.PMF.apply_true_add_apply_false
        ((PMF.uniformOfFintype (Fin (2 ^ L))).map fun s : Fin (2 ^ L) => decide (s = 0))
      rw [PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fin] at hsum
      push_cast at hsum
      rw [ENNReal.coe_sub, ENNReal.coe_one, one_div,
        ENNReal.coe_inv (pow_ne_zero L (by norm_num)), ENNReal.coe_pow, ENNReal.coe_ofNat]
      exact ENNReal.eq_sub_of_add_eq (by simp) (by rwa [add_comm] at hsum)
    rw [hL, PMF.bind_apply, tsum_bool]
    simp [PMF.map_apply, hp, ih, ← pow_succ']

/-- **Per-step `q * δ` amplification sharpness:** `kernelAmpDist q` distinguishes `kernelAmpLeft`
and `kernelAmpRight L` in `q` queries with exact advantage `1 - (1 - 1 / 2 ^ L) ^ q`. -/
theorem advantage_kernelAmp_eq (L q : ℕ) :
    Game.advantage (kernelAmpLeft.run (kernelAmpDist q)).eval
      ((kernelAmpRight L).run (kernelAmpDist q)).eval =
      1 - (1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ L) ^ q := by
  have hsum := Cslib.Probability.PMF.apply_true_add_apply_false
    ((kernelAmpRight L).run (kernelAmpDist q)).eval
  rw [eval_kernelAmpRight_apply_false L q] at hsum
  have hsucc : Game.succProbability ((kernelAmpRight L).run (kernelAmpDist q)).eval =
      1 - ((1 : ℝ≥0) - 1 / (2 : ℝ≥0) ^ L) ^ q := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, ENNReal.coe_sub, ENNReal.coe_one]
    exact ENNReal.eq_sub_of_add_eq (by simp) hsum
  rw [eval_kernelAmpLeft_eq_pure_false, ← hsucc]
  simp [Game.advantage]

/-- Counterexample machine for `1`-query step-kernel mismatch: matches `kernelAmpLeft` on `init`
with `PMF.pure false`, but outputs `true` on query `()`. -/
@[expose] def kernelMismatchRight : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := pure false
  handle _ _ := pure (true, false)

private theorem eval_kernelAmpDist_one_eq_pure_true
    (M : Machine OracleSpec.empty (fun _ : Unit => Bool)) {s₀ s₁ : M.State}
    (hinit : M.init.eval = PMF.pure s₀)
    (hstep : Machine.closeEval ((M.handle ()).run s₀) = PMF.pure (true, s₁)) :
    (M.run (kernelAmpDist 1)).eval = PMF.pure true := by
  rw [Machine.eval_run_eq_bind_closeEval]
  uc_norm [hinit, eval_runFrom_kernelAmpDist_succ, hstep, kernelAmpDist]

/-- **`1`-query `= 1` step-mismatch sharpness:** when initial alignment holds (`0` error) but
step alignment fails, `kernelAmpDist 1` achieves exact distinguishing advantage `1`. -/
theorem advantage_kernelMismatch_eq_one :
    Game.advantage (kernelAmpLeft.run (kernelAmpDist 1)).eval
      (kernelMismatchRight.run (kernelAmpDist 1)).eval = 1 := by
  rw [eval_kernelAmpLeft_eq_pure_false, eval_kernelAmpDist_one_eq_pure_true kernelMismatchRight
    (ProbComp.eval_pure false) (Machine.closeEval_pure (true, false))]
  simp [Game.advantage, Game.succProbability]

/-- Counterexample machine for `1`-query initial-state mismatch: satisfies exact `0`-error step
intertwining with `kernelAmpLeft` along `K := fun _ => PMF.pure false`, but initializes at
`true` instead of `false`. -/
@[expose] def kernelInitMismatchRight : Machine OracleSpec.empty (fun _ : Unit => Bool) where
  State := Bool
  init := pure true
  handle _ s := pure (s, s)

/-- On `fun _ => PMF.pure false`, step alignment between `kernelAmpLeft` and
`kernelInitMismatchRight` holds with zero error. -/
theorem kernelInitMismatch_step_eq (s₁ : Unit) :
    ((Machine.closeEval ((kernelAmpLeft.handle ()).run s₁)).bind
        fun y => (PMF.pure false).map (y.1, ·)) =
      (PMF.pure false).bind fun s₂ =>
        Machine.closeEval ((kernelInitMismatchRight.handle ()).run s₂) := by
  uc_norm [kernelAmpLeft, kernelInitMismatchRight, StateT.run]

/-- **`1`-query `= 1` init-mismatch sharpness:** even when step alignment holds with `0` error, a
mismatched initial kernel gives `1`-query distinguishing advantage `1`. -/
theorem advantage_kernelInitMismatch_eq_one :
    Game.advantage (kernelAmpLeft.run (kernelAmpDist 1)).eval
      (kernelInitMismatchRight.run (kernelAmpDist 1)).eval = 1 := by
  rw [eval_kernelAmpLeft_eq_pure_false, eval_kernelAmpDist_one_eq_pure_true kernelInitMismatchRight
    (ProbComp.eval_pure true) (Machine.closeEval_pure (true, true))]
  simp [Game.advantage, Game.succProbability]

end Sharpness

end Cslib.Crypto.Protocols.UC
