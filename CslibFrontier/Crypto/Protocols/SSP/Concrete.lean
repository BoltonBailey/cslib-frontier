/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SSP.Hybrid
public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy

/-!
# Concrete Security for State-Separating Proofs (`SSP`)

Lifts `CslibFrontier.Crypto.Protocols.SSP.Basic`, `CslibFrontier.Crypto.Protocols.SSP.Hybrid`,
and `CslibFrontier.Crypto.Protocols.SSP.ParFinLazy` to explicit resource-indexed
`Game.IndistinguishableWithin` bounds (`#11047`, `#8377`, `#4088`):

- Concrete sequential package composition (`Machine.comp`) preserving
  `Game.IndistinguishableWithin` across both arbitrary `Within` transformers and explicit query
  budgets (`ssp_comp_*`);
- Concrete eager parallel composition (`SSP.parFin`) and global-setup parallel composition
  (`SSP.globalWorld`), both heterogeneous (`∑ j : Fin m, ε j ...`) and homogeneous (`m * ε ...`);
- Concrete **lazy first-touch parallel composition (`SSP.parFinLazy`)** over arbitrary
  `[DecidableEq SID]` (`ssp_parFinLazy_indistinguishableWithin_queries`), where sibling
  interference and error scale as `(b + 1) * ε` in the client's actual query budget `b` rather than
  `|SID|`.

## Model and status

All statements are original library infrastructure in the statistical, call-bounded package
model: packages and distinguishers have unbounded local computation, and no computational
assumption is used. The budgets are `OracleComp.IsQueryBounded` on `ProbOracleComp`, which charges
`1` for every external query **and** every private random sample. This is a coarser count than
`ProbOracleComp.IsQueryBounded` (used for instance in `UC.MachineClosenessConcrete`), which charges
only external queries.

The pointwise lemmas (`advantage_parFin_le_sum_of_isQueryBounded`,
`advantage_globalWorld_le_sum_of_isQueryBounded`, `advantage_parFinLazy_le_of_isQueryBounded`) are
stated for single, non-indexed packages with a single-session advantage bound at the one budget the
hybrid argument needs; the resource-indexed `Game.IndistinguishableWithin` theorems follow from
them.

## Main results

* `Cslib.Crypto.Protocols.SSP.ssp_comp_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SSP.ssp_comp_indistinguishableWithin_queries`: sequential package
  composition (`Machine.comp`) with zero error loss and exact query-budget transfer
  `tR κ + q * (tR κ + 1)`.
* `Cslib.Crypto.Protocols.SSP.advantage_parFin_le_sum_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.SSP.ssp_parFin_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.SSP.ssp_parFin_const_indistinguishableWithin_queries`: concrete eager
  multi-session bounds (`∑ j, ε j ...` and homogeneous `m * ε ...`).
* `Cslib.Crypto.Protocols.SSP.advantage_globalWorld_le_sum_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.SSP.ssp_globalWorld_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.SSP.ssp_globalWorld_const_indistinguishableWithin_queries`: concrete
  multi-session bounds sharing a global package `G` (using `isBounded_globalReduction` and
  `isQueryBounded_globalDistinguisher` from `CslibFrontier.Crypto.Protocols.SSP.Hybrid`).
* `Cslib.Crypto.Protocols.SSP.advantage_parFinLazy_le_of_isQueryBounded`,
  `Cslib.Crypto.Protocols.SSP.ssp_parFinLazy_indistinguishableWithin_queries`: concrete lazy
  first-touch parallel composition scaling as `(b + 1) * ε` in query budget `b`, independent of
  `|SID|`.
* `Cslib.Crypto.Protocols.SSP.ssp_parFinLazy_fin_indistinguishableWithin_queries`: finite-family
  (`Fin m`) lazy parallel composition with summed error bound
  `fun κ qA => ∑ j : Fin m, ε j κ (m * t κ + 1 + qA * (m * t κ + 2))`, scaling with the component
  count `m` rather than `(b + 1) * ε` independent of `|SID|`.
-/

public section

namespace Cslib.Crypto.Protocols.SSP

open Cslib.Crypto UC
open scoped NNReal

variable {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

/-! ### Sequential composition -/

/-- Sequential package composition (`Machine.comp`) under an arbitrary resource transformer
`mapRes : ℕ → TargetResource → SourceResource`, transferring concrete indistinguishability with
`0` extra error. -/
theorem ssp_comp_indistinguishableWithin {SourceResource TargetResource : Type*}
    {M₀ M₁ : ℕ → Machine OracleSpec.empty J} (R : ℕ → Machine J E)
    {InnerWithin : ℕ → SourceResource → ProbOracleComp J Bool → Prop}
    {OuterWithin : ℕ → TargetResource → ProbOracleComp E Bool → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hM : Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) InnerWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hlink : ∀ κ r A, OuterWithin κ r A → InnerWithin κ (mapRes κ r) ((R κ).link A)) :
    Game.IndistinguishableWithin (fun A κ => (((R κ).comp (M₀ κ)).run A).eval)
      (fun A κ => (((R κ).comp (M₁ κ)).run A).eval) OuterWithin (fun κ r => ε κ (mapRes κ r)) :=
  fun κ r A hA => by
    dsimp only
    rw [Machine.run_comp, Machine.run_comp]
    exact hM κ (mapRes κ r) ((R κ).link A) (hlink κ r A hA)

/-- Sequential package composition (`Machine.comp`) under explicit query budgets: a reduction
family `R κ` with per-activation budget `tR κ` lifts `q`-query-bounded outer distinguishers to
`(tR κ + q * (tR κ + 1))`-query-bounded inner distinguishers with `0` extra error. -/
theorem ssp_comp_indistinguishableWithin_queries
    {M₀ M₁ : ℕ → Machine OracleSpec.empty J} (R : ℕ → Machine J E) {tR : ℕ → ℕ}
    (hR : ∀ κ, (R κ).IsBounded (tR κ)) {ε : ℕ → ℕ → ℝ≥0}
    (hM : Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) (fun _ q A => OracleComp.IsQueryBounded A q) ε) :
    Game.IndistinguishableWithin (fun A κ => (((R κ).comp (M₀ κ)).run A).eval)
      (fun A κ => (((R κ).comp (M₁ κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ q => ε κ (tR κ + q * (tR κ + 1))) :=
  ssp_comp_indistinguishableWithin R hM (fun κ q => tR κ + q * (tR κ + 1)) fun κ _ _ hA =>
    Machine.isQueryBounded_link (hR κ) hA

/-! ### Concrete eager parallel composition (`SSP.parFin` & `SSP.globalWorld`) -/

/-- Pointwise eager multi-session hybrid bound for `SSP.parFin`: if every session pair
`(real j, ideal j)` is `ε j`-indistinguishable against distinguishers of query budget
`m * t + 1 + qA * (m * t + 2)`, then a `qA`-query-bounded client distinguishes `parFin real` from
`parFin ideal` with advantage at most `∑ j, ε j`. -/
theorem advantage_parFin_le_sum_of_isQueryBounded {m : ℕ}
    {real ideal : Fin m → Machine OracleSpec.empty E} {t qA : ℕ}
    (hreal : ∀ j, (real j).IsBounded t) (hideal : ∀ j, (ideal j).IsBounded t)
    {ε : Fin m → ℝ≥0}
    (hsec : ∀ j (D : ProbOracleComp E Bool),
      OracleComp.IsQueryBounded D (m * t + 1 + qA * (m * t + 2)) →
        advantage D (real j) (ideal j) ≤ ε j)
    {A : ProbOracleComp (sessionSpec m E) Bool} (hA : OracleComp.IsQueryBounded A qA) :
    advantage A (parFin real) (parFin ideal) ≤ ∑ j : Fin m, ε j :=
  (advantage_parFin_le_sum real ideal A).trans (Finset.sum_le_sum fun j _ =>
    hsec j _ (isQueryBounded_hybridDistinguisher real ideal j hreal hideal hA))

/-- Concrete `Game.IndistinguishableWithin` eager multi-session theorem for heterogeneous
`SSP.parFin`. -/
theorem ssp_parFin_indistinguishableWithin_queries {m : ℕ}
    {real ideal : ℕ → Fin m → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ j, (real κ j).IsBounded (t κ)) (hideal : ∀ κ j, (ideal κ j).IsBounded (t κ))
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((real κ j).run D).eval)
      (fun D κ => ((ideal κ j).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) (ε j)) :
    Game.IndistinguishableWithin (fun A κ => ((parFin (real κ)).run A).eval)
      (fun A κ => ((parFin (ideal κ)).run A).eval) (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => ∑ j : Fin m, ε j κ (m * t κ + 1 + qA * (m * t κ + 2))) :=
  fun κ _ _ hA => advantage_parFin_le_sum_of_isQueryBounded (hreal κ) (hideal κ)
    (fun j D hD => hsec j κ _ D hD) hA

/-- Homogeneous eager multi-session concrete security (`m * ε ...`) for `SSP.parFin`. -/
theorem ssp_parFin_const_indistinguishableWithin_queries {m : ℕ}
    {real₀ ideal₀ : ℕ → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ, (real₀ κ).IsBounded (t κ)) (hideal : ∀ κ, (ideal₀ κ).IsBounded (t κ))
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D κ => ((real₀ κ).run D).eval)
      (fun D κ => ((ideal₀ κ).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) ε) :
    Game.IndistinguishableWithin (fun A κ => ((parFin fun _ : Fin m => real₀ κ).run A).eval)
      (fun A κ => ((parFin fun _ : Fin m => ideal₀ κ).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => (m : ℝ≥0) * ε κ (m * t κ + 1 + qA * (m * t κ + 2))) := by
  have h := ssp_parFin_indistinguishableWithin_queries (m := m) (fun κ _ => hreal κ)
    (fun κ _ => hideal κ) (fun _ => hsec)
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using h

/-- Pointwise multi-session hybrid bound for `SSP.globalWorld`: if every session pair, composed
with the shared global package `G`, is `ε j`-indistinguishable against distinguishers of query
budget `m * t + 1 + qA * (m * t + 2)`, then a `qA`-query-bounded client distinguishes
`globalWorld real G` from `globalWorld ideal G` with advantage at most `∑ j, ε j`. -/
theorem advantage_globalWorld_le_sum_of_isQueryBounded {m : ℕ}
    {real ideal : Fin m → Machine I E} {G : Machine OracleSpec.empty I} {t qA : ℕ}
    (hreal : ∀ j, (real j).IsBounded t) (hideal : ∀ j, (ideal j).IsBounded t)
    {ε : Fin m → ℝ≥0}
    (hsec : ∀ j (D : ProbOracleComp (E ⊕ₒ I) Bool),
      OracleComp.IsQueryBounded D (m * t + 1 + qA * (m * t + 2)) →
        advantage D (eucWorld (real j) G) (eucWorld (ideal j) G) ≤ ε j)
    {A : ProbOracleComp (sessionSpec m E ⊕ₒ I) Bool} (hA : OracleComp.IsQueryBounded A qA) :
    advantage A (globalWorld real G) (globalWorld ideal G) ≤ ∑ j : Fin m, ε j :=
  (advantage_globalWorld_le_sum real ideal G A).trans (Finset.sum_le_sum fun j _ =>
    hsec j _ (isQueryBounded_globalDistinguisher real ideal j hreal hideal hA))

/-- Concrete `Game.IndistinguishableWithin` multi-session theorem for `SSP.globalWorld`. -/
theorem ssp_globalWorld_indistinguishableWithin_queries {m : ℕ}
    {real ideal : ℕ → Fin m → Machine I E} {G : ℕ → Machine OracleSpec.empty I} {t : ℕ → ℕ}
    (hreal : ∀ κ j, (real κ j).IsBounded (t κ)) (hideal : ∀ κ j, (ideal κ j).IsBounded (t κ))
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((eucWorld (real κ j) (G κ)).run D).eval)
      (fun D κ => ((eucWorld (ideal κ j) (G κ)).run D).eval)
      (fun _ q D => OracleComp.IsQueryBounded D q) (ε j)) :
    Game.IndistinguishableWithin (fun A κ => ((globalWorld (real κ) (G κ)).run A).eval)
      (fun A κ => ((globalWorld (ideal κ) (G κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => ∑ j : Fin m, ε j κ (m * t κ + 1 + qA * (m * t κ + 2))) :=
  fun κ _ _ hA => advantage_globalWorld_le_sum_of_isQueryBounded (hreal κ) (hideal κ)
    (fun j D hD => hsec j κ _ D hD) hA

/-- Homogeneous concrete multi-session theorem for `SSP.globalWorld` (`m * ε ...`). -/
theorem ssp_globalWorld_const_indistinguishableWithin_queries {m : ℕ}
    {real₀ ideal₀ : ℕ → Machine I E} {G : ℕ → Machine OracleSpec.empty I} {t : ℕ → ℕ}
    (hreal : ∀ κ, (real₀ κ).IsBounded (t κ)) (hideal : ∀ κ, (ideal₀ κ).IsBounded (t κ))
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D κ => ((eucWorld (real₀ κ) (G κ)).run D).eval)
      (fun D κ => ((eucWorld (ideal₀ κ) (G κ)).run D).eval)
      (fun _ q D => OracleComp.IsQueryBounded D q) ε) :
    Game.IndistinguishableWithin
      (fun A κ => ((globalWorld (fun _ : Fin m => real₀ κ) (G κ)).run A).eval)
      (fun A κ => ((globalWorld (fun _ : Fin m => ideal₀ κ) (G κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => (m : ℝ≥0) * ε κ (m * t κ + 1 + qA * (m * t κ + 2))) := by
  have h := ssp_globalWorld_indistinguishableWithin_queries (m := m) (fun κ _ => hreal κ)
    (fun κ _ => hideal κ) (fun _ => hsec)
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using h

/-! ### Concrete lazy first-touch parallel composition (`SSP.parFinLazy`) -/

/-- **Pointwise Lazy Multi-Session Concrete Bound:** over any `[DecidableEq SID]` (even infinite
`SID`), if `real₀` and `ideal₀` are `ε`-indistinguishable against distinguishers of query budget
`(b + 1) * t + 1 + b * ((b + 1) * t + 2)`, then a `b`-query-bounded client distinguishes the
homogeneous lazy compositions with advantage at most `(b + 1) * ε`, independent of `|SID|`. -/
theorem advantage_parFinLazy_le_of_isQueryBounded {SID : Type} [DecidableEq SID]
    {real₀ ideal₀ : Machine OracleSpec.empty E} {t b : ℕ}
    (hreal : real₀.IsBounded t) (hideal : ideal₀.IsBounded t) {ε : ℝ≥0}
    (hsec : ∀ D : ProbOracleComp E Bool,
      OracleComp.IsQueryBounded D ((b + 1) * t + 1 + b * ((b + 1) * t + 2)) →
        advantage D real₀ ideal₀ ≤ ε)
    {prog : ProbOracleComp (dynSessionSpec SID E) Bool} (hprog : OracleComp.IsQueryBounded prog b) :
    advantage prog (parFinLazy fun _ : SID => real₀) (parFinLazy fun _ : SID => ideal₀) ≤
      (b + 1 : ℝ≥0) * ε := by
  rw [advantage, Experiment.advantage, eval_run_parFinLazy_eq_parFin_alloc real₀ b hprog,
    eval_run_parFinLazy_eq_parFin_alloc ideal₀ b hprog]
  have hbound := advantage_parFin_le_sum_of_isQueryBounded (m := b + 1)
    (real := fun _ => real₀) (ideal := fun _ => ideal₀) (t := t) (qA := b) (ε := fun _ => ε)
    (fun _ => hreal) (fun _ => hideal) (fun _ => hsec)
    (isQueryBounded_link_allocMachine b E hprog)
  simpa [advantage, Experiment.advantage, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] using hbound

/-- **Concrete `Game.IndistinguishableWithin` for Lazy `SSP.parFinLazy`:** over an arbitrary
`[DecidableEq SID]`, sibling overhead and hybrid count depend only on the query budget `b` via
`(b + 1) * ε κ ((b + 1) * t κ + 1 + b * ((b + 1) * t κ + 2))`. -/
theorem ssp_parFinLazy_indistinguishableWithin_queries {SID : Type} [DecidableEq SID]
    {real₀ ideal₀ : ℕ → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ, (real₀ κ).IsBounded (t κ)) (hideal : ∀ κ, (ideal₀ κ).IsBounded (t κ))
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D κ => ((real₀ κ).run D).eval)
      (fun D κ => ((ideal₀ κ).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) ε) :
    Game.IndistinguishableWithin
      (fun A κ => ((parFinLazy fun _ : SID => real₀ κ).run A).eval)
      (fun A κ => ((parFinLazy fun _ : SID => ideal₀ κ).run A).eval)
      (fun _ b A => OracleComp.IsQueryBounded A b)
      (fun κ b => (b + 1 : ℝ≥0) * ε κ ((b + 1) * t κ + 1 + b * ((b + 1) * t κ + 2))) :=
  fun κ _ _ hA => advantage_parFinLazy_le_of_isQueryBounded (hreal κ) (hideal κ)
    (fun D hD => hsec κ _ D hD) hA

/-- Heterogeneous finite-session concrete `Game.IndistinguishableWithin` for `SSP.parFinLazy` over
`SID := Fin m` (via `run_parFinLazy_eq_parFin`). -/
theorem ssp_parFinLazy_fin_indistinguishableWithin_queries {m : ℕ}
    {real ideal : ℕ → Fin m → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ j, (real κ j).IsBounded (t κ)) (hideal : ∀ κ j, (ideal κ j).IsBounded (t κ))
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((real κ j).run D).eval)
      (fun D κ => ((ideal κ j).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) (ε j)) :
    Game.IndistinguishableWithin
      (fun A κ => ((parFinLazy (real κ)).run A).eval)
      (fun A κ => ((parFinLazy (ideal κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => ∑ j : Fin m, ε j κ (m * t κ + 1 + qA * (m * t κ + 2))) := by
  intro κ qA A hA
  rw [show Game.advantage ((parFinLazy (real κ)).run A).eval ((parFinLazy (ideal κ)).run A).eval =
      advantage A (parFin (real κ)) (parFin (ideal κ)) from
    advantage_congr (run_parFinLazy_eq_parFin (real κ) A) (run_parFinLazy_eq_parFin (ideal κ) A)]
  exact advantage_parFin_le_sum_of_isQueryBounded (hreal κ) (hideal κ)
    (fun j D hD => hsec j κ _ D hD) hA

end Cslib.Crypto.Protocols.SSP
