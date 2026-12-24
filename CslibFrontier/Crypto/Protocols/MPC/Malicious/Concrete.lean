/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Malicious
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Concrete Games and Security Lifts for Malicious MPC

This module equips the malicious MPC framework of
`CslibFrontier/Crypto/Protocols/MPC/Malicious.lean` with resource-indexed `Game` wrappers and
direct lifts from `StatisticallyMaliciousSecure` and `StatisticallyDetectableFairSecure` into
`Game.IndistinguishableWithin` and `Game.SuccWithin` over caller-supplied admissibility classes,
together with a concrete-to-asymptotic bridge recovering `ComputationallyMaliciousSecure`.

The lifts choose a simulator family via `Classical.choice` from the underlying statistical
security hypotheses and transport the resulting statistical or event-probability bounds uniformly
over arbitrary `{Within}` predicates; concrete runtime and communication budgets are left to
protocol-specific instantiations.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Malicious.maliciousRealGame`,
  `Cslib.Crypto.Protocols.MPC.Malicious.maliciousIdealGame`: real and ideal malicious execution
  games paired with a caller-supplied distinguisher family.
* `Cslib.Crypto.Protocols.MPC.Malicious.maliciousAbortGame`,
  `Cslib.Crypto.Protocols.MPC.Malicious.maliciousSelectiveAbortGame`,
  `Cslib.Crypto.Protocols.MPC.Malicious.detectableFalseBlameGame`: concrete event-failure games
  for honest non-delivery, selective abort (non-unanimous honest outcomes; fairness against the
  adversary is captured by `idealFair`, whereas honest-party unanimity already holds under
  `idealUnanimousAbort`), and false accusation of honest parties.

## Main results

* `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.indistinguishableWithin`:
  lifts `ε`-statistical malicious security to a single simulator family `S` giving concrete
  `(Within, fun lam _ => ε lam)` indistinguishability simultaneously across all input profiles `t`
  and arbitrary `{Within}` predicates.
* `Cslib.Crypto.Protocols.MPC.Malicious.ComputationallyMaliciousSecure.of_indistinguishableWithin`:
  recovers `ComputationallyMaliciousSecure` from uniform concrete indistinguishability with
  negligible error along `PolyResource`.
* `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.abort_succWithin`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyMaliciousSecure.selectiveAbort_succWithin`,
  `Cslib.Crypto.Protocols.MPC.Malicious.StatisticallyDetectableFairSecure.falseBlame_succWithin`:
  concrete `Game.SuccWithin` bounds for non-delivery, selective abort (honest non-unanimity), and
  false blame.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Malicious

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

universe u

/-! ### 1. Concrete real-vs-ideal indistinguishability and asymptotic recovery -/

section Indistinguishability

variable {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]

/-- Concrete real-world malicious execution game paired with a distinguisher `D`. -/
@[expose] noncomputable def maliciousRealGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
    (A : ∀ lam, (real lam).Adv C) (t : ∀ i, In i)
    (D : ∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).bind (D lam)

/-- Concrete ideal-world malicious execution game paired with simulator family `S` and `D`. -/
@[expose] noncomputable def maliciousIdealGame (g : OutputGuarantee) (f : OptFunctionality ι In Out)
    (C : Finset ι) (AdvOut : ℕ → Type u)
    (S : ∀ lam, IdealSimulator g ι In Out C (AdvOut lam)) (t : ∀ i, In i)
    (D : ∀ lam, ExecutionOutcome ι Out C (AdvOut lam) → Game) (lam : ℕ) : Game :=
  (idealExec g f C (S lam) t).bind (D lam)

/-- Statistical malicious security with `ℝ≥0` error `ε` yields a single simulator family `S`
satisfying concrete `Game.IndistinguishableWithin` simultaneously across every input profile `t`
and arbitrary `{Within}` predicates. -/
theorem StatisticallyMaliciousSecure.indistinguishableWithin {g : OutputGuarantee} {k : ℕ}
    {ε : ℕ → ℝ≥0} {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyMaliciousSecure g k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (A : ∀ lam, (real lam).Adv C) :
    ∃ S : ∀ lam, IdealSimulator g ι In Out C ((real lam).AdvOut (A lam)),
      ∀ (t : ∀ i, In i) {Resource : Type*}
        (Within : ℕ → Resource →
          (∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop),
        Game.IndistinguishableWithin (maliciousRealGame real C A t)
          (maliciousIdealGame g f C (fun lam => (real lam).AdvOut (A lam)) S t)
          Within (fun lam _ => ε lam) := by
  choose S hS using fun lam => hstat lam C hC (A lam)
  refine ⟨S, fun t {Resource} Within lam _ D _ => ?_⟩
  exact Game.closeTo_iff_advantage_le.mp ((hS lam t).bind_left (D lam))

/-- Concrete-to-asymptotic recovery: uniform concrete `Game.IndistinguishableWithin` security
with negligible error along `PolyResource` implies `ComputationallyMaliciousSecure`. -/
theorem ComputationallyMaliciousSecure.of_indistinguishableWithin {g : OutputGuarantee} {k : ℕ}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    {AdvAdm : (C : Finset ι) → ((lam : ℕ) → (real lam).Adv C) → Prop}
    {SimAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → IdealSimulator g ι In Out C ((real lam).AdvOut (A lam))) → Prop}
    {DistAdm : (C : Finset ι) → (A : (lam : ℕ) → (real lam).Adv C) →
      ((lam : ℕ) → ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop}
    {Resource : Type*}
    (Within : (C : Finset ι) → (A : ∀ lam, (real lam).Adv C) →
      ℕ → Resource → (∀ lam, ExecutionOutcome ι Out C ((real lam).AdvOut (A lam)) → Game) → Prop)
    (ε : (C : Finset ι) → (A : ∀ lam, (real lam).Adv C) → ℕ → Resource → ℝ≥0)
    (PolyResource : (ℕ → Resource) → Prop)
    (hconc : ∀ (C : Finset ι), C.card ≤ k → ∀ (A : ∀ lam, (real lam).Adv C), AdvAdm C A →
      ∃ S : ∀ lam, IdealSimulator g ι In Out C ((real lam).AdvOut (A lam)),
        SimAdm C A S ∧ ∀ t : ∀ i, In i,
          Game.IndistinguishableWithin (maliciousRealGame real C A t)
            (maliciousIdealGame g f C (fun lam => (real lam).AdvOut (A lam)) S t)
            (Within C A) (ε C A))
    (hsched : ∀ (C : Finset ι), C.card ≤ k → ∀ (A : ∀ lam, (real lam).Adv C), AdvAdm C A →
      ∀ D, DistAdm C A D →
        ∃ r : ℕ → Resource, PolyResource r ∧ ∀ lam, Within C A lam (r lam) D)
    (hneg : ∀ (C : Finset ι), C.card ≤ k → ∀ (A : ∀ lam, (real lam).Adv C), AdvAdm C A →
      ∀ r, PolyResource r → Negligible (fun lam => ε C A lam (r lam))) :
    ComputationallyMaliciousSecure g k real f AdvAdm SimAdm DistAdm := by
  intro C hC A hA
  obtain ⟨S, hS, hsec⟩ := hconc C hC A hA
  refine ⟨S, hS, fun t => ?_⟩
  exact Game.IndistinguishableWithin.indistinguishable (Within := Within C A) (ε := ε C A)
    PolyResource (fun lam => hsec (t lam) lam)
    (fun D hD =>
      let ⟨r, hr, hw⟩ := hsched C hC A hA D hD
      ⟨r, hr, Filter.Eventually.of_forall hw⟩)
    (hneg C hC A hA)

end Indistinguishability

/-! ### 2. Concrete abort, selective-abort, and false-blame `Game.SuccWithin` bounds -/

section SoundnessGames

variable {ι : Type u} {In Out : ι → Type u} [DecidableEq ι]

open Classical in
/-- Concrete non-delivery (abort) game: adversary `A` executes `real lam` on `t` and succeeds iff
at least one honest party fails to receive an output (`¬ o.Delivered`). -/
@[expose] noncomputable def maliciousAbortGame (real : ℕ → RealModel ι In Out) (C : Finset ι)
    (t : ∀ i, In i) (A : ∀ lam, (real lam).Adv C) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).map fun o => decide (¬ o.Delivered)

/-- Under statistical `.delivery` security, real executions fail to deliver all honest outputs with
probability at most `fun lam _ => ε lam` over arbitrary `{Within}`. -/
theorem StatisticallyMaliciousSecure.abort_succWithin {k : ℕ} {ε : ℕ → ℝ≥0}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyMaliciousSecure .delivery k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (t : ∀ i, In i)
    {Resource : Type*} (Within : ℕ → Resource → (∀ lam, (real lam).Adv C) → Prop) :
    Game.SuccWithin (maliciousAbortGame real C t) Within (fun lam _ => ε lam) := by
  intro lam _ A _
  refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
  simpa only [decide_eq_true_eq] using (hstat lam).prob_not_delivered_le hC (A lam) t

open Classical in
/-- Concrete selective-abort (honest non-unanimity) game: adversary `A` executes `real lam` on `t`
and succeeds iff some honest party receives output while another honest party aborts
(`¬ o.IsUnanimous`). Because `IsUnanimous` ignores `o.advOut`, this game tests only honest-party
unanimity (which already holds under `idealUnanimousAbort`); MPC fairness against the adversary is
captured by `idealFair` rather than by a single-outcome predicate. -/
@[expose] noncomputable def maliciousSelectiveAbortGame (real : ℕ → RealModel ι In Out)
    (C : Finset ι) (t : ∀ i, In i) (A : ∀ lam, (real lam).Adv C) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).map fun o => decide (¬ o.IsUnanimous)

/-- Under statistical `.fair` security, real executions produce a selective-abort (non-unanimous
honest) outcome with probability at most `fun lam _ => ε lam` over arbitrary `{Within}`. Honest
unanimity already holds under ideal unanimous abort (`idealUnanimousAbort`); fairness against the
adversary is captured by `idealFair`. -/
theorem StatisticallyMaliciousSecure.selectiveAbort_succWithin {k : ℕ} {ε : ℕ → ℝ≥0}
    {real : ℕ → RealModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyMaliciousSecure .fair k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (t : ∀ i, In i)
    {Resource : Type*} (Within : ℕ → Resource → (∀ lam, (real lam).Adv C) → Prop) :
    Game.SuccWithin (maliciousSelectiveAbortGame real C t) Within (fun lam _ => ε lam) := by
  intro lam _ A _
  refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
  simpa only [decide_eq_true_eq] using (hstat lam).prob_not_unanimous_le hC (A lam) t

open Classical in
/-- Concrete false-blame game for detectable-abort MPC: adversary `A` succeeds iff the protocol
outputs `d.blame = some p` with `p ∉ C`. -/
@[expose] noncomputable def detectableFalseBlameGame (real : ℕ → DetectableFairModel ι In Out)
    (C : Finset ι) (t : ∀ i, In i) (A : ∀ lam, (real lam).Adv C) (lam : ℕ) : Game :=
  ((real lam).exec (A lam) t).map fun d =>
    decide (∃ p, d.blame = some p ∧ p ∉ C)

/-- Under statistical detectable-abort fair security with `ℝ≥0` error `ε`, an honest party is
falsely blamed with probability at most `fun lam _ => ε lam` over arbitrary `{Within}`. -/
theorem StatisticallyDetectableFairSecure.falseBlame_succWithin {k : ℕ} {ε : ℕ → ℝ≥0}
    {real : ℕ → DetectableFairModel ι In Out} {f : OptFunctionality ι In Out}
    (hstat : ∀ lam, StatisticallyDetectableFairSecure k (ε lam) (real lam) f)
    {C : Finset ι} (hC : C.card ≤ k) (t : ∀ i, In i)
    {Resource : Type*} (Within : ℕ → Resource → (∀ lam, (real lam).Adv C) → Prop) :
    Game.SuccWithin (detectableFalseBlameGame real C t) Within (fun lam _ => ε lam) := by
  intro lam _ A _
  refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
  obtain ⟨S, hS⟩ := hstat lam C hC (A lam)
  have hzero :
      (idealFairDetectable f C S t).toOuterMeasure {d | ∃ p, d.blame = some p ∧ p ∉ C} = 0 :=
    PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun d hd ⟨p, hp, hnot⟩ => by
      rcases delivered_or_blame_mem_of_mem_support_idealFairDetectable hd with
        ⟨_, hnone⟩ | ⟨_, q, hq, hqeq⟩
      · exact absurd (hp.symm.trans hnone) (by simp)
      · exact hnot (Option.some.inj (hp.symm.trans hqeq) ▸ hq)
  simpa only [decide_eq_true_eq, hzero, zero_add] using
    hS t {d | ∃ p, d.blame = some p ∧ p ∉ C}

end SoundnessGames

end Cslib.Crypto.Protocols.MPC.Malicious
