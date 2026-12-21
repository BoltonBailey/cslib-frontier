/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.NonMalleableCode
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Concrete Non-Malleable Code Security Games, Composition, and Separations

Packages the semantic non-malleable code tampering/simulation definitions and theorems of
`CslibFrontier/Crypto/Primitives/NonMalleableCode.lean` into resource-indexed
`Game.IndistinguishableWithin` security games, together with structural transfers, a tight
characterization of `idCodingScheme`, and quantitative lower-bound separations:

* **Simulation-based non-malleability games (`TamperAdversary`, `nmcRealGame`, `nmcIdealGame`):**
  an adversary chooses a tampering map `adv.tamper n`, a challenge message distribution
  `adv.chooseMsg n`, and a randomized Boolean distinguisher `adv.distinguish n s out`.
  `indistinguishableWithin_of_forall_dist_le` and
  `exists_sim_indistinguishableWithin_of_isNonMalleableCode` lift pointwise statistical-distance
  bounds and `IsNonMalleableCode` into `Game.IndistinguishableWithin`, and
  `isNonMalleableCode_iff_exists_indistinguishableWithin` characterizes `IsNonMalleableCode` over
  `WithinTamperFamily`.
* **Codeword transport and scheme composition:** `indistinguishableWithin_mapCodeword` transports
  concrete non-malleability across codeword equivalences `e : ∀ n, C n ≃ C' n`, and
  `indistinguishableWithin_comp` / `isNonMalleableCode_comp` lift inner non-malleability through
  sequential coding composition `CodingScheme.comp`.
* **Identity scheme tightness and lower-bound separations:**
  `indistinguishableWithin_idCodingScheme` shows `idCodingScheme (G n)` attains error `1 - |G n|⁻¹`
  against arbitrary tampering via `idUniformSim`, matching the `1 - |G n₀|⁻¹` lower bound
  `not_indistinguishableWithin_idCodingScheme_additive` under nonzero additive shifts;
  `not_indistinguishableWithin_det_additive` lifts the `1 / 2` deterministic additive barrier
  `not_isNonMalleableCode_det_additive` to concrete games; and
  `not_indistinguishableWithin_sameSim_const` gives an exact advantage `= 1` separation against
  the `same*`-only simulator under constant tampering.

## Main definitions

* `Cslib.Crypto.Primitives.NonMalleableCode.TamperAdversary`,
  `Cslib.Crypto.Primitives.NonMalleableCode.nmcRealGame`,
  `Cslib.Crypto.Primitives.NonMalleableCode.nmcIdealGame`,
  `Cslib.Crypto.Primitives.NonMalleableCode.WithinTamperFamily`: concrete tampering/simulation
  games and tampering-family admissibility.
* `Cslib.Crypto.Primitives.NonMalleableCode.CodingScheme.mapCodeword`,
  `Cslib.Crypto.Primitives.NonMalleableCode.CodingScheme.comp`,
  `Cslib.Crypto.Primitives.NonMalleableCode.compSim`: codeword equivalence transport and sequential
  scheme composition.
* `Cslib.Crypto.Primitives.NonMalleableCode.idCodingScheme`,
  `Cslib.Crypto.Primitives.NonMalleableCode.idUniformSim`: identity coding scheme and uniform
  fixed-output simulator.

## Main results

* `indistinguishableWithin_of_forall_dist_le`,
  `exists_sim_indistinguishableWithin_of_isNonMalleableCode`,
  `isNonMalleableCode_iff_exists_indistinguishableWithin`: bridges and exact equivalence with
  `IsNonMalleableCode` (in `Cslib.Crypto.Primitives.NonMalleableCode`).
* `Cslib.Crypto.Primitives.NonMalleableCode.tamperExp_mapCodeword`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_mapCodeword`,
  `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_comp`,
  `Cslib.Crypto.Primitives.NonMalleableCode.isNonMalleableCode_comp`: structural transfers.
* `Cslib.Crypto.Primitives.NonMalleableCode.indistinguishableWithin_idCodingScheme`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_indistinguishableWithin_det_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_indistinguishableWithin_idCodingScheme_additive`,
  `Cslib.Crypto.Primitives.NonMalleableCode.not_indistinguishableWithin_sameSim_const`: tight
  `1 - |G|⁻¹` identity characterization and concrete lower-bound / simulator separations.

## References

* [S. Dziembowski, K. Pietrzak, and D. Wichs, *Non-Malleable Codes*][DziembowskiPietrzakWichs2018].
-/

public section

namespace Cslib.Crypto.Primitives.NonMalleableCode

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Simulation-Based Non-Malleability Games and Characterization -/

/-- Concrete adversary against a family of coding schemes `cs : ∀ n, CodingScheme (S n) (C n)`:
selects a tampering function `tamper n`, a challenge message distribution `chooseMsg n`, and a
randomized Boolean distinguisher `distinguish n s out` given the chosen message `s` and the
decoded or simulated outcome `out : Option (S n)`. -/
structure TamperAdversary (S C : ℕ → Type*) where
  /-- Tampering function applied to the codeword at security parameter `n`. -/
  tamper : ∀ n, C n → C n
  /-- Distribution over challenge messages at security parameter `n`. -/
  chooseMsg : ∀ n, PMF (S n)
  /-- Randomized Boolean distinguisher receiving the challenge message and outcome. -/
  distinguish : ∀ n, S n → Option (S n) → PMF Bool

/-- Concrete real non-malleability experiment: sample `s ← adv.chooseMsg n`, execute
`tamperExp (cs n) (adv.tamper n) s`, and run `adv.distinguish n s`. -/
@[expose] noncomputable def nmcRealGame {S C : ℕ → Type*}
    (cs : ∀ n, CodingScheme (S n) (C n)) (adv : TamperAdversary S C) (n : ℕ) : Game :=
  (adv.chooseMsg n).bind fun s =>
    (tamperExp (cs n) (adv.tamper n) s).bind (adv.distinguish n s)

/-- Concrete ideal non-malleability experiment for simulator `sim` depending only on `n` and
`adv.tamper n` (strictly independent of the challenge message `s`): sample `s ← adv.chooseMsg n`,
evaluate `evalSim (sim n (adv.tamper n)) s`, and run `adv.distinguish n s`. -/
@[expose] noncomputable def nmcIdealGame {S C : ℕ → Type*}
    (sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    (adv : TamperAdversary S C) (n : ℕ) : Game :=
  (adv.chooseMsg n).bind fun s =>
    (evalSim (sim n (adv.tamper n)) s).bind (adv.distinguish n s)

/-- Canonical admissibility predicate restricting `adv.tamper n` to `ℱ n`. -/
@[expose] def WithinTamperFamily {S C : ℕ → Type*} (ℱ : ∀ n, Set (C n → C n))
    (n : ℕ) (_ : Unit) (adv : TamperAdversary S C) : Prop :=
  adv.tamper n ∈ ℱ n

/-- Lift a pointwise statistical-distance bound for an explicit simulator `sim` into concrete
`Game.IndistinguishableWithin` over any `Within` whose admitted adversaries tamper inside `ℱ n`.
-/
theorem indistinguishableWithin_of_forall_dist_le {S C : ℕ → Type*} {Resource : Type*}
    [∀ n, Fintype (S n)] (cs : ∀ n, CodingScheme (S n) (C n))
    (ℱ : ∀ n, Set (C n → C n)) (sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    (Within : ℕ → Resource → TamperAdversary S C → Prop) (ε : ℕ → ℝ≥0)
    (hℱ : ∀ n r adv, Within n r adv → adv.tamper n ∈ ℱ n)
    (hdist : ∀ n, ∀ f ∈ ℱ n, ∀ s : S n,
      dist (tamperExp (cs n) f s) (evalSim (sim n f) s) ≤ ε n) :
    Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within
      (fun n _ => ε n) := by
  intro n r adv hadv
  refine Game.advantage_bind_le_nnreal (adv.chooseMsg n) _ _ fun s => ?_
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact (Cslib.Probability.PMF.abs_bind_apply_toReal_sub_le_dist _ _ _ true).trans
    (hdist n (adv.tamper n) (hℱ n r adv hadv) s)

/-- Lift `∀ n, IsNonMalleableCode (cs n) (ℱ n) (ε n)` into an existential simulator witnessing
concrete `Game.IndistinguishableWithin` over any `Within` whose adversaries tamper inside `ℱ n`. -/
theorem exists_sim_indistinguishableWithin_of_isNonMalleableCode {S C : ℕ → Type*}
    {Resource : Type*} [∀ n, Fintype (S n)] (cs : ∀ n, CodingScheme (S n) (C n))
    (ℱ : ∀ n, Set (C n → C n)) (Within : ℕ → Resource → TamperAdversary S C → Prop)
    (ε : ℕ → ℝ≥0) (hNMC : ∀ n, IsNonMalleableCode (cs n) (ℱ n) (ε n))
    (hℱ : ∀ n r adv, Within n r adv → adv.tamper n ∈ ℱ n) :
    ∃ sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))),
      Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within
        (fun n _ => ε n) := by
  classical
  let sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))) := fun n f =>
    if hf : f ∈ ℱ n then Classical.choose (hNMC n f hf) else PMF.pure none
  refine ⟨sim, indistinguishableWithin_of_forall_dist_le cs ℱ sim Within ε hℱ fun n f hf s => ?_⟩
  simp only [sim, hf, ↓reduceDIte]
  exact Classical.choose_spec (hNMC n f hf) s

private theorem closeTo_of_indistinguishableWithin_at {S C : ℕ → Type*} {Resource : Type*}
    [∀ n, Nonempty (S n)] {cs : ∀ n, CodingScheme (S n) (C n)}
    {sim : ∀ n, (C n → C n) → PMF (Option (Option (S n)))}
    {Within : ℕ → Resource → TamperAdversary S C → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} (r₀ : Resource)
    (hsim : Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within ε)
    {f : C n₀ → C n₀} (hf : ∀ adv : TamperAdversary S C, adv.tamper n₀ = f → Within n₀ r₀ adv)
    (s : S n₀) :
    CloseTo (tamperExp (cs n₀) f s) (evalSim (sim n₀ f) s) (ε n₀ r₀ : ℝ≥0∞) := by
  classical
  intro event
  let adv : TamperAdversary S C :=
    { tamper := fun m => if hm : m = n₀ then hm ▸ f else id
      chooseMsg := fun m =>
        if hm : m = n₀ then hm ▸ PMF.pure s else PMF.pure (Classical.arbitrary (S m))
      distinguish := fun m =>
        if hm : m = n₀ then hm ▸ fun _ y => PMF.pure (decide (y ∈ event))
        else fun _ _ => PMF.pure false }
  have hreal : nmcRealGame cs adv n₀ =
      (tamperExp (cs n₀) f s).map fun y => decide (y ∈ event) := by
    simp only [nmcRealGame, adv, dite_true, PMF.pure_bind]
    rfl
  have hideal : nmcIdealGame sim adv n₀ =
      (evalSim (sim n₀ f) s).map fun y => decide (y ∈ event) := by
    simp only [nmcIdealGame, adv, dite_true, PMF.pure_bind]
    rfl
  have hadv :=
    (Game.closeTo_iff_advantage_le.mpr (hsim n₀ r₀ adv (hf adv (by simp [adv])))) {true}
  rw [hreal, hideal, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at hadv
  have hpre : (fun y => decide (y ∈ event)) ⁻¹' {true} = event := by
    ext y
    simp
  rwa [hpre] at hadv

/-- Exact characterization of `IsNonMalleableCode` as `Game.IndistinguishableWithin` over
`WithinTamperFamily`. -/
theorem isNonMalleableCode_iff_exists_indistinguishableWithin {S C : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (cs : ∀ n, CodingScheme (S n) (C n)) (ℱ : ∀ n, Set (C n → C n)) (ε : ℕ → ℝ≥0) :
    (∀ n, IsNonMalleableCode (cs n) (ℱ n) (ε n)) ↔
      ∃ sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))),
        Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim)
          (WithinTamperFamily ℱ) (fun n _ => ε n) := by
  refine ⟨fun h => exists_sim_indistinguishableWithin_of_isNonMalleableCode cs ℱ
      (WithinTamperFamily ℱ) ε h fun _ _ _ hmem => hmem, ?_⟩
  rintro ⟨sim, hsim⟩ n f hf
  refine ⟨sim n f, fun s => ?_⟩
  exact Cslib.Probability.closeTo_coe_iff_dist_le.mp
    (closeTo_of_indistinguishableWithin_at () hsim
      (fun _ hadv => by simpa [WithinTamperFamily, hadv] using hf) s)

/-! ### 2. Codeword Equivalence Transport and Sequential Scheme Composition -/

/-- Transport a `CodingScheme` along a codeword equivalence `e : C ≃ C'`. -/
@[expose] noncomputable def CodingScheme.mapCodeword {S C C' : Type*}
    (cs : CodingScheme S C) (e : C ≃ C') : CodingScheme S C' where
  encode s := (cs.encode s).map e
  decode c' := cs.decode (e.symm c')
  correct s c' hc' := by
    rcases (PMF.mem_support_map_iff _ _ _).mp hc' with ⟨c, hc, rfl⟩
    simpa only [Equiv.symm_apply_apply] using cs.correct s c hc

/-- Conjugation law for `tamperExp` under `CodingScheme.mapCodeword`. -/
@[simp] theorem tamperExp_mapCodeword {S C C' : Type*} (cs : CodingScheme S C)
    (e : C ≃ C') (f' : C' → C') (s : S) :
    tamperExp (cs.mapCodeword e) f' s = tamperExp cs (fun c => e.symm (f' (e c))) s := by
  simp [tamperExp, CodingScheme.mapCodeword, PMF.map_comp, Function.comp_def]

/-- Concrete codeword-transport transfer: `Game.IndistinguishableWithin` transfers from `cs` to
`fun n => (cs n).mapCodeword (e n)` under conjugation `c ↦ (e n).symm (f' (e n c))`. -/
theorem indistinguishableWithin_mapCodeword {S C C' : ℕ → Type*}
    {SourceResource TargetResource : Type*}
    (cs : ∀ n, CodingScheme (S n) (C n)) (e : ∀ n, C n ≃ C' n)
    (sim : ∀ n, (C n → C n) → PMF (Option (Option (S n))))
    {SourceWithin : ℕ → SourceResource → TamperAdversary S C → Prop}
    {TargetWithin : ℕ → TargetResource → TamperAdversary S C' → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hWithin : ∀ n r (adv' : TamperAdversary S C'), TargetWithin n r adv' →
      SourceWithin n (mapRes n r)
        ⟨fun k c => (e k).symm (adv'.tamper k (e k c)), adv'.chooseMsg, adv'.distinguish⟩) :
    Game.IndistinguishableWithin
      (nmcRealGame fun n => (cs n).mapCodeword (e n))
      (nmcIdealGame fun n f' => sim n (fun c => (e n).symm (f' (e n c))))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r adv' hadv'
  have hreal : nmcRealGame (fun n => (cs n).mapCodeword (e n)) adv' n =
      nmcRealGame cs
        ⟨fun k c => (e k).symm (adv'.tamper k (e k c)), adv'.chooseMsg, adv'.distinguish⟩ n := by
    simp only [nmcRealGame, tamperExp_mapCodeword]
  rw [hreal]
  exact hsec n (mapRes n r) _ (hWithin n r adv' hadv')

/-- Sequential composition of an outer scheme `cs₁ : CodingScheme S M` with an inner scheme
`cs₂ : CodingScheme M C`: encode `s` via `(cs₁.encode s).bind cs₂.encode` and decode `c` via
`(cs₂.decode c).bind cs₁.decode`. -/
@[expose] noncomputable def CodingScheme.comp {S M C : Type*}
    (cs₁ : CodingScheme S M) (cs₂ : CodingScheme M C) : CodingScheme S C where
  encode s := (cs₁.encode s).bind cs₂.encode
  decode c := (cs₂.decode c).bind cs₁.decode
  correct s c hc := by
    rcases (PMF.mem_support_bind_iff _ _ _).mp hc with ⟨m, hm, hc'⟩
    rw [cs₂.correct m c hc', Option.bind_some, cs₁.correct s m hm]

/-- Lift an inner simulator `sim₂ : PMF (Option (Option M))` across an outer decoder `cs₁.decode`,
preserving `none` (`same*`) and mapping `some d` to `some (d.bind cs₁.decode)`. -/
@[expose] noncomputable def compSim {S M : Type*} (cs₁ : CodingScheme S M)
    (sim₂ : PMF (Option (Option M))) : PMF (Option (Option S)) :=
  sim₂.map (Option.map (Option.bind · cs₁.decode))

private theorem evalSim_compSim {S M : Type*} (cs₁ : CodingScheme S M)
    (sim₂ : PMF (Option (Option M))) {s : S} {m : M} (hm : m ∈ (cs₁.encode s).support) :
    (evalSim sim₂ m).map (Option.bind · cs₁.decode) = evalSim (compSim cs₁ sim₂) s := by
  simp only [evalSim, compSim, PMF.map_comp]
  congr 1
  funext o
  cases o with
  | none => simpa using cs₁.correct s m hm
  | some d => rfl

private theorem tamperExp_comp {S M C : Type*} (cs₁ : CodingScheme S M) (cs₂ : CodingScheme M C)
    (f : C → C) (s : S) :
    tamperExp (cs₁.comp cs₂) f s =
      (cs₁.encode s).bind fun m => (tamperExp cs₂ f m).map (Option.bind · cs₁.decode) := by
  simp [tamperExp, CodingScheme.comp, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Concrete composition transfer: if an inner scheme family `cs₂` is concretely indistinguishable
from `sim₂`, then `fun n => (cs₁ n).comp (cs₂ n)` is concretely indistinguishable from `compSim`
with no error amplification. -/
theorem indistinguishableWithin_comp {S M C : ℕ → Type*} {SourceResource TargetResource : Type*}
    (cs₁ : ∀ n, CodingScheme (S n) (M n)) (cs₂ : ∀ n, CodingScheme (M n) (C n))
    (sim₂ : ∀ n, (C n → C n) → PMF (Option (Option (M n))))
    {SourceWithin : ℕ → SourceResource → TamperAdversary M C → Prop}
    {TargetWithin : ℕ → TargetResource → TamperAdversary S C → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (h₂ : Game.IndistinguishableWithin (nmcRealGame cs₂) (nmcIdealGame sim₂) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hWithin : ∀ n r (adv : TamperAdversary S C), TargetWithin n r adv →
      SourceWithin n (mapRes n r)
        ⟨adv.tamper, fun k => (adv.chooseMsg k).bind (cs₁ k).encode,
          fun k m outM => match (cs₁ k).decode m with
            | some s => adv.distinguish k s (outM.bind (cs₁ k).decode)
            | none => PMF.pure false⟩) :
    Game.IndistinguishableWithin
      (nmcRealGame fun n => (cs₁ n).comp (cs₂ n))
      (nmcIdealGame fun n f => compSim (cs₁ n) (sim₂ n f))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  intro n r adv hadv
  let adv₂ : TamperAdversary M C :=
    ⟨adv.tamper, fun k => (adv.chooseMsg k).bind (cs₁ k).encode,
      fun k m outM => match (cs₁ k).decode m with
        | some s => adv.distinguish k s (outM.bind (cs₁ k).decode)
        | none => PMF.pure false⟩
  have hreal : nmcRealGame (fun k => (cs₁ k).comp (cs₂ k)) adv n = nmcRealGame cs₂ adv₂ n := by
    simp only [nmcRealGame, adv₂, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    rw [tamperExp_comp, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_
    simp [(cs₁ n).correct s m hm, PMF.bind_map, Function.comp_def]
  have hideal : nmcIdealGame (fun k f => compSim (cs₁ k) (sim₂ k f)) adv n =
      nmcIdealGame sim₂ adv₂ n := by
    simp only [nmcIdealGame, adv₂, PMF.bind_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    rw [← PMF.bind_const ((cs₁ n).encode s)
      ((evalSim (compSim (cs₁ n) (sim₂ n (adv.tamper n))) s).bind (adv.distinguish n s))]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun m hm => ?_
    rw [← evalSim_compSim (cs₁ n) (sim₂ n (adv.tamper n)) hm, PMF.bind_map]
    simp [(cs₁ n).correct s m hm, Function.comp_def]
  rw [hreal, hideal]
  exact h₂ n (mapRes n r) adv₂ (hWithin n r adv hadv)

/-- `IsNonMalleableCode` composition: any outer scheme `cs₁ : CodingScheme S M` composed with an
inner `ε`-non-malleable scheme `cs₂ : CodingScheme M C` yields an `ε`-non-malleable scheme
`cs₁.comp cs₂` against the same tampering family `ℱ`. -/
theorem isNonMalleableCode_comp {S M C : Type*} [Fintype S] [Fintype M]
    (cs₁ : CodingScheme S M) (cs₂ : CodingScheme M C) {ℱ : Set (C → C)} {ε : ℝ}
    (h₂ : IsNonMalleableCode cs₂ ℱ ε) :
    IsNonMalleableCode (cs₁.comp cs₂) ℱ ε := by
  intro f hf
  obtain ⟨sim₂, hsim₂⟩ := h₂ f hf
  refine ⟨compSim cs₁ sim₂, fun s => ?_⟩
  obtain ⟨m₀, _⟩ := (cs₁.encode s).support_nonempty
  have hε : 0 ≤ ε := dist_nonneg.trans (hsim₂ m₀)
  rw [tamperExp_comp]
  refine (Cslib.Probability.closeTo_ofReal_iff_dist_le hε).mp ?_
  rw [← PMF.bind_const (cs₁.encode s) (evalSim (compSim cs₁ sim₂) s)]
  refine Cslib.Probability.CloseTo.bind_right (cs₁.encode s) fun m hm => ?_
  rw [← evalSim_compSim cs₁ sim₂ hm]
  exact (Cslib.Probability.closeTo_of_dist_le_ofReal (hsim₂ m)).map _

/-! ### 3. Identity Coding Scheme and Lower-Bound / Simulator Separations -/

/-- The trivial identity coding scheme (`encode s = PMF.pure s`, `decode c = some c`). -/
@[expose] noncomputable def idCodingScheme (S : Type*) : CodingScheme S S where
  encode := PMF.pure
  decode := some
  correct _ _ hc := by
    rw [PMF.support_pure] at hc
    rw [Set.mem_singleton_iff.mp hc]

/-- Uniform fixed-output simulator for `idCodingScheme`: samples `x ← U(G)` and outputs
`some (some (f x))`. -/
@[expose] noncomputable def idUniformSim {G : Type*} [Fintype G] [Nonempty G]
    (f : G → G) : PMF (Option (Option G)) :=
  (PMF.uniformOfFintype G).map fun x => some (some (f x))

/-- Matching `1 - |G n|⁻¹` upper bound for `idCodingScheme`: against any tampering family,
`idUniformSim` achieves concrete indistinguishability error `1 - |G n|⁻¹`, matching
`not_indistinguishableWithin_idCodingScheme_additive` whenever `G n` has a nonzero element (and
matching the `1 / 2` barrier when `|G n| = 2`). -/
theorem indistinguishableWithin_idCodingScheme {G : ℕ → Type*} {Resource : Type*}
    [∀ n, Fintype (G n)] [∀ n, Nonempty (G n)]
    (Within : ℕ → Resource → TamperAdversary G G → Prop) :
    Game.IndistinguishableWithin (nmcRealGame fun n => idCodingScheme (G n))
      (nmcIdealGame fun _ f => idUniformSim f) Within
      (fun n _ => 1 - (Fintype.card (G n) : ℝ≥0)⁻¹) := by
  classical
  refine indistinguishableWithin_of_forall_dist_le _ (fun _ => Set.univ) _ Within _
    (fun _ _ _ _ => Set.mem_univ _) fun n f _ s => ?_
  have htamper : tamperExp (idCodingScheme (G n)) f s = PMF.pure (some (f s)) := by
    simp [tamperExp, idCodingScheme]
  have hsim : evalSim (idUniformSim f) s =
      (PMF.uniformOfFintype (G n)).map fun x => some (f x) := by
    simp [evalSim, idUniformSim, PMF.map_comp, Function.comp_def]
  rw [htamper, hsim, Cslib.Probability.PMF.dist_pure_left]
  have hle : ((Fintype.card (G n) : ℝ)⁻¹) ≤
      (((PMF.uniformOfFintype (G n)).map fun x => some (f x)) (some (f s))).toReal := by
    have h1 : (Fintype.card (G n) : ℝ≥0∞)⁻¹ ≤
        ((PMF.uniformOfFintype (G n)).map fun x => some (f x)) (some (f s)) := by
      simpa [PMF.uniformOfFintype_apply] using
        Cslib.Probability.PMF.le_map_apply (PMF.uniformOfFintype (G n)) (fun x => some (f x)) s
    simpa using ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1
  rw [NNReal.coe_sub, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast]
  · linarith
  · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)

/-- Concrete `1 / 2` additive lower bound for deterministic codes over a finite group `G n₀`:
when `encode` is a point mass on two distinct messages `s₀ ≠ s₁`, no simulator achieves
`ε n₀ r₀ < 1 / 2` even against pure additive offsets `(· + Δ)`. -/
theorem not_indistinguishableWithin_det_additive {S G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddGroup (G n)] [∀ n, Nonempty (S n)] (cs : ∀ n, CodingScheme (S n) (G n))
    {n₀ : ℕ} [Finite (G n₀)] {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) {c₀ c₁ : G n₀}
    (hc₀ : (cs n₀).encode s₀ = PMF.pure c₀) (hc₁ : (cs n₀).encode s₁ = PMF.pure c₁)
    (Within : ℕ → Resource → TamperAdversary S G → Prop) (ε : ℕ → Resource → ℝ≥0)
    {r₀ : Resource} (hε : ε n₀ r₀ < 1 / 2)
    (hWithin : ∀ (Δ : G n₀) (adv : TamperAdversary S G),
      adv.tamper n₀ = (· + Δ) → Within n₀ r₀ adv) :
    ¬ ∃ sim : ∀ n, (G n → G n) → PMF (Option (Option (S n))),
      Game.IndistinguishableWithin (nmcRealGame cs) (nmcIdealGame sim) Within ε := by
  classical
  rintro ⟨sim, hsim⟩
  obtain ⟨Δ, h0, d₁, hd₁, h1⟩ := exists_additive_tamper_mismatch_of_det (cs n₀) hne hc₀ hc₁
  have hc0 := closeTo_of_indistinguishableWithin_at r₀ hsim (hWithin Δ) s₀ {some s₁}
  have hc1 := closeTo_of_indistinguishableWithin_at r₀ hsim (hWithin Δ) s₁ {d₁}
  rw [h0, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.pure_apply_self, evalSim_apply_of_ne _ fun h => hne (Option.some.inj h).symm] at hc0
  rw [h1, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.pure_apply_self, evalSim_apply_of_ne _ hd₁] at hc1
  have hpair_ne : (some (some s₁) : Option (Option (S n₀))) ≠ some d₁ :=
    fun h => hd₁ (Option.some.inj h).symm
  have hsum : sim n₀ (· + Δ) (some (some s₁)) + sim n₀ (· + Δ) (some d₁) ≤ 1 := by
    calc sim n₀ (· + Δ) (some (some s₁)) + sim n₀ (· + Δ) (some d₁)
        = ∑ o ∈ ({some (some s₁), some d₁} : Finset (Option (Option (S n₀)))),
            sim n₀ (· + Δ) o := (Finset.sum_pair hpair_ne).symm
      _ ≤ ∑' o, sim n₀ (· + Δ) o := sum_le_tsum _
      _ = 1 := (sim n₀ (· + Δ)).tsum_coe
  have h2ε : (ε n₀ r₀ : ℝ≥0∞) + (ε n₀ r₀ : ℝ≥0∞) < 1 := by
    have hsum_real : (ε n₀ r₀ : ℝ) + (ε n₀ r₀ : ℝ) < 1 := by
      have h1 : (ε n₀ r₀ : ℝ) < 1 / 2 := hε
      linarith
    exact_mod_cast (show ε n₀ r₀ + ε n₀ r₀ < 1 from
      NNReal.coe_lt_coe.mp (by simpa only [NNReal.coe_add, NNReal.coe_one] using hsum_real))
  have htwo : (2 : ℝ≥0∞) ≤
      (sim n₀ (· + Δ) (some (some s₁)) + sim n₀ (· + Δ) (some d₁)) +
        ((ε n₀ r₀ : ℝ≥0∞) + (ε n₀ r₀ : ℝ≥0∞)) := by
    simpa only [one_add_one_eq_two, add_add_add_comm] using add_le_add hc0 hc1
  have hlt : (2 : ℝ≥0∞) < 1 + 1 :=
    htwo.trans_lt
      (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.one_ne_top hsum) hsum h2ε)
  rw [one_add_one_eq_two] at hlt
  exact lt_irrefl _ hlt

private noncomputable def additiveShiftAdversary (G : ℕ → Type*) [∀ n, AddGroup (G n)]
    [∀ n, Fintype (G n)] (n₀ : ℕ) (Δ₀ : G n₀) : TamperAdversary G G :=
  letI := Classical.propDecidable
  { tamper := fun m => if hm : m = n₀ then hm ▸ (· + Δ₀) else id
    chooseMsg := fun m => if hm : m = n₀ then hm ▸ PMF.uniformOfFintype (G n₀) else PMF.pure 0
    distinguish := fun m =>
      if hm : m = n₀ then hm ▸ fun s out => PMF.pure (decide (out = some (s + Δ₀)))
      else fun _ _ => PMF.pure false }

private theorem one_sub_card_inv_le_advantage_additiveShiftAdversary {G : ℕ → Type*}
    [∀ n, AddGroup (G n)] [∀ n, Fintype (G n)]
    (sim : ∀ n, (G n → G n) → PMF (Option (Option (G n))))
    {n₀ : ℕ} {Δ₀ : G n₀} (hΔ : Δ₀ ≠ 0) :
    1 - (Fintype.card (G n₀) : ℝ≥0)⁻¹ ≤
      Game.advantage (nmcRealGame (fun n => idCodingScheme (G n))
          (additiveShiftAdversary G n₀ Δ₀) n₀)
        (nmcIdealGame sim (additiveShiftAdversary G n₀ Δ₀) n₀) := by
  classical
  let adv := additiveShiftAdversary G n₀ Δ₀
  have hreal : nmcRealGame (fun n => idCodingScheme (G n)) adv n₀ = PMF.pure true := by
    simp only [nmcRealGame, adv, additiveShiftAdversary, dite_true]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun s _ => ?_).trans (PMF.bind_const _ _)
    simp [tamperExp, idCodingScheme]
  have hideal : (nmcIdealGame sim adv n₀) true ≤ (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ := by
    have hpt : ∀ s : G n₀, ((evalSim (sim n₀ (· + Δ₀)) s).bind
        fun out => PMF.pure (decide (out = some (s + Δ₀)))) true =
        sim n₀ (· + Δ₀) (some (some (s + Δ₀))) := by
      intro s
      have hne : (some (s + Δ₀) : Option (G n₀)) ≠ some s := fun h =>
        hΔ (add_eq_left.mp (Option.some.inj h))
      rw [Cslib.Probability.PMF.bind_pure_decide_eq_apply_true', evalSim_apply_of_ne _ hne]
    have hideal_eq : (nmcIdealGame sim adv n₀) true =
        (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ *
          ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀))) := by
      simp only [nmcIdealGame, adv, additiveShiftAdversary, dite_true]
      rw [PMF.bind_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
      convert hpt s
    have hinj : Function.Injective
        (fun s : G n₀ => (some (some (s + Δ₀)) : Option (Option (G n₀)))) :=
      fun _ _ h => add_right_cancel (Option.some.inj (Option.some.inj h))
    have hsum : ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀))) ≤ 1 := by
      calc ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀)))
          = ∑ o ∈ Finset.univ.image (fun s : G n₀ => some (some (s + Δ₀))),
              sim n₀ (· + Δ₀) o := (Finset.sum_image fun a _ b _ hab => hinj hab).symm
        _ ≤ ∑' o, sim n₀ (· + Δ₀) o := sum_le_tsum _
        _ = 1 := (sim n₀ (· + Δ₀)).tsum_coe
    rw [hideal_eq]
    calc (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ * ∑ s : G n₀, sim n₀ (· + Δ₀) (some (some (s + Δ₀)))
        ≤ (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum zero_le
      _ = (Fintype.card (G n₀) : ℝ≥0∞)⁻¹ := mul_one _
  have hsucc : (nmcIdealGame sim adv n₀).succProbability ≤ (Fintype.card (G n₀) : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
    exact hideal
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hsucc 1

/-- Matching `1 - |G n₀|⁻¹` advantage lower bound against `idCodingScheme` under nonzero
additive tampering: complements `indistinguishableWithin_idCodingScheme` and beats the `1 / 2`
generic deterministic lower bound whenever `|G n₀| ≥ 3`. -/
theorem not_indistinguishableWithin_idCodingScheme_additive {G : ℕ → Type*} {Resource : Type*}
    [∀ n, AddGroup (G n)] [∀ n, Fintype (G n)] (Within : ℕ → Resource → TamperAdversary G G → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} {Δ₀ : G n₀} (hΔ : Δ₀ ≠ 0)
    (hWithin : ∀ adv : TamperAdversary G G, adv.tamper n₀ = (· + Δ₀) → Within n₀ r₀ adv)
    (hε : ε n₀ r₀ < 1 - (Fintype.card (G n₀) : ℝ≥0)⁻¹) :
    ¬ ∃ sim : ∀ n, (G n → G n) → PMF (Option (Option (G n))),
      Game.IndistinguishableWithin (nmcRealGame fun n => idCodingScheme (G n))
        (nmcIdealGame sim) Within ε := by
  rintro ⟨sim, hsim⟩
  have hlow := one_sub_card_inv_le_advantage_additiveShiftAdversary sim hΔ
  have hadv := hsim n₀ r₀ (additiveShiftAdversary G n₀ Δ₀)
    (hWithin (additiveShiftAdversary G n₀ Δ₀) (by simp [additiveShiftAdversary]))
  exact not_lt_of_ge (hlow.trans hadv) hε

private noncomputable def sameSimConstAdversary {S C : ℕ → Type*} [∀ n, Nonempty (S n)]
    (n₀ : ℕ) (s₀ s₁ : S n₀) (c₁ : C n₀) : TamperAdversary S C :=
  letI := Classical.propDecidable
  { tamper := fun m => if hm : m = n₀ then hm ▸ Function.const (C n₀) c₁ else id
    chooseMsg := fun m =>
      if hm : m = n₀ then hm ▸ PMF.pure s₀ else PMF.pure (Classical.arbitrary (S m))
    distinguish := fun m =>
      if hm : m = n₀ then hm ▸ fun _ out => PMF.pure (decide (out = some s₁))
      else fun _ _ => PMF.pure false }

private theorem advantage_sameSimConstAdversary_eq_one {S C : ℕ → Type*} [∀ n, Nonempty (S n)]
    (cs : ∀ n, CodingScheme (S n) (C n)) {n₀ : ℕ} {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) {c₁ : C n₀}
    (hc₁ : c₁ ∈ ((cs n₀).encode s₁).support) :
    Game.advantage (nmcRealGame cs (sameSimConstAdversary n₀ s₀ s₁ c₁) n₀)
        (nmcIdealGame (fun _ _ => PMF.pure none) (sameSimConstAdversary n₀ s₀ s₁ c₁) n₀) = 1 := by
  classical
  let adv := sameSimConstAdversary n₀ s₀ s₁ c₁
  have hreal : nmcRealGame cs adv n₀ = PMF.pure true := by
    simp only [nmcRealGame, adv, sameSimConstAdversary, dite_true, PMF.pure_bind]
    have htamper : tamperExp (cs n₀) (Function.const (C n₀) c₁) s₀ = PMF.pure (some s₁) := by
      rw [tamperExp]
      exact Cslib.Probability.PMF.map_eq_pure_iff.mpr fun _ _ => (cs n₀).correct s₁ c₁ hc₁
    simp [htamper]
  have hideal : nmcIdealGame (fun _ _ => PMF.pure none) adv n₀ = PMF.pure false := by
    simp [nmcIdealGame, adv, sameSimConstAdversary, evalSim_pure_none, hne]
  rw [hreal, hideal, Game.advantage_pure_of_ne (fun h => Bool.noConfusion h)]

/-- Exact advantage `= 1` separation: no coding scheme is `< 1`-indistinguishable from the
`same*`-only simulator `fun _ _ => PMF.pure none` under constant tampering whenever `|S n₀| ≥ 2`.
-/
theorem not_indistinguishableWithin_sameSim_const {S C : ℕ → Type*} {Resource : Type*}
    [∀ n, Nonempty (S n)] (cs : ∀ n, CodingScheme (S n) (C n))
    (Within : ℕ → Resource → TamperAdversary S C → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} {s₀ s₁ : S n₀} (hne : s₀ ≠ s₁) {c₁ : C n₀}
    (hc₁ : c₁ ∈ ((cs n₀).encode s₁).support)
    (hWithin : ∀ adv : TamperAdversary S C,
      adv.tamper n₀ = Function.const (C n₀) c₁ → Within n₀ r₀ adv)
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin (nmcRealGame cs)
        (nmcIdealGame fun _ _ => PMF.pure none) Within ε := by
  intro hsec
  have hadv := hsec n₀ r₀ (sameSimConstAdversary n₀ s₀ s₁ c₁)
    (hWithin _ (by simp [sameSimConstAdversary]))
  rw [advantage_sameSimConstAdversary_eq_one cs hne hc₁] at hadv
  exact not_lt_of_ge hadv hε

end Cslib.Crypto.Primitives.NonMalleableCode
