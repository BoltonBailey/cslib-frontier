/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Compartment
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security Bounds, Query Costs, and Separations for Shamir Compartment Secret Sharing

This module lifts the information-theoretic conjunctive (`AND`) and disjunctive (`OR`) Shamir
compartment secret-sharing schemes of
`CslibFrontier/Crypto/Protocols/SecretSharing/Compartment.lean` into concrete finite-resource
`Game.IndistinguishableWithin` and `Game.SuccWithin` security theorems, key-sampling query bounds
(`OracleComp.IsCostBounded` / `ProbComp.IsQueryBounded`), computable reconstruction operators, and
sharp threshold and boundary separations:

1. **Computable Lagrange reconstruction (`@[expose] def`, no `noncomputable`):**
   * `computableConjReconstruct` and `computableDisjReconstruct`: computable Lagrange-at-zero
     field interpolation agreeing with `conjReconstruct` (`computableConjReconstruct_eq`,
     `computableConjReconstruct_conjShare`) and `disjShare` (`computableDisjReconstruct_disjShare`),
     avoiding `Classical.choose` in `computableDisjReconstruct` via `List.find?`.
2. **Probabilistic key samplers and query/cost upper bounds:**
   * `sampleShamirRandomness`, `sampleDisjKey`, and `sampleConjKey` draw uniform keys over
     finite fields `F : Type` (restricted to universe `0` because `ProbComp` targets
     `unifSpec : OracleSpec.{0, 0}`), matching `PMF.uniformOfFintype` while certifying
     `IsCostBounded` / `IsQueryBounded` upper bounds `∑ j, (comp j).threshold` for `DisjKey` vs
     `(m - 1) + ∑ j, (comp j).threshold` for `ConjKey`.
3. **Concrete privacy, full-other-compartment resilience, prediction, and reconstruction failure:**
   * `conjFullOtherLeak_indistinguishableWithin`: concrete `0`-advantage
     `Game.IndistinguishableWithin` on `accessSchemeViewGame` for `conjAccessScheme` whenever some
     compartment `j₀ κ` has `(compSlice (I κ) (j₀ κ)).card ≤ (comp κ (j₀ κ)).threshold`, even
     when `I κ` holds every share of every other compartment `j ≠ j₀`.
   * `disjIdealViewGame` and `disjUniform_indistinguishableWithin_ideal`: `0`-advantage concrete
     indistinguishability of `disjUniformAccessScheme` against an explicit ideal uniform-share
     game whenever every compartment stays at or below threshold.
   * `compartmentPredictGame`, `conjPredict_succWithin`, `disjPredict_succWithin`, and
     `compartmentReconstructFailGame`, `conjReconstructFail_succWithin`,
     `disjReconstructFail_succWithin`: `|F κ|⁻¹` uniform-secret guessing bounds on unauthorized
     views and `0`-error concrete reconstruction correctness against arbitrary secret-choosing
     adversaries.
4. **Sharp threshold-by-1 breaks and boundary separations (`m = 0`, `m = 1`, key law):**
   * `conjReconstructTest` and `disjReconstructTest`: computable `ProbComp Bool` distinguishers
     yielding exact `Game.advantage = 1` (`advantage_conjViewGame_insertOne`,
     `advantage_disjReconstructTest`) and `Game.succProbability = 1`
     (`succProbability_conjPredict_insertOne`, `succProbability_disjPredict_insertOne`) when
     adding one share pushes a starved `AND` compartment or any single `OR` compartment from `t`
     to `t + 1` (which callers pair with `Game.IndistinguishableWithin.not_of_lt` /
     `Game.SuccWithin.not_of_lt`).
   * Boundary theorems cover `m = 0` (`succProbability_conjReconstructFail_m_zero`: vacuous
     `conjAccess` vs `0` reconstruction causing failure probability `1` on secret `1`), `m = 1`
     (`conjShare_one_eq_disjShare`: coincidence of `AND` and `OR` shares), and deterministic
     `PMF.pure 0` key distributions (`disj_pureZero_singleton_advantage`,
     `conj_pureZero_topSingleton_advantage`) showing necessity of
     `SourceClass.translationInvariant`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Compartment.computableConjReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.computableDisjReconstruct`
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.sampleShamirRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.sampleDisjKey`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.sampleConjKey`
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjIdealViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.compartmentPredictGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.compartmentReconstructFailGame`
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjReconstructTest`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjReconstructTest`

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Compartment.computableConjReconstruct_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.computableConjReconstruct_conjShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.computableDisjReconstruct_disjShare`
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.eval_sampleDisjKey`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.isQueryBounded_sampleDisjKey`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.eval_sampleConjKey`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.isQueryBounded_sampleConjKey`
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjFullOtherLeak_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjUniform_indistinguishableWithin_ideal`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjPredict_succWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjPredict_succWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjReconstructFail_succWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disjReconstructFail_succWithin`
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.advantage_conjViewGame_insertOne`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.advantage_disjReconstructTest`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.succProbability_conjPredict_insertOne`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.succProbability_disjPredict_insertOne`
* `Cslib.Crypto.Protocols.SecretSharing.Compartment.succProbability_conjReconstructFail_m_zero`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conjShare_one_eq_disjShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.disj_pureZero_singleton_advantage`,
  `Cslib.Crypto.Protocols.SecretSharing.Compartment.conj_pureZero_topSingleton_advantage`

## References

The conjunctive and disjunctive Shamir compartment schemes are formalized in
`CslibFrontier/Crypto/Protocols/SecretSharing/Compartment.lean` ([Shamir1979], [KatzLindell2020]);
the concrete game wrappers, query-cost bounds, and threshold/boundary separations are this
module's formulation.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Compartment

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

/-! ### 1. Computable compartment Lagrange reconstruction -/

section ComputableReconstruction

private theorem computableSliceReconstruct_eq {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (j : Fin m)
    (s : Finset (Member n)) (σ : s → F) :
    (∑ i : compSlice s j,
      σ ⟨⟨j, i.val⟩, (mem_compSlice s j i.val).mp i.property⟩ *
        ∏ k ∈ Finset.univ.erase i,
          (0 - (comp j).point k.val) / ((comp j).point i.val - (comp j).point k.val)) =
      Shamir.reconstruct (comp j) (compSlice s j)
        (fun i => σ ⟨⟨j, i.val⟩, (mem_compSlice s j i.val).mp i.property⟩) := by
  simp only [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
    Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, Lagrange.eval_basis]

/-- Computable conjunctive compartment reconstruction summing per-compartment Lagrange-at-zero
interpolation across all `m` compartments. -/
@[expose] def computableConjReconstruct {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) (σ : s → F) : F :=
  ∑ j : Fin m, ∑ i : compSlice s j,
    σ ⟨⟨j, i.val⟩, (mem_compSlice s j i.val).mp i.property⟩ *
      ∏ k ∈ Finset.univ.erase i,
        (0 - (comp j).point k.val) / ((comp j).point i.val - (comp j).point k.val)

/-- `computableConjReconstruct` equals `conjReconstruct`. -/
theorem computableConjReconstruct_eq {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) (σ : s → F) :
    computableConjReconstruct comp s σ = conjReconstruct comp s σ :=
  Finset.sum_congr rfl fun j _ => computableSliceReconstruct_eq comp j s σ

/-- Computable conjunctive reconstruction recovers `secret` on authorized coalitions. -/
theorem computableConjReconstruct_conjShare {F : Type*} {m : ℕ} [NeZero m] {n : Fin m → ℕ}
    [Field F] (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k : ConjKey F n comp)
    (secret : F) {s : Finset (Member n)} (hs : (conjAccess n comp).authorized s) :
    computableConjReconstruct comp s (fun p => conjShare comp k secret p.val) = secret :=
  (computableConjReconstruct_eq comp s _).trans (conjReconstruct_conjShare comp k secret hs)

/-- Computable disjunctive reconstruction selecting the first authorized compartment in
`List.finRange m` without `Classical.choose`. -/
@[expose] def computableDisjReconstruct {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (s : Finset (Member n)) (σ : s → F) : F :=
  match (List.finRange m).find?
      (fun j => decide ((comp j).threshold + 1 ≤ (compSlice s j).card)) with
  | some j =>
    ∑ i : compSlice s j,
      σ ⟨⟨j, i.val⟩, (mem_compSlice s j i.val).mp i.property⟩ *
        ∏ k ∈ Finset.univ.erase i,
          (0 - (comp j).point k.val) / ((comp j).point i.val - (comp j).point k.val)
  | none => 0

/-- `computableDisjReconstruct` recovers `secret` on every `disjAccess`-authorized coalition. -/
theorem computableDisjReconstruct_disjShare {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (k : DisjKey F n comp)
    (secret : F) {s : Finset (Member n)} (hs : (disjAccess n comp).authorized s) :
    computableDisjReconstruct comp s (fun p => disjShare comp k secret p.val) = secret := by
  unfold computableDisjReconstruct
  rcases hfind : (List.finRange m).find?
    (fun j => decide ((comp j).threshold + 1 ≤ (compSlice s j).card)) with _ | j
  · obtain ⟨j, hj⟩ := hs
    simpa [hj] using List.find?_eq_none.mp hfind j (List.mem_finRange j)
  · exact (computableSliceReconstruct_eq comp j s fun p => disjShare comp k secret p.val).trans
      (Shamir.reconstruct_share_eq_secret (comp j) (k j) secret
        (by simpa [Shamir.authorized] using List.find?_some hfind))

end ComputableReconstruction

/-! ### 2. Key-sampling `ProbComp` programs and `IsCostBounded` / `IsQueryBounded` upper bounds -/

section KeySamplers

private theorem isCostBounded_pi_uniform {F : Type} [Fintype F] [Nonempty F] (n : ℕ)
    (cost : ℕ → ℕ) :
    (OracleComp.pi fun _ : Fin n => ProbComp.uniform F).IsCostBounded cost
      (n * cost (Fintype.card F - 1)) :=
  OracleComp.isCostBounded_pi fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Sample uniform Shamir tail randomness in `F : Type` via `params.threshold` draws from
`ProbComp.uniform F`. -/
@[expose] noncomputable def sampleShamirRandomness {F Party : Type} [Field F] [Fintype F]
    [Fintype Party] (params : Shamir.Params F Party) : ProbComp (Shamir.Randomness params) :=
  OracleComp.pi fun _ : Fin params.threshold => ProbComp.uniform F

/-- `sampleShamirRandomness` induces the uniform distribution on `Shamir.Randomness params`. -/
@[simp] theorem eval_sampleShamirRandomness {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) :
    ProbComp.eval (sampleShamirRandomness params) =
      PMF.uniformOfFintype (Shamir.Randomness params) :=
  ProbComp.eval_pi_uniform

/-- Arbitrary-cost bound for `sampleShamirRandomness` under any per-query cost `cost : ℕ → ℕ`. -/
theorem isCostBounded_sampleShamirRandomness {F Party : Type} [Field F] [Fintype F]
    [Fintype Party] (params : Shamir.Params F Party) (cost : ℕ → ℕ) :
    (sampleShamirRandomness params).IsCostBounded cost
      (params.threshold * cost (Fintype.card F - 1)) :=
  isCostBounded_pi_uniform (F := F) params.threshold cost

/-- Sample uniform disjunctive compartment keys in `F : Type`. -/
@[expose] noncomputable def sampleDisjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : ProbComp (DisjKey F n comp) :=
  OracleComp.pi fun j => sampleShamirRandomness (comp j)

/-- `sampleDisjKey` induces `PMF.uniformOfFintype (DisjKey F n comp)`. -/
@[simp] theorem eval_sampleDisjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    ProbComp.eval (sampleDisjKey comp) = PMF.uniformOfFintype (DisjKey F n comp) := by
  simp [sampleDisjKey, ProbComp.eval_pi, PMF.pi_uniformOfFintype]

/-- Weighted `IsCostBounded` query-cost bound for `sampleDisjKey`. -/
theorem isCostBounded_sampleDisjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (cost : ℕ → ℕ) :
    (sampleDisjKey comp).IsCostBounded cost
      (∑ j : Fin m, (comp j).threshold * cost (Fintype.card F - 1)) :=
  OracleComp.isCostBounded_pi_sum fun j => isCostBounded_sampleShamirRandomness (comp j) cost

/-- `sampleDisjKey` makes at most `∑ j, (comp j).threshold` uniform field queries. -/
theorem isQueryBounded_sampleDisjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (sampleDisjKey comp).IsQueryBounded (∑ j : Fin m, (comp j).threshold) := by
  simpa using isCostBounded_sampleDisjKey comp (fun _ => 1)

/-- Sample uniform conjunctive compartment keys in `F : Type` using `m - 1` outer additive pads
together with independent per-compartment Shamir randomness. -/
@[expose] noncomputable def sampleConjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) : ProbComp (ConjKey F n comp) := do
  let outer ← OracleComp.pi fun _ : Fin (m - 1) => ProbComp.uniform F
  let inner ← sampleDisjKey comp
  return ⟨outer, inner⟩

/-- `sampleConjKey` induces `PMF.uniformOfFintype (ConjKey F n comp)`. -/
@[simp] theorem eval_sampleConjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    ProbComp.eval (sampleConjKey comp) = PMF.uniformOfFintype (ConjKey F n comp) := by
  simp only [sampleConjKey, ProbComp.eval_bind, ProbComp.eval_pi_uniform, eval_sampleDisjKey,
    ProbComp.eval_pure]
  rw [← PMF.map_id (PMF.uniformOfFintype (ConjKey F n comp))]
  relabel_uniform
    (Equiv.mk (fun p => ⟨p.1, p.2⟩) (fun k => (k.outer, k.inner)) (fun _ => rfl) fun _ => rfl)

/-- Weighted `IsCostBounded` query-cost bound for `sampleConjKey`: `(m - 1)` outer draws plus
per-compartment draws. -/
theorem isCostBounded_sampleConjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) (cost : ℕ → ℕ) :
    (sampleConjKey comp).IsCostBounded cost
      ((m - 1) * cost (Fintype.card F - 1) +
        ∑ j : Fin m, (comp j).threshold * cost (Fintype.card F - 1)) :=
  ((isCostBounded_pi_uniform (F := F) (m - 1) cost).bind fun _ =>
    (isCostBounded_sampleDisjKey comp cost).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- `sampleConjKey` makes at most `(m - 1) + ∑ j, (comp j).threshold` uniform field queries. -/
theorem isQueryBounded_sampleConjKey {F : Type} {m : ℕ} {n : Fin m → ℕ} [Field F] [Fintype F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j))) :
    (sampleConjKey comp).IsQueryBounded ((m - 1) + ∑ j : Fin m, (comp j).threshold) := by
  simpa using isCostBounded_sampleConjKey comp (fun _ => 1)

end KeySamplers

/-! ### 3. Concrete privacy, full-other-compartment resilience, and unpredictability -/

section ConcretePrivacy

/-- Concrete `0`-advantage privacy for `conjAccessScheme` given a single starved compartment `j₀ κ`
with `(compSlice (I κ) (j₀ κ)).card ≤ (comp κ (j₀ κ)).threshold`, even if `I κ` holds all shares
of every other compartment `j ≠ j₀`. Over finite fields (`[Fintype (F κ)]`),
`SourceClass.translationInvariant` is inhabited by `PMF.uniformOfFintype`; over infinite fields it
is empty whenever `2 ≤ m κ` or some compartment threshold is positive (matching
`Compartment.conjView_eq_of_le`). -/
theorem conjFullOtherLeak_indistinguishableWithin {F : ℕ → Type*} {Resource : Type*}
    {m : ℕ → ℕ} [∀ κ, NeZero (m κ)] {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (ConjKey (F κ) (n κ) (comp κ)))
    (hP : ∀ κ, P κ ∈ SourceClass.translationInvariant (ConjKey (F κ) (n κ) (comp κ)))
    (I : ∀ κ, Finset (Member (n κ))) (j₀ : ∀ κ, Fin (m κ))
    (hle : ∀ κ, (compSlice (I κ) (j₀ κ)).card ≤ (comp κ (j₀ κ)).threshold)
    (m₀ m₁ : ∀ κ, F κ)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : I κ) → F κ) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun κ => conjAccessScheme (comp κ)) P I m₀ m₁ false)
      (accessSchemeViewGame (fun κ => conjAccessScheme (comp κ)) P I m₀ m₁ true)
      Within (fun _ _ => 0) :=
  accessSchemeView_indistinguishableWithin (fun κ => conjAccessScheme (comp κ)) P I hP
    (fun κ hauth => not_lt_of_ge (hle κ) (hauth (j₀ κ))) m₀ m₁ Within

/-- Ideal uniform-view game for disjunctive unauthorized coalitions: samples `I κ → F κ`
uniformly, independent of any secret. -/
@[expose] noncomputable def disjIdealViewGame {F Party : ℕ → Type*}
    [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)] [∀ κ, DecidableEq (Party κ)]
    (I : ∀ κ, Finset (Party κ))
    (D : (κ : ℕ) → ((i : I κ) → F κ) → Game) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype ((i : I κ) → F κ)).bind (D κ)

/-- **Ideal uniform-view simulation for uniform disjunctive sharing:** whenever `I κ` is
disjunctively unauthorized, `accessSchemeViewGame` over `disjUniformAccessScheme` has `0`
concrete distinguishing advantage against `disjIdealViewGame`. -/
theorem disjUniform_indistinguishableWithin_ideal {F : ℕ → Type*} {Resource : Type*}
    {m : ℕ → ℕ} {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Member (n κ)))
    (hI : ∀ κ, ¬ (disjAccess (n κ) (comp κ)).authorized (I κ))
    (m₀ m₁ : ∀ κ, F κ) (b : Bool)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : I κ) → F κ) → Game) → Prop) :
    Game.IndistinguishableWithin
      (accessSchemeViewGame
        (fun κ => disjUniformAccessScheme (comp κ)) (fun _ => PMF.uniformOfFintype _)
        I m₀ m₁ b)
      (disjIdealViewGame I) Within (fun _ _ => 0) := fun κ _ D _ => by
  change Game.advantage (((disjUniformAccessScheme (comp κ)).viewDist _ (I κ) _).bind (D κ)) _ ≤ 0
  rw [disjUniform_viewDist_eq (comp κ) (hI κ), disjIdealViewGame, Game.advantage_self]

/-- Uniform-secret guessing game on coalition `I κ`'s shares in scheme `S κ` under key
distribution `P κ`. -/
@[expose] noncomputable def compartmentPredictGame {F Key Party : ℕ → Type}
    [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)] [∀ κ, DecidableEq (F κ)]
    (S : ∀ κ, AccessScheme (F κ) (Key κ) (Party κ) (fun _ => F κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (A : (κ : ℕ) → ((i : I κ) → F κ) → ProbComp (F κ)) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (F κ)).bind fun s =>
    ((S κ).viewDist (P κ) (I κ) s).bind fun v =>
      (A κ v).eval.map fun s' => decide (s' = s)

/-- Conjunctive uniform-secret unpredictability: when compartment `j₀ κ` has at most threshold
shares under any translation-invariant key law, no adversary guesses better than `|F κ|⁻¹`. -/
theorem conjPredict_succWithin {F : ℕ → Type} {Resource : Type*} {m : ℕ → ℕ}
    [∀ κ, NeZero (m κ)] {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (ConjKey (F κ) (n κ) (comp κ)))
    (hP : ∀ κ, P κ ∈ SourceClass.translationInvariant (ConjKey (F κ) (n κ) (comp κ)))
    (I : ∀ κ, Finset (Member (n κ))) (j₀ : ∀ κ, Fin (m κ))
    (hle : ∀ κ, (compSlice (I κ) (j₀ κ)).card ≤ (comp κ (j₀ κ)).threshold)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : I κ) → F κ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin
      (compartmentPredictGame (fun κ => conjAccessScheme (comp κ)) P I)
      Within (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) :=
  SecretSharing.accessSchemePredict_succWithin (fun κ => conjAccessScheme (comp κ)) P I hP
    (fun κ hauth => not_lt_of_ge (hle κ) (hauth (j₀ κ))) Within

/-- Disjunctive uniform-secret unpredictability: when every compartment stays at or below threshold
under any translation-invariant key law, no adversary guesses better than `|F κ|⁻¹`. -/
theorem disjPredict_succWithin {F : ℕ → Type} {Resource : Type*} {m : ℕ → ℕ}
    {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (DisjKey (F κ) (n κ) (comp κ)))
    (hP : ∀ κ, P κ ∈ SourceClass.translationInvariant (DisjKey (F κ) (n κ) (comp κ)))
    (I : ∀ κ, Finset (Member (n κ)))
    (hI : ∀ κ, ¬ (disjAccess (n κ) (comp κ)).authorized (I κ))
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : I κ) → F κ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin
      (compartmentPredictGame (fun κ => disjAccessScheme (comp κ)) P I)
      Within (fun κ _ => (Fintype.card (F κ) : ℝ≥0)⁻¹) :=
  SecretSharing.accessSchemePredict_succWithin (fun κ => disjAccessScheme (comp κ)) P I hP hI
    Within

/-- Concrete reconstruction failure game against a secret-choosing adversary `A`: draws `s ← A κ`
and key `key ← P κ`, and outputs `true` iff `rec κ` fails to recover `s` from `I κ`'s shares. -/
@[expose] noncomputable def compartmentReconstructFailGame {F Key Party : ℕ → Type}
    [∀ κ, DecidableEq (F κ)] (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (share : ∀ κ, Key κ → F κ → Party κ → F κ)
    (rec : ∀ κ, ((i : I κ) → F κ) → F κ)
    (A : (κ : ℕ) → ProbComp (F κ)) (κ : ℕ) : Game :=
  (A κ).eval.bind fun s =>
    (P κ).bind fun key =>
      PMF.pure (decide (rec κ (fun p => share κ key s p.val) ≠ s))

private theorem accessSchemeReconstructFail_succWithin {F Key Party : ℕ → Type}
    {Resource : Type*} [∀ κ, DecidableEq (F κ)]
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (share : ∀ κ, Key κ → F κ → Party κ → F κ)
    (rec : ∀ κ, ((i : I κ) → F κ) → F κ)
    (hrec : ∀ κ key s, rec κ (fun p => share κ key s p.val) = s)
    (Within : ℕ → Resource → ((κ : ℕ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin (compartmentReconstructFailGame P I share rec) Within (fun _ _ => 0) :=
  fun κ _ A _ => by
    simp [compartmentReconstructFailGame, hrec, PMF.bind_const, Game.succProbability]

/-- **Concrete `AND` reconstruction correctness (`0` failure):** on every `conjAccess`-authorized
coalition with `[NeZero (m κ)]`, `computableConjReconstruct` fails with probability `0` for every
secret-choosing adversary class `Within`. -/
theorem conjReconstructFail_succWithin {F : ℕ → Type} {Resource : Type*} {m : ℕ → ℕ}
    [∀ κ, NeZero (m κ)] {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (ConjKey (F κ) (n κ) (comp κ))) (I : ∀ κ, Finset (Member (n κ)))
    (hauth : ∀ κ, (conjAccess (n κ) (comp κ)).authorized (I κ))
    (Within : ℕ → Resource → ((κ : ℕ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin
      (compartmentReconstructFailGame P I (fun κ => conjShare (comp κ))
        (fun κ => computableConjReconstruct (comp κ) (I κ)))
      Within (fun _ _ => 0) :=
  accessSchemeReconstructFail_succWithin P I (fun κ => conjShare (comp κ))
    (fun κ => computableConjReconstruct (comp κ) (I κ))
    (fun κ key s => computableConjReconstruct_conjShare (comp κ) key s (hauth κ)) Within

/-- **Concrete `OR` reconstruction correctness (`0` failure):** on every `disjAccess`-authorized
coalition, `computableDisjReconstruct` fails with probability `0` for every secret-choosing
adversary class `Within`. -/
theorem disjReconstructFail_succWithin {F : ℕ → Type} {Resource : Type*} {m : ℕ → ℕ}
    {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (DisjKey (F κ) (n κ) (comp κ))) (I : ∀ κ, Finset (Member (n κ)))
    (hauth : ∀ κ, (disjAccess (n κ) (comp κ)).authorized (I κ))
    (Within : ℕ → Resource → ((κ : ℕ) → ProbComp (F κ)) → Prop) :
    Game.SuccWithin
      (compartmentReconstructFailGame P I (fun κ => disjShare (comp κ))
        (fun κ => computableDisjReconstruct (comp κ) (I κ)))
      Within (fun _ _ => 0) :=
  accessSchemeReconstructFail_succWithin P I (fun κ => disjShare (comp κ))
    (fun κ => computableDisjReconstruct (comp κ) (I κ))
    (fun κ key s => computableDisjReconstruct_disjShare (comp κ) key s (hauth κ)) Within

end ConcretePrivacy

/-! ### 4. Sharp threshold-by-1 separations with computable distinguishers -/

section ThresholdSeparations

/-- Computable `ProbComp Bool` distinguisher evaluating `computableConjReconstruct` and checking
equality with `target κ`. -/
@[expose] def conjReconstructTest {F : ℕ → Type*} {m : ℕ → ℕ} {n : ∀ κ, Fin (m κ) → ℕ}
    [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Member (n κ))) (target : ∀ κ, F κ)
    (κ : ℕ) (v : (i : I κ) → F κ) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (computableConjReconstruct (comp κ) (I κ)) (target κ) v

/-- Computable `ProbComp Bool` distinguisher evaluating `computableDisjReconstruct` without a fixed
compartment index and checking equality with `target κ`. -/
@[expose] def disjReconstructTest {F : ℕ → Type*} {m : ℕ → ℕ} {n : ∀ κ, Fin (m κ) → ℕ}
    [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (I : ∀ κ, Finset (Member (n κ))) (target : ∀ κ, F κ)
    (κ : ℕ) (v : (i : I κ) → F κ) : ProbComp Bool :=
  accessSchemeReconstructDistinguisher (computableDisjReconstruct (comp κ) (I κ)) (target κ) v

private theorem compSlice_insert_self_card {m : ℕ} {n : Fin m → ℕ}
    (T : Finset (Member n)) (j₀ : Fin m) (i₀ : Fin (n j₀)) (hi₀ : i₀ ∉ compSlice T j₀) :
    (compSlice (insert ⟨j₀, i₀⟩ T) j₀).card = (compSlice T j₀).card + 1 := by
  rw [show compSlice (insert ⟨j₀, i₀⟩ T) j₀ = insert i₀ (compSlice T j₀) from
    Finset.ext fun _ => by simp [Member.mk.injEq, eq_comm], Finset.card_insert_of_notMem hi₀]

private theorem conjAccess_authorized_insert {F : Type*} {m : ℕ} {n : Fin m → ℕ} [Field F]
    (comp : ∀ j : Fin m, Shamir.Params F (Fin (n j)))
    {I T : Finset (Member n)} {j₀ : Fin m} {i₀ : Fin (n j₀)}
    (hI : I = insert ⟨j₀, i₀⟩ T)
    (hother : ∀ j ≠ j₀, (comp j).threshold + 1 ≤ (compSlice T j).card)
    (hle : (comp j₀).threshold ≤ (compSlice T j₀).card)
    (hi₀ : i₀ ∉ compSlice T j₀) :
    (conjAccess n comp).authorized I := fun j =>
  (eq_or_ne j j₀).elim
    (fun hj => hj ▸ hI ▸ compSlice_insert_self_card T j₀ i₀ hi₀ ▸ Nat.succ_le_succ hle)
    (fun hj => hI ▸ (hother j hj).trans
      (Finset.card_le_card (compSlice_mono (Finset.subset_insert _ T) j)))

/-- **Sharp `AND` threshold-by-1 break (`= 1` advantage):** when `T` holds at least
`(comp κ j).threshold + 1` members in all compartments `j ≠ j₀` and `(comp κ j₀).threshold` members
in `j₀`, and `I κ = insert ⟨j₀, i₀⟩ T` adds a single missing member in `j₀`, `conjReconstructTest`
achieves exact distinguishing advantage `1`. -/
theorem advantage_conjViewGame_insertOne {F : ℕ → Type*} {m : ℕ → ℕ} [∀ κ, NeZero (m κ)]
    {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (ConjKey (F κ) (n κ) (comp κ)))
    (I : ∀ κ, Finset (Member (n κ))) {κ : ℕ} (T : Finset (Member (n κ)))
    (j₀ : Fin (m κ)) (i₀ : Fin (n κ j₀)) (hI : I κ = insert ⟨j₀, i₀⟩ T)
    (hother : ∀ j ≠ j₀, (comp κ j).threshold + 1 ≤ (compSlice T j).card)
    (hle : (comp κ j₀).threshold ≤ (compSlice T j₀).card)
    (hi₀ : i₀ ∉ compSlice T j₀)
    (m₀ m₁ : ∀ κ, F κ) (hne : m₀ κ ≠ m₁ κ) :
    Game.advantage
      (accessSchemeViewGame (fun k => conjAccessScheme (comp k)) P I m₀ m₁ false
        (fun k v => (conjReconstructTest comp I m₁ k v).eval) κ)
      (accessSchemeViewGame (fun k => conjAccessScheme (comp k)) P I m₀ m₁ true
        (fun k v => (conjReconstructTest comp I m₁ k v).eval) κ) = 1 :=
  let hauth := conjAccess_authorized_insert (comp κ) hI hother hle hi₀
  advantage_accessSchemeViewGame_reconstruct
    (fun k => conjAccessScheme (comp k)) P I m₀ m₁ κ (computableConjReconstruct (comp κ) (I κ))
    (fun k v => (conjReconstructTest comp I m₁ k v).eval) (fun _ => rfl) hne
    (fun key _ => computableConjReconstruct_conjShare (comp κ) key (m₀ κ) hauth)
    (fun key _ => computableConjReconstruct_conjShare (comp κ) key (m₁ κ) hauth)

/-- **Sharp `OR` break via `disjReconstructTest`:** whenever `I κ` authorizes any compartment
(`(disjAccess (n κ) (comp κ)).authorized (I κ)`), the computable compartment-agnostic
distinguisher `disjReconstructTest` achieves advantage `1`. -/
theorem advantage_disjReconstructTest {F : ℕ → Type*} {m : ℕ → ℕ}
    {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (DisjKey (F κ) (n κ) (comp κ)))
    (I : ∀ κ, Finset (Member (n κ))) {κ : ℕ}
    (hauth : (disjAccess (n κ) (comp κ)).authorized (I κ))
    (m₀ m₁ : ∀ k, F k) (hne : m₀ κ ≠ m₁ κ) :
    Game.advantage
      (accessSchemeViewGame (fun k => disjAccessScheme (comp k)) P I m₀ m₁ false
        (fun k v => (disjReconstructTest comp I m₁ k v).eval) κ)
      (accessSchemeViewGame (fun k => disjAccessScheme (comp k)) P I m₀ m₁ true
        (fun k v => (disjReconstructTest comp I m₁ k v).eval) κ) = 1 :=
  advantage_accessSchemeViewGame_reconstruct
    (fun k => disjAccessScheme (comp k)) P I m₀ m₁ κ (computableDisjReconstruct (comp κ) (I κ))
    (fun k v => (disjReconstructTest comp I m₁ k v).eval) (fun _ => rfl) hne
    (fun key _ => computableDisjReconstruct_disjShare (comp κ) key (m₀ κ) hauth)
    (fun key _ => computableDisjReconstruct_disjShare (comp κ) key (m₁ κ) hauth)

private theorem succProbability_compartmentPredict_of_reconstruct {F Key Party : ℕ → Type}
    [∀ κ, Fintype (F κ)] [∀ κ, Nonempty (F κ)] [∀ κ, DecidableEq (F κ)]
    (S : ∀ κ, AccessScheme (F κ) (Key κ) (Party κ) (fun _ => F κ))
    (P : ∀ κ, PMF (Key κ)) (I : ∀ κ, Finset (Party κ))
    (rec : ∀ κ, ((i : I κ) → F κ) → F κ) {κ : ℕ}
    (hrec : ∀ key s, rec κ (fun p => (S κ).share key s p.val) = s) :
    Game.succProbability (compartmentPredictGame S P I (fun k v => pure (rec k v)) κ) = 1 := by
  simp [compartmentPredictGame, AccessScheme.viewDist, AccessStructure.viewDistOf,
    PMF.bind_map, hrec, Game.succProbability]

/-- Exact prediction success probability `1` for `computableConjReconstruct` when adding one share
makes all compartments reach threshold. -/
theorem succProbability_conjPredict_insertOne {F : ℕ → Type} {m : ℕ → ℕ} [∀ κ, NeZero (m κ)]
    {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (ConjKey (F κ) (n κ) (comp κ)))
    (I : ∀ κ, Finset (Member (n κ))) (κ : ℕ) (T : Finset (Member (n κ)))
    (j₀ : Fin (m κ)) (i₀ : Fin (n κ j₀)) (hI : I κ = insert ⟨j₀, i₀⟩ T)
    (hother : ∀ j ≠ j₀, (comp κ j).threshold + 1 ≤ (compSlice T j).card)
    (hle : (comp κ j₀).threshold ≤ (compSlice T j₀).card) (hi₀ : i₀ ∉ compSlice T j₀) :
    Game.succProbability
      (compartmentPredictGame (fun k => conjAccessScheme (comp k)) P I
        (fun k v => pure (computableConjReconstruct (comp k) (I k) v)) κ) = 1 :=
  succProbability_compartmentPredict_of_reconstruct (fun k => conjAccessScheme (comp k)) P I
    (fun k => computableConjReconstruct (comp k) (I k))
    fun key s => computableConjReconstruct_conjShare (comp κ) key s
      (conjAccess_authorized_insert (comp κ) hI hother hle hi₀)

/-- Exact prediction success probability `1` for `computableDisjReconstruct` when adding one share
in compartment `j₀` reaches threshold `t_{j₀} + 1`. -/
theorem succProbability_disjPredict_insertOne {F : ℕ → Type} {m : ℕ → ℕ}
    {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (DisjKey (F κ) (n κ) (comp κ)))
    (I : ∀ κ, Finset (Member (n κ))) (κ : ℕ) (T : Finset (Member (n κ)))
    (j₀ : Fin (m κ)) (i₀ : Fin (n κ j₀)) (hI : I κ = insert ⟨j₀, i₀⟩ T)
    (hle : (comp κ j₀).threshold ≤ (compSlice T j₀).card) (hi₀ : i₀ ∉ compSlice T j₀) :
    Game.succProbability
      (compartmentPredictGame (fun k => disjAccessScheme (comp k)) P I
        (fun k v => pure (computableDisjReconstruct (comp k) (I k) v)) κ) = 1 :=
  succProbability_compartmentPredict_of_reconstruct (fun k => disjAccessScheme (comp k)) P I
    (fun k => computableDisjReconstruct (comp k) (I k))
    fun key s => computableDisjReconstruct_disjShare (comp κ) key s
      ⟨j₀, hI ▸ compSlice_insert_self_card T j₀ i₀ hi₀ ▸ Nat.succ_le_succ hle⟩

end ThresholdSeparations

/-! ### 5. Boundary separations (`m = 0`, `m = 1`, and non-translation-invariant keys) -/

section BoundarySeparations

/-- Boundary (`m = 0`): `conjAccess` holds vacuously on every coalition (even `∅`), whereas
`computableConjReconstruct` evaluates identically to `0`, so the constant secret-`1` adversary
triggers reconstruction failure with exact probability `1`. -/
theorem succProbability_conjReconstructFail_m_zero {F : ℕ → Type} {n : ∀ _ : ℕ, Fin 0 → ℕ}
    [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin 0, Shamir.Params (F κ) (Fin (n κ j)))
    (P : ∀ κ, PMF (ConjKey (F κ) (n κ) (comp κ))) (I : ∀ κ, Finset (Member (n κ))) (κ : ℕ) :
    Game.succProbability
      (compartmentReconstructFailGame P I (fun k => conjShare (comp k))
        (fun k => computableConjReconstruct (comp k) (I k)) (fun _ => pure 1) κ) = 1 := by
  simp [compartmentReconstructFailGame, computableConjReconstruct, PMF.bind_const,
    Game.succProbability]

/-- Boundary (`m = 1`): conjunctive and disjunctive sharing produce identical shares for one
compartment (`m = 1` gives `Fin 0` outer randomness). -/
theorem conjShare_one_eq_disjShare {F : Type*} {n : Fin 1 → ℕ} [Field F]
    (comp : ∀ j : Fin 1, Shamir.Params F (Fin (n j))) (k : ConjKey F n comp) (secret : F)
    (p : Member n) :
    conjShare comp k secret p = disjShare comp k.inner secret p := by
  simp [conjShare, disjShare, Subsingleton.elim p.comp ⊤]

private theorem advantage_pureZero_singleton {Key : ℕ → Type*} [∀ κ, Zero (Key κ)]
    {F : ℕ → Type*} {m : ℕ → ℕ} {n : ∀ κ, Fin (m κ) → ℕ}
    [∀ κ, DecidableEq (F κ)]
    (S : ∀ κ, AccessScheme (F κ) (Key κ) (Member (n κ)) (fun _ => F κ))
    (p : ∀ κ, Member (n κ))
    (hzero : ∀ κ s, (S κ).share 0 s (p κ) = s)
    (m₀ m₁ : ∀ κ, F κ) {κ : ℕ} (hne : m₀ κ ≠ m₁ κ) :
    let I : ∀ k, Finset (Member (n k)) := fun k => {p k}
    let rec1 : ∀ k, ((i : I k) → F k) → F k :=
      fun k v => v ⟨p k, Finset.mem_singleton_self _⟩
    Game.advantage
      (accessSchemeViewGame S (fun _ => PMF.pure 0) I m₀ m₁ false
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) (m₁ k) v).eval) κ)
      (accessSchemeViewGame S (fun _ => PMF.pure 0) I m₀ m₁ true
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) (m₁ k) v).eval) κ) = 1 := by
  have hsupp (m : F κ) : ∀ k ∈ (PMF.pure (0 : Key κ)).support, (S κ).share k m (p κ) = m := by
    intro _ hk
    supp_cases hk
    exact hzero κ m
  exact advantage_accessSchemeViewGame_reconstruct S (fun _ => PMF.pure 0) (fun k => {p k})
    m₀ m₁ κ (fun v => v ⟨p κ, Finset.mem_singleton_self _⟩) _ (fun _ => rfl) hne
    (hsupp (m₀ κ)) (hsupp (m₁ κ))

/-- Key-distribution boundary (`disj`): when `DisjKey` uses the deterministic zero key `PMF.pure 0`,
privacy fails with exact advantage `1` even on a singleton `{⟨j₀ κ, i₀ κ⟩}` (which is unauthorized
whenever `1 ≤ (comp κ (j₀ κ)).threshold`), showing `SourceClass.translationInvariant` is
essential. -/
theorem disj_pureZero_singleton_advantage {F : ℕ → Type*} {m : ℕ → ℕ} {n : ∀ κ, Fin (m κ) → ℕ}
    [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (j₀ : ∀ κ, Fin (m κ)) (i₀ : ∀ κ, Fin (n κ (j₀ κ)))
    (m₀ m₁ : ∀ κ, F κ) {κ : ℕ} (hne : m₀ κ ≠ m₁ κ) :
    let I : ∀ k, Finset (Member (n k)) := fun k => {⟨j₀ k, i₀ k⟩}
    let rec1 : ∀ k, ((i : I k) → F k) → F k :=
      fun k v => v ⟨⟨j₀ k, i₀ k⟩, Finset.mem_singleton_self _⟩
    Game.advantage
      (accessSchemeViewGame (fun k => disjAccessScheme (comp k))
        (fun _ => PMF.pure 0) I m₀ m₁ false
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) (m₁ k) v).eval) κ)
      (accessSchemeViewGame (fun k => disjAccessScheme (comp k))
        (fun _ => PMF.pure 0) I m₀ m₁ true
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) (m₁ k) v).eval) κ) = 1 :=
  advantage_pureZero_singleton (fun k => disjAccessScheme (comp k))
    (fun k => ⟨j₀ k, i₀ k⟩)
    (fun κ s => Shamir.share_zero_randomness (comp κ (j₀ κ)) s (i₀ κ)) m₀ m₁ hne

/-- Key-distribution boundary (`conj`): when `ConjKey` uses the deterministic zero key `PMF.pure 0`,
privacy fails with exact advantage `1` on the single member `{⟨(⊤ : Fin (m κ)), i₀ κ⟩}` even when
`1 ≤ (comp κ ⊤).threshold` and `1 < m κ`, showing `SourceClass.translationInvariant` is
essential. -/
theorem conj_pureZero_topSingleton_advantage {F : ℕ → Type*} {m : ℕ → ℕ} [∀ κ, NeZero (m κ)]
    {n : ∀ κ, Fin (m κ) → ℕ} [∀ κ, Field (F κ)] [∀ κ, DecidableEq (F κ)]
    (comp : ∀ κ, ∀ j : Fin (m κ), Shamir.Params (F κ) (Fin (n κ j)))
    (i₀ : ∀ κ, Fin (n κ (⊤ : Fin (m κ))))
    (m₀ m₁ : ∀ κ, F κ) {κ : ℕ} (hne : m₀ κ ≠ m₁ κ) :
    let I : ∀ k, Finset (Member (n k)) := fun k => {⟨(⊤ : Fin (m k)), i₀ k⟩}
    let rec1 : ∀ k, ((i : I k) → F k) → F k :=
      fun k v => v ⟨⟨(⊤ : Fin (m k)), i₀ k⟩, Finset.mem_singleton_self _⟩
    Game.advantage
      (accessSchemeViewGame (fun k => conjAccessScheme (comp k))
        (fun _ => PMF.pure 0) I m₀ m₁ false
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) (m₁ k) v).eval) κ)
      (accessSchemeViewGame (fun k => conjAccessScheme (comp k))
        (fun _ => PMF.pure 0) I m₀ m₁ true
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) (m₁ k) v).eval) κ) = 1 :=
  advantage_pureZero_singleton (fun k => conjAccessScheme (comp k))
    (fun k => ⟨(⊤ : Fin (m k)), i₀ k⟩)
    (fun κ s => by
      simp [conjAccessScheme, conjShare, show (0 : ConjKey _ _ _).outer = 0 from rfl,
        show (0 : ConjKey _ _ _).inner = 0 from rfl, Shamir.share_zero_randomness]) m₀ m₁ hne

end BoundarySeparations

end Cslib.Crypto.Protocols.SecretSharing.Compartment
