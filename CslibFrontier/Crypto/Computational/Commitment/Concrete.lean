/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Concrete security bounds for Naor bit commitments

This module lifts Naor's PRG-based bit commitment binding and hiding bounds
(`CslibFrontier/Crypto/Computational/Commitment.lean`) into the concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` framework
(`CslibFrontier/Crypto/Game/Concrete.lean`):

* **Naor statistical binding (`naorBinding_succWithin`, `naorBindingParallel_succWithin`,
  `naorBindingParallel_threeMul_succWithin`)**: concrete single-instance binding bound
  `(2 ^ (2 * n) : ℝ≥0) / 2 ^ length n` and joint `rep`-parallel independent binding amplification
  bound `((2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) ^ rep n` against joint adversaries receiving all
  `rep n` challenges simultaneously (and `(1 / 2 : ℝ≥0) ^ (n * rep n)` when `3 * n ≤ length n`).
* **Naor computational hiding (`naorHiding_indistinguishableWithin_of_reduction_within`,
  `generableStatefulHiding_naorCommit_of_prgWithin`)**: conditional concrete reduction step
  lifting concrete PRG indistinguishability into `Game.IndistinguishableWithin` for
  `naorHidingGame`, explicitly scoped per `#5285` / `#5293`, together with asymptotic recovery to
  `GenerableStatefulHiding (naorCommit generator)`.
-/

@[expose] public section

namespace Cslib.Crypto.Commitment

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete and joint parallel statistical binding of Naor bit commitments -/

section NaorBindingConcrete

/-- Single-instance statistical binding experiment for `naorCommit generator`: sample a uniform
`length`-bit receiver string `r`, run adversary `A r`, and accept iff `A r` returns two `n`-bit
seeds `(s₀, s₁)` opening the same commitment to `false` and `true`. -/
noncomputable def naorBindingExperiment (generator : List Bool → List Bool) (length n : ℕ)
    (A : List Bool → ProbComp (List Bool × List Bool)) : Experiment := do
  let r ← BitString.sampleList length
  let (s₀, s₁) ← A r
  return decide (s₀.length = n ∧ s₁.length = n ∧
    naorCommit generator r false s₀ = naorCommit generator r true s₁)

/-- Joint `rep`-fold parallel statistical binding experiment: draw `rep` independent `length`-bit
receiver strings simultaneously via `OracleComp.replicateFin`, run the joint adversary `A` on the
full challenge tuple `rs`, and accept iff `A rs` produces valid opening collisions on every copy
`i : Fin rep`. -/
noncomputable def naorBindingParallelExperiment (generator : List Bool → List Bool)
    (length n rep : ℕ)
    (A : (Fin rep → List Bool) → ProbComp (Fin rep → List Bool × List Bool)) :
    Experiment := do
  let rs ← OracleComp.replicateFin rep (BitString.sampleList length)
  let outs ← A rs
  return decide (∀ i : Fin rep,
    (outs i).1.length = n ∧ (outs i).2.length = n ∧
      naorCommit generator (rs i) false (outs i).1 =
        naorCommit generator (rs i) true (outs i).2)

private theorem eval_replicateFin_sampleList (len rep : ℕ) :
    ProbComp.eval (OracleComp.replicateFin rep (BitString.sampleList len)) =
      (PMF.pi (fun _ : Fin rep => PMF.uniformOfFintype (BitString len))).map
        (fun u i => List.ofFn (u i)) := by
  have hcoord : ProbComp.eval (BitString.sampleList len) =
      ProbComp.eval (List.ofFn <$> ProbComp.uniform (BitString len)) := by
    rw [BitString.eval_sampleList, ProbComp.eval_map, ProbComp.eval_uniform]
    rfl
  have hpi : ProbComp.eval (OracleComp.replicateFin rep (BitString.sampleList len)) =
      ProbComp.eval
        (OracleComp.replicateFin rep (List.ofFn <$> ProbComp.uniform (BitString len))) :=
    ProbComp.eval_pi_congr fun _ => hcoord
  rw [hpi, ProbComp.eval_replicateFin_map_coords, ProbComp.eval_replicateFin,
    ProbComp.eval_uniform]

private theorem naorBindingProb_eq_uniform_toOuterMeasure
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ) :
    naorBindingProb generator length n =
      (PMF.uniformOfFintype (BitString (length n))).toOuterMeasure
        {r | ¬ NaorBinding generator n (List.ofFn r)} := by
  rw [naorBindingProb, BitString.uniformList, PMF.toOuterMeasure_map_apply]
  rfl

private theorem naorBindingProb_ne_top (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (n : ℕ) : naorBindingProb generator length n ≠ ⊤ := by
  rw [naorBindingProb]
  exact Probability.PMF.toOuterMeasure_ne_top _ _

private theorem eval_bind_bool_toOuterMeasure_le {α β : Type} (p : PMF α)
    (f : α → ProbComp β) (d : α → β → Bool) (bad : Set α)
    (hgood : ∀ x ∉ bad, ∀ outs, d x outs = false) :
    (p.bind fun x => (ProbComp.eval (f x)).bind fun outs =>
        ProbComp.eval (pure (d x outs))).toOuterMeasure {true} ≤
      p.toOuterMeasure bad := by
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add p _ bad {true} 0 ?_).trans
    (by simp only [add_zero, le_rfl])
  intro x _ hx
  have hzero : (fun outs : β => ProbComp.eval (pure (d x outs))) = fun _ => PMF.pure false :=
    funext fun outs => by rw [ProbComp.eval_pure, hgood x hx outs]
  simp only [hzero, PMF.bind_const, PMF.toOuterMeasure_apply_singleton, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, le_refl]

private theorem naorBindingExperiment_true_le
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ)
    (A : List Bool → ProbComp (List Bool × List Bool)) :
    ProbComp.eval (naorBindingExperiment generator (length n) n A) true ≤
      naorBindingProb generator length n := by
  rw [naorBindingExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
    ← PMF.toOuterMeasure_apply_singleton, naorBindingProb]
  simp only [ProbComp.eval_bind]
  refine eval_bind_bool_toOuterMeasure_le (BitString.uniformList (length n)) A
    (fun r outs => decide (outs.1.length = n ∧ outs.2.length = n ∧
      naorCommit generator r false outs.1 = naorCommit generator r true outs.2))
    {r | ¬ NaorBinding generator n r} ?_
  intro r hr ⟨s₀, s₁⟩
  rw [decide_eq_false_iff_not]
  exact fun ⟨hs₀, hs₁, heq⟩ => hr fun h => h s₀ s₁ hs₀ hs₁ heq

private theorem naorBindingParallelExperiment_true_le
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n rep : ℕ)
    (A : (Fin rep → List Bool) → ProbComp (Fin rep → List Bool × List Bool)) :
    ProbComp.eval (naorBindingParallelExperiment generator (length n) n rep A) true ≤
      naorBindingProb generator length n ^ rep := by
  let p := fun _ : Fin rep => PMF.uniformOfFintype (BitString (length n))
  let bad : Fin rep → Set (BitString (length n)) :=
    fun _ => {r | ¬ NaorBinding generator n (List.ofFn r)}
  simp only [naorBindingParallelExperiment, ProbComp.eval_bind, eval_replicateFin_sampleList,
    PMF.bind_map, Function.comp_def, ← PMF.toOuterMeasure_apply_singleton]
  calc
    ((PMF.pi p).bind fun u => (ProbComp.eval (A fun i => List.ofFn (u i))).bind fun outs =>
        ProbComp.eval (pure (decide (∀ i : Fin rep,
          (outs i).1.length = n ∧ (outs i).2.length = n ∧
            naorCommit generator (List.ofFn (u i)) false (outs i).1 =
              naorCommit generator (List.ofFn (u i)) true (outs i).2)))).toOuterMeasure {true}
      ≤ (PMF.pi p).toOuterMeasure {u | ∀ i, u i ∈ bad i} := by
        refine eval_bind_bool_toOuterMeasure_le (PMF.pi p)
          (fun u => A fun i => List.ofFn (u i)) _ {u | ∀ i, u i ∈ bad i} ?_
        intro u hu outs
        obtain ⟨i, hi⟩ := not_forall.mp (fun h => hu (Set.mem_ofPred_eq.mpr h))
        have hbind : NaorBinding generator n (List.ofFn (u i)) := by simpa [bad] using hi
        rw [decide_eq_false_iff_not, not_forall]
        exact ⟨i, fun ⟨hs₀, hs₁, heq⟩ => hbind _ _ hs₀ hs₁ heq⟩
    _ = ∏ i : Fin rep, (p i).toOuterMeasure (bad i) :=
        Probability.PMF.toOuterMeasure_pi_forall p bad
    _ = naorBindingProb generator length n ^ rep := by
        dsimp only [p, bad]
        simp only [← naorBindingProb_eq_uniform_toOuterMeasure generator length n,
          Finset.prod_const, Finset.card_fin]

/-- Single-instance Naor binding failure probability is bounded by
`naorBindingError generator length n`. -/
theorem succProbability_naorBindingExperiment_le
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n : ℕ)
    (A : List Bool → ProbComp (List Bool × List Bool)) :
    Experiment.succProbability (naorBindingExperiment generator (length n) n A) ≤
      naorBindingError generator length n := by
  have := naorBindingProb_ne_top generator length n
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability, naorBindingError] using
    naorBindingExperiment_true_le generator length n A

/-- Joint parallel `rep`-fold Naor binding failure probability is bounded by
`(naorBindingError generator length n) ^ rep` for every adversary receiving all `rep` challenges
simultaneously. -/
theorem succProbability_naorBindingParallelExperiment_le
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (n rep : ℕ)
    (A : (Fin rep → List Bool) → ProbComp (Fin rep → List Bool × List Bool)) :
    Experiment.succProbability
        (naorBindingParallelExperiment generator (length n) n rep A) ≤
      (naorBindingError generator length n) ^ rep := by
  have := naorBindingProb_ne_top generator length n
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability, naorBindingError] using
    naorBindingParallelExperiment_true_le generator length n rep A

private lemma naorBindingError_le_div {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length) (n : ℕ) :
    naorBindingError generator length n ≤ (2 ^ (2 * n) : ℝ≥0) / 2 ^ length n := by
  have := naorBindingProb_ne_top generator length n
  ennreal_to_nnreal [naorBindingError] using naorBindingProb_le hlen n

/-- Concrete single-instance `SuccWithin` binding bound `(2 ^ (2 * n) : ℝ≥0) / 2 ^ length n` for
`naorCommit generator`. -/
theorem naorBinding_succWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length)
    (Within : ℕ → Resource → (∀ _ : ℕ, List Bool → ProbComp (List Bool × List Bool)) → Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (naorBindingExperiment generator (length n) n (A n)))
      Within (fun n _ => (2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) :=
  fun n _ A _ => (succProbability_naorBindingExperiment_le generator length n (A n)).trans
    (naorBindingError_le_div hlen n)

/-- Concrete joint `rep n`-parallel `SuccWithin` binding amplification bound
`((2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) ^ rep n` for `naorCommit generator`. -/
theorem naorBindingParallel_succWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length) (rep : ℕ → ℕ)
    (Within : ℕ → Resource →
      (∀ n : ℕ, (Fin (rep n) → List Bool) → ProbComp (Fin (rep n) → List Bool × List Bool)) →
        Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (naorBindingParallelExperiment generator (length n) n (rep n) (A n)))
      Within (fun n _ => ((2 ^ (2 * n) : ℝ≥0) / 2 ^ length n) ^ rep n) :=
  fun n _ A _ =>
    (succProbability_naorBindingParallelExperiment_le generator length n (rep n) (A n)).trans
      (pow_le_pow_left (naorBindingError_le_div hlen n) _)

/-- When `3 * n ≤ length n`, joint `rep n`-parallel Naor binding succeeds with probability at most
`(1 / 2 : ℝ≥0) ^ (n * rep n)`. -/
theorem naorBindingParallel_threeMul_succWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hlen : ∀ s, (generator s).length = length s.length)
    (hstretch : ∀ n, 3 * n ≤ length n) (rep : ℕ → ℕ)
    (Within : ℕ → Resource →
      (∀ n : ℕ, (Fin (rep n) → List Bool) → ProbComp (Fin (rep n) → List Bool × List Bool)) →
        Prop) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (naorBindingParallelExperiment generator (length n) n (rep n) (A n)))
      Within (fun n _ => (1 / 2 : ℝ≥0) ^ (n * rep n)) := by
  intro n _ A _
  calc Experiment.succProbability
        (naorBindingParallelExperiment generator (length n) n (rep n) (A n))
      ≤ (naorBindingError generator length n) ^ rep n :=
        succProbability_naorBindingParallelExperiment_le generator length n (rep n) (A n)
    _ ≤ ((1 / 2 : ℝ≥0) ^ n) ^ rep n :=
        pow_le_pow_left (naorBindingError_le_of_three_mul hlen n (hstretch n)) _
    _ = (1 / 2 : ℝ≥0) ^ (n * rep n) := by rw [← pow_mul]

end NaorBindingConcrete

/-! ### Conditional concrete reduction step and asymptotic recovery for Naor hiding -/

section NaorHidingConcrete

/-- Two-world hiding game for `naorCommit generator` against a stateful `CommitmentReceiver`
with auxiliary input family `aux`. -/
noncomputable def naorHidingGame (generator : List Bool → List Bool) (aux : ℕ → List Bool)
    (bit : Bool) (receiver : CommitmentReceiver) (n : ℕ) : Game :=
  ProbComp.eval (commitmentHidingGame (naorCommit generator) receiver (aux n) bit n)

/-- **Conditional concrete Naor-hiding step (`#5293`), not a standalone `[Naor1991]` Section 2
endpoint:** transfers a caller-supplied concrete PRG indistinguishability bound `hPRG` on
`PRGWithin` into `Game.IndistinguishableWithin` for `naorHidingGame generator aux` on `Within`.
Leaves TM/Word-RAM step-count and `#5285` description-size preservation for the induced PRG
distinguishers `fun k pad => naorReceiverDistinguisher receiver b ((k, aux k), pad)` to the
caller-supplied admissibility witnesses `hFalse` and `hTrue`. See
`generableStatefulHiding_naorCommit_of_prgWithin` for asymptotic uniform recovery. -/
theorem naorHiding_indistinguishableWithin_of_reduction_within
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {aux : ℕ → List Bool} {PRGRes Resource : Type*}
    {PRGWithin : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (length n)) (D n))
      PRGWithin εPRG)
    {Within : ℕ → Resource → CommitmentReceiver → Prop}
    (mapFalse mapTrue : ℕ → Resource → PRGRes)
    (hFalse : ∀ n r receiver, Within n r receiver →
      PRGWithin n (mapFalse n r)
        (fun k pad => naorReceiverDistinguisher receiver false ((k, aux k), pad)))
    (hTrue : ∀ n r receiver, Within n r receiver →
      PRGWithin n (mapTrue n r)
        (fun k pad => naorReceiverDistinguisher receiver true ((k, aux k), pad))) :
    Game.IndistinguishableWithin
      (naorHidingGame generator aux false)
      (naorHidingGame generator aux true)
      Within (fun n r => εPRG n (mapFalse n r) + εPRG n (mapTrue n r)) := by
  intro n r receiver hw
  have h0 := hPRG n (mapFalse n r)
    (fun k pad => naorReceiverDistinguisher receiver false ((k, aux k), pad))
    (hFalse n r receiver hw)
  have h1 := hPRG n (mapTrue n r)
    (fun k pad => naorReceiverDistinguisher receiver true ((k, aux k), pad))
    (hTrue n r receiver hw)
  exact (advantage_commitmentHidingGame_naorCommit_le generator (length n) receiver
    (aux n) n).trans (add_le_add h0 h1)

/-- Asymptotic recovery for uniform Naor commitment hiding: derives `GenerableStatefulHiding
(naorCommit generator)` from concrete PRG indistinguishability `hPRG` over `PRGWithin` along
schedules in `PolyPRGRes`, just as `PseudorandomGenerator.naorGenerableStatefulHiding` derives it
from `PseudorandomGenerator`. -/
theorem generableStatefulHiding_naorCommit_of_prgWithin
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    {PRGRes : Type*}
    {PRGWithin : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0}
    (PolyPRGRes : (ℕ → PRGRes) → Prop)
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (length n)) (D n))
      PRGWithin εPRG)
    (hsched : ∀ D, Probability.IsPPT encBool D →
      ∃ r : ℕ → PRGRes, PolyPRGRes r ∧ ∀ᶠ n in Filter.atTop, PRGWithin n (r n) D)
    (hneg : ∀ r : ℕ → PRGRes, PolyPRGRes r → Negligible (fun n => εPRG n (r n))) :
    GenerableStatefulHiding (naorCommit generator) := by
  intro aux haux
  let Within : ℕ → (PRGRes × PRGRes) → CommitmentReceiver → Prop := fun n r receiver =>
    PRGWithin n r.1 (fun k pad => naorReceiverDistinguisher receiver false ((k, aux k), pad)) ∧
    PRGWithin n r.2 (fun k pad => naorReceiverDistinguisher receiver true ((k, aux k), pad))
  have hwithin := naorHiding_indistinguishableWithin_of_reduction_within hPRG
    (Within := Within) (fun _ r => r.1) (fun _ r => r.2)
    (fun _ _ _ hw => hw.1) (fun _ _ _ hw => hw.2)
  refine hwithin.indistinguishable (fun r => PolyPRGRes (Prod.fst ∘ r) ∧ PolyPRGRes (Prod.snd ∘ r))
    ?_ (fun r hr => (hneg _ hr.1).add (hneg _ hr.2))
  intro receiver hR
  obtain ⟨r0, hr0, hw0⟩ := hsched _ (isPPT_naorReceiverDistinguisher hR haux false)
  obtain ⟨r1, hr1, hw1⟩ := hsched _ (isPPT_naorReceiverDistinguisher hR haux true)
  exact ⟨fun n => (r0 n, r1 n), ⟨hr0, hr1⟩, hw0.and hw1⟩

end NaorHidingConcrete

end Cslib.Crypto.Commitment
