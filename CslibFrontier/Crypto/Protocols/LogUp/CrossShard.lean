/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.LogUp
public import CslibFrontier.Crypto.Protocols.LogUp.BatchedAndSubtable
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Algebra.CharP.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop

/-!
# Extension-Field Cross-Shard LogUp and 2-Challenge `(γ, β)` Memory Bus Soundness

Extends `CslibFrontier.Crypto.Protocols.LogUp` and
`CslibFrontier.Crypto.Protocols.LogUp.BatchedAndSubtable` to multi-shard lookup conservation and
2-challenge `(γ, β)` row-fingerprinted memory buses over arbitrary finite fields `F` of
characteristic `p` (`CharP F p`, including prime-field extensions):

1. **Cross-Shard Conservation Algebra**: summing shard partial sums `∑ s, Σ_s(β) = 0` is equivalent
   to the flattened global LogUp identity (`crossShard_conservation_iff`).
2. **Cross-Shard `k`-Challenge Pole-Avoiding LogUp Game** (`crossShardLogUpVerifyGame`): concrete
   `Game.SuccWithin` soundness `((D_bus n r : ℝ≥0) / |F|) ^ (k n)` and
   `Game.IndistinguishableWithin` completeness `(k n : ℝ≥0) * ((D_bus n r : ℝ≥0) / |F|)`.
3. **2-Challenge `(γ, β)` Memory Bus** (`twoChallengeBusVerifyGame`): compresses width-`rowWidth`
   rows using `Cslib.Probability.polynomialHash`, proves nonzero mapped residue preservation under
   collision-free projections (`exists_logUpCoeff_map_ne_zero`), and establishes concrete soundness
   `(((rowWidth - 1) * D_bus n r : ℕ) : ℝ≥0) / |F| + ((D_bus n r : ℝ≥0) / |F|) ^ (k n)` and
   pole-avoidance completeness `(k n : ℝ≥0) * ((D_bus n r : ℝ≥0) / |F|)`.

## Scope

Original information-theoretic formalization extending [Habock2022]; no primary-source locators are
claimed. Key model boundaries:

* **Single shared `γ` vs `k n` independent `β`s:** `twoChallengeBusVerifyGame` draws one shared
  `γ ← uniform F` followed by `k n` independent `βs ← uniform (Fin (k n) → F)`. Taking `k n > 1`
  amplifies only `(D_bus / |F|) ^ (k n)`, while `((rowWidth - 1) * D_bus) / |F|` remains linear in
  `1 / |F|`.
* **Fixed field and dimensions:** `F : Type`, shard count `S`, and row width `rowWidth` are fixed
  per theorem (concrete fixed-field bounds rather than `n`-indexed families).
* **Non-adaptive provers:** `CrossShardLogUpProver` and `TwoChallengeBusProver` commit their table,
  per-shard witnesses, and multiplicities before challenges are sampled.
* **Explicit pole avoidance:** both games enforce `βs u + x ≠ 0` and `βs u + y ≠ 0` on every
  coordinate (avoiding Lean's `0⁻¹ = 0` at poles), incurring completeness error
  `(k n : ℝ≥0) * ((D_bus n r : ℝ≥0) / |F|)`; honest row equality in `twoChallengeBusVerifyGame`
  holds for every `γ` (including `γ` colliding distinct table rows), so pole avoidance is the sole
  completeness loss.
* **Characteristic guard on `ℕ`-valued multiplicities:** soundness over `CharP F p` requires
  `(batchLogUpFlat shardWitness).length < p` and `∀ j, globalShardMult shardMult j < p`.
* Polynomial commitments, IOP compilation, Fiat–Shamir, and zero-knowledge blinding are out of
  scope.

## Main definitions

* `Cslib.Crypto.Protocols.LogUp.globalShardMult`,
  `Cslib.Crypto.Protocols.LogUp.shardLogUpPartialSum`.
* `Cslib.Crypto.Protocols.LogUp.CrossShardLogUpWitness`,
  `Cslib.Crypto.Protocols.LogUp.CrossShardLogUpWitness.verifyGame`,
  `Cslib.Crypto.Protocols.LogUp.CrossShardLogUpProver`,
  `Cslib.Crypto.Protocols.LogUp.crossShardLogUpVerifyGame`.
* `Cslib.Crypto.Protocols.LogUp.TwoChallengeBusWitness`,
  `Cslib.Crypto.Protocols.LogUp.TwoChallengeBusWitness.fingerprint`,
  `Cslib.Crypto.Protocols.LogUp.TwoChallengeBusProver`,
  `Cslib.Crypto.Protocols.LogUp.twoChallengeBusVerifyGame`.

## Main results

* `Cslib.Crypto.Protocols.LogUp.sum_logUpTableEval_eq_global`,
  `Cslib.Crypto.Protocols.LogUp.crossShard_partialSum_eq_global`,
  `Cslib.Crypto.Protocols.LogUp.crossShard_conservation_iff`.
* `Cslib.Crypto.Protocols.LogUp.succWithin_crossShardLogUpVerifyGame`,
  `Cslib.Crypto.Protocols.LogUp.indistinguishableWithin_crossShardLogUpVerifyGame_valid`.
* `Cslib.Crypto.Protocols.LogUp.exists_logUpCoeff_map_ne_zero`,
  `Cslib.Crypto.Protocols.LogUp.succWithin_twoChallengeBusVerifyGame`,
  `Cslib.Crypto.Protocols.LogUp.indistinguishableWithin_twoChallengeBusVerifyGame_valid`.

## References

* [U. Haböck, *Multivariate lookups based on logarithmic derivatives*][Habock2022], IACR Cryptology
  ePrint Archive, Paper 2022/1530.
-/

public section

namespace Cslib.Crypto.Protocols.LogUp

open Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Cross-Shard Conservation Algebra -/

section CrossShardAlgebra

/-- Global accumulated table multiplicity `∑ s : Fin S, shardMult s j` across all `S` shards. -/
@[expose] def globalShardMult {S n : ℕ} (shardMult : Fin S → Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ s : Fin S, shardMult s j

variable {F : Type*} [Field F]

/-- Per-shard LogUp partial sum
`Σ_s(β) = ∑_{x ∈ shardWit} (β + x)⁻¹ - ∑_j m_j * (β + t[j])⁻¹`. -/
@[expose] def shardLogUpPartialSum (t : List F) (shardWit : List F)
    (shardMult : Fin t.length → ℕ) (β : F) : F :=
  logUpWitnessEval shardWit β - logUpTableEval t shardMult β

/-- Summing `logUpTableEval` over per-shard multiplicities equals `logUpTableEval` on
`globalShardMult`. -/
theorem sum_logUpTableEval_eq_global {S : ℕ} (t : List F)
    (shardMult : Fin S → Fin t.length → ℕ) (β : F) :
    ∑ s : Fin S, logUpTableEval t (shardMult s) β =
      logUpTableEval t (globalShardMult shardMult) β := by
  unfold logUpTableEval globalShardMult
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_sum, Finset.sum_mul]

/-- **Cross-shard conservation algebra:** summing shard partial sums equals the global witness
minus table LogUp evaluation. -/
theorem crossShard_partialSum_eq_global {S : ℕ} (t : List F)
    (shardWit : Fin S → List F) (shardMult : Fin S → Fin t.length → ℕ) (β : F) :
    ∑ s : Fin S, shardLogUpPartialSum t (shardWit s) (shardMult s) β =
      logUpWitnessEval (batchLogUpFlat shardWit) β -
        logUpTableEval t (globalShardMult shardMult) β := by
  simp only [shardLogUpPartialSum, Finset.sum_sub_distrib, sum_logUpTableEval_eq_global,
    logUpWitnessEval_batchLogUpFlat, batchLogUpWitnessEval]

/-- **Cross-shard conservation identity:** `∑ s, Σ_s(β) = 0` iff the flattened global witness and
accumulated table LogUp rational sums agree at `β`. -/
theorem crossShard_conservation_iff {S : ℕ} (t : List F)
    (shardWit : Fin S → List F) (shardMult : Fin S → Fin t.length → ℕ) (β : F) :
    (∑ s : Fin S, shardLogUpPartialSum t (shardWit s) (shardMult s) β) = 0 ↔
      logUpWitnessEval (batchLogUpFlat shardWit) β =
        logUpTableEval t (globalShardMult shardMult) β := by
  rw [crossShard_partialSum_eq_global, sub_eq_zero]

end CrossShardAlgebra

/-! ### 2. Cross-Shard `k`-Challenge Pole-Avoiding LogUp Game -/

section CrossShardGames

/-- Multi-shard LogUp witness with shared `table`, per-shard `shardWitness`, and `shardMult`. -/
structure CrossShardLogUpWitness (F : Type) (S : ℕ) where
  /-- Shared lookup table. -/
  table : List F
  /-- Per-shard witness stream for each shard `s : Fin S`. -/
  shardWitness : Fin S → List F
  /-- Per-shard table multiplicity vector indexed by `table`. -/
  shardMult : Fin S → Fin table.length → ℕ

/-- `m`-challenge pole-avoiding cross-shard LogUp verification game on a fixed witness `w`. -/
@[expose] noncomputable def CrossShardLogUpWitness.verifyGame {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {S : ℕ} (w : CrossShardLogUpWitness F S) (m : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin m → F)).map fun βs =>
    decide (∀ u : Fin m,
      (∀ s : Fin S, ∀ x ∈ w.shardWitness s, βs u + x ≠ 0) ∧
      (∀ y ∈ w.table, βs u + y ≠ 0) ∧
      (∑ s : Fin S,
        shardLogUpPartialSum w.table (w.shardWitness s) (w.shardMult s) (βs u)) = 0)

/-- Randomized multi-shard LogUp prover committing a `CrossShardLogUpWitness` across `S` shards. -/
structure CrossShardLogUpProver (F : Type) (S : ℕ) where
  /-- Distribution over cross-shard LogUp witnesses at parameter `n`. -/
  chooseShards : ℕ → PMF (CrossShardLogUpWitness F S)

/-- `k n`-challenge pole-avoiding cross-shard LogUp verification game over a finite field `F`. -/
@[expose] noncomputable def crossShardLogUpVerifyGame (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (S : ℕ) (k : ℕ → ℕ) (P : CrossShardLogUpProver F S) (n : ℕ) : Game :=
  (P.chooseShards n).bind fun w => w.verifyGame (k n)

private theorem crossShard_check_true_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {S m : ℕ} (w : CrossShardLogUpWitness F S) :
    w.verifyGame m true =
      ((PMF.uniformOfFintype F).toOuterMeasure {β : F |
        (∀ x ∈ batchLogUpFlat w.shardWitness, β + x ≠ 0) ∧
        (∀ y ∈ w.table, β + y ≠ 0) ∧
        logUpWitnessEval (batchLogUpFlat w.shardWitness) β =
          logUpTableEval w.table (globalShardMult w.shardMult) β}) ^ m := by
  rw [CrossShardLogUpWitness.verifyGame, Cslib.Probability.PMF.map_decide_apply_true,
    ← Cslib.Probability.PMF.pi_uniformOfFintype]
  conv_rhs =>
    rw [← Finset.card_fin m, ← Finset.prod_const,
      ← Cslib.Probability.PMF.toOuterMeasure_pi_forall
        (p := fun _ : Fin m => PMF.uniformOfFintype F)]
  refine congrArg _ (Set.ext fun βs => ?_)
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun u => ?_
  rw [crossShard_conservation_iff]
  exact and_congr
    ⟨fun h x hx => ((mem_batchLogUpFlat w.shardWitness x).mp hx).elim (fun s hs => h s x hs),
     fun h s x hs => h x ((mem_batchLogUpFlat w.shardWitness x).mpr ⟨s, hs⟩)⟩ Iff.rfl

private theorem crossShard_check_advantage_true_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {S m D : ℕ} (w : CrossShardLogUpWitness F S)
    (heval : ∀ β : F,
      logUpWitnessEval (batchLogUpFlat w.shardWitness) β =
        logUpTableEval w.table (globalShardMult w.shardMult) β)
    (hcard : ((batchLogUpFlat w.shardWitness).toFinset ∪ w.table.toFinset).card ≤ D) :
    Game.advantage (w.verifyGame m) (PMF.pure true) ≤
      (m : ℝ≥0) * ((D : ℝ≥0) / (Fintype.card F : ℝ≥0)) := by
  let U : Finset F := (batchLogUpFlat w.shardWitness).toFinset ∪ w.table.toFinset
  have hcard_ne : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [CrossShardLogUpWitness.verifyGame, Game.advantage_pure_true,
    Game.failProbability_le_iff_apply_false_le, ENNReal.coe_mul, ENNReal.coe_div hcard_ne,
    ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast,
    Cslib.Probability.PMF.map_decide_apply_false]
  refine ((PMF.toOuterMeasure _).mono (s₂ := {βs : Fin m → F |
      ∃ u : Fin m, βs u ∈ (↑(U.image (-·)) : Set F)}) fun βs hβs => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq, not_forall] at hβs ⊢
    obtain ⟨u, hu⟩ := hβs
    refine ⟨u, by_contra fun hnotmem => ?_⟩
    have hno : ∀ a ∈ U, βs u + a ≠ 0 := fun a ha h0 =>
      hnotmem (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨a, ha, (eq_neg_of_add_eq_zero_left h0).symm⟩))
    exact hu ⟨fun s x hxs => hno x (Finset.mem_union_left _
        (List.mem_toFinset.mpr ((mem_batchLogUpFlat w.shardWitness x).mpr ⟨s, hxs⟩))),
      fun y hy => hno y (Finset.mem_union_right _ (List.mem_toFinset.mpr hy)),
      (crossShard_conservation_iff w.table w.shardWitness w.shardMult (βs u)).mpr (heval (βs u))⟩
  · rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
    refine (Cslib.Probability.PMF.toOuterMeasure_pi_exists_le _ _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
    simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_image_le.trans hcard)) zero_le

/-- **Cross-shard LogUp concrete soundness (`CharP F p`):** invalid cross-shard witnesses obeying
`f.length < p`, `∀ j, m j < p`, and `(f.toFinset ∪ w.table.toFinset).card - 1 ≤ D_bus n r` satisfy
`Game.SuccWithin` with bound `((D_bus n r : ℝ≥0) / Fintype.card F) ^ (k n)`. -/
theorem succWithin_crossShardLogUpVerifyGame {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [CharP F p] {Resource : Type*} (S : ℕ) (k : ℕ → ℕ)
    {Within : ℕ → Resource → CrossShardLogUpProver F S → Prop} (D_bus : ℕ → Resource → ℕ)
    (hinvalid : ∀ n r P, Within n r P →
      ∀ w ∈ (P.chooseShards n).support,
        let f := batchLogUpFlat w.shardWitness
        let m := globalShardMult w.shardMult
        w.table.Nodup ∧ f.length < p ∧ (∀ j : Fin w.table.length, m j < p) ∧
          ((∃ x ∈ f, x ∉ w.table) ∨ (∃ j : Fin w.table.length, m j ≠ f.count w.table[j])) ∧
          (f.toFinset ∪ w.table.toFinset).card - 1 ≤ D_bus n r) :
    Game.SuccWithin (crossShardLogUpVerifyGame F S k) Within
      (fun n r => ((D_bus n r : ℝ≥0) / (Fintype.card F : ℝ≥0)) ^ (k n)) := by
  intro n r P hw
  rw [Game.succProbability, crossShardLogUpVerifyGame]
  have hle : ((P.chooseShards n).bind fun w => w.verifyGame (k n)) true ≤
      ((D_bus n r : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ (k n) := by
    refine Cslib.Probability.PMF.bind_apply_le_on_support (P.chooseShards n) fun w hmem => ?_
    obtain ⟨ht, hf, hm, hinv, hdeg⟩ := hinvalid n r P hw w hmem
    rw [crossShard_check_true_eq]
    refine pow_le_pow_left
      ((toOuterMeasure_logUp_eval_eq_le_of_charP (p := p) ht hf hm hinv).trans ?_) _
    gcongr
  ennreal_to_nnreal using hle

/-- **Cross-shard LogUp pole-avoiding completeness:** valid cross-shard witnesses with support at
most `D_bus n r` are within `(k n : ℝ≥0) * ((D_bus n r : ℝ≥0) / Fintype.card F)` of `PMF.pure
true`. -/
theorem indistinguishableWithin_crossShardLogUpVerifyGame_valid {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {Resource : Type*} (S : ℕ) (k : ℕ → ℕ)
    {Within : ℕ → Resource → CrossShardLogUpProver F S → Prop} (D_bus : ℕ → Resource → ℕ)
    (hvalid : ∀ n r P, Within n r P →
      ∀ w ∈ (P.chooseShards n).support,
        let f := batchLogUpFlat w.shardWitness
        let m := globalShardMult w.shardMult
        w.table.Nodup ∧ (∀ x ∈ f, x ∈ w.table) ∧
          (∀ j : Fin w.table.length, m j = f.count w.table[j]) ∧
          (f.toFinset ∪ w.table.toFinset).card ≤ D_bus n r) :
    Game.IndistinguishableWithin (crossShardLogUpVerifyGame F S k)
      (fun _ _ => PMF.pure true) Within
      (fun n r => (k n : ℝ≥0) * ((D_bus n r : ℝ≥0) / (Fintype.card F : ℝ≥0))) := by
  intro n r P hw
  rw [crossShardLogUpVerifyGame, ← PMF.bind_const (P.chooseShards n) (PMF.pure true)]
  refine Game.advantage_bind_le_of_support (P.chooseShards n) _ _ fun w hmem => ?_
  obtain ⟨ht, hf, hm, hcard⟩ := hvalid n r P hw w hmem
  exact crossShard_check_advantage_true_le w (logUp_complete_eval ht hf hm) hcard

end CrossShardGames

/-! ### 3. 2-Challenge `(γ, β)` Cross-Shard Memory Bus -/

section RowFingerprinting

private theorem toOuterMeasure_polynomialHash_eq_le {F : Type*} [Field F] [Fintype F]
    {w : ℕ} {r₁ r₂ : Fin w → F} (hne : r₁ ≠ r₂) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {γ : F | polynomialHash r₁ γ = polynomialHash r₂ γ} ≤
      ((w - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hrev (r : Fin w → F) : (r ∘ Fin.rev) ∘ Fin.rev = r :=
    funext fun i => by simp only [Function.comp_apply, Fin.rev_rev]
  have hrev_ne : r₁ ∘ Fin.rev ≠ r₂ ∘ Fin.rev := fun h =>
    hne ((hrev r₁).symm.trans ((congrArg (· ∘ Fin.rev) h).trans (hrev r₂)))
  simpa only [coeffPolyHash_eq_polynomialHash_rev, hrev] using
    isUniversalHash_coeffPolyHash (F := F) w (r₁ ∘ Fin.rev) (r₂ ∘ Fin.rev) hrev_ne

private theorem toOuterMeasure_polynomialHash_exists_collision_le {F : Type*} [Field F] [Fintype F]
    {rowWidth D_bus : ℕ} {r₀ : Fin rowWidth → F}
    {U : Finset (Fin rowWidth → F)} (hnot : r₀ ∉ U) (hU : U.card ≤ D_bus) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {γ : F | ∃ r ∈ U, polynomialHash r₀ γ = polynomialHash r γ} ≤
      (((rowWidth - 1) * D_bus : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hset : {γ : F | ∃ r ∈ U, polynomialHash r₀ γ = polynomialHash r γ} =
      ⋃ r : U, {γ : F | polynomialHash r₀ γ = polynomialHash r.val γ} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
  rw [hset]
  calc (PMF.uniformOfFintype F).toOuterMeasure _
      ≤ ∑ r : U, (PMF.uniformOfFintype F).toOuterMeasure
          {γ : F | polynomialHash r₀ γ = polynomialHash r.val γ} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _r : U, ((rowWidth - 1 : ℕ) : ℝ≥0∞) / Fintype.card F :=
        Finset.sum_le_sum fun r _ =>
          toOuterMeasure_polynomialHash_eq_le (fun h => hnot (h ▸ r.property))
    _ = (U.card : ℝ≥0∞) * (((rowWidth - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (D_bus : ℝ≥0∞) * (((rowWidth - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by gcongr
    _ = (((rowWidth - 1) * D_bus : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm (D_bus : ℝ≥0∞)]

/-- Width-`rowWidth` multi-shard memory bus witness with shared `tableRows`, per-shard
`shardWitnessRows`, and per-shard `shardMult`. -/
structure TwoChallengeBusWitness (F : Type) (S rowWidth : ℕ) where
  /-- Shared lookup table of width-`rowWidth` rows. -/
  tableRows : List (Fin rowWidth → F)
  /-- Per-shard witness stream of width-`rowWidth` rows. -/
  shardWitnessRows : Fin S → List (Fin rowWidth → F)
  /-- Per-shard table multiplicity vector indexed by `tableRows`. -/
  shardMult : Fin S → Fin tableRows.length → ℕ

/-- Compress every row of `w` at challenge `γ` via `Cslib.Probability.polynomialHash`. -/
@[expose] def TwoChallengeBusWitness.fingerprint {F : Type} [Semiring F] {S rowWidth : ℕ}
    (w : TwoChallengeBusWitness F S rowWidth) (γ : F) : CrossShardLogUpWitness F S where
  table := w.tableRows.map (polynomialHash · γ)
  shardWitness s := (w.shardWitnessRows s).map (polynomialHash · γ)
  shardMult s j := w.shardMult s (j.cast (List.length_map _))

/-- Randomized 2-challenge `(γ, β)` cross-shard memory bus prover over width-`rowWidth` rows. -/
structure TwoChallengeBusProver (F : Type) (S rowWidth : ℕ) where
  /-- Distribution over cross-shard bus witnesses at parameter `n`. -/
  chooseBus : ℕ → PMF (TwoChallengeBusWitness F S rowWidth)

/-- 2-challenge `(γ, β)` cross-shard memory bus verification game: draw one shared `γ ← uniform F`,
compress `w` via `w.fingerprint γ`, and run `CrossShardLogUpWitness.verifyGame` with `k n`
independent denominator challenges `βs`. -/
@[expose] noncomputable def twoChallengeBusVerifyGame (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (S rowWidth : ℕ) (k : ℕ → ℕ)
    (P : TwoChallengeBusProver F S rowWidth) (n : ℕ) : Game :=
  (P.chooseBus n).bind fun w =>
    (PMF.uniformOfFintype F).bind fun γ =>
      (w.fingerprint γ).verifyGame (k n)

private theorem batchLogUpFlat_map {α β : Type*} {S : ℕ} (shardWit : Fin S → List α) (g : α → β) :
    batchLogUpFlat (fun s => (shardWit s).map g) = (batchLogUpFlat shardWit).map g := by
  rw [batchLogUpFlat, batchLogUpFlat, List.map_flatMap]

private theorem list_count_map_eq_of_no_collision {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → β) (r₀ : α) (hnc : ∀ r ∈ l, r ≠ r₀ → f r₀ ≠ f r) :
    (l.map f).count (f r₀) = l.count r₀ := by
  simp only [List.count_eq_countP, List.countP_map, Function.comp_def]
  refine List.countP_congr fun r hr => ?_
  simp only [beq_iff_eq]
  have := hnc r hr
  grind

private theorem card_toFinset_union_map_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f t : List α) (g : α → β) :
    ((f.map g).toFinset ∪ (t.map g).toFinset).card ≤ (f.toFinset ∪ t.toFinset).card := by
  rw [List.toFinset_map, List.toFinset_map, ← Finset.image_union]
  exact Finset.card_image_le

/-- **Nonzero mapped LogUp residue under collision-free projection:** for any invalid lookup
`(fRows, tRows, m)` obeying `tRows.Nodup`, `fRows.length < p`, and `∀ j, m j < p` over a field `F`
of characteristic `p`, some `r₀ ∈ fRows.toFinset ∪ tRows.toFinset` has nonzero projected residue
`logUpCoeff (fRows.map fp) (tRows.map fp) _ (fp r₀) ≠ 0` for every map `fp : α → F` that does not
collide `r₀` with any other element of `fRows.toFinset ∪ tRows.toFinset`. -/
theorem exists_logUpCoeff_map_ne_zero {α F : Type*} [Field F] [DecidableEq α] [DecidableEq F]
    {p : ℕ} [CharP F p] {tRows fRows : List α} {m : Fin tRows.length → ℕ}
    (ht : tRows.Nodup) (hf : fRows.length < p) (hm : ∀ j : Fin tRows.length, m j < p)
    (hinvalid : (∃ r ∈ fRows, r ∉ tRows) ∨ (∃ j : Fin tRows.length, m j ≠ fRows.count tRows[j])) :
    ∃ r₀ ∈ fRows.toFinset ∪ tRows.toFinset,
      ∀ fp : α → F,
        (∀ r ∈ (fRows.toFinset ∪ tRows.toFinset).erase r₀, fp r₀ ≠ fp r) →
        logUpCoeff (fRows.map fp) (tRows.map fp)
          (fun j => m (j.cast (List.length_map _))) (fp r₀) ≠ 0 := by
  have hcnt_eq {r₀ : α} (fp : α → F)
      (hnc : ∀ r ∈ (fRows.toFinset ∪ tRows.toFinset).erase r₀, fp r₀ ≠ fp r) :
      (fRows.map fp).count (fp r₀) = fRows.count r₀ :=
    list_count_map_eq_of_no_collision fRows fp r₀ fun r hr hne =>
      hnc r (Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ (List.mem_toFinset.mpr hr)⟩)
  rcases hinvalid with ⟨r₀, hr₀f, hr₀nt⟩ | ⟨j₀, hmj₀⟩
  · refine ⟨r₀, Finset.mem_union_left _ (List.mem_toFinset.mpr hr₀f), fun fp hnc => ?_⟩
    have hsum : (∑ j : Fin (tRows.map fp).length,
        if (tRows.map fp)[j] = fp r₀ then (m (j.cast (List.length_map _)) : F) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hjl : j.val < tRows.length := (j.cast (List.length_map fp)).isLt
        have hne : tRows[j.val]'hjl ≠ r₀ := fun h => hr₀nt (h ▸ List.getElem_mem hjl)
        refine ite_eq_right (by
          rw [Fin.getElem_fin, List.getElem_map]
          exact (hnc _ (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hjl))⟩)).symm)
    rw [logUpCoeff, hcnt_eq fp hnc, hsum, sub_zero]
    intro h0
    have hpos : 0 < fRows.count r₀ := List.count_pos_iff.mpr hr₀f
    have hlt : fRows.count r₀ < p := lt_of_le_of_lt List.count_le_length hf
    have heq : fRows.count r₀ = 0 :=
      ((CharP.natCast_eq_natCast F p).mp (h0.trans Nat.cast_zero.symm)).eq_of_lt_of_lt hlt
        (lt_of_le_of_lt (Nat.zero_le _) hf)
    omega
  · refine ⟨tRows[j₀], Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)),
      fun fp hnc => ?_⟩
    let j₀' : Fin (tRows.map fp).length := j₀.cast (List.length_map fp).symm
    have hcond : ∀ j : Fin (tRows.map fp).length,
        ((tRows.map fp)[j] = fp tRows[j₀]) ↔ j = j₀' := fun j => by
      simp only [Fin.getElem_fin, List.getElem_map]
      refine ⟨fun heq => by_contra fun hne => ?_, fun heq => by
        subst heq
        rfl⟩
      have hjl : j.val < tRows.length := (j.cast (List.length_map fp)).isLt
      have hr_ne : tRows[j.val]'hjl ≠ tRows[j₀.val] := fun hr =>
        hne (Fin.ext (ht.getElem_inj_iff.mp hr))
      exact hnc (tRows[j.val]'hjl) (Finset.mem_erase.mpr
        ⟨hr_ne, Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hjl))⟩) heq.symm
    have hsum : (∑ j : Fin (tRows.map fp).length,
        if (tRows.map fp)[j] = fp tRows[j₀] then (m (j.cast (List.length_map _)) : F) else 0) =
        (m j₀ : F) := by
      rw [Finset.sum_congr rfl fun j _ => if_congr (hcond j) rfl rfl, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, j₀', Fin.cast_cast, Fin.cast_eq_self]
    rw [logUpCoeff, hcnt_eq fp hnc, hsum, sub_ne_zero]
    exact fun hcast => hmj₀ (((CharP.natCast_eq_natCast F p).mp hcast.symm).eq_of_lt_of_lt (hm j₀)
      (lt_of_le_of_lt List.count_le_length hf))

/-- **2-challenge `(γ, β)` cross-shard memory bus concrete soundness (`CharP F p`):** combines
polynomial-hash row fingerprinting `((rowWidth - 1) * D_bus) / |F|` with `k n`-fold LogUp
denominator soundness `(D_bus / |F|) ^ (k n)` for distinct-row bound
`(fRows.toFinset ∪ w.tableRows.toFinset).card - 1 ≤ D_bus n r`. -/
theorem succWithin_twoChallengeBusVerifyGame {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [CharP F p] {Resource : Type*} (S rowWidth : ℕ) (k : ℕ → ℕ)
    {Within : ℕ → Resource → TwoChallengeBusProver F S rowWidth → Prop}
    (D_bus : ℕ → Resource → ℕ)
    (hinvalid : ∀ n r P, Within n r P →
      ∀ w ∈ (P.chooseBus n).support,
        let fRows := batchLogUpFlat w.shardWitnessRows
        let m := globalShardMult w.shardMult
        w.tableRows.Nodup ∧ fRows.length < p ∧ (∀ j : Fin w.tableRows.length, m j < p) ∧
          ((∃ row ∈ fRows, row ∉ w.tableRows) ∨
            (∃ j : Fin w.tableRows.length, m j ≠ fRows.count w.tableRows[j])) ∧
          (fRows.toFinset ∪ w.tableRows.toFinset).card - 1 ≤ D_bus n r) :
    Game.SuccWithin (twoChallengeBusVerifyGame F S rowWidth k) Within
      (fun n r =>
        (((rowWidth - 1) * D_bus n r : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) +
          ((D_bus n r : ℝ≥0) / (Fintype.card F : ℝ≥0)) ^ (k n)) := by
  intro n r P hw
  rw [Game.succProbability, twoChallengeBusVerifyGame]
  have hle : ((P.chooseBus n).bind fun w =>
      (PMF.uniformOfFintype F).bind fun γ => (w.fingerprint γ).verifyGame (k n)) true ≤
      (((rowWidth - 1) * D_bus n r : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ((D_bus n r : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ (k n) := by
    refine Cslib.Probability.PMF.bind_apply_le_on_support (P.chooseBus n) fun w hmem => ?_
    obtain ⟨ht, hf, hm, hinv, hcard⟩ := hinvalid n r P hw w hmem
    obtain ⟨r₀, hr₀S, hcoeff_ne⟩ := exists_logUpCoeff_map_ne_zero (F := F) (p := p) ht hf hm hinv
    let U := ((batchLogUpFlat w.shardWitnessRows).toFinset ∪ w.tableRows.toFinset).erase r₀
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add (PMF.uniformOfFintype F) _
      {γ : F | ∃ row ∈ U, polynomialHash r₀ γ = polynomialHash row γ}
      {true} (((D_bus n r : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ (k n)) fun γ _ hng => ?_).trans ?_
    · rw [PMF.toOuterMeasure_apply_singleton, crossShard_check_true_eq]
      have hfFp : batchLogUpFlat (w.fingerprint γ).shardWitness =
          (batchLogUpFlat w.shardWitnessRows).map (polynomialHash · γ) :=
        batchLogUpFlat_map w.shardWitnessRows (polynomialHash · γ)
      have hdeg_fp : ((batchLogUpFlat (w.fingerprint γ).shardWitness).toFinset ∪
          (w.fingerprint γ).table.toFinset).card - 1 ≤ D_bus n r := by
        rw [hfFp]
        exact (Nat.sub_le_sub_right (card_toFinset_union_map_le _ _ _) 1).trans hcard
      have hcoeff : logUpCoeff (batchLogUpFlat (w.fingerprint γ).shardWitness)
          (w.fingerprint γ).table (globalShardMult (w.fingerprint γ).shardMult)
          (polynomialHash r₀ γ) ≠ 0 := by
        rw [hfFp]
        exact hcoeff_ne (polynomialHash · γ) fun row hrow heq => hng ⟨row, hrow, heq⟩
      refine pow_le_pow_left
        ((toOuterMeasure_logUp_eval_eq_le_of_coeff_ne_zero hcoeff).trans ?_) _
      gcongr
    · exact add_le_add (toOuterMeasure_polynomialHash_exists_collision_le
        (Finset.notMem_erase r₀ _) ((Finset.card_erase_of_mem hr₀S).le.trans hcard)) le_rfl
  ennreal_to_nnreal using hle

/-- **2-challenge `(γ, β)` cross-shard memory bus pole-avoiding completeness:** on valid bus
witnesses with support at most `D_bus n r`, `twoChallengeBusVerifyGame` is within
`(k n : ℝ≥0) * ((D_bus n r : ℝ≥0) / Fintype.card F)` of `PMF.pure true` (even when `γ` collides
distinct table rows). -/
theorem indistinguishableWithin_twoChallengeBusVerifyGame_valid {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {Resource : Type*} (S rowWidth : ℕ) (k : ℕ → ℕ)
    {Within : ℕ → Resource → TwoChallengeBusProver F S rowWidth → Prop}
    (D_bus : ℕ → Resource → ℕ)
    (hvalid : ∀ n r P, Within n r P →
      ∀ w ∈ (P.chooseBus n).support,
        let fRows := batchLogUpFlat w.shardWitnessRows
        let m := globalShardMult w.shardMult
        w.tableRows.Nodup ∧ (∀ row ∈ fRows, row ∈ w.tableRows) ∧
          (∀ j : Fin w.tableRows.length, m j = fRows.count w.tableRows[j]) ∧
          (fRows.toFinset ∪ w.tableRows.toFinset).card ≤ D_bus n r) :
    Game.IndistinguishableWithin (twoChallengeBusVerifyGame F S rowWidth k)
      (fun _ _ => PMF.pure true) Within
      (fun n r => (k n : ℝ≥0) * ((D_bus n r : ℝ≥0) / (Fintype.card F : ℝ≥0))) := by
  intro n r P hw
  rw [twoChallengeBusVerifyGame,
    show (PMF.pure true : Game) = (P.chooseBus n).bind fun _ =>
        (PMF.uniformOfFintype F).bind fun _ => PMF.pure true by
      simp only [PMF.bind_const]]
  peel_binds w γ
  obtain ⟨ht, hf, hm, hcard⟩ := hvalid n r P hw w w_mem
  have hfFp : batchLogUpFlat (w.fingerprint γ).shardWitness =
      (batchLogUpFlat w.shardWitnessRows).map (polynomialHash · γ) :=
    batchLogUpFlat_map w.shardWitnessRows (polynomialHash · γ)
  refine crossShard_check_advantage_true_le (w.fingerprint γ) (fun β => ?_) ?_
  · rw [hfFp]
    exact logUp_complete_eval_map ht hf hm (polynomialHash · γ) β
  · rw [hfFp]
    exact (card_toFinset_union_map_le _ _ _).trans hcard

end RowFingerprinting

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

private def witnessRow0 {F : Type*} [Zero F] [One F] : Fin 2 → F
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1

private def witnessRow1 {F : Type*} [Zero F] [One F] : Fin 2 → F
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

private def witnessInvalidBus (F : Type) [Zero F] [One F] : TwoChallengeBusWitness F 2 2 :=
  ⟨[witnessRow1], fun s => if s.val = 0 then [witnessRow0] else [],
    fun s _ => if s.val = 0 then 1 else 0⟩

private noncomputable def witnessInvalidBusProver (F : Type) [Zero F] [One F] :
    TwoChallengeBusProver F 2 2 :=
  ⟨fun _ => PMF.pure (witnessInvalidBus F)⟩

private theorem witnessBus_nonvacuous {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [CharP F p] (hcard : 2 < Fintype.card F) :
    let P := witnessInvalidBusProver F
    let rhs : ℝ≥0 := (((2 - 1) * 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) +
      (((1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0)) ^ 1
    0 < Game.succProbability (twoChallengeBusVerifyGame F 2 2 (fun _ => 1) P 0) ∧
      Game.succProbability (twoChallengeBusVerifyGame F 2 2 (fun _ => 1) P 0) ≤ rhs ∧
      rhs < 1 := by
  intro P rhs
  have hp : 2 ≤ p := by
    by_contra hlt
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (Nat.cast : ℕ → F)
      exact hne (by
        simpa only [Nat.ModEq, Nat.mod_zero] using (CharP.natCast_eq_natCast F 0).mp hab)
    · exact one_ne_zero (by simpa only [Nat.cast_one] using CharP.cast_eq_zero F 1)
  have hflen : (batchLogUpFlat (witnessInvalidBus F).shardWitnessRows).length = 1 := by
    simp [witnessInvalidBus, length_batchLogUpFlat, Fin.sum_univ_two]
  have hsound : Game.succProbability (twoChallengeBusVerifyGame F 2 2 (fun _ => 1) P 0) ≤ rhs :=
    succWithin_twoChallengeBusVerifyGame (F := F) (p := p) (Resource := Unit) 2 2 (fun _ => 1)
      (Within := fun _ _ Q => Q = P) (fun _ _ => 1)
      (fun _ _ Q hQ w hmem => by
        subst hQ
        simp only [P, witnessInvalidBusProver, PMF.support_pure, Set.mem_singleton_iff] at hmem
        subst hmem
        have hcard2 : ((batchLogUpFlat (witnessInvalidBus F).shardWitnessRows).toFinset ∪
            (witnessInvalidBus F).tableRows.toFinset).card ≤ 2 :=
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _))).trans_eq
              (by simp [witnessInvalidBus])
        exact ⟨List.nodup_singleton _, by omega,
          fun _ => by simp [witnessInvalidBus, globalShardMult]; omega,
          Or.inl ⟨witnessRow0, (mem_batchLogUpFlat _ _).mpr ⟨0, by simp [witnessInvalidBus]⟩,
            fun h => zero_ne_one (congrFun (List.mem_singleton.mp h) ⟨0, by decide⟩)⟩, by omega⟩)
      0 () P rfl
  have hsupp : true ∈ (twoChallengeBusVerifyGame F 2 2 (fun _ => 1) P 0).support := by
    rw [twoChallengeBusVerifyGame, show P.chooseBus 0 = PMF.pure (witnessInvalidBus F) from rfl,
      PMF.pure_bind, PMF.mem_support_bind_iff]
    refine ⟨(1 : F), Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [CrossShardLogUpWitness.verifyGame, PMF.mem_support_map_iff]
    refine ⟨fun _ => (0 : F), Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    have hfp0 : polynomialHash (witnessRow0 : Fin 2 → F) 1 = 1 := by
      simp [polynomialHash, Fin.sum_univ_two, witnessRow0]
    have hfp1 : polynomialHash (witnessRow1 : Fin 2 → F) 1 = 1 := by
      simp [polynomialHash, Fin.sum_univ_two, witnessRow1]
    refine decide_eq_true fun _ => ⟨fun s x hx => ?_, fun y hy => ?_, by
      rw [Fin.sum_univ_two]
      dsimp only [witnessInvalidBus, TwoChallengeBusWitness.fingerprint, shardLogUpPartialSum,
        logUpWitnessEval, logUpTableEval]
      simp [hfp0, hfp1]⟩
    · by_cases hs : s.val = 0
      · simp only [witnessInvalidBus, TwoChallengeBusWitness.fingerprint, hs, ↓reduceIte,
          List.map_cons, List.map_nil, List.mem_singleton, hfp0] at hx
        simpa only [hx, zero_add] using (one_ne_zero : (1 : F) ≠ 0)
      · simp only [witnessInvalidBus, TwoChallengeBusWitness.fingerprint, hs, ↓reduceIte,
          List.map_nil, List.not_mem_nil] at hx
    · simp only [witnessInvalidBus, TwoChallengeBusWitness.fingerprint, List.map_cons,
        List.map_nil, List.mem_singleton, hfp1] at hy
      simpa only [hy, zero_add] using (one_ne_zero : (1 : F) ≠ 0)
  have hrhs_lt : rhs < 1 := by
    dsimp only [rhs]
    rw [pow_one, ← add_div, div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hcard
  exact ⟨ENNReal.toNNReal_pos ((_root_.PMF.mem_support_iff _ _).mp hsupp) (PMF.apply_ne_top _ _),
    hsound, hrhs_lt⟩

section

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def witnessInvalidCrossShard : CrossShardLogUpWitness (ZMod 7) 2 :=
  ⟨[0, 1], fun s => if s.val = 0 then [2] else [], fun s _ => if s.val = 0 then 1 else 0⟩

private theorem witnessInvalidCrossShard_verifyGame_pos :
    0 < Game.succProbability (CrossShardLogUpWitness.verifyGame witnessInvalidCrossShard 1) := by
  refine ENNReal.toNNReal_pos ((_root_.PMF.mem_support_iff _ _).mp ?_) (PMF.apply_ne_top _ _)
  rw [CrossShardLogUpWitness.verifyGame, PMF.mem_support_map_iff]
  refine ⟨fun _ => (1 : ZMod 7), Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
  have h2 : (2 : ZMod 7)⁻¹ = 4 := ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide)
  have h3 : (3 : ZMod 7)⁻¹ = 5 := ZMod.inv_eq_of_mul_eq_one 7 3 5 (by decide)
  refine decide_eq_true fun _ => ⟨fun s x hx => ?_, fun y hy => ?_, ?_⟩
  · by_cases hs : s.val = 0
    · simp only [witnessInvalidCrossShard, hs, ↓reduceIte, List.mem_singleton] at hx
      subst hx
      dsimp only
      decide
    · simp only [witnessInvalidCrossShard, hs, ↓reduceIte, List.not_mem_nil] at hx
  · simp only [witnessInvalidCrossShard, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> (dsimp only; decide)
  · rw [Fin.sum_univ_two]
    change (logUpWitnessEval [2] (1 : ZMod 7) -
        ∑ j : Fin 2, ((1 : ℕ) : ZMod 7) * (1 + ([0, 1] : List (ZMod 7))[j])⁻¹) +
      (logUpWitnessEval [] (1 : ZMod 7) -
        ∑ j : Fin 2, ((0 : ℕ) : ZMod 7) * (1 + ([0, 1] : List (ZMod 7))[j])⁻¹) = 0
    simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.sum_univ_two, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, sub_self]
    change (1 + 2 : ZMod 7)⁻¹ - ((1 + 0 : ZMod 7)⁻¹ + (1 + 1 : ZMod 7)⁻¹) = 0
    rw [show (1 + 2 : ZMod 7) = 3 from rfl, show (1 + 0 : ZMod 7) = 1 from rfl,
      show (1 + 1 : ZMod 7) = 2 from rfl, h3, inv_one, h2]
    rfl

private example :
    let P : CrossShardLogUpProver (ZMod 7) 2 := ⟨fun _ => PMF.pure witnessInvalidCrossShard⟩
    0 < Game.succProbability (crossShardLogUpVerifyGame (ZMod 7) 2 (fun _ => 1) P 0) ∧
      Game.succProbability (crossShardLogUpVerifyGame (ZMod 7) 2 (fun _ => 1) P 0) ≤
        ((2 : ℝ≥0) / (7 : ℝ≥0)) ^ 1 ∧
      ((2 : ℝ≥0) / (7 : ℝ≥0)) ^ 1 < 1 := by
  intro P
  have hpos :
      0 < Game.succProbability (crossShardLogUpVerifyGame (ZMod 7) 2 (fun _ => 1) P 0) := by
    simpa only [crossShardLogUpVerifyGame, P, PMF.pure_bind] using
      witnessInvalidCrossShard_verifyGame_pos
  have hsound := succWithin_crossShardLogUpVerifyGame (F := ZMod 7) (p := 7) (Resource := Unit)
    2 (fun _ => 1) (Within := fun _ _ Q => Q = P) (fun _ _ => 2)
    (fun _ _ Q hQ w hmem => by
      subst hQ
      simp only [P, PMF.support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      have hcard3 : ((batchLogUpFlat witnessInvalidCrossShard.shardWitness).toFinset ∪
          witnessInvalidCrossShard.table.toFinset).card ≤ 3 :=
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _))).trans_eq
            (by simp [witnessInvalidCrossShard])
      exact ⟨by decide, by simp [witnessInvalidCrossShard],
        fun _ => by simp [witnessInvalidCrossShard, globalShardMult],
        Or.inl ⟨2, (mem_batchLogUpFlat _ _).mpr ⟨0, by simp [witnessInvalidCrossShard]⟩,
          by decide⟩, by omega⟩)
    0 () P rfl
  refine ⟨hpos, by simpa only [ZMod.card, Nat.cast_ofNat] using hsound, ?_⟩
  rw [pow_one, div_lt_one (by exact_mod_cast (by decide : 0 < 7))]
  exact_mod_cast (by decide : 2 < 7)

private example :
    let P : CrossShardLogUpProver (ZMod 7) 2 :=
      ⟨fun _ => PMF.pure ⟨[0], fun _ => [0], fun _ _ => 1⟩⟩
    Game.advantage (crossShardLogUpVerifyGame (ZMod 7) 2 (fun _ => 1) P 0) (PMF.pure true) ≤
      (1 : ℝ≥0) * ((1 : ℝ≥0) / (7 : ℝ≥0)) ∧ (1 : ℝ≥0) * ((1 : ℝ≥0) / (7 : ℝ≥0)) < 1 := by
  intro P
  have hcompl := indistinguishableWithin_crossShardLogUpVerifyGame_valid (F := ZMod 7)
    (Resource := Unit) 2 (fun _ => 1) (Within := fun _ _ Q => Q = P) (fun _ _ => 1)
    (fun _ _ Q hQ w hmem => by
      subst hQ
      simp only [P, PMF.support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      have hmem' : ∀ x ∈ batchLogUpFlat (fun _ : Fin 2 => [(0 : ZMod 7)]), x ∈ [(0 : ZMod 7)] :=
        fun x hx => ((mem_batchLogUpFlat _ _).mp hx).elim (fun _ hs => hs)
      refine ⟨List.nodup_singleton _, hmem', fun ⟨j, hj⟩ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at hj
        subst hj
        simp [globalShardMult, count_batchLogUpFlat], ?_⟩
      rw [Finset.union_eq_right.mpr fun x hx =>
        List.mem_toFinset.mpr (hmem' x (List.mem_toFinset.mp hx))]
      exact (List.toFinset_card_le _).trans_eq List.length_singleton)
    0 () P rfl
  refine ⟨by simpa only [ZMod.card, Nat.cast_one, Nat.cast_ofNat] using hcompl, ?_⟩
  rw [one_mul, div_lt_one (by exact_mod_cast (by decide : 0 < 7))]
  exact_mod_cast (by decide : 1 < 7)

private example :
    let P := witnessInvalidBusProver (ZMod 7)
    let rhs : ℝ≥0 := (((2 - 1) * 1 : ℕ) : ℝ≥0) / (7 : ℝ≥0) + ((1 : ℝ≥0) / (7 : ℝ≥0)) ^ 1
    0 < Game.succProbability (twoChallengeBusVerifyGame (ZMod 7) 2 2 (fun _ => 1) P 0) ∧
      Game.succProbability (twoChallengeBusVerifyGame (ZMod 7) 2 2 (fun _ => 1) P 0) ≤ rhs ∧
      rhs < 1 := by
  simpa only [ZMod.card, Nat.cast_one, Nat.cast_ofNat] using
    witnessBus_nonvacuous (F := ZMod 7) (p := 7)
      (by simpa only [ZMod.card] using (by decide : 2 < 7))

private example :
    let P : TwoChallengeBusProver (ZMod 7) 2 2 :=
      ⟨fun _ => PMF.pure ⟨[witnessRow0], fun _ => [witnessRow0], fun _ _ => 1⟩⟩
    Game.advantage (twoChallengeBusVerifyGame (ZMod 7) 2 2 (fun _ => 1) P 0) (PMF.pure true) ≤
      (1 : ℝ≥0) * ((1 : ℝ≥0) / (7 : ℝ≥0)) ∧ (1 : ℝ≥0) * ((1 : ℝ≥0) / (7 : ℝ≥0)) < 1 := by
  intro P
  have hcompl := indistinguishableWithin_twoChallengeBusVerifyGame_valid (F := ZMod 7)
    (Resource := Unit) 2 2 (fun _ => 1) (Within := fun _ _ Q => Q = P) (fun _ _ => 1)
    (fun _ _ Q hQ w hmem => by
      subst hQ
      simp only [P, PMF.support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      have hmem' : ∀ row ∈ batchLogUpFlat (fun _ : Fin 2 =>
          [(witnessRow0 : Fin 2 → ZMod 7)]), row ∈ [witnessRow0] := fun row hrow =>
        ((mem_batchLogUpFlat _ _).mp hrow).elim (fun _ hs => hs)
      refine ⟨List.nodup_singleton _, hmem', fun ⟨j, hj⟩ => by
        simp only [List.length_singleton, Nat.lt_one_iff] at hj
        subst hj
        simp [globalShardMult, count_batchLogUpFlat], ?_⟩
      rw [Finset.union_eq_right.mpr fun row hrow =>
        List.mem_toFinset.mpr (hmem' row (List.mem_toFinset.mp hrow))]
      exact (List.toFinset_card_le _).trans_eq List.length_singleton)
    0 () P rfl
  refine ⟨by simpa only [ZMod.card, Nat.cast_one, Nat.cast_ofNat] using hcompl, ?_⟩
  rw [one_mul, div_lt_one (by exact_mod_cast (by decide : 0 < 7))]
  exact_mod_cast (by decide : 1 < 7)

end

end NonVacuity

end Cslib.Crypto.Protocols.LogUp
