/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Tactic.FieldSimp

/-!
# Conditional leftover hash lemma under deterministic leakage

For a uniform input `x ← Input` and deterministic side information `f x`, the average conditional
collision probability of `x` given `f x` equals `|image f| / |Input|`
(`Cslib.Probability.PMF.avg_collisionProbability_conditionalSnd_uniform_map`). Combining this with
`Cslib.Probability.IsTwoUniversal.leftover_hash_conditional` yields the deterministic-leakage
leftover hash lemma: revealing `f x` and an independent two-universal hash seed `s` leaves
`hash s x` within statistical distance `√(|Output| · |image f| / |Input|) / 2` of an independent
uniform output `u ← Output`.

The finite-codomain / finite-seed statements (`IsTwoUniversal.leftover_hash_uniform_map`,
`IsTwoUniversal.leftover_hash_of_card_image_le`) are expressed in the finite-PMF metric `dist`,
while `IsTwoUniversal.closeTo_leftover_hash_uniform_map` and
`IsTwoUniversal.closeTo_leftover_hash_of_card_image_le` factor `f` through its finite image and
restrict `seed` to its finite support subtype to lift the same bound to `CloseTo` over arbitrary
(possibly infinite) `Side` and `Seed` types.

## Main definitions

* `Cslib.Probability.uniformMapSeededHash`: joint distribution `(f x, s, hash s x)` for uniform
  `x ← Input` and independent `s ← seed`.
* `Cslib.Probability.uniformMapSeededUniform`: ideal joint distribution `(f x, s, u)` replacing
  `hash s x` with an independent uniform output `u ← Output`.

## Main results

* `Cslib.Probability.PMF.avg_collisionProbability_conditionalSnd_uniform_map`: average conditional
  collision probability of a uniform input given its deterministic image `f x` equals
  `|image f| / |Input|`.
* `Cslib.Probability.IsTwoUniversal.leftover_hash_uniform_map`,
  `Cslib.Probability.IsTwoUniversal.leftover_hash_of_card_image_le`: finite-type `dist` bounds for
  conditional leftover hashing under deterministic leakage.
* `Cslib.Probability.IsTwoUniversal.closeTo_leftover_hash_uniform_map`,
  `Cslib.Probability.IsTwoUniversal.closeTo_leftover_hash_of_card_image_le`: `CloseTo` bounds for
  arbitrary `Side` and finite-support `seed : PMF Seed` without `[Fintype Side]` or
  `[Fintype Seed]`.

## References

* [J. L. Carter, M. N. Wegman, *Universal Classes of Hash Functions*][CarterWegman1979].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.10.4 (Theorem 8.11).
-/

public section

namespace Cslib.Probability

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace PMF

/-- Average conditional collision probability of a uniform input `a ← α` given its image `f a`
equals `|image f| / |α|`. -/
theorem avg_collisionProbability_conditionalSnd_uniform_map {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β] (f : α → β) :
    let joint : PMF (β × α) := (PMF.uniformOfFintype α).map fun a => (f a, a)
    ∑ b : β, ((joint.map Prod.fst) b).toReal * collisionProbability (conditionalSnd joint b) =
      ((Finset.univ.image f).card : ℝ) / Fintype.card α := by
  intro joint
  have hfst : joint.map Prod.fst = (PMF.uniformOfFintype α).map f := by
    simp only [joint, PMF.map_comp, Function.comp_def]
  have hterm (b : β) :
      ((joint.map Prod.fst) b).toReal * collisionProbability (conditionalSnd joint b) =
        if b ∈ Finset.univ.image f then (Fintype.card α : ℝ)⁻¹ else 0 := by
    rw [hfst, PMF.uniformOfFintype_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    by_cases hb : b ∈ Finset.univ.image f
    · rw [ite_eq_left hb]
      obtain ⟨a₀, -, ha₀⟩ := Finset.mem_image.mp hb
      have : Nonempty {a // f a = b} := ⟨⟨a₀, ha₀⟩⟩
      have hpos : (Nat.card {a // f a = b} : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := {a // f a = b})).ne'
      rw [collisionProbability_conditionalSnd_uniform_map f b]
      field_simp [hpos]
    · rw [ite_eq_right hb]
      have : IsEmpty {a // f a = b} := ⟨fun ⟨a, ha⟩ =>
        hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)⟩
      simp [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end PMF

/-- Joint distribution `(f x, s, hash s x)` for uniform `x ← Input` and independent seed
`s ← seed`, revealing deterministic leakage `f x`, the seed, and the hash digest. -/
@[expose] noncomputable def uniformMapSeededHash {Seed Input Output Side : Type*}
    [Fintype Input] [Nonempty Input] (f : Input → Side) (seed : PMF Seed)
    (hash : Seed → Input → Output) : PMF (Side × Seed × Output) :=
  (PMF.uniformOfFintype Input).bind fun x => seed.map fun s => (f x, s, hash s x)

/-- Ideal joint distribution `(f x, s, u)` replacing the hash digest in `uniformMapSeededHash`
with an independent uniform output `u ← Output`. -/
@[expose] noncomputable def uniformMapSeededUniform {Seed Input Output Side : Type*}
    [Fintype Input] [Nonempty Input] [Fintype Output] [Nonempty Output]
    (f : Input → Side) (seed : PMF Seed) : PMF (Side × Seed × Output) :=
  (PMF.uniformOfFintype Input).bind fun x =>
    seed.bind fun s => (PMF.uniformOfFintype Output).map fun u => (f x, s, u)

/-- The conditional joint law built from conditioning `(f x, x)` on `f x` coincides with
`uniformMapSeededHash f seed hash`. -/
private theorem conditional_seededHash_eq_uniformMapSeededHash {Seed Input Output Side : Type*}
    [Fintype Input] [Nonempty Input] (f : Input → Side) (seed : PMF Seed)
    (hash : Seed → Input → Output) :
    let joint : PMF (Side × Input) := (PMF.uniformOfFintype Input).map fun x => (f x, x)
    (joint.map Prod.fst).bind
        (fun y => (seededHash seed (PMF.conditionalSnd joint y) hash).map (y, ·)) =
      uniformMapSeededHash f seed hash := by
  intro joint
  have hstep :
      (joint.map Prod.fst).bind
          (fun y => (seededHash seed (PMF.conditionalSnd joint y) hash).map (y, ·)) =
        ((joint.map Prod.fst).bind fun y => (PMF.conditionalSnd joint y).map (y, ·)).bind
          (fun p => seed.map fun s => (p.1, s, hash s p.2)) := by
    rw [PMF.bind_bind]
    simp only [seededHash_eq_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hstep, PMF.bind_conditionalSnd joint]
  simp only [joint, uniformMapSeededHash, PMF.bind_map, Function.comp_def]

/-- The ideal conditional joint law coincides with `uniformMapSeededUniform f seed`. -/
private theorem conditional_uniform_eq_uniformMapSeededUniform {Seed Input Output Side : Type*}
    [Fintype Input] [Nonempty Input] [Fintype Output] [Nonempty Output]
    (f : Input → Side) (seed : PMF Seed) :
    let joint : PMF (Side × Input) := (PMF.uniformOfFintype Input).map fun x => (f x, x)
    (joint.map Prod.fst).bind
        (fun y => (seed.bind fun s => (PMF.uniformOfFintype Output).map (s, ·)).map (y, ·)) =
      uniformMapSeededUniform f seed := by
  intro joint
  simp only [joint, uniformMapSeededUniform, PMF.map_comp, PMF.bind_map, PMF.map_bind,
    Function.comp_def]

/-- **Conditional leftover hash lemma for deterministic leakage of a uniform source.**
For any `f : Input → Side` and any two-universal hash family `hash : Seed → Input → Output` under
`seed`, `(f x, s, hash s x)` for uniform `x ← Input` and independent `s ← seed` is within
statistical distance `√(|Output| · |image f| / |Input|) / 2` of `(f x, s, u)` for independent
uniform `u ← Output`. -/
theorem IsTwoUniversal.leftover_hash_uniform_map {Seed Input Output Side : Type*}
    [Fintype Seed] [Fintype Input] [Nonempty Input] [Fintype Output] [Nonempty Output]
    [Fintype Side] [DecidableEq Side]
    {seed : PMF Seed} {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    (f : Input → Side) :
    dist (uniformMapSeededHash f seed hash) (uniformMapSeededUniform f seed) ≤
      Real.sqrt ((Fintype.card Output : ℝ) * (Finset.univ.image f).card / Fintype.card Input) /
        2 := by
  let joint : PMF (Side × Input) := (PMF.uniformOfFintype Input).map fun x => (f x, x)
  have hlhl := hhash.leftover_hash_conditional (joint.map Prod.fst) (PMF.conditionalSnd joint)
  rw [conditional_seededHash_eq_uniformMapSeededHash f seed hash,
    conditional_uniform_eq_uniformMapSeededUniform f seed,
    avg_collisionProbability_conditionalSnd_uniform_map f, ← mul_div_assoc] at hlhl
  exact hlhl

/-- **Conditional leftover hash lemma for functions of bounded image size.**
If `f : Input → Side` has image cardinality at most `L` and `hash : Seed → Input → Output` is
two-universal under `seed`, then `(f x, s, hash s x)` is within statistical distance
`√(|Output| · L / |Input|) / 2` of `(f x, s, u)`. -/
theorem IsTwoUniversal.leftover_hash_of_card_image_le {Seed Input Output Side : Type*}
    [Fintype Seed] [Fintype Input] [Nonempty Input] [Fintype Output] [Nonempty Output]
    [Fintype Side] [DecidableEq Side]
    {seed : PMF Seed} {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    {f : Input → Side} {L : ℕ} (hcard : (Finset.univ.image f).card ≤ L) :
    dist (uniformMapSeededHash f seed hash) (uniformMapSeededUniform f seed) ≤
      Real.sqrt ((Fintype.card Output : ℝ) * L / Fintype.card Input) / 2 := by
  refine (hhash.leftover_hash_uniform_map f).trans ?_
  have hle : (Fintype.card Output : ℝ) * (Finset.univ.image f).card / Fintype.card Input ≤
      (Fintype.card Output : ℝ) * L / Fintype.card Input := by
    gcongr
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle) (by norm_num)

/-- **Conditional leftover hash lemma in `CloseTo` form without finiteness on `Side` or `Seed`.**
Factoring `f : Input → Side` through its finite image and restricting `seed : PMF Seed` to its
finite support subtype lifts `IsTwoUniversal.leftover_hash_uniform_map` to arbitrary (possibly
infinite) `Side` and `Seed` types. -/
theorem IsTwoUniversal.closeTo_leftover_hash_uniform_map {Seed Input Output Side : Type*}
    [Fintype Input] [Nonempty Input] [Fintype Output] [Nonempty Output] [DecidableEq Side]
    {seed : PMF Seed} (hseed : seed.support.Finite) {hash : Seed → Input → Output}
    (hhash : IsTwoUniversal seed hash) (f : Input → Side) :
    CloseTo (uniformMapSeededHash f seed hash) (uniformMapSeededUniform f seed)
      (ENNReal.ofReal
        (Real.sqrt ((Fintype.card Output : ℝ) * (Finset.univ.image f).card / Fintype.card Input) /
          2)) := by
  classical
  let _ : Fintype {s : Seed // s ∈ seed.support} := hseed.fintype
  let seed' : PMF {s : Seed // s ∈ seed.support} :=
    ⟨fun s => seed s.val, by
      have h := seed.hasSum_coe_one
      rwa [← hasSum_subtype_iff_of_support_subset (s := seed.support)
        (fun s hs => (PMF.mem_support_iff seed s).mpr (Function.mem_support.mp hs))] at h⟩
  have hmap_seed : seed'.map Subtype.val = seed := by
    ext s
    rw [PMF.map_apply]
    by_cases hs : s ∈ seed.support
    · rw [tsum_eq_single ⟨s, hs⟩]
      · simp only [↓reduceIte]
        rfl
      · intro t ht
        simp [show s ≠ t.val from fun h => ht (Subtype.ext h.symm)]
    · rw [tsum_eq_zero_iff.mpr]
      · exact ((PMF.apply_eq_zero_iff seed s).mpr hs).symm
      · intro t
        simp [show s ≠ t.val from fun h => hs (h ▸ t.property)]
  have hhash' : IsTwoUniversal seed' (fun s => hash s.val) :=
    IsUniversalHash.precompose_seed seed' Subtype.val (hmap_seed.symm ▸ hhash)
  let f' : Input → {y : Side // y ∈ Finset.univ.image f} :=
    fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  have hcard_eq : (Finset.univ.image f').card = (Finset.univ.image f).card := by
    rw [← Finset.card_image_of_injective (Finset.univ.image f') Subtype.val_injective,
      Finset.image_image]
    rfl
  have hclose' := closeTo_of_dist_le_ofReal (hhash'.leftover_hash_uniform_map f')
  rw [hcard_eq] at hclose'
  let proj : {y : Side // y ∈ Finset.univ.image f} × {s : Seed // s ∈ seed.support} × Output →
      Side × Seed × Output := fun ⟨y, s, u⟩ => (y.val, s.val, u)
  have hhash_eq :
      (uniformMapSeededHash f' seed' (fun s => hash s.val)).map proj =
        uniformMapSeededHash f seed hash := by
    simp only [uniformMapSeededHash, PMF.map_bind, PMF.map_comp, Function.comp_def, f', proj]
    congr 1 with x : 1
    rw [show (fun s : {s : Seed // s ∈ seed.support} => (f x, s.val, hash s.val x)) =
        (fun s => (f x, s, hash s x)) ∘ Subtype.val from rfl, ← PMF.map_comp, hmap_seed]
  have hunif_eq :
      (uniformMapSeededUniform f' seed').map proj = uniformMapSeededUniform f seed := by
    simp only [uniformMapSeededUniform, PMF.map_bind, PMF.map_comp, Function.comp_def, f', proj]
    congr 1 with x : 1
    rw [show (fun s : {s : Seed // s ∈ seed.support} =>
          (PMF.uniformOfFintype Output).map fun u => (f x, s.val, u)) =
        (fun s => (PMF.uniformOfFintype Output).map fun u => (f x, s, u)) ∘ Subtype.val from rfl,
      ← PMF.bind_map, hmap_seed]
  simpa only [hhash_eq, hunif_eq] using hclose'.map proj

/-- **Conditional leftover hash lemma in `CloseTo` form for functions of bounded image size**,
without requiring `[Fintype Side]` or `[Fintype Seed]`. -/
theorem IsTwoUniversal.closeTo_leftover_hash_of_card_image_le {Seed Input Output Side : Type*}
    [Fintype Input] [Nonempty Input] [Fintype Output] [Nonempty Output] [DecidableEq Side]
    {seed : PMF Seed} (hseed : seed.support.Finite) {hash : Seed → Input → Output}
    (hhash : IsTwoUniversal seed hash) {f : Input → Side} {L : ℕ}
    (hcard : (Finset.univ.image f).card ≤ L) :
    CloseTo (uniformMapSeededHash f seed hash) (uniformMapSeededUniform f seed)
      (ENNReal.ofReal (Real.sqrt ((Fintype.card Output : ℝ) * L / Fintype.card Input) / 2)) := by
  refine (hhash.closeTo_leftover_hash_uniform_map hseed f).mono (ENNReal.ofReal_le_ofReal ?_)
  have hle : (Fintype.card Output : ℝ) * (Finset.univ.image f).card / Fintype.card Input ≤
      (Fintype.card Output : ℝ) * L / Fintype.card Input := by
    gcongr
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hle) (by norm_num)

end Cslib.Probability
