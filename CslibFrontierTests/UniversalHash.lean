/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.HashIsolation
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.UniversalHash.MultiSample

/-!
# Universal hashing and multi-sample leftover hash tests

Checked instances, tight bounds, and hypothesis counterexamples for single-sample and
multi-sample universal hashing ([BonehShoup2023], §8.10.4, Theorem 8.11).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalHash

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

private def xorHash (seed value : Bool) : Bool := value ^^ seed

private theorem isUniversalHash_xorHash_zero (seed : PMF Bool) :
    IsUniversalHash seed xorHash 0 := by
  intro x y hxy
  have hempty : {s | xorHash s x = xorHash s y} = ∅ := by
    ext s
    cases x <;> cases y <;> cases s <;> simp_all [xorHash]
  simp [hempty]

private theorem xor_twoUniversal (seed : PMF Bool) : IsTwoUniversal seed xorHash := by
  intro x y hxy
  have hempty : {s | xorHash s x = xorHash s y} = ∅ := by
    ext s
    cases x <;> cases y <;> cases s <;> simp_all [xorHash]
  simp [hempty]

private def coordHash (key : Bool) (input : Bool × Bool) : Bool :=
  if key then input.1 else input.2

private theorem coord_twoUniversal :
    IsTwoUniversal (PMF.uniformOfFintype Bool) coordHash :=
  isTwoUniversal_iff_sum_ite_le.mpr <| by
    rintro ⟨a, b⟩ ⟨c, d⟩ hne
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [coordHash, Fintype.sum_bool, PMF.uniformOfFintype_apply] at *

private theorem pi_pure_unit {α : Type*} [Finite α] (a : α) :
    PMF.pi (fun _ : Unit => PMF.pure a) = PMF.pure (fun _ : Unit => a) := by
  ext f
  rw [PMF.pi_apply, Fintype.prod_unique, PMF.pure_apply, PMF.pure_apply]
  congr 1
  exact propext ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩

private theorem dist_pure_uniformOfFintype_unit_bool (b : Bool) :
    dist (PMF.pure (fun _ : Unit => b)) (PMF.uniformOfFintype (Unit → Bool)) = 1 / 2 := by
  let e := Equiv.funUnique Unit Bool
  rw [← dist_map_of_injective _ _ e.injective, uniformOfFintype_map_equiv e,
    PMF.pure_map, dist_uniformOfFintype_bool]
  cases b <;> norm_num [e]

private theorem dist_bind_pure_uniformOfFintype_unit_bool (f : Bool → Bool) :
    dist ((PMF.uniformOfFintype Bool).bind fun k => PMF.pure (k, fun _ : Unit => f k))
      (PMF.uniformOfFintype (Bool × (Unit → Bool))) = 1 / 2 := by
  have h1 :
      ((PMF.uniformOfFintype Bool).bind fun k => PMF.pure (k, fun _ : Unit => f k)) =
        (PMF.uniformOfFintype Bool).bind fun k =>
          (PMF.pure (fun _ : Unit => f k)).map (k, ·) := by
    simp
  rw [h1, ← PMF.uniformOfFintype_prod, dist_bind_pair]
  simp [dist_pure_uniformOfFintype_unit_bool, PMF.uniformOfFintype_apply]

/-! ### Single-sample bounds, public seed, and isolation -/

example : (∑ key : Bool,
    if coordHash key (false, false) = coordHash key (true, false)
      then (PMF.uniformOfFintype Bool key).toReal else 0) = (1 / 2 : ℝ) := by
  norm_num [coordHash, Fintype.sum_bool, PMF.uniformOfFintype_apply]

/-- Keeping the public seed distinguishes a fixed source from an independent uniform digest. -/
example : dist (seededHash (PMF.uniformOfFintype Bool) (PMF.pure false) xorHash)
    ((PMF.uniformOfFintype Bool).bind
      (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) = 1 / 2 := by
  norm_num [dist_eq, seededHash, PMF.bind_apply, PMF.map_apply, PMF.pure_apply,
    PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, xorHash]

/-- Revealing an injective function image leaves zero conditional entropy. -/
example (seed source : PMF Bool) :
    conditionalEntropy (seed.bind (fun s => source.map
      (fun x => ((s, x, xorHash s x), xorHash s x)))) = 0 := by
  apply le_antisymm _ (conditionalEntropy_nonneg _)
  simpa using (xor_twoUniversal seed).conditionalEntropy_hash_le source id xorHash

/-- Concrete `2`-universal union bound attained on two points of `coord_twoUniversal`. -/
example : (PMF.uniformOfFintype Bool).toOuterMeasure
    {key | ¬ Set.InjOn (coordHash key)
      ({(false, false), (true, false)} : Finset (Bool × Bool))} = (2 : ℝ≥0∞)⁻¹ := by
  refine le_antisymm ((IsUniversalHash.toOuterMeasure_not_injOn_le coord_twoUniversal
    ({(false, false), (true, false)} : Finset (Bool × Bool))).trans
      (by simp [Fintype.card_bool])) ?_
  have h : ({false} : Set Bool) ⊆ {key : Bool | ¬ Set.InjOn (coordHash key)
      ({(false, false), (true, false)} : Finset (Bool × Bool))} := by
    rintro key rfl
    simp [Set.InjOn, coordHash]
  refine le_trans ?_ ((PMF.uniformOfFintype Bool).toOuterMeasure.mono h)
  simp [PMF.uniformOfFintype_apply]

/-! ### Multi-sample hypothesis probes (Theorem 8.11) -/

private theorem dist_seededHash_pi_xorHash_pure_unit :
    dist (seededHash (PMF.uniformOfFintype Bool) (PMF.pi (fun _ : Unit => PMF.pure false))
        (fun s x i => xorHash s (x i)))
      (PMF.uniformOfFintype (Bool × (Unit → Bool))) = 1 / 2 := by
  rw [pi_pure_unit]
  simpa [seededHash] using dist_bind_pure_uniformOfFintype_unit_bool (fun s => xorHash s false)

/-- Probe 1 (`0 ≤ 1 + α`): tight at `α = -1`, fails at `α = -2` where clamping gives `0 < 1/2`. -/
example :
    dist (seededHash (PMF.uniformOfFintype Bool) (PMF.pi (fun _ : Unit => PMF.pure false))
        (fun s x i => xorHash s (x i)))
      (PMF.uniformOfFintype (Bool × (Unit → Bool))) ≤
      Fintype.card Unit * Real.sqrt (Fintype.card Bool * 1 + (-1)) / 2 := by
  have hhash : IsUniversalHash (PMF.uniformOfFintype Bool) xorHash
      (ENNReal.ofReal ((1 + (-1 : ℝ)) / Fintype.card Bool)) := by
    simpa using isUniversalHash_xorHash_zero (PMF.uniformOfFintype Bool)
  exact hhash.dist_seededHash_pi_uniformOfFintype_le (by norm_num)
    (fun _ : Unit => PMF.pure false) (fun _ x => toReal_apply_le_one (PMF.pure false) x)

example :
    IsUniversalHash (PMF.uniformOfFintype Bool) xorHash
        (ENNReal.ofReal ((1 + (-2 : ℝ)) / Fintype.card Bool)) ∧
      ¬ (dist (seededHash (PMF.uniformOfFintype Bool) (PMF.pi (fun _ : Unit => PMF.pure false))
            (fun s x i => xorHash s (x i)))
          (PMF.uniformOfFintype (Bool × (Unit → Bool))) ≤
          Fintype.card Unit * Real.sqrt (Fintype.card Bool * 1 + (-2)) / 2) := by
  refine ⟨?_, ?_⟩
  · rw [ENNReal.ofReal_eq_zero.mpr (by norm_num)]
    exact isUniversalHash_xorHash_zero (PMF.uniformOfFintype Bool)
  · rw [dist_seededHash_pi_xorHash_pure_unit]
    norm_num

/-- Probe 2 (mutual independence): independent uniform bits give `dist = 0`, whereas correlated
`(b, b)` with uniform marginals gives `dist = 1 / 2`. -/
private noncomputable def diagSource : PMF (Bool → Bool) :=
  (PMF.uniformOfFintype Bool).map (fun b _ => b)

example :
    dist (seededHash (PMF.uniformOfFintype Bool)
        (PMF.pi (fun _ : Bool => PMF.uniformOfFintype Bool))
        (fun s x i => xorHash s (x i)))
      (PMF.uniformOfFintype (Bool × (Bool → Bool))) = 0 := by
  apply le_antisymm _ dist_nonneg
  have hhash : IsUniversalHash (PMF.uniformOfFintype Bool) xorHash
      (ENNReal.ofReal ((1 + (-1 : ℝ)) / Fintype.card Bool)) := by
    simpa using isUniversalHash_xorHash_zero (PMF.uniformOfFintype Bool)
  have h := hhash.dist_seededHash_pi_uniformOfFintype_le (γ := 1 / 2) (by norm_num)
    (fun _ : Bool => PMF.uniformOfFintype Bool) (fun _ x => by
      norm_num [PMF.uniformOfFintype_apply])
  simpa using h

example :
    (∀ i : Bool, diagSource.map (fun x => x i) = PMF.uniformOfFintype Bool) ∧
      dist (seededHash (PMF.uniformOfFintype Bool) diagSource (fun s x i => xorHash s (x i)))
        (PMF.uniformOfFintype (Bool × (Bool → Bool))) = 1 / 2 := by
  refine ⟨fun i => by rw [diagSource, PMF.map_comp]; exact PMF.map_id _, ?_⟩
  have h1 :
      seededHash (PMF.uniformOfFintype Bool) diagSource (fun s x i => xorHash s (x i)) =
        (PMF.uniformOfFintype Bool).bind fun s =>
          (diagSource.map (fun x i => xorHash s (x i))).map (s, ·) := by
    simp [seededHash, PMF.map_comp, Function.comp_def]
  have hstep (s : Bool) :
      dist (diagSource.map (fun x i => xorHash s (x i)))
        (PMF.uniformOfFintype (Bool → Bool)) = 1 / 2 := by
    let e := Equiv.boolArrowEquivProd Bool
    rw [← dist_map_of_injective _ _ e.injective, uniformOfFintype_map_equiv e,
      diagSource, PMF.map_comp, PMF.map_comp]
    cases s <;>
      norm_num [e, Equiv.boolArrowEquivProd, dist_eq, PMF.map_apply,
        PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
        xorHash, Function.comp_def]
  rw [h1, ← PMF.uniformOfFintype_prod, dist_bind_pair]
  simp [hstep, PMF.uniformOfFintype_apply]

/-- Probe 3 (seed-sample independence): `xorHash k k = false` has distance `1 / 2`. -/
example :
    dist ((PMF.uniformOfFintype Bool).map (fun k => (k, fun _ : Unit => xorHash k k)))
      (PMF.uniformOfFintype (Bool × (Unit → Bool))) = 1 / 2 := by
  simpa [PMF.map, Function.comp_def, xorHash] using
    dist_bind_pure_uniformOfFintype_unit_bool (fun _ => false)

/-- Probe 4 (universality): a constant hash fails `IsTwoUniversal` and exceeds the bound. -/
private def constHash (_ : Bool) (_ : Bool × Bool) : Bool := false

example :
    ¬ IsTwoUniversal (PMF.uniformOfFintype Bool) constHash ∧
      ¬ (dist (seededHash (PMF.uniformOfFintype Bool)
            (PMF.pi (fun _ : Unit => PMF.uniformOfFintype (Bool × Bool)))
            (fun s x i => constHash s (x i)))
          (PMF.uniformOfFintype (Bool × (Unit → Bool))) ≤
          Fintype.card Unit * Real.sqrt (Fintype.card Bool * (1 / 4 : ℝ) + 0) / 2) := by
  refine ⟨?_, ?_⟩
  · rw [isTwoUniversal_iff_sum_ite_le]
    push Not
    refine ⟨(false, false), (true, false), by decide, ?_⟩
    norm_num [constHash, Fintype.sum_bool, PMF.uniformOfFintype_apply]
  · have hlaw :
        seededHash (PMF.uniformOfFintype Bool)
          (PMF.pi (fun _ : Unit => PMF.uniformOfFintype (Bool × Bool)))
          (fun s x i => constHash s (x i)) =
        (PMF.uniformOfFintype Bool).bind fun k => PMF.pure (k, fun _ : Unit => false) := by
      simp [seededHash, constHash, PMF.map, Function.comp_def, PMF.bind_const]
    rw [hlaw, dist_bind_pure_uniformOfFintype_unit_bool]
    intro h
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 / 2) := by
      simp only [Fintype.card_unique, Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat, one_mul,
        add_zero] at h
      linarith
    have hsq := mul_self_le_mul_self (by norm_num) h1
    rw [Real.mul_self_sqrt (by norm_num)] at hsq
    linarith

/-- Probe 5 (guessing-probability bound `hmass`): a point mass exceeds the bound at `γ = 1 / 8`. -/
example :
    ¬ (dist (seededHash (PMF.uniformOfFintype Bool)
        (PMF.pi (fun _ : Unit => PMF.pure (false, false)))
        (fun s x i => coordHash s (x i)))
      ((PMF.uniformOfFintype Bool).bind
        (fun s => (PMF.uniformOfFintype (Unit → Bool)).map (s, ·))) ≤
      Fintype.card Unit * Real.sqrt (Fintype.card Bool * (1 / 8 : ℝ)) / 2) := by
  have hdist :
      dist (seededHash (PMF.uniformOfFintype Bool)
          (PMF.pi (fun _ : Unit => PMF.pure (false, false)))
          (fun s x i => coordHash s (x i)))
        (PMF.uniformOfFintype (Bool × (Unit → Bool))) = 1 / 2 := by
    rw [pi_pure_unit]
    simpa [seededHash, coordHash] using
      dist_bind_pure_uniformOfFintype_unit_bool (fun _ => false)
  rw [PMF.uniformOfFintype_prod, hdist]
  have hsqrt : Real.sqrt (2 * (1 / 8 : ℝ)) = 1 / 2 := by
    have h : (2 : ℝ) * (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  simp only [Fintype.card_unit, Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat, one_mul, hsqrt]
  norm_num

/-! ### Concrete positive instances over `ZMod 5` and non-i.i.d. sources -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `(1 + 1) / 5`-universal two-block polynomial hash over `ZMod 5` on `m = 3` samples. -/
example (source : Fin 3 → PMF (ZMod 5 × ZMod 5))
    (hmass : ∀ i x, (source i x).toReal ≤ 1 / 25) :
    dist (seededHash (PMF.uniformOfFintype (ZMod 5)) (PMF.pi source)
        (fun k x i => polyHash k [(x i).1, (x i).2]))
      (PMF.uniformOfFintype (ZMod 5 × (Fin 3 → ZMod 5))) ≤
      3 * Real.sqrt (5 * (1 / 25 : ℝ) + 1) / 2 := by
  have hpoly : IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
      (fun k (p : ZMod 5 × ZMod 5) => polyHash k [p.1, p.2])
      (ENNReal.ofReal ((1 + (1 : ℝ)) / Fintype.card (ZMod 5))) := by
    have h2 : IsUniversalHash (PMF.uniformOfFintype (ZMod 5))
        (fun k (m : {m : List (ZMod 5) // m.length ≤ 2}) => polyHash k m) (2 / 5) := by
      simpa using isUniversalHash_polyHash (F := ZMod 5) 2
    have hpre := h2.precompose (encode := fun p : ZMod 5 × ZMod 5 => ⟨[p.1, p.2], by simp⟩)
      (fun p q h => by
        have h' := congrArg Subtype.val h
        simp only [List.cons.injEq, and_true] at h'
        exact Prod.ext h'.1 h'.2)
    have heq : ENNReal.ofReal ((1 + (1 : ℝ)) / Fintype.card (ZMod 5)) = (2 / 5 : ℝ≥0∞) := by
      rw [ZMod.card 5]
      norm_num [ENNReal.ofReal_div_of_pos]
    rwa [heq]
  simpa [ZMod.card 5] using
    hpoly.dist_seededHash_pi_uniformOfFintype_le (by norm_num) source hmass

/-- Two-universal family with non-identically distributed independent samples. -/
example :
    dist (seededHash (PMF.uniformOfFintype Bool)
        (PMF.pi (fun b : Bool =>
          if b then PMF.uniformOfFintype (Bool × Bool)
          else (PMF.uniformOfFintype Bool).map (false, ·)))
        (fun s x i => coordHash s (x i)))
      ((PMF.uniformOfFintype Bool).bind
        (fun s => (PMF.uniformOfFintype (Bool → Bool)).map (s, ·))) ≤
      Real.sqrt (2 * (1 / 4 : ℝ)) / 2 + Real.sqrt (2 * (1 / 2 : ℝ)) / 2 := by
  have h := coord_twoUniversal.leftover_hash_pi (fun b : Bool =>
    if b then PMF.uniformOfFintype (Bool × Bool)
    else (PMF.uniformOfFintype Bool).map (false, ·))
  have hcp_false : collisionProbability
      ((PMF.uniformOfFintype Bool).map (fun b => (false, b))) = 1 / 2 := by
    rw [collisionProbability_map_of_injective _ _ (fun _ _ h => (Prod.mk.injEq _ _ _ _).mp h |>.2),
      collisionProbability_uniform]
    norm_num
  simpa [Fintype.sum_bool, collisionProbability_uniform, hcp_false] using h

/-- Multiplicativity of collision probability over `PMF.piFin` (empty and dependent infinite
`Fin 2` families), pairwise collision-sum swap, and average-collision `L₂`-to-`L₁` bound. -/
example :
    collisionProbability (PMF.piFin (k := 0) (α := fun _ => ℕ) fun i => i.elim0) = 1 ∧
      collisionProbability (PMF.piFin (k := 2) (α := fun i => if i = 0 then Bool else ℕ)
        fun i => if h : i = 0 then (ite_eq_left h).symm ▸ (PMF.uniformOfFintype Bool)
          else (ite_eq_right h).symm ▸ PMF.pure (0 : ℕ)) = 1 / 2 ∧
      4 * dist (seededHash (PMF.uniformOfFintype Bool) (PMF.pure false) xorHash)
        ((PMF.uniformOfFintype Bool).bind (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) ^ 2 ≤
        Fintype.card Bool *
          (∑ x : Bool, ∑ y : Bool, (PMF.pure false x).toReal * (PMF.pure false y).toReal *
            (∑ s : Bool, if xorHash s x = xorHash s y
              then (PMF.uniformOfFintype Bool s).toReal else 0)) - 1 := by
  refine ⟨by rw [collisionProbability_piFin]; simp, ?_, ?_⟩
  · rw [collisionProbability_piFin, Fin.prod_univ_two]
    have hpure : collisionProbability (PMF.pure (0 : ℕ)) = 1 := by
      rw [collisionProbability, tsum_eq_single (0 : ℕ) (fun n hn => by simp [PMF.pure_apply, hn])]
      simp
    simp [collisionProbability_uniform, hpure]
  · rw [← sum_mul_collisionProbability_map (PMF.uniformOfFintype Bool) (PMF.pure false) xorHash]
    exact four_mul_dist_seededHash_uniform_sq_le
      (PMF.uniformOfFintype Bool) (PMF.pure false) xorHash

end CslibFrontierTests.UniversalHash
