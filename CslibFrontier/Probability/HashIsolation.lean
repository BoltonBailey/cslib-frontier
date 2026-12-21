/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Hashing isolates preimages

Given an image `f x`, a universal hash can isolate `x` among its other preimages. On successful
isolation, every predicate of `x` is determined by the revealed information. Consequently, the
remaining conditional entropy of a bit is bounded by the probability of a hash collision inside
the fiber. The seed stays public; a predicate may depend on it, so it can include a fresh parity
query as well as the hash matrix.

## Main results

* `Cslib.Probability.IsTwoUniversal.fiber_collision_le`: failure to isolate a preimage.
* `Cslib.Probability.IsTwoUniversal.conditionalEntropy_hash_le`: entropy bounded by collisions.
* `Cslib.Probability.conditionalEntropy_random_hash_le`: entropy averaged over public hash lengths.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Section 4, proof of Lemma 3.
  The isolation and averaged entropy bounds allow arbitrary two-universal families and
  input distributions, retaining the sampled hash length as public information.

Adapted from Probability/HashIsolation.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`.

-/

public section

namespace Cslib.Probability

open Cslib.Probability.PMF

variable {Seed Input Image Output : Type*}
  [Fintype Seed] [Fintype Input] [Finite Image] [Fintype Output]

private theorem sum_isolation_error_le (size count : ℕ) :
    (∑ i ∈ Finset.range count, min 1 ((size - 1 : ℕ) / (2 : ℝ) ^ (i + 1))) ≤
      Real.logb 2 size + 2 := by
  let cutoff := Nat.log 2 size
  have hmass : ((size - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (cutoff + 1) := by
    exact_mod_cast (Nat.sub_le size 1).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two size).le
  calc
    _ ≤ ∑ i ∈ Finset.range (cutoff + count), min 1 ((size - 1 : ℕ) / (2 : ℝ) ^ (i + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left _ _))
        fun _ _ _ => le_min zero_le_one (by positivity)
    _ = (∑ i ∈ Finset.range cutoff, min 1 ((size - 1 : ℕ) / (2 : ℝ) ^ (i + 1))) +
        ∑ i ∈ Finset.range count, min 1 ((size - 1 : ℕ) / (2 : ℝ) ^ (cutoff + i + 1)) :=
      Finset.sum_range_add _ _ _
    _ ≤ (∑ _i ∈ Finset.range cutoff, (1 : ℝ)) + ∑ i ∈ Finset.range count, (1 / (2 : ℝ)) ^ i :=
      add_le_add (Finset.sum_le_sum fun _ _ => min_le_left _ _)
        (Finset.sum_le_sum fun i _ => (min_le_right _ _).trans <| by
          rw [div_le_iff₀ (by positivity), show cutoff + i + 1 = i + (cutoff + 1) by omega,
            pow_add, one_div, inv_pow, inv_mul_cancel_left₀ (by positivity)]
          exact hmass)
    _ ≤ Real.logb 2 size + 2 := by
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using
        add_le_add (Real.natLog_le_logb size 2) (sum_geometric_two_le count)

omit [Finite Image] in
open Classical in
/-- The chance that a hash fails to isolate a preimage is at most the number of its competitors
divided by the hash alphabet size, capped at one. No assumption on the fiber sizes is needed. -/
theorem IsTwoUniversal.fiber_collision_le {seed : PMF Seed} {hash : Seed → Input → Output}
    (hhash : IsTwoUniversal seed hash) (f : Input → Image) (x : Input) :
    (∑ s, if ∃ y, y ≠ x ∧ f y = f x ∧ hash s y = hash s x then (seed s).toReal else 0) ≤
      min 1 ((Nat.card {y // f y = f x} - 1 : ℕ) / (Fintype.card Output : ℝ)) := by
  refine le_min
    ((Finset.sum_le_sum fun _ _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]).trans_eq
      (sum_toReal seed)) ?_
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_erase_of_mem (by simp : x ∈ Finset.univ.filter (fun y => f y = f x)),
    ← Fintype.card_subtype, Nat.card_eq_fintype_card, and_comm, and_left_comm, and_assoc] using
    hhash.collision_with_set_le (Finset.univ.filter (fun y => f y = f x)) x

omit [Fintype Seed] in
/-- Conditional entropy after revealing the seed, the function image, and the hash value is
bounded by the expected probability that the hash leaves more than one possible preimage. -/
theorem IsTwoUniversal.conditionalEntropy_hash_le [Finite Seed] {seed : PMF Seed}
    {hash : Seed → Input → Output} (hhash : IsTwoUniversal seed hash)
    (source : PMF Input) (f : Input → Image) (predicate : Seed → Input → Bool) :
    conditionalEntropy (seed.bind (fun s => source.map
      (fun x => ((s, f x, hash s x), predicate s x)))) ≤
      ∑ x, (source x).toReal *
        min 1 ((Nat.card {y // f y = f x} - 1 : ℕ) / (Fintype.card Output : ℝ)) := by
  classical
  let := Fintype.ofFinite Seed
  have hcollision (s : Seed) (x : Input) :
      (∃ p : Seed × Input, p ≠ (s, x) ∧ (p.1, f p.2, hash p.1 p.2) = (s, f x, hash s x)) ↔
        ∃ y, y ≠ x ∧ f y = f x ∧ hash s y = hash s x := by
    simp [Prod.exists, Prod.ext_iff]
  have h := conditionalEntropy_map_le_collision (seed.bind fun s => source.map (s, ·))
    (fun p => (p.1, f p.2, hash p.1 p.2)) (fun p => predicate p.1 p.2)
  simp only [Fintype.sum_prod_type, hcollision, PMF.map_bind, PMF.map_comp,
    Function.comp_def, bind_map_prodMk_apply, ENNReal.toReal_mul, Fintype.card_bool,
    Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_ite, mul_one,
    mul_zero] at h
  refine h.trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => by
    simpa only [Finset.mul_sum, mul_ite, mul_zero, mul_comm (source x).toReal (seed _).toReal] using
      mul_le_mul_of_nonneg_left (hhash.fiber_collision_le f x)
        (ENNReal.toReal_nonneg (a := source x))

omit [Fintype Seed] [Fintype Output] in
/-- Averaging over hash lengths `1, …, count` leaves at most the average logarithmic fiber size
plus two bits, divided by `count`. This is the entropy bound in Holenstein's Lemma 3. -/
theorem mean_conditionalEntropy_hash_le [Finite Seed] (count : ℕ) [NeZero count] (seed : PMF Seed)
    (source : PMF Input)
    (f : Input → Image) (hash : (i : Fin count) → Seed → Input → (Fin (i.val + 1) → Bool))
    (hhash : ∀ i, IsTwoUniversal seed (hash i)) (predicate : Fin count → Seed → Input → Bool) :
    (∑ i, conditionalEntropy (seed.bind (fun s => source.map
      (fun x => ((s, f x, hash i s x), predicate i s x))))) / count ≤
      ((∑ x, (source x).toReal * Real.logb 2 (Nat.card {y // f y = f x})) + 2) / count := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_pos.2 (NeZero.pos count)).le
  calc
    _ ≤ ∑ i : Fin count, ∑ x, (source x).toReal *
        min 1 ((Nat.card {y // f y = f x} - 1 : ℕ) / (2 : ℝ) ^ (i.val + 1)) :=
      Finset.sum_le_sum fun i _ => by
        simpa [Fintype.card_fun] using (hhash i).conditionalEntropy_hash_le source f (predicate i)
    _ = ∑ x, (source x).toReal * ∑ i ∈ Finset.range count,
        min 1 ((Nat.card {y // f y = f x} - 1 : ℕ) / (2 : ℝ) ^ (i + 1)) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    _ ≤ _ := by
      simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun x _ => mul_le_mul_of_nonneg_left
          (sum_isolation_error_le (Nat.card {y // f y = f x}) count)
          (ENNReal.toReal_nonneg (a := source x))

omit [Fintype Seed] [Fintype Output] in
/-- The averaged bound applies to the actual joint experiment with a public uniform hash
length. The dependent observation type records exactly the number of revealed hash bits. -/
theorem conditionalEntropy_random_hash_le [Finite Seed] (count : ℕ) [NeZero count]
    (seed : PMF Seed) (source : PMF Input) (f : Input → Image)
    (hash : (i : Fin count) → Seed → Input → (Fin (i.val + 1) → Bool))
    (hhash : ∀ i, IsTwoUniversal seed (hash i)) (predicate : Fin count → Seed → Input → Bool) :
    conditionalEntropy ((PMF.uniformOfFintype (Fin count)).bind (fun i =>
      seed.bind (fun s => source.map (fun x =>
        ((⟨i, (s, f x, hash i s x)⟩ : Σ i : Fin count, Seed × Image × (Fin (i.val + 1) → Bool)),
          predicate i s x))))) ≤
      ((∑ x, (source x).toReal * Real.logb 2 (Nat.card {y // f y = f x})) + 2) / count := by
  have havg := conditionalEntropy_bind_sigma (PMF.uniformOfFintype (Fin count))
    fun i => seed.bind fun s => source.map fun x => ((s, f x, hash i s x), predicate i s x)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin] at havg
  exact havg.trans_le (mean_conditionalEntropy_hash_le count seed source f hash hhash predicate)

end Cslib.Probability
