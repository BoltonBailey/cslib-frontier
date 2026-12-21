/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Uniform binary strings

Uniform sampling from `Fin n → Bool`, represented as a list. The recursive equations connect
this finite uniform distribution to a program drawing one independent fair bit at a time.

## Main definitions

* `Cslib.BitString.uniformList`: uniform fixed-length words represented as lists.

## Main results

* `Cslib.BitString.uniformList_succ`, `Cslib.BitString.uniformList_add`: independent decomposition.
* `Cslib.BitString.mem_support_uniformList_iff`: support is exactly the requested length.
* `Cslib.BitString.uniformList_map_of_bijective`: length-preserving permutations preserve
  uniformity.
* `Cslib.BitString.uniformList_map_apply`,
  `Cslib.BitString.toOuterMeasure_map_uniformList_toReal`: the probability of a value or event
  under a map of a uniform word is the fraction of words of that length mapping into it.
* `Cslib.BitString.uniformList_apply`,
  `Cslib.BitString.uniformList_apply_le`,
  `Cslib.BitString.toOuterMeasure_uniformList_finset_le`,
  `Cslib.BitString.toOuterMeasure_lookup_uniformList_le`: point-mass bound `1 / 2 ^ n`, finite-set
  union bound `s.card * (1 / 2 ^ n)`, and finite-cache lookup union bound
  `cache.length * (1 / 2 ^ n)` for `uniformList n`.

## References

Adapted from Cslib/Probability/BitString.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, placed in the shared bit-string namespace.
-/

@[expose] public section

namespace Cslib.BitString

open Probability

/-- The uniform distribution on binary words of exactly `n` bits. -/
noncomputable def uniformList (n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn

/-- The uniform distribution on words of `0` bits is the point mass at the empty word. -/
@[simp] theorem uniformList_zero : uniformList 0 = PMF.pure [] := by
  simp [uniformList, PMF.map, Function.comp_def]

/-- A uniform nonempty string consists of a fair first bit and an independent uniform tail. -/
theorem uniformList_succ (n : ℕ) :
    uniformList (n + 1) = (PMF.uniformOfFintype Bool).bind
      (fun bit => (uniformList n).map (List.cons bit)) := by
  rw [uniformList, ← PMF.uniformOfFintype_map_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Bool),
    PMF.map_comp, ← PMF.uniformOfFintype_prod]
  simp [uniformList, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.consEquiv]

/-- Concatenating independent uniform words gives a uniform word of the combined length. -/
theorem uniformList_add (m n : ℕ) :
    uniformList (m + n) = (uniformList m).bind
      (fun left => (uniformList n).map (left ++ ·)) := by
  match m with
  | 0 => simp [PMF.map, Function.comp_def]
  | m + 1 => simp [Nat.succ_add, uniformList_succ, uniformList_add m n, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, PMF.bind_bind, Function.comp_def]

/-- Appending one independent fair bit gives a uniform word one bit longer. -/
theorem uniformList_snoc (n : ℕ) :
    uniformList (n + 1) = (uniformList n).bind
      (fun word => (PMF.uniformOfFintype Bool).map (fun bit => word ++ [bit])) := by
  simp [uniformList_add n 1, uniformList_succ 0, PMF.map, Function.comp_def]

/-- Every sampled word has exactly the requested length. -/
theorem length_of_mem_support_uniformList {n : ℕ} {word : List Bool}
    (h : word ∈ (uniformList n).support) : word.length = n :=
  ((PMF.mem_support_map_iff _ _ _).mp h).elim fun _ ⟨_, heq⟩ => heq ▸ List.length_ofFn

/-- Every word of the requested length has positive uniform probability, and no other word does. -/
theorem mem_support_uniformList_iff {n : ℕ} {word : List Bool} :
    word ∈ (uniformList n).support ↔ word.length = n :=
  ⟨length_of_mem_support_uniformList, fun h => h ▸ (PMF.mem_support_map_iff _ _ _).mpr
    ⟨word.get, PMF.mem_support_uniformOfFintype _, List.ofFn_get _⟩⟩

/-- Splitting a uniform tape gives two independent tapes, also when either length is zero. -/
theorem uniformList_bind_split {α : Type*} (first second : ℕ)
    (next : List Bool → List Bool → PMF α) :
    (uniformList (first + second)).bind (fun tape => next (tape.take first) (tape.drop first)) =
      (uniformList first).bind (fun front => (uniformList second).bind (next front)) := by
  rw [uniformList_add, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun front hfront => by
    simp [PMF.bind_map, Function.comp_def, ← length_of_mem_support_uniformList hfront]

/-- A prefix of a uniform word is uniform, with no condition on the discarded suffix. -/
theorem uniformList_take {n k : ℕ} (hkn : k ≤ n) :
    (uniformList n).map (List.take k) = uniformList k := by
  simpa [PMF.map, Function.comp_def, Nat.add_sub_of_le hkn] using
    uniformList_bind_split k (n - k) (fun front _ => PMF.pure front)

/-- A length-preserving permutation sends a uniform word to a uniform word of the same length.
This is a distributional fact and makes no assumption about computing the inverse. -/
theorem uniformList_map_of_bijective (f : List Bool → List Bool) (hf : Function.Bijective f)
    (hlen : ∀ word, (f word).length = word.length) (n : ℕ) :
    (uniformList n).map f = uniformList n := by
  let g (r : Fin n → Bool) : Fin n → Bool := fun i => (f (List.ofFn r))[i]'(by simp [hlen])
  have hg (r) : List.ofFn (g r) = f (List.ofFn r) :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp [g]
  have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp fun _ _ h =>
    List.ofFn_injective (hf.1 (by rw [← hg, ← hg, h]))
  simpa only [uniformList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    PMF.uniformOfFintype_bind_bijective hbij (k := PMF.pure ∘ List.ofFn)
      fun r => congrArg PMF.pure (hg r).symm

/-- The probability of a value of a function of a uniform word is the fraction of the words of
that length giving it. -/
theorem uniformList_map_apply {β : Type*} [DecidableEq β] (f : List Bool → β) (n : ℕ)
    (b : β) : ((uniformList n).map f) b =
      ((Finset.univ.filter fun r : Fin n → Bool => f (List.ofFn r) = b).card : ENNReal) /
        2 ^ n := by
  simp [uniformList, PMF.map_comp, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.sum_ite, div_eq_mul_inv, @eq_comm _ b]

open Classical in
/-- The real probability that a function of a uniform word of length `n` lands in `S` is the
fraction of words of that length mapping into `S`. -/
theorem toOuterMeasure_map_uniformList_toReal {β : Type*} (f : List Bool → β) (n : ℕ)
    (S : Set β) :
    (((uniformList n).map f).toOuterMeasure S).toReal =
      ((Finset.univ.filter fun r : Fin n → Bool => f (List.ofFn r) ∈ S).card : ℝ) / 2 ^ n := by
  simpa [uniformList, PMF.map_comp, PMF.toOuterMeasure_map_apply] using
    PMF.toOuterMeasure_uniformOfFintype_toReal (α := Fin n → Bool) (f ∘ List.ofFn ⁻¹' S)

/-- `uniformList n` gives each word of length `n` probability `2⁻ⁿ` and every other word `0`. -/
theorem uniformList_apply (n : ℕ) (word : List Bool) :
    uniformList n word = if word.length = n then ((2 : ENNReal) ^ n)⁻¹ else 0 := by
  split_ifs with h
  · subst h
    have hval : uniformList word.length (List.ofFn word.get) = ((2 : ENNReal) ^ word.length)⁻¹ := by
      simp [uniformList, PMF.map_apply, PMF.uniformOfFintype_apply, List.ofFn_inj, -List.ofFn_get]
    rwa [List.ofFn_get] at hval
  · exact (PMF.apply_eq_zero_iff _ _).2 (h ∘ length_of_mem_support_uniformList)

/-- Every candidate word `r` has probability at most `1 / 2 ^ n` under `uniformList n`. -/
theorem uniformList_apply_le (n : ℕ) (r : List Bool) :
    uniformList n r ≤ (1 : ENNReal) / 2 ^ n := by
  rw [uniformList_apply, one_div]
  split_ifs <;> simp

/-- Union bound on finite candidate sets: a uniform `n`-bit word lands in a finite set `s` with
outer measure at most `s.card * (1 / 2 ^ n)`. -/
theorem toOuterMeasure_uniformList_finset_le (n : ℕ) (s : Finset (List Bool)) :
    (uniformList n).toOuterMeasure s ≤ s.card * ((1 : ENNReal) / 2 ^ n) := by
  rw [PMF.toOuterMeasure_apply_finset, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun r _ => uniformList_apply_le n r

/-- Union bound on finite-cache lookups: a uniform `n`-bit word hits the domain of a finite
association list `cache` with outer measure at most `cache.length * (1 / 2 ^ n)`. -/
theorem toOuterMeasure_lookup_uniformList_le {V : Type*} (n : ℕ)
    (cache : List (List Bool × V)) :
    (uniformList n).toOuterMeasure {r | (cache.lookup r).isSome} ≤
      (cache.length : ENNReal) * ((1 : ENNReal) / 2 ^ n) := by
  refine ((uniformList n).toOuterMeasure.mono fun r hr => ?_).trans
    ((toOuterMeasure_uniformList_finset_le n (cache.map Prod.fst).toFinset).trans ?_)
  · obtain ⟨e, he, hit⟩ := List.lookup_isSome_iff.mp hr
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, (eq_of_beq hit).symm⟩)
  · gcongr
    exact_mod_cast (List.toFinset_card_le _).trans (List.length_map _).le

end Cslib.BitString
