/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Expect
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi

/-!
# Uniform sampling and subset sums

A surjective additive homomorphism between finite groups preserves the uniform distribution.
In particular, translating a uniform group element by a fixed mask leaves it uniform (the
one-time pad).
Consequently, the sum over any nonempty subset of independently uniform group elements is
uniform, and two distinct nonempty subsets give independent uniform sums.
Replacing any one summand by a fresh uniform value also makes the complete sum uniform.

For bitstrings, addition is pointwise XOR. These subset sums are the pairwise independent
masks used by the Goldreich–Levin decoder. The joint-distribution theorem does not assert
mutual independence of three or more subset sums. The fiber-counting criterion is shared with
`PairwiseIndependentHash.Shift`; the subset-sum results are adapted from the cslib `crypto`
branch at `5ff69ca`.

## Main results

* `Cslib.Probability.card_mul_card_filter_eq_of_shift`,
  `Cslib.Probability.dens_filter_eq_of_shift`: translations force equal fibers.
* `Cslib.Probability.PMF.uniformOfFintype_map_of_shift`,
  `Cslib.Probability.PMF.uniformOfFintype_map_of_mul_shift`,
  `Cslib.Probability.PMF.uniformOfFintype_map_addHom`,
  `Cslib.Probability.PMF.uniformOfFintype_map_monoidHom`: uniformity from translations, in
  particular for surjective homomorphisms.
* `Cslib.Probability.PMF.uniformOfFintype_map_add_right`,
  `Cslib.Probability.PMF.uniformOfFintype_map_add_left`,
  `Cslib.Probability.PMF.uniformOfFintype_bind_add_right`,
  `Cslib.Probability.PMF.uniformOfFintype_bind_add_left`: a fixed mask leaves a uniform group
  element uniform (the one-time pad).
* `Cslib.Probability.PMF.uniformOfFintype_map_comp`: a uniform function read through an injection
  is uniform.
* `Cslib.Probability.PMF.uniformOfFintype_map_sum`,
  `Cslib.Probability.PMF.uniformOfFintype_map_sum_pair`: subset sums are uniform and pairwise
  independent.

## References

* [L. Trevisan, *CS276 Lecture 12: Goldreich–Levin*][Trevisan2009GL]
-/

public section

namespace Cslib.Probability

open Finset
open scoped ENNReal

section Fiber

variable {ι G : Type*} [Fintype ι] [AddGroup G] [Fintype G] [DecidableEq G]

/-- If every translate `f + c` of a function `f : ι → G` into a finite group is `f ∘ e` for a
permutation `e` of `ι`, then all fibers of `f` have the same size `|ι| / |G|`. -/
theorem card_mul_card_filter_eq_of_shift {f : ι → G}
    (hf : ∀ c : G, ∃ e : Equiv.Perm ι, ∀ i, f (e i) = f i + c) (y : G) :
    Fintype.card G * #{i | f i = y} = Fintype.card ι := by
  have hfib (z : G) : #{i | f i = z} = #{i | f i = y} :=
    (hf (-z + y)).elim fun e he => card_equiv e fun i => by simp [he, ← add_assoc, add_neg_eq_zero]
  simpa only [hfib, sum_const, card_univ, smul_eq_mul] using
    (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun _ _ => mem_univ _).symm

/-- **Uniformity from shifts**: if every translate `f + c` of a function `f : ι → G` into a
finite group is `f ∘ e` for a permutation `e` of `ι`, then `f` is uniformly distributed: for a
uniformly random `i`, `f i` takes each value with probability `1 / |G|`. -/
theorem dens_filter_eq_of_shift [Nonempty ι] {f : ι → G}
    (hf : ∀ c : G, ∃ e : Equiv.Perm ι, ∀ i, f (e i) = f i + c) (y : G) :
    dens {i | f i = y} = (Fintype.card G : ℚ≥0)⁻¹ := by
  have h := card_mul_card_filter_eq_of_shift hf y
  rw [dens_eq_card_div_card, ← h, Nat.cast_mul, div_mul_cancel_right₀]
  exact Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h.trans_ne Fintype.card_ne_zero))

end Fiber

namespace PMF

/-- A function whose output translations are realized by permutations of its input sends
uniform inputs to uniform outputs. -/
theorem uniformOfFintype_map_of_shift {ι G : Type*}
    [Fintype ι] [Nonempty ι] [AddGroup G] [Fintype G] {f : ι → G}
    (hf : ∀ c : G, ∃ e : Equiv.Perm ι, ∀ i, f (e i) = f i + c) :
    (PMF.uniformOfFintype ι).map f = PMF.uniformOfFintype G := by
  classical
  refine PMF.ext fun y => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp ?_
  simp [-PMF.map_apply, toReal_uniformOfFintype_map_apply, dens_filter_eq_of_shift hf]

section Mask

variable {G : Type*} [AddGroup G] [Fintype G]

/-- **One-time pad**: translating a uniform element of a finite group on the right by a fixed
mask leaves it uniform. -/
theorem uniformOfFintype_map_add_right (c : G) :
    (PMF.uniformOfFintype G).map (· + c) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv (Equiv.addRight c)

/-- **One-time pad**: translating a uniform element of a finite group on the left by a fixed mask
leaves it uniform. -/
theorem uniformOfFintype_map_add_left (c : G) :
    (PMF.uniformOfFintype G).map (c + ·) = PMF.uniformOfFintype G :=
  uniformOfFintype_map_equiv (Equiv.addLeft c)

/-- Masking a uniform draw on the right does not change an experiment that consumes it. -/
theorem uniformOfFintype_bind_add_right {β : Type*} (c : G) (f : G → PMF β) :
    (PMF.uniformOfFintype G).bind (fun x => f (x + c)) = (PMF.uniformOfFintype G).bind f :=
  (PMF.bind_map _ (· + c) f).symm.trans (congrArg (·.bind f) (uniformOfFintype_map_add_right c))

/-- Masking a uniform draw on the left does not change an experiment that consumes it. -/
theorem uniformOfFintype_bind_add_left {β : Type*} (c : G) (f : G → PMF β) :
    (PMF.uniformOfFintype G).bind (fun x => f (c + x)) = (PMF.uniformOfFintype G).bind f :=
  (PMF.bind_map _ (c + ·) f).symm.trans (congrArg (·.bind f) (uniformOfFintype_map_add_left c))

/-- A continuation that sees both a uniformly shifted value and its offset can instead sample the
shifted value uniformly and recover the offset. -/
theorem uniformOfFintype_bind_add_offset {β : Type*} (value : G) (f : G → G → PMF β) :
    ((PMF.uniformOfFintype G).bind fun offset => f (value + offset) offset) =
      (PMF.uniformOfFintype G).bind fun t => f t (-value + t) := by
  simpa [neg_add_cancel_left] using uniformOfFintype_bind_add_left value fun t => f t (-value + t)

end Mask

/-- A uniform function read through an injection is uniform. -/
theorem uniformOfFintype_map_comp {S Q R : Type*} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] [Fintype R] [Nonempty R] [AddCommGroup R] {g : S → Q}
    (hg : Function.Injective g) :
    (PMF.uniformOfFintype (Q → R)).map (fun f => f ∘ g) = PMF.uniformOfFintype (S → R) :=
  uniformOfFintype_map_of_shift fun c =>
    ⟨Equiv.addRight (Function.extend g c 0), fun _ => funext fun _ => by simp [hg.extend_apply]⟩

/-- A finite sum is uniform if any one summand is fresh uniform, regardless of the others. -/
theorem uniformOfFintype_map_sum_update {ι G : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G] (values : ι → G) (i : ι) :
    (PMF.uniformOfFintype G).map (fun value => ∑ j, Function.update values i value j) =
      PMF.uniformOfFintype G := by
  simpa only [Finset.sum_update_of_mem (Finset.mem_univ i)] using uniformOfFintype_map_add_right _

/-- A surjective additive homomorphism of finite groups sends uniform inputs to uniform outputs. -/
theorem uniformOfFintype_map_addHom {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) :
    (PMF.uniformOfFintype G).map f = PMF.uniformOfFintype H :=
  uniformOfFintype_map_of_shift fun c =>
    (hf c).elim fun g hg => ⟨Equiv.addRight g, fun a => hg ▸ f.map_add a g⟩

/-- **Uniformity from multiplicative shifts**: if every right translate `f * c` of a function
`f : ι → G` into a finite group is `f ∘ e` for a permutation `e` of `ι`, then `f` sends uniform
inputs to uniform outputs. -/
theorem uniformOfFintype_map_of_mul_shift {ι G : Type*}
    [Fintype ι] [Nonempty ι] [Group G] [Fintype G] {f : ι → G}
    (hf : ∀ c : G, ∃ e : Equiv.Perm ι, ∀ i, f (e i) = f i * c) :
    (PMF.uniformOfFintype ι).map f = PMF.uniformOfFintype G := by
  simpa [PMF.map_comp, uniformOfFintype_map_equiv, Function.comp_def] using congrArg
    (PMF.map Additive.toMul) (uniformOfFintype_map_of_shift (f := Additive.ofMul ∘ f) (hf ·.toMul))

/-- A surjective homomorphism of finite groups sends uniform inputs to uniform outputs. -/
theorem uniformOfFintype_map_monoidHom {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) :
    (PMF.uniformOfFintype G).map f = PMF.uniformOfFintype H :=
  uniformOfFintype_map_of_mul_shift fun c =>
    (hf c).elim fun g hg => ⟨Equiv.mulRight g, fun a => hg ▸ f.map_mul a g⟩

private theorem sumPair_surjective_of_mem_notMem {ι G : Type*}
    [AddCommGroup G] (s t : Finset ι) {i : ι}
    (hi : i ∈ s) (hit : i ∉ t) (ht : t.Nonempty) :
    Function.Surjective (fun masks : ι → G => (∑ j ∈ s, masks j, ∑ j ∈ t, masks j)) := by
  classical
  exact fun ⟨a, b⟩ => ht.elim fun j hj => ⟨Pi.single i (a - if j ∈ s then b else 0) + Pi.single j b,
    by ext <;> simp [Finset.sum_add_distrib, Finset.sum_pi_single', hi, hit, hj]⟩

private theorem sumPair_surjective {ι G : Type*}
    [AddCommGroup G] (s t : Finset ι)
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ≠ t) :
    Function.Surjective (fun masks : ι → G => (∑ j ∈ s, masks j, ∑ j ∈ t, masks j)) := by
  by_cases hsub : s ⊆ t
  · obtain ⟨i, hit, his⟩ := Finset.not_subset.mp fun h => hst (Finset.Subset.antisymm hsub h)
    exact fun ⟨a, b⟩ => (sumPair_surjective_of_mem_notMem t s hit his hs (b, a)).imp fun _ =>
      congrArg Prod.swap
  · obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hsub
    exact sumPair_surjective_of_mem_notMem s t his hit ht

/-- A nonempty subset sum of independent uniform group elements is uniform. -/
theorem uniformOfFintype_map_sum {ι G : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G]
    (s : Finset ι) (hs : s.Nonempty) :
    (PMF.uniformOfFintype (ι → G)).map (fun masks => ∑ i ∈ s, masks i) =
      PMF.uniformOfFintype G :=
  hs.elim fun i hi => uniformOfFintype_map_of_shift fun c =>
    ⟨Equiv.addRight (Pi.single i c), fun _ => by simp [Finset.sum_add_distrib, hi]⟩

/-- Distinct nonempty subset sums have the joint distribution of two independent uniform samples. -/
theorem uniformOfFintype_map_sum_pair {ι G : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype G] [AddCommGroup G]
    (s t : Finset ι) (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ≠ t) :
    (PMF.uniformOfFintype (ι → G)).map
        (fun masks => (∑ i ∈ s, masks i, ∑ i ∈ t, masks i)) =
      PMF.uniformOfFintype (G × G) :=
  uniformOfFintype_map_of_shift fun c => (sumPair_surjective s t hs ht hst c).elim fun δ hδ =>
    ⟨Equiv.addRight δ, fun _ => by simp [Finset.sum_add_distrib, ← hδ]⟩

end PMF

end Cslib.Probability
