/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bucket Decomposition, Swap Bijections, Greedy Block-Fixing, and Hilbert-Space Helpers

Provides the combinatorial and analytic infrastructure behind the exponential forward-only `QCMA`
lower bound for in-place permutation subset-preimage verification
[Fefferman and Kimmel][FeffermanKimmel2018]:

* **Bucket decomposition**: partitions `{0, 1}^n` (`n ≥ 6`) into `(halfBit, slot, bucket)` via
  `bucketEquiv`, defines the bucketed permutation family `specPermFinset`, and verifies that
  all-`false` specifications form YES ensembles (`IsSharedYesPreimage`) while specifications with
  at most `2 ^ (n - n / 2) / 4` `false` buckets form NO ensembles (`IsNoPreimagePerm`).
* **Bucket swap involution**: `bucketSwap` pairs each pivot `(true, c v, v)` with a target
  `((f v).1, (f v).2, v)` on `v ∈ U`, inducing the exact bijection `specPermEquiv` between
  `specPermFinset (pivSpec J g c)` and `specPermFinset (modSpec J g f)`.
* **Greedy block-fixing lemma**: `exists_fixing_low_marginal` extracts a `IsLowMarginalFixing`
  subfamily fixing at most `m` coordinates so every remaining coordinate has marginal density
  strictly below `2 / |A|`.
* **Hilbert-space variance helpers**: Cauchy–Schwarz and midpoint variance identities relating
  acceptance-probability gaps to the quadratic potential `4 - ‖u + w‖²`.

## Main definitions

* `Cslib.Quantum.Bucket`, `Cslib.Quantum.Slot`, `Cslib.Quantum.BucketMap`: bucket/slot coordinate
  abbreviations.
* `Cslib.Quantum.bucketEquiv`, `Cslib.Quantum.bucketElem`, `Cslib.Quantum.targetOf`,
  `Cslib.Quantum.specPermFinset`: bucket decomposition and bucket-specified permutation ensembles.
* `Cslib.Quantum.bucketSwap`, `Cslib.Quantum.yesSwap`, `Cslib.Quantum.noSwap`,
  `Cslib.Quantum.pivSpec`, `Cslib.Quantum.modSpec`, `Cslib.Quantum.specPermEquiv`: bucket swap
  involutions and ensemble bijections.
* `Cslib.Quantum.IsLowMarginalFixing`: named `Prop` structure for a low-marginal fixed-block
  subfamily.
* `Cslib.Quantum.avgVec`, `Cslib.Quantum.midVec`: finite-ensemble average and midpoint states.

## Main results

* `Cslib.Quantum.specPermFinset_isYes`, `Cslib.Quantum.specPermFinset_isNo`: YES/NO classification
  of bucketed permutation finsets.
* `Cslib.Quantum.card_specPermFinset_piv_eq_mod`, `Cslib.Quantum.sum_bucketMap_eval`,
  `Cslib.Quantum.sum_four_regions`: cardinality invariance and region-splitting identities.
* `Cslib.Quantum.exists_fixing_low_marginal`: greedy block-fixing lemma.
* `Cslib.Quantum.avg_sq_dist_eq_one_sub_norm_sq`, `Cslib.Quantum.abs_measureProb_sub_le`:
  Hilbert-space midpoint variance and measurement-probability perturbation bounds.

## Implementation notes

Naming `Bucket`, `Slot`, `BucketMap`, `avgVec`, and `midVec` eliminates repeated function-type
expansion and inline `let`-bindings in theorem statements, while pattern matching on
`(b, a, v)` avoids positional `.2.1`/`.2.2` product projections.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Bucket decomposition and `specPermFinset` -/

/-- Trailing `n - n / 2` bits indexing the `2 ^ (n - n / 2)` target buckets. -/
abbrev Bucket (n : ℕ) := Fin (n - n / 2) → Bool

/-- Middle `n / 2 - 1` bits indexing the `L = 2 ^ (n / 2 - 1)` slots within each bucket. -/
abbrev Slot (n : ℕ) := Fin (n / 2 - 1) → Bool

/-- Assignment of a slot in `Slot n` to every bucket in `Bucket n`. -/
abbrev BucketMap (n : ℕ) := Bucket n → Slot n

section BucketDecomp

variable {n : ℕ}

/-- Explicit bijection splitting `Fin n → Bool` (`6 ≤ n`) into
`(halfBit, slot, bucket) : Bool × Slot n × Bucket n`. -/
@[expose] def bucketEquiv (hn : 6 ≤ n) :
    (Fin n → Bool) ≃ Bool × Slot n × Bucket n where
  toFun x :=
    (x ⟨0, by omega⟩,
     fun j => x ⟨j.val + 1, by omega⟩,
     fun v => x ⟨n / 2 + v.val, by omega⟩)
  invFun
    | (b, a, v), i =>
      if h0 : i.val = 0 then b
      else if h1 : i.val < n / 2 then a ⟨i.val - 1, by omega⟩
      else v ⟨i.val - n / 2, by omega⟩
  left_inv x := by
    funext i
    dsimp only
    split_ifs <;> exact congrArg x (Fin.ext (by
      dsimp only
      omega))
  right_inv := fun ⟨b, a, v⟩ => by
    refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · simp [show j.val + 1 < n / 2 by omega]
    · simp [show ¬n ≤ 1 by omega, show ¬n / 2 + j.val < n / 2 by omega]

/-- Bitstring in `Fin n → Bool` with half-bit `b`, slot `a`, and bucket `v`. -/
@[expose] def bucketElem (hn : 6 ≤ n) (b : Bool) (a : Slot n) (v : Bucket n) : Fin n → Bool :=
  (bucketEquiv hn).symm (b, a, v)

/-- Canonical element of `targetPrefix n` indexed by bucket `v`. -/
@[expose] def targetOf (hn : 6 ≤ n) (v : Bucket n) : Fin n → Bool :=
  bucketElem hn false (fun _ => false) v

private theorem bucketElem_mem_halfZero (hn : 6 ≤ n) (b : Bool) (a : Slot n) (v : Bucket n) :
    bucketElem hn b a v ∈ halfZero n ↔ b = false := by
  simp only [halfZero, mem_filter, mem_univ, true_and]
  have h0 : bucketElem hn b a v ⟨0, by omega⟩ = b := by
    simp [bucketElem, bucketEquiv]
  exact ⟨fun h => h0 ▸ h (by omega), fun h _ => h0.trans h⟩

private theorem targetOf_mem_targetPrefix (hn : 6 ≤ n) (v : Bucket n) :
    targetOf hn v ∈ targetPrefix n := by
  rw [targetPrefix, mem_filter]
  refine ⟨mem_univ _, fun i hi => ?_⟩
  simp only [targetOf, bucketElem, bucketEquiv, Equiv.coe_fn_symm_mk]
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]
  · rw [dite_eq_right h0, dite_eq_left hi]

private theorem bucketElem_injective (hn : 6 ≤ n) (spec : Bucket n → Bool × Slot n) :
    Function.Injective (fun v => bucketElem hn (spec v).1 (spec v).2 v) := fun v₁ v₂ h => by
  have h' := congrArg (bucketEquiv hn) h
  simp only [bucketElem, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
  exact h'.2.2

/-- All permutations `σ` mapping `bucketElem hn (spec v).1 (spec v).2 v` to `targetOf hn v`
for every bucket `v : Bucket n`. -/
@[expose] def specPermFinset (hn : 6 ≤ n) (spec : Bucket n → Bool × Slot n) :
    Finset (Equiv.Perm (Fin n → Bool)) :=
  univ.filter fun σ => ∀ v, σ (bucketElem hn (spec v).1 (spec v).2 v) = targetOf hn v

theorem specPermFinset_nonempty (hn : 6 ≤ n) (spec : Bucket n → Bool × Slot n) :
    (specPermFinset hn spec).Nonempty := by
  let f : Bool × Slot n × Bucket n → Bool × Slot n × Bucket n :=
    fun ⟨b, a, v⟩ => (b ^^ (spec v).1, fun j => a j ^^ (spec v).2 j, v)
  have hinv : Function.Involutive f := fun ⟨b, a, v⟩ =>
    Prod.ext (by simp [f]) (Prod.ext (funext fun j => by simp [f]) rfl)
  refine ⟨((bucketEquiv hn).trans (hinv.toPerm f)).trans (bucketEquiv hn).symm,
    mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩⟩
  simp only [Equiv.trans_apply, bucketElem, targetOf, Equiv.apply_symm_apply,
    Function.Involutive.coe_toPerm, f]
  exact congrArg (bucketEquiv hn).symm
    (Prod.ext (by simp) (Prod.ext (funext fun j => by simp) rfl))

private theorem preimageSet_of_mem_specPermFinset (hn : 6 ≤ n)
    {spec : Bucket n → Bool × Slot n} {σ : Equiv.Perm (Fin n → Bool)}
    (hσ : σ ∈ specPermFinset hn spec) :
    preimageSet σ = univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v) := by
  have hspec := (mem_filter.mp hσ).2
  have hsub : univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v) ⊆ preimageSet σ := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    rw [mem_preimageSet, hspec v]
    exact targetOf_mem_targetPrefix hn v
  symm
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injective _ (bucketElem_injective hn spec), card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, card_preimageSet]

/-- Every specification with `(spec v).1 = false` for all `v` defines a YES distributional
permutation finset whose permutations share the exact same preimage subset `T ⊆ halfZero n`. -/
theorem specPermFinset_isYes (hn : 6 ≤ n)
    {spec : Bucket n → Bool × Slot n} (hspec : ∀ v, (spec v).1 = false) :
    ∃ T : Finset (Fin n → Bool), IsSharedYesPreimage T (specPermFinset hn spec) := by
  let T := univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v)
  refine ⟨T, ?_, ?_, fun σ hσ => preimageSet_of_mem_specPermFinset hn hσ⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact (bucketElem_mem_halfZero hn _ _ _).mpr (hspec v)
  · rw [card_image_of_injective _ (bucketElem_injective hn spec), card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]

/-- Every specification with at most `2 ^ (n - n / 2) / 4` buckets in `halfZero n` defines a NO
distributional permutation finset. -/
theorem specPermFinset_isNo (hn : 6 ≤ n)
    {spec : Bucket n → Bool × Slot n}
    (hspec : 4 * (univ.filter fun v => (spec v).1 = false).card ≤ 2 ^ (n - n / 2)) :
    ∀ σ ∈ specPermFinset hn spec, IsNoPreimagePerm σ := by
  intro σ hσ
  unfold IsNoPreimagePerm
  rw [preimageSet_of_mem_specPermFinset hn hσ]
  have hinter :
      univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v) ∩ halfZero n =
        (univ.filter fun v => (spec v).1 = false).image
          (fun v => bucketElem hn (spec v).1 (spec v).2 v) := by
    ext x
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨v, rfl⟩, hx0⟩
      exact ⟨v, (bucketElem_mem_halfZero hn _ _ _).mp hx0, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, (bucketElem_mem_halfZero hn _ _ _).mpr hv⟩
  rw [hinter, card_image_of_injective _ (bucketElem_injective hn spec), card_targetPrefix]
  exact hspec

/-! ### Bucket swap involution and `specPermFinset` bijection -/

private def bucketSwapFun (U : Finset (Bucket n)) (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) :
    Bool × Slot n × Bucket n → Bool × Slot n × Bucket n
  | (b, a, v) =>
    if v ∈ U then
      if b = true ∧ a = c v then ((f v).1, (f v).2, v)
      else if b = (f v).1 ∧ a = (f v).2 then (true, c v, v)
      else (b, a, v)
    else (b, a, v)

private theorem bucketSwapFun_involutive (U : Finset (Bucket n)) (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) :
    Function.Involutive (bucketSwapFun U c f) := by
  rintro ⟨b, a, v⟩
  by_cases hv : v ∈ U
  · by_cases h1 : b = true ∧ a = c v
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [bucketSwapFun, hv, ↓reduceIte, and_self]
      by_cases h2 : (f v).1 = true ∧ (f v).2 = c v
      · simp only [h2, and_self, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
    · by_cases h2 : b = (f v).1 ∧ a = (f v).2
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [bucketSwapFun, hv, ↓reduceIte, h1, and_self]
      · simp only [bucketSwapFun, hv, ↓reduceIte, h1, h2]
  · simp only [bucketSwapFun, hv, ↓reduceIte]

/-- Involution swapping `(true, c v, v)` with `((f v).1, (f v).2, v)` for every `v ∈ U`. -/
def bucketSwap (hn : 6 ≤ n) (U : Finset (Bucket n)) (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) :
    Equiv.Perm (Fin n → Bool) :=
  ((bucketEquiv hn).trans ((bucketSwapFun_involutive U c f).toPerm _)).trans (bucketEquiv hn).symm

/-- YES-side bucket swap mapping each pivot `(true, c v, v)` (`v ∈ Jᶜ`) into `halfZero n`
at `(false, h v, v)`. -/
@[expose] def yesSwap (hn : 6 ≤ n) (J : Finset (Bucket n)) (c h : BucketMap n) :
    Equiv.Perm (Fin n → Bool) :=
  bucketSwap hn Jᶜ c (fun v => (false, h v))

/-- NO-side bucket swap mapping each pivot `(true, c v, v)` (`v ∈ Jᶜ`) within the second half
to `(true, b v, v)`. -/
@[expose] def noSwap (hn : 6 ≤ n) (J : Finset (Bucket n)) (c b : BucketMap n) :
    Equiv.Perm (Fin n → Bool) :=
  bucketSwap hn Jᶜ c (fun v => (true, b v))

theorem bucketSwap_symm (hn : 6 ≤ n) (U : Finset (Bucket n)) (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) :
    (bucketSwap hn U c f).symm = bucketSwap hn U c f := by
  ext x
  simp only [bucketSwap, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
    Function.Involutive.toPerm_symm]

private theorem bucketSwap_mul_self (hn : 6 ≤ n) (U : Finset (Bucket n)) (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) :
    bucketSwap hn U c f * bucketSwap hn U c f = 1 := by
  conv_lhs => rw [← bucketSwap_symm hn U c f]
  exact inv_mul_cancel _

theorem bucketSwap_apply_not_mem (hn : 6 ≤ n) {U : Finset (Bucket n)} (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) {v : Bucket n} (hv : v ∉ U) (b : Bool) (a : Slot n) :
    bucketSwap hn U c f (bucketElem hn b a v) = bucketElem hn b a v := by
  simp [bucketSwap, bucketElem, bucketSwapFun, hv]

private theorem bucketSwap_apply_piv (hn : 6 ≤ n) {U : Finset (Bucket n)} (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) {v : Bucket n} (hv : v ∈ U) :
    bucketSwap hn U c f (bucketElem hn true (c v) v) = bucketElem hn (f v).1 (f v).2 v := by
  simp [bucketSwap, bucketElem, bucketSwapFun, hv]

private theorem bucketSwap_apply_target (hn : 6 ≤ n) {U : Finset (Bucket n)} (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) {v : Bucket n} (hv : v ∈ U) :
    bucketSwap hn U c f (bucketElem hn (f v).1 (f v).2 v) = bucketElem hn true (c v) v := by
  rw [← bucketSwap_apply_piv hn c f hv, ← Equiv.Perm.mul_apply, bucketSwap_mul_self,
    Equiv.Perm.one_apply]

theorem bucketSwap_apply_ne_piv (hn : 6 ≤ n) {U : Finset (Bucket n)} (c : BucketMap n)
    (f : Bucket n → Bool × Slot n) {v : Bucket n} (hv : v ∈ U) {b : Bool} {a : Slot n}
    (hne : b ≠ true ∨ a ≠ c v) :
    bucketSwap hn U c f (bucketElem hn b a v) =
      if (f v).1 = b ∧ a = (f v).2 then bucketElem hn true (c v) v
      else bucketElem hn b a v := by
  have hnot_piv : ¬(b = true ∧ a = c v) := by tauto
  simp only [bucketSwap, Equiv.trans_apply, bucketElem, Equiv.apply_symm_apply,
    Function.Involutive.coe_toPerm, bucketSwapFun, hv, ↓reduceIte, hnot_piv,
    eq_comm (a := b) (b := (f v).1)]
  split_ifs <;> rfl

/-- Pivot specification fixing `(false, g v)` on `v ∈ J` and placing pivots `(true, c v)` on
`v ∉ J`. -/
@[expose] def pivSpec (J : Finset (Bucket n)) (g c : BucketMap n) : Bucket n → Bool × Slot n :=
  fun v => if v ∈ J then (false, g v) else (true, c v)

/-- Modified specification fixing `(false, g v)` on `v ∈ J` and using `f v` on `v ∉ J`. -/
@[expose] def modSpec (J : Finset (Bucket n)) (g : BucketMap n) (f : Bucket n → Bool × Slot n) :
    Bucket n → Bool × Slot n :=
  fun v => if v ∈ J then (false, g v) else f v

private theorem mul_bucketSwap_mem_specPermFinset (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g c : BucketMap n) (f : Bucket n → Bool × Slot n) (π : Equiv.Perm (Fin n → Bool)) :
    π * bucketSwap hn Jᶜ c f ∈ specPermFinset hn (modSpec J g f) ↔
      π ∈ specPermFinset hn (pivSpec J g c) := by
  simp only [specPermFinset, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply]
  refine forall_congr' fun v => ?_
  by_cases hv : v ∈ J
  · have hv' : v ∉ Jᶜ := by simp [hv]
    simp only [modSpec, pivSpec, hv, ↓reduceIte, bucketSwap_apply_not_mem hn c f hv']
  · have hv' : v ∈ Jᶜ := by simp [hv]
    simp only [modSpec, pivSpec, hv, ↓reduceIte, bucketSwap_apply_target hn c f hv']

/-- Bijection between `specPermFinset (pivSpec J g c)` and `specPermFinset (modSpec J g f)` via
right multiplication by `bucketSwap hn Jᶜ c f`. -/
@[expose] def specPermEquiv (hn : 6 ≤ n) (J : Finset (Bucket n)) (g c : BucketMap n)
    (f : Bucket n → Bool × Slot n) :
    {π // π ∈ specPermFinset hn (pivSpec J g c)} ≃
      {σ // σ ∈ specPermFinset hn (modSpec J g f)} where
  toFun π := ⟨π.val * bucketSwap hn Jᶜ c f,
    by exact (mul_bucketSwap_mem_specPermFinset hn J g c f π.val).mpr π.property⟩
  invFun σ := ⟨σ.val * bucketSwap hn Jᶜ c f, by
    have h := (mul_bucketSwap_mem_specPermFinset hn J g c f (σ.val * bucketSwap hn Jᶜ c f)).mp
    rw [mul_assoc, bucketSwap_mul_self, mul_one] at h
    exact h σ.property⟩
  left_inv π := Subtype.ext (by simp [mul_assoc, bucketSwap_mul_self])
  right_inv σ := Subtype.ext (by simp [mul_assoc, bucketSwap_mul_self])

theorem card_specPermFinset_piv_eq_mod (hn : 6 ≤ n) (J : Finset (Bucket n)) (g c : BucketMap n)
    (f : Bucket n → Bool × Slot n) :
    (specPermFinset hn (pivSpec J g c)).card = (specPermFinset hn (modSpec J g f)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (specPermEquiv hn J g c f)

theorem card_filter_bucketMap_eval (v : Bucket n) (a : Slot n) :
    2 ^ (n / 2 - 1) * (univ.filter fun b : BucketMap n => b v = a).card =
      Fintype.card (BucketMap n) := by
  have heq (a' : Slot n) :
      (univ.filter fun b : BucketMap n => b v = a').card =
        (univ.filter fun b : BucketMap n => b v = a).card :=
    Finset.card_bij (fun b _ => Function.update b v a) (fun _ _ => by simp)
      (fun b₁ hb₁ b₂ hb₂ h => funext fun u => by
        by_cases huv : u = v
        · subst huv
          exact (mem_filter.mp hb₁).2.trans (mem_filter.mp hb₂).2.symm
        · simpa only [Function.update_of_ne huv] using congrFun h u)
      (fun b hb => ⟨Function.update b v a', by simp, funext fun u => by
        by_cases huv : u = v <;> simp [huv, (mem_filter.mp hb).2]⟩)
  have hsum := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (BucketMap n)))
    (t := (univ : Finset (Slot n))) (g := fun b => b v) (fun _ _ => mem_univ _) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, card_univ, heq] at hsum
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hsum

theorem sum_bucketMap_eval (v : Bucket n) (φ : Slot n → ℝ) :
    (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ c : BucketMap n, φ (c v) =
      ((2 : ℝ) ^ (n / 2 - 1))⁻¹ * ∑ a : Slot n, φ a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Slot n)))
    (g := fun c : BucketMap n => c v) (fun _ _ => mem_univ _) (fun c => φ (c v)),
    Finset.mul_sum, Finset.mul_sum]
  have hL : (0 : ℝ) < (2 : ℝ) ^ (n / 2 - 1) := by positivity
  have hBM : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (fun c hc => congrArg φ (mem_filter.mp hc).2), Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ hBM.ne', eq_mul_inv_iff_mul_eq₀ hL.ne', mul_comm]
  exact_mod_cast card_filter_bucketMap_eval v a

/-- Partition a sum over `Fin n → Bool` into four disjoint regions relative to a fixed bucket set
`J` and pivot map `c`: (1) fixed buckets `J`, (2) pivots `(true, c v, v)` for `v ∈ Jᶜ`,
(3) `halfZero` slots `(false, a, v)` for `v ∈ Jᶜ`, and (4) non-pivot second-half slots
`(true, a, v)` (`a ≠ c v`) for `v ∈ Jᶜ`. -/
theorem sum_four_regions (hn : 6 ≤ n) (J : Finset (Bucket n))
    (c : BucketMap n) (f : (Fin n → Bool) → ℝ) :
    ∑ z : Fin n → Bool, f z =
      (∑ v ∈ J, (∑ a : Slot n, f (bucketElem hn false a v) +
          ∑ a : Slot n, f (bucketElem hn true a v))) +
        (∑ v ∈ Jᶜ, f (bucketElem hn true (c v) v)) +
        (∑ v ∈ Jᶜ, ∑ a : Slot n, f (bucketElem hn false a v)) +
        (∑ v ∈ Jᶜ, ∑ a ∈ univ.filter (· ≠ c v), f (bucketElem hn true a v)) := by
  rw [← Fintype.sum_equiv (bucketEquiv hn).symm _ f (fun _ => rfl), Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fintype.sum_prod_type_right]
  change (∑ v : Bucket n, ∑ a : Slot n, f (bucketElem hn true a v)) +
      (∑ v : Bucket n, ∑ a : Slot n, f (bucketElem hn false a v)) = _
  rw [← Finset.sum_add_sum_compl J (fun v => ∑ a : Slot n, f (bucketElem hn true a v)),
    ← Finset.sum_add_sum_compl J (fun v => ∑ a : Slot n, f (bucketElem hn false a v)),
    Finset.sum_add_distrib]
  have hsplit (v : Bucket n) :
      ∑ a : Slot n, f (bucketElem hn true a v) =
        f (bucketElem hn true (c v) v) +
          ∑ a ∈ univ.filter (· ≠ c v), f (bucketElem hn true a v) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (c v)), Finset.filter_ne']
  rw [show ∑ v ∈ Jᶜ, ∑ a : Slot n, f (bucketElem hn true a v) =
        ∑ v ∈ Jᶜ, (f (bucketElem hn true (c v) v) +
          ∑ a ∈ univ.filter (· ≠ c v), f (bucketElem hn true a v)) from
      Finset.sum_congr rfl (fun v _ => hsplit v),
    Finset.sum_add_distrib]
  ring

end BucketDecomp

/-! ### Greedy block-fixing lemma -/

/-- A nonempty subfamily `F ⊆ F₀` whose functions agree with `g` on a fixed block `J` of size at
most `m`, while every unfixed coordinate `v ∉ J` has marginal density strictly below `2 / |A|`. -/
structure IsLowMarginalFixing {V A : Type*} [Fintype A] [DecidableEq A]
    (m : ℕ) (F₀ : Finset (V → A)) (J : Finset V) (g : V → A) (F : Finset (V → A)) : Prop where
  /-- The surviving subfamily is contained in `F₀`. -/
  subset : F ⊆ F₀
  /-- The surviving subfamily is nonempty. -/
  nonempty : F.Nonempty
  /-- At most `m` coordinates are fixed. -/
  card_le : J.card ≤ m
  /-- Every function in `F` agrees with `g` on every fixed coordinate `v ∈ J`. -/
  agrees_on : ∀ h ∈ F, ∀ v ∈ J, h v = g v
  /-- Every unfixed coordinate `v ∉ J` has marginal probability strictly below `2 / |A|`. -/
  low_marginal : ∀ v ∉ J, ∀ a : A,
    Fintype.card A * (F.filter fun h => h v = a).card < 2 * F.card

/-- **Greedy block-fixing lemma**: any `2 ^ (-m)`-dense family `F₀ ⊆ (V → A)` admits a fixed
block `J` of size at most `m` and a nonempty subfamily `F ⊆ F₀` agreeing on `J` whose remaining
coordinate marginals are all strictly below `2 / |A|`. -/
theorem exists_fixing_low_marginal {V A : Type*} [Fintype V]
    [Fintype A] [DecidableEq A] (hA : 1 ≤ Fintype.card A) (m : ℕ) (F₀ : Finset (V → A))
    (hF₀ : Fintype.card A ^ Fintype.card V ≤ 2 ^ m * F₀.card) :
    ∃ (J : Finset V) (g : V → A) (F : Finset (V → A)), IsLowMarginalFixing m F₀ J g F := by
  classical
  -- Induct on the number `r = |V \ J|` of remaining unfixed coordinates while maintaining the
  -- density invariant `2 ^ |J| * |A| ^ (|V| - |J|) ≤ 2 ^ m * |F|`.
  have hstep : ∀ (r : ℕ) (J : Finset V) (g : V → A) (F : Finset (V → A)),
      (univ \ J).card = r →
      F ⊆ F₀ →
      (∀ h ∈ F, ∀ v ∈ J, h v = g v) →
      2 ^ J.card * Fintype.card A ^ (Fintype.card V - J.card) ≤ 2 ^ m * F.card →
      ∃ (J' : Finset V) (g' : V → A) (F' : Finset (V → A)),
        IsLowMarginalFixing m F₀ J' g' F' := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro J g F hr hsub hfix hdens
      -- Bound `|F| ≤ |A| ^ (|V| - |J|)` to deduce `F.Nonempty` and `|J| ≤ m`.
      have hcard_le : F.card ≤ Fintype.card A ^ (Fintype.card V - J.card) := by
        have hinj : Set.InjOn (fun (h : V → A) (v : {v : V // v ∉ J}) => h v.val) F := by
          intro h₁ hh₁ h₂ hh₂ heq
          funext v
          by_cases hv : v ∈ J
          · exact (hfix h₁ hh₁ v hv).trans (hfix h₂ hh₂ v hv).symm
          · exact congrFun heq ⟨v, hv⟩
        have himg := card_image_of_injOn hinj
        have hle := card_le_univ (F.image fun (h : V → A) (v : {v : V // v ∉ J}) => h v.val)
        rw [himg, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe] at hle
        exact hle
      have hpos_pow : 0 < Fintype.card A ^ (Fintype.card V - J.card) := pow_pos (by omega) _
      have hFne : F.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hdens
        exact Nat.not_lt_zero _ (lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) hpos_pow) hdens))
      have hJle : J.card ≤ m :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp
          (Nat.le_of_mul_le_mul_right (hdens.trans (Nat.mul_le_mul_left _ hcard_le)) hpos_pow)
      by_cases hlow : ∀ v ∉ J, ∀ a : A,
          Fintype.card A * (F.filter fun h => h v = a).card < 2 * F.card
      · exact ⟨J, g, F, ⟨hsub, hFne, hJle, hfix, hlow⟩⟩
      · -- Greedily fix a heavy coordinate `v ∉ J` whose conditioning at least doubles density.
        push Not at hlow
        obtain ⟨v, hvJ, a, hheavy⟩ := hlow
        let J' := insert v J
        let g' := Function.update g v a
        let F' := F.filter fun h => h v = a
        have hJ'_card : J'.card = J.card + 1 := card_insert_of_notMem hvJ
        have hJ_lt : J.card < Fintype.card V := by finset_card
        have hr' : (univ \ J').card < r := by
          dsimp only [J']
          finset_card
        have hdens' : 2 ^ J'.card * Fintype.card A ^ (Fintype.card V - J'.card) ≤
            2 ^ m * F'.card := by
          have hpow : Fintype.card A ^ (Fintype.card V - J.card) =
              Fintype.card A ^ (Fintype.card V - J'.card) * Fintype.card A := by
            rw [← pow_succ, show Fintype.card V - J'.card + 1 = Fintype.card V - J.card by omega]
          refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < Fintype.card A)
          calc 2 ^ J'.card * Fintype.card A ^ (Fintype.card V - J'.card) * Fintype.card A
              = 2 * (2 ^ J.card * Fintype.card A ^ (Fintype.card V - J.card)) := by
                  rw [hpow, hJ'_card, pow_succ]
                  ring
            _ ≤ 2 ^ m * (Fintype.card A * F'.card) := by
                  calc 2 * (2 ^ J.card * Fintype.card A ^ (Fintype.card V - J.card))
                      ≤ 2 * (2 ^ m * F.card) := Nat.mul_le_mul_left 2 hdens
                    _ = 2 ^ m * (2 * F.card) := by ring
                    _ ≤ 2 ^ m * (Fintype.card A * F'.card) := Nat.mul_le_mul_left _ hheavy
            _ = 2 ^ m * F'.card * Fintype.card A := by ring
        refine ih (univ \ J').card hr' J' g' F' rfl ((filter_subset _ F).trans hsub) ?_ hdens'
        intro h hh u hu
        obtain ⟨hhF, hhv⟩ := mem_filter.mp hh
        rcases mem_insert.mp hu with rfl | huJ
        · simp [g', hhv]
        · dsimp only [g']
          rw [Function.update_of_ne (fun (heq : u = v) => hvJ (heq ▸ huJ))]
          exact hfix h hhF u huJ
  obtain ⟨a₀⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact hstep (univ \ ∅).card ∅ (fun _ => a₀) F₀ rfl (Subset.refl F₀)
    (fun _ _ _ h => absurd h (notMem_empty _)) (by simpa using hF₀)

/-! ### Hilbert-space quadratic potential helpers -/

/-- Uniform average `|s|⁻¹ ∑_{a ∈ s} f a` of a finite family of complex vectors. -/
@[expose] noncomputable def avgVec {E : Type*} [AddCommMonoid E] [Module ℂ E] {α : Type*}
    (s : Finset α) (f : α → E) : E :=
  ((s.card : ℝ)⁻¹ : ℂ) • ∑ a ∈ s, f a

/-- Midpoint `((2 : ℝ)⁻¹ : ℂ) • (avgVec F f + avgVec G g)` between two finite ensemble averages. -/
@[expose] noncomputable def midVec {E : Type*} [AddCommMonoid E] [Module ℂ E] {α β : Type*}
    (F : Finset α) (G : Finset β) (f : α → E) (g : β → E) : E :=
  ((2 : ℝ)⁻¹ : ℂ) • (avgVec F f + avgVec G g)

theorem norm_sq_sub_norm_add_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v d : E) :
    ‖v‖ ^ 2 - ‖v + d‖ ^ 2 ≤ 2 * ‖v‖ * ‖d‖ := by
  have h := norm_add_sq (𝕜 := ℂ) v d
  have hre := (abs_le.mp ((RCLike.abs_re_le_norm (inner ℂ v d)).trans (norm_inner_le_norm v d))).1
  nlinarith [sq_nonneg ‖d‖]

theorem norm_sq_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → E) :
    ‖avgVec s f‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [avgVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpos.le, mul_pow]
  calc ((s.card : ℝ)⁻¹) ^ 2 * ‖∑ a ∈ s, f a‖ ^ 2
      ≤ ((s.card : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans sq_sum_le_card_mul_sum_sq)
          (sq_nonneg _)
    _ = (s.card : ℝ)⁻¹ * ∑ a ∈ s, ‖f a‖ ^ 2 := by field_simp [hpos.ne']

theorem norm_sq_avg_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → E) (hf : ∀ a ∈ s, ‖f a‖ = 1) :
    ‖avgVec s f‖ ^ 2 ≤ 1 := by
  refine (norm_sq_avg_le hs f).trans_eq ?_
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [Finset.sum_congr rfl fun a ha => by rw [hf a ha, one_pow], Finset.sum_const, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hpos.ne']

theorem real_avg_sq_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    ((s.card : ℝ)⁻¹ * ∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a ^ 2 := by
  have hsp : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [mul_pow]
  calc ((s.card : ℝ)⁻¹) ^ 2 * (∑ a ∈ s, f a) ^ 2
      ≤ ((s.card : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * ∑ a ∈ s, f a ^ 2) :=
        mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
    _ = (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a ^ 2 := by field_simp [hsp.ne']

theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem abs_measureProb_sub_le {W : ℕ} {ψ m : Qubits W} (hψ : ‖ψ‖ = 1) (hm : ‖m‖ ≤ 1)
    (S : Finset (Fin W → Bool)) :
    |measureProb ψ S - measureProb m S| ≤ 2 * ‖ψ - m‖ := by
  let P : Qubits W → Qubits W := fun v => WithLp.toLp 2 fun y => if y ∈ S then v.ofLp y else 0
  have hP_sq (v : Qubits W) : ‖P v‖ ^ 2 = measureProb v S := by
    rw [EuclideanSpace.norm_sq_eq, measureProb, ← Finset.univ_inter S, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [P]
    split_ifs <;> simp
  have hP_le (v : Qubits W) : ‖P v‖ ≤ ‖v‖ := by
    have hsq : ‖P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [P]
      split_ifs <;> simp
    nlinarith [norm_nonneg (P v), norm_nonneg v]
  have hP_sub : P ψ - P m = P (ψ - m) := by
    ext y
    simp only [P, WithLp.ofLp_sub, Pi.sub_apply]
    split_ifs <;> simp
  rw [← hP_sq ψ, ← hP_sq m, show ‖P ψ‖ ^ 2 - ‖P m‖ ^ 2 = (‖P ψ‖ - ‖P m‖) * (‖P ψ‖ + ‖P m‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm (2 : ℝ)]
  exact mul_le_mul ((abs_norm_sub_norm_le (P ψ) (P m)).trans (hP_sub ▸ hP_le (ψ - m)))
    (by linarith [hP_le ψ, hP_le m]) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

private theorem avg_sq_dist_one_side {W : ℕ} {γ : Type*} {s : Finset γ} (hs : s.Nonempty)
    (h : γ → Qubits W) (hh : ∀ x ∈ s, ‖h x‖ = 1) (m : Qubits W) :
    (s.card : ℝ)⁻¹ * ∑ x ∈ s, ‖h x - m‖ ^ 2 =
      1 - 2 * RCLike.re (inner ℂ (avgVec s h) m) + ‖m‖ ^ 2 := by
  have hspos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hterm : ∀ x ∈ s, ‖h x - m‖ ^ 2 = 1 - 2 * RCLike.re (inner ℂ (h x) m) + ‖m‖ ^ 2 :=
    fun x hx => by simpa only [hh x hx, one_pow] using norm_sub_sq (𝕜 := ℂ) (h x) m
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, mul_add, mul_sub, inv_mul_cancel₀ hspos.ne',
    inv_mul_cancel_left₀ hspos.ne']
  have hinner : (s.card : ℝ)⁻¹ * (2 * ∑ x ∈ s, RCLike.re (inner ℂ (h x) m)) =
      2 * RCLike.re (inner ℂ (avgVec s h) m) := by
    rw [avgVec, inner_smul_left, sum_inner, ← Complex.ofReal_inv, Complex.conj_ofReal,
      RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.re_sum]
    change (s.card : ℝ)⁻¹ * (2 * ∑ x ∈ s, (inner ℂ (h x) m).re) =
      2 * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, (inner ℂ (h x) m).re)
    ring
  linarith

/-- Exact Hilbert-space midpoint variance identity connecting `midVec F G f g` to `4 - ‖u + w‖²`. -/
theorem avg_sq_dist_eq_one_sub_norm_sq {W : ℕ} {α β : Type*}
    {F : Finset α} {G : Finset β} (hF : F.Nonempty) (hG : G.Nonempty)
    (f : α → Qubits W) (g : β → Qubits W)
    (hf : ∀ a ∈ F, ‖f a‖ = 1) (hg : ∀ b ∈ G, ‖g b‖ = 1) :
    ‖midVec F G f g‖ ≤ 1 ∧
      (1 / 2 : ℝ) * (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖f a - midVec F G f g‖ ^ 2 +
        (1 / 2 : ℝ) * (G.card : ℝ)⁻¹ * ∑ b ∈ G, ‖g b - midVec F G f g‖ ^ 2 =
        1 - ‖midVec F G f g‖ ^ 2 ∧
      4 * (1 - ‖midVec F G f g‖ ^ 2) = 4 - ‖avgVec F f + avgVec G g‖ ^ 2 := by
  let u := avgVec F f
  let w := avgVec G g
  let m := midVec F G f g
  have hnorm : ‖m‖ = 2⁻¹ * ‖u + w‖ := by
    simp only [m, midVec, u, w, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hu : ‖u‖ ≤ 1 := by
    nlinarith [(norm_sq_avg_le_one hF f hf : ‖u‖ ^ 2 ≤ 1), norm_nonneg u]
  have hw : ‖w‖ ≤ 1 := by
    nlinarith [(norm_sq_avg_le_one hG g hg : ‖w‖ ^ 2 ≤ 1), norm_nonneg w]
  have hre_mm : RCLike.re (inner ℂ u m) + RCLike.re (inner ℂ w m) = 2 * ‖m‖ ^ 2 := by
    have huw : u + w = ((2 : ℝ) : ℂ) • m := by
      simp only [m, midVec, u, w, smul_smul]
      norm_num
    have h4 : RCLike.re (inner ℂ (u + w) m) = 2 * ‖m‖ ^ 2 := by
      rw [huw, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      simp [pow_two]
    rwa [inner_add_left, map_add] at h4
  refine ⟨by linarith [norm_add_le u w], ?_, by rw [hnorm]; ring⟩
  change (1 / 2 : ℝ) * (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖f a - m‖ ^ 2 +
      (1 / 2 : ℝ) * (G.card : ℝ)⁻¹ * ∑ b ∈ G, ‖g b - m‖ ^ 2 = 1 - ‖m‖ ^ 2
  rw [mul_assoc, avg_sq_dist_one_side hF f hf m, mul_assoc, avg_sq_dist_one_side hG g hg m]
  linarith

end Cslib.Quantum
