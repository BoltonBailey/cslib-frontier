/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Circuit.Boolean.Mod6.Internal
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Small
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith

/-!
# Degree bounds for weak representations of OR modulo six

[TardosBarrington1998], §3 shows that a polynomial of total degree at most 2 over `ZMod 6` that
weakly represents `OR` has at most 20 variables, and an ad hoc refinement in the same section
lowers this to 18. The bounds here are original. For quadratics they give 14, and they give
finite bounds for every degree. Steps toward the modulus-six case of the paper's §2 bound and
`Ω(log n)` degree bound follow in `CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixORDegree`;
the cited result stays open in
[#14022](https://github.com/cslib-community/cslib-frontier/issues/14022).

The restriction method uses the two
Chinese remainder components of a polynomial normalized to vanish at the origin.
At a nonempty zero of the ternary equations, taking a binary difference drops the
binary degree. Retain both the old ternary equations and their differences. Once the
binary degree is one, taking differences along its kernel lowers the degree of the
ternary indicator at a cost of at most two coordinates per step.

A linear binary equation also controls the sizes of the common ternary zeros.
Reflecting each equation in a large zero and cancelling its top homogeneous part
would split that zero into two nonempty zeros, contradicting linearity. For cubics,
this excludes high weights, while a minimum second pivot excludes low weights.
Incidence identities on the remaining layers finish the proof. For quadratics,
translated odd layers force a whole layer of zeros, which is incompatible with
the degree of the individual equations.

Walsh and rank obstructions are in
`CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixORWalsh`, and constructions showing the
limits of the restriction method are in
`CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixORBarriers`.
Refinements in degrees three and four are in
`CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixORRefinements`.

## Main definitions

* `Cslib.Circuits.Boolean.Mod6.WeaklyRepresentsOR`: the value at the origin differs from the
  value at every nonempty Boolean point.

## Main results

* `card_le_of_weakOR_mod6` gives a bound of order d times 2^d with leading factor 3/2.
* `card_le_of_weakOR_mod6_of_choose` refines the unrestricted bound by multiplying
  the terminal indicator by a polynomial that vanishes at small odd weights.
* `card_le_of_weakOR_mod6_of_shifted_choose` incorporates the minimum pivot size
  into the binomial multiplier. `card_le_of_weakOR_mod6_deg_four` gives 116.
* `card_le_of_weakOR_mod6_deg_three` bounds the arity of any cubic by 41. It combines
  `exists_small_ternary_zero_of_weakOR_mod6_deg_three`, which finds a nonempty set of at most
  six coordinates on which the ternary component takes its origin value, with
  `card_le_of_weakOR_mod6_deg_three_of_ternary_zero`, which bounds the arity by the size of any
  such set plus 35.
* `card_le_of_weakOR_mod6_deg_two` bounds the arity of any quadratic by 14.
* `exists_weakOR_mod6_deg_two` gives a ten-variable example.
* `card_lt_of_weakOR_mod6_of_symmetric_mod_two` and
  `card_lt_of_weakOR_mod6_of_symmetric_mod_three` give quadratic bounds in d
  when just one of the two reductions is symmetric on Boolean inputs.
* `card_le_of_weakOR_mod6_deg_three_of_symmetric_mod_two` and
  `card_le_of_weakOR_mod6_deg_three_of_symmetric_mod_three` prove the bound of 27
  assuming symmetry only after reduction modulo the indicated prime.
* `exists_symmetric_weakOR_mod6_deg_three_iff` gives the exact cutoff of 27 when
  Boolean values depend only on Hamming weight.
* `exists_nonsymmetric_weakOR_mod6_deg_three` gives a nonsymmetric example on 26 inputs.

## References

* [G. Tardos and D. A. Mix Barrington, *A lower bound on the mod 6 degree of the OR
  function*][TardosBarrington1998]
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset MvPolynomial Cslib.BitString Internal
open Cslib.ForMathlib.SimpleGraph (ramseyNumber_three_three exists_isNClique_or_isNIndepSet)
open Cslib.ForMathlib.MvPolynomial (eval_esymm_indicator totalDegree_esymm_le)

variable {ι : Type*} [DecidableEq ι]

/-- `P` weakly represents `OR`: its value at the origin differs from its value at every
nonempty Boolean point. The point of `V` is `1` on `V` and `0` elsewhere. -/
abbrev WeaklyRepresentsOR {κ : Type*} [DecidableEq κ] {R : Type*} [CommSemiring R]
    (P : MvPolynomial κ R) : Prop :=
  ∀ V : Finset κ, V ≠ ∅ →
    eval (fun i => if i ∈ V then (1 : R) else 0) P ≠ eval (fun _ => (0 : R)) P

variable {R : Type*} [CommRing R]

private lemma linear_zero {q : Binary ι} (hq : q.totalDegree ≤ 1)
    (h0 : eval (pt (∅ : Finset ι)) q = 0) {S : Finset ι} (hs : 2 ≤ S.card) :
    ∃ A ⊆ S, A.Nonempty ∧ A.card ≤ 2 ∧ eval (pt A) q = 0 := by
  obtain ⟨A, ha, hsize⟩ := exists_subset_card_eq hs
  by_contra! h
  have := indicator_bound (S := A) (by total_degree : (1 - q).totalDegree ≤ 1) (by simp [h0])
    fun V hv hne => by
      simp [ZMod.eq_one_of_ne_zero (h V (hv.trans ha) hne ((card_le_card hv).trans hsize.le))]
  omega

private lemma linear_step {d : ℕ} {S A : Finset ι} {q : Binary ι} {Z : Ternary ι}
    (hq : q.totalDegree ≤ 1) (hz : Z.totalDegree ≤ d + 1) (hi : Isolates S q Z)
    (ha : A ⊆ S) (hne : A.Nonempty) (hqA : eval (pt A) q = 0) :
    let W := -(shift (pt A) Z - Z)
    W.totalDegree ≤ d ∧ Isolates (S \ A) q W := by
  refine ⟨by rw [totalDegree_neg]; exact (totalDegree_shift_sub_le _ Z).trans (by omega), hi.1,
    by rw [map_neg, eval_diff (disjoint_empty_right A)]; simp [hi.2.2 A ha hne hqA, hi.2.1],
    fun V hv hvne hqV => ?_⟩
  have hd := disjoint_sdiff.mono_right hv
  have hh := eval_const ((totalDegree_shift_sub_le (pt A) q).trans (by omega)) V
  simp only [eval_diff hd, eval_diff (disjoint_empty_right A), union_empty, hqA, hi.1, hqV,
    sub_zero] at hh
  rw [map_neg, eval_diff hd]
  simp [hi.2.2 _ (union_subset ha (hv.trans sdiff_subset)) (hne.mono subset_union_left) hh,
    hi.2.2 V (hv.trans sdiff_subset) hvne hqV]

/-- A linear binary equation loses at most two coordinates per ternary degree. -/
private lemma linear_bound {D : ℕ} {S : Finset ι} {q : Binary ι} {Z : Ternary ι}
    (hq : q.totalDegree ≤ 1) (hz : Z.totalDegree ≤ D) (hi : Isolates S q Z) :
    S.card ≤ 2 * D + 1 := by
  by_cases hs : 2 ≤ S.card
  · obtain ⟨A, ha, hne, hc, hqA⟩ := linear_zero hq hi.1 hs
    cases D with
    | zero =>
      exact (one_ne_zero
        (hi.2.1.symm.trans ((eval_const hz A).symm.trans (hi.2.2 A ha hne hqA)))).elim
    | succ d =>
      obtain ⟨hw, hnew⟩ := linear_step hq hz hi ha hne hqA
      have := linear_bound hq hw hnew
      finset_card
  · omega
termination_by D

variable {κ : Type*} [Fintype κ]

variable {S A : Finset ι} {q : MvPolynomial ι (ZMod 2)} {F : κ → MvPolynomial ι (ZMod 3)}

omit [Fintype κ] in
private lemma Internal.Joint.one (h : Joint S q F) (ha : A ⊆ S) (hne : A.Nonempty)
    (hz : ∀ j, eval (pt A) (F j) = 0) : eval (pt A) q = 1 :=
  ZMod.eq_one_of_ne_zero fun he => hne.ne_empty ((h A ha).mp ⟨he, hz⟩)

private noncomputable def extend (A : Finset ι) (F : κ → Ternary ι) : κ ⊕ κ → Ternary ι :=
  Sum.elim F (fun j => shift (pt A) (F j) - F j)

omit [Fintype κ] in
private lemma Internal.Joint.step (h : Joint S q F) (ha : A ⊆ S) (hne : A.Nonempty)
    (hz : ∀ j, eval (pt A) (F j) = 0) : Joint (S \ A) (reduce A q) (extend A F) := fun V hv => by
  have hd := disjoint_sdiff.mono_right hv
  have hvs := hv.trans sdiff_subset
  refine ⟨fun ⟨hq, hf⟩ => by_contra fun hn => ?_, ?_⟩
  · have hAV (j) : eval (pt (A ∪ V)) (F j) = 0 := by
      simpa only [extend, Sum.elim_inr, eval_diff hd, show eval (pt V) (F j) = 0 from hf (.inl j),
        sub_zero] using hf (.inr j)
    simp [reduce, eval_diff hd, h.one (union_subset ha hvs) (hne.mono subset_union_left) hAV,
      h.one hvs (nonempty_of_ne_empty hn) (fun j => hf (.inl j))] at hq
  · rintro rfl
    obtain ⟨hq, hf⟩ := (h ∅ (empty_subset S)).mpr rfl
    exact ⟨by simp [reduce, eval_diff hd, h.one ha hne hz, hq],
      fun | .inl j => hf j | .inr j => by simp [extend, eval_diff hd, hz, hf]⟩

private def extendBound (b : κ → ℕ) : κ ⊕ κ → ℕ := Sum.elim b (fun j => b j - 1)

omit [Fintype κ] in
private lemma extend_degree (A : Finset ι) {b : κ → ℕ}
    (hb : ∀ j, (F j).totalDegree ≤ b j) (i : κ ⊕ κ) :
    (extend A F i).totalDegree ≤ extendBound b i :=
  Sum.casesOn i hb fun j =>
    (totalDegree_shift_sub_le (pt A) (F j)).trans (Nat.sub_le_sub_right (hb j) 1)

private lemma test_ne_two (F : κ → Ternary ι) (U : Finset ι) :
    eval (pt U) (test F) ≠ 2 :=
  if hz : ∀ j, eval (pt U) (F j) = 0 then (eval_test F U).mpr hz ▸ by decide
  else eval_test_zero F U hz ▸ by decide

/-- An odd number of sets in these layers, with every monomial of degree one to
three occurring an even number of times. -/
private def Detects (n : ℕ) (L : Finset ℕ) : Prop :=
  (∀ k ∈ L, 3 ≤ k) ∧ ∀ i : Fin 4,
    ∑ k ∈ L, (Nat.choose (n - i.val) (k - i.val) : ZMod 2) = if i.val = 0 then 1 else 0

/-- A normalized linear binary form with no zero singleton is parity. -/
private lemma parity_of_active (hq : q.totalDegree ≤ 1)
    (h0 : eval (pt (∅ : Finset ι)) q = 0)
    (hon : ∀ i ∈ S, eval (pt {i}) q = 1) (V : Finset ι) (hv : V ⊆ S) :
    eval (pt V) q = (V.card : ZMod 2) := by
  rw [eval_affine hq, h0, zero_add]
  simp [sum_congr rfl (fun i hi => hon i (hv hi))]

private def Recovers (n D : ℕ) (L : Finset ℕ) (w : ℕ → ZMod 3) (c : ZMod 3) : Prop :=
  ∀ i : Fin (D + 1), ∑ k ∈ insert n L, (if k = n then c else w k) *
    (if i.val ≤ k then (Nat.choose (n - i.val) (k - i.val) : ZMod 3) else 0) =
      if i.val = 0 then 1 else 0

open scoped symmDiff in
private lemma centered_layers {Z : Ternary ι} {D n : ℕ} {L : Finset ℕ}
    {w : ℕ → ZMod 3} {c : ZMod 3} (hz : Z.totalDegree ≤ D) (hs : S.card = n)
    (hr : Recovers n D L w c) (hn : n ∉ L) (W : Finset ι) :
    c * eval (pt (S ∆ W)) Z +
        ∑ k ∈ L, w k * ∑ V ∈ S.powersetCard k, eval (pt (V ∆ W)) Z =
      eval (pt W) Z := by
  let Y := aeval (fun i => if i ∈ W then 1 - X i else X i : ι → Ternary ι) Z
  have ht := (sum_layers (eval_mem_lowDegree Y ((Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
    (fun i => by split <;> total_degree) Z).trans hz)) S hs _ _ 1 hr).trans (one_mul _)
  simp only [Y, flip_eval, show ∅ ∆ W = W by simp [Finset.symmDiff_def], sum_insert hn,
    ↓reduceIte, show S.powersetCard n = {S} by rw [← hs, powersetCard_self], sum_singleton] at ht
  exact (congrArg (c * eval (pt (S ∆ W)) Z + ·)
    (sum_congr rfl fun k hk => by rw [ite_eq_right (fun h : k = n => hn (h ▸ hk))])).trans ht

open scoped symmDiff in
private lemma forced_layer {Z : Ternary ι} {D n : ℕ} {L : Finset ℕ} {w : ℕ → ZMod 3}
    {c : ZMod 3} (hz : Z.totalDegree ≤ D) (hs : S.card = n)
    (hr : Recovers n D L w c) (hn : n ∉ L) (ho : ∀ k ∈ L, k % 2 = 1)
    (hi : Isolates S q Z) (hp : ∀ V ⊆ S, eval (pt V) q = (V.card : ZMod 2))
    {W : Finset ι} (hw : W ⊆ S) (hk : W.card ∈ L) (h1 : w W.card = 1) :
    c * eval (pt (S ∆ W)) Z + 1 = eval (pt W) Z := by
  have hval {k} (hkm : k ∈ L) (V : Finset ι) (hv : V ∈ S.powersetCard k) (hne : V ≠ W) :
      eval (pt (V ∆ W)) Z = 0 := by
    obtain ⟨hvs, hvc⟩ := mem_powersetCard.mp hv
    have ht := symmDiff_subset_union.trans (union_subset hvs hw)
    refine hi.2.2 _ ht (symmDiff_nonempty.mpr hne) ?_
    have := ho k hkm
    have := ho _ hk
    rw [hp _ ht, ZMod.natCast_eq_zero_iff, Finset.symmDiff_def]
    finset_card
  have he := centered_layers hz hs hr hn W
  rw [sum_eq_single_of_mem W.card hk fun k hkm hne =>
        mul_eq_zero_of_right _ (sum_eq_zero fun V hv =>
          hval hkm V hv fun heq => hne (heq ▸ (mem_powersetCard.mp hv).2).symm),
    sum_eq_single_of_mem W (mem_powersetCard.mpr ⟨hw, rfl⟩) (hval hk), symmDiff_self,
    show eval (pt (⊥ : Finset ι)) Z = 1 from hi.2.1, h1, one_mul] at he
  exact he

private lemma active_at_equality {d : ℕ} {Z : Ternary ι}
    (hq : q.totalDegree ≤ 1) (hz : Z.totalDegree ≤ d) (hi : Isolates S q Z)
    (hs : S.card = 2 * d + 1) : ∀ V ⊆ S, eval (pt V) q = (V.card : ZMod 2) :=
  parity_of_active hq hi.1 fun i hiS => ZMod.eq_one_of_ne_zero fun he => by
    have ha := singleton_subset_iff.mpr hiS
    rcases d with _ | d
    · exact one_ne_zero (hi.2.1.symm.trans
        ((eval_const hz {i}).symm.trans (hi.2.2 _ ha (singleton_nonempty _) he)))
    · obtain ⟨hw, hw'⟩ := linear_step hq hz hi ha (singleton_nonempty _) he
      have := linear_bound hq hw hw'
      finset_card

/-- If all points of weight m+b are common zeros, averaging each equation over
the b-subsets of fresh coordinates forces common zeros at weight m too. -/
private lemma no_forced_layer {b m d : ℕ} (h : Joint S q F)
    (hp : ∀ V ⊆ S, eval (pt V) q = (V.card : ZMod 2))
    (hf : ∀ j, (F j).totalDegree ≤ d) (hs : m + b + d ≤ S.card)
    (hm : 0 < m) (he : 2 ∣ m) (hr : Recovers (b + d) d {b} (fun _ => 1) 0)
    (hz : ∀ W ⊆ S, W.card = m + b → eval (pt W) (test F) = 1) : False := by
  obtain ⟨M, hmS, hc⟩ := exists_subset_card_eq (show m ≤ S.card by omega)
  obtain ⟨U, hus, huc⟩ := exists_subset_card_eq (show b + d ≤ (S \ M).card by finset_card)
  refine (card_pos.mp (by omega : 0 < M.card)).ne_empty ((h M hmS).mp
    ⟨by rwa [hp M hmS, hc, ZMod.natCast_eq_zero_iff], fun j => ?_⟩)
  have hd : b + d ∉ ({b} : Finset ℕ) := fun hn' => by
    simpa [mem_singleton.mp hn'] using hr ⟨0, Nat.zero_lt_succ _⟩
  have hl := centered_layers (hf j) huc hr hd M
  simp only [zero_mul, zero_add, sum_singleton, one_mul] at hl
  rw [← hl]
  refine sum_eq_zero fun V hv => ?_
  obtain ⟨hvu, hvk⟩ := mem_powersetCard.mp hv
  have disj := (disjoint_sdiff.mono_right (hvu.trans hus)).symm
  rw [Finset.symmDiff_eq_union disj]
  exact (eval_test F _).mp
    (hz _ (union_subset ((hvu.trans hus).trans sdiff_subset) hmS) (by finset_card)) j

/-- The possible inactive singleton is removed by taking one difference. On the
remaining parity inputs the same odd layers work with the full layer omitted. -/
private lemma linear_endpoint {D b m d : ℕ} {L : Finset ℕ} {w : ℕ → ZMod 3}
    (h : Joint S q F) (hq : q.totalDegree ≤ 1) (hz : (test F).totalDegree ≤ D + 1)
    (hf : ∀ j, (F j).totalDegree ≤ d) (hr : Recovers (2 * (D + 1)) (D + 1) L w 1)
    (hr' : Recovers (2 * D + 1) D L w 0) (ho : ∀ k ∈ L, k % 2 = 1 ∧ k < 2 * D + 1)
    (hk : m + b ∈ L) (h1 : w (m + b) = 1) (hsize : m + b + d ≤ 2 * D + 1)
    (hm : 0 < m) (he : 2 ∣ m) (hl : Recovers (b + d) d {b} (fun _ => 1) 0) :
    S.card ≤ 2 * D + 1 := by
  by_contra! hlt
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (show 2 * (D + 1) ≤ S.card by omega)
  have hj : Joint U q F := fun V hv => h V (hv.trans hu)
  by_cases ha : ∀ i ∈ U, eval (pt {i}) q = 1
  · have hp := parity_of_active hq hj.isolates.1 ha
    refine no_forced_layer hj hp hf (by omega) hm he hl fun W hw hwc => ?_
    have ht := forced_layer hz hc hr (fun ht => by have := ho _ ht; omega)
      (fun k hkm => (ho k hkm).1) hj.isolates hp hw (hwc ▸ hk) (hwc ▸ h1)
    exact (by decide : ∀ x y : ZMod 3, x ≠ 2 → y ≠ 2 → 1 * y + 1 = x → x = 1)
      _ _ (test_ne_two _ _) (test_ne_two _ _) ht
  · obtain ⟨i, hi, hn⟩ := by simpa using ha
    obtain ⟨hd, hi'⟩ := linear_step hq hz hj.isolates (singleton_subset_iff.mpr hi)
      (singleton_nonempty _) (by_contra fun hne => hn (ZMod.eq_one_of_ne_zero hne))
    have hu' : (U \ {i}).card = 2 * D + 1 := by finset_card
    have hp := active_at_equality hq hd hi' hu'
    refine no_forced_layer (fun V hv => hj V (hv.trans sdiff_subset)) hp hf (hu'.symm ▸ hsize)
      hm he hl fun W hw hwc => ?_
    have ht := forced_layer hd hu' hr' (fun ht => (lt_irrefl _) (ho _ ht).2)
      (fun k hkm => (ho k hkm).1) hi' hp hw (hwc ▸ hk) (hwc ▸ h1)
    rw [zero_mul, zero_add, map_neg, eval_diff (disjoint_sdiff.mono_right hw)] at ht
    exact (by decide : ∀ x y : ZMod 3, x ≠ 2 → y ≠ 2 → 1 = -(y - x) → x = 1)
      _ _ (test_ne_two _ _) (test_ne_two _ _) ht

omit [Fintype κ] in
private lemma Internal.Joint.layers {n : ℕ} {L : Finset ℕ} (h : Joint S q F)
    (hq : q.totalDegree ≤ 3) (hd : Detects n L) (hs : n ≤ S.card)
    (hz : ∀ V ⊆ S, V.card ∈ L → ∀ j, eval (pt V) (F j) = 0) : False := by
  obtain ⟨U, hu, hsize⟩ := exists_subset_card_eq hs
  have he := sum_layers (eval_mem_lowDegree (1 - q) (by total_degree : (1 - q).totalDegree ≤ 3))
    U hsize L (fun _ => 1) 1 fun i =>
      (sum_congr rfl fun k hk => by
        rw [one_mul, ite_eq_left ((Nat.le_of_lt_succ i.isLt).trans (hd.1 k hk))]).trans (hd.2 i)
  simp only [one_mul, eval_sub, map_one, ((h ∅ (empty_subset S)).mpr rfl).1, sub_zero] at he
  exact one_ne_zero (α := ZMod 2) (he.symm.trans (sum_eq_zero fun k hk => sum_eq_zero fun V hv => by
    obtain ⟨hv', hc⟩ := mem_powersetCard.mp hv
    rw [h.one (hv'.trans hu) (card_pos.mp (by have := hd.1 k hk; omega))
      (hz V (hv'.trans hu) (hc.symm ▸ hk)), sub_self]))

private lemma cubic_zero (h : Joint S q F) (hq : q.totalDegree ≤ 3)
    (hd : (test F).totalDegree ≤ 6) (hs : 11 ≤ S.card) :
    ∃ A ⊆ S, A.Nonempty ∧ A.card ≤ 6 ∧ ∀ j, eval (pt A) (F j) = 0 := by
  by_contra hn
  apply h.layers (L := {8}) hq (by unfold Detects; decide +kernel) hs
  intro V hvs hc
  apply (eval_test F V).mp
  rw [eval_on_layer (n := 7) hd V (mem_singleton.mp hc) (by decide) h.isolates.2.1]
  · decide
  · exact fun T ht hne hcard => eval_test_zero F T fun hz => hn ⟨T, ht.trans hvs, hne, hcard, hz⟩

private noncomputable def reflectEq (U : Finset ι) (d : ℕ) (P : Ternary ι) : Ternary ι :=
  aeval (-X : ι → Ternary ι) (shift (pt U : ι → ZMod 3) P) - C ((-1 : ZMod 3) ^ d) * P

private lemma reflect_degree (U : Finset ι) {P : Ternary ι} {d : ℕ} (hp : P.totalDegree ≤ d) :
    (reflectEq U d P).totalDegree ≤ d - 1 := by
  classical
  rw [reflectEq, ← sub_add_cancel (shift _ P) P, map_add, add_sub_assoc]
  refine (totalDegree_add _ _).trans (max_le ((Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
    (g := (-X : ι → Ternary ι)) (fun i => by simp) _).trans
    ((totalDegree_shift_sub_le (pt U) P).trans (by omega))) ?_)
  conv_lhs => rw [P.as_sum, map_sum, mul_sum, ← sum_sub_distrib]
  refine totalDegree_finsetSum_le fun s hs => ?_
  have he := (isHomogeneous_monomial (P.coeff s) (show s.degree = s.degree from rfl)).aeval_smul
    (-1 : ZMod 3) (X : ι → Ternary ι)
  rw [neg_one_smul, aeval_X_left_apply, Algebra.smul_def, algebraMap_eq] at he
  rw [he]
  have h : s.degree ≤ d := (le_totalDegree hs).trans hp
  rcases h.eq_or_lt with h | h
  · simp [h]
  · have := totalDegree_monomial_le s (P.coeff s)
    total_degree

private lemma eval_reflect {U V : Finset ι} (hv : V ⊆ U) (P : Ternary ι) (d : ℕ)
    (hp : eval (pt V) P = 0) :
    eval (pt V) (reflectEq U d P) = eval (pt (U \ V)) P := by
  rw [reflectEq, eval_sub, map_mul, hp, mul_zero, sub_zero, ← aeval_eq_eval,
    comp_aeval_apply (f := (-X : ι → Ternary ι)) (aeval (pt V))]
  simp only [aeval_eq_eval, Pi.neg_apply, map_neg, eval_X, eval_shift]
  exact congrArg (eval · P) (funext fun i => by
    by_cases hi : i ∈ V <;> [simp [pt, bitVal, hi, hv hi]; simp [pt, bitVal, hi]])

/-- A sufficiently large common zero splits into two nonempty common zeros.
Testing the reflected equations costs one less degree per equation. Fix one bit
to zero to exclude the trivial split with empty complement. -/
private lemma split_zero {U : Finset ι} {b : κ → ℕ} (hf : ∀ j, (F j).totalDegree ≤ b j)
    (h0 : ∀ j, eval (pt (∅ : Finset ι)) (F j) = 0) (hu : ∀ j, eval (pt U) (F j) = 0)
    (hs : 2 * ∑ j, extendBound b j + 1 < U.card) :
    ∃ V ⊆ U, V.Nonempty ∧ (U \ V).Nonempty ∧
      (∀ j, eval (pt V) (F j) = 0) ∧ ∀ j, eval (pt (U \ V)) (F j) = 0 := by
  let G := Sum.elim F (fun j => reflectEq U (b j) (F j))
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < U.card by omega)
  by_contra hn
  have he := indicator_bound (S := U.erase i)
    (test_degree G (extendBound b) fun | .inl j => hf j | .inr j => reflect_degree U (hf j))
    ((eval_test _ _).mpr fun
      | .inl j => h0 j
      | .inr j => (eval_reflect (empty_subset U) _ _ (h0 j)).trans (by simpa using hu j))
    fun V hv hne => eval_test_zero G V fun h =>
      hn ⟨V, hv.trans (erase_subset _ _), hne,
        ⟨i, mem_sdiff.mpr ⟨hi, fun h' => notMem_erase _ _ (hv h')⟩⟩, fun j => h (.inl j),
        fun j => eval_reflect (hv.trans (erase_subset _ _)) (F j) (b j) (h (.inl j)) ▸ h (.inr j)⟩
  rw [card_erase_of_mem hi] at he
  omega

/-- Two disjoint nonempty common zeros cannot have a common zero as their union
once the binary equation is linear. -/
private lemma linear_support {b : κ → ℕ} (h : Joint S q F) (hq : q.totalDegree ≤ 1)
    (hf : ∀ j, (F j).totalDegree ≤ b j) {U : Finset ι} (hu : U ⊆ S)
    (hs : 2 * ∑ j, extendBound b j + 1 < U.card) : eval (pt U) (test F) = 0 :=
  eval_test_zero F _ fun hz => by
    obtain ⟨V, hv, hn, hn', hv0, hw0⟩ := split_zero hf ((h ∅ (empty_subset _)).mpr rfl).2 hz hs
    have he := eval_const ((totalDegree_shift_sub_le (pt V) q).trans (by omega)) (U \ V)
    simp [eval_diff disjoint_sdiff, union_sdiff_of_subset hv, eval_diff (disjoint_empty_right V),
      h.one hu (hn.mono hv) hz, h.one (sdiff_subset.trans hu) hn' hw0,
      h.one (hv.trans hu) hn hv0, h.isolates.1] at he

private def MinWeight (S : Finset ι) (F : κ → Ternary ι) (k : ℕ) : Prop :=
  ∀ V ⊆ S, V.Nonempty → (∀ j, eval (pt V) (F j) = 0) → k ≤ V.card

private lemma min_pivot {D : ℕ} (h : Joint S q F) (hd : (test F).totalDegree ≤ D)
    (hs : D < S.card) :
    ∃ B ⊆ S, B.Nonempty ∧ B.card ≤ D + 1 ∧ (∀ j, eval (pt B) (F j) = 0) ∧
      MinWeight S F B.card := by
  classical
  obtain ⟨A, ha, hn, hc, hz⟩ := pivot h hd hs
  obtain ⟨B, hB, hmin⟩ :=
    (S.powerset.filter fun V => V.Nonempty ∧ ∀ j, eval (pt V) (F j) = 0).exists_min_image
    Finset.card ⟨A, mem_filter.mpr ⟨mem_powerset.mpr ha, hn, hz⟩⟩
  obtain ⟨hbS, hne, hb0⟩ := mem_filter.mp hB
  have hm (V) (hv : V ⊆ S) (hn : V.Nonempty) (hz : ∀ j, eval (pt V) (F j) = 0) :=
    hmin V (mem_filter.mpr ⟨mem_powerset.mpr hv, hn, hz⟩)
  exact ⟨B, mem_powerset.mp hbS, hne, (hm A ha hn hz).trans hc, hb0, hm⟩

omit [DecidableEq ι] in
private lemma extend_sum {b : κ → ℕ} (hp : ∀ j, 1 ≤ b j) :
    (∑ j, extendBound b j) + Fintype.card κ = 2 * ∑ j, b j := by
  simp only [extendBound, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc, two_mul,
    show Fintype.card κ = ∑ _ : κ, (1 : ℕ) by simp]
  rw [← sum_add_distrib]
  exact congrArg (∑ j, b j + ·) (sum_congr rfl fun i _ => Nat.sub_add_cancel (hp i))

/-- The support away from the origin avoids small and large sets. -/
private def Gap (S : Finset ι) (Z : Ternary ι) (lo hi : ℕ) : Prop :=
  ∀ V ⊆ S, V.Nonempty → (V.card < lo ∨ hi < V.card) → eval (pt V) Z = 0

/-- Differencing an inactive bit lowers both degree and minimum weight by one.
Retain all intermediate restrictions to the final set of active coordinates. -/
private lemma trim {Z : Ternary ι} {D lo hi : ℕ} (hq : q.totalDegree ≤ 1)
    (hz : Z.totalDegree ≤ D) (h : Isolates S q Z) (hg : Gap S Z lo hi) :
    ∃ (T : Finset ι) (t : ℕ), T ⊆ S ∧ T.card + t = S.card ∧ S.card + t ≤ 2 * D + 1 ∧
      (∀ V ⊆ T, eval (pt V) q = (V.card : ZMod 2)) ∧
      ∀ u ≤ t, ∃ W : Ternary ι, W.totalDegree ≤ D - u ∧ Isolates T q W ∧ Gap T W (lo - u) hi := by
  induction D generalizing S Z lo
  all_goals
    by_cases ha : ∀ i ∈ S, eval (pt {i}) q = 1
    · exact ⟨S, 0, Subset.rfl, rfl, linear_bound hq hz h, parity_of_active hq h.1 ha,
        fun u hu => by obtain rfl := Nat.eq_zero_of_le_zero hu; exact ⟨Z, hz, h, hg⟩⟩
    obtain ⟨i, hiS, hn⟩ := by simpa using ha
    have ha' := singleton_subset_iff.mpr hiS
    have h0 : eval (pt {i}) q = 0 := by_contra fun hne => hn (ZMod.eq_one_of_ne_zero hne)
  · exact (one_ne_zero ((h.2.1.symm.trans (eval_const hz {i}).symm).trans
        (h.2.2 _ ha' (singleton_nonempty _) h0))).elim
  · rename_i D ih
    obtain ⟨hd, hw⟩ := linear_step hq hz h ha' (singleton_nonempty _) h0
    obtain ⟨T, t, ht, ht', hc, hp, he⟩ := ih (lo := lo - 1) hd hw fun V hv hn' hc => by
      rw [map_neg, eval_diff (disjoint_sdiff.mono_right hv),
        hg _ (union_subset ha' (hv.trans sdiff_subset)) (hn'.mono subset_union_right)
          (by finset_card),
        hg V (hv.trans sdiff_subset) hn' (by omega), sub_self, neg_zero]
    refine ⟨T, t + 1, ht.trans sdiff_subset, by finset_card, by finset_card, hp, fun
      | 0, _ => ⟨Z, hz, ⟨h.1, h.2.1, fun V hv => h.2.2 V (hv.trans (ht.trans sdiff_subset))⟩,
          fun V hv => hg V (hv.trans (ht.trans sdiff_subset))⟩
      | u + 1, hu => by
          simpa only [Nat.succ_sub_succ_eq_sub, Nat.sub_sub, add_comm 1 u] using
            he u (Nat.le_of_succ_le_succ hu)⟩

/-- Make c constant inputs and w copies of each variable before taking e_s. -/
private lemma replicated [Finite ι] (c w s : ℕ) :
    ∃ G : Ternary ι, G.totalDegree ≤ s ∧ ∀ V : Finset ι,
      eval (pt V) G = ((c + V.card * w).choose s : ZMod 3) := by
  let := Fintype.ofFinite ι
  let f : Fin c ⊕ (ι × Fin w) → Ternary ι := Sum.elim (fun _ => 1) (fun i => X i.1)
  refine ⟨aeval f (esymm _ (ZMod 3) s), (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
    (Sum.casesOn · (fun _ => by simp [f]) (fun _ => by simp [f])) _).trans
    (totalDegree_esymm_le _ _ s), fun V => ?_⟩
  rw [← aeval_eq_eval, comp_aeval_apply (f := f) (aeval (pt V))]
  simp only [aeval_eq_eval]
  rw [show (fun i => eval (pt V) (f i)) =
      (pt ((univ : Finset (Fin c)).disjSum (V ×ˢ (univ : Finset (Fin w)))) : _ → ZMod 3) from
      funext fun | .inl _ => by simp [f, pt, bitVal] | .inr _ => by simp [f, pt, bitVal],
    pt_eq, eval_esymm_indicator]
  simp

/-- Translate the odd weights 2j+1 to j−l modulo a power of three.
The multiplier only needs to cover the interval beginning at the first possible layer. -/
private lemma odd_mask [Finite ι] {s a l : ℕ} (hc : ¬3 ∣ ((3 ^ a - 1) / 2 - l).choose s)
    (hs' : 0 < s) :
    ∃ G : Ternary ι, G.totalDegree ≤ s ∧ eval (pt (∅ : Finset ι)) G = 1 ∧
      ∀ V : Finset ι, Odd V.card → 2 * l ≤ V.card → V.card < 2 * (s + l) → eval (pt V) G = 0 := by
  let c := (3 ^ a - 1) / 2
  have hpow : 3 ^ a = 2 * c + 1 := by
    have := Nat.odd_iff.mp ((show Odd 3 by decide).pow (n := a))
    have : 0 < 3 ^ a := by positivity
    omega
  have hn : ((c - l).choose s : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hc
  have hsc : s ≤ c - l := by_contra fun hle =>
    hn (by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero])
  obtain ⟨G, hd, he⟩ := replicated (ι := ι) (c - l) (c + 1) s
  refine ⟨C ((c - l).choose s : ZMod 3)⁻¹ * G, by total_degree, by simp [he, hn],
    fun V ⟨j, hj⟩ hl hv => ?_⟩
  have heq : c - l + V.card * (c + 1) = j - l + (j + 1) * 3 ^ a := by
    have : c + V.card * (c + 1) = j + (j + 1) * 3 ^ a := by
      rw [hj, hpow]
      ring
    omega
  rw [map_mul, he, heq, choose_period Nat.prime_three (by omega : s < 3 ^ a),
    Nat.choose_eq_zero_of_lt (by omega : j - l < s), Nat.cast_zero, mul_zero]

private lemma masked_bound [Finite ι] {s a l k : ℕ} {b : κ → ℕ} (h : Joint S q F)
    (hq : q.totalDegree ≤ 1) (hb : ∀ j, (F j).totalDegree ≤ b j) (hp : ∀ j, 1 ≤ b j)
    (hk : MinWeight S F k) (hs : 2 * ∑ j, b j < s + l + Fintype.card κ) (hs' : 0 < s)
    (hc : ¬3 ∣ ((3 ^ a - 1) / 2 - l).choose s) :
    S.card ≤ 2 * ∑ j, b j + s ∨ 0 < l ∧ S.card + k ≤ 4 * ∑ j, b j + 2 * l := by
  obtain ⟨T, t, _, ht, ht', hpar, he⟩ := trim hq (test_degree F b hb) h.isolates
    fun V hv hn hgap => hgap.elim (fun hl => eval_test_zero F V fun hz => hl.not_ge (hk V hv hn hz))
      (linear_support h hq hb hv)
  by_cases hlow : 2 * l ≤ k - t
  · obtain ⟨Z, hd, hi, hz⟩ := he t le_rfl
    obtain ⟨G, hd', h0, hm⟩ := odd_mask (ι := ι) hc hs'
    have := indicator_bound ((totalDegree_mul Z G).trans (Nat.add_le_add hd hd'))
      (by simp [hi.2.1, h0]) fun V hv hn => by
        rw [map_mul]
        by_cases hv' : 2 ∣ V.card
        · rw [hi.2.2 V hv hn (by rwa [hpar V hv, ZMod.natCast_eq_zero_iff]), zero_mul]
        · by_cases hl : V.card < 2 * l
          · rw [hz V hv hn (Or.inl (hl.trans_le hlow)), zero_mul]
          · by_cases hu : V.card < 2 * (s + l)
            · rw [hm V (Nat.odd_iff.mpr (by omega)) (by omega) hu, mul_zero]
            · have := extend_sum hp
              rw [hz V hv hn (Or.inr (by omega)), zero_mul]
    exact .inl (by omega)
  · exact .inr ⟨by omega, by omega⟩

/-- After i differences the indicator degree is bounded by (D - i m) times 2^i,
where m is the initial equation count. At the last step s pays for the shifted odd mask or the
linear bound. The second alternative charges the minimum pivot k together
with the remaining coordinates when the low gap is too short for the mask. -/
private lemma joint_bound [Finite ι] (r s l : ℕ) (hs0 : 0 < s) (h : Joint S q F)
    (hq : q.totalDegree ≤ r + 1)
    (b : κ → ℕ) (hb : ∀ j, (F j).totalDegree ≤ b j) (hp : ∀ j, r + 1 ≤ b j) :
    let D := 2 * ∑ j, b j
    let m := Fintype.card κ
    D * 2 ^ r < s + l + (r + 1) * m * 2 ^ r →
    D * 2 ^ r + 4 * l ≤ 2 * s + (r + 1) * m * 2 ^ r + 2 →
    (D * 2 ^ r < s + r * m * 2 ^ r ∨ ∃ a : ℕ, ¬3 ∣ ((3 ^ a - 1) / 2 - l).choose s) →
    ∀ k, MinWeight S F k →
    S.card + D + 2 * m + 2 * r * m * 2 ^ r ≤ (2 * D + 2 * m) * 2 ^ r + r + s ∨
      r = 0 ∧ 0 < l ∧ S.card + k ≤ 2 * D + 2 * l := by
  induction r generalizing κ S q with
  | zero =>
    simp only [pow_zero, mul_zero, zero_mul, add_zero, mul_one, zero_add, one_mul]
    rintro hs _ (hl | ⟨a, hc⟩) k hk
    · have := linear_bound hq (test_degree F b hb) h.isolates
      omega
    · exact (masked_bound h hq hb hp hk hs hs0 hc).imp (fun hb => by omega)
        fun ⟨hl, ht⟩ => ⟨trivial, hl, by omega⟩
  | succ r ih =>
    intro D m hs hl hg k hk
    left
    by_cases hlarge : D < S.card
    · obtain ⟨A, ha, hn, hc, hz, hm⟩ := min_pivot h (test_degree F b hb) hlarge
      have he := ih (h.step ha hn hz) (reduce_degree A hq) _ (extend_degree A hb)
        (Sum.casesOn · (fun j => (Nat.le_succ _).trans (hp j)) fun j => Nat.le_sub_one_of_lt (hp j))
      simp only [card_sdiff_of_subset ha, Fintype.card_sum] at he
      have hx := extend_sum (b := b) fun j => le_trans (by omega) (hp j)
      rw [pow_succ] at hs hl hg ⊢
      unfold D m at *
      have ht := congrArg (· * 2 ^ r) hx
      rcases he (by nlinarith only [ht, hs]) (by nlinarith only [ht, hl])
        (hg.imp_left fun h => by nlinarith only [ht, h]) A.card
        (fun V hv hn' hz' => hm V (hv.trans sdiff_subset) hn' fun j => hz' (.inl j)) with
        he | ⟨rfl, _, he⟩
      · nlinarith only [he, hx, ht, show S.card ≤ S.card - A.card + (2 * ∑ j, b j + 1) by omega]
      · clear hg
        simp only [pow_zero] at hl ⊢
        omega
    · have hm : 2 * ((r + 1) * m) ≤ D := by
        have := sum_le_sum (s := univ) fun j (_ : j ∈ univ) => (Nat.le_succ _).trans (hp j)
        simp only [sum_const, card_univ, smul_eq_mul] at this
        dsimp only [D, m]
        nlinarith
      nlinarith only [Nat.mul_le_mul_right (2 ^ (r + 1)) hm,
        Nat.mul_le_mul_left (D + 2 * m)
          (show 2 ≤ 2 ^ (r + 1) by simpa using Nat.pow_le_pow_right (by decide) (Nat.succ_pos r)),
        le_of_not_gt hlarge, Nat.zero_le r, Nat.zero_le m, Nat.zero_le s]

private lemma arity_bound [Fintype ι] {r s l : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ r + 1) (hW : WeaklyRepresentsOR P)
    (hs0 : 0 < s) (hr : r = 0 → l = 0) (hs : (r + 1) * 2 ^ r < s + l)
    (hl : (r + 1) * 2 ^ r + 4 * l ≤ 2 * s + 2)
    (hg : (r + 2) * 2 ^ r < s ∨ ∃ a : ℕ, ¬3 ∣ ((3 ^ a - 1) / 2 - l).choose s) :
    Fintype.card ι + (r + 1) + 3 ≤ (r + 1 + 2) * 2 ^ (r + 1) + s := by
  obtain ⟨q, F, h, hq, hf, _⟩ := components P hdeg hW univ
  have he := joint_bound r s l hs0 h hq (fun _ => r + 1) hf (fun _ => le_rfl)
  simp only [card_univ, Fintype.card_unit, Fintype.sum_unique, mul_one] at he
  rcases he (by nlinarith only [hs]) (by nlinarith only [hl])
    (hg.imp_left fun h => by nlinarith only [h]) 0 (fun _ _ _ _ => Nat.zero_le _) with
    he | ⟨he, hpos, _⟩
  · rw [pow_succ]
    nlinarith only [he]
  · exact (hpos.ne' (hr he)).elim

/-- An unrestricted arity bound for every degree d. It has leading term
three quarters of the leading term of (d + 1) times 2^(d + 1). -/
theorem card_le_of_weakOR_mod6 [Fintype ι] {d : ℕ} (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P) :
    2 * (Fintype.card ι + d + 2) ≤ (3 * d + 5) * 2 ^ d := by
  rcases d with _ | r
  · have hcard := congrArg Finset.card (show (univ : Finset ι) = ∅ from by_contra fun hn =>
      hW univ hn (by rw [← pt_eq, eval_const hdeg univ, pt_empty]))
    simp only [card_univ, card_empty] at hcard
    simp [hcard]
  · have he := arity_bound (s := (r + 2) * 2 ^ r + 1) P hdeg hW (l := 0) (by omega)
      (fun _ => rfl) (by nlinarith [Nat.two_pow_pos r]) (by nlinarith [Nat.two_pow_pos r])
      (.inl (Nat.lt_succ_self _))
    rw [pow_succ] at he ⊢
    nlinarith only [he]

/-- An unrestricted refinement when a binomial coefficient is nonzero modulo three.
For example, (d, a, s) = (4, 4, 36) gives 125, and (5, 5, 81) gives 297. -/
theorem card_le_of_weakOR_mod6_of_choose [Fintype ι] {d s a : ℕ}
    (P : MvPolynomial ι (ZMod 6)) (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P)
    (hs : d * 2 ^ d < 2 * s) (hc : ¬3 ∣ ((3 ^ a - 1) / 2).choose s) :
    Fintype.card ι + d + 3 ≤ (d + 2) * 2 ^ d + s := by
  rcases d with _ | r
  · have hcard := card_le_of_weakOR_mod6 P hdeg hW
    simp only [pow_zero] at hcard hs ⊢
    omega
  · rw [pow_succ] at hs
    exact arity_bound (l := 0) P hdeg hW (by omega) (fun _ => rfl) (by nlinarith only [hs])
      (by nlinarith only [hs]) (.inr ⟨a, hc⟩)

/-- The penultimate pivot also excludes low odd layers. Shifting the binomial
multiplier by l trades this exclusion against the cost of a smaller pivot.
For example, (d, a, s, l) = (4, 4, 27, 6) gives 116. -/
theorem card_le_of_weakOR_mod6_of_shifted_choose [Fintype ι] {d s l a : ℕ}
    (P : MvPolynomial ι (ZMod 6)) (hdeg : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P)
    (hs : d * 2 ^ d < 2 * (s + l)) (hl : d * 2 ^ d + 8 * l ≤ 4 * s + 4)
    (hc : ¬3 ∣ ((3 ^ a - 1) / 2 - l).choose s) :
    Fintype.card ι + d + 3 ≤ (d + 2) * 2 ^ d + s := by
  rcases d with _ | _ | r
  · have hcard := card_le_of_weakOR_mod6 P hdeg hW
    simp only [pow_zero] at hcard hs hl ⊢
    omega
  · have hcard := card_le_of_weakOR_mod6 P hdeg hW
    simp only [Nat.zero_add, pow_one] at hcard hs hl ⊢
    -- With `d = 1`, the hypotheses leave only `s = 2`, which `hc` excludes.
    suffices s ≠ 2 by omega
    rintro rfl
    have hy : ((3 ^ a - 1) / 2 - l) % 3 ≠ 2 := by
      rcases a with _ | b
      · omega
      · have := Nat.odd_iff.mp ((show Odd 3 by decide).pow (n := b))
        rw [pow_succ]
        omega
    generalize (3 ^ a - 1) / 2 - l = y at hy hc
    refine hc ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left ?_)
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self y))]
    exact (show 3 ∣ y ∨ 3 ∣ y - 1 by omega).elim
      (dvd_mul_of_dvd_left · _) (dvd_mul_of_dvd_right · _)
  · rw [pow_succ] at hs hl
    exact arity_bound (l := l) P hdeg hW (by omega) (by omega) (by nlinarith only [hs])
      (by nlinarith only [hl]) (.inr ⟨a, hc⟩)

/-- The shifted multiplier of degree 27 bounds unrestricted quartics. -/
theorem card_le_of_weakOR_mod6_deg_four [Fintype ι] (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ 4) (hW : WeaklyRepresentsOR P) : Fintype.card ι ≤ 116 := by
  have := card_le_of_weakOR_mod6_of_shifted_choose (s := 27) (l := 6) (a := 4)
    P hdeg hW (by decide) (by decide) (by decide +kernel)
  omega

/-- An incidence identity supported on positive even layers or in the two gaps. -/
private def LayerTest (n D lo hi : ℕ) : Prop :=
  ∃ (L : Finset ℕ) (w : ℕ → ZMod 3),
    (∀ k ∈ L, 0 < k ∧ (2 ∣ k ∨ k < lo ∨ hi < k)) ∧
    ∀ i : Fin (D + 1), ∑ k ∈ L, w k *
      (if i.val ≤ k then (Nat.choose (n - i.val) (k - i.val) : ZMod 3) else 0) =
        if i.val = 0 then 1 else 0

private lemma layer_obstruction {n D lo hi : ℕ} {Z : Ternary ι} (ht : LayerTest n D lo hi)
    (hs : n ≤ S.card) (hz : Z.totalDegree ≤ D) (h : Isolates S q Z)
    (hp : ∀ V ⊆ S, eval (pt V) q = (V.card : ZMod 2)) (hg : Gap S Z lo hi) : False := by
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq hs
  obtain ⟨L, w, hl, hw⟩ := ht
  exact one_ne_zero (α := ZMod 3) ((((sum_layers (eval_mem_lowDegree Z hz) U hc L w 1 hw).trans
    (one_mul _)).trans h.2.1).symm.trans (sum_eq_zero fun k hk => mul_eq_zero_of_right _
      (sum_eq_zero fun V hv => by
        obtain ⟨hvu, hvk⟩ := mem_powersetCard.mp hv
        have hn := card_pos.mp (hvk.symm ▸ (hl k hk).1)
        exact (hl k hk).2.elim
          (fun heven => h.2.2 V (hvu.trans hu) hn
            (by rwa [hp V (hvu.trans hu), hvk, ZMod.natCast_eq_zero_iff]))
          (fun hgap => hg V (hvu.trans hu) hn (hvk.symm ▸ hgap)))))

private lemma layers30 (u : ℕ) (hu : u ≤ 3) : LayerTest (30 - u) (16 - u) 0 25 := by
  refine ⟨{2, 6, 8, 18, 20, 24, 26, 27, 29},
    fun k => if k ∈ ({8, 20, 24, 29} : Finset ℕ) then 2 else 1, by decide, ?_⟩
  interval_cases u <;> decide +kernel

private lemma layers28 (u : ℕ) (hu : u ≤ 4) : LayerTest (28 - u) (16 - u) 4 25 := by
  refine ⟨{3, 6, 12, 18, 24, 27}, fun k => if k < 18 then 2 else 1, by decide, ?_⟩
  interval_cases u <;> decide +kernel

private lemma layers27 (u : ℕ) (hu : u ≤ 2) : LayerTest (27 - u) (16 - u) 6 25 := by
  refine ⟨{2, 3, 5, 6, 8, 12, 14, 18, 20, 24, 26, 27},
    fun k => if k ∈ ({3, 6, 12, 20, 26} : Finset ℕ) then 2 else 1, by decide, ?_⟩
  interval_cases u <;> decide +kernel

private lemma layers24 (u : ℕ) (hu : 3 ≤ u) (hu' : u ≤ 4) :
    LayerTest (27 - u) (16 - u) 4 25 := by
  refine ⟨{1, 3, 4, 6, 10, 12, 16, 18, 22, 24},
    fun k => if k ∈ ({3, 6, 12, 16, 22} : Finset ℕ) then 2 else 1, by decide, ?_⟩
  interval_cases u <;> decide +kernel

/-- Trade a larger second pivot for a larger gap at the bottom of the support. -/
private lemma cubic_gap {Z : Ternary ι} {k : ℕ} (hk : k ≤ 9) (hq : q.totalDegree ≤ 1)
    (hz : Z.totalDegree ≤ 16) (h : Isolates S q Z) (hg : Gap S Z k 25) :
    S.card + k ≤ 35 := by
  obtain ⟨T, t, _, ht, hc, hp, he⟩ := trim hq hz h hg
  have elim {u n lo : ℕ} (hu : u ≤ t) (hn : n ≤ T.card) (hl : lo ≤ k - u)
      (hlay : LayerTest n (16 - u) lo 25) : False := by
    obtain ⟨W, hd, hi, hw⟩ := he u hu
    exact layer_obstruction hlay hn hd hi hp fun V hv hn' hgap => hw V hv hn' (by omega)
  by_contra! hgt
  by_cases h6 : k ≤ 6
  · exact elim le_rfl (by omega) (Nat.zero_le _) (layers30 t (by omega))
  · by_cases h7 : k = 7
    · exact elim (min_le_left t 3) (by omega) (by omega) (layers28 _ (by omega))
    · by_cases h8 : k = 8
      · by_cases h4 : t ≤ 4
        · exact elim le_rfl (by omega) (by omega) (layers28 t h4)
        · exact elim (by omega) (by omega) (by omega) (layers24 4 (by decide) le_rfl)
      · by_cases h2 : t ≤ 2
        · exact elim le_rfl (by omega) (by omega) (layers27 t h2)
        · by_cases h4 : t ≤ 4
          · exact elim le_rfl (by omega) (by omega) (layers24 t (by omega) h4)
          · exact elim (u := 5) (n := 21) (lo := 4) (by omega) (by omega) (by omega)
              ⟨{1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20},
                fun k => if k < 14 then 2 else 1, by decide, by decide +kernel⟩

omit [DecidableEq ι] in
private lemma triangle {U : Finset ι} (hu : 6 ≤ U.card) (f : Finset ι → ZMod 3)
    (hf : ∀ V ⊆ U, V.card = 2 → f V ≠ 0) :
    ∃ T ⊆ U, T.card = 3 ∧ ∃ b, ∀ V ⊆ T, V.card = 2 → f V = b := by
  classical
  let G : SimpleGraph U :=
    { Adj := fun i j => i ≠ j ∧ f {i.val, j.val} = 1
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  obtain ⟨T, ht, b, hb⟩ : ∃ T : Finset U, T.card = 3 ∧
      ∃ b : ZMod 3, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f {i.val, j.val} = b := by
    rcases exists_isNClique_or_isNIndepSet G
      (by rwa [ramseyNumber_three_three, Fintype.card_coe]) with ⟨T, ht⟩ | ⟨T, ht⟩
    · exact ⟨T, ht.card_eq, 1, fun _ hi _ hj hn => (ht.isClique hi hj hn).2⟩
    · exact ⟨T, ht.card_eq, 2, fun i hi j hj hn =>
        (by decide : ∀ c : ZMod 3, c ≠ 0 → c ≠ 1 → c = 2) _ (hf {i.val, j.val}
          (insert_subset_iff.mpr ⟨i.property, singleton_subset_iff.mpr j.property⟩)
          (card_eq_two.mpr ⟨_, _, fun h => hn (Subtype.ext h), rfl⟩))
          fun h => ht.isIndepSet hi hj hn ⟨hn, h⟩⟩
  refine ⟨T.map (.subtype (· ∈ U)),
    fun i hi => (mem_map.mp hi).elim fun j hj => hj.2 ▸ j.property,
    by simp [ht], b, fun V hv hsize => ?_⟩
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hsize
  obtain ⟨x, hx, rfl⟩ := mem_map.mp (hv (mem_insert_self _ _))
  obtain ⟨y, hy, rfl⟩ := mem_map.mp (hv (mem_insert_of_mem (mem_singleton_self j)))
  exact hb x hx y hy fun h => hij (congrArg Subtype.val h)

/-- Six equal singleton values give a triangle on which the pair values agree.
In characteristic three the nonconstant binomial terms then both vanish. -/
private lemma quadratic_zero {P : Ternary ι} (hd : P.totalDegree ≤ 2)
    (h0 : eval (pt (∅ : Finset ι)) P = 0) (hs : 11 ≤ S.card) :
    ∃ A ⊆ S, A.Nonempty ∧ A.card ≤ 3 ∧ eval (pt A) P = 0 := by
  by_contra! hn
  have hne (V : Finset ι) (hv : V ⊆ S) (hl : 0 < V.card) (hu : V.card ≤ 3) :=
    hn V hv (card_pos.mp hl) hu
  obtain ⟨a, _, ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 5)
    (f := fun i => eval (pt {i}) P)
    (fun i hi => (by decide : ∀ x : ZMod 3, x ≠ 0 → x ∈ ({1, 2} : Finset (ZMod 3))) _
      (hne {i} (singleton_subset_iff.mpr hi) (by simp) (by simp)))
    ((show ({1, 2} : Finset (ZMod 3)).card * 5 < 11 by decide).trans_le hs)
  have hu := filter_subset (fun i => eval (pt {i}) P = a) S
  obtain ⟨T, ht, hc, b, hb⟩ := triangle ha (fun V => eval (pt V) P)
    fun V hv h => hne V (hv.trans hu) (by omega) (by omega)
  let g (k : ℕ) := if k = 0 then 0 else if k = 1 then a else b
  have hg (V : Finset ι) (hv : V ⊆ T) (hk : V.card ≤ 2) : eval (pt V) P = g V.card := by
    rcases show V.card = 0 ∨ V.card = 1 ∨ V.card = 2 by omega with h | h | h
    · simpa [card_eq_zero.mp h, g] using h0
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      simpa [g] using (mem_filter.mp (ht (hv (mem_singleton_self i)))).2
    · simpa [g, h] using hb V hv h
  let u (k : ℕ) := ∑ j ∈ range (k + 1), k.choose j • ((-1 : ℤ) ^ (k - j) • g j)
  refine hne T (ht.trans hu) (by omega) hc.le ?_
  rw [eval_truncated hd T (by omega) u fun V hv hk =>
      (sum_congr rfl fun W hw => by
        have h := mem_powerset.mp hw
        rw [show (fun V => eval (pt V) P) W = g W.card from
          hg W (h.trans hv) ((card_le_card h).trans hk)]).trans
        (sum_powerset_apply_card fun j => (-1 : ℤ) ^ (V.card - j) • g j), hc]
  simp [sum_range_succ, u, g, show (3 : ZMod 3) = 0 by decide]

/-- A weak representation of OR modulo six of degree at most two uses at most
fourteen input coordinates. No symmetry or multilinearity assumption is needed.

This improves the bound of 20 from [TardosBarrington1998], §3, and the ad hoc refinement to 18
in the same section, tracked in
[#13965](https://github.com/cslib-community/cslib-frontier/issues/13965). -/
theorem card_le_of_weakOR_mod6_deg_two [Fintype ι] (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ 2) (hW : WeaklyRepresentsOR P) : Fintype.card ι ≤ 14 := by
  obtain ⟨q, F, h, hq, hf, _⟩ := components P hdeg hW univ
  by_contra! hgt
  obtain ⟨A, ha, hn, hc, hz⟩ := quadratic_zero (hf ())
    (((h ∅ (empty_subset _)).mpr rfl).2 ()) (S := univ) ((card_univ (α := ι)).symm ▸ by omega)
  have hh : (univ \ A).card ≤ 11 := by
    refine linear_endpoint (D := 5) (b := 3) (m := 6) (L := {3, 9})
      (w := fun k => if k < 6 then 2 else 1) (h.step ha hn fun _ => hz) (reduce_degree A hq)
      (by
        simpa [extendBound, Fintype.sum_sum_type] using
          test_degree _ _ (extend_degree A (b := fun _ => 2) hf))
      (fun i => (extend_degree A (b := fun _ => 2) hf i).trans
        (Sum.casesOn i (fun _ => le_rfl) fun _ => Nat.sub_le _ _)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try unfold Recovers
    all_goals decide +kernel
  rw [card_sdiff_of_subset ha, card_univ] at hh
  omega

/-- A nonsymmetric quadratic weak OR on ten inputs. For the weights x and y
in two groups of five, its value is x² + y² + 3xy modulo six. -/
theorem exists_weakOR_mod6_deg_two :
    ∃ P : MvPolynomial (Fin 10) (ZMod 6), P.totalDegree ≤ 2 ∧ WeaklyRepresentsOR P := by
  obtain ⟨T, _, ht⟩ := exists_subset_card_eq (show 5 ≤ (univ : Finset (Fin 10)).card by simp)
  let L (W : Finset (Fin 10)) := ∑ i ∈ W, (X i : MvPolynomial (Fin 10) (ZMod 6))
  let P := L T ^ 2 + L Tᶜ ^ 2 + C 3 * L T * L Tᶜ
  refine ⟨P, by unfold P L; total_degree, fun V hv => ?_⟩
  have he (W : Finset (Fin 10)) : eval (pt V) (L W) = ((W ∩ V).card : ZMod 6) := by
    simp [L, pt_eq, Finset.inter_comm]
  rw [← pt_eq, show eval (fun _ => 0) P = 0 by simp [P, L]]
  simp only [P, eval_add, eval_mul, eval_C, eval_pow, he]
  exact (by decide +kernel : ∀ x y : Fin 6, x.val + y.val ≠ 0 →
      (x.val : ZMod 6) ^ 2 + (y.val : ZMod 6) ^ 2 + 3 * x.val * y.val ≠ 0)
    ⟨_, Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans ht.le)⟩
    ⟨_, Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans (by simp [card_compl, ht]))⟩
    (by
      have := card_pos.mpr (nonempty_of_ne_empty hv)
      dsimp only
      finset_card)

/-- The common zeros at weight 18 would split. The layers 9 and 18 together
recover the constant term of any degree-ten indicator on 19 inputs. -/
private lemma second_pivot {b : κ → ℕ} (h : Joint S q F)
    (hf : ∀ j, (F j).totalDegree ≤ b j) (hd : (test F).totalDegree ≤ 10)
    (hb : 2 * ∑ j, extendBound b j = 16) (hs : 19 ≤ S.card) :
    ∃ B ⊆ S, B.Nonempty ∧ B.card ≤ 9 ∧ (∀ j, eval (pt B) (F j) = 0) ∧
      ∀ V ⊆ S, V.Nonempty → (∀ j, eval (pt V) (F j) = 0) → B.card ≤ V.card := by
  obtain ⟨B, hbS, hne, _, hb0, hm⟩ := min_pivot h hd (by omega)
  refine ⟨B, hbS, hne, by_contra fun hgt => ?_, hb0, hm⟩
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq hs
  exact one_ne_zero (α := ZMod 3) ((((sum_layers (eval_mem_lowDegree (test F) hd) U hc {9, 18}
    (fun k => if k = 9 then 1 else 2) 1 (by decide +kernel)).trans (one_mul _)).trans
    h.isolates.2.1).symm.trans (sum_eq_zero fun k hk => mul_eq_zero_of_right _
      (sum_eq_zero fun V hv => eval_test_zero F V fun hz => by
        obtain ⟨hvu, hvk⟩ := mem_powersetCard.mp hv
        simp only [mem_insert, mem_singleton] at hk
        have := hm V (hvu.trans hu) (card_pos.mp (by omega)) hz
        obtain ⟨W, hw, hn, hn', hw0, hw'⟩ :=
          split_zero hf ((h ∅ (empty_subset _)).mpr rfl).2 hz (by omega)
        have := hm W (hw.trans (hvu.trans hu)) hn hw0
        have := hm _ (sdiff_subset.trans (hvu.trans hu)) hn' hw'
        finset_card)))

private lemma cubic_remainder {F : Unit → Ternary ι} (h : Joint S q F)
    (hq : q.totalDegree ≤ 3) (hf : ∀ j, (F j).totalDegree ≤ 3) (ha : A ⊆ S)
    (hn : A.Nonempty) (hz : ∀ j, eval (pt A) (F j) = 0) : (S \ A).card ≤ 35 := by
  have h' := h.step ha hn hz
  have hf' := extend_degree A (b := fun _ => 3) hf
  by_contra! hgt
  obtain ⟨B, hb, hne, hc, hzero, hmin⟩ := second_pivot h' hf'
    (by simpa [extendBound, Fintype.sum_sum_type] using test_degree _ _ hf')
    (by simp [extendBound, Fintype.sum_sum_type]) (by omega)
  have hh := cubic_gap hc (reduce_degree B (reduce_degree A hq))
    (by simpa [extendBound, Fintype.sum_sum_type] using test_degree _ _ (extend_degree B hf'))
    (h'.step hb hne hzero).isolates fun V hv hn' hgap => hgap.elim
      (fun hl => eval_test_zero _ _ fun hz' =>
        hl.not_ge (hmin _ (hv.trans sdiff_subset) hn' fun j => hz' (.inl j)))
      (fun hr => linear_support (h'.step hb hne hzero) (reduce_degree B (reduce_degree A hq))
        (extend_degree B hf') hv (by simp [extendBound, Fintype.sum_sum_type]; omega))
  finset_card

/-- A nonempty set of coordinates on which the ternary component of a cubic weak representation
takes its origin value bounds the arity by its size plus 35. -/
theorem card_le_of_weakOR_mod6_deg_three_of_ternary_zero [Fintype ι]
    (P : MvPolynomial ι (ZMod 6)) (hdeg : P.totalDegree ≤ 3) (hW : WeaklyRepresentsOR P)
    (A : Finset ι) (hne : A.Nonempty)
    (hz : (ZMod.cast (eval (fun i => if i ∈ A then 1 else 0) P) : ZMod 3) =
      ZMod.cast (eval (fun _ => 0) P)) : Fintype.card ι ≤ A.card + 35 := by
  obtain ⟨q, F, h, hq, hf, _, he⟩ := components P hdeg hW univ
  have hr := cubic_remainder h hq hf (subset_univ A) hne fun _ => by rw [he, pt_eq, hz, sub_self]
  rw [card_sdiff_of_subset (subset_univ A), card_univ] at hr
  omega

/-- On at least eleven coordinates, the ternary component of a cubic weak representation takes
its origin value on some nonempty set of at most six coordinates. -/
theorem exists_small_ternary_zero_of_weakOR_mod6_deg_three [Fintype ι]
    (P : MvPolynomial ι (ZMod 6)) (hdeg : P.totalDegree ≤ 3) (hW : WeaklyRepresentsOR P)
    (hcard : 11 ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.Nonempty ∧ A.card ≤ 6 ∧
      (ZMod.cast (eval (fun i => if i ∈ A then 1 else 0) P) : ZMod 3) =
        ZMod.cast (eval (fun _ => 0) P) := by
  obtain ⟨q, F, h, hq, hf, _, he⟩ := components P hdeg hW univ
  obtain ⟨A, _, hne, hc, hz⟩ := cubic_zero h hq
    ((test_degree F (fun _ => 3) hf).trans (by simp)) (by rwa [card_univ])
  exact ⟨A, hne, hc, by have ht := hz (); rwa [he, pt_eq, sub_eq_zero] at ht⟩

/-- A weak representation of OR modulo six of degree at most three uses at most
forty-one input coordinates, even for arbitrary nonsymmetric polynomials. -/
theorem card_le_of_weakOR_mod6_deg_three [Fintype ι] (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ 3) (hW : WeaklyRepresentsOR P) : Fintype.card ι ≤ 41 := by
  by_contra! hgt
  obtain ⟨A, hne, hc, hz⟩ := exists_small_ternary_zero_of_weakOR_mod6_deg_three P hdeg hW (by omega)
  have := card_le_of_weakOR_mod6_deg_three_of_ternary_zero P hdeg hW A hne hz
  omega

private lemma symmetric_zero {p d : ℕ} (hp : p.Prime) {P : MvPolynomial ι (ZMod p)}
    (hd : P.totalDegree ≤ d) (g : ℕ → ZMod p)
    (hg : ∀ V : Finset ι, eval (pt V) P = g V.card)
    (V : Finset ι) (hn : V.Nonempty) (hv : p ^ (Nat.clog p (d + 1)) ∣ V.card) :
    eval (pt V) P = eval (pt (∅ : Finset ι)) P := by
  obtain ⟨u, hu, heval⟩ := weight_expansion hd g hg
  have ht : d < p ^ Nat.clog p (d + 1) := Nat.le_pow_clog hp.one_lt (d + 1)
  rw [heval V (ht.trans_le (Nat.le_of_dvd (card_pos.mpr hn) hv)).le,
    sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ d))]
  · simp [hu]
  intro k hk hk0
  suffices p ∣ V.card.choose k by simp [(ZMod.natCast_eq_zero_iff _ _).mpr this]
  by_contra h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hn).ne'
  have hle := Nat.le_of_dvd (Nat.succ_pos t)
    (((hp.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_left (by
      rw [hn', ← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left (hn' ▸ hv) _))
  exact ((Nat.le_of_lt_succ (mem_range.mp hk)).trans_lt ht).not_ge hle

/-- A degree-D indicator cannot vanish on all nonempty unions of D+1 equal blocks. -/
private lemma block_bound [Fintype ι] [Nontrivial R] {Z : MvPolynomial ι R} {D m : ℕ}
    (hz : Z.totalDegree ≤ D) (h0 : eval (pt (∅ : Finset ι)) Z = 1) (hm : 0 < m)
    (hlow : ∀ V : Finset ι, V.Nonempty → m ∣ V.card → eval (pt V) Z = 0) :
    Fintype.card ι < (D + 1) * m := by
  by_contra! hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (D + 1) × Fin m) ≤ Fintype.card ι by simpa using hcard)
  let f : ι → MvPolynomial (Fin (D + 1)) R := Function.extend e (fun i => X i.1) (fun _ => 0)
  let B (U : Finset (Fin (D + 1))) := (U ×ˢ (univ : Finset (Fin m))).map e
  have he (U : Finset (Fin (D + 1))) : eval (pt U) (aeval f Z) = eval (pt (B U)) Z := by
    rw [← aeval_eq_eval, comp_aeval_apply (f := f) (aeval (pt U))]
    simp only [aeval_eq_eval]
    refine congrArg (eval · Z) (funext fun i => ?_)
    by_cases h : ∃ u, e u = i
    · obtain ⟨u, rfl⟩ := h
      simp [f, e.injective.extend_apply, B, pt, bitVal]
    · simp [f, Function.extend_apply' _ _ _ h, pt, bitVal,
        show i ∉ B U from fun hm => h (by obtain ⟨u, _, hu⟩ := mem_map.mp hm; exact ⟨u, hu⟩)]
  have hle : (univ : Finset (Fin (D + 1))).card ≤ D :=
    indicator_bound ((Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (g := f) (fun i => by
        by_cases h : ∃ u, e u = i
        · obtain ⟨u, rfl⟩ := h
          simp [f, e.injective.extend_apply]
        · simp [f, Function.extend_apply' _ _ _ h]) Z).trans hz)
      (by simpa [he, B] using h0) fun U _ hu => by
        rw [he]
        have hc : (B U).card = U.card * m := by simp [B]
        exact hlow _ (card_pos.mp (hc.symm ▸ Nat.mul_pos (card_pos.mpr hu) hm))
          (hc.symm ▸ dvd_mul_left m U.card)
  simp at hle

/-- When the binary reduction depends only on weight, its first power-of-two
period above d yields a quadratic upper bound on the arity. -/
theorem card_lt_of_weakOR_mod6_of_symmetric_mod_two [Fintype ι] {d : ℕ}
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P)
    (g : ℕ → ZMod 2) (hg : ∀ V : Finset ι,
      (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 2) = g V.card) :
    Fintype.card ι < (2 * d + 1) * 2 ^ (Nat.clog 2 (d + 1)) := by
  obtain ⟨q, F, h, hq, hf, he, _⟩ := components P hd hW univ
  have ht := symmetric_zero Nat.prime_two hq
    (fun w => g w - ZMod.cast (eval (fun _ => 0) P)) fun V => by rw [he, pt_eq, hg]
  exact block_bound (by simpa using test_degree F (fun _ => d) hf) h.isolates.2.1 (by positivity)
    fun V hv hc => h.isolates.2.2 V (subset_univ _) hv ((ht V hv hc).trans h.isolates.1)

/-- When the ternary reduction depends only on weight, the corresponding
power of three gives a quadratic bound even for an arbitrary binary component. -/
theorem card_lt_of_weakOR_mod6_of_symmetric_mod_three [Fintype ι] {d : ℕ}
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ d) (hW : WeaklyRepresentsOR P)
    (g : ℕ → ZMod 3) (hg : ∀ V : Finset ι,
      (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 3) = g V.card) :
    Fintype.card ι < (d + 1) * 3 ^ (Nat.clog 3 (d + 1)) := by
  obtain ⟨q, F, h, hq, hf, _, he⟩ := components P hd hW univ
  have ht := symmetric_zero Nat.prime_three (hf ())
    (fun w => g w - ZMod.cast (eval (fun _ => 0) P)) fun V => by rw [he, pt_eq, hg]
  refine block_bound (by total_degree : (1 - q).totalDegree ≤ d) (by simp [h.isolates.1])
    (by positivity) fun V hv hc => ?_
  rw [eval_sub, map_one, h.one (subset_univ V) hv fun _ =>
    (ht V hv hc).trans (((h ∅ (empty_subset _)).mpr rfl).2 ()), sub_self]

/-- Symmetry only modulo two already forces the 27-variable bound. On weights
divisible by four every symmetric binary cubic agrees with its constant term. -/
theorem card_le_of_weakOR_mod6_deg_three_of_symmetric_mod_two [Fintype ι]
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ 3) (hW : WeaklyRepresentsOR P)
    (g : ℕ → ZMod 2) (hg : ∀ V : Finset ι,
      (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 2) = g V.card) :
    Fintype.card ι ≤ 27 :=
  Nat.le_of_lt_succ <| by
    simpa [show Nat.clog 2 4 = 2 by decide] using
      card_lt_of_weakOR_mod6_of_symmetric_mod_two P hd hW g hg

/-- It suffices that the reduction modulo three depend only on weight. The binary
component may be an arbitrary cubic. -/
theorem card_le_of_weakOR_mod6_deg_three_of_symmetric_mod_three [Fintype ι]
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ 3) (hW : WeaklyRepresentsOR P)
    (g : ℕ → ZMod 3) (hg : ∀ V : Finset ι,
      (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 3) = g V.card) :
    Fintype.card ι ≤ 27 := by
  obtain ⟨q, F, h, hq, hf, _, he⟩ := components P hd hW univ
  obtain ⟨u, hu, hv⟩ := weight_expansion (hf ())
    (fun w => g w - ZMod.cast (eval (fun _ => 0) P)) fun V => by rw [he, pt_eq, hg]
  by_contra! hcard
  let v (x y z : ZMod 3) (w : ℕ) := w * x + w.choose 2 * y + w.choose 3 * z
  obtain ⟨⟨n, L⟩, hmem, hz⟩ := (by unfold v; decide +kernel : ∀ x y z : ZMod 3,
      ∃ p ∈ ([(7, {4}), (15, {12}), (19, {16}), (28, {9, 10, 19, 28})] : List (ℕ × Finset ℕ)),
        ∀ w ∈ p.2, v x y z w = 0) (u 1) (u 2) (u 3)
  have ⟨hdet, hle⟩ := (by unfold Detects; decide +kernel :
      ∀ p ∈ ([(7, {4}), (15, {12}), (19, {16}), (28, {9, 10, 19, 28})] : List (ℕ × Finset ℕ)),
        Detects p.1 p.2 ∧ p.1 ≤ 28) _ hmem
  exact h.layers hq hdet (by rw [card_univ]; omega) fun V _ hm _ => by
    rw [hv V (hdet.1 _ hm)]
    simpa [v, sum_range_succ, hu, ((h ∅ (empty_subset _)).mpr rfl).2 ()] using hz _ hm

private def cubicValue (w : ℕ) : ZMod 6 := 3 * w + 5 * w.choose 2 + w.choose 3

private lemma cubic_witness [Fintype ι] (hc : Fintype.card ι ≤ 27) :
    ∃ P : MvPolynomial ι (ZMod 6), P.totalDegree ≤ 3 ∧ WeaklyRepresentsOR P ∧
      ∀ V : Finset ι, eval (pt V) P = cubicValue V.card := by
  let E := esymm ι (ZMod 6)
  let P := C 3 * E 1 + C 5 * E 2 + E 3
  have he (V : Finset ι) : eval (pt V) P = cubicValue V.card := by
    simp only [P, E, cubicValue, pt_eq, eval_add, eval_mul, eval_C, eval_esymm_indicator,
      Nat.choose_one_right]
  refine ⟨P, by unfold P E; total_degree [totalDegree_esymm_le ι (ZMod 6) 1,
    totalDegree_esymm_le ι (ZMod 6) 2, totalDegree_esymm_le ι (ZMod 6) 3], fun V hv => ?_, he⟩
  rw [← pt_eq, ← pt_empty, he, he, card_empty]
  exact (by decide +kernel : ∀ w : Fin 28, 0 < w.val → cubicValue w.val ≠ cubicValue 0)
    ⟨V.card, by have := (card_le_univ V).trans hc; omega⟩ (card_pos.mpr (nonempty_of_ne_empty hv))

/-- The exact arity cutoff for cubic weak OR modulo six when the Boolean values depend
only on Hamming weight. This permits arbitrary powers and an arbitrary constant term. -/
theorem exists_symmetric_weakOR_mod6_deg_three_iff (ι : Type*) [DecidableEq ι] [Fintype ι] :
    (∃ (P : MvPolynomial ι (ZMod 6)) (g : ℕ → ZMod 6),
      P.totalDegree ≤ 3 ∧ WeaklyRepresentsOR P ∧
      ∀ V : Finset ι, eval (fun i => if i ∈ V then 1 else 0) P = g V.card) ↔
      Fintype.card ι ≤ 27 :=
  ⟨fun ⟨P, g, hd, hW, hg⟩ =>
      card_le_of_weakOR_mod6_deg_three_of_symmetric_mod_three P hd hW
        (fun w => ZMod.cast (g w)) fun V => by rw [hg],
    fun hc => by
      obtain ⟨P, hd, hW, he⟩ := cubic_witness hc
      exact ⟨P, cubicValue, hd, hW, fun V => by rw [← pt_eq, he]⟩⟩

/-- Identifying two coordinates of the symmetric cubic gives a weak OR on 26 inputs
whose values already differ on two singleton inputs. -/
theorem exists_nonsymmetric_weakOR_mod6_deg_three :
    ∃ P : MvPolynomial (Fin 26) (ZMod 6), P.totalDegree ≤ 3 ∧ WeaklyRepresentsOR P ∧
      eval (fun i => if i = 0 then 1 else 0) P ≠ eval (fun i => if i = 1 then 1 else 0) P := by
  obtain ⟨P, hd, hW, he⟩ := cubic_witness (ι := Option (Fin 26)) (by simp)
  let f (i : Option (Fin 26)) : Fin 26 := i.getD 0
  refine ⟨rename f P, (totalDegree_rename_le f P).trans hd, fun V hv => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := nonempty_of_ne_empty hv
    rw [eval_rename, eval_rename]
    simpa [Function.comp_def] using hW (univ.filter fun i => f i ∈ V)
      (Nonempty.ne_empty ⟨some i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  · rw [eval_rename, eval_rename, Function.comp_def, Function.comp_def,
      show (fun i => if f i = 0 then (1 : ZMod 6) else 0) = pt {none, some 0} from
        funext fun | none => by simp [f, pt, bitVal] | some _ => by simp [f, pt, bitVal],
      show (fun i => if f i = 1 then (1 : ZMod 6) else 0) = pt {some 1} from
        funext fun | none => by simp [f, pt, bitVal] | some _ => by simp [f, pt, bitVal],
      he, he]
    decide

/-- `1 + X 0 ^ 2 + X 1 + X 2 + X 3 + X 4` is nonzero at the origin, has total degree 2, and
weakly represents `OR` on five coordinates over `ZMod 6`. -/
private example :
    let P : MvPolynomial (Fin 5) (ZMod 6) := 1 + X 0 ^ 2 + X 1 + X 2 + X 3 + X 4
    eval (fun _ => (0 : ZMod 6)) P ≠ 0 ∧ P.totalDegree = 2 ∧ WeaklyRepresentsOR P := by
  intro P
  have hdeg : P.totalDegree = 2 := by
    let Q : MvPolynomial (Fin 5) (ZMod 6) := 1 + X 1 + X 2 + X 3 + X 4
    have hQ : Q.totalDegree ≤ 1 := by unfold Q; total_degree
    have hP : P = Q + X 0 ^ 2 := by simp [P, Q, add_left_comm, add_comm]
    have hle : P.totalDegree ≤ 2 := by rw [hP]; total_degree
    have hrest : Q.coeff (Finsupp.single 0 2) = 0 :=
      coeff_eq_zero_of_totalDegree_lt (by
        have hsum : ∑ i ∈ (Finsupp.single (0 : Fin 5) 2).support,
            Finsupp.single (0 : Fin 5) 2 i = 2 := by simp
        omega)
    have hge : 2 ≤ P.totalDegree := by
      simpa using le_totalDegree (s := Finsupp.single (0 : Fin 5) 2) (mem_support_iff.mpr (by
        rw [hP, AddMonoidAlgebra.coeff_add, add_apply, hrest, zero_add, coeff_X_pow]
        simp only [↓reduceIte]
        decide))
    omega
  have h0 : eval (fun _ : Fin 5 => (0 : ZMod 6)) P = 1 := by simp [P]
  refine ⟨h0.symm ▸ (by decide : (1 : ZMod 6) ≠ 0), hdeg, fun V hV => ?_⟩
  have heval : eval (fun i => if i ∈ V then (1 : ZMod 6) else 0) P = 1 + (V.card : ZMod 6) := by
    have hsum : (V.card : ZMod 6) = ∑ i : Fin 5, if i ∈ V then (1 : ZMod 6) else 0 := by simp
    rw [Fin.sum_univ_five] at hsum
    simp only [P, eval_add, eval_pow, eval_X, map_one,
      show (if (0 : Fin 5) ∈ V then (1 : ZMod 6) else 0) ^ 2 =
        if (0 : Fin 5) ∈ V then 1 else 0 by split_ifs <;> decide, hsum]
    abel
  rw [heval, h0]
  exact fun hz => (by decide : ∀ W : Finset (Fin 5), W ≠ ∅ → (W.card : ZMod 6) ≠ 0) V hV
    (by simpa [add_left_inj] using hz)

/-- The zero polynomial takes the same value at the origin and at `{0}`. -/
private example : ¬ WeaklyRepresentsOR (0 : MvPolynomial (Fin 2) (ZMod 6)) := fun h =>
  h {0} (by simp) (by simp)

end Cslib.Circuits.Boolean.Mod6
