/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Character
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Extending points of the spectrum along a padding

A *padding* `pad : S → T` of ordered commutative semirings (`Cslib.SemiringSpectrum.Padding`)
abstracts the embedding of tensors on old sites into tensors on more sites by adjoining trivial
legs at the new ones. It preserves `0`, `1`, products and the order in both directions, and is
subadditive. Its two remaining axioms say that a restriction of a padded element to a sum or to a
product with a padded factor splits accordingly.

Let `T` be ordered, with nonnegative elements, every nonzero element at least `1` and every element
below a natural number, and let `f : S →+* ℝ≥0` be monotone. Then a monotone `g : T →+* ℝ≥0` with
`g ∘ pad = f` and prescribed upper bounds `g (X i) ≤ p i` exists if and only if the bounds pass the
*product tests*: `f s ≤ ∏ p` whenever `pad s` is below a finite product of the `X i`, repetitions
allowed (`Cslib.SemiringSpectrum.Padding.extension_iff`). This is the ordinary case of the price
extension theorem of [OpenAI2026MatrixExponentNineFourths], in exponentiated form. The *assisted
cost* of `A : T` (`Cslib.SemiringSpectrum.assisted`) is the supremum of `f s ^ (1 / m)` over `m > 0`
and `pad s ≤ A ^ m`. It is the least value of an extension at `A`
(`Cslib.SemiringSpectrum.Padding.isLeast_assisted`), so the product tests can be stated with
assisted costs (`Cslib.SemiringSpectrum.Padding.assisted_extension_iff`).

The proof of the extension theorem follows the source. The supremum of `f s` over `pad s ≤ x` is
a monotone additive functional `M` on `T` extending `f` and satisfying the product tests up to a
constant. For a bound `p i < r` with `M` fixed, the functional
`u ↦ ∑ n, M (X i ^ n * u) / r ^ n` keeps every multiplicatively stable linear inequality of `M`
and adds `X i ≤ r`. Finitely many bounds are imposed one after another, and
`Cslib.SemiringSpectrum.exists_character_of_constraints` turns them into a character.

## Main definitions

* `Cslib.SemiringSpectrum.Padding`: paddings.
* `Cslib.SemiringSpectrum.assisted`: the assisted cost.
* `Cslib.SemiringSpectrum.StableLE`: multiplicatively stable linear inequalities between elements.

## Main results

* `Cslib.SemiringSpectrum.exists_character_of_products`: extracting a character from an additive
  functional with product bounds and lower/upper stability bounds.
* `Cslib.SemiringSpectrum.Padding.envelope`: additive padding envelope extending a monotone
  homomorphism.
* `Cslib.SemiringSpectrum.Padding.extension_iff_of_bounds` and
  `Cslib.SemiringSpectrum.Padding.extension_iff`: the extension test by products.
* `Cslib.SemiringSpectrum.Padding.exists_extension_of_bounds` and
  `Cslib.SemiringSpectrum.Padding.exists_extension`: extensions exist.
* `Cslib.SemiringSpectrum.Padding.exists_extension_of_slack_of_bounds` and
  `Cslib.SemiringSpectrum.Padding.exists_extension_of_slack`: finite tests with slack suffice.
* `Cslib.SemiringSpectrum.Padding.isLeast_assisted_of_bounds` and
  `Cslib.SemiringSpectrum.Padding.isLeast_assisted`: the assisted cost is the least value of an
  extension.
* `Cslib.SemiringSpectrum.Padding.assisted_apply_of_bounds` and
  `Cslib.SemiringSpectrum.Padding.assisted_apply`: assisted cost on padded elements.
* `Cslib.SemiringSpectrum.Padding.assisted_extension_iff_of_bounds` and
  `Cslib.SemiringSpectrum.Padding.assisted_extension_iff`: the extension test by assisted costs.

## References

* [OpenAI2026MatrixExponentNineFourths], §5.2, Equation (5.3) and Theorem 5.1, p. 16
* [OpenAI2026EuclideanSpectrum], §3.1, p. 11 (extensions keeping the values on tensors with
  trivial legs at the new party)
* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, modules
  `OAI.LinearAlgebra.MatrixExponent.Prices.Padding` and
  `OAI.LinearAlgebra.MatrixExponent.Prices.Tensor`
-/

public section

namespace Cslib.SemiringSpectrum

open scoped NNReal

/-- A *padding* `pad : S → T` of ordered commutative semirings: it preserves `0`, `1`, products
and the order in both directions, it is subadditive, and a restriction of a padded element to a
sum, or to a product with a padded factor, splits accordingly. The model is the embedding of
tensors on old sites into tensors on more sites by adjoining trivial legs at the new ones. -/
structure Padding {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder S]
    [PartialOrder T] (pad : S → T) : Prop where
  /-- Padding preserves zero. -/
  apply_zero : pad 0 = 0
  /-- Padding preserves one. -/
  apply_one : pad 1 = 1
  /-- Padding reflects and preserves the partial order. -/
  le_iff (s t : S) : pad s ≤ pad t ↔ s ≤ t
  /-- Padding preserves multiplication. -/
  apply_mul (s t : S) : pad (s * t) = pad s * pad t
  /-- Padding is subadditive. -/
  apply_add_le (s t : S) : pad (s + t) ≤ pad s + pad t
  /-- A padded element below a sum splits across the two summands. -/
  exists_of_le_add {s : S} {x y : T} :
    pad s ≤ x + y → ∃ a b, pad a ≤ x ∧ pad b ≤ y ∧ s ≤ a + b
  /-- A padded element below a product with a padded factor splits across the remaining factor. -/
  exists_of_le_mul {s a : S} {x : T} : pad s ≤ pad a * x → ∃ b, pad b ≤ x ∧ s ≤ a * b

/-- The *assisted cost* of `A` relative to `f` along `pad`: the supremum of `f s ^ (1 / m)` over
`m > 0` and the `s` with `pad s ≤ A ^ m` [OpenAI2026MatrixExponentNineFourths, §5.2,
Equation (5.3), p. 16]. -/
@[expose] noncomputable def assisted {S T : Type*} [CommSemiring S] [CommSemiring T]
    [PartialOrder T] (pad : S → T) (f : S →+* ℝ≥0) (A : T) : ℝ≥0 :=
  sSup {r | ∃ (m : ℕ) (s : S), 0 < m ∧ pad s ≤ A ^ m ∧ r = f s ^ (m : ℝ)⁻¹}

variable {S T ι : Type*} [CommSemiring S] [PartialOrder S] [CommSemiring T] [PartialOrder T]
  [IsOrderedRing T] (hzero : ∀ a : T, 0 ≤ a)

/-! ### Discounting a functional -/

/-- `M (a * u) ≤ c * M (b * u)` for every `u`, a multiplicatively stable linear bound. -/
@[expose] def StableLE {R : Type*} [Mul R] (M : R → ℝ) (a b : R) (c : ℝ) : Prop :=
  ∀ u, M (a * u) ≤ c * M (b * u)

/-- The product tests hold up to a constant. -/
private def ProductBound (X : ι → T) (p : ι → ℝ) (M : T → ℝ) : Prop :=
  ∃ K : ℝ, ∀ w : List ι, M (w.map X).prod ≤ K * (w.map p).prod

include hzero in
/-- Imposing one bound `X i ≤ r` above the tested value `p i`: the functional
`u ↦ ∑ n, M (X i ^ n * u) / r ^ n` keeps every stable inequality of `M`. -/
private theorem discount {X : ι → T} {p : ι → ℝ} {M : T →+ ℝ} (hm : Monotone M)
    (hpos : 0 < M 1) (hbound : ∀ x, ∃ c ≥ 0, StableLE M x 1 c) (hb : ProductBound X p M) (i : ι)
    {r : ℝ} (hi : 0 ≤ p i) (hr : p i < r) :
    ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
      StableLE N (X i) 1 r ∧ ∀ a b c, StableLE M a b c → StableLE N a b c := by
  obtain ⟨K, hK⟩ := hb
  have hr0 := hi.trans_lt hr
  let q := p i / r
  have hq : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hi hr0.le) ((div_lt_one hr0).mpr hr)
  let t (u : T) (n : ℕ) := M (X i ^ n * u) / r ^ n
  have ht (u : T) (n : ℕ) : 0 ≤ t u n :=
    div_nonneg (map_zero M ▸ hm (hzero _)) (pow_nonneg hr0.le n)
  have htest (w : List ι) (n : ℕ) :
      t (w.map X).prod n ≤ q ^ n * (K * (w.map p).prod) := by
    have h := hK (List.replicate n i ++ w)
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate] at h
    refine (div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)).trans_eq ?_
    dsimp only [q]
    rw [div_pow]
    ring
  have hs (u : T) : Summable (t u) := by
    obtain ⟨m, hm, hu⟩ := hbound u
    refine Summable.of_nonneg_of_le (ht u) (fun n => ?_) (hq.mul_right (K * m))
    have h := hu (X i ^ n)
    rw [mul_comm u, one_mul] at h
    have hn := htest [] n
    simp only [List.map_nil, List.prod_nil, mul_one] at hn
    calc t u n ≤ (m : ℝ) * M (X i ^ n) / r ^ n :=
          div_le_div_of_nonneg_right h (pow_nonneg hr0.le n)
      _ = t 1 n * m := by
          dsimp only [t]
          rw [mul_one]
          ring
      _ ≤ q ^ n * K * m := mul_le_mul_of_nonneg_right hn hm
      _ = _ := mul_assoc _ _ _
  let N : T →+ ℝ :=
    { toFun := fun u => ∑' n, t u n
      map_zero' := by simp [t]
      map_add' := fun u v => by
        rw [← (hs u).tsum_add (hs v)]
        exact tsum_congr (fun n => by simp only [t, mul_add, map_add, add_div]) }
  refine ⟨N, fun u v h => Summable.tsum_le_tsum (fun n =>
      div_le_div_of_nonneg_right (hm (mul_le_mul_of_nonneg_left h (hzero _)))
        (pow_nonneg hr0.le n)) (hs u) (hs v),
    hpos.trans_le (by simpa [N, t] using (hs 1).le_tsum 0 (fun n _ => ht 1 n)), ?_, ?_, ?_⟩
  · refine ⟨(∑' n : ℕ, q ^ n) * K, fun w => ?_⟩
    dsimp only [N, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [mul_assoc, ← tsum_mul_right]
    exact Summable.tsum_le_tsum (htest w) (hs _) (hq.mul_right _)
  · intro u
    rw [one_mul, mul_comm r, ← div_le_iff₀ hr0]
    dsimp only [N, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← tsum_div_const, (hs u).tsum_eq_zero_add]
    have shift (n : ℕ) : t (X i * u) n / r = t u (n + 1) := by
      simp only [t, pow_succ, div_div, mul_assoc]
    simp only [shift]
    exact le_add_of_nonneg_left (ht u 0)
  · intro a b c h u
    dsimp only [N, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (hs _) ((hs _).mul_left c)
    dsimp only [t]
    rw [mul_left_comm (X i ^ n) a, mul_left_comm (X i ^ n) b, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _) (pow_nonneg hr0.le n)

include hzero in
/-- Turn multiplicatively stable linear bounds and product tests on a monotone additive state into
a monotone semiring homomorphism `g : T →+* ℝ` preserving every stable bound. -/
theorem exists_character_of_products {X : ι → T} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (M : T →+ ℝ) (hm : Monotone M) (hm1 : 0 < M 1)
    (hb : ∃ K : ℝ, ∀ w : List ι, M (w.map X).prod ≤ K * (w.map p).prod)
    (hlower : ∀ x ≠ 0, ∃ c, StableLE M 1 x c)
    (hupper : ∀ x, ∃ c ≥ 0, StableLE M x 1 c) :
    ∃ g : T →+* ℝ, Monotone g ∧ (∀ i, g (X i) ≤ p i) ∧
      ∀ a b c, StableLE M a b c → g a ≤ c * g b := by
  classical
  let J := {t : T × T × ℝ // StableLE M t.1 t.2.1 t.2.2 ∨
    ∃ i, X i = t.1 ∧ 1 = t.2.1 ∧ p i < t.2.2}
  let A (j : J) := j.val.1
  let B (j : J) := j.val.2.1
  let C (j : J) := j.val.2.2
  have step (s : Finset J) :
      ∃ N : T →+ ℝ, Monotone N ∧ 0 < N 1 ∧ ProductBound X p N ∧
        (∀ a b c, StableLE M a b c → StableLE N a b c) ∧
        (∀ j ∈ s, StableLE N (A j) (B j) (C j)) := by
    induction s using Finset.induction with
    | empty => exact ⟨M, hm, hm1, hb, fun _ _ _ h => h, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨N, hn, hn1, hN_rest⟩ := ih
      obtain ⟨hN, keep, hs⟩ := hN_rest
      rcases j.property with h | ⟨i, ha, hb, hc⟩
      · refine ⟨N, hn, hn1, hN, keep, fun l hl =>
          (Finset.mem_insert.mp hl).elim (fun hlj => hlj ▸ keep _ _ _ h) (hs l)⟩
      · obtain ⟨R, hr, hr1, hR_rest⟩ :=
          discount hzero hn hn1 (fun x => by
            obtain ⟨c, hc, h⟩ := hupper x
            exact ⟨c, hc, keep _ _ _ h⟩) hN i (hp i) hc
        obtain ⟨hR, hj, preserve⟩ := hR_rest
        refine ⟨R, hr, hr1, hR, fun a b c h => preserve a b c (keep a b c h), fun l hl => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hl
        · simpa only [A, B, C, ← ha, ← hb] using hj
        · exact preserve _ _ _ (hs l hl)
  let fixed : Set J := {j | StableLE M (A j) (B j) (C j)}
  have hl (x : T) (hx : x ≠ 0) : ∃ j ∈ fixed, A j = 1 ∧ B j = x :=
    let ⟨c, hc⟩ := hlower x hx; ⟨⟨(1, x, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have hu (x : T) : ∃ j ∈ fixed, A j = x ∧ B j = 1 :=
    let ⟨c, _, hc⟩ := hupper x; ⟨⟨(x, 1, c), Or.inl hc⟩, hc, rfl, rfl⟩
  have norm (s : Finset J) : ∃ N : T →+ ℝ, N 1 = 1 ∧ Monotone N ∧
      ∀ j, j ∈ fixed ∨ j ∈ s → ∀ u, N (A j * u) ≤ C j * N (B j * u) := by
    obtain ⟨N, hn, hn1, hN_rest⟩ := step s
    obtain ⟨_, keep, hs⟩ := hN_rest
    let R : T →+ ℝ :=
      { toFun := fun x => N x / N 1
        map_zero' := by rw [map_zero, zero_div]
        map_add' := fun x y => by rw [map_add, add_div] }
    refine ⟨R, div_self hn1.ne', fun _ _ h => div_le_div_of_nonneg_right (hn h) hn1.le, ?_⟩
    intro j hj u
    dsimp only [R, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hj.elim (fun h => keep _ _ _ h) (hs j) u) hn1.le
  obtain ⟨g, hg, h⟩ := exists_character_of_constraints hzero A B C fixed hl hu norm
  refine ⟨g, hg, ?_, fun a b c hab => h ⟨(a, b, c), Or.inl hab⟩⟩
  intro i
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hl := h ⟨(X i, 1, r), Or.inr ⟨i, rfl, rfl, hr⟩⟩
  simpa only [A, B, C, map_one, mul_one] using hl

/-! ### The envelope of a padding -/

variable {pad : S → T}

omit [IsOrderedRing T] in
private theorem Padding.f_le_sum_of_pad_le {hp : Padding pad} (f : S →+* ℝ) (hf : Monotone f)
    {n : ℕ} (a : Fin n → S) {s : S} (h : pad s ≤ ∑ k, pad (a k)) : f s ≤ ∑ k, f (a k) := by
  induction n generalizing s with
  | zero =>
    rw [Fin.sum_univ_zero, ← hp.apply_zero, hp.le_iff] at h
    simpa using hf h
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h ⊢
    obtain ⟨u, v, hu, hv, hle⟩ := hp.exists_of_le_add h
    exact (hf hle).trans (by rw [map_add]; exact add_le_add (hf ((hp.le_iff _ _).1 hu)) (ih _ hv))

include hzero in
/-- The supremum of `f s` over `pad s ≤ x` is a monotone additive functional extending `f`
whenever every element of `T` is bounded above by a finite sum of padded elements. -/
theorem Padding.envelope (hp : Padding pad)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k))
    (f : S →+* ℝ) (hf : Monotone f) :
    ∃ M : T →+ ℝ, M 1 = 1 ∧ Monotone M ∧
      (∀ s x, M (pad s * x) = f s * M x) ∧
      (∀ x r, M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r) := by
  let V (x : T) : Set ℝ := {r | ∃ s, pad s ≤ x ∧ f s = r}
  let M (x : T) := sSup (V x)
  have hn (x : T) : (V x).Nonempty :=
    ⟨f 0, 0, hp.apply_zero.symm ▸ hzero x, rfl⟩
  have hbd (x : T) : BddAbove (V x) := by
    obtain ⟨n, a, hx⟩ := hupper x
    refine ⟨∑ k, f (a k), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Padding.f_le_sum_of_pad_le (hp := hp) f hf a (hs.trans hx)
  have lo (x : T) (s : S) (hs : pad s ≤ x) : f s ≤ M x :=
    le_csSup (hbd x) ⟨s, hs, rfl⟩
  have hi (x : T) (r : ℝ) : M x ≤ r ↔ ∀ s, pad s ≤ x → f s ≤ r := by
    refine ⟨fun h s hs => (lo x s hs).trans h, fun h => csSup_le (hn x) ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have mono : Monotone M := fun x y h => (hi x _).mpr fun s hs => lo y s (hs.trans h)
  have old (s : S) : M (pad s) = f s :=
    le_antisymm ((hi _ _).mpr fun a ha => hf ((hp.le_iff _ _).mp ha)) (lo _ s le_rfl)
  have zero : M 0 = 0 := by rw [← hp.apply_zero, old, map_zero]
  have one : M 1 = 1 := by rw [← hp.apply_one, old, map_one]
  have hsum (x y : T) : M (x + y) = M x + M y := le_antisymm
    ((hi _ _).mpr fun s hs =>
      let ⟨a, b, ha, hb, h⟩ := hp.exists_of_le_add hs
      (hf h).trans (map_add f a b ▸ add_le_add (lo x a ha) (lo y b hb)))
    (le_sub_iff_add_le.mp ((hi x _).mpr fun a ha => le_sub_comm.mp ((hi y _).mpr fun b hb => by
      rw [le_sub_iff_add_le', ← map_add]
      exact lo _ _ ((hp.apply_add_le _ _).trans (add_le_add ha hb)))))
  refine ⟨{ toFun := M, map_zero' := zero, map_add' := hsum }, one, mono, ?_, hi⟩
  intro s x
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hs : 0 ≤ f s := old s ▸ zero ▸ mono (hzero _)
  apply le_antisymm
  · refine (hi _ _).mpr fun a ha => ?_
    obtain ⟨b, hb, hab⟩ := hp.exists_of_le_mul ha
    exact (hf hab).trans (map_mul f s b ▸ mul_le_mul_of_nonneg_left (lo x b hb) hs)
  · rcases hs.eq_or_lt with hz | hs
    · rw [← hz, zero_mul, ← zero]
      exact mono (hzero _)
    · rw [mul_comm, ← le_div_iff₀ hs]
      refine (hi x _).mpr fun b hb => ?_
      rw [le_div_iff₀ hs, mul_comm, ← map_mul]
      exact lo _ _ (hp.apply_mul s b ▸ mul_le_mul_of_nonneg_left hb (hzero _))

/-! ### The extension test -/

include hzero in
/-- Generalized real-valued extension test for a padding when every nonzero element dominates a
padded element of positive `f`-value and every element is dominated by a finite sum of padded
elements. -/
private theorem Padding.extension_iff_real_of_bounds (hp : Padding pad)
    (f : S →+* ℝ) (hf : Monotone f)
    (hlower : ∀ x : T, x ≠ 0 → ∃ s : S, pad s ≤ x ∧ 0 < f s)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k))
    (X : ι → T) (p : ι → ℝ) :
    (∃ g : T →+* ℝ, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List ι, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w s h
    have hn (x : T) : 0 ≤ g x := map_zero g ▸ hg (hzero _)
    have ht (w : List ι) : g (w.map X).prod ≤ (w.map p).prod := by
      induction w with
      | nil => simp
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_le_mul (hu i) ih (hn _) ((hn _).trans (hu i))
    exact (he s ▸ hg h).trans (ht w)
  · intro h
    obtain ⟨M, h1, hm, he, hu⟩ := hp.envelope hzero hupper f hf
    have hb : ProductBound X p M :=
      ⟨1, fun w => by rw [one_mul]; exact (hu _ _).mpr (h w)⟩
    have hn (i : ι) : 0 ≤ p i := by
      simpa using h [i] 0 (by rw [hp.apply_zero]; exact hzero _)
    have hlow (x : T) (hx : x ≠ 0) : ∃ c, StableLE M 1 x c := by
      obtain ⟨s, hs, hfs⟩ := hlower x hx
      refine ⟨(f s)⁻¹, fun u => ?_⟩
      have hm' := hm (mul_le_mul_of_nonneg_right hs (hzero u))
      rw [he] at hm'
      rwa [one_mul, ← div_eq_inv_mul, le_div_iff₀' hfs]
    have hup (x : T) : ∃ c ≥ 0, StableLE M x 1 c := by
      obtain ⟨n, a, ha⟩ := hupper x
      have hf0 (k) : 0 ≤ f (a k) :=
        map_zero f ▸ hf ((hp.le_iff 0 (a k)).1 (hp.apply_zero.symm ▸ hzero _))
      refine ⟨∑ k, f (a k), Finset.sum_nonneg fun k _ => hf0 k, fun u => ?_⟩
      have hm' := hm (mul_le_mul_of_nonneg_right ha (hzero u))
      rw [Finset.sum_mul, map_sum] at hm'
      simpa only [one_mul, he, Finset.sum_mul] using hm'
    obtain ⟨g, hg, hb, hs⟩ :=
      exists_character_of_products hzero hn M hm (h1 ▸ zero_lt_one) hb hlow hup
    refine ⟨g, hg, fun s => le_antisymm ?_ ?_, hb⟩
    · simpa using hs (pad s) 1 (f s) (fun u => by rw [one_mul, he])
    · rcases le_or_gt (f s) 0 with h | h
      · exact h.trans (map_zero g ▸ hg (hzero _))
      · have hl := hs 1 (pad s) (f s)⁻¹ (fun u => by
          rw [one_mul, he, inv_mul_cancel_left₀ h.ne'])
        rwa [map_one, le_inv_mul_iff₀ h, mul_one] at hl

include hzero in
/-- **Generalized price extension test** for a padding into an ordered commutative semiring
where every nonzero element dominates a padded element of positive `f`-value and every element
is bounded above by a finite sum of padded elements (such as integral tensor classes). -/
theorem Padding.extension_iff_of_bounds (hp : Padding pad)
    (f : S →+* ℝ≥0) (hf : Monotone f)
    (hlower : ∀ x : T, x ≠ 0 → ∃ s : S, pad s ≤ x ∧ 0 < f s)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k))
    (X : ι → T) (p : ι → ℝ≥0) :
    (∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List ι, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod := by
  have key := hp.extension_iff_real_of_bounds hzero (NNReal.toRealHom.comp f)
    (fun _ _ h => NNReal.coe_le_coe.2 (hf h))
    (fun x hx => let ⟨s, hs, hfs⟩ := hlower x hx; ⟨s, hs, NNReal.coe_pos.2 hfs⟩)
    hupper X (fun i => p i)
  simp only [RingHom.comp_apply, NNReal.coe_toRealHom] at key
  have hprod (w : List ι) : ((w.map p).prod : ℝ) = (w.map fun i => (p i : ℝ)).prod := by
    rw [NNReal.coe_list_prod, List.map_map]
    rfl
  rw [show (∀ w : List ι, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod) ↔
      ∀ w : List ι, ∀ s, pad s ≤ (w.map X).prod → (f s : ℝ) ≤ (w.map fun i => (p i : ℝ)).prod by
    simp only [← hprod, NNReal.coe_le_coe], ← key]
  constructor
  · rintro ⟨g, hg, he, hu⟩
    exact ⟨NNReal.toRealHom.comp g, fun a b h => NNReal.coe_le_coe.2 (hg h),
      fun s => congrArg NNReal.toReal (he s), fun i => NNReal.coe_le_coe.2 (hu i)⟩
  · rintro ⟨g, hg, he, hu⟩
    exact ⟨toNNReal g fun x => by simpa using hg (hzero x), fun a b h => hg h,
      fun s => NNReal.eq (he s), hu⟩

include hzero in
/-- Every monotone `f : S →+* ℝ≥0` extends along a padding under generalized lower/upper bounds. -/
theorem Padding.exists_extension_of_bounds (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f)
    (hlower : ∀ x : T, x ≠ 0 → ∃ s : S, pad s ≤ x ∧ 0 < f s)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k)) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ s, g (pad s) = f s := by
  obtain ⟨g, hg, he, -⟩ := (hp.extension_iff_of_bounds hzero f hf hlower hupper
    (fun i : Empty => i.elim) (fun i => i.elim)).mpr fun w s h => by
      cases w with
      | nil =>
        rw [List.map_nil, List.prod_nil, ← hp.apply_one, hp.le_iff] at h
        simpa using hf h
      | cons i _ => exact i.elim
  exact ⟨g, hg, he⟩

include hzero in
/-- **Finite tests with slack suffice** under generalized lower/upper bounds. -/
theorem Padding.exists_extension_of_slack_of_bounds (hp : Padding pad) (f : S →+* ℝ≥0)
    (hf : Monotone f)
    (hlower : ∀ x : T, x ≠ 0 → ∃ s : S, pad s ≤ x ∧ 0 < f s)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k))
    (X : ι → T) (p : ι → ℝ≥0)
    (h : ∀ (L : Finset ι) (ε : ℝ≥0), 0 < ε → ∃ g : T →+* ℝ≥0, Monotone g ∧
      (∀ s, g (pad s) = f s) ∧ ∀ i ∈ L, g (X i) ≤ p i + ε) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ ∀ i, g (X i) ≤ p i := by
  classical
  refine (hp.extension_iff_of_bounds hzero f hf hlower hupper X p).2 fun w s hs => ?_
  have hm (ε : ℝ≥0) (hε : 0 < ε) : f s ≤ (w.map fun i => p i + ε).prod := by
    obtain ⟨g, hg, he, hb⟩ := h w.toFinset ε hε
    rw [← he]
    refine (hg hs).trans ?_
    rw [map_list_prod, List.map_map]
    exact List.prod_le_prod fun i hi => hb i (List.mem_toFinset.2 hi)
  have hc (w : List ι) : Continuous fun ε : ℝ≥0 => (w.map fun i => p i + ε).prod := by
    induction w with
    | nil => simpa using continuous_const
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_const.add continuous_id).mul ih
  have hl := ge_of_tendsto ((hc w).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) hm)
  simpa using hl

include hzero in
/-- The assisted cost is the least value at `A` of a monotone `g : T →+* ℝ≥0` with `g ∘ pad = f`
under generalized lower/upper bounds. -/
theorem Padding.isLeast_assisted_of_bounds (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f)
    (hlower : ∀ x : T, x ≠ 0 → ∃ s : S, pad s ≤ x ∧ 0 < f s)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k)) (A : T) :
    IsLeast {r | ∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ g A = r}
      (assisted pad f A) := by
  let V : Set ℝ≥0 := {r | ∃ (m : ℕ) (s : S), 0 < m ∧ pad s ≤ A ^ m ∧ r = f s ^ (m : ℝ)⁻¹}
  have hv : 0 ∈ V := ⟨1, 0, one_pos, by rw [hp.apply_zero]; exact hzero _, by simp⟩
  have upper (g : T →+* ℝ≥0) (hg : Monotone g) (he : ∀ s, g (pad s) = f s) :
      g A ∈ upperBounds V := by
    rintro _ ⟨m, s, hm, hs, rfl⟩
    rw [NNReal.rpow_inv_le_iff (Nat.cast_pos.mpr hm), NNReal.rpow_natCast, ← map_pow, ← he]
    exact hg hs
  have hb : BddAbove V :=
    let ⟨g, hg, he⟩ := hp.exists_extension_of_bounds hzero f hf hlower hupper
    ⟨g A, upper g hg he⟩
  have lower (g : T →+* ℝ≥0) (hg : Monotone g) (he : ∀ s, g (pad s) = f s) :
      assisted pad f A ≤ g A := csSup_le ⟨0, hv⟩ (upper g hg he)
  have test (m : ℕ) (s : S) (h : pad s ≤ A ^ m) : f s ≤ assisted pad f A ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero, ← hp.apply_one, hp.le_iff] at h
      simpa using hf h
    · rw [← NNReal.rpow_natCast, ← NNReal.rpow_inv_le_iff (Nat.cast_pos.mpr hm)]
      exact le_csSup hb ⟨m, s, hm, h, rfl⟩
  obtain ⟨g, hg, he, hA⟩ := (hp.extension_iff_of_bounds hzero f hf hlower hupper
    (fun _ : Unit => A) (fun _ => assisted pad f A)).mpr fun w s h => by
      simp only [List.map_const', List.prod_replicate] at h ⊢
      exact test _ s h
  refine ⟨⟨g, hg, he, le_antisymm (hA ()) (lower g hg he)⟩, ?_⟩
  rintro _ ⟨g', hg', he', rfl⟩
  exact lower g' hg' he'

include hzero in
/-- The assisted cost of a padded element is its value under generalized lower/upper bounds. -/
theorem Padding.assisted_apply_of_bounds (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f)
    (hlower : ∀ x : T, x ≠ 0 → ∃ s : S, pad s ≤ x ∧ 0 < f s)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k)) (s : S) :
    assisted pad f (pad s) = f s := by
  obtain ⟨g, hg, he⟩ := hp.exists_extension_of_bounds hzero f hf hlower hupper
  refine (hp.isLeast_assisted_of_bounds hzero f hf hlower hupper (pad s)).unique
    ⟨⟨g, hg, he, he s⟩, ?_⟩
  rintro _ ⟨g', -, he', rfl⟩
  exact (he' s).ge

include hzero in
/-- **The price extension test by assisted costs** under generalized lower/upper bounds. -/
theorem Padding.assisted_extension_iff_of_bounds (hp : Padding pad) (f : S →+* ℝ≥0)
    (hf : Monotone f)
    (hlower : ∀ x : T, x ≠ 0 → ∃ s : S, pad s ≤ x ∧ 0 < f s)
    (hupper : ∀ x : T, ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k))
    (X : ι → T) (p : ι → ℝ≥0) :
    (∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List ι, assisted pad f (w.map X).prod ≤ (w.map p).prod := by
  constructor
  · rintro ⟨g, hg, he, hu⟩ w
    refine ((hp.isLeast_assisted_of_bounds hzero f hf hlower hupper _).2 ⟨g, hg, he, rfl⟩).trans ?_
    rw [map_list_prod, List.map_map]
    exact List.prod_le_prod fun i _ => hu i
  · intro h
    refine (hp.extension_iff_of_bounds hzero f hf hlower hupper X p).mpr fun w s hs => ?_
    obtain ⟨g, hg, he, hA⟩ :=
      (hp.isLeast_assisted_of_bounds hzero f hf hlower hupper (w.map X).prod).1
    exact ((he s).symm.trans_le (hg hs)).trans (hA.trans_le (h w))

variable (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a) (hbound : ∀ a : T, ∃ n : ℕ, a ≤ n)

omit [IsOrderedRing T] in
private theorem Padding.lower_of_unit (hp : Padding pad) (f : S →+* ℝ≥0)
    (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a) (x : T) (hx : x ≠ 0) :
    ∃ s : S, pad s ≤ x ∧ 0 < f s :=
  ⟨1, hp.apply_one.symm ▸ hunit x hx, by simp⟩

omit [IsOrderedRing T] in
private theorem Padding.upper_of_bound (hp : Padding pad) (hbound : ∀ a : T, ∃ n : ℕ, a ≤ n)
    (x : T) : ∃ (n : ℕ) (a : Fin n → S), x ≤ ∑ k, pad (a k) := by
  obtain ⟨n, hn⟩ := hbound x
  refine ⟨n, fun _ => 1, hn.trans ?_⟩
  simp [hp.apply_one]

include hzero hunit hbound in
/-- **The price extension test** [OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16,
the ordinary case in exponentiated form].
Let `pad : S → T` be a padding into an ordered commutative semiring with nonnegative elements,
in which every nonzero element is at least `1` and every element is below a natural number, and
let `f : S →+* ℝ≥0` be monotone. A monotone `g : T →+* ℝ≥0` with `g ∘ pad = f` and
`g (X i) ≤ p i` for every `i` exists if and only if `f s ≤ ∏ p` whenever `pad s` is below a finite
product of the `X i`, repetitions allowed. -/
theorem Padding.extension_iff (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f)
    (X : ι → T) (p : ι → ℝ≥0) :
    (∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List ι, ∀ s, pad s ≤ (w.map X).prod → f s ≤ (w.map p).prod :=
  hp.extension_iff_of_bounds hzero f hf (hp.lower_of_unit f hunit) (hp.upper_of_bound hbound) X p

include hzero hunit hbound in
/-- Every monotone `f : S →+* ℝ≥0` extends along a padding: some monotone `g : T →+* ℝ≥0` has
`g ∘ pad = f` [OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16, with no bounds]. -/
theorem Padding.exists_extension (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ s, g (pad s) = f s :=
  hp.exists_extension_of_bounds hzero f hf (hp.lower_of_unit f hunit) (hp.upper_of_bound hbound)

include hzero hunit hbound in
/-- **Finite tests with slack suffice.** If every finite subfamily of the bounds, each relaxed by
any `ε > 0`, is attained by an extension of `f`, then the bounds themselves are attained by one
extension of `f`. -/
theorem Padding.exists_extension_of_slack (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f)
    (X : ι → T) (p : ι → ℝ≥0)
    (h : ∀ (L : Finset ι) (ε : ℝ≥0), 0 < ε → ∃ g : T →+* ℝ≥0, Monotone g ∧
      (∀ s, g (pad s) = f s) ∧ ∀ i ∈ L, g (X i) ≤ p i + ε) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ ∀ i, g (X i) ≤ p i :=
  hp.exists_extension_of_slack_of_bounds hzero f hf (hp.lower_of_unit f hunit)
    (hp.upper_of_bound hbound) X p h

include hzero hunit hbound in
/-- The assisted cost is the least value at `A` of a monotone `g : T →+* ℝ≥0` with
`g ∘ pad = f` [OpenAI2026MatrixExponentNineFourths, §5.2, Theorem 5.1, p. 16]. -/
theorem Padding.isLeast_assisted (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f) (A : T) :
    IsLeast {r | ∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ g A = r}
      (assisted pad f A) :=
  hp.isLeast_assisted_of_bounds hzero f hf (hp.lower_of_unit f hunit)
    (hp.upper_of_bound hbound) A

include hzero hunit hbound in
/-- The assisted cost of a padded element is its value. -/
theorem Padding.assisted_apply (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f) (s : S) :
    assisted pad f (pad s) = f s :=
  hp.assisted_apply_of_bounds hzero f hf (hp.lower_of_unit f hunit) (hp.upper_of_bound hbound) s

include hzero hunit hbound in
/-- **The price extension test by assisted costs** [OpenAI2026MatrixExponentNineFourths, §5.2,
Theorem 5.1, p. 16]: under the hypotheses of `Cslib.SemiringSpectrum.Padding.extension_iff`, the
bounds `g (X i) ≤ p i` are attained by one extension of `f` if and only if the assisted cost of
every finite product of the `X i` is at most the product of the bounds. -/
theorem Padding.assisted_extension_iff (hp : Padding pad) (f : S →+* ℝ≥0) (hf : Monotone f)
    (X : ι → T) (p : ι → ℝ≥0) :
    (∃ g : T →+* ℝ≥0, Monotone g ∧ (∀ s, g (pad s) = f s) ∧ (∀ i, g (X i) ≤ p i)) ↔
      ∀ w : List ι, assisted pad f (w.map X).prod ≤ (w.map p).prod :=
  hp.assisted_extension_iff_of_bounds hzero f hf (hp.lower_of_unit f hunit)
    (hp.upper_of_bound hbound) X p

end Cslib.SemiringSpectrum
