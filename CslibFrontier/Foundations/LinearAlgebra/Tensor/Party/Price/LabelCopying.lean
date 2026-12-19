/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.CommonLabel
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Triangle

/-!
# Copying a matched label to a third leg in a spectral space

Given a `PartyTensor` whose legs `a` and `b` carry a matching `Fin q`-valued label on its support,
`appendLabel` appends a copy of that label to a target leg `c`. Tensor-powering
`PricedSpace.price_copyCommonLabel_le` eliminates the constant diagonal overhead and bounds the
price increase by `(S.delta {z a, z b, z c} - dist (z a) (z b)) * Real.log q`
(`SpectralSpace.price_appendLabel_delta_le`), and hence by the metric Gromov-product bound
`((dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2) * Real.log q`
(`SpectralSpace.price_appendLabel_le`) over any infinite field and arbitrary pseudometric space.

## Main definitions

* `Cslib.PartyTensor.appendLabel`: append a computed `Fin q`-valued label to one leg of a
  `PartyTensor`.

## Main results

* `Cslib.PartyTensor.appendLabel_le_mul_wire`: appending a leg-`a` label to leg `c` restricts from
  `t * wire K q a c`.
* `Cslib.PartyTensor.SpectralSpace.price_appendLabel_delta_le`: exact `S.delta`-form bound for
  copying a matched label from legs `a` and `b` to leg `c`.
* `Cslib.PartyTensor.SpectralSpace.price_appendLabel_le`: general matched-label copying inequality
  over any infinite field and pseudometric space.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum]
* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Section 2
-/

public section

namespace Cslib.PartyTensor

open Finset

/-- Append a `Fin q`-valued label determined by `f` onto leg `c` of a `PartyTensor`, leaving all
other legs with a trivial `Fin 1` factor. -/
@[expose] def appendLabel {K : Type*} [Zero K] {I : Type} [DecidableEq I]
    (t : PartyTensor K I) (c : I) (q : ℕ) (f : (∀ i, t.Index i) → Fin q) : PartyTensor K I where
  Index i := t.Index i × Fin (if i = c then q else 1)
  entry x :=
    if Fin.cast (ite_eq_left rfl) (x c).snd = f (fun i => (x i).fst) then
      t.entry (fun i => (x i).fst)
    else 0

private def freePairTensor (K : Type*) [One K] (I : Type) (Q : ℕ) : PartyTensor K I where
  Index _ := Fin Q × Fin Q
  entry _ := 1

/-- Appending a leg-`a` label onto leg `c` is a restriction of `t * wire K q a c`. -/
theorem appendLabel_le_mul_wire {K : Type*} [CommSemiring K] {I : Type}
    [Fintype I] [DecidableEq I] (t : PartyTensor K I) (a c : I) (q : ℕ)
    (hA : t.Index a → Fin q) :
    appendLabel t c q (fun x => hA (x a)) ≤ t * wire K q a c := by
  let wMap (i : I) (u : (appendLabel t c q fun x => hA (x a)).Index i) :
      (wire K q a c).Index i := fun j =>
    match j with
    | ⟨0, hj⟩ => hA ((show a = i from hj).symm ▸ u.fst)
    | ⟨1, hj⟩ => Fin.cast (ite_eq_left (show c = i from hj).symm) u.snd
  refine le_of_entry_eq (fun i u => (u.fst, wMap i u)) fun u => ?_
  rw [mul_entry]
  simp only [appendLabel, wire, push, unit]
  have h0 : wMap a (u a) ⟨0, rfl⟩ = hA (u a).fst := rfl
  have h1 : wMap c (u c) ⟨1, rfl⟩ = Fin.cast (ite_eq_left rfl) (u c).snd := rfl
  by_cases he : Fin.cast (ite_eq_left rfl) (u c).snd = hA (u a).fst
  · rw [ite_eq_left he, ite_eq_left (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h0, h1, he]), mul_one]
  · rw [ite_eq_right he, ite_eq_right (fun hall => he (h1.symm.trans ((hall 1 0).trans h0))),
      mul_zero]

private theorem prod_ite_mul_ite {K : Type*} [CommSemiring K] {m : ℕ}
    (v : Fin m → K) (p q : Fin m → Prop) {dp : ∀ k, Decidable (p k)}
    {w₁ w₂ : Prop} {dw₁ : Decidable w₁} {dw : Decidable ((∀ k, q k) ∧ w₂)}
    (h : ∀ k, v k ≠ 0 → (p k ↔ q k)) (hw : w₁ ↔ w₂) :
    (∏ k : Fin m, @ite K (p k) (dp k) (v k) 0) * (@ite K w₁ dw₁ 1 0) =
      @ite K ((∀ k, q k) ∧ w₂) dw (∏ k, v k) 0 := by
  classical
  by_cases hw₂ : w₂
  · rw [ite_eq_left (hw.mpr hw₂), mul_one]
    by_cases hq : ∀ k, q k
    · rw [ite_eq_left ⟨hq, hw₂⟩]
      exact Finset.prod_congr rfl fun k _ => if hv : v k = 0 then by rw [hv, ite_self]
        else ite_eq_left ((h k hv).mpr (hq k))
    · rw [ite_eq_right fun hall => hq hall.left]
      by_cases hnz : ∀ k, v k ≠ 0
      · obtain ⟨k, hk⟩ := not_forall.mp fun hp => hq fun k => (h k (hnz k)).mp (hp k)
        exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
      · obtain ⟨k, hk⟩ := not_forall.mp hnz
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [not_not.mp hk, ite_self])
  · rw [ite_eq_right fun h1 => hw₂ (hw.mp h1), mul_zero, ite_eq_right fun hall => hw₂ hall.right]

private theorem exists_appendLabel_entry_ne_zero {K : Type*} [CommSemiring K] {I : Type}
    [DecidableEq I] (t : PartyTensor K I) {y : ∀ i, t.Index i} (hy : t.entry y ≠ 0)
    (c : I) (q : ℕ) (f : (∀ i, t.Index i) → Fin q) :
    ∃ yApp : ∀ i, (appendLabel t c q f).Index i, (appendLabel t c q f).entry yApp ≠ 0 :=
  ⟨fun i => (y i, if hi : i = c then Fin.cast (ite_eq_left hi).symm (f y) else ⟨0, by simp [hi]⟩),
    by simpa [appendLabel, dite_eq_left rfl] using hy⟩

private theorem appendLabel_pow_mul_wire_le {K : Type*} [CommSemiring K] {I : Type}
    [Fintype I] [DecidableEq I] (t : PartyTensor K I) {a b : I} (hab : a ≠ b) (c : I)
    {q m : ℕ} (hq : 0 < q) (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b)) :
    let Q := q ^ m
    let eQ : (Fin m → Fin q) ≃ Fin Q := (Fintype.equivFin (Fin m → Fin q)).trans
      (finCongr (by simp [Q]))
    let s : PartyTensor K I := t ^ m * freePairTensor K I Q
    let keep : (∀ i, s.Index i) → Prop := fun x =>
      (x c).snd.snd = eQ (fun k => hB ((x b).fst k)) ∧ (x a).snd.fst = (x b).snd.fst
    (appendLabel t c q fun x => hA (x a)) ^ m * wire K Q a b ≤
      s.withEntry fun x => open Classical in if keep x then s.entry x else 0 := by
  classical
  intro Q eQ s keep
  have hQ : 0 < Q := Nat.pow_pos hq
  let wVal (i : I) (w : (wire K Q a b).Index i) : Fin Q :=
    if ha : a = i then w ⟨0, ha⟩ else if hb : b = i then w ⟨1, hb⟩ else ⟨0, hQ⟩
  let mapIdx (i : I) (u : ((appendLabel t c q fun x => hA (x a)) ^ m * wire K Q a b).Index i) :
      s.Index i :=
    (fun k => (u.fst k).fst,
      (wVal i u.snd,
        if hi : i = c then eQ (fun k => Fin.cast (ite_eq_left hi) (u.fst k).snd) else ⟨0, hQ⟩))
  refine le_of_entry_eq mapIdx fun u => ?_
  rw [mul_entry, withEntry_entry, mul_entry]
  simp only [wire, push, unit, freePairTensor, s, keep, mapIdx, ↓reduceDIte, mul_one,
    eQ.apply_eq_iff_eq, funext_iff]
  have hwa : wVal a (u a).snd = (u a).snd ⟨0, rfl⟩ := by simp [wVal]; rfl
  have hwb : wVal b (u b).snd = (u b).snd ⟨1, rfl⟩ := by simp [wVal, hab]; rfl
  change (∏ k : Fin m, if Fin.cast (ite_eq_left rfl) ((u c).fst k).snd = hA ((u a).fst k).fst
      then t.entry (fun i => ((u i).fst k).fst) else 0) * _ = _
  rw [hwa, hwb]
  exact prod_ite_mul_ite (fun k => t.entry (fun i => ((u i).fst k).fst)) _ _
    (fun k hk => by rw [hmatch _ hk])
    ⟨fun hall => hall 0 1, fun h01 i j => by fin_cases i <;> fin_cases j <;> simp [h01] <;> rfl⟩

private theorem price_appendLabel_pow_le {K X : Type*} [Field K] [Infinite K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
    {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) {y : ∀ i, t.Index i} (hy : t.entry y ≠ 0)
    (z : I → X) {a b : I} (hab : a ≠ b) (c : I) {q m : ℕ}
    (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b)) :
    (m : ℝ) * S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) +
      (m : ℝ) * (dist (z a) (z b) * Real.log q) ≤
    (m : ℝ) * S.toPricedSpace.price z t +
      S.delta {z a, z b, z c} * (Real.log 4 + (m : ℝ) * Real.log q) := by
  classical
  have hq : 0 < q := (hA (y a)).pos
  let Q := q ^ m
  have hQ : 0 < Q := Nat.pow_pos hq
  let eQ : (Fin m → Fin q) ≃ Fin Q := (Fintype.equivFin (Fin m → Fin q)).trans
    (finCongr (by simp [Q]))
  let s : PartyTensor K I := t ^ m * freePairTensor K I Q
  let π : Unit ⊕ Bool → I := Sum.elim (fun _ => a) (fun f => if f then c else b)
  let keep : (∀ i, s.Index i) → Prop := fun x =>
    (x c).snd.snd = eQ (fun k => hB ((x b).fst k)) ∧ (x a).snd.fst = (x b).snd.fst
  have hcopy := S.toPricedSpace.price_copyCommonLabel_le z s π
    (fun _ u => eQ (fun k => hA (u.fst k))) (fun _ u => u.snd.fst)
    (fun u => eQ (fun k => hB (u.fst k))) (fun u => u.snd.fst) (fun u => u.snd.snd)
    (fun x hx _ => congrArg eQ <| funext fun k =>
      hmatch _ (fun hz => left_ne_zero_of_mul hx (Finset.prod_eq_zero (Finset.mem_univ k) hz)))
    keep (fun x => by simp [keep, π])
  obtain ⟨yApp, hyApp⟩ := exists_appendLabel_entry_ne_zero t hy c q fun x => hA (x a)
  have hyAppPow : ((appendLabel t c q fun x => hA (x a)) ^ m).entry (fun i _ => yApp i) ≠ 0 :=
    (Finset.prod_ne_zero_iff (s := (Finset.univ : Finset (Fin m)))).mpr fun _ _ => hyApp
  have hyW : (wire K Q a b).entry (fun _ _ => ⟨0, hQ⟩) ≠ 0 := by simp [wire, push, unit]
  have hsNe : s.entry (fun i => (fun _ => y i, (⟨0, hQ⟩, ⟨0, hQ⟩))) ≠ 0 :=
    mul_ne_zero ((Finset.prod_ne_zero_iff (s := (Finset.univ : Finset (Fin m)))).mpr fun _ _ => hy)
      one_ne_zero
  let N := 2 * (Fintype.card Unit + 1) * (Q - 1) + 1
  have hN : 0 < N := Nat.zero_lt_succ _
  have hunitNe : (unit K (Unit ⊕ Bool) N).entry (fun _ => ⟨0, hN⟩) ≠ 0 := by simp [unit_entry]
  have hyLHS : ((appendLabel t c q fun x => hA (x a)) ^ m * wire K Q a b).entry
      (fun i => (fun _ => yApp i, fun _ => ⟨0, hQ⟩)) ≠ 0 := mul_ne_zero hyAppPow hyW
  have hL := (S.toPricedSpace.price_le_of_le z
    (appendLabel_pow_mul_wire_le (m := m) t hab c hq hA hB hmatch) hyLHS).trans hcopy
  rw [S.toPricedSpace.price_mul z hyAppPow hyW, S.toPricedSpace.price_pow,
    S.toPricedSpace_hasExactWirePrices.price_wire z a b hQ,
    S.toPricedSpace.price_mul z hsNe (push_entry_ne_zero π hunitNe),
    S.toPricedSpace.price_push] at hL
  have hunitPrice : S.toPricedSpace.price (z ∘ π) (unit K (Unit ⊕ Bool) N) =
      S.delta {z a, z b, z c} * Real.log N := by
    have himg : univ.image (z ∘ π) = {z a, z b, z c} := by
      ext w
      simp only [mem_image, mem_univ, true_and, Sum.exists, Bool.exists_bool, Function.comp_apply,
        π, mem_insert, mem_singleton]
      tauto
    change S.delta (univ.image (z ∘ π)) * Real.log (S.point (z ∘ π) (unit K (Unit ⊕ Bool) N)) = _
    rw [S.delta_mul_log_unit (z ∘ π) N hN, himg]
  have hsLe : S.toPricedSpace.price z s ≤ (m : ℝ) * S.toPricedSpace.price z t :=
    (S.toPricedSpace.price_le_of_le z
      (le_of_entry_eq (s := s) (t := t ^ m) (fun _ u => u.fst) (fun _ => mul_one _))
      hsNe).trans_eq (S.toPricedSpace.price_pow z t m)
  have hlogN : Real.log (N : ℝ) ≤ Real.log 4 + (m : ℝ) * Real.log q := by
    have hNle : (N : ℝ) ≤ 4 * (Q : ℝ) := by
      exact_mod_cast (by simp only [N, Fintype.card_unit]; omega : N ≤ 4 * Q)
    refine (Real.log_le_log (by exact_mod_cast hN) hNle).trans_eq ?_
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hQ.ne'), Nat.cast_pow, Real.log_pow]
  have hmulLog := mul_le_mul_of_nonneg_left hlogN (S.delta_nonneg {z a, z b, z c})
  rw [hunitPrice, show Real.log (Q : ℝ) = (m : ℝ) * Real.log q by simp [Q]] at hL
  linarith

/-- **Matched-label copying (`S.delta` form):** over any infinite field `K` and any
`SpectralSpace K X`, if legs `a` and `b` carry a matched `Fin q`-valued label on the support of a
nonzero tensor `t`, appending a copy onto leg `c` raises the price by at most
`(S.delta {z a, z b, z c} - dist (z a) (z b)) * Real.log q`. -/
theorem SpectralSpace.price_appendLabel_delta_le {K X : Type*} [Field K] [Infinite K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
    {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) (hne : ∃ y, t.entry y ≠ 0) (z : I → X) (a b c : I) {q : ℕ}
    (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b)) :
    S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) ≤
      S.toPricedSpace.price z t + (S.delta {z a, z b, z c} - dist (z a) (z b)) * Real.log q := by
  obtain ⟨y, hy⟩ := hne
  have hq : 0 < q := (hA (y a)).pos
  by_cases hab : a = b
  · subst hab
    obtain ⟨_, hyA⟩ := exists_appendLabel_entry_ne_zero t hy c q fun x => hA (x a)
    have hyW : (wire K q a c).entry (fun _ _ => ⟨0, hq⟩) ≠ 0 := by simp [wire, push, unit]
    have h := S.toPricedSpace.price_le_of_le z (appendLabel_le_mul_wire t a c q hA) hyA
    rw [S.toPricedSpace.price_mul z hy hyW,
      S.toPricedSpace_hasExactWirePrices.price_wire z a c hq] at h
    simpa only [Finset.insert_idem, S.delta_pair, dist_self, sub_zero] using h
  by_contra! hlt
  set E := S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) -
    S.toPricedSpace.price z t - (S.delta {z a, z b, z c} - dist (z a) (z b)) * Real.log q
  have hE : 0 < E := by dsimp [E]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (S.delta {z a, z b, z c} * Real.log 4 / E)
  have hmC : S.delta {z a, z b, z c} * Real.log 4 < (m : ℝ) * E := (div_lt_iff₀ hE).mp hm
  have hpow := price_appendLabel_pow_le S t hy z hab c hA hB hmatch (m := m)
  dsimp only [E] at hmC
  linarith

/-- **Matched-label copying inequality:** over any infinite field `K` and any `SpectralSpace K X`,
if legs `a` and `b` carry a matched `Fin q`-valued label on the support of a nonzero tensor `t`,
appending a copy of that label onto leg `c` raises the price by at most
`((dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2) * Real.log q`. -/
theorem SpectralSpace.price_appendLabel_le {K X : Type*} [Field K] [Infinite K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
    {I : Type} [Fintype I] [DecidableEq I]
    (t : PartyTensor K I) (hne : ∃ y, t.entry y ≠ 0) (z : I → X) (a b c : I) {q : ℕ}
    (hA : t.Index a → Fin q) (hB : t.Index b → Fin q)
    (hmatch : ∀ x, t.entry x ≠ 0 → hA (x a) = hB (x b)) :
    S.toPricedSpace.price z (appendLabel t c q fun x => hA (x a)) ≤
      S.toPricedSpace.price z t +
        ((dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2) * Real.log q := by
  have hq : 0 < q := let ⟨y, _⟩ := hne; (hA (y a)).pos
  have hstep := S.price_appendLabel_delta_le t hne z a b c hA hB hmatch
  have hdelta : S.delta {z a, z b, z c} ≤
      (dist (z a) (z b) + dist (z b) (z c) + dist (z a) (z c)) / 2 := by
    have ht := S.two_mul_delta_le_perimeter ![z a, z b, z c]
    have himg : (univ : Finset (Fin 3)).image ![z a, z b, z c] = {z a, z b, z c} := by
      rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]; simp
    rw [himg] at ht
    change 2 * S.delta {z a, z b, z c} ≤ dist (z a) (z c) + dist (z a) (z b) + dist (z b) (z c)
      at ht
    linarith
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hle := mul_le_mul_of_nonneg_right (show S.delta {z a, z b, z c} - dist (z a) (z b) ≤
    (dist (z a) (z c) + dist (z b) (z c) - dist (z a) (z b)) / 2 by linarith) hlogq
  linarith

end Cslib.PartyTensor
