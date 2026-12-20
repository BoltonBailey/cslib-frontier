/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.FreimanCompression
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.LinearHash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composed Popular-to-Linear Hash

Formalizes `ComposedPopHash`, composing `PopularIntHash` (`FreimanCompression.lean`),
`LinearHashFamily` (`LinearHash.lean`), and random shifts from `shiftSet3 m` (shared across §4
Lemma 4.4 and §5 Lemmas 5.7–5.8 of [FischerPolakSchmidt2026]).

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.Seed`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.evalInner`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.eval`: composed hash bundle, seed space,
  and evaluations.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.eval_range`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.completeness`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.falsePositive_count_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.expected_bucket_le`: range, completeness,
  false-positive, and expected bucket-load bounds.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §4 (Lemma 4.4, pp. 22–23) and §5 (Lemmas 5.7–5.8,
  pp. 29–31).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset

/-- Composed popular-element integer hash `h_ω(x) = linearHash(h₁(σ, x)) + λ(x)` built from a
`PopularIntHash Δ c P` and a `LinearHashFamily h₁.bound m`. Shared across Section 4 (Lemma 4.4)
and Section 5 (Lemmas 5.7–5.8) of [FischerPolakSchmidt2026]. -/
structure ComposedPopHash (Δ : ℝ) (c m : ℕ) (P : Finset ℝ) where
  /-- Popular-to-integer hash from Lemma 3.9 (`FreimanCompression.lean`). -/
  popHash : PopularIntHash Δ c P
  /-- Almost-additive pairwise-independent linear hash from Lemma 3.11 (`LinearHash.lean`). -/
  linFam : LinearHashFamily popHash.bound m

/-- Finite seed space `(P → Fin 3) × (ZMod p × ZMod p) × (P → shiftSet3 m)` of a
`ComposedPopHash`. -/
abbrev ComposedPopHash.Seed {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) : Type :=
  (↥P → Fin 3) × (ZMod H.linFam.prime × ZMod H.linFam.prime) ×
    (↥P → ↥(shiftSet3 m))

noncomputable instance ComposedPopHash.instFintypeSeed {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) : Fintype H.Seed :=
  letI : NeZero H.linFam.prime := H.linFam.instNeZero
  inferInstance

instance ComposedPopHash.instNonemptySeed {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) : Nonempty H.Seed :=
  ⟨(fun _ => 0, (0, 0), fun _ => ⟨0, zero_mem_shiftSet3 m⟩)⟩

open Classical in
/-- Inner `PopularIntHash` evaluation `h₁(σ, x)` extended by `0` outside `P`. -/
@[expose] noncomputable def ComposedPopHash.evalInner {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (σ : ↥P → Fin 3) (x : ℝ) : ℤ :=
  H.popHash.base x + if hx : x ∈ P then ((σ ⟨x, hx⟩).val : ℤ) else 0

open Classical in
/-- Composed hash evaluation `h_ω(x) = linearHash(h₁(σ, x)) + λ(x)` on `P` (and `0` outside). -/
@[expose] noncomputable def ComposedPopHash.eval {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (ω : H.Seed) (x : ℝ) : ℤ :=
  match ω with
  | (σ, sd, lam) =>
    if hx : x ∈ P then H.linFam.eval sd (H.evalInner σ x) + (lam ⟨x, hx⟩).val else 0

private theorem ComposedPopHash.evalInner_of_mem {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (σ : ↥P → Fin 3) {x : ℝ} (hx : x ∈ P) :
    H.evalInner σ x = H.popHash.base x + ((σ ⟨x, hx⟩).val : ℤ) := by
  simp only [ComposedPopHash.evalInner, hx, ↓reduceDIte]

private theorem ComposedPopHash.eval_of_mem {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (σ : ↥P → Fin 3)
    (sd : ZMod H.linFam.prime × ZMod H.linFam.prime)
    (lam : ↥P → ↥(shiftSet3 m)) {x : ℝ} (hx : x ∈ P) :
    H.eval (σ, sd, lam) x =
      linearHash H.linFam.prime m sd (H.evalInner σ x) + (lam ⟨x, hx⟩).val := by
  simp only [ComposedPopHash.eval, LinearHashFamily.eval, hx, ↓reduceDIte]

private theorem ComposedPopHash.evalInner_abs_le {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (σ : ↥P → Fin 3) {x : ℝ} (hx : x ∈ P) :
    |H.evalInner σ x| ≤ (H.popHash.bound : ℤ) := by
  classical
  let σExt : ℝ → Fin 3 := fun u => if hu : u ∈ P then σ ⟨u, hu⟩ else 0
  simpa only [H.evalInner_of_mem σ hx, σExt, hx, ↓reduceDIte] using H.popHash.abs_le σExt x hx

/-- Averaging over the inner linear-hash seed lifts a uniform `≤ B * p ^ 2` bound to `H.Seed`. -/
private theorem ComposedPopHash.sum_seed_le_of_linSeed {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (f : H.Seed → ℕ) (B : ℕ)
    (hper : ∀ (σ : ↥P → Fin 3) (lam : ↥P → ↥(shiftSet3 m)),
      ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime, f (σ, sd, lam) ≤
        B * H.linFam.prime ^ 2) :
    ∑ ω : H.Seed, f ω ≤ B * Fintype.card H.Seed := by
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  have hsum : ∑ ω : H.Seed, f ω = ∑ σ : ↥P → Fin 3, ∑ lam : ↥P → ↥(shiftSet3 m),
      ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime, f (σ, sd, lam) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsum]
  refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun lam _ => hper σ lam).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ComposedPopHash.Seed,
    Fintype.card_prod, ZMod.card]
  ring

theorem ComposedPopHash.eval_range {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (hm : 1 ≤ m) (ω : H.Seed) {x : ℝ} (hx : x ∈ P) :
    H.eval ω x ∈ Finset.Icc (-(3 * m + 1 : ℤ)) (3 * m + 1) := by
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  rcases ω with ⟨σ, sd, lam⟩
  rw [H.eval_of_mem σ sd lam hx]
  have h1 := abs_le.mp <|
    linearHash_abs_le (p := H.linFam.prime) (m := m) (by omega) sd (H.evalInner σ x)
  have h2 := abs_le.mp <| shiftSet3_abs_le (lam ⟨x, hx⟩).property
  exact mem_Icc.mpr ⟨by linarith, by linarith⟩

/-- **Completeness of `ComposedPopHash`** (Lemmas 4.4(i), 5.7(i), 5.8(i)):
for any `x, y, z ∈ P` with `|x + y + z| ≤ Δ`, at least a `1 / (27 * 25 ^ 3)` fraction of seeds
`ω : H.Seed` satisfy `H.eval ω x + H.eval ω y + H.eval ω z = 0`. -/
theorem ComposedPopHash.completeness {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) {x y z : ℝ} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxyz : |x + y + z| ≤ Δ) :
    Fintype.card H.Seed ≤ (27 * 25 ^ 3) *
      #(Finset.univ.filter fun ω : H.Seed => H.eval ω x + H.eval ω y + H.eval ω z = 0) := by
  classical
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  set Gσ := Finset.univ.filter fun σ : ↥P → Fin 3 =>
    (H.popHash.base x + ((σ ⟨x, hx⟩).val : ℤ)) +
    (H.popHash.base y + ((σ ⟨y, hy⟩).val : ℤ)) +
    (H.popHash.base z + ((σ ⟨z, hz⟩).val : ℤ)) = 0
  set G := Finset.univ.filter fun ω : H.Seed => H.eval ω x + H.eval ω y + H.eval ω z = 0
  have hG_ge : ∑ σ ∈ Gσ, ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
      #(Finset.univ.filter fun lam : ↥P → ↥(shiftSet3 m) =>
        H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) ≤ #G := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine (Finset.sum_le_sum_of_subset (subset_univ Gσ)).trans_eq' <|
      Finset.sum_congr rfl fun σ _ => by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun sd _ => (Finset.card_filter _ _).symm
  have hsum_inner : #Gσ * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
      Fintype.card (↥P → ↥(shiftSet3 m)) ≤ 25 ^ 3 * #G := by
    have hstep : #Gσ * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
        Fintype.card (↥P → ↥(shiftSet3 m)) ≤
        ∑ σ ∈ Gσ, ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
          25 ^ 3 * #(Finset.univ.filter fun lam : ↥P → ↥(shiftSet3 m) =>
            H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) :=
      (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc] :
        _ = ∑ _σ ∈ Gσ, ∑ _sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
          Fintype.card (↥P → ↥(shiftSet3 m))).trans_le <|
        Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun sd _ => by
          have hsum1 : H.evalInner σ x + H.evalInner σ y + H.evalInner σ z = 0 := by
            simpa only [H.evalInner_of_mem σ hx, H.evalInner_of_mem σ hy,
              H.evalInner_of_mem σ hz] using (mem_filter.mp hσ).2
          simpa only [H.eval_of_mem σ sd _ hx, H.eval_of_mem σ sd _ hy,
            H.eval_of_mem σ sd _ hz] using card_shiftSet3_zero_sum_ge (p := H.linFam.prime)
              (m := m) sd (fun u : ↥P => H.evalInner σ u.val) ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hsum1
    simp only [← Finset.mul_sum] at hstep
    exact hstep.trans (Nat.mul_le_mul_left _ hG_ge)
  have hcard : Fintype.card H.Seed = Fintype.card (↥P → Fin 3) *
      (Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
        Fintype.card (↥P → ↥(shiftSet3 m))) := by
    simp only [ComposedPopHash.Seed]
    rw [Fintype.card_prod, Fintype.card_prod]
  rw [hcard]
  have h1 := Nat.mul_le_mul_right (Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
    Fintype.card (↥P → ↥(shiftSet3 m))) (H.popHash.completeness x hx y hy z hz hxyz)
  have h2 := Nat.mul_le_mul_left 27 hsum_inner
  nlinarith

/-- **False-positive probability bound for `ComposedPopHash`** (Lemmas 5.7(ii) and 5.8(ii) of
[FischerPolakSchmidt2026], pp. 29–31):
for any triple `x, y, z ∈ P` with `100 * Δ < |x + y + z|`, the fraction of seeds `ω : H.Seed`
yielding a false positive `H.eval ω x + H.eval ω y + H.eval ω z = 0` is at most `50 / m`. -/
theorem ComposedPopHash.falsePositive_count_le {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (hm : 1 ≤ m) {x y z : ℝ}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hfar : 100 * Δ < |x + y + z|) :
    m * #(Finset.univ.filter fun ω : H.Seed =>
      H.eval ω x + H.eval ω y + H.eval ω z = 0) ≤ 50 * Fintype.card H.Seed := by
  classical
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  have hrew : m * #(Finset.univ.filter fun ω : H.Seed =>
      H.eval ω x + H.eval ω y + H.eval ω z = 0) =
      ∑ ω : H.Seed, if H.eval ω x + H.eval ω y + H.eval ω z = 0 then m else 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  rw [hrew]
  refine H.sum_seed_le_of_linSeed _ 50 fun σ lam => ?_
  have hsum_ne : H.evalInner σ x + H.evalInner σ y + H.evalInner σ z ≠ 0 := fun hzero => by
    let σExt : ℝ → Fin 3 := fun u => if hu : u ∈ P then σ ⟨u, hu⟩ else 0
    have h100 := H.popHash.soundness σExt x hx y hy z hz (by
      simpa only [H.evalInner_of_mem σ hx, H.evalInner_of_mem σ hy, H.evalInner_of_mem σ hz,
        σExt, hx, hy, hz, ↓reduceDIte] using hzero)
    linarith
  set tgt : ℤ := -((lam ⟨x, hx⟩).val + (lam ⟨y, hy⟩).val + (lam ⟨z, hz⟩).val)
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  convert linearHash_triple_eq_const_le H.linFam.prime_isPrime H.linFam.four_mul_lt hm
    H.linFam.range_le (H.evalInner_abs_le σ hx) (H.evalInner_abs_le σ hy)
    (H.evalInner_abs_le σ hz) hsum_ne tgt using 3
  ext sd
  simp only [mem_filter, mem_univ, true_and, H.eval_of_mem σ sd lam hx,
    H.eval_of_mem σ sd lam hy, H.eval_of_mem σ sd lam hz, tgt]
  constructor <;> intro h <;> linarith

/-- **Expected bucket size under `ComposedPopHash`** (Lemma 4.4(ii), p. 22):
pulling `H` back through a modeling map `phi` with fiber size `≤ s` and `#popSet ≤ g * s` yields
average bucket load `≤ (65 * c + 4) * s` for every `a ∈ popSet`. -/
theorem ComposedPopHash.expected_bucket_le {Δ : ℝ} {g s c : ℕ} (hg : 1 ≤ g)
    {A P popSet : Finset ℝ} {phi : ℝ → ℝ} (H : ComposedPopHash Δ c g P)
    (hpop_sub : popSet ⊆ A) (hpop_img : ∀ a ∈ popSet, phi a ∈ P)
    (hpop_card : #popSet ≤ g * s)
    (hfiber : ∀ y ∈ P, #{a ∈ A | phi a = y} ≤ s)
    {a : ℝ} (ha : a ∈ popSet) :
    ∑ ω : H.Seed, #{b ∈ popSet | H.eval ω (phi b) = H.eval ω (phi a)} ≤
      (65 * c + 4) * s * Fintype.card H.Seed := by
  classical
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  have haP : phi a ∈ P := hpop_img a ha
  refine H.sum_seed_le_of_linSeed _ ((65 * c + 4) * s) fun σ lam => ?_
  set Ssame := popSet.filter fun b => H.evalInner σ (phi b) = H.evalInner σ (phi a)
  set Sdiff := popSet.filter fun b => H.evalInner σ (phi b) ≠ H.evalInner σ (phi a)
  have hsame_card : #Ssame ≤ 65 * c * s := by
    let σExt : ℝ → Fin 3 := fun x => if hx : x ∈ P then σ ⟨x, hx⟩ else 0
    set B₁ := P.filter fun y => H.popHash.base (phi a) + ((σExt (phi a)).val : ℤ) =
      H.popHash.base y + ((σExt y).val : ℤ)
    rw [Finset.card_eq_sum_card_fiberwise (f := phi) (t := B₁) fun b hb => by
      have hbP := hpop_img b (mem_filter.mp hb).1
      have heq := (mem_filter.mp hb).2
      simp only [H.evalInner_of_mem σ hbP, H.evalInner_of_mem σ haP] at heq
      exact mem_filter.mpr ⟨hbP, by simpa only [σExt, haP, hbP, ↓reduceDIte] using heq.symm⟩]
    exact (Finset.sum_le_card_nsmul B₁ _ s fun y hy => (card_le_card fun b hb =>
      mem_filter.mpr ⟨hpop_sub (mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩).trans
        (hfiber y (mem_filter.mp hy).1)).trans
      (by
        simpa only [smul_eq_mul] using
          Nat.mul_le_mul_right s (H.popHash.bucket_le σExt (phi a) haP))
  have hswap : ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
        #{b ∈ popSet | H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} =
      (∑ b ∈ Ssame, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
        H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)}) +
      (∑ b ∈ Sdiff, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
        H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)}) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not popSet
      (fun b => H.evalInner σ (phi b) = H.evalInner σ (phi a))]
  have hpart1 : ∑ b ∈ Ssame, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
        H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} ≤
      65 * c * s * H.linFam.prime ^ 2 :=
    (Finset.sum_le_card_nsmul Ssame _ (H.linFam.prime ^ 2) fun _ _ => (card_filter_le _ _).trans_eq
      (by simp only [card_univ, Fintype.card_prod, ZMod.card, sq])).trans <| by
        simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hsame_card
  have hpart2 : ∑ b ∈ Sdiff, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
        H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} ≤
      4 * s * H.linFam.prime ^ 2 := by
    have hmul : g * ∑ b ∈ Sdiff, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
          H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} ≤
        g * (4 * s * H.linFam.prime ^ 2) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_card_nsmul Sdiff _ (4 * H.linFam.prime ^ 2) fun b hb => ?_).trans
        (by
          rw [smul_eq_mul]
          exact (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hpop_card)).trans_eq (by ring))
      have hbP := hpop_img b (mem_filter.mp hb).1
      convert linearHash_sub_eq_const_le H.linFam.prime_isPrime H.linFam.four_mul_lt hg
        H.linFam.range_le (H.evalInner_abs_le σ hbP) (H.evalInner_abs_le σ haP)
        (mem_filter.mp hb).2 ((lam ⟨phi a, haP⟩).val - (lam ⟨phi b, hbP⟩).val) using 3
      ext sd
      simp only [mem_filter, mem_univ, true_and, H.eval_of_mem σ sd lam hbP,
        H.eval_of_mem σ sd lam haP]
      constructor <;> intro h <;> linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  linarith

end Cslib.Algorithms.ThreeSum.RealToInt
