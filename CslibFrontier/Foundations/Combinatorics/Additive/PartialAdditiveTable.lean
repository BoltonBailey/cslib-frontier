/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Combinatorics.Additive.GreedySumset
import CslibFrontier.Foundations.Combinatorics.Additive.FourTriangleTransfer
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Ring

/-!
# Induced matchings after arbitrary edge deletions from an addition table

The original result `Cslib.AdditiveTable.partial_table` transfers an induced matching
in a full prime-field addition table to a large induced matching in any partial one.
The scale of the full table depends on the ratio of edge count to vertex cover size.
The corollary `Cslib.AdditiveTable.partial_table_pow` transfers any rational loss
exponent `a / b` with explicit constants. Both statements are finite and neither
assumes an asymptotic estimate for the full table.

Delete high-degree vertices while controlling the loss in cover size. Map the residual
table linearly to a smaller space, isolating many edges from every incident competitor
with the same image. A translated template rules out all other competitors. Since only
vertices were deleted in the first step, the resulting matching is induced relative
to the original partial table.
-/

open Finset Matrix

namespace Cslib.AdditiveTable

private theorem step {b t m K : ℕ} (hk : 0 < K)
    (h : b * (m + 1) + K * t ≤ t * (m + 1)) :
    b * (m + 1) ^ K ≤ t * m ^ K := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one] at h ⊢
  have hpow := Nat.sub_le_iff_le_add.mp (Nat.succ_pow_sub_pow_le m j)
  refine Nat.le_of_add_le_add_right (b := (j + 1) * t * (m + 1) ^ j) ?_
  calc
    _ = (b * (m + 1) + (j + 1) * t) * (m + 1) ^ j := by ring
    _ ≤ t * (m + 1) ^ (j + 1) :=
      (Nat.mul_le_mul_right _ h).trans_eq (by rw [mul_assoc, ← pow_succ'])
    _ ≤ _ := (Nat.mul_le_mul_left _ hpow).trans_eq (by ring)

/-- From a lower bound on vertex cover, obtain a residual hypergraph with controlled
maximum degree. Deleting a vertex above the threshold decreases the edge count
at least as fast as the Kth power of the residual cover bound. -/
private theorem regular {X : Type*} [DecidableEq X] (H : Finset (Fin 3 → X)) (m K : ℕ)
    (hm : 0 < m) (hk : 0 < K)
    (hc : ∀ S : Finset (Fin 3 × X), #S < m → ∃ e ∈ H, ∀ v, (v, e v) ∉ S) :
    ∃ (S : Finset (Fin 3 × X)) (u : ℕ),
      let F := H.filter fun e => ∀ v, (v, e v) ∉ S
      0 < u ∧ u ≤ m ∧ u ≤ #F ∧ #F * m ^ K ≤ #H * u ^ K ∧
      ∀ v x, #{e ∈ F | e v = x} * u ≤ K * #F := by
  classical
  induction m generalizing H with
  | zero => omega
  | succ m ih =>
    by_cases h : ∀ v x, #{e ∈ H | e v = x} * (m + 1) ≤ K * #H
    · refine ⟨∅, m + 1, ?_⟩
      have hcard : m + 1 ≤ #H := by_contra fun hs => by
        obtain ⟨e, he, he'⟩ := hc (H.image fun e => (0, e 0)) (card_image_le.trans_lt (by omega))
        exact he' 0 (mem_image_of_mem _ he)
      simpa only [notMem_empty, not_false_eq_true, implies_true, filter_true] using
        ⟨hm, le_rfl, hcard, le_rfl, h⟩
    obtain ⟨v, x, hd⟩ := not_forall.mp h |>.imp fun _ hv => not_forall.mp hv
    have hdeg := lt_of_not_ge hd
    have hm' : 0 < m := by_contra fun h0 => by
      have eq : m = 0 := by omega
      rw [eq, zero_add, mul_one] at hdeg
      exact hdeg.not_ge ((card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ hk))
    let G := H.filter fun e => e v ≠ x
    have hG : ∀ S : Finset (Fin 3 × X), #S < m → ∃ e ∈ G, ∀ w, (w, e w) ∉ S := fun S hS => by
      obtain ⟨e, he, he'⟩ := hc (insert (v, x) S)
        ((card_insert_le _ _).trans_lt (Nat.succ_lt_succ hS))
      exact ⟨e, mem_filter.mpr ⟨he, fun eq => he' v (mem_insert.mpr (Or.inl (eq ▸ rfl)))⟩,
        fun w hmem => he' w (mem_insert_of_mem hmem)⟩
    obtain ⟨S, u, hu, hum, hcard, ht, hf⟩ := ih G hm' hG
    let F := G.filter fun e => ∀ w, (w, e w) ∉ S
    have heq : (H.filter fun e => ∀ w, (w, e w) ∉ insert (v, x) S) = F := by
      ext e
      simp [F, G, and_assoc, forall_and]
    refine ⟨insert (v, x) S, u, ?_⟩
    dsimp only
    rw [heq]
    have hs : #G * (m + 1) ^ K ≤ #H * m ^ K := step hk <| by
      have eq : #{e ∈ H | e v = x} + #G = #H := card_filter_add_card_filter_not _
      conv => rhs; rw [← eq, add_mul]
      omega
    refine ⟨hu, hum.trans (Nat.le_succ _), hcard,
      Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := K) hm'), hf⟩
    calc
      _ = #F * m ^ K * (m + 1) ^ K := by ring
      _ ≤ #G * (m + 1) ^ K * u ^ K := by
        simpa only [mul_right_comm] using Nat.mul_le_mul_right ((m + 1) ^ K) ht
      _ ≤ _ := by simpa only [mul_right_comm] using Nat.mul_le_mul_right (u ^ K) hs

/-- Choose the first power of `p` strictly exceeding the degree budget per vertex. Same-scale
template extraction then bounds the original cover number after cancelling the
residual edge and vertex counts. -/
private theorem scale {m T u t p K : ℕ} (hp : 2 ≤ p) (hk : 0 < K) (hu : 0 < u)
    (hum : u ≤ m) (hut : u ≤ t) (ht : t * m ^ (K + 1) ≤ T * u ^ (K + 1)) :
    ∃ k : ℕ, 6 * (K + 1) * t ≤ p ^ k * u ∧ p ^ k * m ≤ 6 * p * (K + 1) * T ∧
      ∀ r s : ℕ, t * r ≤ 2 * s * (p ^ k) ^ 2 →
        m ^ (K + 1) * r ^ K ≤ 6 * p * (K + 1) * T * (12 * p * (K + 1) * s) ^ K *
          (p ^ k) ^ (K - 1) := by
  obtain ⟨k, hl, hi⟩ := GreedySumset.round_pow_mul (x := 6 * (K + 1) * t) (by omega : 1 < p) hu
    (hut.trans (Nat.le_mul_of_pos_left t (Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos K))))
  rw [show p * (6 * (K + 1) * t) = 6 * p * (K + 1) * t by ring] at hi
  let q := p ^ k
  have hq : 0 < q := Nat.pow_pos (by omega)
  have hv : q * m ^ (K + 1) ≤ 6 * p * (K + 1) * T * u ^ K :=
    Nat.le_of_mul_le_mul_right (calc
      q * m ^ (K + 1) * u = q * u * m ^ (K + 1) := by ring
      _ ≤ 6 * p * (K + 1) * t * m ^ (K + 1) := Nat.mul_le_mul_right _ hi
      _ ≤ 6 * p * (K + 1) * (T * u ^ (K + 1)) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht
      _ = _ := by ring) hu
  refine ⟨k, hl.le, Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left (q * m) (Nat.pow_le_pow_left hum K)).trans
      (by rw [mul_assoc, ← pow_succ']; exact hv)) (Nat.pow_pos hu), fun r s he => ?_⟩
  have hr : u * r ≤ 12 * p * (K + 1) * s * q := Nat.le_of_mul_le_mul_left (calc
    q * (u * r) = q * u * r := (mul_assoc ..).symm
    _ ≤ 6 * p * (K + 1) * (t * r) := (Nat.mul_le_mul_right r hi).trans_eq (mul_assoc ..)
    _ ≤ _ := (Nat.mul_le_mul_left _ he).trans_eq (by unfold q; ring)) hq
  refine Nat.le_of_mul_le_mul_left ?_ hq
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ hv).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr K)).trans_eq ?_
  rw [mul_pow, mul_left_comm q, ← pow_succ', Nat.sub_add_cancel hk, ← mul_assoc]

section

variable {p n k u K : ℕ} [Fact p.Prime]
private abbrev V (p n : ℕ) := Fin n → ZMod p
private abbrev Map (p n k : ℕ) := Matrix (Fin k) (Fin n) (ZMod p)

private theorem select (F : Finset (Fin 3 → V p n)) (hu : 0 < u)
    (deg : ∀ v x, #{e ∈ F | e v = x} * u ≤ K * #F)
    (hq : 6 * K * #F ≤ p ^ k * u) :
    ∃ (M : Map p n k) (S : Finset F), #F ≤ 2 * #S ∧ ∀ e ∈ S, ∀ f ∈ F,
      (∃ v, f v = e.val v) → (∀ w, M *ᵥ f w = M *ᵥ e.val w) → f = e.val := by
  classical
  let N (e : F) := (univ.biUnion fun v => F.filter fun f => f v = e.val v).erase e.val
  let hit (e : F) (f : Fin 3 → V p n) :=
    univ.filter fun M : Map p n k => ∀ w, M *ᵥ f w = M *ᵥ e.val w
  let bad (e : F) := (N e).biUnion (hit e)
  have small (e : F) : 2 * #(bad e) ≤ Fintype.card (Map p n k) := by
    have hn : #(N e) * u ≤ 3 * (K * #F) :=
      (Nat.mul_le_mul_right _ card_erase_le).trans <|
        (GreedySumset.card_biUnion_mul_le univ _ u (K * #F) fun v _ => deg v (e.val v)).trans_eq
          (by simp)
    have hn' : 2 * #(N e) ≤ p ^ k := Nat.le_of_mul_le_mul_right (by
      rw [mul_assoc]
      refine (Nat.mul_le_mul_left 2 hn).trans ?_
      rwa [← mul_assoc, ← mul_assoc]) hu
    have hb : #(bad e) * p ^ k ≤ #(N e) * Fintype.card (Map p n k) :=
      GreedySumset.card_biUnion_mul_le _ _ _ _ fun f hf => by
        obtain ⟨w, hw⟩ := Function.ne_iff.mp (mem_erase.mp hf).1
        refine (Nat.mul_le_mul_right _ (card_le_card fun M hm => mem_filter.mpr ⟨mem_univ _, by
          rw [mulVec_sub, (mem_filter.mp hm).2 w, sub_self]⟩)).trans
          (GreedySumset.zero_count _ (sub_ne_zero.mpr hw) k).le
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (Fact.out : p.Prime).pos (n := k))
    rw [mul_assoc, mul_comm (Fintype.card _)]
    exact (Nat.mul_le_mul_left _ hb).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hn')
  obtain ⟨M, S, hS, hm⟩ := GreedySumset.avoid bad small
  rw [Fintype.card_coe] at hS
  refine ⟨M, S, hS, fun e he f hf ⟨v, hv⟩ hw => by_contra fun h => hm e he ?_⟩
  exact mem_biUnion.mpr ⟨f, mem_erase.mpr ⟨h, mem_biUnion.mpr
    ⟨v, mem_univ _, mem_filter.mpr ⟨hf, hv⟩⟩⟩, mem_filter.mpr ⟨mem_univ _, hw⟩⟩

/-- A translated template lifts to an induced matching in the original edge set. -/
private theorem lift_table (F : Finset (Fin 3 → Fin n → ZMod p))
    (hz : ∀ f ∈ F, f 0 + f 1 + f 2 = 0)
    (hu : 0 < u) (deg : ∀ v x, #{e ∈ F | e v = x} * u ≤ K * #F)
    (hq : 6 * K * #F ≤ p ^ k * u)
    {r : ℕ} (hr : 0 < r) (y : Fin 3 → Fin r → Fin k → ZMod p)
    (hy : ∀ i j l, y 0 i + y 1 j + y 2 l = 0 ↔ i = j ∧ j = l) :
    ∃ U ⊆ F, #F * r ≤ 2 * #U * (p ^ k) ^ 2 ∧
      ∀ f ∈ F, ∀ i : Fin 3 → (Fin 3 → Fin n → ZMod p), (∀ v, i v ∈ U) →
        (∀ v, i v v = f v) → ∀ v, i v = f := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨M, S, hS, hm⟩ := select F hu deg hq
  obtain ⟨U, hs, hn, g, c, hg, hc⟩ := QuotientIsolation.translate_template S
    (fun v (e : F) => M *ᵥ e.val v)
    (fun e => by rw [← mulVec_add, ← mulVec_add, hz _ e.property, mulVec_zero]) y hy
  refine ⟨U.image Subtype.val, image_subset_iff.mpr fun e _ => e.property, ?_, ?_⟩
  · rw [card_image_of_injective _ Subtype.val_injective, mul_assoc]
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card] at hn
    exact (Nat.mul_le_mul_right _ hS).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hn)
  intro f hf i hi hif
  choose j hj hji using fun v => mem_image.mp (hi v)
  have eq (v : Fin 3) : M *ᵥ f v = g v (c (j v)) := by rw [← hif, ← hji v]; exact hc _ (hj v) v
  obtain ⟨h1, h2⟩ := hg _ _ _ (by
    rw [← eq, ← eq, ← eq, ← mulVec_add, ← mulVec_add, hz _ hf, mulVec_zero])
  have same (v : Fin 3) : c (j v) = c (j 1) := by
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
    exacts [h1, rfl, h2.symm]
  intro v
  rw [← hji v]
  exact (hm _ (hs (hj v)) _ hf ⟨v, by rw [hji, hif]⟩ fun w => by
    rw [eq, same, ← same v]; exact (hc _ (hj v) w).symm).symm

end

/-- The number `m` is a lower bound on vertex cover size across three labeled
vertex classes. At a scale determined by the input, any induced matching in the
full table yields one in the partially deleted table. The condition on the
witnesses says every edge assembled from selected vertices has only the
diagonal representation. -/
public theorem partial_table {p n m K : ℕ} [Fact p.Prime]
    (H : Finset (Fin 3 → Fin n → ZMod p)) (hz : ∀ e ∈ H, e 0 + e 1 + e 2 = 0)
    (hk : 0 < K)
    (hc : ∀ S : Finset (Fin 3 × (Fin n → ZMod p)), #S < m → ∃ e ∈ H, ∀ v, (v, e v) ∉ S) :
    ∃ k : ℕ, p ^ k * m ≤ 6 * p * (K + 1) * #H ∧
      ∀ (r : ℕ) (y : Fin 3 → Fin r → Fin k → ZMod p),
      (∀ i j l, y 0 i + y 1 j + y 2 l = 0 ↔ i = j ∧ j = l) →
      ∃ U ⊆ H, m ^ (K + 1) * r ^ K ≤
        6 * p * (K + 1) * #H * (12 * p * (K + 1) * #U) ^ K * (p ^ k) ^ (K - 1) ∧
        ∀ f ∈ H, ∀ i : Fin 3 → (Fin 3 → Fin n → ZMod p), (∀ v, i v ∈ U) →
          (∀ v, i v v = f v) → ∀ v, i v = f := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by simp, fun _ _ _ => ⟨∅, empty_subset _, by simp,
      fun _ _ _ hi => (notMem_empty _ (hi 0)).elim⟩⟩
  obtain ⟨S, u, hu, hum, hut, ht, hd⟩ := regular H m (K + 1) hm (Nat.succ_pos _) hc
  obtain ⟨k, hq, hsize, h⟩ := scale (Fact.out : p.Prime).two_le hk hu hum hut ht
  refine ⟨k, hsize, fun r y hy => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, empty_subset _, by simp [Nat.zero_pow hk],
      fun _ _ _ hi => (notMem_empty _ (hi 0)).elim⟩
  obtain ⟨U, hs, hn, hi⟩ := lift_table _ (fun e he => hz e (mem_filter.mp he).1) hu hd hq hr y hy
  refine ⟨U, hs.trans (filter_subset _ _), h _ _ hn, fun f hf i hiU he => hi f
    (mem_filter.mpr ⟨hf, fun v => he v ▸ (mem_filter.mp (hs (hiU v))).2 v⟩) i hiU he⟩

/-- Transfer a full-table loss exponent `a / b` to any partial table. The slack `L`
in the template bound is paid only once. Templates are needed only up to the indicated
edge-to-cover scale. The matching is induced relative to `H`, including when some
zero-sum triples on its vertices are absent. -/
public theorem partial_table_pow {p n m a b L : ℕ} [Fact p.Prime]
    (H : Finset (Fin 3 → Fin n → ZMod p)) (hz : ∀ e ∈ H, e 0 + e 1 + e 2 = 0)
    (ha : 0 < a) (hab : a ≤ b)
    (hc : ∀ S : Finset (Fin 3 × (Fin n → ZMod p)), #S < m → ∃ e ∈ H, ∀ v, (v, e v) ∉ S)
    (ht : ∀ k : ℕ, p ^ k * m ≤ 6 * p * (b + 1) * #H →
      ∃ r : ℕ, (p ^ k) ^ (b - a) ≤ L * r ^ b ∧
        ∃ y : Fin 3 → Fin r → Fin k → ZMod p,
          ∀ i j l, y 0 i + y 1 j + y 2 l = 0 ↔ i = j ∧ j = l) :
    ∃ U ⊆ H, m ^ (b + a) ≤ L * (6 * p * (b + 1) * #H) ^ a * (12 * p * (b + 1) * #U) ^ b ∧
      ∀ f ∈ H, ∀ i : Fin 3 → (Fin 3 → Fin n → ZMod p), (∀ v, i v ∈ U) →
        (∀ v, i v v = f v) → ∀ v, i v = f := by
  obtain ⟨k, hk, h⟩ := partial_table H hz (ha.trans_le hab) hc
  obtain ⟨r, hL, y, hy⟩ := ht k hk
  obtain ⟨U, hs, hn, hi⟩ := h r y hy
  let B := 6 * p * (b + 1) * #H
  let C := 12 * p * (b + 1) * #U
  let q := p ^ k
  refine ⟨U, hs, Nat.le_of_mul_le_mul_right ?_
    (Nat.pow_pos (n := b - a) (Nat.pow_pos (n := k) (Fact.out : p.Prime).pos)), hi⟩
  calc
    _ ≤ m ^ (b + a) * (L * r ^ b) := Nat.mul_le_mul_left _ hL
    _ = L * (m ^ (b + 1) * r ^ b) * m ^ (a - 1) := by
      rw [show b + a = b + 1 + (a - 1) by omega, pow_add]; ring
    _ ≤ L * (B * C ^ b * q ^ (b - 1)) * m ^ (a - 1) := by gcongr
    _ = L * B * C ^ b * (q * m) ^ (a - 1) * q ^ (b - a) := by
      rw [show b - 1 = b - a + (a - 1) by omega, pow_add, mul_pow]; ring
    _ ≤ L * B * C ^ b * B ^ (a - 1) * q ^ (b - a) := by gcongr
    _ = _ := by rw [show B ^ a = B ^ (a - 1) * B by rw [← pow_succ, Nat.sub_add_cancel ha]]; ring

end Cslib.AdditiveTable
