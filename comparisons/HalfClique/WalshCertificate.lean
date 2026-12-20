/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

-- upstream: local-only (external comparison clients)

import HalfClique.WalshSeed

/-!
# Local certificates for the Walsh span predicate

Group each binary coefficient by its vertex. The target coordinate reads only
the origin. An arc-address coordinate reads only the arc's two endpoints.
-/

open Cslib PCL.Walsh PCL.SpanGame Finset

namespace WalshSeed
open scoped Classical

variable {q L n : ℕ}

abbrev Rows (n q : ℕ) := Port (incident n) (Fin q)
abbrev Cols (n q : ℕ) := Option (Arc n × Fin q)

/-- A coefficient may be nonzero only on a row enabled by the input. -/
theorem witness (hq : 0 < q) (large : q^16 ≤ L) (x : BitString L) :
    seed q L x = true ↔
      ∃ c : Rows (level q L) q → ZMod 2,
        (∀ p, c p ≠ 0 → x (positions hq large p) = true) ∧
        ∑ p, c p • row (incident _) (charge _) p = target := by
  rw [seed, boolFn, decide_eq_true_iff, language, dite_eq_left ⟨hq, large⟩,
    padded, accepts]
  let S := fun p => x (positions hq large p) = true
  have eq : {p | S p} = ↑(univ.filter S) := by ext; simp
  change target ∈ Submodule.span (ZMod 2)
    (row (incident (level q L)) (charge _) '' {p | S p}) ↔ _
  rw [eq, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun p => if S p then c p else 0, ?_, ?_⟩
    · intro p h
      by_contra hn
      exact h (ite_eq_right (show ¬S p from hn))
    · rw [← hc, Finset.sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : x (positions hq large p) = true
      · simp only [S, ite_eq_left h]
      · simp only [S, ite_eq_right h, zero_smul]
  · rintro ⟨c, hs, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc, Finset.sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : S p
    · exact ite_eq_left h
    · have h0 : c p = 0 := by_contra fun hp => h (hs p hp)
      simp [h0]

private abbrev Choice (q : ℕ) := (Slot → Fin q) → ZMod 2

private def part (hq : 0 < q) (v : V n) (a : Choice q) : Cols n q → ZMod 2 :=
  ∑ f : ↥(incident n v) → Fin q,
    a (digits hq v f) • row (incident n) (charge n) ⟨v,f⟩

private def selected (hq : 0 < q) (w : V n → Choice q) (p : Rows n q) : ZMod 2 :=
  w p.1 (digits hq p.1 p.2)

private theorem encodes (hq : 0 < q) (c : Rows n q → ZMod 2) :
    ∃ w : V n → Choice q, selected hq w = c := by
  let f := Function.extend (tagged n hq) c (fun _ => 0)
  refine ⟨fun v a => f (v,a), ?_⟩
  funext p
  exact (tagged n hq).injective.extend_apply c (fun _ => 0) p

private theorem group_sum (hq : 0 < q) (w : V n → Choice q) :
    ∑ p, selected hq w p • row (incident n) (charge n) p =
      ∑ v, part hq v (w v) := by
  rw [Fintype.sum_sigma]
  rfl

private theorem origin (hq : 0 < q) (w : V n → Choice q) :
    (∑ v, part hq v (w v)) none = part hq (0 : V n) (w 0) none := by
  rw [Finset.sum_apply]
  apply Finset.sum_eq_single_of_mem 0 (mem_univ _)
  intro v _ hv
  simp [part, Finset.sum_apply, row, charge, hv]

private theorem endpoints (hq : 0 < q) (w : V n → Choice q) (e : Arc n) (i : Fin q) :
    (∑ v, part hq v (w v)) (some (e,i)) =
      part hq e.2 (w e.2) (some (e,i)) +
      part hq (move e.1 e.2) (w (move e.1 e.2)) (some (e,i)) := by
  let F := fun v => part hq v (w v) (some (e,i))
  have vanish (v : V n) (h : e ∉ incident n v) : F v = 0 := by
    simp [F, part, Finset.sum_apply, row, h]
  rw [Finset.sum_apply]
  calc
    ∑ v, F v = ∑ v, ((if e.2 = v then F v else 0) +
        (if move e.1 e.2 = v then F v else 0)) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : e ∈ incident n v
      · obtain ⟨neq, h|h⟩ := (mem_filter.mp hv).2
        · rw [← h, ite_eq_left rfl, ite_eq_right (Ne.symm neq), add_zero]
        · rw [← h, ite_eq_left rfl, ite_eq_right neq, zero_add]
      · simp [vanish v hv]
    _ = _ := by rw [sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq]

private def pair (hq : 0 < q) (u : V n) (a : Choice q) (v : V n) (b : Choice q) : Prop :=
  (u = 0 → part hq u a none = 1) ∧
  ∀ (e : Arc n), e.2 = u → move e.1 e.2 = v → ∀ i : Fin q,
    part hq u a (some (e,i)) + part hq v b (some (e,i)) = 0

private theorem pair_iff (hq : 0 < q) (w : V n → Choice q) :
    (∀ i j, pair hq i (w i) j (w j)) ↔ ∑ v, part hq v (w v) = target := by
  constructor
  · intro h
    funext j
    rcases j with _|⟨e,i⟩
    · rw [origin]
      exact (h 0 0).1 rfl
    · rw [endpoints]
      exact (h e.2 (move e.1 e.2)).2 e rfl rfl i
  · intro h u v
    constructor
    · rintro rfl
      rw [← origin, h]
      rfl
    · rintro e rfl rfl i
      rw [← endpoints, h]
      rfl

private def need (hq : 0 < q) (large : q^16 ≤ L) (v : V (level q L)) (a : Choice q)
    (k : Fin L) : Prop :=
  ∃ f : ↥(incident (level q L) v) → Fin q,
    a (digits hq v f) ≠ 0 ∧ positions hq large ⟨v,f⟩ = k

/-- Each position is a Walsh vertex. Its answer records one choice of coefficient
for every local address tuple, with unused tuples ignored. -/
theorem linear_certificate (hq : 0 < q) (large : q^16 ≤ L) :
    ∃ (P A : Type) (instP : Fintype P) (instA : Fintype A),
      @Fintype.card P instP ≤ L ∧ @Fintype.card A instA ≤ 2^(q^16) ∧
      ∃ (pair : P → A → P → A → Prop) (need : P → A → Fin L → Prop),
        ∀ x, seed q L x = true ↔ ∃ w : P → A,
          (∀ i j, pair i (w i) j (w j)) ∧ ∀ i k, need i (w i) k → x k = true := by
  refine ⟨V (level q L), Choice q, inferInstance, inferInstance, ?_, ?_,
    pair hq, need hq large, ?_⟩
  · have h : 1 ≤ L/q^16 := (Nat.le_div_iff_mul_le (pow_pos hq 16)).mpr (by simpa)
    rw [vertex_count]
    exact (Nat.pow_log_le_self 4 (by omega : L/q^16 ≠ 0)).trans (Nat.div_le_self _ _)
  · unfold Choice
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_congr slotIndex,
      Fintype.card_fin, Fintype.card_fin, ZMod.card]
  · intro x
    rw [witness hq large]
    constructor
    · rintro ⟨c, hs, hc⟩
      obtain ⟨w, rfl⟩ := encodes hq c
      rw [group_sum] at hc
      refine ⟨w, (pair_iff hq w).mpr hc, ?_⟩
      rintro v _ ⟨f, hf, rfl⟩
      exact hs ⟨v,f⟩ hf
    · rintro ⟨w, hp, hn⟩
      refine ⟨selected hq w, ?_, (group_sum hq w).trans ((pair_iff hq w).mp hp)⟩
      rintro ⟨v,f⟩ hf
      exact hn v _ ⟨f, hf, rfl⟩

end WalshSeed
