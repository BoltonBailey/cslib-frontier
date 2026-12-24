/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.Fintype

/-!
# Regular bipartite graphs whose small sets expand

For all `d` and `s` there is a finite `d`-regular bipartite graph in which every set `S` of at most
`s` left vertices has at least `(d - 1) |S|` neighbours
(`Cslib.Bipartite.exists_isBiregular_isVertexExpander`). The expansion is proved only for sets up
to the stated `s`; the number of vertices grows much faster than `s`, so the construction gives no
expansion guarantee for sets of linear size. The graphs serve as explicit witnesses for statements
whose hypotheses ask for a regular graph with expansion on small sets.

## Construction

Let `B` be the words of length at most `2 s + 1` in the free group on `d` generators, and let
`σ_i` be a permutation of `B` that multiplies by the `i`-th generator wherever the result stays in
`B`. The two sides of the graph are the permutations of `B`, and `g` is adjacent to `σ_i g`. A
reduced word `w` of length at most `2 s + 1` moves the empty word to `w`, so it does not act as the
identity: the graph has no cycle of length at most `2 s + 1`. A set `J` of at most `s` left
vertices in which every vertex had two neighbours shared with other vertices of `J` would contain
such a cycle; hence some vertex of `J` has `d - 1` private neighbours, and the expansion follows by
induction on `J`.

## Main results

* `Cslib.Bipartite.exists_isBiregular_isVertexExpander`: for all `d` and `s`, a finite `d`-regular
  bipartite graph in which every set of at most `s` left vertices has at least `(d - 1) |S|`
  neighbours.
-/

namespace Cslib.Bipartite

open Finset

variable {d R : ℕ}

/-- The elements of the free group on `d` generators of word length at most `R`. -/
private abbrev Ball (d R : ℕ) : Type := {w : FreeGroup (Fin d) // w.norm ≤ R}

private instance : Finite (Ball d R) := by
  have h : {w : FreeGroup (Fin d) | w.norm ≤ R}.Finite :=
    (List.finite_length_le (Fin d × Bool) R).preimage FreeGroup.toWord_injective.injOn
  exact h.to_subtype

/-- Multiplication by the `i`-th generator, between the words it keeps in the ball and the words
its inverse keeps in the ball. -/
private def shift (i : Fin d) :
    {w : Ball d R // (FreeGroup.of i * w.val).norm ≤ R} ≃
      {w : Ball d R // ((FreeGroup.of i)⁻¹ * w.val).norm ≤ R} where
  toFun w := ⟨⟨FreeGroup.of i * w.val.val, w.property⟩, by simpa using w.val.property⟩
  invFun w := ⟨⟨(FreeGroup.of i)⁻¹ * w.val.val, w.property⟩, by simpa using w.val.property⟩
  left_inv w := by ext1; ext1; simp
  right_inv w := by ext1; ext1; simp

open Classical in
/-- A permutation of the ball that multiplies by the `i`-th generator where it can. -/
private noncomputable def gen (i : Fin d) : Equiv.Perm (Ball d R) := (shift i).extendSubtype

private theorem gen_apply (i : Fin d) {w : FreeGroup (Fin d)} (hw : w.norm ≤ R)
    (h : (FreeGroup.of i * w).norm ≤ R) :
    gen i ⟨w, hw⟩ = (⟨FreeGroup.of i * w, h⟩ : Ball d R) := by
  classical
  exact (shift i).extendSubtype_apply_of_mem ⟨w, hw⟩ h

private theorem norm_mk_of_isReduced {L : List (Fin d × Bool)} (hL : FreeGroup.IsReduced L) :
    (FreeGroup.mk L).norm = L.length := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, hL.reduce_eq]

/-- A reduced word of length at most `R` moves the empty word to itself. -/
private theorem lift_gen_apply_one {L : List (Fin d × Bool)} (hL : FreeGroup.IsReduced L)
    (hR : L.length ≤ R) :
    (FreeGroup.lift gen (FreeGroup.mk L) (⟨1, by simp⟩ : Ball d R)).val = FreeGroup.mk L := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons x L ih =>
    have hL' : FreeGroup.IsReduced L := hL.infix (List.suffix_cons x L).isInfix
    have hR' : L.length ≤ R := by simp only [List.length_cons] at hR; omega
    have hnorm : (FreeGroup.mk (x :: L)).norm ≤ R := (norm_mk_of_isReduced hL).trans_le hR
    have hnorm' : (FreeGroup.mk L).norm ≤ R := (norm_mk_of_isReduced hL').trans_le hR'
    have happ : FreeGroup.lift gen (FreeGroup.mk L) (⟨1, by simp⟩ : Ball d R) =
        ⟨FreeGroup.mk L, hnorm'⟩ := Subtype.ext (ih hL' hR')
    obtain ⟨i, b⟩ := x
    have hcons : FreeGroup.mk ((i, b) :: L) = FreeGroup.mk [(i, b)] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk, List.singleton_append]
    cases b with
    | true =>
      have hof : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [hof] at hcons
      have h : (FreeGroup.of i * FreeGroup.mk L).norm ≤ R := hcons ▸ hnorm
      rw [hcons, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, happ,
        gen_apply i hnorm' h]
    | false =>
      have hof : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [hof] at hcons
      have h : ((FreeGroup.of i)⁻¹ * FreeGroup.mk L).norm ≤ R := hcons ▸ hnorm
      have hinv : (gen i)⁻¹ (⟨FreeGroup.mk L, hnorm'⟩ : Ball d R) =
          ⟨(FreeGroup.of i)⁻¹ * FreeGroup.mk L, h⟩ := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, gen_apply i h (by rwa [mul_inv_cancel_left])]
        exact Subtype.ext (mul_inv_cancel_left _ _).symm
      rw [hcons, map_mul, map_inv, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply, happ, hinv]

/-- A nonempty reduced word of length at most `R` does not act as the identity. -/
private theorem lift_gen_ne_one {L : List (Fin d × Bool)} (hL : FreeGroup.IsReduced L)
    (hR : L.length ≤ R) (hne : L ≠ []) :
    FreeGroup.lift (gen (R := R)) (FreeGroup.mk L) ≠ 1 := by
  intro h
  have h1 := lift_gen_apply_one (R := R) hL hR
  rw [h, Equiv.Perm.one_apply] at h1
  have h2 := norm_mk_of_isReduced hL
  rw [← h1, FreeGroup.norm_one] at h2
  exact hne (List.length_eq_zero_iff.1 h2.symm)

/-- A walk in the graph of the permutations `gen` that leaves each vertex through a generator other
than the one it entered by reads a reduced word. -/
private theorem exists_reduced_walk {R : ℕ} {J : Finset (Equiv.Perm (Ball d R))}
    (f : {p : Equiv.Perm (Ball d R) × Fin d // p.1 ∈ J} →
      {p : Equiv.Perm (Ball d R) × Fin d // p.1 ∈ J})
    (b : {p : Equiv.Perm (Ball d R) × Fin d // p.1 ∈ J} → Fin d)
    (hb₁ : ∀ p, b p ≠ p.val.2) (hb₂ : ∀ p, b p ≠ (f p).val.2)
    (hb₃ : ∀ p, gen (b p) * p.val.1 = gen (f p).val.2 * (f p).val.1)
    (p₀ : {p : Equiv.Perm (Ball d R) × Fin d // p.1 ∈ J}) (n : ℕ) :
    ∃ L : List (Fin d × Bool), FreeGroup.IsReduced L ∧ L.length = 2 * n ∧
      FreeGroup.lift gen (FreeGroup.mk L) * p₀.val.1 = (f^[n] p₀).val.1 ∧
      ∀ h ∈ L.head?, h = ((f^[n] p₀).val.2, false) := by
  induction n with
  | zero =>
    refine ⟨[], FreeGroup.IsReduced.nil, rfl, ?_, by simp⟩
    simp [← FreeGroup.one_eq_mk]
  | succ n ih =>
    obtain ⟨L, hred, hlen, hact, hhead⟩ := ih
    rw [Function.iterate_succ_apply']
    set p := f^[n] p₀ with hp
    have hred' : FreeGroup.IsReduced ((b p, true) :: L) := by
      cases L with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons y L =>
        refine FreeGroup.isReduced_cons_cons.2 ⟨fun h => ?_, hred⟩
        obtain rfl := hhead y rfl
        exact absurd h (hb₁ p)
    refine ⟨((f p).val.2, false) :: (b p, true) :: L,
      FreeGroup.isReduced_cons_cons.2 ⟨fun h => absurd h.symm (hb₂ p), hred'⟩,
      by simp only [List.length_cons, hlen]; omega, ?_, ?_⟩
    · have hsplit : FreeGroup.mk (((f p).val.2, false) :: (b p, true) :: L) =
          (FreeGroup.of (f p).val.2)⁻¹ * FreeGroup.of (b p) * FreeGroup.mk L := by
        rw [show (FreeGroup.of (f p).val.2)⁻¹ = FreeGroup.mk [((f p).val.2, false)] from rfl,
          show FreeGroup.of (b p) = FreeGroup.mk [(b p, true)] from rfl, FreeGroup.mul_mk,
          FreeGroup.mul_mk]
        rfl
      rw [hsplit, map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        mul_assoc, mul_assoc, hact, hb₃ p, inv_mul_cancel_left]
    · intro h hh
      obtain rfl : ((f p).val.2, false) = h := by simpa using hh
      rfl

/-- In the graph of the permutations `gen`, a nonempty set of at most `s` left vertices has a vertex
with `d - 1` private neighbours, that is, neighbours of no other vertex of the set. -/
private theorem exists_private_neighbors {s : ℕ} {J : Finset (Equiv.Perm (Ball d (2 * s + 1)))}
    (hJ : J.Nonempty) (hs : #J ≤ s) :
    ∃ u ∈ J, ∃ P : Finset (Fin d), d ≤ #P + 1 ∧
      ∀ a ∈ P, ∀ u' ∈ J, ∀ c : Fin d, gen c * u' = gen a * u → u' = u := by
  classical
  by_contra hcon
  -- otherwise every vertex has two neighbours shared with other vertices
  have hshared : ∀ u ∈ J, #{a : Fin d | ∀ u' ∈ J, ∀ c : Fin d,
      gen c * u' = gen a * u → u' = u} + 1 < d := by
    intro u hu
    by_contra h
    exact hcon ⟨u, hu, _, not_lt.1 h, fun a ha => (mem_filter.1 ha).2⟩
  -- from a vertex entered through the generator `p.2`, leave through another one
  have hstep : ∀ p : {p : Equiv.Perm (Ball d (2 * s + 1)) × Fin d // p.1 ∈ J},
      ∃ q : {p : Equiv.Perm (Ball d (2 * s + 1)) × Fin d // p.1 ∈ J}, ∃ b : Fin d,
        b ≠ p.val.2 ∧ b ≠ q.val.2 ∧ gen b * p.val.1 = gen q.val.2 * q.val.1 := by
    rintro ⟨⟨u, a⟩, hu⟩
    have h := hshared u hu
    set P := (univ.filter fun a : Fin d =>
      ∀ u' ∈ J, ∀ c : Fin d, gen c * u' = gen a * u → u' = u) with hP
    have hcard : 1 < #Pᶜ := by
      rw [card_compl, Fintype.card_fin]
      have : #P ≤ d := (card_le_univ P).trans_eq (Fintype.card_fin d)
      omega
    obtain ⟨b, hb, hba⟩ := exists_mem_ne hcard a
    rw [mem_compl, hP, mem_filter] at hb
    simp only [mem_univ, true_and, not_forall] at hb
    obtain ⟨u', hu', c, hc, hne⟩ := hb
    refine ⟨⟨(u', c), hu'⟩, b, hba, ?_, hc.symm⟩
    rintro rfl
    exact hne (mul_left_cancel hc)
  choose f b hb₁ hb₂ hb₃ using hstep
  obtain ⟨u₀, hu₀⟩ := hJ
  obtain ⟨a₀⟩ : Nonempty (Fin d) := by
    have := hshared u₀ hu₀
    exact ⟨⟨0, by omega⟩⟩
  set x : ℕ → {p : Equiv.Perm (Ball d (2 * s + 1)) × Fin d // p.1 ∈ J} :=
    fun k => f^[k] ⟨(u₀, a₀), hu₀⟩ with hx
  -- two of the first `#J + 1` vertices coincide
  obtain ⟨i, m, hm, him, hrep⟩ : ∃ i m, 1 ≤ m ∧ i + m ≤ #J ∧ (x (i + m)).val.1 = (x i).val.1 := by
    obtain ⟨k, hk, l, hl, hkl, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (#J + 1)) (t := J) (by simp) (f := fun k => (x k).val.1) fun k _ => (x k).property
    rw [mem_range] at hk hl
    rcases Nat.lt_or_gt_of_ne hkl with h | h
    · exact ⟨k, l - k, by omega, by omega, by rw [show k + (l - k) = l by omega]; exact heq.symm⟩
    · exact ⟨l, k - l, by omega, by omega, by rw [show l + (k - l) = k by omega]; exact heq⟩
  -- the word of the walk from step `i`
  obtain ⟨L, hred, hlen, hact, -⟩ := exists_reduced_walk f b hb₁ hb₂ hb₃ (x i) m
  have hxi : f^[m] (x i) = x (i + m) := by
    simp only [hx, ← Function.iterate_add_apply, add_comm]
  rw [hxi, hrep] at hact
  refine lift_gen_ne_one (R := 2 * s + 1) hred (by omega) (by rintro rfl; simp at hlen; omega) ?_
  exact mul_right_cancel (hact.trans (one_mul _).symm)

/-- The generators act as different permutations of the ball. -/
private theorem gen_injective (d s : ℕ) : Function.Injective (gen (d := d) (R := 2 * s + 1)) := by
  have h1 : ∀ c : Fin d, gen c (⟨1, by simp⟩ : Ball d (2 * s + 1)) =
      ⟨FreeGroup.of c, by rw [FreeGroup.norm_of]; omega⟩ := fun c => by
    rw [gen_apply c (by simp) (by rw [mul_one, FreeGroup.norm_of]; omega)]
    simp
  intro a a' h
  have := h1 a
  rw [h, h1 a', Subtype.mk.injEq] at this
  exact (FreeGroup.of_injective this).symm

open Classical in
/-- The expansion of small sets of permutations, by induction on the size of the set: the graph in
which `u` is adjacent to the `gen a * u`. -/
private theorem card_neighbors_ge {s : ℕ} [Fintype (Ball d (2 * s + 1))] (m : ℕ) :
    ∀ S : Finset (Equiv.Perm (Ball d (2 * s + 1))), #S = m → m ≤ s →
      d * m ≤ #(neighbors (fun u v => ∃ a : Fin d, v = gen a * u) S) + m := by
  have hinj : ∀ u : Equiv.Perm (Ball d (2 * s + 1)),
      Function.Injective fun a : Fin d => gen a * u :=
    fun _ _ _ h => gen_injective d s (mul_right_cancel h)
  induction m with
  | zero => simp
  | succ m ih =>
    intro S hS hm
    obtain ⟨u, hu, P, hP, hpriv⟩ := exists_private_neighbors (s := s) (J := S)
      (card_pos.1 (by omega)) (by omega)
    have herase := ih (S.erase u) (by rw [card_erase_of_mem hu, hS]; omega) (by omega)
    set Q := P.image fun a => gen a * u with hQ
    have hQcard : #Q = #P := card_image_of_injective _ (hinj u)
    have hdisj : Disjoint Q (neighbors (fun u v => ∃ a : Fin d, v = gen a * u) (S.erase u)) := by
      refine disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      obtain ⟨w, hw, c, hc⟩ := mem_neighbors.1 hv'
      exact (mem_erase.1 hw).1 (hpriv a ha w (mem_of_mem_erase hw) c hc.symm)
    have hsub : Q ∪ neighbors (fun u v => ∃ a : Fin d, v = gen a * u) (S.erase u) ⊆
        neighbors (fun u v => ∃ a : Fin d, v = gen a * u) S := by
      refine union_subset (fun v hv => ?_) fun v hv => ?_
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hv
        exact mem_neighbors.2 ⟨u, hu, a, rfl⟩
      · obtain ⟨w, hw, hwv⟩ := mem_neighbors.1 hv
        exact mem_neighbors.2 ⟨w, mem_of_mem_erase hw, hwv⟩
    rw [Nat.mul_succ]
    finset_card

/-- **Regular bipartite graphs whose small sets expand.** For all `d` and `s` there is a finite
`d`-regular bipartite graph, with `n > 0` vertices on each side, in which every set of at most `s`
left vertices `S` has at least `(d - 1) |S|` neighbours. -/
public theorem exists_isBiregular_isVertexExpander (d s : ℕ) :
    ∃ n, 0 < n ∧ ∃ G : Fin n → Fin n → Bool,
      IsBiregular (fun u v => G u v = true) d d ∧
        IsVertexExpander (fun u v => G u v = true) s ((d : ℝ) - 1) := by
  classical
  have := Fintype.ofFinite (Ball d (2 * s + 1))
  set V := Equiv.Perm (Ball d (2 * s + 1))
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card V) ≃ V) := ⟨(Fintype.equivFin V).symm⟩
  set G : Fin (Fintype.card V) → Fin (Fintype.card V) → Bool :=
    fun u v => decide (∃ a : Fin d, e v = gen a * e u) with hG
  have hgen := gen_injective d s
  have hinj : ∀ u : V, Function.Injective fun a : Fin d => gen a * u :=
    fun _ _ _ h => hgen (mul_right_cancel h)
  have hGiff : ∀ u v, G u v = true ↔ ∃ a : Fin d, e v = gen a * e u := by simp [hG]
  refine ⟨Fintype.card V, Fintype.card_pos, G, ⟨fun u => ?_, fun v => ?_⟩, fun S hS => ?_⟩
  · have : univ.bipartiteAbove (fun u v => G u v = true) u =
        univ.image fun a : Fin d => e.symm (gen a * e u) := by
      ext v
      simp only [mem_bipartiteAbove, mem_univ, true_and, mem_image, hGiff]
      exact exists_congr fun a => by rw [Equiv.symm_apply_eq, eq_comm]
    rw [this, card_image_of_injective _ fun a a' h => hinj (e u) (e.symm.injective h),
      card_univ, Fintype.card_fin]
  · have : univ.bipartiteBelow (fun u v => G u v = true) v =
        univ.image fun a : Fin d => e.symm ((gen a)⁻¹ * e v) := by
      ext u
      simp only [mem_bipartiteBelow, mem_univ, true_and, mem_image, hGiff]
      exact exists_congr fun a => by
        rw [Equiv.symm_apply_eq, inv_mul_eq_iff_eq_mul]
    rw [this, card_image_of_injective _ fun a a' h =>
      hgen (inv_injective (mul_right_cancel (e.symm.injective h))), card_univ, Fintype.card_fin]
  have hnb : (neighbors (fun u v => G u v = true) S).map e.toEmbedding =
      neighbors (fun u v => ∃ a : Fin d, v = gen a * u) (S.map e.toEmbedding) := by
    ext v
    simp only [mem_map_equiv, mem_neighbors, hGiff, Equiv.apply_symm_apply]
    exact ⟨fun ⟨u, hu, a, ha⟩ => ⟨e u, by simpa using hu, a, ha⟩,
      fun ⟨w, hw, a, ha⟩ => ⟨e.symm w, hw, a, by simpa using ha⟩⟩
  have h := card_neighbors_ge (d := d) (s := s) _ (S.map e.toEmbedding) (card_map _) hS
  rw [← hnb, card_map] at h
  rw [sub_mul, one_mul]
  cast_linarith [h]

end Cslib.Bipartite
