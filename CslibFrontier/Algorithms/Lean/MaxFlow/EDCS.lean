/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp

import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Edge-Degree Constrained Subgraphs (EDCS), Truncated Hopcroft–Karp, and Lazy Epoch Stability

Pure combinatorial theory of **Edge-Degree Constrained Subgraphs (EDCS)** in bipartite graphs
([BernsteinStein2015], Section 3, Definition 1 & Section 3.1, Theorem 3; [BernsteinStein2016];
[AssadiBernstein2019], Definition 1 & Section 3, Lemma 8), together with the `(K + 1) / K`
approximation guarantee of `K`-phase truncated Hopcroft–Karp augmentation ([HopcroftKarp1973]) and
lazy periodic epoch approximation stability under edge insertions and deletions ([GuptaPeng2013],
Section 3.2, Lemma 3.1).

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.EDCS.degLeft`, `degRight`, `edgeSet`, `IsSubgraph`, `IsEDCS`:
  bipartite degree, edge-set, subgraph, and `(beta, betaLo)`-EDCS predicates.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.extremalSubgraph`, `extremalGraph`: explicit 3-block
  `3k × 3k` bipartite family witnessing tightness of the `3/2` EDCS matching ratio.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_matching_approx`: pure-`ℕ` Cauchy–Schwarz + König
  ([Koenig1931]) proof that `2 * betaLo * |M_G| ≤ (2 * beta + betaLo) * |M_H|` for every
  `(beta, betaLo)`-EDCS `H` of `G` with `betaLo ≤ beta`.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_extremal_three_half_tight`: exact `3/2` sharpness
  witness (`μ(G) = 3k`, `μ(H) = 2k`).
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.card_edgeSet_le_beta_mul_maxMatching`, `edcs_card_le`:
  König sparsity bounds `|E(H)| ≤ beta * |M_H|` and `|E(H)| ≤ beta * |M_G|`.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.truncated_hk_approx`: `K`-phase Hopcroft–Karp produces a
  matching `M₀` satisfying `K * |M'| ≤ (K + 1) * |M₀|` for every matching `M'`.
* `Cslib.Algorithms.Lean.MaxFlow.EDCS.isMatching_inter_edgeSet`,
  `Cslib.Algorithms.Lean.MaxFlow.EDCS.epoch_approx_preserved_of_subset`,
  `Cslib.Algorithms.Lean.MaxFlow.EDCS.epoch_approx_preserved`: lazy matching restriction and
  preservation of both `IsMatching` and the tight `(1 + ε) / (1 - ε')` matching approximation ratio
  `A * (q - p) * |M'| ≤ q * B * |M_curr|` across a combined update budget `d * q ≤ p * |M₀|`
  (`p < q`), both for any lazily pruned subset `M_curr ⊆ M₀ ∩ edgeSet G_curr` and for the
  two-graph snapshot `M₀ ∩ edgeSet G_curr`.

## References

* [A. Bernstein and C. Stein, *Fully Dynamic Matching in Bipartite Graphs*][BernsteinStein2015]
* [A. Bernstein and C. Stein, *Faster Fully Dynamic Matchings with Small Approximation
  Ratios*][BernsteinStein2016]
* [S. Assadi and A. Bernstein, *Towards a Unified Theory of Sparsification for Matching
  Problems*][AssadiBernstein2019]
* [M. Gupta and R. Peng, *Fully Dynamic `(1 + ε)`-Approximate Matchings*][GuptaPeng2013]
* [J. E. Hopcroft and R. M. Karp, *An `n^{5/2}` Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [D. König, *Gráfok és mátrixok*][Koenig1931]
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow.EDCS

open Cslib.Algorithms.Lean.MaxFlow

/-! ## Pure Combinatorial EDCS Theory -/

section Combinatorial

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Left-vertex degree of `u` in the bipartite graph `H`. -/
@[expose] def degLeft (H : L × R → Bool) (u : L) : ℕ :=
  (Finset.univ.filter fun v : R => H (u, v) = true).card

/-- Right-vertex degree of `v` in the bipartite graph `H`. -/
@[expose] def degRight (H : L × R → Bool) (v : R) : ℕ :=
  (Finset.univ.filter fun u : L => H (u, v) = true).card

/-- Finset of edges present in the bipartite graph `G`. -/
@[expose] def edgeSet (G : L × R → Bool) : Finset (L × R) :=
  Finset.univ.filter fun e => G e = true

/-- `H` is a subgraph of `G`. -/
@[expose] def IsSubgraph (H G : L × R → Bool) : Prop :=
  ∀ e, H e = true → G e = true

/-- `H` is a `(beta, betaLo)`-Edge-Degree Constrained Subgraph (EDCS) of `G`
([BernsteinStein2015], Definition 1; [AssadiBernstein2019], Definition 1). -/
structure IsEDCS (G H : L × R → Bool) (beta betaLo : ℕ) : Prop where
  /-- Every edge of `H` belongs to `G`. -/
  sub : IsSubgraph H G
  /-- Property (P1): every edge in `H` has degree sum at most `beta`. -/
  upper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta
  /-- Property (P2): every edge in `G \ H` has degree sum at least `betaLo`. -/
  lower : ∀ u v, G (u, v) = true → H (u, v) = false → betaLo ≤ degLeft H u + degRight H v

private theorem nat_sq_sum_le_card_mul_sum_sq {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  exact_mod_cast sq_sum_le_card_mul_sum_sq (s := s) (f := fun x => (f x : ℤ))

omit [Fintype L] [Fintype R] in
private theorem card_filter_mem_le_of_injOn {α β : Type*} [DecidableEq β]
    {M : Finset α} {f : α → β} {S : Finset β}
    (hinj : Set.InjOn f (M : Set α)) :
    (M.filter fun e => f e ∈ S).card ≤ S.card :=
  (Finset.card_image_of_injOn (hinj.mono fun _ h => (Finset.mem_filter.mp h).1)).symm.trans_le <|
    Finset.card_le_card fun _ hx => by
      obtain ⟨_, he, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp he).2

private theorem card_filter_swap (p : L × R → Prop) [DecidablePred p] :
    (Finset.univ.filter fun e : R × L => p e.swap).card =
      (Finset.univ.filter fun e : L × R => p e).card :=
  Finset.card_bij (fun e _ => e.swap)
    (fun _ h => by simpa using h)
    (fun _ _ _ _ h => Prod.swap_injective h)
    (fun e h => ⟨e.swap, by simpa using h, Prod.swap_swap e⟩)

private theorem card_edgeSet_filter_fst [DecidableEq L]
    (H : L × R → Bool) (S : Finset L) :
    ((edgeSet H).filter fun e => e.fst ∈ S).card = ∑ u ∈ S, degLeft H u := by
  rw [edgeSet, Finset.filter_filter, Finset.card_filter, ← Finset.univ_product_univ,
    Finset.sum_product]
  simp only [and_comm (b := _ ∈ S), ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, degLeft, Finset.card_filter]

private theorem card_edgeSet_filter_snd [DecidableEq R]
    (H : L × R → Bool) (S : Finset R) :
    ((edgeSet H).filter fun e => e.snd ∈ S).card = ∑ v ∈ S, degRight H v := by
  rw [edgeSet, Finset.filter_filter, Finset.card_filter, ← Finset.univ_product_univ,
    Finset.sum_product_right]
  simp only [and_comm (b := _ ∈ S), ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, degRight,
    Finset.card_filter]

private theorem sum_degLeft_sq_add_cross_sq_le [DecidableEq L] [DecidableEq R]
    {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    (ZL : Finset L) (CR : Finset R)
    (hEL_to_CR : ∀ e ∈ (edgeSet H).filter (fun e => e.fst ∈ ZL), e.snd ∈ CR) :
    let EL := (edgeSet H).filter fun e => e.fst ∈ ZL
    ∑ u ∈ ZL, (degLeft H u) ^ 2 +
      ∑ v ∈ CR, ((EL.filter fun e => e.snd = v).card) ^ 2 ≤ EL.card * beta := by
  intro EL
  have h1 : ∑ e ∈ EL, degLeft H e.fst + ∑ e ∈ EL, degRight H e.snd ≤ EL.card * beta := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum (g := fun _ => beta) fun ⟨u, v⟩ he =>
      hupper u v (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).trans_eq (by simp)
  have hfL : ∑ e ∈ EL, degLeft H e.fst = ∑ u ∈ ZL, (degLeft H u) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) fun e he => (Finset.mem_filter.mp he).2]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hfib : (EL.filter fun e => e.fst = u) =
        (edgeSet H).filter fun e => e.fst ∈ ({u} : Finset L) :=
      Finset.ext fun _ => by simp only [EL, Finset.mem_filter, Finset.mem_singleton]; grind
    rw [Finset.sum_congr rfl fun _ he => congrArg (degLeft H) (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, sq, hfib, card_edgeSet_filter_fst, Finset.sum_singleton]
  have hfR : ∑ v ∈ CR, ((EL.filter fun e => e.snd = v).card) ^ 2 ≤
      ∑ e ∈ EL, degRight H e.snd := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) hEL_to_CR]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_congr rfl fun _ he => congrArg (degRight H) (Finset.mem_filter.mp he).2,
      Finset.sum_const, smul_eq_mul, sq]
    exact Nat.mul_le_mul_left _ <| Finset.card_le_card_of_injOn Prod.fst
      (fun ⟨_, _⟩ he => by
        simp only [EL, edgeSet, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and] at he ⊢
        exact he.2 ▸ he.1.1)
      fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hu => Prod.ext hu
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  omega

private theorem sum_degRight_sq_add_cross_sq_le [DecidableEq L] [DecidableEq R]
    {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    (ZR : Finset R) (CL : Finset L)
    (hER_to_CL : ∀ e ∈ (edgeSet H).filter (fun e => e.snd ∈ ZR), e.fst ∈ CL) :
    let ER := (edgeSet H).filter fun e => e.snd ∈ ZR
    ∑ v ∈ ZR, (degRight H v) ^ 2 +
      ∑ u ∈ CL, ((ER.filter fun e => e.fst = u).card) ^ 2 ≤ ER.card * beta := by
  intro ER
  let H' : R × L → Bool := fun p => H p.swap
  have h := sum_degLeft_sq_add_cross_sq_le (H := H')
    (fun v u h => Nat.add_comm _ _ ▸ hupper u v h) ZR CL
    (fun ⟨v, u⟩ he => hER_to_CL (u, v) (by simpa [H', edgeSet] using he))
  have hcard_eq : ((edgeSet H').filter fun e => e.fst ∈ ZR).card = ER.card := by
    simp only [ER, H', edgeSet, Finset.filter_filter]
    exact card_filter_swap fun e : L × R => H e = true ∧ e.snd ∈ ZR
  have hfib_eq (u : L) :
      (((edgeSet H').filter fun e => e.fst ∈ ZR).filter fun e => e.snd = u).card =
        (ER.filter fun e => e.fst = u).card := by
    simp only [ER, H', edgeSet, Finset.filter_filter]
    exact card_filter_swap fun e : L × R => (H e = true ∧ e.snd ∈ ZR) ∧ e.fst = u
  simpa only [show ∀ v : R, degLeft H' v = degRight H v from fun _ => rfl, hcard_eq, hfib_eq]
    using h

omit [Fintype L] [Fintype R] in
private theorem card_matching_filter_cover [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching G M) (C : VertexCover L R) :
    M.card ≤ (M.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right).card + C.size := by
  rw [← Finset.card_filter_add_card_filter_not (s := M)
    (p := fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right)]
  refine Nat.add_le_add_left ((Finset.card_le_card (s := M.filter fun e =>
      ¬(e.fst ∉ C.left ∧ e.snd ∉ C.right)) (t := (M.filter fun e => e.fst ∈ C.left) ∪
      (M.filter fun e => e.snd ∈ C.right)) fun e he => by
    simp only [Finset.mem_filter, Finset.mem_union] at he ⊢
    exact (em (e.fst ∈ C.left)).elim (fun hl => .inl ⟨he.1, hl⟩) fun hl =>
      .inr ⟨he.1, by_contra fun hr => he.2 ⟨hl, hr⟩⟩).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_filter_mem_le_of_injOn hM.injOn_fst)
      (card_filter_mem_le_of_injOn hM.injOn_snd)))) _

/-- Pure-`ℕ` EDCS matching approximation theorem via König's theorem ([Koenig1931]) and
Cauchy–Schwarz ([BernsteinStein2015], Theorem 3; [AssadiBernstein2019], Lemma 8): every
`(beta, betaLo)`-EDCS `H` of `G` with `betaLo ≤ beta` satisfies
`2 * betaLo * |M_G| ≤ (2 * beta + betaLo) * |M_H|`. -/
theorem edcs_matching_approx {G H : L × R → Bool} {beta betaLo : ℕ}
    (hEDCS : IsEDCS G H beta betaLo) (hbeta : betaLo ≤ beta)
    {M_H M_G : Finset (L × R)}
    (hMH : IsMaxMatching H M_H)
    (hMG : IsMatching G M_G) :
    2 * betaLo * M_G.card ≤ (2 * beta + betaLo) * M_H.card := by
  classical
  obtain ⟨M₀, C, hM₀, hCmin, hKonig⟩ := exists_maxMatching_eq_minVertexCover H
  have hCeq : C.size = M_H.card := le_antisymm (hKonig ▸ hMH.2 M₀ hM₀.1) (hKonig ▸ hM₀.2 M_H hMH.1)
  let M_out := M_G.filter fun e => e.fst ∉ C.left ∧ e.snd ∉ C.right
  have hMG_le := card_matching_filter_cover hMG C
  by_cases hk0 : M_out.card = 0
  · rw [hk0, Nat.zero_add, hCeq] at hMG_le
    exact (Nat.mul_le_mul_left _ hMG_le).trans (Nat.mul_le_mul_right _ (by omega))
  have hMout_injL : Set.InjOn Prod.fst (M_out : Set (L × R)) :=
    hMG.injOn_fst.mono fun _ h => (Finset.mem_filter.mp h).1
  have hMout_injR : Set.InjOn Prod.snd (M_out : Set (L × R)) :=
    hMG.injOn_snd.mono fun _ h => (Finset.mem_filter.mp h).1
  let ZL := M_out.image Prod.fst
  let ZR := M_out.image Prod.snd
  let EL := (edgeSet H).filter fun e => e.fst ∈ ZL
  let ER := (edgeSet H).filter fun e => e.snd ∈ ZR
  let m := EL.card + ER.card
  have hm_ge : M_out.card * betaLo ≤ m := by
    calc M_out.card * betaLo
        = ∑ _e ∈ M_out, betaLo := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ M_out, (degLeft H e.fst + degRight H e.snd) :=
          Finset.sum_le_sum fun ⟨u, v⟩ he =>
            let ⟨heG, huC, hvC⟩ := Finset.mem_filter.mp he
            hEDCS.lower u v (hMG.1 (u, v) heG)
              (Bool.eq_false_iff.mpr fun hHuv => (hCmin.1 u v hHuv).elim huC hvC)
      _ = m := by
          rw [Finset.sum_add_distrib,
            ← Finset.sum_image (f := degLeft H) fun _ h₁ _ h₂ => hMout_injL h₁ h₂,
            ← Finset.sum_image (f := degRight H) fun _ h₁ _ h₂ => hMout_injR h₁ h₂,
            ← card_edgeSet_filter_fst, ← card_edgeSet_filter_snd]
  by_cases hm0 : m = 0
  · simp [(Nat.mul_eq_zero.mp (Nat.le_zero.mp (hm0 ▸ hm_ge))).resolve_left hk0]
  have hEL_to_CR : ∀ e ∈ EL, e.snd ∈ C.right := fun ⟨_, v⟩ he => by
    obtain ⟨heH, hZL⟩ := Finset.mem_filter.mp he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hZL
    exact (hCmin.1 _ v (Finset.mem_filter.mp heH).2).resolve_left (Finset.mem_filter.mp he').2.1
  have hER_to_CL : ∀ e ∈ ER, e.fst ∈ C.left := fun ⟨u, _⟩ he => by
    obtain ⟨heH, hZR⟩ := Finset.mem_filter.mp he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hZR
    exact (hCmin.1 u _ (Finset.mem_filter.mp heH).2).resolve_right (Finset.mem_filter.mp he').2.2
  let dCR (v : R) := (EL.filter fun e => e.snd = v).card
  let dCL (u : L) := (ER.filter fun e => e.fst = u).card
  set A := ∑ u ∈ ZL, (degLeft H u) ^ 2 + ∑ v ∈ ZR, (degRight H v) ^ 2
  set B := ∑ u ∈ C.left, (dCL u) ^ 2 + ∑ v ∈ C.right, (dCR v) ^ 2
  have hCS_Z : m ^ 2 ≤ (2 * M_out.card) * A := by
    simpa only [Finset.card_disjSum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, ZL, ZR,
      Finset.card_image_of_injOn hMout_injL, Finset.card_image_of_injOn hMout_injR,
      ← two_mul, ← card_edgeSet_filter_fst, ← card_edgeSet_filter_snd, m, A] using
      nat_sq_sum_le_card_mul_sum_sq (ZL.disjSum ZR) (Sum.elim (degLeft H) (degRight H))
  have hCS_C : m ^ 2 ≤ C.size * B := by
    simpa only [Finset.card_disjSum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, dCL, dCR,
      ← Finset.card_eq_sum_card_fiberwise hER_to_CL, ← Finset.card_eq_sum_card_fiberwise hEL_to_CR,
      Nat.add_comm ER.card EL.card, VertexCover.size, m, B] using
      nat_sq_sum_le_card_mul_sum_sq (C.left.disjSum C.right) (Sum.elim dCL dCR)
  have hAB : A + B ≤ m * beta := by
    have hL := sum_degLeft_sq_add_cross_sq_le hEDCS.upper ZL C.right hEL_to_CR
    have hR := sum_degRight_sq_add_cross_sq_le hEDCS.upper ZR C.left hER_to_CL
    calc A + B
        = (∑ u ∈ ZL, (degLeft H u) ^ 2 + ∑ v ∈ C.right, (dCR v) ^ 2) +
            (∑ v ∈ ZR, (degRight H v) ^ 2 + ∑ u ∈ C.left, (dCL u) ^ 2) := by ring
      _ ≤ EL.card * beta + ER.card * beta := Nat.add_le_add hL hR
      _ = m * beta := (Nat.add_mul EL.card ER.card beta).symm
  have hcancel : (C.size + 2 * M_out.card) * betaLo ≤ 2 * C.size * beta := by
    refine Nat.le_of_mul_le_mul_right (c := M_out.card * m) ?_
      (Nat.mul_pos (Nat.pos_of_ne_zero hk0) (Nat.pos_of_ne_zero hm0))
    calc (C.size + 2 * M_out.card) * betaLo * (M_out.card * m)
        = (C.size + 2 * M_out.card) * (M_out.card * betaLo) * m := by ring
      _ ≤ (C.size + 2 * M_out.card) * m * m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_ge)
      _ = C.size * m ^ 2 + 2 * M_out.card * m ^ 2 := by ring
      _ ≤ C.size * (2 * M_out.card * A) + 2 * M_out.card * (C.size * B) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hCS_Z) (Nat.mul_le_mul_left _ hCS_C)
      _ = 2 * M_out.card * C.size * (A + B) := by ring
      _ ≤ 2 * M_out.card * C.size * (m * beta) := Nat.mul_le_mul_left _ hAB
      _ = 2 * C.size * beta * (M_out.card * m) := by ring
  rw [← hCeq]
  calc 2 * betaLo * M_G.card
      ≤ 2 * betaLo * (M_out.card + C.size) := Nat.mul_le_mul_left _ hMG_le
    _ = (C.size + 2 * M_out.card) * betaLo + C.size * betaLo := by ring
    _ ≤ 2 * C.size * beta + C.size * betaLo := Nat.add_le_add_right hcancel _
    _ = (2 * beta + betaLo) * C.size := by ring

omit [Fintype L] [Fintype R] in
private theorem sum_le_mul_card_of_le {α : Type*} (S : Finset α) (f : α → ℕ) {beta : ℕ}
    (hf : ∀ x, f x ≤ beta) : ∑ x ∈ S, f x ≤ beta * S.card :=
  (Finset.sum_le_sum fun x _ => hf x).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- König sparsity bound: any subgraph `H` satisfying (P1) with upper bound `beta` has at most
`beta * |M_H|` edges. -/
theorem card_edgeSet_le_beta_mul_maxMatching {H : L × R → Bool} {beta : ℕ}
    (hupper : ∀ u v, H (u, v) = true → degLeft H u + degRight H v ≤ beta)
    {M_H : Finset (L × R)} (hMH : IsMaxMatching H M_H) :
    (edgeSet H).card ≤ beta * M_H.card := by
  classical
  obtain ⟨M₀, C, hM₀, hCmin, hKonig⟩ := exists_maxMatching_eq_minVertexCover H
  have hCeq : C.size = M_H.card := le_antisymm (hKonig ▸ hMH.2 M₀ hM₀.1) (hKonig ▸ hM₀.2 M_H hMH.1)
  exact (Finset.card_le_card_add_card fun ⟨u, v⟩ he => (hCmin.1 u v (Finset.mem_filter.mp he).2).imp
      (fun hu => Finset.mem_filter.mpr ⟨he, hu⟩) fun hv => Finset.mem_filter.mpr ⟨he, hv⟩).trans <|
    (Nat.add_le_add
      ((card_edgeSet_filter_fst H C.left).symm ▸ sum_le_mul_card_of_le C.left (degLeft H) fun u =>
        (Nat.eq_zero_or_pos _).elim (· ▸ Nat.zero_le _) fun hp =>
          let ⟨v, hv⟩ := Finset.card_pos.mp hp
          (Nat.le_add_right _ _).trans (hupper u v (Finset.mem_filter.mp hv).2))
      ((card_edgeSet_filter_snd H C.right).symm ▸
        sum_le_mul_card_of_le C.right (degRight H) fun v =>
        (Nat.eq_zero_or_pos _).elim (· ▸ Nat.zero_le _) fun hp =>
          let ⟨u, hu⟩ := Finset.card_pos.mp hp
          (Nat.le_add_left _ _).trans (hupper u v (Finset.mem_filter.mp hu).2))).trans_eq
      ((Nat.mul_add beta _ _).symm.trans (congrArg (beta * ·) hCeq))

/-- EDCS sparsity bound: any `(beta, betaLo)`-EDCS `H` of `G` has at most `beta * |M_G|`
edges. -/
theorem edcs_card_le {G H : L × R → Bool} {beta betaLo : ℕ}
    (hEDCS : IsEDCS G H beta betaLo) {M_G : Finset (L × R)} (hMG : IsMaxMatching G M_G) :
    (edgeSet H).card ≤ beta * M_G.card :=
  let ⟨M_H, _, hMH, _, _⟩ := exists_maxMatching_eq_minVertexCover H
  (card_edgeSet_le_beta_mul_maxMatching hEDCS.upper hMH).trans
    (Nat.mul_le_mul_left beta (hMG.2 M_H ⟨fun e he => hEDCS.sub e (hMH.1.1 e he), hMH.1.2⟩))

end Combinatorial

/-! ## Explicit `3/2` Sharpness Witness (`G_ext(k, k)`) -/

/-- Explicit 3-block extremal EDCS subgraph `H_ext(k)` on `Fin (3 * k) × Fin (3 * k)`:
`L = A₁ ⊔ X ⊔ A₃`, `R = B₁ ⊔ Y ⊔ B₃` with complete bipartite cores `X × B₁` and `A₁ × Y`,
and matchings `A₁ ↔ B₃` and `A₃ ↔ B₁`. -/
@[expose] def extremalSubgraph (k : ℕ) : Fin (3 * k) × Fin (3 * k) → Bool := fun p =>
  let u := p.fst.val
  let v := p.snd.val
  decide (
    (k ≤ u ∧ u < 2 * k ∧ v < k) ∨
    (u < k ∧ k ≤ v ∧ v < 2 * k) ∨
    (u < k ∧ v = 2 * k + u) ∨
    (v < k ∧ u = 2 * k + v))

/-- Explicit 3-block extremal bipartite graph `G_ext(k)` adding the matching `X ↔ Y` to
`extremalSubgraph k`. -/
@[expose] def extremalGraph (k : ℕ) : Fin (3 * k) × Fin (3 * k) → Bool := fun p =>
  let u := p.fst.val
  let v := p.snd.val
  extremalSubgraph k p || decide (k ≤ u ∧ u < 2 * k ∧ v = u)

private theorem card_fin_interval {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b).card = b - a :=
  (Finset.card_bij (t := Finset.range (b - a)) (fun v _ => v.val - a)
    (fun _ hv => Finset.mem_range.mpr (by simp only [Finset.mem_filter] at hv; omega))
    (fun _ h₁ _ h₂ heq => Fin.ext (by simp only [Finset.mem_filter] at h₁ h₂; omega))
    fun i hi => let hi' := Finset.mem_range.mp hi
      ⟨⟨a + i, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        by dsimp only; omega⟩).trans (Finset.card_range _)

private theorem degLeft_extremalSubgraph (k : ℕ) (u : Fin (3 * k)) :
    degLeft (extremalSubgraph k) u =
      if u.val < k then k + 1 else if u.val < 2 * k then k else 1 := by
  have hu := u.isLt
  unfold degLeft
  split_ifs with h1 h2
  · rw [show (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        insert ⟨2 * k + u.val, by omega⟩
          (Finset.univ.filter fun v : Fin (3 * k) => k ≤ v.val ∧ v.val < 2 * k) from
        Finset.ext fun _ => by
          simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
          omega,
      Finset.card_insert_of_notMem (by simp),
      card_fin_interval (n := 3 * k) (a := k) (b := 2 * k) (by omega) (by omega)]
    omega
  · rw [show (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        Finset.univ.filter fun v : Fin (3 * k) => 0 ≤ v.val ∧ v.val < k from
        Finset.ext fun _ => by
          simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq]
          omega,
      card_fin_interval (n := 3 * k) (a := 0) (b := k) (by omega) (by omega), Nat.sub_zero]
  · rw [show (Finset.univ.filter fun v : Fin (3 * k) => extremalSubgraph k (u, v) = true) =
        {⟨u.val - 2 * k, by omega⟩} from
        Finset.ext fun _ => by
          simp only [extremalSubgraph, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff]
          omega,
      Finset.card_singleton]

private theorem extremalSubgraph_symm (k : ℕ) (u v : Fin (3 * k)) :
    extremalSubgraph k (u, v) = extremalSubgraph k (v, u) := by
  simp only [extremalSubgraph, decide_eq_decide]
  tauto

private theorem degRight_extremalSubgraph (k : ℕ) (v : Fin (3 * k)) :
    degRight (extremalSubgraph k) v =
      if v.val < k then k + 1 else if v.val < 2 * k then k else 1 := by
  have : degRight (extremalSubgraph k) v = degLeft (extremalSubgraph k) v :=
    congrArg Finset.card (Finset.ext fun u => by simp [extremalSubgraph_symm])
  exact this.trans (degLeft_extremalSubgraph k v)

/-- Exact `3/2` sharpness witness for EDCS matching approximation: for every `k : ℕ`,
`extremalSubgraph k` is a `(2 * k + 1, 2 * k)`-EDCS of `extremalGraph k` with maximum matching
sizes `μ(G) = 3 * k` and `μ(H) = 2 * k`. -/
theorem edcs_extremal_three_half_tight (k : ℕ) :
    IsEDCS (extremalGraph k) (extremalSubgraph k) (2 * k + 1) (2 * k) ∧
    (∃ M_G, IsMaxMatching (extremalGraph k) M_G ∧ M_G.card = 3 * k) ∧
    (∃ M_H, IsMaxMatching (extremalSubgraph k) M_H ∧ M_H.card = 2 * k) := by
  let partner : Fin (3 * k) → Fin (3 * k) := fun u =>
    if h1 : u.val < k then ⟨2 * k + u.val, by omega⟩
    else if h2 : u.val < 2 * k then u
    else ⟨u.val - 2 * k, by omega⟩
  have hpart_inj : Function.Injective partner := fun u₁ u₂ heq => by
    dsimp only [partner] at heq
    split_ifs at heq <;> simp only [Fin.ext_iff] at heq <;> exact Fin.ext (by omega)
  have hmk_match {G : Fin (3 * k) × Fin (3 * k) → Bool} (S : Finset (Fin (3 * k)))
      (hG : ∀ u ∈ S, G (u, partner u) = true) :
      IsMatching G (S.image fun u => (u, partner u)) ∧
        (S.image fun u => (u, partner u)).card = S.card :=
    have hmem {u v} : (u, v) ∈ S.image (fun u => (u, partner u)) ↔ u ∈ S ∧ partner u = v := by simp
    ⟨⟨fun _ he => let ⟨u, hu, heq⟩ := Finset.mem_image.mp he; heq ▸ hG u hu,
      fun _ _ _ h₁ h₂ => (hmem.mp h₁).2.symm.trans (hmem.mp h₂).2,
      fun _ _ _ h₁ h₂ => hpart_inj ((hmem.mp h₁).2.trans (hmem.mp h₂).2.symm)⟩,
      Finset.card_image_of_injective S fun _ _ h => (Prod.mk.inj h).1⟩
  refine ⟨⟨fun e he => by simp [extremalGraph, he], fun u v hH => by
      rw [degLeft_extremalSubgraph, degRight_extremalSubgraph]
      simp only [extremalSubgraph, decide_eq_true_eq] at hH
      split_ifs <;> omega,
    fun u v hG hH => by
      rw [degLeft_extremalSubgraph, degRight_extremalSubgraph]
      simp only [extremalGraph, hH, Bool.false_or, decide_eq_true_eq] at hG
      split_ifs <;> omega⟩, ?_, ?_⟩
  · obtain ⟨hMG, hcard⟩ := hmk_match (G := extremalGraph k) Finset.univ fun u _ => by
      dsimp only [extremalGraph, extremalSubgraph, partner]
      split_ifs <;> simp <;> omega
    have hcard' : (Finset.univ.image fun u => (u, partner u)).card = 3 * k := by simpa using hcard
    exact ⟨_, ⟨hMG, fun M' hM' => hcard'.symm ▸ by simpa using hM'.card_le_card_left⟩, hcard'⟩
  · let S : Finset (Fin (3 * k)) := Finset.univ.filter fun u => ¬(k ≤ u.val ∧ u.val < 2 * k)
    obtain ⟨hMH, hcard⟩ := hmk_match (G := extremalSubgraph k) S fun u hu => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      dsimp only [extremalSubgraph, partner]
      split_ifs <;> simp <;> omega
    have hScard : S.card = 2 * k := by
      have := card_fin_interval (n := 3 * k) (a := k) (b := 2 * k) (by omega) (by omega)
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (3 * k))))
        (p := fun u => k ≤ u.val ∧ u.val < 2 * k)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      dsimp only [S]
      omega
    let C : VertexCover (Fin (3 * k)) (Fin (3 * k)) :=
      ⟨Finset.univ.filter fun u => u.val < k, Finset.univ.filter fun v => v.val < k⟩
    have hCsize : C.size = 2 * k := by
      have hlt : (Finset.univ.filter fun u : Fin (3 * k) => u.val < k).card = k := by
        simpa using card_fin_interval (n := 3 * k) (a := 0) (b := k) (by omega) (by omega)
      simp only [VertexCover.size, C, hlt, Nat.two_mul]
    exact ⟨_, ⟨hMH, fun M' hM' => (hcard.trans hScard).symm ▸ hCsize ▸
      card_le_size_of_matching_vertexCover hM' fun u v hH => by
        simp only [extremalSubgraph, decide_eq_true_eq] at hH
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        omega⟩, hcard.trans hScard⟩

/-! ## Truncated `K`-Phase Hopcroft–Karp and Lazy Epoch Preservation -/

private theorem hkLoop_truncated_approx {m r : ℕ} {G : Fin m × Fin r → Bool}
    {adj : Fin m → List (Fin r)} (hadj : BipAdjValid G adj) :
    ∀ (fuel t : ℕ) (mate : Vector (Option (Fin m)) r),
      IsMatching G (mateMatching mate) →
      NoShortAug G (mateMatching mate) t →
      let res := hkLoop G adj fuel t mate
      IsMatching G (mateMatching res.mate) ∧
        ∀ M' : Finset (Fin m × Fin r), IsMatching G M' →
          (t + fuel) * M'.card ≤ (t + fuel + 1) * (mateMatching res.mate).card
  | 0, t, mate, hM, hno =>
    ⟨hM, fun M' hM' => by
      simpa only [hkLoop, Nat.add_zero] using card_mul_le_of_noShortAug hM hM' hno⟩
  | fuel + 1, t, mate, hM, hno => by
    dsimp only [hkLoop]
    set b := hkBfs G adj mate with hb_def
    have hb_spec : HKBfsSpec G (mateMatching mate) b := hb_def ▸ hkBfs_spec hadj (mate := mate)
    split_ifs with hf
    · obtain ⟨v, hv_alt, hv_free⟩ := hb_spec.found_true hf
      have ht_le : t ≤ b.k := by_contra fun hlt => hv_free (hno b.k (by omega) hv_alt)
      obtain ⟨N, hN, hmate_aug⟩ := hkPhase_spec hadj hM hb_spec.exact
      have hrec := hkLoop_truncated_approx hadj fuel (t + 1) (hkPhase G adj mate b.dist b.k)
        (hmate_aug ▸ hN.isMatching_augment hM)
        ((hmate_aug ▸ hN.noShortAug_augment hb_spec.noShort).mono (Nat.succ_le_succ ht_le))
      exact ⟨hrec.1, fun M' hM'' => by
        simpa only [show t + (fuel + 1) = (t + 1) + fuel by omega] using hrec.2 M' hM''⟩
    · have hbf := hb_spec.found_false (Bool.eq_false_iff.mpr hf)
      have hmax := (isMaxMatching_isMinVertexCover_of_stable hM hbf.1 hbf.2.1).1
      exact ⟨hM, fun M' hM' =>
        (Nat.mul_le_mul_left _ (hmax.2 M' hM')).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

/-- Running at most `K` phases of Hopcroft–Karp ([HopcroftKarp1973]) from the empty matching
produces a matching `M₀` satisfying `K * |M'| ≤ (K + 1) * |M₀|` for every matching `M'` of `G`. -/
theorem truncated_hk_approx {m r : ℕ} {G : Fin m × Fin r → Bool}
    {adj : Fin m → List (Fin r)} (hadj : BipAdjValid G adj) (K : ℕ) :
    let res := hkLoop G adj K 0 (Vector.replicate r none)
    IsMatching G (mateMatching res.mate) ∧
      ∀ M' : Finset (Fin m × Fin r), IsMatching G M' →
        K * M'.card ≤ (K + 1) * (mateMatching res.mate).card := by
  simpa only [Nat.zero_add] using hkLoop_truncated_approx hadj K 0 (Vector.replicate r none)
    (by rw [mateMatching_replicate_none]; exact ⟨by simp, by simp, by simp⟩)
    (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- Restricting a matching `M` of `G₁` to the edges present in `G₂` yields a valid matching
`M ∩ edgeSet G₂` of `G₂` losing at most `|E(G₁) \ E(G₂)|` edges. -/
theorem isMatching_inter_edgeSet {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G₁ : L × R → Bool} (G₂ : L × R → Bool)
    {M : Finset (L × R)} (hM : IsMatching G₁ M) :
    IsMatching G₂ (M ∩ edgeSet G₂) ∧
      M.card ≤ (M ∩ edgeSet G₂).card + (edgeSet G₁ \ edgeSet G₂).card := by
  refine ⟨⟨fun e he => (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2,
    fun u v₁ v₂ h₁ h₂ => hM.2.1 u v₁ v₂ (Finset.mem_inter.mp h₁).1 (Finset.mem_inter.mp h₂).1,
    fun u₁ u₂ v h₁ h₂ => hM.2.2 u₁ u₂ v (Finset.mem_inter.mp h₁).1 (Finset.mem_inter.mp h₂).1⟩,
    (Finset.card_le_card fun e he => ?_).trans (Finset.card_union_le _ _)⟩
  by_cases h2 : e ∈ edgeSet G₂
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, h2⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.1 e he⟩, h2⟩)

/-- Dynamic lazy-epoch preservation lemma ([GuptaPeng2013], Section 3.2, Lemma 3.1): if `M₀` is a
matching of `G₀` satisfying `A * |M'| ≤ B * |M₀|` for all matchings `M'` of `G₀`, and a lazily
pruned subset `M_curr ⊆ M₀ ∩ edgeSet G_curr` satisfies the combined update budget
`|M₀| + |E(G_curr) \ E(G₀)| ≤ |M_curr| + d` (equivalently
`(|M₀| - |M_curr|) + |E(G_curr) \ E(G₀)| ≤ d`) with `d * q ≤ p * |M₀|` and `p < q`
(`ε' = p / q ∈ [0, 1)`), then `M_curr` is a valid matching of `G_curr` and every matching `M'` of
`G_curr` satisfies the tight `(1 + ε) / (1 - ε')` ratio bound
`A * (q - p) * |M'| ≤ q * B * |M_curr|`. For `2 * p ≤ q` (`ε' ≤ 1/2`), this directly implies the
Gupta–Peng `(1 + 2ε + 2ε')` approximation bound. -/
theorem epoch_approx_preserved_of_subset {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    {G₀ G_curr : L × R → Bool} {M₀ M_curr : Finset (L × R)} {A B p q d : ℕ}
    (hpq : p < q)
    (hM₀ : IsMatching G₀ M₀)
    (hM_sub : M_curr ⊆ M₀ ∩ edgeSet G_curr)
    (hd_le : d * q ≤ p * M₀.card)
    (hUpdate : M₀.card + (edgeSet G_curr \ edgeSet G₀).card ≤ M_curr.card + d)
    (hEpoch0 : ∀ M' : Finset (L × R), IsMatching G₀ M' → A * M'.card ≤ B * M₀.card) :
    IsMatching G_curr M_curr ∧
      ∀ M' : Finset (L × R), IsMatching G_curr M' →
        A * (q - p) * M'.card ≤ q * B * M_curr.card := by
  have hM_curr : IsMatching G_curr M_curr :=
    ⟨fun _ he => (Finset.mem_filter.mp (Finset.mem_inter.mp (hM_sub he)).2).2,
     fun u v₁ v₂ h₁ h₂ => hM₀.2.1 u v₁ v₂
       (Finset.mem_inter.mp (hM_sub h₁)).1 (Finset.mem_inter.mp (hM_sub h₂)).1,
     fun u₁ u₂ v h₁ h₂ => hM₀.2.2 u₁ u₂ v
       (Finset.mem_inter.mp (hM_sub h₁)).1 (Finset.mem_inter.mp (hM_sub h₂)).1⟩
  refine ⟨hM_curr, fun M' hM' => ?_⟩
  obtain ⟨hM'_old, hsplit'⟩ := isMatching_inter_edgeSet G₀ hM'
  by_cases hM0 : M₀.card = 0
  · have hcurr0 : M_curr.card = 0 :=
      Nat.eq_zero_of_le_zero
        ((Finset.card_le_card (hM_sub.trans Finset.inter_subset_left)).trans hM0.le)
    have hd0 : d = 0 := by
      have : d * q = 0 := Nat.eq_zero_of_le_zero (by simpa only [hM0, Nat.mul_zero] using hd_le)
      exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
    have hA0 : A * (M' ∩ edgeSet G₀).card = 0 :=
      Nat.eq_zero_of_le_zero (by simpa only [hM0, Nat.mul_zero] using hEpoch0 _ hM'_old)
    have hsplit0 : M'.card ≤ (M' ∩ edgeSet G₀).card := by omega
    have hAM0 : A * M'.card = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.mul_le_mul_left A hsplit0).trans hA0.le)
    calc A * (q - p) * M'.card
        = (q - p) * (A * M'.card) := by ring
      _ = 0 := by rw [hAM0, Nat.mul_zero]
      _ ≤ q * B * M_curr.card := Nat.zero_le _
  · have hAB : A ≤ B :=
      Nat.le_of_mul_le_mul_right (hEpoch0 M₀ hM₀) (Nat.pos_of_ne_zero hM0)
    set kIns := (edgeSet G_curr \ edgeSet G₀).card
    have hbudget : (q - p) * M₀.card + q * kIns ≤ q * M_curr.card := by
      have h1 : q * M₀.card + q * kIns ≤ q * M_curr.card + d * q := by
        simpa only [Nat.mul_add, Nat.mul_comm q d] using Nat.mul_le_mul_left q hUpdate
      have h2 : (q - p) * M₀.card + p * M₀.card = q * M₀.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hpq.le]
      omega
    calc A * (q - p) * M'.card
        ≤ A * (q - p) * ((M' ∩ edgeSet G₀).card + kIns) := Nat.mul_le_mul_left _ hsplit'
      _ = (q - p) * (A * (M' ∩ edgeSet G₀).card) + (q - p) * (A * kIns) := by ring
      _ ≤ (q - p) * (B * M₀.card) + q * (B * kIns) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (hEpoch0 _ hM'_old))
            (Nat.mul_le_mul (Nat.sub_le q p) (Nat.mul_le_mul_right _ hAB))
      _ = B * ((q - p) * M₀.card + q * kIns) := by ring
      _ ≤ B * (q * M_curr.card) := Nat.mul_le_mul_left _ hbudget
      _ = q * B * M_curr.card := by ring

/-- Two-graph snapshot lazy-epoch preservation corollary ([GuptaPeng2013], Section 3.2,
Lemma 3.1): specializing `epoch_approx_preserved_of_subset` to `M_curr := M₀ ∩ edgeSet G_curr`
under the combined symmetric-difference update budget
`|E(G₀) \ E(G_curr)| + |E(G_curr) \ E(G₀)| ≤ d` (`d * q ≤ p * |M₀|`, `p < q`) certifies both
`IsMatching G_curr M_curr` and the tight `(1 + ε) / (1 - ε')` ratio bound
`A * (q - p) * |M'| ≤ q * B * |M_curr|` for every matching `M'` of `G_curr`. -/
theorem epoch_approx_preserved {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G₀ G_curr : L × R → Bool} {M₀ : Finset (L × R)} {A B p q d : ℕ}
    (hpq : p < q)
    (hM₀ : IsMatching G₀ M₀)
    (hd_le : d * q ≤ p * M₀.card)
    (hUpdate : (edgeSet G₀ \ edgeSet G_curr).card + (edgeSet G_curr \ edgeSet G₀).card ≤ d)
    (hEpoch0 : ∀ M' : Finset (L × R), IsMatching G₀ M' → A * M'.card ≤ B * M₀.card) :
    let M_curr := M₀ ∩ edgeSet G_curr
    IsMatching G_curr M_curr ∧
      ∀ M' : Finset (L × R), IsMatching G_curr M' →
        A * (q - p) * M'.card ≤ q * B * M_curr.card :=
  epoch_approx_preserved_of_subset hpq hM₀ Finset.Subset.rfl hd_le
    (by
      have hloss := (isMatching_inter_edgeSet G_curr hM₀).2
      omega)
    hEpoch0

/-! ### Inline Gupta–Peng Lemma 3.1 Tightness and Boundary Witnesses -/

/-- Exact factor-`2` sharpness on `K_{2,2} - (0, 0)` (`ε = 0, ε' = 1/2`, attained by
`{(0, 1), (1, 0)}`) and non-unit-fraction `ε' = 2/5` mixed delete+insert witness
(`3 * |M'| ≤ 5 * |M_curr|`). -/
private example :
    (let G₁ : Fin 2 × Fin 2 → Bool := fun e => decide (e ≠ (0, 0))
     let M₀ : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
     IsMatching G₁ (M₀ ∩ edgeSet G₁) ∧
       IsMatching G₁ {(0, 1), (1, 0)} ∧
       ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).card = 2 * (M₀ ∩ edgeSet G₁).card ∧
       ∀ M' : Finset (Fin 2 × Fin 2), IsMatching G₁ M' →
         M'.card ≤ 2 * (M₀ ∩ edgeSet G₁).card) ∧
    (let G₁ : Fin 6 × Fin 6 → Bool := fun ⟨u, v⟩ => decide (u = v ∧ (u.val < 4 ∨ u.val = 5))
     let M₀ : Finset (Fin 6 × Fin 6) := {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)}
     IsMatching G₁ (M₀ ∩ edgeSet G₁) ∧
       ∀ M' : Finset (Fin 6 × Fin 6), IsMatching G₁ M' →
         3 * M'.card ≤ 5 * (M₀ ∩ edgeSet G₁).card) := by
  refine ⟨?_, ?_⟩
  · have hEp0 : ∀ M' : Finset (Fin 2 × Fin 2), IsMatching (fun _ => true) M' →
        1 * M'.card ≤ 1 * ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)).card := fun M' hM' => by
      have hle := hM'.card_le_card_left
      have hcard : ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)).card = 2 := by decide
      have hfin : Fintype.card (Fin 2) = 2 := by decide
      omega
    obtain ⟨hM, hB⟩ := epoch_approx_preserved (G₀ := fun _ : Fin 2 × Fin 2 => true)
      (G_curr := fun e : Fin 2 × Fin 2 => decide (e ≠ (0, 0)))
      (M₀ := {(0, 0), (1, 1)}) (A := 1) (B := 1) (p := 1) (q := 2) (d := 1)
      (by decide) (by decide) (by decide) (by decide) hEp0
    exact ⟨hM, by decide, by decide, fun M' hM' => by
      simpa only [Nat.reduceSub, Nat.one_mul, Nat.mul_one] using hB M' hM'⟩
  · let G₀ : Fin 6 × Fin 6 → Bool := fun ⟨u, v⟩ => decide (u = v ∧ u.val < 5)
    let M₀ : Finset (Fin 6 × Fin 6) := {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)}
    have hEp0 : ∀ M' : Finset (Fin 6 × Fin 6), IsMatching G₀ M' → 1 * M'.card ≤ 1 * M₀.card :=
      fun M' hM' => by
        have hle := Finset.card_le_card (s := M') (t := edgeSet G₀) fun e he =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'.1 e he⟩
        have hG0 : (edgeSet G₀).card = 5 := by decide
        have hM0 : M₀.card = 5 := by decide
        omega
    obtain ⟨hM, hB⟩ := epoch_approx_preserved (G₀ := G₀)
      (G_curr := fun ⟨u, v⟩ => decide (u = v ∧ (u.val < 4 ∨ u.val = 5)))
      (M₀ := M₀) (A := 1) (B := 1) (p := 2) (q := 5) (d := 2)
      (by decide) (by decide) (by decide) (by decide) hEp0
    exact ⟨hM, fun M' hM' => by
      simpa only [Nat.reduceSub, Nat.one_mul, Nat.mul_one] using hB M' hM'⟩

/-- Empty-matching boundary (`M₀ = ∅, d = 0, p = 0, q = 1` with `A > B`) and the pure-`ℕ`
Gupta–Peng `(1 + 2ε + 2ε')` consequence for `2 * p ≤ q` (`0 < q`) and `A ≤ B`. -/
private example :
    (let G₀ : Fin 1 × Fin 1 → Bool := fun _ => false
     IsMatching G₀ ((∅ : Finset (Fin 1 × Fin 1)) ∩ edgeSet G₀) ∧
       ∀ M' : Finset (Fin 1 × Fin 1), IsMatching G₀ M' →
         3 * (1 - 0) * M'.card ≤ 1 * 1 * ((∅ : Finset (Fin 1 × Fin 1)) ∩ edgeSet G₀).card) ∧
    (∀ (A B p q m m' : ℕ), 0 < q → 2 * p ≤ q → A ≤ B →
      A * (q - p) * m' ≤ q * B * m → q * A * m' ≤ (q * (2 * B - A) + 2 * p * A) * m) := by
  refine ⟨epoch_approx_preserved (G₀ := fun _ : Fin 1 × Fin 1 => false)
    (G_curr := fun _ : Fin 1 × Fin 1 => false) (M₀ := ∅) (A := 3) (B := 1) (p := 0) (q := 1)
    (d := 0) (by decide) (by decide) (by decide) (by decide) fun M' hM' => by
      have h0 : M' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
        Bool.false_ne_true (hM'.1 e he)
      simp only [h0, Finset.card_empty, Nat.mul_zero, le_rfl], ?_⟩
  intro A B p q m m' hq h2p hAB hbound
  obtain ⟨e, rfl⟩ : ∃ e, B = A + e := ⟨B - A, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * p + r := ⟨q - 2 * p, by omega⟩
  have hsub1 : 2 * p + r - p = p + r := by omega
  have hsub2 : 2 * (A + e) - A = A + 2 * e := by omega
  rw [hsub1] at hbound
  rw [hsub2]
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < p + r)
  calc (p + r) * ((2 * p + r) * A * m')
      = (2 * p + r) * (A * (p + r) * m') := by ring
    _ ≤ (2 * p + r) * ((2 * p + r) * (A + e) * m) := Nat.mul_le_mul_left _ hbound
    _ ≤ (p + r) * (((2 * p + r) * (A + 2 * e) + 2 * p * A) * m) := by
        have hgap : (p + r) * (((2 * p + r) * (A + 2 * e) + 2 * p * A) * m) =
            (2 * p + r) * ((2 * p + r) * (A + e) * m) +
            r * ((2 * p + r) * e + p * A) * m := by ring
        omega

end Cslib.Algorithms.Lean.MaxFlow.EDCS

end
