/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.HPV.BlockTrajectory
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-pushdown graphs and the PPST (1983) segregator theorem

Formalizes the combinatorial core of
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983]:

1. **Non-crossing DAGs (`IsNonCrossing`, `card_edges_nonCrossing_le`):** every non-crossing
   directed graph on `Fin m` (`u < v`, no `u₁ < u₂ < v₁ < v₂`) has at most `2 * m` edges, and
   condensing into contiguous blocks of size `s` preserves the non-crossing property.
2. **Multi-pushdown graphs (`MultiPushdownGraph`) and HPV schedule embedding:** every
   `k`-work-tape `Turing.MultiTapePTM.Schedule k q` induces a `MultiPushdownGraph (2 * k + 1) q`
   (`scheduleMultiPushdownGraph`) covering the control spine `(i - 1) → i` and all 3-block window
   provider edges `prevSlot σ i ℓ η = some (j, η')`, by splitting each work tape into right- and
   left-excursion non-crossing layers.
3. **PPST Segregator Theorem (`exists_segregator_multiPushdown_logStar`):** using a tower of `t`
   nested power-of-two block partitions, pigeonhole over disjoint level-edge classes, and
   high-in-degree block pruning on the condensed non-crossing graph, every
   `G : MultiPushdownGraph r N` admits a segregator `J : Finset (Fin N)` with
   `#J = O(r · N / Nat.logStar N)` and
   `#(ancestorsAvoiding G J v) = O(r · N / Nat.logStar N)` for every vertex `v : Fin N`.

## Main definitions

* `Cslib.Complexity.PPST.IsNonCrossing`: non-crossing topological edge relation on `Fin m`.
* `Cslib.Complexity.PPST.MultiPushdownGraph`: union of `r` non-crossing in-degree-`≤ 1` DAGs on
  `Fin N` (generalizing the multi-pushdown graph class `H_r(N)`).
* `Cslib.Complexity.PPST.scheduleMultiPushdownGraph`: embedding of an HPV block movement schedule
  into `MultiPushdownGraph (2 * k + 1) q`.
* `Cslib.Complexity.PPST.ancestorsAvoiding`: `J`-avoiding ancestor cone of a vertex `v`.

## Main results

* `Cslib.Complexity.PPST.card_edges_nonCrossing_le`: outerplanar `≤ 2 * m` edge bound.
* `Cslib.Complexity.PPST.scheduleMultiPushdownGraph_adj_of_prevSlot`: all HPV window dependencies
  are edges of `scheduleMultiPushdownGraph`.
* `Cslib.Complexity.PPST.exists_segregator_multiPushdown_logStar`: PPST segregator theorem.

## References

* [W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter, *On Determinism Versus Non-Determinism
  and Related Problems*, FOCS 1983][PaulPippengerSzemerediTrotter1983]
-/

public section

namespace Cslib.Complexity.PPST

open Finset Turing.MultiTapePTM Cslib.Complexity.HPV

/-! ### Part 1: Non-crossing DAGs and the outerplanar edge bound -/

/-- A topological edge relation `R` on `Fin m` is *non-crossing* if every edge goes forward
(`u < v`) and no two edges interleave (`u₁ < u₂ < v₁ < v₂`). -/
@[expose] def IsNonCrossing {m : ℕ} (R : Fin m → Fin m → Prop) : Prop :=
  (∀ u v, R u v → u < v) ∧
  ∀ u₁ v₁ u₂ v₂, R u₁ v₁ → R u₂ v₂ → ¬ (u₁ < u₂ ∧ u₂ < v₁ ∧ v₁ < v₂)

private lemma IsNonCrossing.preimage {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f)
    {R : Fin m → Fin m → Prop} (hnc : IsNonCrossing R) :
    IsNonCrossing (fun a b => R (f a) (f b)) :=
  ⟨fun _ _ h => hf.lt_iff_lt.mp (hnc.1 _ _ h),
    fun _ _ _ _ h₁ h₂ hc => hnc.2 _ _ _ _ h₁ h₂ ⟨hf hc.1, hf hc.2.1, hf hc.2.2⟩⟩

private lemma card_edges_nonCrossing_no_chord {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (hm : 2 ≤ m) (hnc : IsNonCrossing R)
    (hchord : ∀ p q : Fin m, R p q → p.val + 1 < q.val → p.val = 0 ∧ m ≤ q.val + 1) :
    #(univ.filter fun p : Fin m × Fin m => R p.1 p.2) ≤ 2 * m - 3 := by
  classical
  let E := univ.filter fun p : Fin m × Fin m => R p.1 p.2
  let adjImg : Finset (Fin m × Fin m) :=
    (univ.erase ⟨m - 1, by omega⟩).image fun i => (i, ⟨min (i.val + 1) (m - 1), by omega⟩)
  let outerImg : Finset (Fin m × Fin m) :=
    if 3 ≤ m then {(⟨0, by omega⟩, ⟨m - 1, by omega⟩)} else ∅
  have hsub : E ⊆ adjImg ∪ outerImg := by
    intro ⟨u, v⟩ huv
    have hR := (mem_filter.mp huv).2
    have hlt : u.val < v.val := hnc.1 u v hR
    rw [mem_union]
    by_cases hadj : u.val + 1 = v.val
    · exact Or.inl (mem_image.mpr ⟨u, mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega),
        mem_univ _⟩, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩)
    · have h0 := hchord u v hR (by omega)
      refine Or.inr ?_
      simp only [outerImg, show 3 ≤ m by omega, ↓reduceIte, mem_singleton]
      exact Prod.ext (Fin.ext h0.1) (Fin.ext (by dsimp only; omega))
  have hcard_adj : #adjImg ≤ m - 1 := card_image_le.trans (by simp)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have houter : #outerImg = if 3 ≤ m then 1 else 0 := by
    split_ifs with h <;> simp [outerImg, h]
  change #E ≤ 2 * m - 3
  split_ifs at houter <;> omega

/-- Outerplanar edge bound: every non-crossing relation on `Fin m` (`m ≥ 2`) has at most
`2 * m - 3` edges. -/
private theorem card_edges_nonCrossing_le_two_mul_sub_three :
    ∀ (m : ℕ) (R : Fin m → Fin m → Prop) [DecidableRel R],
      2 ≤ m → IsNonCrossing R →
      #(univ.filter fun p : Fin m × Fin m => R p.1 p.2) ≤ 2 * m - 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro R _ hm hnc
    classical
    by_cases hchord : ∃ p q : Fin m, R p q ∧ p.val + 1 < q.val ∧ (0 < p.val ∨ q.val + 1 < m)
    · obtain ⟨p, q, hpq, hgap, hstrict⟩ := hchord
      let mA : ℕ := q.val - p.val + 1
      let mB : ℕ := m - (q.val - p.val) + 1
      let fA (i : Fin mA) : Fin m := ⟨p.val + i.val, by omega⟩
      let fB (i : Fin mB) : Fin m :=
        if _ : i.val ≤ p.val then ⟨i.val, by omega⟩ else ⟨q.val + (i.val - (p.val + 1)), by omega⟩
      have hfA_mono : StrictMono fA := fun _ _ hab => Nat.add_lt_add_left hab p.val
      have hfB_mono : StrictMono fB := fun a b hab => by
        dsimp only [fB]
        split_ifs <;> grind
      let imgA :=
        (univ.filter fun x : Fin mA × Fin mA => R (fA x.1) (fA x.2)).image (Prod.map fA fA)
      let imgB :=
        (univ.filter fun x : Fin mB × Fin mB => R (fB x.1) (fB x.2)).image (Prod.map fB fB)
      have hcardA : #imgA ≤ 2 * mA - 3 :=
        card_image_le.trans (ih mA (by omega) _ (by omega) (hnc.preimage hfA_mono))
      have hcardB : #imgB ≤ 2 * mB - 3 :=
        card_image_le.trans (ih mB (by omega) _ (by omega) (hnc.preimage hfB_mono))
      have hmem {k : ℕ} {f : Fin k → Fin m} {a b : Fin k} {u v : Fin m}
          (hu : f a = u) (hv : f b = v) (hR : R u v) :
          (u, v) ∈ (univ.filter fun x : Fin k × Fin k => R (f x.1) (f x.2)).image (Prod.map f f) :=
        mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hu.symm ▸ hv.symm ▸ hR⟩, Prod.ext hu hv⟩
      let idx (w : Fin m) (hw : w.val ≤ p.val ∨ q.val ≤ w.val) : Fin mB :=
        if _ : w.val ≤ p.val then ⟨w.val, by omega⟩ else ⟨p.val + 1 + (w.val - q.val), by omega⟩
      have hfB_idx (w : Fin m) (hw : w.val ≤ p.val ∨ q.val ≤ w.val) : fB (idx w hw) = w := by
        apply Fin.ext
        dsimp only [fB, idx]
        split_ifs <;> grind
      have hsub : (univ.filter fun e : Fin m × Fin m => R e.1 e.2) ⊆ imgA ∪ imgB := by
        intro ⟨u, v⟩ huv
        have hR : R u v := (mem_filter.mp huv).2
        have huv_lt : u < v := hnc.1 u v hR
        rw [mem_union]
        by_cases hInA : p.val ≤ u.val ∧ v.val ≤ q.val
        · exact Or.inl (hmem (a := ⟨u.val - p.val, by omega⟩) (b := ⟨v.val - p.val, by omega⟩)
            (Fin.ext (by dsimp only [fA]; omega)) (Fin.ext (by dsimp only [fA]; omega)) hR)
        · have hnot_u : u.val ≤ p.val ∨ q.val ≤ u.val := by_contra fun _ =>
            hnc.2 p q u v hpq hR (by grind)
          have hnot_v : v.val ≤ p.val ∨ q.val ≤ v.val := by_contra fun _ =>
            hnc.2 u v p q hR hpq (by grind)
          exact Or.inr (hmem (hfB_idx u hnot_u) (hfB_idx v hnot_v) hR)
      have hpq_inter : (p, q) ∈ imgA ∩ imgB :=
        mem_inter.mpr
          ⟨hmem (a := ⟨0, by omega⟩) (b := ⟨q.val - p.val, by omega⟩)
            (Fin.ext (by dsimp only [fA]; omega)) (Fin.ext (by dsimp only [fA]; omega)) hpq,
           hmem (hfB_idx p (Or.inl le_rfl)) (hfB_idx q (Or.inr le_rfl)) hpq⟩
      have hcard_inter : 1 ≤ #(imgA ∩ imgB) := card_pos.mpr ⟨(p, q), hpq_inter⟩
      have := card_union_add_card_inter imgA imgB
      have := card_le_card hsub
      omega
    · exact card_edges_nonCrossing_no_chord R hm hnc fun p q hpq hgap => by grind

/-- Every non-crossing relation on `Fin m` has at most `2 * m` edges. -/
theorem card_edges_nonCrossing_le {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (hnc : IsNonCrossing R) :
    #(univ.filter fun p : Fin m × Fin m => R p.1 p.2) ≤ 2 * m := by
  rcases lt_or_ge m 2 with hm | hm
  · have hemp : (univ.filter fun p : Fin m × Fin m => R p.1 p.2) = ∅ :=
      filter_eq_empty_iff.mpr fun ⟨u, v⟩ _ hR => by
        have := hnc.1 u v hR
        omega
    simp [hemp]
  · exact (card_edges_nonCrossing_le_two_mul_sub_three m R hm hnc).trans (by omega)

/-- Condensing a non-crossing relation on `Fin N` into contiguous blocks of size `s`
preserves the non-crossing property. -/
theorem isNonCrossing_condense {N m s : ℕ} {R : Fin N → Fin N → Prop}
    (hnc : IsNonCrossing R) :
    IsNonCrossing fun p q : Fin m =>
      p < q ∧ ∃ u v : Fin N, u.val / s = p.val ∧ v.val / s = q.val ∧ R u v := by
  refine ⟨fun _ _ h => h.1,
    fun _ _ _ _ ⟨_, u₁, v₁, hu₁, hv₁, hR₁⟩ ⟨_, u₂, v₂, hu₂, hv₂, hR₂⟩ hc => ?_⟩
  have hdiv {a b : Fin N} {p q : Fin m} (ha : a.val / s = p.val) (hb : b.val / s = q.val)
      (hpq : p < q) : a < b :=
    Fin.lt_def.mpr <| Nat.lt_of_not_ge fun hge =>
      Nat.not_lt.mpr (ha ▸ hb ▸ Nat.div_le_div_right (c := s) hge) hpq
  exact hnc.2 u₁ v₁ u₂ v₂ hR₁ hR₂ ⟨hdiv hu₁ hu₂ hc.1, hdiv hu₂ hv₁ hc.2.1, hdiv hv₁ hv₂ hc.2.2⟩

private lemma card_filter_exists_le {α : Type*} [Fintype α] {r B : ℕ}
    (P : Fin r → α → Prop) [DecidablePred fun x => ∃ a, P a x] [∀ a, DecidablePred (P a)]
    (hB : ∀ a, #(univ.filter (P a)) ≤ B) :
    #(univ.filter fun x => ∃ a, P a x) ≤ r * B := by
  classical
  have hsub : univ.filter (fun x => ∃ a, P a x) ⊆ univ.biUnion fun a => univ.filter (P a) := by
    intro x hx
    obtain ⟨a, ha⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    ((sum_le_sum fun a _ => hB a).trans (by simp)))

/-! ### Part 2: Multi-pushdown graphs `H_r(N)` and HPV schedule embedding -/

/-- A multi-pushdown graph: the union of `r` non-crossing forward-directed graphs on `Fin N`, each
with in-degree at most `1` (generalizing the PPST 1983 class `H_r(N)`, which also bounds out-degree
by `1`; the segregator construction requires only the in-degree bound)
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983]. -/
structure MultiPushdownGraph (r N : ℕ) where
  /-- The `r` non-crossing edge layers. -/
  edge : Fin r → Fin N → Fin N → Prop
  /-- Each layer is non-crossing and forward-directed (`u < v`). -/
  nonCrossing : ∀ a, IsNonCrossing (edge a)
  /-- Each layer has in-degree at most `1`. -/
  inDeg_le_one : ∀ a u₁ u₂ v, edge a u₁ v → edge a u₂ v → u₁ = u₂

namespace MultiPushdownGraph

variable {r N : ℕ} (G : MultiPushdownGraph r N)

/-- Union adjacency relation of a `MultiPushdownGraph`. -/
@[expose] def Adj (u v : Fin N) : Prop :=
  ∃ a : Fin r, G.edge a u v

theorem lt_of_adj {u v : Fin N} (h : G.Adj u v) : u < v :=
  let ⟨a, ha⟩ := h
  (G.nonCrossing a).1 u v ha

/-- Total edge count of `G`: at most `r * N`. -/
theorem card_edges_le [DecidableRel G.Adj] :
    #(univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2) ≤ r * N := by
  classical
  have hsub : (univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2) ⊆
      univ.filter fun p => ∃ a, G.edge a p.1 p.2 := fun _ hp =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  refine (card_le_card hsub).trans <|
    card_filter_exists_le (fun a (p : Fin N × Fin N) => G.edge a p.1 p.2) fun a => ?_
  refine (card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_).trans (by simp)
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
  dsimp only at hv
  subst hv
  exact Prod.ext (G.inDeg_le_one a u₁ u₂ v₁ (mem_filter.mp h₁).2 (mem_filter.mp h₂).2) rfl

end MultiPushdownGraph

/-! #### Embedding HPV block-movement schedules into `MultiPushdownGraph (2 * k + 1) q` -/

private theorem scheduleBlock_succ_sub_abs_le_one {k q : ℕ} (σ : Schedule k q)
    {j : ℕ} (hj : j < q) (head : Option (Fin k)) :
    |scheduleBlock σ (j + 1) head - scheduleBlock σ j head| ≤ 1 := by
  rw [scheduleBlock_succ σ hj head, add_sub_cancel_left]
  cases σ ⟨j, hj⟩ head <;> decide

/-- A unit-step integer walk `f` on `[u, v]` (`u + 1 < v`) starting in `[z - 1, z + 1]`, avoiding
`[z - 1, z + 1]` on `(u, v)`, and ending at `f v = z + s` (`s ∈ {1, -1}`) stays on the `s`-side
(`2 ≤ s * (f j - z)`) throughout `(u, v)` and starts at `f u = z + s`. -/
private theorem unitStep_excursion {f : ℕ → ℤ} {u v : ℕ} {z s : ℤ}
    (hs : s = 1 ∨ s = -1) (hgap : u + 1 < v)
    (hstep : ∀ j, u ≤ j → j < v → |f (j + 1) - f j| ≤ 1)
    (havoid : ∀ j, u < j → j < v → ¬ |f j - z| ≤ 1)
    (hu_win : |f u - z| ≤ 1) (hv : f v = z + s) :
    (∀ j, u < j → j < v → 2 ≤ s * (f j - z)) ∧ f u = z + s := by
  have hge1 : ∀ d : ℕ, d < v - u → 1 ≤ s * (f (v - d) - z) := by
    intro d
    induction d with
    | zero => exact fun _ => by grind
    | succ d ih =>
      intro hd
      have := hstep (v - (d + 1)) (by omega) (by omega)
      have := havoid (v - (d + 1)) (by omega) (by omega)
      have := ih (by omega)
      grind [abs_le]
  have hge_all (j : ℕ) (h1 : u < j) (h2 : j < v) : 2 ≤ s * (f j - z) := by
    have := hge1 (v - j) (by omega)
    have := havoid j h1 h2
    grind [abs_le]
  have := hge_all (u + 1) (by omega) hgap
  have := hstep u le_rfl (by omega)
  exact ⟨hge_all, by grind [abs_le]⟩

private theorem prevSlot_excursion {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} {ℓ : Fin k} {η η' : Fin 3}
    (hη : η = ⟨0, by decide⟩ ∨ η = ⟨2, by decide⟩)
    (hgap : u.val + 1 < v.val) (hprev : prevSlot σ v ℓ η = some (u, η')) :
    (∀ j : Fin q, u < j → j < v →
        2 ≤ (1 - (η.val : ℤ)) * (scheduleBlock σ j (some ℓ) - portBlock σ v ℓ η)) ∧
      scheduleBlock σ u (some ℓ) = scheduleBlock σ v (some ℓ) ∧
      η' = η := by
  obtain ⟨-, hpb, hbetween⟩ := prevSlot_eq_some_iff.mp hprev
  have hpb_v : portBlock σ v ℓ η = scheduleBlock σ v (some ℓ) + (η.val : ℤ) - 1 := rfl
  have hpb_u : scheduleBlock σ u (some ℓ) + (η'.val : ℤ) - 1 = portBlock σ v ℓ η := hpb
  have hη'_lt := η'.isLt
  have hs : (1 - (η.val : ℤ)) = 1 ∨ (1 - (η.val : ℤ)) = -1 := by rcases hη with rfl | rfl <;> simp
  obtain ⟨hge, hu⟩ := unitStep_excursion (f := fun j => scheduleBlock σ j (some ℓ))
    (z := portBlock σ v ℓ η) (s := 1 - (η.val : ℤ)) hs hgap
    (fun j _ hj => scheduleBlock_succ_sub_abs_le_one σ (by omega) (some ℓ))
    (fun j h1 h2 => hbetween ⟨j, by omega⟩ (Fin.lt_def.mpr h1) (Fin.lt_def.mpr h2))
    (by rw [abs_le]; omega) (by omega)
  exact ⟨fun j h1 h2 => hge j.val h1 h2, by omega, Fin.ext (by omega)⟩

/-- Center-slot (`η = 1`) providers are always the immediately preceding epoch (`u + 1 = v`). -/
private theorem prevSlot_one_eq_pred {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} {ℓ : Fin k} {η' : Fin 3}
    (hprev : prevSlot σ v ℓ ⟨1, by decide⟩ = some (u, η')) :
    u.val + 1 = v.val := by
  obtain ⟨huv, -, hbetween⟩ := prevSlot_eq_some_iff.mp hprev
  by_contra hne
  have hnot := hbetween ⟨v.val - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    (Fin.lt_def.mpr (by dsimp only; omega))
  have hstep := scheduleBlock_succ_sub_abs_le_one σ (j := v.val - 1) (by omega) (some ℓ)
  rw [show v.val - 1 + 1 = v.val by omega] at hstep
  rw [InWindow, show portBlock σ v ℓ ⟨1, by decide⟩ = scheduleBlock σ v (some ℓ) by
    simp only [portBlock]; ring, abs_sub_comm] at hnot
  exact hnot hstep

private abbrev scheduleEdge {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) (u v : Fin q) : Prop :=
  if _h0 : a.val = 0 then u.val + 1 = v.val
  else
    let ℓ : Fin k := ⟨(a.val - 1) / 2, by have := a.isLt; omega⟩
    let η : Fin 3 := if (a.val - 1) % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
    u.val + 1 < v.val ∧ ∃ η', prevSlot σ v ℓ η = some (u, η')

private theorem scheduleMultiPushdownGraph_nonCrossing {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) : IsNonCrossing (scheduleEdge σ a) := by
  by_cases ha0 : a.val = 0
  · refine ⟨fun u v h => Fin.lt_def.mpr ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hc => ?_⟩
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h
      omega
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
      have : u₁.val < u₂.val := hc.1
      have : u₂.val < v₁.val := hc.2.1
      omega
  · refine ⟨fun u v h => Fin.lt_def.mpr ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hc => ?_⟩
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h
      omega
    · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
      set η : Fin 3 := if (a.val - 1) % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
      have hη : η = ⟨0, by decide⟩ ∨ η = ⟨2, by decide⟩ := by
        dsimp only [η]
        split_ifs <;> simp
      obtain ⟨hge₁, hu₁v₁, -⟩ := prevSlot_excursion σ hη h₁.1 h₁.2.choose_spec
      obtain ⟨hge₂, hu₂v₂, -⟩ := prevSlot_excursion σ hη h₂.1 h₂.2.choose_spec
      have hA := hge₁ u₂ hc.1 hc.2.1
      have hB := hge₂ v₁ hc.2.1 hc.2.2
      simp only [portBlock] at hA hB
      rcases hη with h | h <;> rw [h] at hA hB <;> grind

private theorem scheduleMultiPushdownGraph_inDeg_le_one {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) (u₁ u₂ v : Fin q)
    (h₁ : scheduleEdge σ a u₁ v) (h₂ : scheduleEdge σ a u₂ v) : u₁ = u₂ := by
  by_cases ha0 : a.val = 0
  · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
    exact Fin.ext (by omega)
  · simp only [scheduleEdge, ha0, ↓reduceDIte] at h₁ h₂
    obtain ⟨-, _, hp₁⟩ := h₁
    obtain ⟨-, _, hp₂⟩ := h₂
    exact congrArg Prod.fst (Option.some.inj (hp₁.symm.trans hp₂))

/-- The HPV block-dependency graph of a `k`-work-tape movement schedule `σ : Schedule k q` as a
`MultiPushdownGraph (2 * k + 1) q`: layer `0` is the control spine `(u, u + 1)`, and layers
`1 + 2 * ℓ` and `2 + 2 * ℓ` are the right- and left-excursion return edges on work tape `ℓ`. -/
def scheduleMultiPushdownGraph {k q : ℕ} (σ : Schedule k q) :
    MultiPushdownGraph (2 * k + 1) q where
  edge := scheduleEdge σ
  nonCrossing := scheduleMultiPushdownGraph_nonCrossing σ
  inDeg_le_one := scheduleMultiPushdownGraph_inDeg_le_one σ

/-- Layer-by-layer edge characterization of `scheduleMultiPushdownGraph σ`: layer `0` is the
control spine `u + 1 = v`, and non-zero layers `1 + 2 * ℓ` and `2 + 2 * ℓ` carry the
non-adjacent right- (`η = 0`) and left- (`η = 2`) excursion `prevSlot` return edges on work
tape `ℓ`. -/
theorem scheduleMultiPushdownGraph_edge_iff {k q : ℕ} (σ : Schedule k q)
    (a : Fin (2 * k + 1)) (u v : Fin q) :
    (scheduleMultiPushdownGraph σ).edge a u v ↔
      if _h0 : a.val = 0 then u.val + 1 = v.val
      else
        let ℓ : Fin k := ⟨(a.val - 1) / 2, by have := a.isLt; omega⟩
        let η : Fin 3 := if (a.val - 1) % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
        u.val + 1 < v.val ∧ ∃ η', prevSlot σ v ℓ η = some (u, η') :=
  Iff.rfl

/-- Every spine edge `(u, u + 1)` is an edge of `scheduleMultiPushdownGraph σ`. -/
theorem scheduleMultiPushdownGraph_adj_of_succ {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} (h : u.val + 1 = v.val) :
    (scheduleMultiPushdownGraph σ).Adj u v :=
  ⟨⟨0, by omega⟩, by simp [scheduleMultiPushdownGraph, scheduleEdge, h]⟩

/-- Every HPV window dependency `prevSlot σ v ℓ η = some (u, η')` is an edge of
`scheduleMultiPushdownGraph σ`. -/
theorem scheduleMultiPushdownGraph_adj_of_prevSlot {k q : ℕ} (σ : Schedule k q)
    {u v : Fin q} {ℓ : Fin k} {η η' : Fin 3}
    (hprev : prevSlot σ v ℓ η = some (u, η')) :
    (scheduleMultiPushdownGraph σ).Adj u v := by
  have huv : u < v := (prevSlot_eq_some_iff.mp hprev).1
  by_cases hadj : u.val + 1 = v.val
  · exact scheduleMultiPushdownGraph_adj_of_succ σ hadj
  · have hη_ne : η ≠ ⟨1, by decide⟩ := fun h => hadj (prevSlot_one_eq_pred σ (h ▸ hprev))
    refine ⟨⟨1 + 2 * ℓ.val + η.val / 2, by omega⟩, ?_⟩
    simp only [scheduleMultiPushdownGraph, scheduleEdge,
      show 1 + 2 * ℓ.val + η.val / 2 ≠ 0 by omega, ↓reduceDIte]
    refine ⟨by omega, η', ?_⟩
    have hℓ : (⟨(1 + 2 * ℓ.val + η.val / 2 - 1) / 2, by omega⟩ : Fin k) = ℓ :=
      Fin.ext (by dsimp only; omega)
    have hη' : (if (1 + 2 * ℓ.val + η.val / 2 - 1) % 2 = 0 then (⟨0, by decide⟩ : Fin 3)
        else ⟨2, by decide⟩) = η := by
      fin_cases η <;> simp_all
    rwa [hℓ, hη']

/-- Exact adjacency characterization of `scheduleMultiPushdownGraph σ`: an edge `(u, v)` is
present if and only if it is a control spine step `u + 1 = v` or an HPV window dependency
`prevSlot σ v ℓ η = some (u, η')`. -/
theorem scheduleMultiPushdownGraph_adj_iff {k q : ℕ} (σ : Schedule k q)
    (u v : Fin q) :
    (scheduleMultiPushdownGraph σ).Adj u v ↔
      u.val + 1 = v.val ∨
        ∃ (ℓ : Fin k) (η η' : Fin 3), prevSlot σ v ℓ η = some (u, η') := by
  constructor
  · rintro ⟨a, ha⟩
    by_cases ha0 : a.val = 0
    · left
      simpa only [scheduleMultiPushdownGraph, scheduleEdge, ha0, ↓reduceDIte] using ha
    · simp only [scheduleMultiPushdownGraph, scheduleEdge, ha0, ↓reduceDIte] at ha
      obtain ⟨-, η', hprev⟩ := ha
      exact Or.inr ⟨_, _, η', hprev⟩
  · rintro (h | ⟨ℓ, η, η', hprev⟩)
    · exact scheduleMultiPushdownGraph_adj_of_succ σ h
    · exact scheduleMultiPushdownGraph_adj_of_prevSlot σ hprev

/-! ### Part 3: `J`-avoiding ancestor cones and the PPST Segregator Theorem -/

/-- The `J`-avoiding ancestor cone of `v` in `G`: `v` together with every `u ∉ J` that can reach
`v` through a path whose vertices before `v` avoid `J`. -/
noncomputable def ancestorsAvoiding {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  insert v ((@Finset.filter (Fin N) (fun u => G.Adj u v ∧ u ∉ J)
    (fun _ => Classical.propDecidable _) univ).biUnion fun u =>
    if _h : u.val < v.val then ancestorsAvoiding G J u else ∅)
termination_by v.val

/-- Defining membership recurrence for `ancestorsAvoiding G J v`: `u` lies in the `J`-avoiding
ancestor cone of `v` if and only if `u = v` or `u` lies in the `J`-avoiding ancestor cone of some
direct predecessor `w ∉ J` of `v`. -/
theorem mem_ancestorsAvoiding_iff {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (u v : Fin N) :
    u ∈ ancestorsAvoiding G J v ↔
      u = v ∨ ∃ w : Fin N, G.Adj w v ∧ w ∉ J ∧ u ∈ ancestorsAvoiding G J w := by
  conv_lhs => rw [ancestorsAvoiding]
  rw [mem_insert, mem_biUnion]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, hw, huw⟩
    obtain ⟨hadj, hwJ⟩ := ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hw).2
    exact ⟨w, hadj, hwJ, by rwa [dite_eq_left (Fin.lt_def.mp (G.lt_of_adj hadj))] at huw⟩
  · rintro ⟨w, hadj, hwJ, huw⟩
    exact ⟨w,
      (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_univ _, hadj, hwJ⟩,
      by rwa [dite_eq_left (Fin.lt_def.mp (G.lt_of_adj hadj))]⟩

theorem self_mem_ancestorsAvoiding {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (v : Fin N) : v ∈ ancestorsAvoiding G J v :=
  (mem_ancestorsAvoiding_iff G J v v).mpr (Or.inl rfl)

theorem le_of_mem_ancestorsAvoiding {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) {u v : Fin N} (hu : u ∈ ancestorsAvoiding G J v) : u ≤ v := by
  induction vn : v.val using Nat.strong_induction_on generalizing v u with
  | ind n ih =>
    rcases (mem_ancestorsAvoiding_iff G J u v).mp hu with rfl | ⟨w, hadj, -, huw⟩
    · exact le_rfl
    · exact (ih w.val (vn ▸ G.lt_of_adj hadj) huw rfl).trans (G.lt_of_adj hadj).le

/-- Closure of `ancestorsAvoiding G J v`: every direct predecessor `u` of any
`w ∈ ancestorsAvoiding G J v` lies in `J` or in `ancestorsAvoiding G J v`. -/
theorem mem_or_mem_ancestorsAvoiding_of_adj {r N : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) {u w v : Fin N}
    (hw : w ∈ ancestorsAvoiding G J v) (huw : G.Adj u w) :
    u ∈ J ∨ u ∈ ancestorsAvoiding G J v := by
  induction vn : v.val using Nat.strong_induction_on generalizing v w with
  | ind n ih =>
    by_cases huJ : u ∈ J
    · exact Or.inl huJ
    · right
      rcases (mem_ancestorsAvoiding_iff G J w v).mp hw with rfl | ⟨w₀, hadj₀, hw₀J, hww₀⟩
      · exact (mem_ancestorsAvoiding_iff G J u w).mpr
          (Or.inr ⟨u, huw, huJ, self_mem_ancestorsAvoiding G J u⟩)
      · exact (mem_ancestorsAvoiding_iff G J u v).mpr
          (Or.inr ⟨w₀, hadj₀, hw₀J,
            (ih w₀.val (vn ▸ G.lt_of_adj hadj₀) hww₀ huw rfl).resolve_left huJ⟩)

/-- Bounding `#(ancestorsAvoiding G J v)` for arbitrary `v` from a uniform bound on `u ∉ J`. -/
private theorem card_ancestorsAvoiding_le_of_notMem {r N M : ℕ} (G : MultiPushdownGraph r N)
    (J : Finset (Fin N)) (hM : ∀ u : Fin N, u ∉ J → #(ancestorsAvoiding G J u) ≤ M)
    (v : Fin N) :
    #(ancestorsAvoiding G J v) ≤ 1 + r * M := by
  classical
  let preds : Finset (Fin N) := univ.filter fun u => G.Adj u v ∧ u ∉ J
  have hsub_anc : ancestorsAvoiding G J v ⊆
      insert v (preds.biUnion fun u => ancestorsAvoiding G J u) := by
    intro x hx
    rcases (mem_ancestorsAvoiding_iff G J x v).mp hx with rfl | ⟨w, hadj, hwJ, hxw⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hadj, hwJ⟩, hxw⟩)
  have hpred_card : #preds ≤ r := by
    have hsub : preds ⊆ univ.filter fun u => ∃ a, G.edge a u v := fun u hu =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1⟩
    simpa only [mul_one] using (card_le_card hsub).trans <|
      card_filter_exists_le (fun a (u : Fin N) => G.edge a u v) fun a =>
        card_le_one.mpr fun u₁ h₁ u₂ h₂ =>
          G.inDeg_le_one a u₁ u₂ v (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  have hbi_le : #(preds.biUnion fun u => ancestorsAvoiding G J u) ≤ r * M :=
    card_biUnion_le.trans <| (sum_le_sum fun u hu => hM u (mem_filter.mp hu).2.2).trans <| by
      simpa only [sum_const, smul_eq_mul] using Nat.mul_le_mul_right M hpred_card
  have := (card_le_card hsub_anc).trans (card_insert_le _ _)
  omega

/-! #### Tower of block-count exponents for the PPST proof -/

/-- Backward exponent recurrence: `c_t = 0`, `c_i = K * (2 ^ c_{i+1} + 1)` (written forward in
step count `d = t - i`). -/
private def ppstExp (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => K * (2 ^ ppstExp K d + 1)

private theorem ppstExp_strictMono {K : ℕ} (hK : 1 ≤ K) : StrictMono (ppstExp K) :=
  strictMono_nat_of_lt_succ fun d => by
    have h1 : ppstExp K d < 2 ^ ppstExp K d := Nat.lt_two_pow_self
    have h2 := Nat.le_mul_of_pos_left (2 ^ ppstExp K d + 1) hK
    dsimp only [ppstExp]
    omega

private theorem three_mul_add_two_le_two_pow (K : ℕ) (hK : 1 ≤ K) :
    3 * K + 2 ≤ 2 ^ (K + 2) := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ K _ ih =>
    rw [show K + 1 + 2 = (K + 2) + 1 by omega, pow_succ]
    omega

/-- Upper bound `ppstExp K d ≤ Nat.twoTower (d + Nat.logStar (K + 2))` for `K ≥ 1`. -/
private theorem ppstExp_le_twoTower {K : ℕ} (hK : 1 ≤ K) (d : ℕ) :
    ppstExp K d + K + 2 ≤ Nat.twoTower (d + Nat.logStar (K + 2)) := by
  induction d with
  | zero => simpa only [ppstExp, zero_add] using Nat.le_twoTower_logStar (K + 2)
  | succ d ih =>
    rw [show d + 1 + Nat.logStar (K + 2) = (d + Nat.logStar (K + 2)) + 1 by omega,
      Nat.twoTower_succ]
    calc ppstExp K (d + 1) + K + 2
        ≤ (3 * K + 2) * 2 ^ ppstExp K d := by
          dsimp only [ppstExp]
          nlinarith [Nat.one_le_two_pow (n := ppstExp K d)]
      _ ≤ 2 ^ (ppstExp K d + K + 2) := by
          rw [Nat.add_assoc, pow_add, mul_comm]
          exact Nat.mul_le_mul_left _ (three_mul_add_two_le_two_pow K hK)
      _ ≤ 2 ^ Nat.twoTower (d + Nat.logStar (K + 2)) :=
          Nat.pow_le_pow_right Nat.one_lt_two.le ih

/-- Geometric-sum bound for depth-`k` in-degree-`≤ D` trees in a DAG. -/
private theorem card_reachable_blocks_le {M D : ℕ} (R : Fin M → Fin M → Prop) [DecidableRel R]
    (hindeg : ∀ b, #(univ.filter fun a => R a b) ≤ D)
    (level : Fin M → ℕ) (hlev : ∀ a b, R a b → level a < level b)
    (b₀ : Fin M) :
    ∃ S : Finset (Fin M), b₀ ∈ S ∧ (∀ b ∈ S, ∀ a, R a b → a ∈ S) ∧
      #S ≤ (D + 1) ^ (level b₀) := by
  classical
  induction lv : level b₀ using Nat.strong_induction_on generalizing b₀ with
  | ind l ih =>
    let preds := univ.filter fun a : Fin M => R a b₀
    have hchoose : ∀ a : Fin M, a ∈ preds →
        ∃ Sa : Finset (Fin M), a ∈ Sa ∧ (∀ b ∈ Sa, ∀ c, R c b → c ∈ Sa) ∧
          #Sa ≤ (D + 1) ^ level a := fun a ha =>
      ih (level a) (lv ▸ hlev a b₀ (mem_filter.mp ha).2) a rfl
    choose f hf_mem hf_cl hf_card using hchoose
    let S : Finset (Fin M) := insert b₀ (preds.attach.biUnion fun a => f a.val a.property)
    refine ⟨S, mem_insert_self _ _, fun b hb c hcb => ?_, (card_insert_le _ _).trans ?_⟩
    · rcases mem_insert.mp hb with rfl | hbi
      · have hc : c ∈ preds := mem_filter.mpr ⟨mem_univ _, hcb⟩
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨⟨c, hc⟩, mem_attach _ _, hf_mem c hc⟩)
      · obtain ⟨a, -, hba⟩ := mem_biUnion.mp hbi
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨a, mem_attach _ _,
          hf_cl a.val a.property b hba c hcb⟩)
    · rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · have hbi : (preds.attach.biUnion fun a => f a.val a.property) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ hx => by
            obtain ⟨⟨a, ha⟩, -, -⟩ := mem_biUnion.mp hx
            have := hlev a b₀ (mem_filter.mp ha).2
            omega
        simp [hbi]
      · have hbi : #(preds.attach.biUnion fun a => f a.val a.property) ≤ D * (D + 1) ^ (l - 1) :=
          card_biUnion_le.trans <| (sum_le_sum fun a _ => (hf_card a.val a.property).trans <|
            Nat.pow_le_pow_right (Nat.succ_pos D) <|
              Nat.le_sub_one_of_lt (lv ▸ hlev a.val b₀ (mem_filter.mp a.property).2)).trans <| by
            simpa only [sum_const, card_attach, smul_eq_mul] using
              Nat.mul_le_mul_right ((D + 1) ^ (l - 1)) (hindeg b₀)
        have hpow : (D + 1) ^ l = (D + 1) * (D + 1) ^ (l - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hlpos]
        have h1 : 1 ≤ (D + 1) ^ (l - 1) := Nat.one_le_pow _ _ (Nat.succ_pos D)
        nlinarith

private def condensedAdj {r N : ℕ} (G : MultiPushdownGraph r N) (m s : ℕ)
    (p q : Fin m) : Prop :=
  p < q ∧ ∃ u v : Fin N, u.val / s = p.val ∧ v.val / s = q.val ∧ G.Adj u v

open Classical in
private lemma card_condensed_highIndeg_le {r N m s D : ℕ} (G : MultiPushdownGraph r N) :
    #(univ.filter fun q : Fin m =>
      D < #(univ.filter fun p : Fin m => condensedAdj G m s p q)) * D ≤ 2 * r * m := by
  let Ra (a : Fin r) (p q : Fin m) : Prop :=
    p < q ∧ ∃ u v : Fin N, u.val / s = p.val ∧ v.val / s = q.val ∧ G.edge a u v
  have hR_card : #(univ.filter fun pq : Fin m × Fin m => condensedAdj G m s pq.1 pq.2) ≤
      2 * r * m := by
    have hsub : (univ.filter fun pq : Fin m × Fin m => condensedAdj G m s pq.1 pq.2) ⊆
        univ.filter fun pq => ∃ a, Ra a pq.1 pq.2 := fun pq hpq => by
      obtain ⟨hlt, u, v, hu, hv, a, ha⟩ := (mem_filter.mp hpq).2
      exact mem_filter.mpr ⟨mem_univ _, a, hlt, u, v, hu, hv, ha⟩
    have hle := (card_le_card hsub).trans <|
      card_filter_exists_le (fun a (pq : Fin m × Fin m) => Ra a pq.1 pq.2) fun a =>
        card_edges_nonCrossing_le (Ra a) (isNonCrossing_condense (G.nonCrossing a))
    linarith
  let highBlks := univ.filter fun q : Fin m =>
    D < #(univ.filter fun p : Fin m => condensedAdj G m s p q)
  have hbi_le : ∑ q ∈ highBlks, #(univ.filter fun p : Fin m => condensedAdj G m s p q) ≤
      #(univ.filter fun pq : Fin m × Fin m => condensedAdj G m s pq.1 pq.2) := by
    rw [← card_sigma]
    exact card_le_card_of_injOn (fun x => (x.2, x.1))
      (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hx).2).2⟩)
      (fun _ _ _ _ h => Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1))
  calc #highBlks * D = ∑ _q ∈ highBlks, D := by simp
    _ ≤ ∑ q ∈ highBlks, #(univ.filter fun p : Fin m => condensedAdj G m s p q) :=
        sum_le_sum fun q hq => (mem_filter.mp hq).2.le
    _ ≤ 2 * r * m := hbi_le.trans hR_card

open Classical in
private lemma exists_sparse_level_edges {r N t : ℕ} (ht : 1 ≤ t) (G : MultiPushdownGraph r N)
    (s : ℕ → ℕ) (hdvd : ∀ i j, i < j → s (i + 1) ∣ s j) :
    ∃ iStar : Fin t,
      #(univ.filter fun p : Fin N × Fin N => G.Adj p.1 p.2 ∧
          p.1.val / s iStar.val < p.2.val / s iStar.val ∧
          p.1.val / s (iStar.val + 1) = p.2.val / s (iStar.val + 1)) ≤ r * N / t := by
  let F (i : Fin t) : Finset (Fin N × Fin N) :=
    univ.filter fun p => G.Adj p.1 p.2 ∧ p.1.val / s i.val < p.2.val / s i.val ∧
      p.1.val / s (i.val + 1) = p.2.val / s (i.val + 1)
  have hlt_disj (i j : Fin t) (hlt : i.val < j.val) : Disjoint (F i) (F j) :=
    disjoint_left.mpr fun p hpi hpj => by
      obtain ⟨q, hq⟩ := hdvd i.val j.val hlt
      have heq : p.1.val / s j.val = p.2.val / s j.val := by
        rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (mem_filter.mp hpi).2.2.2]
      have := (mem_filter.mp hpj).2.2.1
      omega
  have hF_disj : Set.PairwiseDisjoint (univ : Finset (Fin t)) F := fun i _ j _ hij =>
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (hlt_disj i j) fun h => (hlt_disj j i h).symm
  have hsum_F : ∑ i : Fin t, #(F i) ≤ r * N := by
    rw [← card_biUnion hF_disj]
    refine (card_le_card fun p hp => ?_).trans G.card_edges_le
    obtain ⟨_, -, hpi⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hpi).2.1⟩
  by_contra hall
  push Not at hall
  have hsum_ge : t * (r * N / t + 1) ≤ ∑ i : Fin t, #(F i) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_sum fun i (_ : i ∈ univ) => Nat.succ_le_of_lt (hall i)
  have := Nat.div_add_mod (r * N) t
  have := Nat.mod_lt (r * N) ht
  nlinarith

private lemma card_le_card_blocks_mul {N m s : ℕ} (hs : 0 < s) (hdiv : ∀ u : Fin N, u.val / s < m)
    {T : Finset (Fin N)} {B : Finset (Fin m)}
    (hTB : ∀ u ∈ T, (⟨u.val / s, hdiv u⟩ : Fin m) ∈ B) :
    #T ≤ #B * s := by
  have hsub : T ⊆ B.biUnion fun q => univ.filter fun w : Fin N => w.val / s = q.val := fun w hw =>
    mem_biUnion.mpr ⟨⟨w.val / s, hdiv w⟩, hTB w hw, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    ((sum_le_sum fun q _ => Fin.card_filter_div_eq_le hs q.val).trans (by simp)))

open Classical in
private lemma card_ancestorsAvoiding_block_bound {r N m₀ m₁ s₀ s₁ D : ℕ}
    (G : MultiPushdownGraph r N) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hdvd : s₀ ∣ s₁)
    (hm_mul : m₀ * s₀ = m₁ * s₁) (hdiv : ∀ u : Fin N, u.val / s₀ < m₀)
    {J : Finset (Fin N)}
    (hJ_edge : ∀ u v : Fin N, G.Adj u v → u.val / s₀ < v.val / s₀ →
      u.val / s₁ = v.val / s₁ → v ∈ J)
    (hJ_high : ∀ v : Fin N,
      D < #(univ.filter fun p : Fin m₀ => condensedAdj G m₀ s₀ p ⟨v.val / s₀, hdiv v⟩) → v ∈ J)
    {u : Fin N} (huJ : u ∉ J) :
    #(ancestorsAvoiding G J u) ≤ (D + 1) ^ m₁ * s₀ := by
  let lev (q : Fin m₀) : ℕ := (q.val * s₀) / s₁
  let R_good (p q : Fin m₀) : Prop :=
    #(univ.filter fun p : Fin m₀ => condensedAdj G m₀ s₀ p q) ≤ D ∧
      condensedAdj G m₀ s₀ p q ∧ lev p < lev q
  have hR_good_indeg (q : Fin m₀) : #(univ.filter fun p : Fin m₀ => R_good p q) ≤ D := by
    by_cases hq : #(univ.filter fun p : Fin m₀ => condensedAdj G m₀ s₀ p q) ≤ D
    · exact (card_le_card fun p hp =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2.1⟩).trans hq
    · simp [filter_eq_empty_iff.mpr fun _ _ (h : R_good _ q) => hq h.1]
  have hlev_lt (q : Fin m₀) : lev q < m₁ :=
    (Nat.div_lt_iff_lt_mul hs₁).mpr (hm_mul ▸ Nat.mul_lt_mul_of_pos_right q.isLt hs₀)
  have hlev_eq (w : Fin N) : lev ⟨w.val / s₀, hdiv w⟩ = w.val / s₁ := by
    obtain ⟨q, hq⟩ := hdvd
    dsimp only [lev]
    rw [hq, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hs₀, ← Nat.div_div_eq_div_mul]
  let b₀ : Fin m₀ := ⟨u.val / s₀, hdiv u⟩
  obtain ⟨S_blk, hb₀_mem, hS_cl, hS_card⟩ :=
    card_reachable_blocks_le R_good hR_good_indeg lev (fun _ _ h => h.2.2) b₀
  have hgen_anc : ∀ (n : ℕ) (v : Fin N), v.val = n → v ∉ J →
      (⟨v.val / s₀, hdiv v⟩ : Fin m₀) ∈ S_blk →
      ∀ w ∈ ancestorsAvoiding G J v, (⟨w.val / s₀, hdiv w⟩ : Fin m₀) ∈ S_blk := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v vn hvJ hvS w hw
      rcases (mem_ancestorsAvoiding_iff G J w v).mp hw with rfl | ⟨w', hadj, hw'J, hww'⟩
      · exact hvS
      · have hlt : w' < v := G.lt_of_adj hadj
        have hw'S : (⟨w'.val / s₀, hdiv w'⟩ : Fin m₀) ∈ S_blk := by
          by_cases hsame : w'.val / s₀ = v.val / s₀
          · exact (Fin.ext hsame : (⟨w'.val / s₀, hdiv w'⟩ : Fin m₀) = ⟨v.val / s₀, hdiv v⟩) ▸ hvS
          · have hdiv_lt : w'.val / s₀ < v.val / s₀ :=
              lt_of_le_of_ne (Nat.div_le_div_right hlt.le) hsame
            have hnext_lt : w'.val / s₁ < v.val / s₁ :=
              lt_of_le_of_ne (Nat.div_le_div_right hlt.le) fun heq =>
                hvJ (hJ_edge w' v hadj hdiv_lt heq)
            exact hS_cl _ hvS _ ⟨Nat.le_of_not_lt fun h => hvJ (hJ_high v h),
              ⟨Fin.lt_def.mpr hdiv_lt, w', v, rfl, rfl, hadj⟩, by rwa [hlev_eq w', hlev_eq v]⟩
        exact ih w'.val (vn ▸ hlt) w' rfl hw'J hw'S w hww'
  exact (card_le_card_blocks_mul hs₀ hdiv (hgen_anc u.val u rfl huJ hb₀_mem)).trans
    (Nat.mul_le_mul_right _ (hS_card.trans
      (Nat.pow_le_pow_right (Nat.succ_pos D) (hlev_lt b₀).le)))

open Classical in
/-- **PPST Segregator Theorem (explicit parameter form):**
for any `G : MultiPushdownGraph r N` (`1 ≤ r`, `1 ≤ N`) and parameter `t ≥ 1` with
`ppstExp (Nat.size t + Nat.size (4 * r * t + 1) + 2) t ≤ Nat.size (N - 1)` (so the `t`-level
nested power-of-two block tower fits inside `2 ^ E ≤ 2 * N`), there exists a segregator
`J : Finset (Fin N)` containing `⟨N - 1, _⟩` such that:
1. `#J ≤ (r + 1) * N / t + 2`, and
2. `∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + r * (2 * N / t)`. -/
private theorem exists_segregator_multiPushdown {r N t : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (ht : 1 ≤ t)
    (G : MultiPushdownGraph r N)
    (hfit : ppstExp (Nat.size t + Nat.size (4 * r * t + 1) + 2) t ≤ Nat.size (N - 1)) :
    ∃ J : Finset (Fin N),
      ⟨N - 1, by omega⟩ ∈ J ∧
      #J ≤ (r + 1) * N / t + 2 ∧
      ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + r * (2 * N / t) := by
  let E : ℕ := Nat.size (N - 1)
  have hN_le_2E : N ≤ 2 ^ E := by
    have : N - 1 < 2 ^ E := Nat.lt_size_self (N - 1)
    omega
  have h2E_le : 2 ^ E ≤ 2 * N := by
    rcases eq_or_lt_of_le hN with rfl | hN2
    · simp [E]
    · have hpos : 0 < E := Nat.size_pos.mpr (by omega)
      have hlt : 2 ^ (E - 1) ≤ N - 1 := Nat.lt_size.mp (by omega)
      rw [show E = (E - 1) + 1 by omega, pow_succ]
      omega
  let D : ℕ := 4 * r * t
  let K : ℕ := Nat.size t + Nat.size (D + 1) + 2
  have hK_pos : 1 ≤ K := Nat.le_add_left 1 _
  let c (i : ℕ) : ℕ := ppstExp K (t - i)
  let m (i : ℕ) : ℕ := 2 ^ c i
  let s (i : ℕ) : ℕ := 2 ^ (E - c i)
  have hs_pos (i : ℕ) : 0 < s i := Nat.two_pow_pos _
  have hm_mul_s (i : ℕ) : m i * s i = 2 ^ E :=
    (pow_add 2 _ _).symm.trans <| congrArg (2 ^ ·) <| Nat.add_sub_cancel' <|
      ((ppstExp_strictMono hK_pos).monotone (Nat.sub_le t i)).trans hfit
  have hdiv_lt_m (i : ℕ) (u : Fin N) : u.val / s i < m i :=
    (Nat.div_lt_iff_lt_mul (hs_pos i)).mpr (hm_mul_s i ▸ u.isLt.trans_le hN_le_2E)
  have hs_dvd (i j : ℕ) (hij : i ≤ j) : s i ∣ s j :=
    Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left ((ppstExp_strictMono hK_pos).monotone (by omega)) E)
  obtain ⟨iStar, hiStar⟩ := exists_sparse_level_edges ht G s fun i j hij => hs_dvd (i + 1) j hij
  let highBlks : Finset (Fin (m iStar.val)) := univ.filter fun q =>
    D < #(univ.filter fun p : Fin (m iStar.val) => condensedAdj G (m iStar.val) (s iStar.val) p q)
  let J₁ : Finset (Fin N) := (univ.filter fun p : Fin N × Fin N =>
    G.Adj p.1 p.2 ∧ p.1.val / s iStar.val < p.2.val / s iStar.val ∧
      p.1.val / s (iStar.val + 1) = p.2.val / s (iStar.val + 1)).image Prod.snd
  let J₂ : Finset (Fin N) := univ.filter fun v : Fin N =>
    (⟨v.val / s iStar.val, hdiv_lt_m iStar.val v⟩ : Fin (m iStar.val)) ∈ highBlks
  let J : Finset (Fin N) := insert ⟨N - 1, by omega⟩ (J₁ ∪ J₂)
  have hJ₂_card : #J₂ ≤ N / t := by
    have hle := card_le_card_blocks_mul (hs_pos iStar.val) (hdiv_lt_m iStar.val)
      (T := J₂) (B := highBlks) fun v hv => (mem_filter.mp hv).2
    have hhigh : #highBlks * D ≤ 2 * r * m iStar.val := card_condensed_highIndeg_le G
    have hJ₂_mul : #J₂ * t * (4 * r) ≤ N * (4 * r) := by
      have hm := hm_mul_s iStar.val
      dsimp only [D] at hhigh
      nlinarith [Nat.mul_le_mul_right (4 * r * t) hle, Nat.mul_le_mul_right (s iStar.val) hhigh]
    exact (Nat.le_div_iff_mul_le ht).mpr (Nat.le_of_mul_le_mul_right hJ₂_mul (by omega))
  have hJ_card : #J ≤ (r + 1) * N / t + 2 := by
    have : #J ≤ #J₁ + #J₂ + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le J₁ J₂) 1)
    have : #J₁ ≤ r * N / t := card_image_le.trans hiStar
    have := (Nat.div_add_div_le_add_div (x := r * N) (y := N) (z := t)).trans_eq
      (by rw [← Nat.add_one_mul])
    omega
  have hm_ge : t * (D + 1) ^ m (iStar.val + 1) ≤ m iStar.val := by
    have hc_eq : c iStar.val = K * (m (iStar.val + 1) + 1) := by
      change ppstExp K (t - iStar.val) = K * (2 ^ ppstExp K (t - (iStar.val + 1)) + 1)
      rw [show t - iStar.val = (t - (iStar.val + 1)) + 1 by omega, ppstExp]
    calc t * (D + 1) ^ m (iStar.val + 1)
        ≤ 2 ^ Nat.size t * (2 ^ Nat.size (D + 1)) ^ m (iStar.val + 1) :=
          Nat.mul_le_mul (Nat.lt_size_self t).le (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
      _ = 2 ^ (Nat.size t + Nat.size (D + 1) * m (iStar.val + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ m iStar.val := Nat.pow_le_pow_right Nat.one_lt_two.le
          (by dsimp only [K] at hc_eq ⊢; nlinarith)
  refine ⟨J, mem_insert_self _ _, hJ_card, card_ancestorsAvoiding_le_of_notMem G J fun u huJ => ?_⟩
  have hanc_le := card_ancestorsAvoiding_block_bound (J := J) G (hs_pos iStar.val)
    (hs_pos (iStar.val + 1)) (hs_dvd iStar.val (iStar.val + 1) (Nat.le_succ _))
    ((hm_mul_s iStar.val).trans (hm_mul_s (iStar.val + 1)).symm) (hdiv_lt_m iStar.val)
    (fun a b hab h1 h2 => mem_insert_of_mem (mem_union_left J₂
      (mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab, h1, h2⟩, rfl⟩)))
    (fun v hv => mem_insert_of_mem (mem_union_right J₁
      (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hv⟩⟩))) huJ
  exact (Nat.le_div_iff_mul_le ht).mpr <| by
    have hm := hm_mul_s iStar.val
    nlinarith [Nat.mul_le_mul_right (s iStar.val) hm_ge]

private theorem logStar_mul_le (a b : ℕ) :
    Nat.logStar (a * b) ≤ Nat.logStar a + Nat.logStar b + 2 := by
  let k := max (Nat.logStar a) (Nat.logStar b)
  have h2x : ∀ x, 1 ≤ x → 2 * x ≤ 2 ^ x := fun x hx => by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ]
      omega
  have hsq : Nat.twoTower k * Nat.twoTower k ≤ Nat.twoTower (k + 2) :=
    (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans <| by
      rw [← pow_add, ← two_mul]
      exact Nat.pow_le_pow_right Nat.two_pos (h2x _ (Nat.twoTower_pos k))
  have hle : Nat.logStar (a * b) ≤ k + 2 := Nat.logStar_le_iff.mpr <|
    (Nat.mul_le_mul ((Nat.le_twoTower_logStar a).trans (Nat.twoTower_monotone (le_max_left _ _)))
      ((Nat.le_twoTower_logStar b).trans (Nat.twoTower_monotone (le_max_right _ _)))).trans hsq
  omega

/-- **PPST Segregator Theorem (asymptotic `Nat.logStar` form):**
for every `r : ℕ`, there exists `N₀ ≥ 1` such that every `G : MultiPushdownGraph r N` with `N ≥ N₀`
admits a segregator `J : Finset (Fin N)` containing `⟨N - 1, _⟩` with
`#J ≤ 8 * (r + 1) * N / (Nat.logStar N + 1) + 2` and
`∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * r * N / (Nat.logStar N + 1)`. -/
theorem exists_segregator_multiPushdown_logStar {r : ℕ} :
    ∃ N₀ : ℕ, ∃ hN₀ : 1 ≤ N₀, ∀ (N : ℕ) (hN : N₀ ≤ N) (G : MultiPushdownGraph r N),
      ∃ J : Finset (Fin N),
        ⟨N - 1, by omega⟩ ∈ J ∧
        #J ≤ 8 * (r + 1) * N / (Nat.logStar N + 1) + 2 ∧
        ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * r * N / (Nat.logStar N + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, le_rfl, fun N hN G =>
      ⟨{⟨N - 1, by omega⟩}, mem_singleton_self _, by simp, fun v => ?_⟩⟩
    simpa using card_ancestorsAvoiding_le_of_notMem G {⟨N - 1, by omega⟩}
      (M := N) (fun _ _ => (card_le_univ _).trans_eq (Fintype.card_fin N)) v
  let C_r : ℕ := Nat.logStar (16 * r + 16) + 12
  refine ⟨Nat.twoTower (4 * C_r + 16) + 2, by omega, fun N hN G => ?_⟩
  have hls_ge : 4 * C_r + 16 ≤ Nat.logStar N :=
    Nat.logStar_twoTower (4 * C_r + 16) ▸ Nat.logStar_mono (by omega)
  let t : ℕ := Nat.logStar N / 4
  have ht_pos : 1 ≤ t := by dsimp only [t]; omega
  let K : ℕ := Nat.size t + Nat.size (4 * r * t + 1) + 2
  have hK_le : K + 2 ≤ (16 * r + 16) * t := by
    have h1 : Nat.size t ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
    have h2 : Nat.size (4 * r * t + 1) ≤ 4 * r * t + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [K]
    nlinarith
  have hlsK : Nat.logStar (K + 2) ≤ t + C_r := by
    have h1 := (Nat.logStar_mono hK_le).trans (logStar_mul_le (16 * r + 16) t)
    have h2 : Nat.logStar t ≤ t := Nat.logStar_le_self t
    dsimp only [C_r]
    omega
  have hfit : ppstExp K t ≤ Nat.size (N - 1) := by
    have h1 : Nat.twoTower (t + Nat.logStar (K + 2) + 1) < N := not_le.mp fun hle => by
      have := Nat.logStar_le_iff.mpr hle
      dsimp only [t] at hlsK ⊢
      omega
    have h3 : Nat.twoTower (t + Nat.logStar (K + 2)) < Nat.size (N - 1) := by
      rw [Nat.twoTower_succ] at h1
      exact Nat.lt_size.mpr (by omega)
    have h4 := ppstExp_le_twoTower (K := K) (by dsimp only [K]; omega) t
    omega
  obtain ⟨J, hlast, hJ_card, hanc⟩ :=
    exists_segregator_multiPushdown hr (by omega) (by dsimp only [t]; omega) G hfit
  have h8t : Nat.logStar N + 1 ≤ 8 * t := by dsimp only [t]; omega
  have hdiv_scale (c A : ℕ) : c * (A / t) ≤ 8 * c * A / (Nat.logStar N + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr <| by
      have := Nat.mul_le_mul_left (c * (A / t)) h8t
      have := Nat.div_mul_le_self A t
      nlinarith
  refine ⟨J, hlast, hJ_card.trans ?_, fun v => (hanc v).trans ?_⟩
  · have := hdiv_scale 1 ((r + 1) * N)
    rw [one_mul, mul_one, ← mul_assoc] at this
    omega
  · have := hdiv_scale r (2 * N)
    rw [show 8 * r * (2 * N) = 16 * r * N by ring] at this
    omega

end Cslib.Complexity.PPST
