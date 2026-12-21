/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy one-by-one paired-DNF cleanup (`greedyClean`)

Given an arbitrary (possibly huge, unspread) list of paired terms `(A, D_A)` representing
`⋁ ([A] ∧ ¬D_A)` where each `A` is a nonempty edge set of size `≤ rPos` and each `D_A` is a
`(p, γ)`-spread positive DNF of width `≤ rNeg` disjoint from `A`, `greedyClean` inserts terms
one by one into a bounded-extension buffer `active`, skipping any term already subsumed by a
previously recorded core `T ∈ blocked`, and collapsing any maximal violating core `T`
(`extSum p active T > thresh #T`) via `heavyTerms` (stopping immediately if `T = ∅` collapses).

Crucially, because each core `T` is collapsed at most once and insertion stops as soon as `T = ∅`
triggers, the resulting family `blocked` has extension-spread bounded solely in terms of `rPos`
and `thresh 0` — **completely independent of the input list length** (avoiding any `S²` factor in
the union bound over circuit gates).

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.CleanBatch`: record of one collapsed core/petal batch.
* `Cslib.Circuits.Boolean.RossmanClique.CleanBatch.GoodOn`: paired-Janson soundness and witness
  event for a single batch on `(G, E_X)`.
* `Cslib.Circuits.Boolean.RossmanClique.CleanBatch.Valid`: structural invariant for a single
  collapsed batch.
* `Cslib.Circuits.Boolean.RossmanClique.CleanState`, `CleanState.toPairDNF`: state of the greedy
  cleanup and its `PairDNF` view.
* `Cslib.Circuits.Boolean.RossmanClique.CleanInv`: structural invariant for `CleanState`.
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean`: the deterministic one-by-one cleanup.
* `Cslib.Circuits.Boolean.RossmanClique.cleanSpreadBound`: explicit polynomial-in-`thresh 0`
  spread bound for `blocked.erase ∅`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_inv`: structural invariant for the output
  state (distinct collapsed cores, batch spread hypotheses, `neg` spread hierarchy, halting/clean
  termination).
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_isSpread`: `blocked.erase ∅` is
  `(p, cleanSpreadBound rPos (thresh 0 + 1))`-spread.
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_eval_sound`: soundness of `st.toPairDNF.eval`
  on `G ∪ E_X` whenever all batches are `GoodOn G E_X`.
* `Cslib.Circuits.Boolean.RossmanClique.greedyClean_smallOn_or_singleton`: singleton-tolerant
  preservation of `PairDNF.SmallOn` (for depth-0 edge literals when `k ∈ {3, 4}`) on `G ∪ E_X`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

variable {n : ℕ}

/-! ### Data structures -/

/-- Record of a single core-collapse batch inside `greedyClean`. -/
structure CleanBatch (n : ℕ) where
  /-- Collapsed core `T` (`#T < rPos`). -/
  core : Finset (Edge n)
  /-- Uniform cardinality `e` of the selected petals (`1 ≤ e ≤ rPos`). -/
  petalSize : ℕ
  /-- Distinct nonempty petals `P = A \ core` of size `petalSize`. -/
  petals : PosDNF n
  /-- Guarding positive DNF for each petal `P` (equal to `neg (core ∪ P)`). -/
  petalNeg : Finset (Edge n) → PosDNF n
  /-- Heavy negative terms `heavyTerms petals petalNeg τ`. -/
  heavy : PosDNF n
  /-- Full set `{A ∈ active | core ⊂ A}` removed from `active` in this collapse. -/
  removed : PosDNF n

/-- Good probabilistic event for a collapsed batch `b` evaluated on `G` and planted edge set
`E_X`: (1) if `heavy` fails on `G ∪ E_X`, some petal holds in `G` with its negative guard false on
`G ∪ E_X`; (2) some petal holds in `G`; (3) every heavy term `B₀` is witnessed by a petal in `G`. -/
@[expose] def CleanBatch.GoodOn (b : CleanBatch n) (G E_X : Finset (Edge n)) : Prop :=
  (¬b.heavy.eval (G ∪ E_X) → ∃ P ∈ b.petals, P ⊆ G ∧ ¬(b.petalNeg P).eval (G ∪ E_X)) ∧
  (∃ P ∈ b.petals, P ⊆ G) ∧
  (∀ B₀ ∈ b.heavy, ∃ P ∈ b.petals, B₀ ∈ b.petalNeg P ∧ P ⊆ G)

/-- Mutable state of `greedyClean`. -/
structure CleanState (n : ℕ) where
  /-- Currently active distinct nonempty positive sets. -/
  active : PosDNF n
  /-- All edge sets ever inserted into `active`, plus `∅` if `halted = true`. -/
  blocked : PosDNF n
  /-- Guarding positive DNF attached to each `T ∈ blocked`. -/
  neg : Finset (Edge n) → PosDNF n
  /-- Whether `∅` has been triggered (halting further insertions). -/
  halted : Bool
  /-- Collapsed batches, most recent first. -/
  batches : List (CleanBatch n)

/-- View the blocked family and attached negative guards of `st` as a `PairDNF`. -/
@[expose] def CleanState.toPairDNF (st : CleanState n) : PairDNF n :=
  ⟨st.blocked, st.neg⟩

/-- Initial empty state. -/
private def CleanState.empty : CleanState n :=
  ⟨∅, ∅, fun _ => ∅, false, []⟩

/-- Candidate violating cores strictly contained in some active element. -/
private noncomputable def violatingCores (p : ℝ) (thresh : ℕ → ℝ) (active : PosDNF n) :
    Finset (Finset (Edge n)) :=
  (active.biUnion Finset.powerset).filter fun T => thresh T.card < extSum p active T

/-- Choose a petal size `e ∈ {1, ..., rPos}` maximizing the weight of
`{A ∈ removed | #(A \ T) = e}`. -/
private theorem exists_petalSize_gt {p : ℝ} {rPos : ℕ} (hrPos : 1 ≤ rPos)
    {T : Finset (Edge n)} {rem : PosDNF n}
    (hrem : ∀ A ∈ rem, T ⊂ A ∧ A.card ≤ rPos) {M : ℝ} (hgt : M < extSum p rem T) :
    ∃ e ∈ Icc 1 rPos, M / (rPos : ℝ) <
      (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e := by
  by_contra! hall
  refine hgt.not_ge ?_
  rw [extSum, filter_eq_self.mpr fun A hA => (hrem A hA).1,
    ← sum_fiberwise_of_maps_to (g := fun A => (A \ T).card) (t := Icc 1 rPos)
      fun A hA => mem_Icc.mpr ⟨card_pos.mpr (sdiff_nonempty.mpr (hrem A hA).1.not_subset),
        (card_le_card sdiff_subset).trans (hrem A hA).2⟩]
  refine (sum_le_sum fun e he => ?_).trans_eq (by
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))])
  have hinj : Set.InjOn (· \ T) (rem.filter fun A => (A \ T).card = e) := fun A₁ h₁ A₂ h₂ h => by
    simp only [mem_coe, mem_filter] at h₁ h₂
    dsimp only at h
    rw [← sdiff_union_of_subset (hrem A₁ h₁.1).1.subset, h,
      sdiff_union_of_subset (hrem A₂ h₂.1).1.subset]
  exact ((sum_congr rfl fun A hA => by rw [(mem_filter.mp hA).2]).trans
    (by rw [sum_const, nsmul_eq_mul, ← card_image_of_injOn hinj])).trans_le (hall e he)

/-- One collapse step choosing a maximum-cardinality violating core `T` (if any). -/
private noncomputable def collapseOne (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ) (st : CleanState n) :
    CleanState n :=
  if st.halted then st
  else
    let cands := violatingCores p thresh st.active
    if hc : cands.Nonempty then
      let T := Classical.choose (cands.exists_max_image Finset.card hc)
      let rem := st.active.filter (T ⊂ ·)
      let e := open scoped Classical in
        if he : ∃ e ∈ Icc 1 rPos,
            thresh T.card / (rPos : ℝ) <
              (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e then
          Classical.choose he
        else 1
      let petals := (rem.filter fun A => (A \ T).card = e).image (· \ T)
      let petalNeg : Finset (Edge n) → PosDNF n := fun P => st.neg (T ∪ P)
      let H := heavyTerms petals petalNeg τ
      let batch : CleanBatch n := ⟨T, e, petals, petalNeg, H, rem⟩
      let active' := st.active \ rem
      let neg' := Function.update st.neg T H
      if T = ∅ then
        ⟨active', insert ∅ st.blocked, neg', true, batch :: st.batches⟩
      else
        ⟨insert T active', insert T st.blocked, neg', false, batch :: st.batches⟩
    else st

/-- Run `collapseOne` for `fuel` iterations. -/
private noncomputable def collapseLoop (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ) :
    ℕ → CleanState n → CleanState n
  | 0, st => st
  | fuel + 1, st => collapseLoop p τ rPos thresh fuel (collapseOne p τ rPos thresh st)

/-- Insert one `PairTerm` if not halted and not subsumed by any element of `blocked`, then
restore the threshold bound via `collapseLoop`. -/
private noncomputable def insertOne (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ) (fuel : ℕ)
    (st : CleanState n) (item : PairTerm n) : CleanState n :=
  if st.halted then st
  else if ∃ T ∈ st.blocked, T ⊆ item.pos then st
  else
    let st₁ : CleanState n :=
      ⟨insert item.pos st.active, insert item.pos st.blocked,
       Function.update st.neg item.pos item.neg, false, st.batches⟩
    collapseLoop p τ rPos thresh fuel st₁

/-- Sort items by nondecreasing positive-term cardinality so newly inserted sets are never strict
subsets of existing active sets. -/
private def sortByCard (items : List (PairTerm n)) : List (PairTerm n) :=
  items.mergeSort fun a b => decide (a.pos.card ≤ b.pos.card)

/-- Greedy one-by-one paired-DNF cleanup over a list of `PairTerm`s inside ambient edge set
`V`, processing items in order of nondecreasing `pos.card`. -/
noncomputable def greedyClean (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) : CleanState n :=
  (sortByCard items).foldl (insertOne p τ rPos thresh (2 ^ V.card + 1)) CleanState.empty

/-! ### Invariant and structural lemmas -/

/-- Structural invariant for a single `CleanBatch`. -/
structure CleanBatch.Valid (V : Finset (Edge n)) (p γ τ : ℝ) (rPos rNeg : ℕ) (thresh : ℕ → ℝ)
    (b : CleanBatch n) : Prop where
  core_sub : b.core ⊆ V
  core_card_lt : b.core.card < rPos
  petalSize_pos : 1 ≤ b.petalSize
  petalSize_le : b.petalSize ≤ rPos
  removed_props : ∀ A ∈ b.removed, b.core ⊂ A ∧ A.card ≤ rPos ∧ A ⊆ V
  extSum_removed_core_le : extSum p b.removed b.core ≤ thresh b.core.card + 1
  extSum_removed_gt_le : ∀ S : Finset (Edge n), b.core.card < S.card →
    extSum p b.removed S ≤ thresh S.card
  petals_weight_gt : thresh b.core.card / (rPos : ℝ) < (b.petals.card : ℝ) * p ^ b.petalSize
  petals_lo_spread : ∀ S : Finset (Edge n), S.Nonempty →
    extSum p b.petals S ≤ thresh (b.core.card + 1)
  petals_props : ∀ P ∈ b.petals, P.card = b.petalSize ∧ P ⊆ V ∧ Disjoint P b.core ∧
    b.core ∪ P ∈ b.removed ∧
    (b.petalNeg P).BoundedIn V rNeg ∧
    IsSpread p (γ * τ⁻¹ ^ (rPos - (b.core.card + 1))) (b.petalNeg P) ∧
    ∀ B₀ ∈ b.petalNeg P, Disjoint B₀ (b.core ∪ P)
  heavy_eq : b.heavy = heavyTerms b.petals b.petalNeg τ

/-- Full structural invariant for `CleanState`, parameterized by `slack : ℝ` (`0` between
insertions, `1` during `collapseLoop`). -/
structure CleanInv (V : Finset (Edge n)) (p γ τ : ℝ) (rPos rNeg : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (slack : ℝ) (st : CleanState n) : Prop where
  active_sub_blocked : st.active ⊆ st.blocked
  active_nonempty : ∀ A ∈ st.active, A.Nonempty
  blocked_sub : ∀ T ∈ st.blocked, T.card ≤ rPos ∧ T ⊆ V
  no_strict_blocked_active : ∀ T ∈ st.blocked, ∀ A ∈ st.active, ¬(T ⊂ A)
  halted_iff : st.halted = true ↔ (∅ : Finset (Edge n)) ∈ st.blocked
  extSum_active_le : st.halted = false → ∀ S : Finset (Edge n),
    extSum p st.active S ≤ thresh S.card + slack
  extSum_active_le_one : ∀ S : Finset (Edge n), extSum p st.active S ≤ thresh S.card + 1
  neg_props : ∀ T ∈ st.blocked,
    (st.neg T).BoundedIn V rNeg ∧
    IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) (st.neg T) ∧
    ∀ B₀ ∈ st.neg T, Disjoint B₀ T
  batches_nodup : (st.batches.map CleanBatch.core).Nodup
  batches_valid : ∀ b ∈ st.batches,
    b.core ∈ st.blocked ∧ b.removed ⊆ st.blocked ∧
    (∀ P ∈ b.petals, b.petalNeg P = st.neg (b.core ∪ P)) ∧
    b.heavy = st.neg b.core ∧
    b.Valid V p γ τ rPos rNeg thresh
  accounted : ∀ A ∈ st.blocked, A.Nonempty →
    A ∈ st.active ∨ ∃ b ∈ st.batches, A ∈ b.removed
  origin : ∀ T ∈ st.blocked,
    (⟨T, st.neg T⟩ : PairTerm n) ∈ items ∨ ∃ b ∈ st.batches, b.core = T
  batches_ordered : ∀ (b : CleanBatch n) (rest : List (CleanBatch n)),
    (b :: rest).IsSuffix st.batches →
    ∀ P ∈ b.petals, (⟨b.core ∪ P, b.petalNeg P⟩ : PairTerm n) ∈ items ∨
      ∃ b' ∈ rest, b'.core = b.core ∪ P
  covered : st.halted = false → ∀ item ∈ items, ∃ T ∈ st.blocked, T ⊆ item.pos
  card_le_of_mem_active : ∀ A ∈ st.active, ∀ m : ℕ, (∀ x ∈ items, x.pos.card ≤ m) → A.card ≤ m

/-- Removing `rem = active.filter (T ⊂ ·)` and inserting `T` does not increase `extSum` at any
set `S`, provided `1 ≤ thresh T.card < extSum p active T`. -/
private theorem extSum_collapse_le {p : ℝ} (hp0 : 0 ≤ p) {active : PosDNF n}
    {T : Finset (Edge n)} (hgt : 1 ≤ extSum p active T) (S : Finset (Edge n)) :
    extSum p (insert T (active \ active.filter (T ⊂ ·))) S ≤ extSum p active S := by
  set rem := active.filter (T ⊂ ·)
  have hdecomp : extSum p active S = extSum p (active \ rem) S + extSum p rem S := by
    unfold extSum
    conv_lhs => rw [← sdiff_union_of_subset (filter_subset (T ⊂ ·) active), filter_union]
    exact sum_union (disjoint_filter_filter disjoint_sdiff_self_left)
  by_cases hST : S ⊂ T
  · have hins : extSum p (insert T (active \ rem)) S ≤
        p ^ (T \ S).card + extSum p (active \ rem) S := by
      simpa only [extSum, filter_insert, hST, ↓reduceIte] using
        sum_pow_sdiff_insert_le hp0 T S ((active \ rem).filter (S ⊂ ·))
    have hrem_ge : p ^ (T \ S).card ≤ extSum p rem S := by
      rw [extSum, filter_eq_self.mpr fun A hA => hST.trans (mem_filter.mp hA).2,
        sum_congr (g := fun A => p ^ (T \ S).card * p ^ (A \ T).card) rfl fun A hA => by
          have hTA := (mem_filter.mp hA).2
          rw [← pow_add, show (A \ S).card = (T \ S).card + (A \ T).card by
            have := card_sdiff_add_card_eq_card hST.subset
            have := card_sdiff_add_card_eq_card hTA.subset
            have := card_sdiff_add_card_eq_card (hST.subset.trans hTA.subset)
            omega], ← mul_sum]
      exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hgt (pow_nonneg hp0 _))
    linarith
  · rw [show extSum p (insert T (active \ rem)) S = extSum p (active \ rem) S by
      simp only [extSum, filter_insert, hST, ↓reduceIte], hdecomp]
    linarith [extSum_nonneg hp0 rem S]

/-- Lower-extension bound on the petals extracted around a maximal violating core `T`. -/
private theorem collapseOne_petals_lo {p : ℝ} {thresh : ℕ → ℝ} (hp0 : 0 ≤ p)
    (hth_anti : Antitone thresh) (hth_nn : ∀ t, 0 ≤ thresh t)
    {T : Finset (Edge n)} {rem petals : PosDNF n}
    (hmax_S : ∀ S : Finset (Edge n), T.card < S.card → extSum p rem S ≤ thresh S.card)
    (hpetals_prop : ∀ P ∈ petals, Disjoint P T ∧ T ∪ P ∈ rem) :
    ∀ S : Finset (Edge n), S.Nonempty → extSum p petals S ≤ thresh (T.card + 1) := by
  intro S hSn
  by_cases hST : Disjoint S T
  · have hTS_gt : T.card < (T ∪ S).card :=
      card_union_of_disjoint hST.symm ▸ Nat.lt_add_of_pos_right hSn.card_pos
    have hinj : Set.InjOn (T ∪ ·) (petals.filter (S ⊂ ·)) := fun P₁ h₁ P₂ h₂ h => by
      simpa [union_sdiff_cancel_left (hpetals_prop P₁ (mem_filter.mp h₁).1).1.symm,
        union_sdiff_cancel_left (hpetals_prop P₂ (mem_filter.mp h₂).1).1.symm] using
        congrArg (· \ T) h
    have hsub : (petals.filter (S ⊂ ·)).image (T ∪ ·) ⊆ rem.filter ((T ∪ S) ⊂ ·) := fun _ hA => by
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hA
      obtain ⟨hPm, hSP⟩ := mem_filter.mp hP
      have hPp := hpetals_prop P hPm
      exact mem_filter.mpr ⟨hPp.2, Finset.ssubset_iff_subset_ne.mpr
        ⟨union_subset_union_right hSP.subset, fun h => hSP.ne (by
          simpa [union_sdiff_cancel_left hST.symm, union_sdiff_cancel_left hPp.1.symm] using
            congrArg (· \ T) h)⟩⟩
    have hle : extSum p petals S ≤ extSum p rem (T ∪ S) := by
      rw [extSum, sum_congr (g := fun P => p ^ ((T ∪ P) \ (T ∪ S)).card) rfl fun P hP => by
          rw [← sdiff_sdiff_left,
            union_sdiff_cancel_left (hpetals_prop P (mem_filter.mp hP).1).1.symm],
        ← sum_image (f := fun A => p ^ (A \ (T ∪ S)).card) hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _
    exact (hle.trans (hmax_S (T ∪ S) hTS_gt)).trans (hth_anti hTS_gt)
  · rw [extSum, filter_eq_empty_iff.mpr fun P hP hSP =>
      hST (disjoint_of_subset_left hSP.subset (hpetals_prop P hP).1), sum_empty]
    exact hth_nn _

/-- Invariant preservation for a `collapseOne` step once the new batch is validated. -/
private theorem collapseOne_preserve_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh items 1 st)
    (hhaltf : st.halted = false)
    {T A₀ : Finset (Edge n)} {e : ℕ} {rem petals H : PosDNF n}
    (hA₀_act : A₀ ∈ st.active) (hTA₀ : T ⊂ A₀)
    (hT_lt : T.card < rPos) (hT_V : T ⊆ V) (hT_not_blk : T ∉ st.blocked)
    (hrem_def : rem = st.active.filter (T ⊂ ·))
    (hT_gt : thresh T.card < extSum p st.active T)
    (hH_props : H.BoundedIn V rNeg ∧ IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) H ∧
      ∀ B₀ ∈ H, Disjoint B₀ T)
    (hbatch_valid : (⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩ : CleanBatch n).Valid
      V p γ τ rPos rNeg thresh)
    (hpetals_rem : ∀ P ∈ petals, T ∪ P ∈ rem) :
    CleanInv V p γ τ rPos rNeg thresh items 1
      (if T = ∅ then
        ⟨st.active \ rem, insert ∅ st.blocked, Function.update st.neg T H, true,
          ⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩ :: st.batches⟩
      else
        ⟨insert T (st.active \ rem), insert T st.blocked, Function.update st.neg T H, false,
          ⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩ :: st.batches⟩) := by
  set batch : CleanBatch n := ⟨T, e, petals, fun P => st.neg (T ∪ P), H, rem⟩
  set active' : PosDNF n := if T = ∅ then st.active \ rem else insert T (st.active \ rem)
  set neg' := Function.update st.neg T H
  suffices CleanInv V p γ τ rPos rNeg thresh items 1
      ⟨active', insert T st.blocked, neg', decide (T = ∅), batch :: st.batches⟩ by
    split_ifs with hT0 <;> simpa [active', neg', batch, hT0] using this
  have hupd : ∀ X ∈ st.blocked, neg' X = st.neg X := fun X hX =>
    Function.update_of_ne (fun h : X = T => hT_not_blk (h ▸ hX)) _ _
  have hrem_sub : rem ⊆ st.blocked := hrem_def ▸ (filter_subset _ _).trans hinv.active_sub_blocked
  have hact_mem : ∀ A ∈ active', (A = T ∧ T ≠ ∅) ∨ (A ∈ st.active ∧ ¬T ⊂ A) := fun A hA => by
    unfold active' at hA
    split_ifs at hA with hT0
    · simp only [mem_sdiff, hrem_def, mem_filter] at hA
      exact Or.inr ⟨hA.1, fun h => hA.2 ⟨hA.1, h⟩⟩
    · exact (mem_insert.mp hA).elim (fun h => Or.inl ⟨h, hT0⟩) fun hA' => by
        simp only [mem_sdiff, hrem_def, mem_filter] at hA'
        exact Or.inr ⟨hA'.1, fun h => hA'.2 ⟨hA'.1, h⟩⟩
  have hext_le : ∀ S, extSum p active' S ≤ extSum p st.active S := fun S => by
    unfold active'
    split_ifs
    · exact extSum_mono_left hp0 sdiff_subset S
    · exact hrem_def ▸ extSum_collapse_le hp0 (by linarith [hth_one T.card hT_lt]) S
  refine ⟨fun A hA => (hact_mem A hA).elim (fun h => h.1 ▸ mem_insert_self _ _)
      fun h => mem_insert_of_mem (hinv.active_sub_blocked h.1),
    fun A hA => (hact_mem A hA).elim (fun h => h.1 ▸ ne_empty_iff_nonempty.mp h.2)
      fun h => hinv.active_nonempty A h.1,
    fun X hX => (mem_insert.mp hX).elim (fun h => h ▸ ⟨hT_lt.le, hT_V⟩) (hinv.blocked_sub X),
    fun X hX A hA hXA => by
      rcases mem_insert.mp hX with rfl | hX' <;> rcases hact_mem A hA with ⟨rfl, _⟩ | ⟨hA', hTA⟩
      · exact hXA.ne rfl
      · exact hTA hXA
      · exact hinv.no_strict_blocked_active X hX' A₀ hA₀_act (hXA.trans hTA₀)
      · exact hinv.no_strict_blocked_active X hX' A hA' hXA,
    by simp only [decide_eq_true_eq, mem_insert, eq_comm (a := (∅ : Finset (Edge n))),
      ← hinv.halted_iff, hhaltf, Bool.false_eq_true, or_false],
    fun _ S => (hext_le S).trans (hinv.extSum_active_le hhaltf S),
    fun S => (hext_le S).trans (hinv.extSum_active_le_one S),
    fun X hX => by
      rcases mem_insert.mp hX with rfl | hX'
      · simpa only [neg', Function.update_self] using hH_props
      · simpa only [hupd X hX'] using hinv.neg_props X hX',
    List.nodup_cons.mpr ⟨fun hm =>
      let ⟨b, hb, hbc⟩ := List.mem_map.mp hm
      hT_not_blk ((show b.core = T from hbc) ▸ (hinv.batches_valid b hb).1), hinv.batches_nodup⟩,
    fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨mem_insert_self _ _, hrem_sub.trans (subset_insert _ _),
          fun P hP => (hupd _ (hrem_sub (hpetals_rem P hP))).symm,
          (Function.update_self T H st.neg).symm, hbatch_valid⟩
      · have hv := hinv.batches_valid b hb'
        exact ⟨mem_insert_of_mem hv.1, hv.2.1.trans (subset_insert _ _),
          fun P hP =>
            (hv.2.2.1 P hP).trans (hupd _ (hv.2.1 (hv.2.2.2.2.petals_props P hP).2.2.2.1)).symm,
          hv.2.2.2.1.trans (hupd _ hv.1).symm, hv.2.2.2.2⟩,
    fun A hA hAne => by
      rcases mem_insert.mp hA with rfl | hA'
      · exact Or.inl (by simp [active', hAne.ne_empty])
      · rcases hinv.accounted A hA' hAne with hact | ⟨b, hb, hAb⟩
        · by_cases hm : A ∈ rem
          · exact Or.inr ⟨batch, List.mem_cons_self, hm⟩
          · exact Or.inl (by by_cases hT0 : T = ∅ <;> simp [active', hT0, hact, hm])
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hAb⟩,
    fun X hX => by
      rcases mem_insert.mp hX with rfl | hX'
      · exact Or.inr ⟨batch, List.mem_cons_self, rfl⟩
      · simpa only [hupd X hX'] using
          (hinv.origin X hX').imp id fun ⟨b, hb, hbc⟩ => ⟨b, List.mem_cons_of_mem _ hb, hbc⟩,
    fun b rest ⟨l, hl⟩ P hP => by
      cases l with
      | nil =>
        rcases List.cons.inj (by simpa using hl) with ⟨rfl, rfl⟩
        exact hinv.origin (T ∪ P) (hrem_sub (hpetals_rem P hP))
      | cons _ l' => exact hinv.batches_ordered b rest ⟨l', (List.cons.inj hl).2⟩ P hP,
    fun _ item hitem => (hinv.covered hhaltf item hitem).imp fun _ h =>
      ⟨mem_insert_of_mem h.1, h.2⟩,
    fun A hA m hm => (hact_mem A hA).elim
      (fun h => h.1 ▸ (card_lt_card hTA₀).le.trans (hinv.card_le_of_mem_active A₀ hA₀_act m hm))
      fun h => hinv.card_le_of_mem_active A h.1 m hm⟩

/-- Validate the heavy negative terms and `CleanBatch.Valid` for a `collapseOne` step. -/
private theorem collapseOne_batch_valid {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh items 1 st)
    (hhaltf : st.halted = false)
    {T : Finset (Edge n)} {e : ℕ} {rem petals : PosDNF n}
    (hT_lt : T.card < rPos) (hT_V : T ⊆ V)
    (hrem_def : rem = st.active.filter (T ⊂ ·))
    (hrem_props : ∀ A ∈ rem, T ⊂ A ∧ A.card ≤ rPos)
    (hrem_ext_eq : extSum p rem T = extSum p st.active T)
    (he_mem : e ∈ Icc 1 rPos)
    (he_gt : thresh T.card / (rPos : ℝ) <
      (((rem.filter fun A => (A \ T).card = e).image (· \ T)).card : ℝ) * p ^ e)
    (hpetals_def : petals = (rem.filter fun A => (A \ T).card = e).image (· \ T))
    (hmax_S : ∀ S : Finset (Edge n), T.card < S.card → extSum p rem S ≤ thresh S.card)
    (hpetals_prop : ∀ P ∈ petals, P.card = e ∧ P ⊆ V ∧ Disjoint P T ∧ T ∪ P ∈ rem)
    (hpetals_lo : ∀ S : Finset (Edge n), S.Nonempty → extSum p petals S ≤ thresh (T.card + 1)) :
    let petalNeg : Finset (Edge n) → PosDNF n := fun P => st.neg (T ∪ P)
    let H := heavyTerms petals petalNeg τ
    (H.BoundedIn V rNeg ∧ IsSpread p (γ * τ⁻¹ ^ (rPos - T.card)) H ∧
      ∀ B₀ ∈ H, Disjoint B₀ T) ∧
    (⟨T, e, petals, petalNeg, H, rem⟩ : CleanBatch n).Valid V p γ τ rPos rNeg thresh := by
  intro petalNeg H
  have hpetalNeg_props : ∀ P ∈ petals, (petalNeg P).BoundedIn V rNeg ∧
      IsSpread p (γ * τ⁻¹ ^ (rPos - (T.card + 1))) (petalNeg P) ∧
      ∀ B₀ ∈ petalNeg P, Disjoint B₀ (T ∪ P) := fun P hP => by
    have hTP := mem_filter.mp (hrem_def ▸ (hpetals_prop P hP).2.2.2)
    have hnp := hinv.neg_props (T ∪ P) (hinv.active_sub_blocked hTP.1)
    have := card_lt_card hTP.2
    exact ⟨hnp.1, hnp.2.1.mono_gamma (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hτ0).mpr hτ1) (by omega)) hγ0), hnp.2.2⟩
  exact ⟨⟨fun B₀ hB₀ => let ⟨P, hP, hB₀P⟩ := mem_biUnion.mp (mem_filter.mp hB₀).1
        (hpetalNeg_props P hP).1 B₀ hB₀P,
      (isSpread_heavyTerms hp0 (by positivity) hτ0
        fun P hP => (hpetalNeg_props P hP).2.1).mono_gamma (le_of_eq (by
          rw [show rPos - T.card = (rPos - (T.card + 1)) + 1 by omega, pow_succ, div_eq_mul_inv]
          ring)),
      fun B₀ hB₀ => let ⟨P, hP, hB₀P⟩ := mem_biUnion.mp (mem_filter.mp hB₀).1
        disjoint_of_subset_right subset_union_left ((hpetalNeg_props P hP).2.2 B₀ hB₀P)⟩,
    ⟨hT_V, hT_lt, (mem_Icc.mp he_mem).1, (mem_Icc.mp he_mem).2,
      fun A hA => ⟨(hrem_props A hA).1, (hrem_props A hA).2,
        (hinv.blocked_sub A (hinv.active_sub_blocked (mem_filter.mp (hrem_def ▸ hA)).1)).2⟩,
      hrem_ext_eq ▸ hinv.extSum_active_le hhaltf T, hmax_S, hpetals_def ▸ he_gt, hpetals_lo,
      fun P hP => ⟨(hpetals_prop P hP).1, (hpetals_prop P hP).2.1, (hpetals_prop P hP).2.2.1,
        (hpetals_prop P hP).2.2.2, (hpetalNeg_props P hP).1, (hpetalNeg_props P hP).2.1,
        (hpetalNeg_props P hP).2.2⟩, rfl⟩⟩

/-- One step of `collapseOne` preserves `CleanInv ... 1` and strictly grows `blocked` when
`halted = false` and `violatingCores` is nonempty. -/
private theorem collapseOne_step {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh items 1 st) :
    CleanInv V p γ τ rPos rNeg thresh items 1 (collapseOne p τ rPos thresh st) ∧
      (st.halted = false → (violatingCores p thresh st.active).Nonempty →
        st.blocked.card < (collapseOne p τ rPos thresh st).blocked.card) := by
  by_cases hhalt : st.halted = true
  · simp only [collapseOne, hhalt, ↓reduceIte]
    exact ⟨hinv, fun hf => by cases hf⟩
  have hhaltf : st.halted = false := Bool.eq_false_iff.mpr hhalt
  by_cases hc : (violatingCores p thresh st.active).Nonempty
  · set cands := violatingCores p thresh st.active
    have hspec := Classical.choose_spec (cands.exists_max_image Finset.card hc)
    set T := Classical.choose (cands.exists_max_image Finset.card hc)
    have hT_gt : thresh T.card < extSum p st.active T := (mem_filter.mp hspec.1).2
    set rem := st.active.filter (T ⊂ ·)
    obtain ⟨A₀, hA₀⟩ : rem.Nonempty := by_contra fun hemp => by
      rw [extSum, show st.active.filter (T ⊂ ·) = ∅ from not_nonempty_iff_eq_empty.mp hemp,
        sum_empty] at hT_gt
      linarith [hth_nn T.card]
    obtain ⟨hA₀_act, hTA₀⟩ := mem_filter.mp hA₀
    have hA₀_sub := hinv.blocked_sub A₀ (hinv.active_sub_blocked hA₀_act)
    have hT_not_blk : T ∉ st.blocked := fun hTb =>
      hinv.no_strict_blocked_active T hTb A₀ hA₀_act hTA₀
    have hrem_props : ∀ A ∈ rem, T ⊂ A ∧ A.card ≤ rPos := fun A hA =>
      ⟨(mem_filter.mp hA).2, (hinv.blocked_sub A (hinv.active_sub_blocked (mem_filter.mp hA).1)).1⟩
    have hrem_ext_eq : extSum p rem T = extSum p st.active T := by
      simp only [extSum, rem, filter_filter, and_self]
    have hex_e := exists_petalSize_gt hrPos hrem_props (hrem_ext_eq ▸ hT_gt)
    set e := Classical.choose hex_e
    have he_spec := Classical.choose_spec hex_e
    set petals := (rem.filter fun A => (A \ T).card = e).image (· \ T)
    have hmax_S : ∀ S : Finset (Edge n), T.card < S.card → extSum p rem S ≤ thresh S.card :=
      fun S hS => by
        by_cases hSm : S ∈ st.active.biUnion Finset.powerset
        · by_contra! hgt
          have := hspec.2 S (mem_filter.mpr ⟨hSm,
            hgt.trans_le (extSum_mono_left hp0 (filter_subset _ _) S)⟩)
          omega
        · rw [extSum, filter_eq_empty_iff.mpr fun A hA hSA =>
            hSm (mem_biUnion.mpr ⟨A, (mem_filter.mp hA).1, mem_powerset.mpr hSA.subset⟩), sum_empty]
          exact hth_nn S.card
    have hpetals_prop : ∀ P ∈ petals, P.card = e ∧ P ⊆ V ∧ Disjoint P T ∧ T ∪ P ∈ rem :=
      fun _ hP => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hP
      obtain ⟨hA_rem, hAe⟩ := mem_filter.mp hA
      have hAf := mem_filter.mp hA_rem
      exact ⟨hAe, sdiff_subset.trans (hinv.blocked_sub A (hinv.active_sub_blocked hAf.1)).2,
        disjoint_sdiff_self_left, by rwa [union_sdiff_of_subset hAf.2.subset]⟩
    obtain ⟨hH_props, hbatch_valid⟩ := collapseOne_batch_valid hp0 hγ0 hτ0 hτ1 hinv hhaltf
      ((card_lt_card hTA₀).trans_le hA₀_sub.1) (hTA₀.subset.trans hA₀_sub.2) rfl hrem_props
      hrem_ext_eq he_spec.1 he_spec.2 rfl hmax_S hpetals_prop
      (collapseOne_petals_lo hp0 hth_anti hth_nn hmax_S
        fun P hP => ⟨(hpetals_prop P hP).2.2.1, (hpetals_prop P hP).2.2.2⟩)
    simp only [collapseOne, hhaltf, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte, hex_e,
      cands, T, rem]
    refine ⟨collapseOne_preserve_inv hp0 hth_one hinv hhaltf hA₀_act hTA₀
      ((card_lt_card hTA₀).trans_le hA₀_sub.1) (hTA₀.subset.trans hA₀_sub.2) hT_not_blk rfl hT_gt
      hH_props hbatch_valid fun P hP => (hpetals_prop P hP).2.2.2, fun _ _ => ?_⟩
    have hcard : st.blocked.card < (insert T st.blocked).card := by
      rw [card_insert_of_notMem hT_not_blk]
      omega
    split_ifs with hT0
    · exact hT0 ▸ hcard
    · exact hcard
  · simp only [collapseOne, hhaltf, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]
    exact ⟨hinv, fun _ => False.elim⟩

/-- Relax slack `0` to slack `1` inside `CleanInv`. -/
private theorem collapseLoop_correct {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) :
    ∀ (fuel : ℕ) (st : CleanState n),
      CleanInv V p γ τ rPos rNeg thresh items 1 st →
      2 ^ V.card - st.blocked.card < fuel →
      CleanInv V p γ τ rPos rNeg thresh items 0 (collapseLoop p τ rPos thresh fuel st) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro st hinv hfuel
    unfold collapseLoop
    by_cases hdone : st.halted = true ∨ ¬(violatingCores p thresh st.active).Nonempty
    · have hfix : collapseOne p τ rPos thresh st = st := by
        unfold collapseOne
        rcases hdone with hh | hnc
        · simp [hh]
        · split_ifs <;> simp_all
      have hloop_eq : ∀ k : ℕ, collapseLoop p τ rPos thresh k st = st := fun k => by
        induction k with | zero => rfl | succ k ihk => rw [collapseLoop, hfix, ihk]
      rw [hfix, hloop_eq]
      refine { hinv with extSum_active_le := fun hf S => ?_ }
      rw [add_zero]
      by_cases hSm : S ∈ st.active.biUnion Finset.powerset
      · exact by_contra fun hgt =>
          hdone.resolve_left (by simp [hf]) ⟨S, mem_filter.mpr ⟨hSm, not_le.mp hgt⟩⟩
      · rw [extSum, filter_eq_empty_iff.mpr fun A hA hSA =>
          hSm (mem_biUnion.mpr ⟨A, hA, mem_powerset.mpr hSA.subset⟩), sum_empty]
        exact hth_nn S.card
    · push Not at hdone
      obtain ⟨hinv', hlt⟩ := collapseOne_step hp0 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hinv
      have := hlt (Bool.eq_false_iff.mpr hdone.1) hdone.2
      have : (collapseOne p τ rPos thresh st).blocked.card ≤ 2 ^ V.card :=
        (card_le_card fun T hT => mem_powerset.mpr (hinv'.blocked_sub T hT).2).trans_eq
          (card_powerset V)
      exact ih _ hinv' (by omega)

/-- Inserting a fresh (unsubsumed) item preserves `CleanInv ... 1` before collapsing. -/
private theorem insertOne_fresh_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {pref : List (PairTerm n)} {item : PairTerm n}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh pref 0 st)
    (hhf : st.halted = false) (hsub : ¬∃ T ∈ st.blocked, T ⊆ item.pos)
    (hi : item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
      item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos)
    (hcross : ∀ x ∈ pref, x.pos.card ≤ item.pos.card) :
    CleanInv V p γ τ rPos rNeg thresh (pref ++ [item]) 1
      ⟨insert item.pos st.active, insert item.pos st.blocked,
        Function.update st.neg item.pos item.neg, false, st.batches⟩ := by
  have hnot_blk : item.pos ∉ st.blocked := fun hm => hsub ⟨item.pos, hm, Subset.rfl⟩
  have hupd : ∀ X ∈ st.blocked, Function.update st.neg item.pos item.neg X = st.neg X :=
    fun X hX => Function.update_of_ne (fun h : X = item.pos => hnot_blk (h ▸ hX)) _ _
  have hext1 : ∀ S : Finset (Edge n),
      extSum p (insert item.pos st.active) S ≤ thresh S.card + 1 := fun S => by
    have hle : extSum p (insert item.pos st.active) S ≤ 1 + extSum p st.active S := by
      unfold extSum
      rw [filter_insert]
      split_ifs
      · exact (sum_pow_sdiff_insert_le hp0 item.pos S _).trans
          (add_le_add (pow_le_one₀ hp0 hp1) le_rfl)
      · linarith
    linarith [hinv.extSum_active_le hhf S]
  refine ⟨insert_subset_insert item.pos hinv.active_sub_blocked,
    fun A hA => (mem_insert.mp hA).elim (fun h => h ▸ hi.1) (hinv.active_nonempty A),
    fun T hT => (mem_insert.mp hT).elim (fun h => h ▸ ⟨hi.2.1, hi.2.2.1⟩) (hinv.blocked_sub T),
    fun T hT A hA hTA => by
      rcases mem_insert.mp hT with rfl | hT' <;> rcases mem_insert.mp hA with rfl | hA'
      · exact hTA.ne rfl
      · have := hinv.card_le_of_mem_active A hA' item.pos.card hcross
        have := card_lt_card hTA
        omega
      · exact hsub ⟨T, hT', hTA.subset⟩
      · exact hinv.no_strict_blocked_active T hT' A hA' hTA,
    by simp only [Bool.false_eq_true, mem_insert, eq_comm (a := (∅ : Finset (Edge n))),
      hi.1.ne_empty, false_or, ← hinv.halted_iff, hhf],
    fun _ => hext1, hext1,
    fun T hT => by
      rcases mem_insert.mp hT with rfl | hT'
      · simpa only [Function.update_self] using ⟨hi.2.2.2.1,
          hi.2.2.2.2.1.mono_gamma ((mul_one γ).symm.trans_le
            (mul_le_mul_of_nonneg_left (one_le_pow₀ ((one_le_inv₀ hτ0).mpr hτ1)) hγ0)),
          hi.2.2.2.2.2⟩
      · simpa only [hupd T hT'] using hinv.neg_props T hT',
    hinv.batches_nodup,
    fun b hb =>
      let hv := hinv.batches_valid b hb
      ⟨mem_insert_of_mem hv.1, hv.2.1.trans (subset_insert _ _),
        fun P hP =>
          (hv.2.2.1 P hP).trans (hupd _ (hv.2.1 (hv.2.2.2.2.petals_props P hP).2.2.2.1)).symm,
        hv.2.2.2.1.trans (hupd _ hv.1).symm, hv.2.2.2.2⟩,
    fun A hA hAne => (mem_insert.mp hA).elim (fun h => Or.inl (h ▸ mem_insert_self _ _))
      fun hA' => (hinv.accounted A hA' hAne).imp mem_insert_of_mem id,
    fun T hT => by
      rcases mem_insert.mp hT with rfl | hT'
      · exact Or.inl (by simp)
      · simpa only [hupd T hT'] using (hinv.origin T hT').imp (List.mem_append_left _) id,
    fun b r hs P hP => (hinv.batches_ordered b r hs P hP).imp (List.mem_append_left _) id,
    fun _ x hx => (List.mem_append.mp hx).elim
      (fun hx' => (hinv.covered hhf x hx').imp fun _ h => ⟨mem_insert_of_mem h.1, h.2⟩)
      (fun hx' => ⟨item.pos, mem_insert_self _ _, (List.mem_singleton.mp hx') ▸ Subset.rfl⟩),
    fun A hA m hm => (mem_insert.mp hA).elim
      (fun h => h ▸ hm item (List.mem_append_right _ (List.mem_singleton_self _)))
      (fun hA' => hinv.card_le_of_mem_active A hA' m fun x hx => hm x (List.mem_append_left _ hx))⟩

/-- One step of `insertOne` preserves `CleanInv ... 0`. -/
private theorem insertOne_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {pref : List (PairTerm n)} {item : PairTerm n}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t)
    {st : CleanState n} (hinv : CleanInv V p γ τ rPos rNeg thresh pref 0 st)
    (hi : item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
      item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos)
    (hcross : ∀ x ∈ pref, x.pos.card ≤ item.pos.card) :
    CleanInv V p γ τ rPos rNeg thresh (pref ++ [item]) 0
      (insertOne p τ rPos thresh (2 ^ V.card + 1) st item) := by
  unfold insertOne
  have hkeep : (st.halted = false → ∃ T ∈ st.blocked, T ⊆ item.pos) →
      CleanInv V p γ τ rPos rNeg thresh (pref ++ [item]) 0 st := fun hcov =>
    { hinv with
      origin := fun T hT => (hinv.origin T hT).imp (List.mem_append_left _) id
      batches_ordered := fun b r hs P hP =>
        (hinv.batches_ordered b r hs P hP).imp (List.mem_append_left _) id
      covered := fun hf x hx => (List.mem_append.mp hx).elim (hinv.covered hf x)
        (fun hx' => (List.mem_singleton.mp hx') ▸ hcov hf)
      card_le_of_mem_active := fun A hA m hm =>
        hinv.card_le_of_mem_active A hA m fun x hx => hm x (List.mem_append_left _ hx) }
  split_ifs with hh hsub
  · exact hkeep fun hf => by simp [hh] at hf
  · exact hkeep fun _ => hsub
  · exact collapseLoop_correct hp0 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn _ _
      (insertOne_fresh_inv hp0 hp1 hγ0 hτ0 hτ1 hinv (Bool.eq_false_iff.mpr hh) hsub hi hcross)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))

/-- Main structural invariant of `greedyClean`. -/
theorem greedyClean_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t)
    (hitems : ∀ item ∈ items,
      item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
      item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos) :
    CleanInv V p γ τ rPos rNeg thresh items 0 (greedyClean V p τ rPos thresh items) := by
  have hgen : ∀ (pref suf : List (PairTerm n)) (st : CleanState n),
      (∀ item ∈ suf, item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
        item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧
        ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos) →
      (∀ x ∈ pref, ∀ y ∈ suf, x.pos.card ≤ y.pos.card) →
      suf.Pairwise (fun a b => a.pos.card ≤ b.pos.card) →
      CleanInv V p γ τ rPos rNeg thresh pref 0 st →
      CleanInv V p γ τ rPos rNeg thresh (pref ++ suf) 0
        (suf.foldl (insertOne p τ rPos thresh (2 ^ V.card + 1)) st) := by
    intro pref suf
    induction suf generalizing pref with
    | nil => intro st _ _ _ hinv; simpa using hinv
    | cons item rest ih =>
      intro st hsuf hcross hpw hinv
      rw [List.pairwise_cons] at hpw
      have hstep := insertOne_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hinv
        (hsuf item List.mem_cons_self) fun x hx => hcross x hx item List.mem_cons_self
      have hcross' : ∀ x ∈ pref ++ [item], ∀ y ∈ rest, x.pos.card ≤ y.pos.card := fun x hx y hy =>
        (List.mem_append.mp hx).elim (fun hx' => hcross x hx' y (List.mem_cons_of_mem _ hy))
          (fun hx' => (List.mem_singleton.mp hx') ▸ hpw.1 y hy)
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using
        ih (pref ++ [item]) _ (fun x hx => hsuf x (List.mem_cons_of_mem _ hx)) hcross' hpw.2 hstep
  have hemp : CleanInv V p γ τ rPos rNeg thresh [] 0 CleanState.empty :=
    ⟨Subset.rfl, by simp [CleanState.empty], by simp [CleanState.empty], by simp [CleanState.empty],
      by simp [CleanState.empty], fun _ S => by simp [CleanState.empty, extSum, hth_nn],
      fun S => by
        simp only [CleanState.empty, extSum, filter_empty, sum_empty]
        linarith [hth_nn S.card],
      by simp [CleanState.empty], by simp [CleanState.empty], by simp [CleanState.empty],
      by simp [CleanState.empty], by simp [CleanState.empty],
      fun b r ⟨l, hl⟩ => by cases l <;> simp [CleanState.empty] at hl,
      by simp, by simp [CleanState.empty]⟩
  have hmem_iff : ∀ x, x ∈ sortByCard items ↔ x ∈ items := fun x =>
    (List.mergeSort_perm items _).mem_iff
  have hpw : (sortByCard items).Pairwise (fun a b => a.pos.card ≤ b.pos.card) :=
    (List.pairwise_mergeSort (l := items)
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega).imp
      fun hab => of_decide_eq_true hab
  have hsorted := hgen [] (sortByCard items) CleanState.empty
    (fun item h => hitems item ((hmem_iff item).mp h)) (by simp) hpw hemp
  simp only [List.nil_append] at hsorted
  exact { hsorted with
    origin := fun T hT => (hsorted.origin T hT).imp (hmem_iff _).mp id
    batches_ordered := fun b r hs P hP =>
      (hsorted.batches_ordered b r hs P hP).imp (hmem_iff _).mp id
    covered := fun hf x hx => hsorted.covered hf x ((hmem_iff x).mpr hx)
    card_le_of_mem_active := fun A hA m hm =>
      hsorted.card_le_of_mem_active A hA m fun x hx => hm x ((hmem_iff x).mp hx) }

/-! ### Extension-spread bound for `blocked.erase ∅` -/

/-- Explicit spread bound on `blocked.erase ∅`, independent of the input list length. -/
@[expose] def cleanSpreadBound (rPos : ℕ) (M : ℝ) : ℝ :=
  (rPos : ℝ) * ((2 : ℝ) ^ (rPos + 3) * M) ^ rPos

/-- `cleanSpreadBound rPos M` is nonnegative whenever `0 ≤ M`. -/
theorem cleanSpreadBound_nonneg (rPos : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ cleanSpreadBound rPos M := by
  unfold cleanSpreadBound; positivity

/-- Per-batch extension bound for a batch whose core is not contained in `S`. -/
private theorem batch_removed_extSum_nsub_le {V : Finset (Edge n)} {p γ τ M : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {b : CleanBatch n} (hp0 : 0 ≤ p)
    (hthM : ∀ u : ℕ, thresh u + 1 ≤ M) (hv : b.Valid V p γ τ rPos rNeg thresh)
    (S : Finset (Edge n)) :
    extSum p b.removed S ≤ p ^ (b.core \ S).card * (1 + M) := by
  set US := S ∪ b.core
  have hUS_le : extSum p b.removed US ≤ M := by
    by_cases heq : b.core = US
    · exact heq ▸ hv.extSum_removed_core_le.trans (hthM _)
    · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, heq⟩)
      linarith [hv.extSum_removed_gt_le US hlt, hthM US.card]
  refine (sum_le_sum_of_subset_of_nonneg (t := b.removed.filter (US ⊆ ·)) (fun A hA => by
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1, union_subset hA.2.subset (hv.removed_props A hA.1).1.subset⟩)
    fun _ _ _ => pow_nonneg hp0 _).trans ?_
  rw [← sum_filter_add_sum_filter_not (b.removed.filter (US ⊆ ·)) (· = US)]
  have heq_t : ∑ A ∈ (b.removed.filter (US ⊆ ·)).filter (· = US), p ^ (A \ S).card ≤
      p ^ (b.core \ S).card :=
    (sum_le_sum_of_subset_of_nonneg (fun A hA => mem_singleton.mpr (mem_filter.mp hA).2)
      fun _ _ _ => pow_nonneg hp0 _).trans_eq (by rw [sum_singleton, union_sdiff_left])
  have hne_t : ∑ A ∈ (b.removed.filter (US ⊆ ·)).filter (· ≠ US), p ^ (A \ S).card ≤
      p ^ (b.core \ S).card * M := by
    rw [sum_congr (g := fun A => p ^ (b.core \ S).card * p ^ (A \ US).card) rfl fun A hA => by
        have hUSA : US ⊆ A := (mem_filter.mp (mem_filter.mp hA).1).2
        rw [← pow_add, show (A \ S).card = (b.core \ S).card + (A \ US).card by
          have := card_sdiff_add_card_eq_card (subset_union_left.trans hUSA)
          have := card_sdiff_add_card_eq_card hUSA
          have : (b.core \ S).card + S.card = US.card :=
            union_sdiff_left (s := S) (t := b.core) ▸ card_sdiff_add_card_eq_card subset_union_left
          omega], ← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (fun A hA => by
        simp only [mem_filter] at hA ⊢
        exact ⟨hA.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨hA.1.2, hA.2.symm⟩⟩)
      fun _ _ _ => pow_nonneg hp0 _).trans hUS_le) (pow_nonneg hp0 _)
  linarith

/-- Level-`t` extension-spread bound for `st.blocked`. -/
private theorem blocked_filter_level_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hp0 : 0 ≤ p) (hrPos : 1 ≤ rPos) (hth_anti : Antitone thresh)
    (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st) :
    ∀ t : ℕ, t ≤ rPos → ∀ S : Finset (Edge n), S.card < t →
      extSum p (st.blocked.filter fun A => A.card = t) S ≤
        ((2 : ℝ) ^ (rPos + 3) * (thresh 0 + 1)) ^ t := by
  classical
  set M : ℝ := thresh 0 + 1
  set K : ℝ := (2 : ℝ) ^ (rPos + 3) * M
  have hM2 : 2 ≤ M := by linarith [hth_one 0 hrPos]
  have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ rPos := one_le_pow₀ (by norm_num)
  have hKdef : K = 8 * (2 : ℝ) ^ rPos * M := by
    simp only [K, pow_add]
    ring
  have hK2 : 2 ≤ K := by nlinarith
  have hthM : ∀ u : ℕ, thresh u + 1 ≤ M := fun u => by linarith [hth_anti (Nat.zero_le u)]
  have hinj_core : Set.InjOn CleanBatch.core st.batches.toFinset := fun _ h₁ _ h₂ =>
    (List.nodup_map_iff_inj_on hinv.batches_nodup.of_map).mp hinv.batches_nodup
      _ (List.mem_toFinset.mp h₁) _ (List.mem_toFinset.mp h₂)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htr S hSt
    have hSr : S.card ≤ rPos := by omega
    set remB := st.batches.toFinset.filter (fun b => b.core.card < t)
    have hsum1 : extSum p (st.blocked.filter fun A => A.card = t) S ≤
        extSum p st.active S + ∑ b ∈ remB, extSum p b.removed S :=
      (sum_le_sum_of_subset_of_nonneg (t := (st.active ∪ remB.biUnion CleanBatch.removed).filter
          (S ⊂ ·)) (fun A hA => by
          simp only [mem_filter] at hA
          refine mem_filter.mpr ⟨(hinv.accounted A hA.1.1 (card_pos.mp (by omega))).elim
            (mem_union_left _) fun ⟨b, hb, hAb⟩ => mem_union_right _ (mem_biUnion.mpr
              ⟨b, mem_filter.mpr ⟨List.mem_toFinset.mpr hb,
                hA.1.2 ▸ card_lt_card ((hinv.batches_valid b hb).2.2.2.2.removed_props A hAb).1⟩,
              hAb⟩), hA.2⟩)
        fun _ _ _ => pow_nonneg hp0 _).trans
        ((extSum_union_le hp0 _ _ S).trans (add_le_add le_rfl (extSum_biUnion_le hp0 _ _ S)))
    set D := st.blocked.filter (·.card < t)
    have hrem_le : ∑ b ∈ remB, extSum p b.removed S ≤ (1 + M) * ∑ C ∈ D, p ^ (C \ S).card := by
      refine (sum_le_sum fun b hb => batch_removed_extSum_nsub_le hp0 hthM
        (hinv.batches_valid b (List.mem_toFinset.mp (mem_filter.mp hb).1)).2.2.2.2 S).trans ?_
      rw [← sum_mul, mul_comm _ (1 + M),
        ← sum_image (f := fun C : Finset (Edge n) => p ^ (C \ S).card)
          (hinj_core.mono (filter_subset _ _))]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun _ hC => by
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
        exact mem_filter.mpr
          ⟨(hinv.batches_valid b (List.mem_toFinset.mp (mem_filter.mp hb).1)).1,
            (mem_filter.mp hb).2⟩) fun _ _ _ => pow_nonneg hp0 _) (by linarith)
    have hsub : ∑ C ∈ D.filter (· ⊆ S), p ^ (C \ S).card ≤ (2 : ℝ) ^ rPos := by
      rw [sum_congr (g := fun _ => (1 : ℝ)) rfl fun C hC => by
          rw [sdiff_eq_empty_iff_subset.mpr (mem_filter.mp hC).2, card_empty, pow_zero],
        sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast ((card_le_card fun C hC => mem_powerset.mpr (mem_filter.mp hC).2).trans_eq
        (card_powerset S)).trans (Nat.pow_le_pow_right (by norm_num) hSr)
    have hnsub : ∑ C ∈ D.filter (¬· ⊆ S), p ^ (C \ S).card ≤
        (2 : ℝ) ^ rPos * ∑ u ∈ range t, K ^ u := by
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range t)
        (fun C hC => mem_range.mpr (mem_filter.mp (mem_filter.mp hC).1).2), mul_sum]
      refine sum_le_sum fun u hu => (sum_pow_sdiff_le_two_pow_mul hp0 (by positivity)
        (fun C hC => (mem_filter.mp (mem_filter.mp hC).1).2) fun U₀ _ ⟨C, hC⟩ => by
          simp only [mem_filter] at hC
          have hlt : U₀.card < u := hC.1.2 ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hC.2 ▸ inter_subset_left, fun h => hC.1.1.2 (h ▸ hC.2 ▸ inter_subset_right)⟩)
          exact (extSum_mono_left hp0 (fun A hA =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hA).1).1).1,
              (mem_filter.mp hA).2⟩) U₀).trans (ih u (mem_range.mp hu) (by omega) U₀ hlt)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hSr) (by positivity))
    have hKtm : (1 : ℝ) ≤ K ^ (t - 1) := one_le_pow₀ (by linarith)
    have hKt : K ^ t = K * K ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hgeom : ∑ u ∈ range t, K ^ u ≤ 2 * K ^ (t - 1) := by nlinarith [geom_sum_mul K t]
    have hP : 1 ≤ (2 : ℝ) ^ rPos * K ^ (t - 1) := one_le_mul_of_one_le_of_one_le h2r hKtm
    have hD_le : ∑ C ∈ D, p ^ (C \ S).card ≤ 3 * ((2 : ℝ) ^ rPos * K ^ (t - 1)) := by
      rw [← sum_filter_add_sum_filter_not D (· ⊆ S)]
      nlinarith [mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ rPos)]
    have hact_le : extSum p st.active S ≤ M := (hinv.extSum_active_le_one S).trans (hthM S.card)
    nlinarith [show K ^ t = 8 * M * ((2 : ℝ) ^ rPos * K ^ (t - 1)) by
      rw [hKt, hKdef]
      ring]

/-- `blocked.erase ∅` is `(p, cleanSpreadBound rPos (thresh 0 + 1))`-spread. -/
theorem greedyClean_isSpread {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hp0 : 0 ≤ p) (hrPos : 1 ≤ rPos) (hth_anti : Antitone thresh)
    (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st) :
    IsSpread p (cleanSpreadBound rPos (thresh 0 + 1)) (st.blocked.erase ∅) := by
  classical
  set M : ℝ := thresh 0 + 1
  set K : ℝ := (2 : ℝ) ^ (rPos + 3) * M
  have hK1 : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [hth_one 0 hrPos])
  have hlevel := blocked_filter_level_le hp0 hrPos hth_anti hth_one hinv
  intro S
  unfold extSum
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 rPos) fun A hA => by
    simp only [mem_filter, mem_erase, mem_Icc] at hA ⊢
    exact ⟨card_pos.mpr (ne_empty_iff_nonempty.mp hA.1.1), (hinv.blocked_sub A hA.1.2).1⟩]
  refine (sum_le_sum fun t ht => ?_).trans_eq
    (by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, cleanSpreadBound])
  by_cases hSt : S.card < t
  · refine ((sum_le_sum_of_subset_of_nonneg (fun A hA => by
        simp only [mem_filter, mem_erase] at hA ⊢
        exact ⟨⟨hA.1.1.2, hA.2⟩, hA.1.2⟩)
      fun _ _ _ => pow_nonneg hp0 _).trans (hlevel t (mem_Icc.mp ht).2 S hSt)).trans
      (pow_le_pow_right₀ hK1 (mem_Icc.mp ht).2)
  · rw [filter_eq_empty_iff.mpr fun A hA hAt => by have := card_lt_card (mem_filter.mp hA).2; omega,
      sum_empty]
    positivity

/-! ### Semantic soundness and `SmallOn` preservation -/

/-- Whenever `st.toPairDNF.eval (G ∪ E_X)` holds and every collapsed batch is `GoodOn G E_X`,
some input term `t ∈ items` satisfies `t.toPairDNF.eval (G ∪ E_X)`. -/
theorem greedyClean_eval_sound {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {G E_X : Finset (Edge n)} (hgood : ∀ b ∈ st.batches, b.GoodOn G E_X)
    (heval : st.toPairDNF.eval (G ∪ E_X)) :
    ∃ t ∈ items, t.toPairDNF.eval (G ∪ E_X) := by
  have hsuf : ∀ (bs : List (CleanBatch n)), bs.IsSuffix st.batches →
      ∀ b ∈ bs, b.core ⊆ G ∪ E_X → ¬b.heavy.eval (G ∪ E_X) →
        ∃ t ∈ items, t.toPairDNF.eval (G ∪ E_X) := by
    intro bs
    induction bs with
    | nil => intro _ _ hb; cases hb
    | cons b₀ rest ih =>
      intro hs b hb hcore hnh
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hb_mem : b ∈ st.batches := hs.subset List.mem_cons_self
        obtain ⟨P, hP, hPG, hPn⟩ := (hgood b hb_mem).1 hnh
        have hsub : b.core ∪ P ⊆ G ∪ E_X := union_subset hcore (hPG.trans subset_union_left)
        rcases hinv.batches_ordered b rest hs P hP with hitem | ⟨b', hb', hbc⟩
        · exact ⟨⟨b.core ∪ P, b.petalNeg P⟩, hitem,
            (PairDNF.eval_singleton _ _ _).mpr ⟨hsub, hPn⟩⟩
        · have hv := hinv.batches_valid b hb_mem
          have hv' := hinv.batches_valid b' (hs.subset (List.mem_cons_of_mem _ hb'))
          have hheq : b'.heavy = b.petalNeg P := by rw [hv'.2.2.2.1, hbc, ← hv.2.2.1 P hP]
          exact ih ((List.suffix_cons b rest).trans hs) b' hb' (hbc ▸ hsub) (hheq ▸ hPn)
      · exact ih ((List.suffix_cons b₀ rest).trans hs) b hb' hcore hnh
  obtain ⟨T, hT, hTG, hnT⟩ := heval
  rcases hinv.origin T hT with hitem | ⟨b, hb, hbc⟩
  · exact ⟨⟨T, st.neg T⟩, hitem, (PairDNF.eval_singleton _ _ _).mpr ⟨hTG, hnT⟩⟩
  · exact hsuf st.batches List.suffix_rfl b hb (hbc ▸ hTG)
      (by rw [(hinv.batches_valid b hb).2.2.2.1, hbc]; exact hnT)

/-- Singleton-tolerant preservation of `SmallOn` (allowing positive input terms to be singletons
`{e}`, needed for depth-0 edge literals when `k ∈ {3, 4}`): every `T ∈ st.blocked` with
`T ⊆ G ∪ E_X` satisfies `Small k (T ∩ E_X) ∨ ∃ e, T = {e}`, and every negative term
`B₀ ∈ st.neg T` satisfies `Small k (B₀ ∩ E_X)`. -/
theorem greedyClean_smallOn_or_singleton {k : ℕ} (hk : 1 ≤ k)
    {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)} {st : CleanState n}
    (hinv : CleanInv V p γ τ rPos rNeg thresh items 0 st)
    {G E_X : Finset (Edge n)} (hgood : ∀ b ∈ st.batches, b.GoodOn G E_X)
    (hitems_sm : ∀ item ∈ items, item.pos ⊆ G ∪ E_X →
      (Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X)) :
    ∀ T ∈ st.blocked, T ⊆ G ∪ E_X →
      (Small k (T ∩ E_X) ∨ ∃ e : Edge n, T = {e}) ∧
        ∀ B₀ ∈ st.neg T, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X) := by
  have hsuf : ∀ (bs : List (CleanBatch n)), bs.IsSuffix st.batches →
      ∀ b ∈ bs, b.core ⊆ G ∪ E_X →
        Small k (b.core ∩ E_X) ∧
          ∀ B₀ ∈ b.heavy, B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X) := by
    intro bs
    induction bs with
    | nil => intro _ _ hb; cases hb
    | cons b₀ rest ih =>
      intro hs b hb hcore
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hb_mem : b ∈ st.batches := hs.subset List.mem_cons_self
        have hv := hinv.batches_valid b hb_mem
        have hstep : ∀ P' ∈ b.petals, P' ⊆ G →
            (Small k ((b.core ∪ P') ∩ E_X) ∨ ∃ e : Edge n, b.core ∪ P' = {e}) ∧
              ∀ B₀ ∈ b.petalNeg P', B₀ ⊆ G ∪ E_X → Small k (B₀ ∩ E_X) := fun P' hP' hPG => by
          have hsub : b.core ∪ P' ⊆ G ∪ E_X := union_subset hcore (hPG.trans subset_union_left)
          rcases hinv.batches_ordered b rest hs P' hP' with hitem | ⟨b', hb', hbc⟩
          · exact hitems_sm _ hitem hsub
          · have hv' := hinv.batches_valid b' (hs.subset (List.mem_cons_of_mem _ hb'))
            have hheq : b'.heavy = b.petalNeg P' := by rw [hv'.2.2.2.1, hbc, ← hv.2.2.1 P' hP']
            have hres := ih ((List.suffix_cons b rest).trans hs) b' hb' (hbc ▸ hsub)
            exact ⟨Or.inl (hbc ▸ hres.1), hheq ▸ hres.2⟩
        refine ⟨?_, fun B₀ hB₀ hB₀G =>
          let ⟨P', hP', hB₀P, hPG⟩ := (hgood b hb_mem).2.2 B₀ hB₀
          (hstep P' hP' hPG).2 B₀ hB₀P hB₀G⟩
        obtain ⟨P', hP', hPG⟩ := (hgood b hb_mem).2.1
        rcases (hstep P' hP' hPG).1 with hsm | ⟨e, heq⟩
        · exact hsm.mono (inter_subset_inter subset_union_left Subset.rfl)
        · have hlt := card_lt_card
            (hv.2.2.2.2.removed_props (b.core ∪ P') (hv.2.2.2.2.petals_props P' hP').2.2.2.1).1
          rw [heq, card_singleton] at hlt
          rw [card_eq_zero.mp (by omega : b.core.card = 0), empty_inter]
          exact small_empty hk
      · exact ih ((List.suffix_cons b₀ rest).trans hs) b hb' hcore
  intro T hT hTG
  rcases hinv.origin T hT with hitem | ⟨b, hb, hbc⟩
  · exact hitems_sm _ hitem hTG
  · have hres := hsuf st.batches List.suffix_rfl b hb (hbc ▸ hTG)
    rw [(hinv.batches_valid b hb).2.2.2.1, hbc] at hres
    exact ⟨Or.inl (hbc ▸ hres.1), hres.2⟩

end Cslib.Circuits.Boolean.RossmanClique
