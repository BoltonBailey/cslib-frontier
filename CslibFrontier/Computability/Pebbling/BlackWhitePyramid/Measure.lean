/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Pyramid
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pyramid blocking, connected-component spreading, and Klawe's measure

Combinatorial foundations for Klawe's black-white pebbling lower bound on the pyramid `Π_h`
(`Cslib.Pebbling.pyramid h`), following [Klawe1985] and [Nordstrom2015Survey], Section 4
(Definitions 4.15–4.16): level-slice filters, pyramid blocking (`blockedSet`) with level-`ℓ`
projection and mutual cross-hiding, undirected connected-component spreading, Klawe's measure and
potential (`klaweMeasure`, `klaweMeasurePos`, `klawePot`), pyramid lower bounds, and unified
component-swap measure bounds (`klaweMeasure_replace_comp_le`).

## Main definitions

* `Cslib.Pebbling.BlackWhitePyramid.blockedSet`: vertices of `Π_h` hidden from all sources by `X`.
* `Cslib.Pebbling.BlackWhitePyramid.compOf`, `Cslib.Pebbling.BlackWhitePyramid.compsOf`:
  connected components of the undirected induced subgraph on `S ⊆ V(Π_h)`.
* `Cslib.Pebbling.BlackWhitePyramid.klaweMeasure`,
  `Cslib.Pebbling.BlackWhitePyramid.klaweMeasurePos`,
  `Cslib.Pebbling.BlackWhitePyramid.klawePot`: Klawe's measure, positive-level measure, and
  hiding potential.

## Main results

* `Cslib.Pebbling.BlackWhitePyramid.compOf_blockedSet_level_spread`: connected-component
  spreading bound `|K_{= j}| + (j - ℓ_K) ≤ |(X ∩ K)_{≤ j}|`.
* `Cslib.Pebbling.BlackWhitePyramid.level_add_two_le_klaweMeasure`,
  `Cslib.Pebbling.BlackWhitePyramid.level_add_one_le_max_klaweMeasure`: persistent and dual
  visiting pyramid lower bounds on Klawe's measure.
* `Cslib.Pebbling.BlackWhitePyramid.klaweMeasure_replace_comp_le`: unified upper bound when
  replacing a component slice `U_K ⊆ U` by a greedy replacement `Y_K`.
* `Cslib.Pebbling.BlackWhitePyramid.union_subset_blockedSet_of_mutual`: mutual cross-hiding for
  disjoint black and white sets.

## References

* [M. M. Klawe, *A tight bound for black and white pebbles on the pyramid*][Klawe1985].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Section 4 (Definitions
  4.15–4.16, Lemma 4.18).
-/

public section

namespace Cslib.Pebbling.BlackWhitePyramid

variable {h : ℕ}

/-! ## Level filters and partition identities -/

/-- Vertices of `S` at level exactly `k`. -/
def atLevel (S : Finset (PyramidVertex h)) (k : ℕ) : Finset (PyramidVertex h) :=
  S.filter fun v => v.level = k

/-- Vertices of `S` at level at least `k`. -/
def geLevel (S : Finset (PyramidVertex h)) (k : ℕ) : Finset (PyramidVertex h) :=
  S.filter fun v => k ≤ v.level

/-- Vertices of `S` at level strictly above `k`. -/
def gtLevel (S : Finset (PyramidVertex h)) (k : ℕ) : Finset (PyramidVertex h) :=
  S.filter fun v => k < v.level

/-- Vertices of `S` at level at most `k`. -/
def leLevel (S : Finset (PyramidVertex h)) (k : ℕ) : Finset (PyramidVertex h) :=
  S.filter fun v => v.level ≤ k

/-- Vertices of `S` at level strictly below `k`. -/
def ltLevel (S : Finset (PyramidVertex h)) (k : ℕ) : Finset (PyramidVertex h) :=
  S.filter fun v => v.level < k

/-- Membership characterization for `atLevel`. -/
@[simp, scoped grind =]
theorem mem_atLevel {S : Finset (PyramidVertex h)} {k : ℕ} {v : PyramidVertex h} :
    v ∈ atLevel S k ↔ v ∈ S ∧ v.level = k := Finset.mem_filter

/-- Membership characterization for `geLevel`. -/
@[simp, scoped grind =]
theorem mem_geLevel {S : Finset (PyramidVertex h)} {k : ℕ} {v : PyramidVertex h} :
    v ∈ geLevel S k ↔ v ∈ S ∧ k ≤ v.level := Finset.mem_filter

/-- Membership characterization for `gtLevel`. -/
@[simp, scoped grind =]
theorem mem_gtLevel {S : Finset (PyramidVertex h)} {k : ℕ} {v : PyramidVertex h} :
    v ∈ gtLevel S k ↔ v ∈ S ∧ k < v.level := Finset.mem_filter

private theorem mem_leLevel {S : Finset (PyramidVertex h)} {k : ℕ} {v : PyramidVertex h} :
    v ∈ leLevel S k ↔ v ∈ S ∧ v.level ≤ k := Finset.mem_filter

/-- Membership characterization for `ltLevel`. -/
@[simp, scoped grind =]
theorem mem_ltLevel {S : Finset (PyramidVertex h)} {k : ℕ} {v : PyramidVertex h} :
    v ∈ ltLevel S k ↔ v ∈ S ∧ v.level < k := Finset.mem_filter

private theorem geLevel_union (S T : Finset (PyramidVertex h)) (k : ℕ) :
    geLevel (S ∪ T) k = geLevel S k ∪ geLevel T k := Finset.ext fun _ => by grind

private theorem geLevel_subset (S : Finset (PyramidVertex h)) (k : ℕ) : geLevel S k ⊆ S :=
  Finset.filter_subset _ _

private theorem geLevel_mono {S T : Finset (PyramidVertex h)} (hST : S ⊆ T) (k : ℕ) :
    geLevel S k ⊆ geLevel T k := Finset.filter_subset_filter _ hST

private theorem geLevel_eq_self {S : Finset (PyramidVertex h)} {k : ℕ}
    (hS : ∀ u ∈ S, k ≤ u.level) : geLevel S k = S := Finset.ext fun _ => by grind

/-- Cardinality of `geLevel S k` is at most `S.card`. -/
theorem card_geLevel_le (S : Finset (PyramidVertex h)) (k : ℕ) : (geLevel S k).card ≤ S.card :=
  Finset.card_filter_le _ _

/-- Partition of `S.card` at level `k` into `≤ k` and `> k`. -/
theorem card_leLevel_add_gtLevel (S : Finset (PyramidVertex h)) (k : ℕ) :
    (leLevel S k).card + (gtLevel S k).card = S.card := by
  simpa only [leLevel, gtLevel, not_le] using
    Finset.card_filter_add_card_filter_not (s := S) fun v => v.level ≤ k

/-- Partition of `S.card` at level `k` into `< k` and `≥ k`. -/
theorem card_ltLevel_add_geLevel (S : Finset (PyramidVertex h)) (k : ℕ) :
    (ltLevel S k).card + (geLevel S k).card = S.card := by
  simpa only [ltLevel, geLevel, not_lt] using
    Finset.card_filter_add_card_filter_not (s := S) fun v => v.level < k

@[local grind =]
private theorem card_leLevel_succ (S : Finset (PyramidVertex h)) (k : ℕ) :
    (leLevel S (k + 1)).card = (leLevel S k).card + (atLevel S (k + 1)).card :=
  Finset.card_filter_eq_add S (fun _ _ => by omega) (fun _ _ _ _ => by omega)

/-- Splitting `geLevel S k` into `atLevel S k` and `geLevel S (k + 1)`. -/
theorem card_geLevel_eq_atLevel_add_succ (S : Finset (PyramidVertex h)) (k : ℕ) :
    (geLevel S k).card = (atLevel S k).card + (geLevel S (k + 1)).card :=
  Finset.card_filter_eq_add S (fun _ _ => by omega) (fun _ _ _ _ => by omega)

/-! ## Pyramid blocking and one-level contraction -/

open Classical in
/-- The set of vertices of `Π_h` blocked (hidden from all sources) by `X`. -/
noncomputable def blockedSet (X : Finset (PyramidVertex h)) : Finset (PyramidVertex h) :=
  Finset.univ.filter fun v => ¬ Unblocked (pyramid h) X v

private theorem mem_blockedSet {X : Finset (PyramidVertex h)} {v : PyramidVertex h} :
    v ∈ blockedSet X ↔ ¬ Unblocked (pyramid h) X v := by
  simp [blockedSet]

/-- Every set `X` is contained in `blockedSet X`. -/
theorem subset_blockedSet (X : Finset (PyramidVertex h)) : X ⊆ blockedSet X :=
  fun _ hv => mem_blockedSet.2 fun hun => hun.notMem hv

private theorem mem_blockedSet_zero {X : Finset (PyramidVertex h)} {v : PyramidVertex h}
    (hv : v.level = 0) : v ∈ blockedSet X ↔ v ∈ X := by
  rw [mem_blockedSet]
  refine ⟨fun hnb => by_contra fun hnot =>
      hnb (.source (fun _ h => Nat.succ_ne_zero _ (hv ▸ (pyramid_adj.1 h).1).symm) hnot),
    fun hmem hun => hun.notMem hmem⟩

private theorem mem_blockedSet_succ {X : Finset (PyramidVertex h)} {k j : ℕ}
    (hkj : k + 1 + j ≤ h) :
    (⟨k + 1, j, hkj⟩ : PyramidVertex h) ∈ blockedSet X ↔
      (⟨k + 1, j, hkj⟩ : PyramidVertex h) ∈ X ∨
        ((⟨k, j, by omega⟩ : PyramidVertex h) ∈ blockedSet X ∧
          (⟨k, j + 1, by omega⟩ : PyramidVertex h) ∈ blockedSet X) := by
  simp only [mem_blockedSet]
  constructor
  · intro hnb
    by_contra hcon
    push Not at hcon
    by_cases h1 : Unblocked (pyramid h) X ⟨k, j, by omega⟩
    · exact hnb (.step h1 (pyramid_adj.2 ⟨rfl, .inl rfl⟩) hcon.1)
    · exact hnb (.step (hcon.2 h1) (pyramid_adj.2 ⟨rfl, .inr rfl⟩) hcon.1)
  · rintro (hmem | ⟨h1, h2⟩) hun
    · exact hun.notMem hmem
    · obtain ⟨u, hadj, hun_u⟩ :=
        hun.exists_adj (u₀ := ⟨k, j, by omega⟩) (pyramid_adj.2 ⟨rfl, .inl rfl⟩)
      obtain ⟨l, p, hlp⟩ := u
      simp only [pyramid_adj] at hadj
      obtain rfl : l = k := by omega
      rcases hadj.2 with rfl | rfl
      · exact h1 hun_u
      · exact h2 hun_u

/-- A non-source vertex whose predecessors are all blocked by `X` is itself blocked by `X`. -/
theorem mem_blockedSet_of_forall_adj {X : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv0 : v.level ≠ 0)
    (hpred : ∀ u, (pyramid h).Adj u v → u ∈ blockedSet X) : v ∈ blockedSet X := by
  obtain ⟨_ | k, j, hkj⟩ := v
  · exact absurd rfl hv0
  · exact (mem_blockedSet_succ hkj).2 (.inr
      ⟨hpred ⟨k, j, by omega⟩ (pyramid_adj.2 ⟨rfl, .inl rfl⟩),
       hpred ⟨k, j + 1, by omega⟩ (pyramid_adj.2 ⟨rfl, .inr rfl⟩)⟩)

private theorem blockedSet_induction {X : Finset (PyramidVertex h)} {P : PyramidVertex h → Prop}
    (hmem : ∀ v ∈ X, P v)
    (hstep : ∀ v, v.level ≠ 0 → v ∈ blockedSet X →
      (∀ u, (pyramid h).Adj u v → u ∈ blockedSet X ∧ P u) → P v)
    {v : PyramidVertex h} (hv : v ∈ blockedSet X) : P v := by
  obtain ⟨k, j, hkj⟩ := v
  induction k generalizing j with
  | zero => exact hmem _ ((mem_blockedSet_zero rfl).1 hv)
  | succ k ih =>
    rcases (mem_blockedSet_succ hkj).1 hv with hm | ⟨h1, h2⟩
    · exact hmem _ hm
    · refine hstep _ (Nat.succ_ne_zero k) hv fun u hu => ?_
      obtain ⟨l, p, hlp⟩ := u
      simp only [pyramid_adj] at hu
      obtain rfl : l = k := by omega
      rcases hu.2 with rfl | rfl
      · exact ⟨h1, ih p hlp h1⟩
      · exact ⟨h2, ih (j + 1) hlp h2⟩

private theorem mem_blockedSet_cases {X : Finset (PyramidVertex h)} {v : PyramidVertex h}
    (hv : v ∈ blockedSet X) :
    v ∈ X ∨ (v.level ≠ 0 ∧ ∀ u, (pyramid h).Adj u v → u ∈ blockedSet X) :=
  blockedSet_induction
    (P := fun w => w ∈ X ∨ (w.level ≠ 0 ∧ ∀ u, (pyramid h).Adj u w → u ∈ blockedSet X))
    (fun _ hu => .inl hu) (fun _ hu0 _ ih => .inr ⟨hu0, fun p hp => (ih p hp).1⟩) hv

/-- Below level `ℓ`, blocking is monotone under inclusion below level `ℓ`. -/
theorem mem_blockedSet_of_subset_lt {X Y : Finset (PyramidVertex h)} {ℓ : ℕ}
    (hsub : ∀ u : PyramidVertex h, u.level < ℓ → u ∈ X → u ∈ Y)
    {v : PyramidVertex h} (hv : v.level < ℓ) (hvX : v ∈ blockedSet X) :
    v ∈ blockedSet Y :=
  blockedSet_induction (P := fun w => w.level < ℓ → w ∈ blockedSet Y)
    (fun u hu hlt => subset_blockedSet Y (hsub u hlt hu))
    (fun _ hu0 _ ih hlt => mem_blockedSet_of_forall_adj hu0 fun p hp =>
      (ih p hp).2 (Nat.lt_trans (Nat.lt_of_succ_le (pyramid_adj.1 hp).1.ge) hlt)) hvX hv

/-- Blocking is monotone in the blocking set. -/
theorem blockedSet_mono {X Y : Finset (PyramidVertex h)} (hXY : X ⊆ Y) :
    blockedSet X ⊆ blockedSet Y := fun v =>
  mem_blockedSet_of_subset_lt (ℓ := h + 1) (fun _ _ hu => hXY hu)
    (Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) v.le))

/-- Blocking is idempotent: if `X ⊆ blockedSet Y` then `blockedSet X ⊆ blockedSet Y`. -/
theorem blockedSet_subset_of_subset_blockedSet {X Y : Finset (PyramidVertex h)}
    (hXY : X ⊆ blockedSet Y) : blockedSet X ⊆ blockedSet Y := fun _ =>
  blockedSet_induction (P := fun w => w ∈ blockedSet Y) (fun _ hu => hXY hu)
    fun _ hu0 _ ih => mem_blockedSet_of_forall_adj hu0 fun p hp => (ih p hp).2

private theorem card_image_pos_of_level {k : ℕ} {A : Finset (PyramidVertex h)}
    (hA : ∀ v ∈ A, v.level = k) : (A.image PyramidVertex.pos).card = A.card :=
  Finset.card_image_of_injOn fun _ ha _ hb hab =>
    PyramidVertex.ext ((hA _ ha).trans (hA _ hb).symm) hab

private theorem card_atLevel_succ_le_of_supported {K X : Finset (PyramidVertex h)} {k : ℕ}
    (hsupp : ∀ v ∈ K, v.level = k + 1 → v ∉ X →
      (∃ hv1 : k + v.pos ≤ h, (⟨k, v.pos, hv1⟩ : PyramidVertex h) ∈ K) ∧
      (∃ hv2 : k + (v.pos + 1) ≤ h, (⟨k, v.pos + 1, hv2⟩ : PyramidVertex h) ∈ K)) :
    (atLevel K (k + 1)).card ≤ (atLevel (X ∩ K) (k + 1)).card + (atLevel K k).card ∧
      ((atLevel K k).Nonempty →
        (atLevel K (k + 1)).card + 1 ≤ (atLevel (X ∩ K) (k + 1)).card + (atLevel K k).card) := by
  let R := atLevel K (k + 1) \ atLevel (X ∩ K) (k + 1)
  have hsplit : R.card + (atLevel (X ∩ K) (k + 1)).card = (atLevel K (k + 1)).card :=
    Finset.card_sdiff_add_card_eq_card fun _ _ => by grind
  have hcardR := card_image_pos_of_level (A := R) fun _ hv =>
    (mem_atLevel.1 (Finset.mem_sdiff.1 hv).1).2
  have hcardA := card_image_pos_of_level (A := atLevel K k) fun _ hv => (mem_atLevel.1 hv).2
  have hsuppR {v : PyramidVertex h} (hvR : v ∈ R) :=
    let ⟨hvK, hvl⟩ := mem_atLevel.1 (Finset.mem_sdiff.1 hvR).1
    hsupp v hvK hvl fun hX =>
      (Finset.mem_sdiff.1 hvR).2 (mem_atLevel.2 ⟨Finset.mem_inter.2 ⟨hX, hvK⟩, hvl⟩)
  have hR_pos_sub : R.image PyramidVertex.pos ⊆ (atLevel K k).image PyramidVertex.pos :=
      fun _ hp => by
    obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨⟨hv1, hmem1⟩, _⟩ := hsuppR hvR
    exact Finset.mem_image.2 ⟨⟨k, v.pos, hv1⟩, mem_atLevel.2 ⟨hmem1, rfl⟩, rfl⟩
  have hcard_le := Finset.card_le_card hR_pos_sub
  refine ⟨by omega, fun hneA => ?_⟩
  have hneImg : ((atLevel K k).image PyramidVertex.pos).Nonempty := hneA.image _
  let m := ((atLevel K k).image PyramidVertex.pos).max' hneImg
  have hm_mem : m ∈ (atLevel K k).image PyramidVertex.pos := Finset.max'_mem _ hneImg
  have hm_not_R : m ∉ R.image PyramidVertex.pos := fun hmR => by
    obtain ⟨v, hvR, hvm⟩ := Finset.mem_image.1 hmR
    obtain ⟨_, ⟨hv2, hmem2⟩⟩ := hsuppR hvR
    have hle := Finset.le_max' ((atLevel K k).image PyramidVertex.pos) (m + 1)
      (Finset.mem_image.2 ⟨⟨k, v.pos + 1, hv2⟩, mem_atLevel.2 ⟨hmem2, rfl⟩, by simp [hvm]⟩)
    omega
  have hsub_erase : R.image PyramidVertex.pos ⊆ ((atLevel K k).image PyramidVertex.pos).erase m :=
    Finset.subset_erase.2 ⟨hR_pos_sub, hm_not_R⟩
  finset_card

private theorem card_atLevel_blockedSet_le_leLevel (X : Finset (PyramidVertex h)) (ℓ : ℕ) :
    (atLevel (blockedSet X) ℓ).card ≤ (leLevel X ℓ).card := by
  induction ℓ with
  | zero =>
    exact Finset.card_le_card fun v hv => mem_leLevel.2
      ⟨(mem_blockedSet_zero (mem_atLevel.1 hv).2).1 (mem_atLevel.1 hv).1, (mem_atLevel.1 hv).2.le⟩
  | succ k ih =>
    have hstep := (card_atLevel_succ_le_of_supported (K := blockedSet X) (X := X) (k := k)
      fun ⟨l, j, hlj⟩ hv hvk hvX => by
        obtain rfl : l = k + 1 := hvk
        dsimp only
        rcases (mem_blockedSet_succ hlj).1 hv with hmem | ⟨h1, h2⟩
        · exact absurd hmem hvX
        · exact ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩⟩).1
    rw [Finset.inter_eq_left.2 (subset_blockedSet X)] at hstep
    grind

private theorem mem_blockedSet_union_proj {U W : Finset (PyramidVertex h)} {ℓ : ℕ}
    (hminU : ∀ u ∈ U, ℓ ≤ u.level) {v : PyramidVertex h} (hvl : ℓ ≤ v.level)
    (hv : v ∈ blockedSet (U ∪ W)) :
    v ∈ blockedSet (U ∪ (atLevel (blockedSet W) ℓ ∪ gtLevel W ℓ)) := by
  refine blockedSet_induction
    (P := fun w => ℓ ≤ w.level → w ∈ blockedSet (U ∪ (atLevel (blockedSet W) ℓ ∪ gtLevel W ℓ)))
    (fun u hu hlu => ?_) (fun u hu0 _ ih hlu => ?_) hv hvl
  · rcases Finset.mem_union.1 hu with hU | hW
    · exact subset_blockedSet _ (Finset.mem_union_left _ hU)
    · refine subset_blockedSet _ (Finset.mem_union_right _ ?_)
      exact if heq : u.level = ℓ
        then Finset.mem_union_left _ (mem_atLevel.2 ⟨subset_blockedSet W hW, heq⟩)
        else Finset.mem_union_right _ (mem_gtLevel.2 ⟨hW, Nat.lt_of_le_of_ne hlu (Ne.symm heq)⟩)
  · by_cases heq : u.level = ℓ
    · have hsub : ∀ x : PyramidVertex h, x.level < ℓ → x ∈ U ∪ W → x ∈ W := fun x hxl hx =>
        (Finset.mem_union.1 hx).resolve_left fun hxU => Nat.not_le_of_lt hxl (hminU x hxU)
      have hubW : u ∈ blockedSet W := mem_blockedSet_of_forall_adj hu0 fun p hp =>
        mem_blockedSet_of_subset_lt hsub (heq ▸ Nat.lt_of_succ_le (pyramid_adj.1 hp).1.ge)
          (ih p hp).1
      exact subset_blockedSet _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (mem_atLevel.2 ⟨hubW, heq⟩)))
    · exact mem_blockedSet_of_forall_adj hu0 fun p hp =>
        (ih p hp).2 (Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_ne hlu (Ne.symm heq)) (pyramid_adj.1 hp).1))

/-- **Level-`ℓ` white projection:** when every element of `U` has level `≥ ℓ` and
`B ⊆ blockedSet (U ∪ W)`, projecting `W` to `W' = atLevel (blockedSet W) ℓ ∪ gtLevel W ℓ` and
restricting `B` to `B' = B \ blockedSet W` preserves size (`|W'| ≤ |W|`), preserves hiding
(`B' ⊆ blockedSet (U ∪ W')`), and lifts any replacement hiding set back to `(B, W)`. -/
theorem blockedSet_level_proj {B W U : Finset (PyramidVertex h)} {ℓ : ℕ}
    (hides : B ⊆ blockedSet (U ∪ W)) (hminU : ∀ u ∈ U, ℓ ≤ u.level) :
    let W' := atLevel (blockedSet W) ℓ ∪ gtLevel W ℓ
    let B' := B \ blockedSet W
    W'.card ≤ W.card ∧
    B' ⊆ blockedSet (U ∪ W') ∧
    (∀ S : Finset (PyramidVertex h), B' ⊆ blockedSet (S ∪ W') → B ⊆ blockedSet (S ∪ W)) := by
  intro W' B'
  have hW'_card : W'.card ≤ W.card := by
    have : W'.card ≤ (atLevel (blockedSet W) ℓ).card + (gtLevel W ℓ).card :=
      Finset.card_union_le _ _
    have := card_atLevel_blockedSet_le_leLevel W ℓ
    have := card_leLevel_add_gtLevel W ℓ
    omega
  have hW'_sub : W' ⊆ blockedSet W := fun v hv => (Finset.mem_union.1 hv).elim
    (fun h1 => (mem_atLevel.1 h1).1) (fun h2 => subset_blockedSet W (mem_gtLevel.1 h2).1)
  refine ⟨hW'_card, fun v hv => ?_, fun S hS v hvB => ?_⟩
  · obtain ⟨hvB, hnotbW⟩ := Finset.mem_sdiff.1 hv
    have hvl : ℓ ≤ v.level := by_contra fun hlt =>
      hnotbW (mem_blockedSet_of_subset_lt (fun u hul hu =>
        (Finset.mem_union.1 hu).resolve_left fun huU => Nat.not_le_of_lt hul (hminU u huU))
        (Nat.lt_of_not_ge hlt) (hides hvB))
    exact mem_blockedSet_union_proj hminU hvl (hides hvB)
  · by_cases hvbW : v ∈ blockedSet W
    · exact blockedSet_mono Finset.subset_union_right hvbW
    · have hsub : S ∪ W' ⊆ blockedSet (S ∪ W) :=
        Finset.union_subset ((subset_blockedSet S).trans (blockedSet_mono Finset.subset_union_left))
          (hW'_sub.trans (blockedSet_mono Finset.subset_union_right))
      exact blockedSet_subset_of_subset_blockedSet hsub (hS (Finset.mem_sdiff.2 ⟨hvB, hvbW⟩))

/-- Cross-hiding lemma: if `Disjoint B W`, `B ⊆ blockedSet (U_B ∪ W)`, and
`W ⊆ blockedSet (U_W ∪ B)`, then `B ∪ W ⊆ blockedSet (U_B ∪ U_W)`. -/
theorem union_subset_blockedSet_of_mutual {B W U_B U_W : Finset (PyramidVertex h)}
    (hdisj : Disjoint B W) (hB : B ⊆ blockedSet (U_B ∪ W)) (hW : W ⊆ blockedSet (U_W ∪ B)) :
    B ∪ W ⊆ blockedSet (U_B ∪ U_W) := by
  have hmain : ∀ k (v : PyramidVertex h), v.level = k →
      (v ∈ blockedSet (U_B ∪ W) ∨ v ∈ blockedSet (U_W ∪ B)) →
      v ∈ blockedSet (U_B ∪ U_W) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hvk hv
      have hfrom {X Y : Finset (PyramidVertex h)} (hX : X ⊆ U_B ∪ U_W)
          (hstep : ∀ p, p.level < k → p ∈ blockedSet (X ∪ Y) → p ∈ blockedSet (U_B ∪ U_W))
          (hmem : v ∈ blockedSet (X ∪ Y)) (hnotY : v ∉ Y) :
          v ∈ blockedSet (U_B ∪ U_W) :=
        (mem_blockedSet_cases hmem).elim
          (fun hxy => subset_blockedSet _ (hX ((Finset.mem_union.1 hxy).resolve_right hnotY)))
          fun ⟨hv0, hpred⟩ => mem_blockedSet_of_forall_adj hv0 fun p hp =>
            hstep p (Nat.lt_of_succ_le (hvk ▸ (pyramid_adj.1 hp).1.ge)) (hpred p hp)
      have hfromB := hfrom Finset.subset_union_left fun p hlt h1 => ih p.level hlt p rfl (.inl h1)
      have hfromW := hfrom Finset.subset_union_right fun p hlt h2 => ih p.level hlt p rfl (.inr h2)
      rcases hv with h1 | h2
      · exact if hw : v ∈ W
          then hfromW (hW hw) (Finset.disjoint_right.1 hdisj hw) else hfromB h1 hw
      · exact if hb : v ∈ B
          then hfromB (hB hb) (Finset.disjoint_left.1 hdisj hb) else hfromW h2 hb
  exact fun v hv => (Finset.mem_union.1 hv).elim (fun hb => hmain v.level v rfl (.inl (hB hb)))
    (fun hw => hmain v.level v rfl (.inr (hW hw)))

/-! ## Connected components and spreading -/

private def symmAdjIn (S : Finset (PyramidVertex h)) (u v : PyramidVertex h) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ((pyramid h).Adj u v ∨ (pyramid h).Adj v u)

private def compRel (S : Finset (PyramidVertex h)) : PyramidVertex h → PyramidVertex h → Prop :=
  Relation.ReflTransGen (symmAdjIn S)

private theorem compRel_symm {S : Finset (PyramidVertex h)} {u v : PyramidVertex h}
    (huv : compRel S u v) : compRel S v u := by
  induction huv with
  | refl => exact .refl
  | tail _ hstep ih => exact .trans (.single ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩) ih

open Classical in
/-- The connected component of `v` in the undirected induced subgraph of `Π_h` on `S`. -/
noncomputable def compOf (S : Finset (PyramidVertex h)) (v : PyramidVertex h) :
    Finset (PyramidVertex h) :=
  S.filter fun u => compRel S v u

private theorem mem_compOf {S : Finset (PyramidVertex h)} {u v : PyramidVertex h} :
    u ∈ compOf S v ↔ u ∈ S ∧ compRel S v u := by
  classical
  simp [compOf]

/-- Every element of `S` belongs to its own connected component. -/
theorem mem_compOf_self {S : Finset (PyramidVertex h)} {v : PyramidVertex h} (hv : v ∈ S) :
    v ∈ compOf S v :=
  mem_compOf.2 ⟨hv, .refl⟩

private theorem compOf_eq_of_mem {S : Finset (PyramidVertex h)} {u v : PyramidVertex h}
    (huv : u ∈ compOf S v) : compOf S u = compOf S v := by
  have hrel : compRel S v u := (mem_compOf.1 huv).2
  ext w
  simp only [mem_compOf]
  exact ⟨fun ⟨hw, hr⟩ => ⟨hw, .trans hrel hr⟩, fun ⟨hw, hr⟩ => ⟨hw, .trans (compRel_symm hrel) hr⟩⟩

/-- Distinct connected components of `S` are disjoint. -/
theorem compOf_disjoint_of_ne {S : Finset (PyramidVertex h)} {u v : PyramidVertex h}
    (hne : compOf S u ≠ compOf S v) : Disjoint (compOf S u) (compOf S v) :=
  Finset.disjoint_left.2 fun _ hwu hwv =>
    hne ((compOf_eq_of_mem hwu).symm.trans (compOf_eq_of_mem hwv))

/-- All connected components of `S`. -/
noncomputable def compsOf (S : Finset (PyramidVertex h)) : Finset (Finset (PyramidVertex h)) :=
  S.image (compOf S)

/-- Characterization of membership in `compsOf S`. -/
theorem mem_compsOf {S K : Finset (PyramidVertex h)} :
    K ∈ compsOf S ↔ ∃ v ∈ S, compOf S v = K :=
  Finset.mem_image

/-- Cardinality of any subset `A ⊆ S` decomposes as the sum of its intersections with the
connected components of `S`. -/
theorem card_eq_sum_compsOf {S A : Finset (PyramidVertex h)} (hAS : A ⊆ S) :
    A.card = ∑ K ∈ compsOf S, (A ∩ K).card := by
  have hdisj : Set.PairwiseDisjoint (compsOf S : Set (Finset (PyramidVertex h)))
      (fun K => A ∩ K) := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨u, _, rfl⟩ := mem_compsOf.1 hK₁
    obtain ⟨v, _, rfl⟩ := mem_compsOf.1 hK₂
    exact (compOf_disjoint_of_ne hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : (compsOf S).biUnion (fun K => A ∩ K) = A := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, mem_compsOf]
    exact ⟨fun ⟨_, _, hxA, _⟩ => hxA,
      fun hxA => ⟨compOf S x, ⟨x, hAS hxA, rfl⟩, hxA, mem_compOf_self (hAS hxA)⟩⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_biUnion hdisj]

private theorem compOf_level_contiguous {S : Finset (PyramidVertex h)}
    {v u w : PyramidVertex h} (hu : u ∈ compOf S v) (hw : w ∈ compOf S v)
    {r : ℕ} (hr1 : u.level ≤ r) (hr2 : r ≤ w.level) :
    (atLevel (compOf S v) r).Nonempty := by
  have hstep : ∀ {a b : PyramidVertex h}, compRel S a b → a ∈ compOf S v →
      ∀ r, a.level ≤ r → r ≤ b.level → (atLevel (compOf S v) r).Nonempty := by
    intro a b hab ha
    induction hab with
    | refl => exact fun r hr1 hr2 => ⟨a, mem_atLevel.2 ⟨ha, by omega⟩⟩
    | @tail b c hab hbc ih =>
      intro r hr1 hr2
      have hc_in : c ∈ compOf S v :=
        mem_compOf.2 ⟨hbc.2.1, .tail (.trans (mem_compOf.1 ha).2 hab) hbc⟩
      have hdiff : c.level = b.level + 1 ∨ b.level = c.level + 1 := by
        rcases hbc.2.2 with hadj | hadj <;> simp only [pyramid_adj] at hadj <;> omega
      exact if hrc : r = c.level then ⟨c, mem_atLevel.2 ⟨hc_in, hrc.symm⟩⟩ else ih r hr1 (by omega)
  exact hstep (.trans (compRel_symm (mem_compOf.1 hu).2) (mem_compOf.1 hw).2) hu r hr1 hr2

private theorem compOf_blockedSet_supported {X : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} {k : ℕ} {v : PyramidVertex h}
    (hv : v ∈ compOf (blockedSet X) v₀) (hvk : v.level = k + 1) (hvX : v ∉ X) :
    (∃ hv1 : k + v.pos ≤ h, (⟨k, v.pos, hv1⟩ : PyramidVertex h) ∈ compOf (blockedSet X) v₀) ∧
    (∃ hv2 : k + (v.pos + 1) ≤ h,
      (⟨k, v.pos + 1, hv2⟩ : PyramidVertex h) ∈ compOf (blockedSet X) v₀) := by
  obtain ⟨hvB, hrel⟩ := mem_compOf.1 hv
  obtain ⟨l, j, hlj⟩ := v
  dsimp only at hvk
  subst hvk
  rcases (mem_blockedSet_succ hlj).1 hvB with hmem | ⟨h1, h2⟩
  · exact absurd hmem hvX
  · have h1le : k + j ≤ h := by omega
    have h2le : k + (j + 1) ≤ h := by omega
    exact ⟨⟨h1le, mem_compOf.2 ⟨h1, .tail hrel ⟨hvB, h1, .inr (pyramid_adj.2 ⟨rfl, .inl rfl⟩)⟩⟩⟩,
      ⟨h2le, mem_compOf.2 ⟨h2, .tail hrel ⟨hvB, h2, .inr (pyramid_adj.2 ⟨rfl, .inr rfl⟩)⟩⟩⟩⟩

/-- Every vertex in a connected component `K = compOf (blockedSet X) v₀` at level `≥ j` is blocked
by the level-`j` slice of `K` together with the elements of `X ∩ K` strictly above `j`. -/
theorem compOf_blockedSet_ge_subset {X : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} (j : ℕ) {w : PyramidVertex h}
    (hwK : w ∈ compOf (blockedSet X) v₀) (hwj : j ≤ w.level) :
    w ∈ blockedSet (atLevel (compOf (blockedSet X) v₀) j ∪
      gtLevel (X ∩ compOf (blockedSet X) v₀) j) := by
  obtain ⟨l, p, hlp⟩ := w
  dsimp only at hwj
  induction l generalizing p with
  | zero =>
    have hj0 : j = 0 := by omega
    exact subset_blockedSet _ (Finset.mem_union_left _ (mem_atLevel.2 ⟨hwK, hj0.symm⟩))
  | succ l ih =>
    by_cases hjeq : l + 1 = j
    · exact subset_blockedSet _ (Finset.mem_union_left _ (mem_atLevel.2 ⟨hwK, hjeq⟩))
    · by_cases hwX : (⟨l + 1, p, hlp⟩ : PyramidVertex h) ∈ X
      · exact subset_blockedSet _ (Finset.mem_union_right _
          (mem_gtLevel.2 ⟨Finset.mem_inter.2 ⟨hwX, hwK⟩, Nat.lt_of_le_of_ne hwj (Ne.symm hjeq)⟩))
      · obtain ⟨⟨hv1, h1⟩, ⟨hv2, h2⟩⟩ := compOf_blockedSet_supported hwK rfl hwX
        exact (mem_blockedSet_succ hlp).2 (.inr
          ⟨ih p hv1 h1 (by omega), ih (p + 1) hv2 h2 (by omega)⟩)

/-- Every connected component `K` of `blockedSet X` is hidden by `X ∩ K` alone. -/
theorem compOf_blockedSet_subset_blockedSet_inter {X : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} :
    compOf (blockedSet X) v₀ ⊆ blockedSet (X ∩ compOf (blockedSet X) v₀) := fun _ hv =>
  blockedSet_mono (fun _ hu => (Finset.mem_union.1 hu).elim
    (fun h0 => let ⟨huK, hu0⟩ := mem_atLevel.1 h0
      Finset.mem_inter.2 ⟨(mem_blockedSet_zero hu0).1 (mem_compOf.1 huK).1, huK⟩)
    (fun hgt => (mem_gtLevel.1 hgt).1))
    (compOf_blockedSet_ge_subset 0 hv (Nat.zero_le _))

/-- **Connected-component spreading bound.** If `K = compOf (blockedSet X) v₀` is nonempty at
levels `ℓ_K` and `j`, then `|K_{= j}| + (j - ℓ_K) ≤ |(X ∩ K)_{≤ j}|`. -/
theorem compOf_blockedSet_level_spread {X : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} {ℓ_K j : ℕ}
    (hmin_att : (atLevel (compOf (blockedSet X) v₀) ℓ_K).Nonempty)
    (hj : (atLevel (compOf (blockedSet X) v₀) j).Nonempty) :
    (atLevel (compOf (blockedSet X) v₀) j).card + (j - ℓ_K) ≤
      (leLevel (X ∩ compOf (blockedSet X) v₀) j).card := by
  set K := compOf (blockedSet X) v₀
  obtain ⟨w_ℓ, hw_ℓ⟩ := hmin_att
  obtain ⟨w_min, hw_minK, hmin⟩ :=
    Finset.exists_min_image K PyramidVertex.level ⟨w_ℓ, (mem_atLevel.1 hw_ℓ).1⟩
  let m := w_min.level
  obtain ⟨w_j, hw_j⟩ := hj
  have hm_le_ℓ : m ≤ ℓ_K := (mem_atLevel.1 hw_ℓ).2 ▸ hmin w_ℓ (mem_atLevel.1 hw_ℓ).1
  have hmj : m ≤ j := (mem_atLevel.1 hw_j).2 ▸ hmin w_j (mem_atLevel.1 hw_j).1
  have haux : ∀ d : ℕ, m + d ≤ j →
      (atLevel K (m + d)).card + d ≤ (leLevel (X ∩ K) (m + d)).card := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      refine Finset.card_le_card fun u hu =>
        mem_leLevel.2 ⟨Finset.mem_inter.2 ⟨?_, (mem_atLevel.1 hu).1⟩, (mem_atLevel.1 hu).2.le⟩
      by_contra hnotX
      cases hle : u.level with
      | zero => exact hnotX ((mem_blockedSet_zero hle).1 (mem_compOf.1 (mem_atLevel.1 hu).1).1)
      | succ k =>
        obtain ⟨⟨_, hpred⟩, _⟩ := compOf_blockedSet_supported (mem_atLevel.1 hu).1 hle hnotX
        have h1 := hmin _ hpred
        have h2 := (mem_atLevel.1 hu).2
        dsimp only at h1
        omega
    | succ d ih =>
      intro hd
      have hne_prev : (atLevel K (m + d)).Nonempty :=
        compOf_level_contiguous hw_minK (mem_atLevel.1 hw_j).1
          (Nat.le_add_right m d) ((mem_atLevel.1 hw_j).2.symm ▸ Nat.le_of_succ_le hd)
      have hstep := (card_atLevel_succ_le_of_supported (K := K) (X := X) (k := m + d)
        (fun _ hv hvk hvX => compOf_blockedSet_supported hv hvk hvX)).2 hne_prev
      have hih := ih (by omega)
      rw [show m + (d + 1) = (m + d) + 1 by omega, card_leLevel_succ]
      omega
  have hres := haux (j - m) (by omega)
  rw [Nat.add_sub_cancel' hmj] at hres
  omega

/-! ## Klawe's measure, potential, and pyramid bounds -/

/-- **Klawe's measure** `m(U) = max_{v ∈ U} (v.level + 2 · |U_{≥ v.level}|)` (and `0` for `∅`). -/
noncomputable def klaweMeasure (U : Finset (PyramidVertex h)) : ℕ :=
  U.sup fun v => v.level + 2 * (geLevel U v.level).card

/-- Positive-level Klawe measure `m_pos(U)`, maximizing only over `v ∈ U` with `1 ≤ v.level`. -/
noncomputable def klaweMeasurePos (U : Finset (PyramidVertex h)) : ℕ :=
  (U.filter fun v => 1 ≤ v.level).sup fun v => v.level + 2 * (geLevel U v.level).card

/-- **Klawe's potential** `pot(B, W) = min { m(U) | B ⊆ blockedSet (U ∪ W) }`. -/
noncomputable def klawePot (B W : Finset (PyramidVertex h)) : ℕ :=
  sInf {m | ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧ klaweMeasure U = m}

/-- Klawe's measure of the empty set is `0`. -/
@[simp]
theorem klaweMeasure_empty : klaweMeasure (∅ : Finset (PyramidVertex h)) = 0 := by
  simp [klaweMeasure]

private theorem le_klaweMeasure {U : Finset (PyramidVertex h)} {v : PyramidVertex h} (hv : v ∈ U) :
    v.level + 2 * (geLevel U v.level).card ≤ klaweMeasure U :=
  Finset.le_sup (f := fun w => w.level + 2 * (geLevel U w.level).card) hv

/-- Pointwise lower bound for `klaweMeasurePos`. -/
theorem le_klaweMeasurePos {U : Finset (PyramidVertex h)} {v : PyramidVertex h}
    (hv : v ∈ U) (hv1 : 1 ≤ v.level) :
    v.level + 2 * (geLevel U v.level).card ≤ klaweMeasurePos U :=
  Finset.le_sup (s := U.filter fun w => 1 ≤ w.level)
    (f := fun w => w.level + 2 * (geLevel U w.level).card) (Finset.mem_filter.2 ⟨hv, hv1⟩)

/-- Characterization of `klaweMeasure U ≤ m`. -/
theorem klaweMeasure_le_iff {U : Finset (PyramidVertex h)} {m : ℕ} :
    klaweMeasure U ≤ m ↔ ∀ v ∈ U, v.level + 2 * (geLevel U v.level).card ≤ m :=
  Finset.sup_le_iff

/-- Characterization of `klaweMeasurePos U ≤ m`. -/
theorem klaweMeasurePos_le_iff {U : Finset (PyramidVertex h)} {m : ℕ} :
    klaweMeasurePos U ≤ m ↔
      ∀ v ∈ U, 1 ≤ v.level → v.level + 2 * (geLevel U v.level).card ≤ m := by
  simp [klaweMeasurePos, Finset.sup_le_iff]

/-- `klaweMeasurePos U ≤ klaweMeasure U`. -/
theorem klaweMeasurePos_le_klaweMeasure (U : Finset (PyramidVertex h)) :
    klaweMeasurePos U ≤ klaweMeasure U :=
  Finset.sup_mono (Finset.filter_subset _ _)

/-- `2 * U.card ≤ klaweMeasure U`. -/
theorem two_mul_card_le_klaweMeasure (U : Finset (PyramidVertex h)) :
    2 * U.card ≤ klaweMeasure U := by
  by_cases hne : U.Nonempty
  · obtain ⟨v, hvU, hmin⟩ := Finset.exists_min_image U PyramidVertex.level hne
    have hle := le_klaweMeasure hvU
    rw [geLevel_eq_self hmin] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp

/-- `klaweMeasure U` splits as `max (2 * U.card) (klaweMeasurePos U)`. -/
theorem klaweMeasure_eq_max (U : Finset (PyramidVertex h)) :
    klaweMeasure U = max (2 * U.card) (klaweMeasurePos U) := by
  refine le_antisymm ?_
    (max_le (two_mul_card_le_klaweMeasure U) (klaweMeasurePos_le_klaweMeasure U))
  rw [klaweMeasure_le_iff]
  intro v hvU
  by_cases h0 : v.level = 0
  · have := card_geLevel_le U v.level
    exact le_trans (by omega) (le_max_left _ _)
  · exact (le_klaweMeasurePos hvU (by omega)).trans (le_max_right _ _)

/-- `klaweMeasure` is monotone under set inclusion. -/
theorem klaweMeasure_mono {U₁ U₂ : Finset (PyramidVertex h)} (hsub : U₁ ⊆ U₂) :
    klaweMeasure U₁ ≤ klaweMeasure U₂ := by
  rw [klaweMeasure_le_iff]
  intro v hv
  have hle := le_klaweMeasure (hsub hv)
  have hcard := Finset.card_le_card (geLevel_mono hsub v.level)
  omega

/-- `klaweMeasurePos` is monotone under set inclusion. -/
theorem klaweMeasurePos_mono {U₁ U₂ : Finset (PyramidVertex h)} (hsub : U₁ ⊆ U₂) :
    klaweMeasurePos U₁ ≤ klaweMeasurePos U₂ := by
  rw [klaweMeasurePos_le_iff]
  intro v hv hv1
  have hle := le_klaweMeasurePos (hsub hv) hv1
  have hcard := Finset.card_le_card (geLevel_mono hsub v.level)
  omega

/-- Inserting a source vertex (`v.level = 0`) leaves `klaweMeasurePos` unchanged. -/
theorem klaweMeasurePos_insert_zero (U : Finset (PyramidVertex h))
    {v : PyramidVertex h} (hv : v.level = 0) :
    klaweMeasurePos (insert v U) = klaweMeasurePos U := by
  refine le_antisymm ?_ (klaweMeasurePos_mono (Finset.subset_insert v U))
  rw [klaweMeasurePos_le_iff]
  intro u hu hu1
  have huU : u ∈ U := (Finset.mem_insert.1 hu).resolve_left (by grind)
  have hge : geLevel (insert v U) u.level = geLevel U u.level := by
    ext w
    grind
  rw [hge]
  exact le_klaweMeasurePos huU hu1

private theorem exists_mem_geLevel_eq {U : Finset (PyramidVertex h)} {j : ℕ}
    (hne : (geLevel U j).Nonempty) :
    ∃ w ∈ U, j ≤ w.level ∧ geLevel U w.level = geLevel U j := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (geLevel U j) PyramidVertex.level hne
  obtain ⟨hwU, hjw⟩ := mem_geLevel.1 hw
  refine ⟨w, hwU, hjw, Finset.ext fun u => ?_⟩
  simp only [mem_geLevel]
  exact ⟨fun ⟨hu, hl⟩ => ⟨hu, hjw.trans hl⟩,
    fun ⟨hu, hl⟩ => ⟨hu, hmin u (mem_geLevel.2 ⟨hu, hl⟩)⟩⟩

private theorem le_klaweMeasure_of_geLevel_nonempty {U : Finset (PyramidVertex h)} {j : ℕ}
    (hne : (geLevel U j).Nonempty) :
    j + 2 * (geLevel U j).card ≤ klaweMeasure U := by
  obtain ⟨w, hwU, hjw, hge⟩ := exists_mem_geLevel_eq hne
  have hle := le_klaweMeasure hwU
  rw [hge] at hle
  omega

private theorem le_klaweMeasurePos_of_geLevel_nonempty {U : Finset (PyramidVertex h)}
    {j : ℕ} (hj : 1 ≤ j) (hne : (geLevel U j).Nonempty) :
    j + 2 * (geLevel U j).card ≤ klaweMeasurePos U := by
  obtain ⟨w, hwU, hjw, hge⟩ := exists_mem_geLevel_eq hne
  have hle := le_klaweMeasurePos hwU (hj.trans hjw)
  rw [hge] at hle
  omega

/-- Characterization of `klawePot B W ≤ m`. -/
theorem klawePot_le_iff {B W : Finset (PyramidVertex h)} {m : ℕ} :
    klawePot B W ≤ m ↔
      ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧ klaweMeasure U ≤ m := by
  have hne : {k | ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧
      klaweMeasure U = k}.Nonempty :=
    ⟨klaweMeasure B, B, (subset_blockedSet B).trans (blockedSet_mono Finset.subset_union_left), rfl⟩
  refine ⟨fun hle => ?_, fun ⟨U, hU, hUm⟩ =>
    (Nat.sInf_le (s := {k | ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧
      klaweMeasure U = k}) ⟨U, hU, rfl⟩).trans hUm⟩
  obtain ⟨U, hU, hUm⟩ := Nat.sInf_mem hne
  exact ⟨U, hU, hUm.trans_le hle⟩

private theorem blockedSet_exists_level_sum {X : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ blockedSet X) :
    ∃ j ≤ v.level, (geLevel X j).Nonempty ∧ v.level + 1 ≤ j + (geLevel X j).card := by
  let K := compOf (blockedSet X) v
  have hvK : v ∈ K := mem_compOf_self hv
  obtain ⟨w_min, hw_minK, hmin⟩ := Finset.exists_min_image K PyramidVertex.level ⟨v, hvK⟩
  have hspread : (atLevel K v.level).card + (v.level - w_min.level) ≤
      (leLevel (X ∩ K) v.level).card :=
    compOf_blockedSet_level_spread ⟨w_min, mem_atLevel.2 ⟨hw_minK, rfl⟩⟩
      ⟨v, mem_atLevel.2 ⟨hvK, rfl⟩⟩
  have hv_at : 1 ≤ (atLevel K v.level).card := Finset.card_pos.2 ⟨v, mem_atLevel.2 ⟨hvK, rfl⟩⟩
  have hcard_le : (leLevel (X ∩ K) v.level).card ≤ (geLevel X w_min.level).card :=
    Finset.card_le_card fun u hu =>
      mem_geLevel.2 ⟨(Finset.mem_inter.1 (mem_leLevel.1 hu).1).1,
        hmin u (Finset.mem_inter.1 (mem_leLevel.1 hu).1).2⟩
  have hℓ_le : w_min.level ≤ v.level := hmin v hvK
  exact ⟨w_min.level, hℓ_le, Finset.card_pos.1 (by omega), by omega⟩

/-- **Persistent pyramid lower bound on Klawe's measure:** if `U` blocks `v`, then
`v.level + 2 ≤ klaweMeasure U`. -/
theorem level_add_two_le_klaweMeasure {U : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ blockedSet U) : v.level + 2 ≤ klaweMeasure U := by
  obtain ⟨j, _, hne, hsum⟩ := blockedSet_exists_level_sum hv
  have hpos : 1 ≤ (geLevel U j).card := Finset.card_pos.2 hne
  have hle := le_klaweMeasure_of_geLevel_nonempty hne
  omega

/-- **Visiting dual lower bound on Klawe's measure:** if `U₁ ∪ U₂` blocks `v`, then
`v.level + 1 ≤ max (klaweMeasure U₁) (klaweMeasure U₂)`. -/
theorem level_add_one_le_max_klaweMeasure {U₁ U₂ : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ blockedSet (U₁ ∪ U₂)) :
    v.level + 1 ≤ max (klaweMeasure U₁) (klaweMeasure U₂) := by
  obtain ⟨j, _, hne, hsum⟩ := blockedSet_exists_level_sum hv
  have hcard_le : (geLevel (U₁ ∪ U₂) j).card ≤ (geLevel U₁ j).card + (geLevel U₂ j).card := by
    rw [geLevel_union]
    exact Finset.card_union_le _ _
  have hpos : 0 < (geLevel (U₁ ∪ U₂) j).card := Finset.card_pos.2 hne
  by_cases h12 : (geLevel U₂ j).card ≤ (geLevel U₁ j).card
  · have hle1 := le_klaweMeasure_of_geLevel_nonempty (U := U₁) (j := j)
      (Finset.card_pos.1 (by omega))
    exact le_trans (by omega) (le_max_left _ _)
  · have hle2 := le_klaweMeasure_of_geLevel_nonempty (U := U₂) (j := j)
      (Finset.card_pos.1 (by omega))
    exact le_trans (by omega) (le_max_right _ _)

/-- **Unified component-swap bound on Klawe's measure.** Replacing a slice `U_K ⊆ U` (with all
elements at level `≥ ℓ_K`) by a set `Y_K` with `|Y_K| + slack ≤ |U_K|` and
`klaweMeasure Y_K ≤ ℓ_K + 2 * |U_K| - slack` stays below any bound `M` dominating
`klaweMeasurePos U` and `2 * |U| - slack`. -/
theorem klaweMeasure_replace_comp_le {U U_K Y_K : Finset (PyramidVertex h)}
    {ℓ_K slack M : ℕ} (hUK_sub : U_K ⊆ U) (hY_le : Y_K.card + slack ≤ U_K.card)
    (hU_K_ge : ∀ x ∈ U_K, ℓ_K ≤ x.level)
    (hY_Km : klaweMeasure Y_K ≤ ℓ_K + 2 * U_K.card - slack)
    (hposM : klaweMeasurePos U ≤ M) (hcardM : 2 * U.card ≤ M + slack) :
    klaweMeasure (Y_K ∪ (U \ U_K)) ≤ M := by
  by_cases hUK0 : U_K = ∅
  · subst hUK0
    simp only [Finset.card_empty] at hY_le
    have hY0 : Y_K = ∅ := Finset.card_eq_zero.1 (by omega)
    simp only [hY0, Finset.empty_union, Finset.sdiff_empty, klaweMeasure_eq_max]
    exact max_le (by omega) hposM
  · have hUpos : 1 ≤ U_K.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hUK0)
    set U_rest := U \ U_K
    set U' := Y_K ∪ U_rest
    have hUcard : U.card = U_K.card + U_rest.card := by finset_card [U, U_K]
    have hgeU_split {m : ℕ} (hm : m ≤ ℓ_K) :
        (geLevel U m).card = U_K.card + (geLevel U_rest m).card ∧ (geLevel U m).Nonempty := by
      have h1 : geLevel U m = U_K ∪ geLevel U_rest m := by
        rw [← Finset.union_sdiff_of_subset hUK_sub, geLevel_union,
          geLevel_eq_self fun x hx => hm.trans (hU_K_ge x hx)]
      obtain ⟨u, hu⟩ := Finset.card_pos.1 hUpos
      exact ⟨by rw [h1, Finset.card_union_of_disjoint
          (Finset.disjoint_sdiff.mono_right (geLevel_subset U_rest m))],
        ⟨u, mem_geLevel.2 ⟨hUK_sub hu, hm.trans (hU_K_ge u hu)⟩⟩⟩
    obtain ⟨hgeU_ell, hgeU_ell_ne⟩ := hgeU_split le_rfl
    have hgeU_bound {m : ℕ} (hne : (geLevel U m).Nonempty) :
        m + 2 * (geLevel U m).card ≤ M + slack := by
      by_cases hm0 : m = 0
      · have := card_geLevel_le U m
        omega
      · have := le_klaweMeasurePos_of_geLevel_nonempty (by omega) hne
        omega
    rw [klaweMeasure_le_iff]
    intro v hvU'
    have hgeU'_le : (geLevel U' v.level).card ≤
        (geLevel Y_K v.level).card + (geLevel U_rest v.level).card := by
      rw [geLevel_union]
      exact Finset.card_union_le _ _
    by_cases hvl : v.level ≤ ℓ_K
    · have := card_geLevel_le Y_K v.level
      obtain ⟨hgeU, hgeU_ne⟩ := hgeU_split hvl
      have := hgeU_bound hgeU_ne
      omega
    · by_cases hYge : (geLevel Y_K v.level).Nonempty
      · have hY_bound := (le_klaweMeasure_of_geLevel_nonempty hYge).trans hY_Km
        have hrest_le : (geLevel U_rest v.level).card ≤ (geLevel U_rest ℓ_K).card :=
          Finset.card_le_card fun _ _ => by grind
        have := hgeU_bound hgeU_ell_ne
        omega
      · have hY0 : (geLevel Y_K v.level).card = 0 :=
          Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hYge)
        have hvU : v ∈ U := (Finset.mem_union.1 hvU').elim
          (fun hvY => absurd ⟨v, mem_geLevel.2 ⟨hvY, le_rfl⟩⟩ hYge)
          (fun hvR => (Finset.mem_sdiff.1 hvR).1)
        have hrest_card : (geLevel U_rest v.level).card ≤ (geLevel U v.level).card :=
          Finset.card_le_card (geLevel_mono Finset.sdiff_subset v.level)
        have hv_pos := le_klaweMeasurePos hvU (by omega)
        omega

end Cslib.Pebbling.BlackWhitePyramid
