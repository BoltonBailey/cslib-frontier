/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Replicating a matrix to force local witnesses

A rectangle cover can be presented by the lists of witnesses at each row and column.
An entry is covered precisely when the two lists intersect. This file gives a construction
with a small unrestricted cover, but where every cover of bounded local load must allocate
one distinct witness to each word in each layer.

## Main definitions

* `Guard`: a directed graph on the layer indices whose edges have a cover of load `n`,
  and whose density and rectangle bounds make that load unavoidable.
* `Layer`: two ways of covering a block together with a connectivity requirement on the
  entries left after the labels have been used.
* `edge`: a copy of that block on each diagonal layer, joining equal labels along
  the directed edges via extra rows and columns called anchors.

## Main results

* `exists_local_cover`, `exists_small_cover`: the two competing covers.
* `card_le_of_local_cover`: every cover with local budget `n + 1` must attain that budget
  and use at least as many witnesses as layer-word pairs.

The key is to count incidences that cannot be reused inside a layer. Each anchor must
spend `n` of its `n+1` slots on cross-layer edges. Its one remaining witness is forced
on all the corresponding rows and columns, leaving just one spare slot at every main
input. Along a connected set of remaining entries these spare witnesses must coincide.
This is an original construction.
-/

public section

namespace Cslib.Communication.Nondeterministic
namespace LocalCover
open Finset

open Classical in
/-- A directed relation between layers whose off-diagonal edges saturate the load
of each anchor up to one spare incidence. -/
structure Guard (L : Type) [Fintype L] (n : ℕ) where
  /-- Directed cross-layer relation between anchor copies. -/
  edge : L → L → Prop
  /-- No two-step directed path closes a 2-cycle or shortcuts along a single edge. -/
  separated : ∀ i j k, edge i j → edge j k → i ≠ k ∧ ¬edge i k
  /-- Every biclique of cross-layer edges has size bounded by the sum of its sides. -/
  sparse : ∀ (s t : Finset L), (∀ i ∈ s, ∀ j ∈ t, edge i j) →
    s.card * t.card ≤ s.card + t.card
  /-- Total number of directed cross-layer edges equals `2 * n * |L|`. -/
  mass : ∑ i, (univ.filter fun j => edge i j).card = 2 * n * Fintype.card L
  /-- Witness type for the local cover of cross-layer edges. -/
  W : Type
  [fw : Fintype W]
  /-- Outgoing cross-layer witness set assigned to each layer. -/
  left : L → Finset W
  /-- Incoming cross-layer witness set assigned to each layer. -/
  right : L → Finset W
  /-- Each layer carries exactly `n` outgoing cross-layer witnesses. -/
  left_card : ∀ i, (left i).card = n
  /-- Each layer carries exactly `n` incoming cross-layer witnesses. -/
  right_card : ∀ i, (right i).card = n
  /-- The local witness sets cover exactly the directed relation `edge`. -/
  realizes : ∀ i j, edge i j ↔ ∃ w, w ∈ left i ∧ w ∈ right j
attribute [instance] Guard.fw

/-- Each layer has labels at main rows and columns and distinguished words. -/
structure Layer (n : ℕ) where
  /-- Anchor label alphabet used to force `n` witnesses at each main input. -/
  A : Type
  /-- Main row and column index type within a single layer. -/
  X : Type
  /-- Distinguished word type; local covers allocate a distinct witness per layer and word. -/
  S : Type
  /-- Witness alphabet for the small unrestricted cover of the remaining main edges. -/
  T : Type
  [fa : Fintype A]
  [fx : Fintype X]
  [fs : Fintype S]
  [ft : Fintype T]
  /-- Anchor labels incident to each main row. -/
  left : X → Finset A
  /-- Anchor labels incident to each main column. -/
  right : X → Finset A
  /-- Word associated with each main input. -/
  word : X → S
  /-- Each main row carries exactly `n` anchor labels. -/
  left_card : ∀ x, (left x).card = n
  /-- Each main column carries exactly `n` anchor labels. -/
  right_card : ∀ x, (right x).card = n
  /-- Unrestricted-cover witnesses assigned to each main row. -/
  row : X → Finset T
  /-- Unrestricted-cover witnesses assigned to each main column. -/
  col : X → Finset T
  /-- The `row`/`col` witnesses and anchor labels cover the same main edges as `word` and labels. -/
  cheap : ∀ x y, (word x = word y ∨ (∃ a, a ∈ left x ∧ a ∈ right y)) ↔
    ((∃ t, t ∈ row x ∧ t ∈ col y) ∨ (∃ a, a ∈ left x ∧ a ∈ right y))
  /-- Any function constant across unlabelled same-word pairs factors through `word`. -/
  path : ∀ {W : Type} (u : X → W),
    (∀ x y, word x = word y → (¬∃ a, a ∈ left x ∧ a ∈ right y) → u x = u y) →
    ∃ f : S → W, ∀ x, u x = f (word x)
  /-- Distinct words admit a pair of inputs sharing no anchor label. -/
  missing : ∀ s t, s ≠ t → ∃ x y, word x = s ∧ word y = t ∧
    ¬∃ a, a ∈ left x ∧ a ∈ right y
  /-- No main input shares an anchor label between its own row and column lists. -/
  diagonal : ∀ x, ¬∃ a, a ∈ left x ∧ a ∈ right x
attribute [instance] Layer.fa Layer.fx Layer.fs Layer.ft

variable {n : ℕ} {L : Type} [Fintype L] (G : Guard L n) (D : Layer n)

/-- Connections in the replicated layer construction. -/
@[expose] def edge : (L × (D.A ⊕ D.X)) → (L × (D.A ⊕ D.X)) → Prop
  | (i, .inl a), (j, .inl b) => a = b ∧ (i = j ∨ G.edge i j)
  | (i, .inl a), (j, .inr y) => i = j ∧ a ∈ D.right y
  | (i, .inr x), (j, .inl a) => i = j ∧ a ∈ D.left x
  | (i, .inr x), (j, .inr y) => i = j ∧ (D.word x = D.word y ∨
      ∃ a, a ∈ D.left x ∧ a ∈ D.right y)

/-! ### Covers of the replicated layer

A witness either names a label within a layer, covers a remaining main edge there,
or connects two copies of the same anchor. The last two kinds can be chosen independently.
-/

private def side {I A X T B : Type} (base : X → Finset A) (extra : X → Finset T)
    (cross : I → Finset B) : (I × (A ⊕ X)) → Finset ((I × A) ⊕ (I × T) ⊕ (A × B))
  | (i, .inl a) => disjSum {(i, a)} (disjSum ∅ ({a} ×ˢ cross i))
  | (i, .inr x) => disjSum ({i} ×ˢ base x) (disjSum ({i} ×ˢ extra x) ∅)

private theorem side_spec {T B : Type} (row col : D.X → Finset T) (p q : L → Finset B)
    (hmain : ∀ x y, (D.word x = D.word y ∨ (∃ a, a ∈ D.left x ∧ a ∈ D.right y)) ↔
      ((∃ t, t ∈ row x ∧ t ∈ col y) ∨ (∃ a, a ∈ D.left x ∧ a ∈ D.right y)))
    (hcross : ∀ i j, G.edge i j ↔ ∃ b, b ∈ p i ∧ b ∈ q j)
    (i j : L × (D.A ⊕ D.X)) :
    edge G D i j ↔ ∃ w, w ∈ side D.left row p i ∧ w ∈ side D.right col q j := by
  rcases i with ⟨i, a | x⟩ <;> rcases j with ⟨j, b | y⟩ <;>
    simp [edge, side, Sum.exists, hmain, hcross] <;> grind

private theorem side_card {I A X T B : Type} (base : X → Finset A) (extra : X → T)
    (cross : I → Finset B) (hbase : ∀ x, (base x).card = n)
    (hcross : ∀ i, (cross i).card = n) (i : I × (A ⊕ X)) :
    (side base (fun x => {extra x}) cross i).card ≤ n + 1 := by
  rcases i with ⟨i, a | x⟩ <;> simp [side, hbase, hcross, Nat.add_comm]

/-- One extra witness per word and the guard's local witnesses give load at most `n+1`. -/
theorem exists_local_cover :
    ∃ (W : Type) (_ : Fintype W) (U V : (L × (D.A ⊕ D.X)) → Finset W),
      (∀ i, (U i).card ≤ n + 1) ∧ (∀ j, (V j).card ≤ n + 1) ∧
      (∀ i j, edge G D i j ↔ ∃ w, w ∈ U i ∧ w ∈ V j) := by
  refine ⟨(L × D.A) ⊕ (L × D.S) ⊕ (D.A × G.W), inferInstance,
    side D.left (fun x => {D.word x}) G.left, side D.right (fun x => {D.word x}) G.right,
    side_card _ _ _ D.left_card G.left_card, side_card _ _ _ D.right_card G.right_card,
    side_spec G D _ _ _ _ ?_ G.realizes⟩
  intro x y
  simp

/-- The layer's small cover and a star for each anchor row bound the total size. -/
theorem exists_small_cover :
    ∃ (W : Type) (_ : Fintype W) (U V : (L × (D.A ⊕ D.X)) → Finset W),
      Fintype.card W = Fintype.card L * (2 * Fintype.card D.A + Fintype.card D.T) ∧
      (∀ i j, edge G D i j ↔ ∃ w, w ∈ U i ∧ w ∈ V j) := by
  classical
  let p (i : L) := ({i} : Finset L)
  let q (j : L) := univ.filter fun i => G.edge i j
  refine ⟨(L × D.A) ⊕ (L × D.T) ⊕ (D.A × L), inferInstance, side D.left D.row p,
    side D.right D.col q, ?_, side_spec G D _ _ _ _ D.cheap ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Nat.two_mul, Nat.mul_add,
      Nat.mul_comm (Fintype.card D.A)]
    ac_rfl
  · intro i j
    simp [p, q]

end LocalCover
end Cslib.Communication.Nondeterministic

namespace Cslib.Communication.Nondeterministic.LocalCover
open Finset

variable {n : ℕ} {L : Type} [Fintype L] (G : Guard L n)

/-! ### Counting incidences unavailable for use inside a layer -/

-- A rectangle touching a common layer k on both sides has only one layer
-- on at least one side. Otherwise we would have a forbidden two-step path.
private theorem Guard.singleton_side {u v : Finset L} {k : L} (hku : k ∈ u) (hkv : k ∈ v)
    (h : ∀ i ∈ u, ∀ j ∈ v, i = j ∨ G.edge i j) :
    u = {k} ∨ v = {k} := by
  by_cases hu : ∀ i ∈ u, i = k
  · exact .inl (Subset.antisymm (fun i hi => mem_singleton.mpr (hu i hi))
      (singleton_subset_iff.mpr hku))
  push Not at hu
  obtain ⟨i, hi, hik⟩ := hu
  right
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hkv)
  intro j hj
  apply mem_singleton.mpr
  by_contra hjk
  obtain ⟨hne, he⟩ := G.separated i k j ((h i hi k hkv).resolve_left hik)
    ((h k hku j hj).resolve_left (Ne.symm hjk))
  exact he ((h i hi j hj).resolve_left hne)

-- Here u,v record all layers incident to the rectangle and s,t only its
-- incidences at the chosen anchor. On a star, each guard edge has a distinct
-- leaf. Otherwise disjoint layer supports let us use the sparsity assumption.
private theorem Guard.guard_charge [DecidableEq L] [DecidableRel G.edge]
    {s t u v : Finset L} (hs : s ⊆ u) (ht : t ⊆ v)
    (h : ∀ i ∈ u, ∀ j ∈ v, i = j ∨ G.edge i j) :
    ((s ×ˢ t).filter fun p => G.edge p.1 p.2).card ≤ (s \ v).card + (t \ u).card := by
  by_cases hd : Disjoint u v
  · rw [sdiff_eq_self_of_disjoint (hd.mono_left hs),
      sdiff_eq_self_of_disjoint (hd.symm.mono_left ht)]
    exact (card_filter_le _ _).trans <| (card_product s t).symm ▸ G.sparse _ _ fun i hi j hj =>
      (h i (hs hi) j (ht hj)).resolve_left fun hij => disjoint_left.mp hd (hs hi) (hij.symm ▸ ht hj)
  obtain ⟨k, hku, hkv⟩ := not_disjoint_iff.mp hd
  have noLoop : ∀ i j, G.edge i j → i ≠ j :=
    fun _ _ he hij => (G.separated _ _ _ (hij ▸ he) (hij ▸ he)).1 rfl
  rcases G.singleton_side hku hkv h with rfl | rfl
  · refine (card_le_card (t := {k} ×ˢ (t \ {k})) ?_).trans (by simp)
    simp only [subset_iff, mem_filter, mem_product, mem_sdiff, mem_singleton] at hs ⊢
    grind
  · refine (card_le_card (t := (s \ {k}) ×ˢ {k}) ?_).trans (by simp)
    simp only [subset_iff, mem_filter, mem_product, mem_sdiff, mem_singleton] at ht ⊢
    grind

variable {W : Type}

private def supportAt [DecidableEq W] (U : L → Finset W) (w : W) : Finset L :=
  univ.filter fun i => w ∈ U i

private theorem mem_supportAt [DecidableEq W] {U : L → Finset W} {i : L} {w : W} :
    i ∈ supportAt U w ↔ w ∈ U i := by
  simp [supportAt]

private theorem sum_supportAt_sdiff [DecidableEq L] [DecidableEq W] [Fintype W]
    (U B : L → Finset W) :
    (∑ w, (supportAt U w \ supportAt B w).card) = ∑ i, (U i \ B i).card := by
  have aux {α : Type} [Fintype α] [DecidableEq α] (t : Finset α) :
      t.card = ∑ x, if x ∈ t then 1 else 0 := by
    rw [← card_filter]
    simp
  simp_rw [aux, mem_sdiff, mem_supportAt]
  exact sum_comm

-- Every guard edge is covered at this anchor. Sum the preceding charge
-- over witnesses, then transpose the incidence count back to layers.
private theorem Guard.guard_mass_le [Finite W] [DecidableEq W] (U V A B : L → Finset W)
    (ha : ∀ i, U i ⊆ A i) (hb : ∀ i, V i ⊆ B i)
    (hcover : ∀ i j, G.edge i j → ∃ w, w ∈ U i ∧ w ∈ V j)
    (hsound : ∀ i j w, w ∈ A i → w ∈ B j → i = j ∨ G.edge i j) :
    2 * n * Fintype.card L ≤ ∑ i, ((U i \ B i).card + (V i \ A i).card) := by
  classical
  let := Fintype.ofFinite W
  let edges (s t : Finset L) := (s ×ˢ t).filter fun p => G.edge p.1 p.2
  have hcard : (edges univ univ).card = 2 * n * Fintype.card L := by
    simp only [edges, ← G.mass, card_filter, sum_product]
  rw [← hcard, sum_add_distrib, ← sum_supportAt_sdiff U B,
    ← sum_supportAt_sdiff V A, ← sum_add_distrib]
  refine card_le_sum_of_forall_exists (fun w => edges (supportAt U w) (supportAt V w)) ?_
    fun w _ => G.guard_charge
      (fun i hi => mem_supportAt.mpr (ha i (mem_supportAt.mp hi)))
      (fun j hj => mem_supportAt.mpr (hb j (mem_supportAt.mp hj)))
      fun i hi j hj => hsound i j w (mem_supportAt.mp hi) (mem_supportAt.mp hj)
  rintro ⟨i, j⟩ hij
  obtain ⟨w, hu, hv⟩ := hcover i j (mem_filter.mp hij).2
  exact ⟨w, mem_univ _, mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_supportAt.mpr hu, mem_supportAt.mpr hv⟩, (mem_filter.mp hij).2⟩⟩

-- Exactly one witness per anchor remains for edges inside the layer.
private theorem Guard.saturation [Finite W] [DecidableEq W] (U V A B : L → Finset W)
    (hu : ∀ i, (U i).card ≤ n + 1) (hv : ∀ i, (V i).card ≤ n + 1)
    (ha : ∀ i, U i ⊆ A i) (hb : ∀ i, V i ⊆ B i)
    (hcover : ∀ i j, i = j ∨ G.edge i j → ∃ w, w ∈ U i ∧ w ∈ V j)
    (hsound : ∀ i j w, w ∈ A i → w ∈ B j → i = j ∨ G.edge i j) (i : L) :
    (U i ∩ B i).card ≤ 1 ∧ (V i ∩ A i).card ≤ 1 := by
  let residual (j : L) := (U j \ B j).card + (V j \ A j).card
  have bound (j : L) : residual j ≤ 2 * n ∧ (residual j = 2 * n →
      (U j ∩ B j).card ≤ 1 ∧ (V j ∩ A j).card ≤ 1) := by
    obtain ⟨w, hw, hw'⟩ := hcover j j (.inl rfl)
    have h₁ : w ∈ U j ∩ B j := mem_inter.mpr ⟨hw, hb _ hw'⟩
    have h₂ : w ∈ V j ∩ A j := mem_inter.mpr ⟨hw', ha _ hw⟩
    dsimp only [residual]
    finset_card [hu j, hv j, h₁, h₂]
  have hge := G.guard_mass_le U V A B ha hb (fun j k he => hcover j k (.inr he)) hsound
  have hle (j : L) (_ : j ∈ univ) := (bound j).1
  exact (bound i).2 ((sum_eq_sum_iff_of_le hle).mp
    (le_antisymm (sum_le_sum hle) (by simpa [residual, Nat.mul_comm] using hge)) i (mem_univ i))

variable (D : Layer n)

/-- In every cover of load at most `n + 1`, all intra-layer incidences of a given pair
of anchors belong together in one rectangle. -/
private theorem anchor_forcing [Finite W] (U V : (L × (D.A ⊕ D.X)) → Finset W)
    (hu : ∀ i, (U i).card ≤ n + 1) (hv : ∀ j, (V j).card ≤ n + 1)
    (hc : ∀ i j, edge G D i j ↔ ∃ w, w ∈ U i ∧ w ∈ V j) (a : D.A) (i : L) :
    ∃ w, w ∈ U (i, .inl a) ∧ w ∈ V (i, .inl a) ∧
      (∀ x, a ∈ D.left x → w ∈ U (i, .inr x)) ∧
      (∀ y, a ∈ D.right y → w ∈ V (i, .inr y)) := by
  classical
  let allW (P : (L × (D.A ⊕ D.X)) → Finset W) (j : L) := univ.biUnion fun x => P (j, x)
  have sub (P : (L × (D.A ⊕ D.X)) → Finset W) (j : L) (x : D.A ⊕ D.X) : P (j, x) ⊆ allW P j :=
    subset_biUnion_of_mem (fun y => P (j, y)) (mem_univ x)
  have sound (j k : L) (w : W) (hj : w ∈ allW U j) (hk : w ∈ allW V k) : j = k ∨ G.edge j k := by
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hj
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hk
    have h := (hc (j, x) (k, y)).mpr ⟨w, hx, hy⟩
    cases x <;> cases y <;> simp only [edge] at h <;> tauto
  have cv (j k : L) (h : j = k ∨ G.edge j k) :=
    (hc (j, .inl a) (k, .inl a)).mp (by simpa [edge] using h)
  obtain ⟨hp, hq⟩ := G.saturation (fun j => U (j, .inl a)) (fun k => V (k, .inl a))
    (allW U) (allW V) (fun _ => hu _) (fun _ => hv _) (fun j => sub U j _)
    (fun k => sub V k _) cv sound i
  obtain ⟨w, hw, hw'⟩ := cv i i (.inl rfl)
  refine ⟨w, hw, hw', fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨v, h, h'⟩ := (hc (i, .inr x) (i, .inl a)).mp (by simpa [edge] using hx)
    exact card_le_one_iff.mp hq (mem_inter.mpr ⟨h', sub U i _ h⟩)
      (mem_inter.mpr ⟨hw', sub U i _ hw⟩) ▸ h
  · obtain ⟨v, h, h'⟩ := (hc (i, .inl a) (i, .inr y)).mp (by simpa [edge] using hy)
    exact card_le_one_iff.mp hp (mem_inter.mpr ⟨h, sub V i _ h'⟩)
      (mem_inter.mpr ⟨hw, sub V i _ hw'⟩) ▸ h'

-- The anchor images occupy n places. Any witness outside them therefore
-- saturates the load and is the unique such witness at this input.
private theorem residual_unique {α : Type} {s : Finset α} {t : Finset W} {a : α → W}
    {w : W} (hs : s.card = n) (ht : t.card ≤ n + 1) (ha : Function.Injective a)
    (ha' : ∀ b ∈ s, a b ∈ t) (hw : w ∈ t) (hsep : ∀ b, w ≠ a b) :
    t.card = n + 1 ∧ ∀ v ∈ t, (∀ b, v ≠ a b) → v = w := by
  classical
  have hn : w ∉ s.image a := by
    intro h
    obtain ⟨b, _, hb⟩ := mem_image.mp h
    exact hsep b hb.symm
  have hcard : (insert w (s.image a)).card = n + 1 := by
    rw [card_insert_of_notMem hn, card_image_of_injective _ ha, hs]
  have heq : insert w (s.image a) = t := eq_of_subset_of_card_le
    (insert_subset hw (image_subset_iff.mpr ha')) (ht.trans_eq hcard.symm)
  refine ⟨heq ▸ hcard, ?_⟩
  intro v hv hv'
  rcases mem_insert.mp (heq.symm ▸ hv : v ∈ insert w (s.image a)) with h | h
  · exact h
  · obtain ⟨b, _, hb⟩ := mem_image.mp h
    exact (hv' b hb.symm).elim

-- A witness covering a main edge without a common label cannot be
-- any of the anchor witnesses. Use this fact on each diagonal edge first.
private theorem word_witness [Finite W] (U V : (L × (D.A ⊕ D.X)) → Finset W)
    (hu : ∀ i, (U i).card ≤ n + 1) (hv : ∀ j, (V j).card ≤ n + 1)
    (hc : ∀ i j, edge G D i j ↔ ∃ w, w ∈ U i ∧ w ∈ V j) (i : L) :
    (∀ x, (U (i, .inr x)).card = n + 1) ∧
    ∃ f : D.S → W, ∀ x, f (D.word x) ∈ U (i, .inr x) ∧ f (D.word x) ∈ V (i, .inr x) := by
  choose a au av al ar using fun b => anchor_forcing G D U V hu hv hc b i
  have hInjective : Function.Injective a := fun b c hbc =>
    ((hc (i, .inl b) (i, .inl c)).mpr ⟨a b, au b, hbc.symm ▸ av c⟩).1
  have extra (x y : D.X) (h : D.word x = D.word y) (hxy : ¬∃ b, b ∈ D.left x ∧ b ∈ D.right y) :
      ∃ v, v ∈ U (i, .inr x) ∧ v ∈ V (i, .inr y) ∧ ∀ b, v ≠ a b := by
    obtain ⟨w, hw, hw'⟩ := (hc (i, .inr x) (i, .inr y)).mp (by simp [edge, h])
    refine ⟨w, hw, hw', ?_⟩
    rintro b rfl
    exact hxy ⟨b, by simpa [edge] using (hc (i, .inr x) (i, .inl b)).mpr ⟨a b, hw, av b⟩,
      by simpa [edge] using (hc (i, .inl b) (i, .inr y)).mpr ⟨a b, au b, hw'⟩⟩
  choose t tu tv tsep using fun x => extra x x rfl (D.diagonal x)
  have hU (x : D.X) := residual_unique (D.left_card x) (hu _) hInjective (al · x) (tu x) (tsep x)
  have hV (y : D.X) := residual_unique (D.right_card y) (hv _) hInjective (ar · y) (tv y) (tsep y)
  obtain ⟨f, hf⟩ := D.path t fun x y h hxy => by
    obtain ⟨w, hw, hw', hsep⟩ := extra x y h hxy
    exact ((hU x).2 w hw hsep).symm.trans ((hV y).2 w hw' hsep)
  exact ⟨fun x => (hU x).1, f, fun x => hf x ▸ ⟨tu x, tv x⟩⟩

/-- Every cover of the replicated construction with local load at most `n + 1`
needs a distinct witness per layer and word, and attains that load on a row. -/
theorem card_le_of_local_cover [Fintype W] [Nonempty L] [Nonempty D.X]
    (U V : (L × (D.A ⊕ D.X)) → Finset W)
    (hu : ∀ i, (U i).card ≤ n + 1) (hv : ∀ j, (V j).card ≤ n + 1)
    (hc : ∀ i j, edge G D i j ↔ ∃ w, w ∈ U i ∧ w ∈ V j) :
    Fintype.card L * Fintype.card D.S ≤ Fintype.card W ∧ ∃ i, (U i).card = n + 1 := by
  have h := word_witness G D U V hu hv hc
  obtain ⟨x₀⟩ := ‹Nonempty D.X›
  refine ⟨?_, _, (h (Classical.arbitrary L)).1 x₀⟩
  choose f hf using fun i => (h i).2
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun p : L × D.S => f p.1 p.2) ?_
  rintro ⟨i, s⟩ ⟨j, t⟩ (hij : f i s = f j t)
  have cross (x y : D.X) (hx : D.word x = s) (hy : D.word y = t) :
      edge G D (i, .inr x) (j, .inr y) :=
    (hc _ _).mpr ⟨f i s, hx ▸ (hf i x).1, hij ▸ hy ▸ (hf j y).2⟩
  by_cases hst : s = t
  · subst t
    obtain ⟨x, hx⟩ : ∃ x, D.word x = s := by
      by_cases h₀ : D.word x₀ = s
      · exact ⟨x₀, h₀⟩
      obtain ⟨_, y, _, hy, _⟩ := D.missing _ _ h₀
      exact ⟨y, hy⟩
    exact Prod.ext (by simpa [edge] using cross x x hx hx) rfl
  · obtain ⟨x, y, hx, hy, hn⟩ := D.missing s t hst
    exact absurd (cross x y hx hy) (by simp [edge, hx, hy, hst, hn])

end Cslib.Communication.Nondeterministic.LocalCover
