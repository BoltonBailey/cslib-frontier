/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.FiniteModel
import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.ShortList
import CslibFrontier.Computability.DecisionTree.Restrict
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Simultaneous restriction for finite oracle models

Given a finite oracle model of `d + 1` layers and width `w` with `w + ... + w^(d+1) ≤ m`
and reciprocal alphabet sum at most `m⁻⁶`, we choose one assignment `X` with no separated
list of `m⁴` witnesses (Lemma 4.5) and thin the rows once per layer in batches of `m¹⁰`.
Each layer's tests then admit decision trees of depth at most `m` on the surviving rows,
and every prescribed group `B` retains exactly `⌊|B| / m^(10 * (d + 1))⌋` rows.

## Main results

* `Cslib.Complexity.HiddenValues.Model.exists_simultaneous_restriction`: Lemma 4.2.
-/

public section

namespace Cslib.Complexity.HiddenValues.Model

open Finset

section BatchThinning

variable {R K : Type*} [DecidableEq R]

/-- Partition a single finset `A` into `#A / q` pairwise disjoint batches of exact size `q`. -/
private noncomputable def makeBatches (A : Finset R) (q : ℕ) (i : Fin (#A / q)) : Finset R :=
  (univ : Finset (Fin q)).image fun t =>
    (A.equivFin.symm ⟨i.val * q + t.val, by
      have hi : i.val + 1 ≤ #A / q := i.isLt
      have h1 : (i.val + 1) * q ≤ #A := (Nat.mul_le_mul_right q hi).trans (Nat.div_mul_le_self #A q)
      rw [Nat.add_mul, one_mul] at h1
      omega⟩).val

private theorem makeBatches_subset (A : Finset R) (q : ℕ) (i : Fin (#A / q)) :
    makeBatches A q i ⊆ A :=
  image_subset_iff.mpr fun _ _ => Subtype.property _

private theorem card_makeBatches (A : Finset R) (q : ℕ) (i : Fin (#A / q)) :
    #(makeBatches A q i) = q := by
  rw [makeBatches, card_image_of_injective _ fun t₁ t₂ h => Fin.ext <| by
    simpa using congrArg Fin.val (A.equivFin.symm.injective (Subtype.ext h)),
    card_univ, Fintype.card_fin]

private theorem disjoint_makeBatches (A : Finset R) (q : ℕ) {i j : Fin (#A / q)} (hij : i ≠ j) :
    Disjoint (makeBatches A q i) (makeBatches A q j) := by
  refine disjoint_iff_ne.mpr fun _ hri _ hrj heq => ?_
  obtain ⟨t₁, _, rfl⟩ := mem_image.mp hri
  obtain ⟨t₂, _, rfl⟩ := mem_image.mp hrj
  have hval := congrArg Fin.val (A.equivFin.symm.injective (Subtype.ext heq))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h <;> nlinarith [t₁.isLt, t₂.isLt]

/-- Given pairwise disjoint batches `B : ι → Finset R` of size `q`, the number of independent
batch picks containing a fixed set `W` of size `m` is at most `|Pick| / q^m`. -/
private theorem card_picks_containing_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset R) (q m : ℕ) (hcard : ∀ i, #(B i) = q)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (W : Finset R) (hW : #W = m) :
    #{pick : ∀ i : ι, ↥(B i) | W ⊆ univ.image fun i => (pick i).val} * q ^ m ≤
      Fintype.card (∀ i : ι, ↥(B i)) := by
  classical
  set Good := univ.filter fun pick : ∀ i : ι, ↥(B i) => W ⊆ univ.image fun i => (pick i).val
  rcases Good.eq_empty_or_nonempty with hemp | ⟨pick₀, hpick₀⟩
  · simp [hemp]
  choose batchOf hbatchOf using fun r : W =>
    let ⟨i, _, hi⟩ := mem_image.mp ((mem_filter.mp hpick₀).2 r.property)
    (⟨i, hi ▸ (pick₀ i).property⟩ : ∃ i : ι, r.val ∈ B i)
  have hpick_eq {pick : ∀ i : ι, ↥(B i)} (hsub : W ⊆ univ.image fun i => (pick i).val) (r : W) :
      (pick (batchOf r)).val = r.val :=
    let ⟨j, _, hj⟩ := mem_image.mp (hsub r.property)
    (Classical.byContradiction fun h : j ≠ batchOf r =>
      disjoint_left.mp (hdisj h) (hj ▸ (pick j).property) (hbatchOf r)) ▸ hj
  have hbatch_inj : Function.Injective batchOf := fun r₁ r₂ h => Subtype.ext <|
    (hpick_eq (mem_filter.mp hpick₀).2 r₁).symm.trans (h ▸ hpick_eq (mem_filter.mp hpick₀).2 r₂)
  let U : Finset ι := univ.image batchOf
  have hle := Fintype.card_le_of_injective (fun (p : Good) (i : ↥(Uᶜ)) => p.val i.val)
    fun p₁ p₂ h => Subtype.ext <| funext fun i => by
      by_cases hi : i ∈ U
      · obtain ⟨r, _, rfl⟩ := mem_image.mp hi
        exact Subtype.ext ((hpick_eq (mem_filter.mp p₁.property).2 r).trans
          (hpick_eq (mem_filter.mp p₂.property).2 r).symm)
      · exact congrFun h ⟨i, mem_compl.mpr hi⟩
  rw [Fintype.card_coe, Fintype.card_pi,
    ← prod_subtype (Uᶜ) (fun _ => Iff.rfl) (fun i => Fintype.card ↥(B i))] at hle
  have hmul := Nat.mul_le_mul_right (∏ i ∈ U, Fintype.card ↥(B i)) hle
  rw [prod_compl_mul_prod, ← Fintype.card_pi] at hmul
  simpa [U, hcard, card_image_of_injective _ hbatch_inj, hW] using hmul

end BatchThinning

section CanonicalTree

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Build a canonical decision tree of depth at most `k` querying unread elements of `P T ∩ S'`
in the fixed order `Fintype.equivFin R`. -/
private noncomputable def buildTree (evalBase : Finset R → Bool) (P : Finset R → Finset R)
    (S' : Finset R) : ℕ → Finset R → Finset R → DecisionTree R Bool
  | 0, T, _ => .leaf (evalBase T)
  | k + 1, T, Q =>
    let avail := P T ∩ (S' \ Q)
    if h : avail.Nonempty then
      let r := (avail.exists_min_image (Fintype.equivFin R) h).choose
      .node r
        (buildTree evalBase P S' k T (insert r Q))
        (buildTree evalBase P S' k (insert r T) (insert r Q))
    else
      .leaf (evalBase T)

private theorem depth_buildTree_le (evalBase : Finset R → Bool) (P : Finset R → Finset R)
    (S' : Finset R) : ∀ k T Q, (buildTree evalBase P S' k T Q).depth ≤ k
  | 0, _, _ => le_rfl
  | k + 1, T, Q => by
    dsimp only [buildTree]
    split_ifs
    · simp only [DecisionTree.depth]
      exact Nat.succ_le_succ (max_le (depth_buildTree_le ..) (depth_buildTree_le ..))
    · exact Nat.zero_le _

omit [Fintype R] in
/-- Decode a fixed sequence of `k` `(index, bit)` pairs into the set of `k` queried rows,
using only `P` (independent of `S'`). -/
private noncomputable def decodeSeq (P : Finset R → Finset R) (bound : ℕ) :
    ∀ k : ℕ, (Fin k → Fin bound × Bool) → Finset R → Finset R → Option (Finset R)
  | 0, _, _, Q => some Q
  | k + 1, seq, T, Q =>
    let idx := (seq 0).1
    let b := (seq 0).2
    if h : idx.val < #(P T) then
      let r := ((P T).equivFin.symm ⟨idx.val, h⟩).val
      if r ∈ Q then none
      else decodeSeq P bound k (fun i => seq i.succ)
        (if b then insert r T else T) (insert r Q)
    else none

omit [Fintype R] in
private theorem card_decodeSeq (P : Finset R → Finset R) (bound : ℕ) :
    ∀ k seq T Q W, decodeSeq P bound k seq T Q = some W → #W = #Q + k
  | 0, _, _, Q, W, h => by simp_all [decodeSeq]
  | k + 1, seq, T, Q, W, h => by
    simp only [decodeSeq] at h
    split at h <;> try cases h
    split at h <;> try cases h
    rename_i _ hmem
    simpa [card_insert_of_notMem hmem, add_assoc, add_comm 1 k] using
      card_decodeSeq P bound k _ _ _ W h

/-- If `buildTree` fails on some `x`, there is a sequence `seq` whose decoded set `W` of
size `k + #Q` is contained in `S'`. -/
private theorem exists_seq_of_eval_ne (evalBase : Finset R → Bool) (P : Finset R → Finset R)
    (m bound : ℕ) (S S' : Finset R) (hS'S : S' ⊆ S) (x : R → Bool)
    (hPcard : ∀ T ⊆ S, #T ≤ m → #(P T) ≤ bound)
    (hPhit : ∀ T ⊆ S, #T ≤ m → ∀ D, T ⊆ D → D ⊆ S →
      evalBase D ≠ evalBase T → ¬ Disjoint (D \ T) (P T)) :
    ∀ k T Q, T ⊆ Q → Q ⊆ S' → #T + k ≤ m →
      (∀ r ∈ Q, r ∈ T ↔ x r = true) →
      (buildTree evalBase P S' k T Q).eval x ≠ evalBase (S'.filter fun r => x r) →
      ∃ seq : Fin k → Fin bound × Bool, ∃ W : Finset R,
        decodeSeq P bound k seq T Q = some W ∧ W ⊆ S'
  | 0, _, Q, _, hQS', _, _, _ => ⟨Fin.elim0, Q, rfl, hQS'⟩
  | k + 1, T, Q, hTQ, hQS', hbound, hagree, hne => by
    have hTS : T ⊆ S := hTQ.trans (hQS'.trans hS'S)
    simp only [buildTree] at hne
    split at hne
    · rename_i havail
      have hr_mem := ((P T ∩ (S' \ Q)).exists_min_image (Fintype.equivFin R) havail).choose_spec.1
      set r := ((P T ∩ (S' \ Q)).exists_min_image (Fintype.equivFin R) havail).choose
      obtain ⟨hrP, hrS', hrQ⟩ : r ∈ P T ∧ r ∈ S' ∧ r ∉ Q := by
        simpa only [mem_inter, mem_sdiff] using hr_mem
      have hrT : r ∉ T := fun h => hrQ (hTQ h)
      let i0 := (P T).equivFin ⟨r, hrP⟩
      obtain ⟨seq', W, hdec', hWS'⟩ := exists_seq_of_eval_ne evalBase P m bound S S' hS'S x hPcard
        hPhit k (if x r then insert r T else T) (insert r Q)
        (by split_ifs <;> [exact insert_subset_insert r hTQ; exact hTQ.trans (subset_insert r Q)])
        (insert_subset hrS' hQS')
        (if hx : x r then by simp only [hx, ↓reduceIte, card_insert_of_notMem hrT]; omega
          else by simp only [hx, Bool.false_eq_true, ↓reduceIte]; omega)
        (fun u hu => (mem_insert.mp hu).elim
          (fun h => h.symm ▸ by cases x r <;> simp [hrT])
          fun huQ => by cases x r <;> simp [show u ≠ r from fun h => hrQ (h ▸ huQ), hagree u huQ])
        (by cases hxr : x r <;> simpa [hxr, DecisionTree.eval] using hne)
      refine ⟨Fin.cons (⟨i0.val, i0.isLt.trans_le (hPcard T hTS (by omega))⟩, x r) seq',
        W, ?_, hWS'⟩
      simpa only [decodeSeq, Fin.cons_zero, Fin.cons_succ, i0.isLt, ↓reduceDIte, Fin.eta, i0,
        Equiv.symm_apply_apply, hrQ, ↓reduceIte] using hdec'
    · rename_i hno
      exact (hPhit T hTS (by omega) (S'.filter fun r => x r)
        (fun r hr => mem_filter.mpr ⟨hQS' (hTQ hr), (hagree r (hTQ hr)).mp hr⟩)
        ((filter_subset _ _).trans hS'S) (Ne.symm hne) <|
        disjoint_left.mpr fun r hrDT hrP => hno ⟨r, mem_inter.mpr ⟨hrP, mem_sdiff.mpr
          ⟨(mem_filter.mp (mem_sdiff.mp hrDT).1).1, fun hrQ => (mem_sdiff.mp hrDT).2
            ((hagree r hrQ).mpr (mem_filter.mp (mem_sdiff.mp hrDT).1).2)⟩⟩⟩).elim

end CanonicalTree

/-- Restricting a depth-`m` decision tree on `S` to a subset `S' ⊆ S` preserves depth `≤ m`. -/
private theorem restrict_tree {R : Type*} {f : Finset R → Bool} {S S' : Finset R} (hS'S : S' ⊆ S)
    {m : ℕ} (q : DecisionTree R Bool) (hdepth : q.depth ≤ m)
    (hcomp : q.Computes fun x => f (S.filter fun r => x r)) :
    ∃ q' : DecisionTree R Bool, q'.depth ≤ m ∧
      q'.Computes fun x => f (S'.filter fun r => x r) := by
  classical
  refine ⟨q.restrict fun r => if r ∈ S' then none else some false,
    (q.depth_restrict_le _).trans hdepth, fun x => (q.eval_restrict ..).trans <|
      (hcomp _).trans <| congrArg f <| Finset.ext fun r => by
        rw [mem_filter, mem_filter]
        by_cases hr : r ∈ S'
        · simp [BitString.PartialAssignment.fill, hr, hS'S hr]
        · simp [BitString.PartialAssignment.fill, hr]⟩

section Lemma42

variable {R P Top K : Type*} {V : R ⊕ P → Type*} {d w : ℕ}
  [Fintype R] [DecidableEq R] [Fintype P] [Fintype Top] [∀ a, Fintype (V a)]

/-- One layer of batch thinning: given `S ⊆ R` on which all tests in layers `< ℓ` have
depth-`m` decision trees, thin each group by a factor of `m^10` so that all tests in
layer `ℓ` also get depth-`m` decision trees. -/
private theorem exists_layer_thinning (M : Model R P Top V d w) {m : ℕ} (hm : 4 ≤ m)
    (hw : widthSum w d ≤ m) (hsize : Fintype.card R + Fintype.card P + Fintype.card Top ≤ 2 ^ m)
    (X : ∀ a, V a)
    (hno : ∀ g : P ⊕ Top, ∀ T : Finset R, #T ≤ m → M.evalTest X T g = false →
      ¬ ∃ list : Fin (m ^ 4) → Finset R × Term V, M.Separated m X g T list)
    (J : Finset K) (group : K → Finset R)
    (hgroup_disj : (J : Set K).PairwiseDisjoint group)
    (S : Finset R) (ℓ : ℕ)
    (hEarlier : ∀ p : P, (M.layer p).val < ℓ →
      ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
        q.Computes (fun x => M.enabled X (S.filter fun r => x r) (.inr p))) :
    ∃ S' ⊆ S,
      (∀ j ∈ J, #(S' ∩ group j) = #(S ∩ group j) / m ^ 10) ∧
      (∀ g : P ⊕ Top, M.testLayer g = ℓ →
        ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
          q.Computes (fun x => M.evalTest X (S'.filter fun r => x r) g)) := by
  classical
  let q := m ^ 10
  let ι := Σ j : J, Fin (#(S ∩ group j.val) / q)
  let B : ι → Finset R := fun idx => makeBatches (S ∩ group idx.1.val) q idx.2
  have hBsub (idx : ι) : B idx ⊆ S ∩ group idx.1.val := makeBatches_subset _ q idx.2
  have hBdisj : Pairwise fun a b : ι => Disjoint (B a) (B b) := fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ hne => by
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · exact disjoint_makeBatches _ q fun hi => hne (congrArg _ hi)
    · exact (hgroup_disj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hj)).mono
        ((hBsub _).trans inter_subset_right) ((hBsub _).trans inter_subset_right)
  let Pick := ∀ idx : ι, ↥(B idx)
  let S' (pick : Pick) : Finset R := univ.image fun idx => (pick idx).val
  have hS'sub (pick : Pick) : S' pick ⊆ S :=
    image_subset_iff.mpr fun idx _ => (mem_inter.mp (hBsub idx (pick idx).property)).1
  have hS'group (pick : Pick) (j : K) (hj : j ∈ J) : #(S' pick ∩ group j) = #(S ∩ group j) / q := by
    rw [show S' pick ∩ group j = univ.image fun i : Fin (#(S ∩ group j) / q) =>
        (pick ⟨⟨j, hj⟩, i⟩).val from Finset.ext fun r => by
      simp only [S', mem_inter, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨⟨⟨⟨j', hj'⟩, i⟩, hr⟩, hrj⟩ => by
          obtain rfl : j' = j := Classical.byContradiction fun hne =>
            disjoint_left.mp (hgroup_disj hj' hj hne)
              (mem_inter.mp (hBsub _ (pick _).property)).2 (hr ▸ hrj)
          exact ⟨i, hr⟩,
        fun ⟨i, hi⟩ => ⟨⟨_, hi⟩, hi ▸ (mem_inter.mp (hBsub _ (pick _).property)).2⟩⟩,
      card_image_of_injective _ fun i₁ i₂ h => Classical.byContradiction fun hne =>
        disjoint_left.mp (disjoint_makeBatches _ q hne) (pick ⟨⟨j, hj⟩, i₁⟩).property
          ((show (pick ⟨⟨j, hj⟩, i₁⟩).val = (pick ⟨⟨j, hj⟩, i₂⟩).val from h) ▸
            (pick ⟨⟨j, hj⟩, i₂⟩).property),
      card_univ, Fintype.card_fin]
  let layerTests : Finset (P ⊕ Top) := univ.filter fun g => M.testLayer g = ℓ
  let bound := 3 * m ^ 8
  choose Plist hPlist using fun (g : layerTests) (T : Finset R) =>
    (if h : T ⊆ S ∧ #T ≤ m then
      let ⟨PT, _, hcard, hhit⟩ := exists_short_list M (by omega) hw X hno S g.val
        ((mem_filter.mp g.property).2.symm ▸ hEarlier) h.1 h.2
      ⟨PT, fun _ _ => ⟨hcard, hhit⟩⟩
    else ⟨∅, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩ :
      ∃ PT : Finset R, T ⊆ S → #T ≤ m → #PT ≤ bound ∧ ∀ D, T ⊆ D → D ⊆ S →
        M.evalTest X D g.val ≠ M.evalTest X T g.val → ¬ Disjoint (D \ T) PT)
  let badPair (p : layerTests × (Fin m → Fin bound × Bool)) : Finset Pick :=
    (decodeSeq (Plist p.1) bound m p.2 ∅ ∅).elim ∅ fun W => univ.filter fun pick => W ⊆ S' pick
  obtain ⟨pick, _, hgood⟩ := exists_mem_notMem_of_card_lt_card
      (s := univ.biUnion badPair) (t := univ) <| by
    have : ∀ idx : ι, Nonempty ↥(B idx) := fun idx =>
      nonempty_coe_sort.mpr (card_pos.mp (by rw [card_makeBatches]; positivity))
    refine (card_univ (α := Pick)).symm ▸ Nat.lt_of_mul_lt_mul_right (a := q ^ m) ?_
    calc #(univ.biUnion badPair) * q ^ m
        ≤ ∑ p, #(badPair p) * q ^ m :=
          (Nat.mul_le_mul_right _ card_biUnion_le).trans_eq (sum_mul ..)
      _ ≤ ∑ _p : layerTests × (Fin m → Fin bound × Bool), Fintype.card Pick :=
          sum_le_sum fun p _ => by
          cases hdec : decodeSeq (Plist p.1) bound m p.2 ∅ ∅ with
          | none => simp [badPair, hdec]
          | some W =>
            simpa only [badPair, hdec, Option.elim_some] using card_picks_containing_le B q m
              (fun idx => card_makeBatches _ q idx.2) hBdisj W
              (by simpa using card_decodeSeq (Plist p.1) bound m p.2 ∅ ∅ W hdec)
      _ = #layerTests * (2 * bound) ^ m * Fintype.card Pick := by simp [mul_comm bound 2]
      _ ≤ (2 * (2 * bound)) ^ m * Fintype.card Pick := (Nat.mul_le_mul_right _ <|
          Nat.mul_le_mul_right _ <| (card_le_univ _).trans (show Fintype.card (P ⊕ Top) ≤ 2 ^ m by
            simp only [Fintype.card_sum]; omega)).trans_eq (by rw [← Nat.mul_pow])
      _ < Fintype.card Pick * q ^ m := (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by
          dsimp only [bound, q]
          nlinarith [show 16 ≤ m ^ 2 by nlinarith, show 0 < m ^ 8 by positivity,
            show m ^ 2 * m ^ 8 = m ^ 10 by rw [← pow_add]]) (by omega))
          Fintype.card_pos).trans_eq (mul_comm ..)
  refine ⟨S' pick, hS'sub pick, hS'group pick, fun g hg => ?_⟩
  let g' : layerTests := ⟨g, mem_filter.mpr ⟨mem_univ g, hg⟩⟩
  refine ⟨buildTree (fun T => M.evalTest X T g) (Plist g') (S' pick) m ∅ ∅,
    depth_buildTree_le .., fun x => by_contra fun hne => ?_⟩
  obtain ⟨seq, W, hdec, hWS'⟩ := exists_seq_of_eval_ne (fun T => M.evalTest X T g) (Plist g') m
    bound S (S' pick) (hS'sub pick) x (fun T h1 h2 => (hPlist g' T h1 h2).1)
    (fun T h1 h2 => (hPlist g' T h1 h2).2) m ∅ ∅ (empty_subset _) (empty_subset _)
    (by simp) (by simp) hne
  exact hgood <| mem_biUnion.mpr ⟨(g', seq), mem_univ _, by
    simpa only [badPair, hdec, Option.elim_some, mem_filter, mem_univ, true_and] using hWS'⟩

/-- Lemma 4.2 (Simultaneous restriction): For any finite oracle model of `d + 1` layers and
width `w` with `m ≥ 4`, `w + w^2 + ... + w^(d+1) ≤ m`, total rows and tests at most `2^m`,
and reciprocal alphabet sum at most `m⁻⁶`, and any pairwise disjoint family of row groups,
there exist an assignment `X` and surviving rows `S ⊆ R` retaining `⌊|B| / m^(10 * (d + 1))⌋`
rows from each group `B` such that every test `g` has a depth-`m` decision tree on `S`. -/
theorem exists_simultaneous_restriction [∀ a, Nonempty (V a)] (M : Model R P Top V d w)
    {m : ℕ} (hm : 4 ≤ m)
    (hw : widthSum w d ≤ m) (hsize : Fintype.card R + Fintype.card P + Fintype.card Top ≤ 2 ^ m)
    (hsmall : ∑ a : R ⊕ P, (Fintype.card (V a) : ℝ)⁻¹ ≤ ((m : ℝ) ^ 6)⁻¹)
    (J : Finset K) (group : K → Finset R)
    (hgroup_disj : (J : Set K).PairwiseDisjoint group) :
    ∃ (X : ∀ a, V a) (S : Finset R),
      (∀ j ∈ J, #(S ∩ group j) = #(group j) / m ^ (10 * (d + 1))) ∧
      (∀ g : P ⊕ Top, ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
        q.Computes (fun x => M.evalTest X (S.filter fun r => x r) g)) := by
  classical
  obtain ⟨X, hno⟩ := exists_no_separated_witnesses M hm hsize hsmall
  have hlayers (k : ℕ) : ∃ S : Finset R,
      (∀ j ∈ J, #(S ∩ group j) = #(group j) / m ^ (10 * k)) ∧
      (∀ g : P ⊕ Top, M.testLayer g < k →
        ∃ q : DecisionTree R Bool, q.depth ≤ m ∧
          q.Computes (fun x => M.evalTest X (S.filter fun r => x r) g)) := by
    induction k with
    | zero => exact ⟨univ, fun _ _ => by simp, fun _ hg => (Nat.not_lt_zero _ hg).elim⟩
    | succ k ih =>
      obtain ⟨S, hSgroup, hStrees⟩ := ih
      obtain ⟨S', hS'S, hS'group, hS'layer⟩ := exists_layer_thinning M hm hw hsize X hno J group
        hgroup_disj S k fun p hp =>
          let ⟨q, hqd, hqc⟩ := hStrees (.inl p) hp
          ⟨q, hqd, fun x => (hqc x).trans (M.enabled_inr X _ p).symm⟩
      refine ⟨S', fun j hj => by
          rw [hS'group j hj, hSgroup j hj, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ],
        fun g hg => (Nat.lt_succ_iff_lt_or_eq.mp hg).elim (fun hlt =>
          let ⟨q, hqd, hqc⟩ := hStrees g hlt
          restrict_tree (f := fun D => M.evalTest X D g) hS'S q hqd hqc) (hS'layer g)⟩
  obtain ⟨S, hgroup, htrees⟩ := hlayers (d + 1)
  exact ⟨X, S, hgroup, Sum.rec (fun p => htrees _ ((M.layer p).isLt.trans (Nat.lt_succ_self d)))
    fun _ => htrees _ (Nat.lt_succ_self d)⟩

end Lemma42

end Cslib.Complexity.HiddenValues.Model
