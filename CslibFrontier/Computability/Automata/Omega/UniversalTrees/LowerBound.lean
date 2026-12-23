/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.Basic
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.JLTree
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Czerwiński et al. universal-tree lower bound and tight quasipolynomial pincer

Formalizes the Czerwiński–Daviaud–Fijalkow–Jurdziński–Lazić–Parys recursive lower bound
`universalTreeLB n h = ∑_{δ=1}^n g(⌊n / δ⌋, h - 1)` for every **unordered** `(n, h)`-universal
tree ([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]), constructs the canonical minimal
unordered universal tree `unorderedUnivTree n h` attaining `universalTreeLB n h` with exact
equality, and pairs the binomial lower bound with `jlTree` in `universalTree_tight_quasipoly_pincer`
under strict `0 ℝ / 0 ℂ`.

## Main definitions

* `Cslib.Automata.Omega.universalTreeLB`: exact recursive universal-tree leaf lower bound
  `g(n, h) = ∑_{δ=1}^n g(⌊n / δ⌋, h - 1)`.
* `Cslib.Automata.Omega.unorderedUnivTree`: canonical minimal unordered `(n, h)`-universal tree
  attaining `universalTreeLB n h`.

## Main results

* `Cslib.Automata.Omega.universalTreeLB_le_leafCount`: `universalTreeLB n h ≤ T.leafCount` for
  every unordered `(n, h)`-universal tree `T`.
* `Cslib.Automata.Omega.unorderedUnivTree_isUniversal_and_exact`: `unorderedUnivTree n h` is
  unordered `(n, h)`-universal and has `leafCount = universalTreeLB n h` for `(n, h) ≠ (0, 0)`.
* `Cslib.Automata.Omega.universalTree_tight_quasipoly_pincer`: two-sided binomial pincer
  `C(⌊log₂ n⌋ + h, h) ≤ T.leafCount` vs `|jlTree n h| ≤ n * C(⌊log₂ n⌋ + h, h)`, quasipolynomial
  lower bound, and explicit superpolynomial barrier `n ^ d < T.leafCount` for `n ≥ 2 ^ (2 * d + 4)`.

## References

* [JurdzinskiLazic2017]
* [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset
open scoped BigOperators

/-- Exact recursive universal-tree leaf lower bound `g(n, h) = ∑_{δ=1}^n g(⌊n / δ⌋, h - 1)`
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def universalTreeLB : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | n + 1, h + 1 => ∑ δ ∈ Icc 1 (n + 1), universalTreeLB ((n + 1) / δ) h

/-- Canonical minimal unordered `(n, h)`-universal tree attaining `universalTreeLB n h` exactly
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def unorderedUnivTree : (n h : ℕ) → OrdTree h
  | _, 0 => .leaf
  | 0, _ + 1 => .node []
  | n + 1, h + 1 =>
    .node ((List.range (n + 1)).map fun k => unorderedUnivTree ((n + 1) / (k + 1)) h)

private def inflateLeaves (δ : ℕ) : {h : ℕ} → OrdTree h → OrdTree (h + 1)
  | 0, .leaf => .node (List.replicate δ .leaf)
  | _ + 1, .node cs => .node (cs.map (inflateLeaves δ))

private theorem inflateLeaves_leafCount (δ : ℕ) :
    ∀ {h : ℕ} (S : OrdTree h), (inflateLeaves δ S).leafCount = δ * S.leafCount
  | 0, .leaf => by
    simp only [inflateLeaves, OrdTree.leafCount, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, mul_one]
  | _ + 1, .node cs => by
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      change (inflateLeaves δ c).leafCount +
          ((rest.map (inflateLeaves δ)).map OrdTree.leafCount).sum =
        δ * (c.leafCount + (rest.map OrdTree.leafCount).sum)
      rw [inflateLeaves_leafCount δ c, Nat.mul_add]
      exact congrArg _ ih

private theorem inflateLeaves_wellTrimmed {δ : ℕ} (hδ : 1 ≤ δ) :
    ∀ {h : ℕ} {S : OrdTree h}, S.WellTrimmed → (inflateLeaves δ S).WellTrimmed
  | 0, .leaf, _ => fun c hc => by
    obtain rfl := List.eq_of_mem_replicate hc
    exact ⟨Nat.zero_lt_one, trivial⟩
  | _ + 1, .node cs, hwt => fun c hc => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hpos, hswt⟩ := hwt s hs
    refine ⟨?_, inflateLeaves_wellTrimmed hδ hswt⟩
    rw [inflateLeaves_leafCount]
    exact Nat.mul_pos hδ hpos

private def pruneBottom (δ : ℕ) : {h : ℕ} → OrdTree (h + 2) → OrdTree (h + 1)
  | 0, .node cs => .node ((cs.filter fun c => decide (δ ≤ c.leafCount)).map fun _ => .leaf)
  | _ + 1, .node cs => .node (cs.map (pruneBottom δ))

private theorem injective_filter_index {α : Type*} (ds : List α) (p : α → Bool)
    (k : ℕ) (f : Fin k → Fin ds.length) (hinj : Function.Injective f)
    (hp : ∀ i : Fin k, p ds[f i] = true) :
    ∃ g : Fin k → Fin (ds.filter p).length, Function.Injective g := by
  have hcard : k ≤ (ds.filter p).length := by
    calc k = (univ.image f).card := by rw [card_image_of_injective _ hinj, card_fin]
      _ ≤ ((List.finRange ds.length).filter fun j => p ds[j]).length :=
          Finset.card_le_length_of_subset fun j hj => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp hj
            simp only [List.mem_filter, List.mem_finRange, true_and]
            exact hp i
      _ = (ds.filter p).length := by
          conv_rhs => rw [← List.map_getElem_finRange ds]
          rw [List.filter_map, List.length_map]
          rfl
  exact ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

private theorem unorderedEmbeds_pruneBottom_zero {δ : ℕ} {cs : List (OrdTree 0)}
    {ds : List (OrdTree 1)} (he : (inflateLeaves δ (.node cs)).UnorderedEmbeds (.node ds)) :
    (OrdTree.node cs).UnorderedEmbeds (pruneBottom δ (.node ds)) := by
  cases he with
  | node f hinj hsub =>
    have hp : ∀ i : Fin (cs.map (inflateLeaves δ)).length,
        decide (δ ≤ ds[f i].leafCount) = true := fun i => by
      have hle := leafCount_le_of_unorderedEmbeds (hsub i)
      have hi : i.val < cs.length := by simpa only [List.length_map] using i.isLt
      rw [Fin.getElem_fin, List.getElem_map, inflateLeaves_leafCount] at hle
      cases hci : cs[i.val]'hi
      rw [hci] at hle
      dsimp only [OrdTree.leafCount] at hle
      rw [mul_one] at hle
      exact decide_eq_true hle
    obtain ⟨g, hg⟩ := injective_filter_index ds (fun c => decide (δ ≤ c.leafCount))
      (cs.map (inflateLeaves δ)).length f hinj hp
    change (OrdTree.node cs).UnorderedEmbeds
      (.node ((ds.filter fun c => decide (δ ≤ c.leafCount)).map fun _ => .leaf))
    let g' : Fin cs.length →
        Fin ((ds.filter fun c => decide (δ ≤ c.leafCount)).map fun _ => OrdTree.leaf).length :=
      fun i => (g (i.cast (List.length_map _).symm)).cast (List.length_map _).symm
    refine .node g' ((Fin.cast_injective _).comp (hg.comp (Fin.cast_injective _))) fun i => ?_
    have hcs_leaf : cs[i] = .leaf := by
      cases cs[i]
      rfl
    rw [hcs_leaf]
    simp only [Fin.getElem_fin, List.getElem_map]
    exact .leaf

private theorem unorderedEmbeds_pruneBottom_of_inflate {δ : ℕ} :
    ∀ {h : ℕ} {S : OrdTree (h + 1)} {T : OrdTree (h + 2)},
      (inflateLeaves δ S).UnorderedEmbeds T → S.UnorderedEmbeds (pruneBottom δ T)
  | 0, .node cs, .node ds, he => unorderedEmbeds_pruneBottom_zero he
  | k + 1, .node cs, .node ds, he => by
    cases he with
    | node f hinj hsub =>
      change (OrdTree.node cs).UnorderedEmbeds (.node (ds.map (pruneBottom δ)))
      let f' : Fin cs.length → Fin (ds.map (pruneBottom δ)).length :=
        fun i => (f (i.cast (List.length_map _).symm)).cast (List.length_map _).symm
      refine .node f' ((Fin.cast_injective _).comp (hinj.comp (Fin.cast_injective _))) fun i => ?_
      have h1 := hsub (i.cast (List.length_map _).symm)
      simp only [f', Fin.getElem_fin, Fin.val_cast, List.getElem_map] at h1 ⊢
      exact unorderedEmbeds_pruneBottom_of_inflate h1

private theorem sum_pruneBottom_leafCount_le (N : ℕ) :
    ∀ {h : ℕ} (T : OrdTree (h + 2)),
      ∑ δ ∈ Icc 1 N, (pruneBottom δ T).leafCount ≤ T.leafCount
  | 0, .node cs => by
    induction cs with
    | nil => simp [pruneBottom, OrdTree.leafCount]
    | cons c rest ih =>
      have hstep : ∀ δ : ℕ, (pruneBottom δ (.node (c :: rest))).leafCount =
          (if δ ≤ c.leafCount then 1 else 0) + (pruneBottom δ (.node rest)).leafCount := fun δ => by
        change ((((c :: rest).filter fun x => decide (δ ≤ x.leafCount)).map
            fun _ => OrdTree.leaf).map OrdTree.leafCount).sum = _
        rw [List.filter_cons]
        by_cases hc : δ ≤ c.leafCount
        · rw [ite_eq_left hc]
          simp only [decide_eq_true hc, ↓reduceIte, List.map_cons, List.sum_cons]
          rfl
        · rw [ite_eq_right hc, zero_add]
          simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
          rfl
      simp_rw [hstep, sum_add_distrib]
      have hc_sum : (∑ δ ∈ Icc 1 N, if δ ≤ c.leafCount then 1 else 0) ≤ c.leafCount := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
        calc ((Icc 1 N).filter fun δ => δ ≤ c.leafCount).card
            ≤ (Icc 1 c.leafCount).card := card_le_card fun δ hδ =>
              mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hδ).1).1, (mem_filter.mp hδ).2⟩
          _ = c.leafCount := by
              rw [Nat.card_Icc]
              omega
      exact Nat.add_le_add hc_sum ih
  | k + 1, .node cs => by
    induction cs with
    | nil => simp [pruneBottom, OrdTree.leafCount]
    | cons c rest ih =>
      have hstep : ∀ δ : ℕ, (pruneBottom δ (.node (c :: rest))).leafCount =
          (pruneBottom δ c).leafCount + (pruneBottom δ (.node rest)).leafCount := fun _ => rfl
      simp_rw [hstep, sum_add_distrib]
      exact Nat.add_le_add (sum_pruneBottom_leafCount_le N c) ih

/-- Recursive lower bound for every **unordered** `(n, h)`-universal tree `T`, meeting
`unorderedUnivTree_isUniversal_and_exact` on the same predicate
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem universalTreeLB_le_leafCount {n h : ℕ} {T : OrdTree h}
    (hT : IsUnorderedUniversalTree n h T) :
    universalTreeLB n h ≤ T.leafCount := by
  induction h generalizing n with
  | zero =>
    cases T
    cases n <;> simp [universalTreeLB, OrdTree.leafCount]
  | succ h ih =>
    cases h with
    | zero =>
      cases n with
      | zero => simp [universalTreeLB]
      | succ n =>
        have hlb : universalTreeLB (n + 1) 1 = n + 1 := by
          simp only [universalTreeLB]
          have h1 : ∀ δ ∈ Icc 1 (n + 1), universalTreeLB ((n + 1) / δ) 0 = 1 := fun δ hδ => by
            have hpos := Nat.div_pos (mem_Icc.mp hδ).2 (mem_Icc.mp hδ).1
            obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
            rw [hq, universalTreeLB]
          rw [sum_congr rfl h1, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_id, mul_one]
          omega
        rw [hlb]
        let S : OrdTree 1 := .node (List.replicate (n + 1) .leaf)
        have hS_wt : S.WellTrimmed := fun c hc => by
          obtain rfl := List.eq_of_mem_replicate hc
          exact ⟨Nat.zero_lt_one, trivial⟩
        have hS_cnt : S.leafCount = n + 1 := by
          simp only [S, OrdTree.leafCount, List.map_replicate, List.sum_replicate,
            nsmul_eq_mul, Nat.cast_id, mul_one]
        exact hS_cnt ▸ leafCount_le_of_unorderedEmbeds (hT S hS_wt (le_of_eq hS_cnt))
    | succ k =>
      cases n with
      | zero => simp [universalTreeLB]
      | succ n =>
        rw [universalTreeLB]
        calc ∑ δ ∈ Icc 1 (n + 1), universalTreeLB ((n + 1) / δ) (k + 1)
            ≤ ∑ δ ∈ Icc 1 (n + 1), (pruneBottom δ T).leafCount := by
              refine sum_le_sum fun δ hδ => ih (T := pruneBottom δ T) fun S hS_wt hS_cnt => ?_
              have hinf_cnt : (inflateLeaves δ S).leafCount ≤ n + 1 := by
                rw [inflateLeaves_leafCount]
                exact le_trans (Nat.mul_le_mul_left δ hS_cnt) (Nat.mul_div_le (n + 1) δ)
              exact unorderedEmbeds_pruneBottom_of_inflate
                (hT _ (inflateLeaves_wellTrimmed (mem_Icc.mp hδ).1 hS_wt) hinf_cnt)
          _ ≤ T.leafCount := sum_pruneBottom_leafCount_le (n + 1) T

private theorem sorted_prefix_mul_le_sum {α : Type*} (L : List α) (f : α → ℕ)
    (hpw : L.Pairwise fun a b => f b ≤ f a) (r : Fin L.length) :
    (r.val + 1) * f L[r] ≤ (L.map f).sum := by
  have htake_le : ((L.take (r.val + 1)).map f).sum ≤ (L.map f).sum := by
    conv_rhs => rw [← List.take_append_drop (r.val + 1) L, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hge_each : ∀ x ∈ L.take (r.val + 1), f L[r] ≤ f x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    have hj_lt : j < r.val + 1 := by
      have := List.length_take_le (r.val + 1) L
      omega
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hlt | rfl
    · exact (List.pairwise_iff_getElem.mp hpw) j r.val (by omega) r.isLt hlt
    · exact le_rfl
  have hge_l : (L.take (r.val + 1)).length * f L[r] ≤ ((L.take (r.val + 1)).map f).sum := by
    simpa only [Nat.cast_id] using List.length_mul_le_sum_map (R := ℕ) hge_each
  rw [List.length_take_of_le r.isLt] at hge_l
  exact le_trans hge_l htake_le

private theorem unorderedUnivTree_sorted_rank_bound {h n : ℕ} (cs : List (OrdTree h))
    (hS_wt : (OrdTree.node cs).WellTrimmed) (hS_cnt : (OrdTree.node cs).leafCount ≤ n + 1) :
    ∃ rank : Fin cs.length → Fin (n + 1),
      Function.Injective rank ∧
      ∀ i : Fin cs.length, cs[i].leafCount ≤ (n + 1) / ((rank i).val + 1) := by
  let le : Fin cs.length → Fin cs.length → Bool :=
    fun i j => decide (cs[j].leafCount ≤ cs[i].leafCount)
  let sorted : List (Fin cs.length) := (List.finRange cs.length).mergeSort le
  have hperm : sorted.Perm (List.finRange cs.length) := List.mergeSort_perm _ _
  have hpw : sorted.Pairwise fun i j => cs[j].leafCount ≤ cs[i].leafCount :=
    (List.pairwise_mergeSort (le := le) (by grind) (by grind) _).imp of_decide_eq_true
  have hsum_sorted : (sorted.map fun i => cs[i].leafCount).sum =
      (cs.map OrdTree.leafCount).sum := by
    rw [(hperm.map _).sum_eq]
    simpa only [List.map_map, Function.comp_def, Fin.getElem_fin] using
      congrArg (fun l => (l.map OrdTree.leafCount).sum) (List.map_getElem_finRange cs)
  have hex_rank : ∀ i : Fin cs.length, ∃ r : Fin sorted.length, sorted[r] = i := fun i => by
    obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨r, hr⟩, hreq⟩
  choose rank hrank using hex_rank
  have hbound : ∀ i : Fin cs.length, ((rank i).val + 1) * cs[i].leafCount ≤ n + 1 := fun i => by
    have hsum_le : (sorted.map fun j => cs[j].leafCount).sum ≤ n + 1 := hsum_sorted ▸ hS_cnt
    simpa only [hrank i] using
      le_trans (sorted_prefix_mul_le_sum sorted (fun j => cs[j].leafCount) hpw (rank i)) hsum_le
  have hrank_lt : ∀ i : Fin cs.length, (rank i).val < n + 1 := fun i => by
    have h1 := hbound i
    have hpos := (hS_wt cs[i] (List.getElem_mem i.isLt)).1
    have : (rank i).val * 1 ≤ (rank i).val * cs[i].leafCount := Nat.mul_le_mul_left _ hpos
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨fun i => ⟨(rank i).val, hrank_lt i⟩, fun i j hij => ?_, fun i => ?_⟩
  · rw [← hrank i, ← hrank j, Fin.ext (Fin.mk.inj hij)]
  · exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (Nat.mul_comm _ _ ▸ hbound i)

private theorem unorderedUnivTree_isUniversal (n h : ℕ) :
    IsUnorderedUniversalTree n h (unorderedUnivTree n h) := by
  fun_induction unorderedUnivTree n h with
  | case1 =>
    intro S _ _
    cases S
    exact .leaf
  | case2 =>
    intro S hS_wt hS_cnt
    rw [OrdTree.eq_nil_of_wellTrimmed_leafCount_zero hS_wt hS_cnt]
    exact .node Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | case3 n h ih =>
    intro S hS_wt hS_cnt
    let cs : List (OrdTree h) := S
    obtain ⟨rank, hrank_inj, hrank_le⟩ := unorderedUnivTree_sorted_rank_bound cs hS_wt hS_cnt
    let ds := (List.range (n + 1)).map fun k => unorderedUnivTree ((n + 1) / (k + 1)) h
    have hds_len : ds.length = n + 1 := by simp [ds]
    let f : Fin cs.length → Fin ds.length := fun i => (rank i).cast hds_len.symm
    refine .node f ((Fin.cast_injective _).comp hrank_inj) fun i => ?_
    have hget : ds[f i] = unorderedUnivTree ((n + 1) / ((rank i).val + 1)) h := by
      simp only [ds, f, Fin.getElem_fin, Fin.val_cast, List.getElem_map, List.getElem_range]
    rw [hget]
    exact ih (rank i).val cs[i] (hS_wt cs[i] (List.getElem_mem i.isLt)).2 (hrank_le i)

private theorem unorderedUnivTree_leafCount_eq (n h : ℕ) (hnh : 1 ≤ n ∨ 1 ≤ h) :
    (unorderedUnivTree n h).leafCount = universalTreeLB n h := by
  fun_induction unorderedUnivTree n h with
  | case1 n =>
    rcases hnh with hn | hh
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
      simp [universalTreeLB, OrdTree.leafCount]
    · exact absurd hh (Nat.not_succ_le_zero 0)
  | case2 => simp [universalTreeLB, OrdTree.leafCount]
  | case3 n h ih =>
    dsimp only [OrdTree.leafCount]
    rw [universalTreeLB, List.map_map]
    have hmap : (List.range (n + 1)).map
          (OrdTree.leafCount ∘ fun k => unorderedUnivTree ((n + 1) / (k + 1)) h) =
        (List.range (n + 1)).map fun k => universalTreeLB ((n + 1) / (k + 1)) h :=
      List.map_congr_left fun k hk =>
        ih k (Or.inl (Nat.div_pos (List.mem_range.mp hk) (Nat.succ_pos k)))
    rw [hmap, List.nodup_range.sum_map_eq_sum_of_mem_iff
      fun _ => List.mem_range.trans mem_range.symm]
    refine sum_bij (fun k _ => k + 1)
      (fun k hk => mem_Icc.mpr ⟨Nat.succ_pos k, List.mem_range.mp (by simpa using hk)⟩)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun δ hδ => ⟨δ - 1, mem_range.mpr (by
        have := mem_Icc.mp hδ
        omega), by
        have := mem_Icc.mp hδ
        omega⟩)
      (fun _ _ => rfl)

/-- Exact sharpness of `universalTreeLB` for unordered universality across all `(n, h) ≠ (0, 0)`,
meeting `universalTreeLB_le_leafCount` on the exact same predicate `IsUnorderedUniversalTree`
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem unorderedUnivTree_isUniversal_and_exact (n h : ℕ) :
    IsUnorderedUniversalTree n h (unorderedUnivTree n h) ∧
    (1 ≤ n ∨ 1 ≤ h → (unorderedUnivTree n h).leafCount = universalTreeLB n h) :=
  ⟨unorderedUnivTree_isUniversal n h, unorderedUnivTree_leafCount_eq n h⟩

private theorem universalTreeLB_one (h : ℕ) : universalTreeLB 1 h = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [universalTreeLB, ih]

private theorem universalTreeLB_ge_add_half {n : ℕ} (hn : 2 ≤ n) (h : ℕ) :
    universalTreeLB n h + universalTreeLB (n / 2) (h + 1) ≤ universalTreeLB n (h + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (n := (m + 1) / 2) (by omega)
  rw [universalTreeLB]
  have hIcc : Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, sum_insert (by simp), Nat.div_one]
  refine Nat.add_le_add_left ?_ _
  have hhalf_eq : universalTreeLB ((m + 1) / 2) (h + 1) =
      ∑ δ ∈ (Icc 1 ((m + 1) / 2)).image (fun γ => 2 * γ), universalTreeLB ((m + 1) / δ) h := by
    have h1 : universalTreeLB ((m + 1) / 2) (h + 1) =
        ∑ γ ∈ Icc 1 ((m + 1) / 2), universalTreeLB (((m + 1) / 2) / γ) h := by
      rw [hq, universalTreeLB]
    rw [h1, sum_image fun _ _ _ _ hab => by omega]
    exact sum_congr rfl fun γ _ => by rw [Nat.div_div_eq_div_mul]
  rw [hhalf_eq]
  refine sum_le_sum_of_subset_of_nonneg (fun δ hδ => ?_) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hδ
  have ⟨hγ1, hγ2⟩ := mem_Icc.mp hγ
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private theorem choose_le_universalTreeLB (h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Nat.choose (Nat.log 2 n + h) h ≤ universalTreeLB n h := by
  generalize hs : Nat.log 2 n + h = s
  induction s generalizing h n with
  | zero =>
    match h, n with
    | 0, _ + 1 => simp [universalTreeLB]
    | _, 0 => cases hn
    | _ + 1, _ => cases hs
  | succ s ih =>
    match h, n with
    | 0, _ + 1 => simp [universalTreeLB]
    | _, 0 => cases hn
    | _ + 1, 1 => simp [← hs, universalTreeLB_one]
    | h + 1, n + 2 =>
      have hn2 : 2 ≤ n + 2 := Nat.le_add_left 2 n
      have hlog := Nat.log_of_one_lt_of_le (by decide) hn2
      calc Nat.choose (s + 1) (h + 1)
          = Nat.choose s h + Nat.choose s (h + 1) := Nat.choose_succ_succ s h
        _ ≤ universalTreeLB (n + 2) h + universalTreeLB ((n + 2) / 2) (h + 1) :=
            Nat.add_le_add (ih h hn (Nat.succ.inj hs))
              (ih (h + 1) (Nat.div_pos hn2 (by decide))
                (Nat.succ.inj (by rwa [hlog, Nat.add_right_comm] at hs)))
        _ ≤ universalTreeLB (n + 2) (h + 1) := universalTreeLB_ge_add_half hn2 h

/-- Two-sided all-`(n, h)` binomial pincer (`C(⌊log₂ n⌋ + h, h) ≤ T.leafCount` for every
**unordered** `(n, h)`-universal tree `T`, matched from above by `jlTree n h` with
`≤ n * C(⌊log₂ n⌋ + h, h)`), quasipolynomial lower bound, and explicit superpolynomial barrier
`n ^ d < T.leafCount` for all `n ≥ 2 ^ (2 * d + 4)` on unordered `(n, n)`-universal trees
([JurdzinskiLazic2017], [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem universalTree_tight_quasipoly_pincer :
    (∀ {n h : ℕ} {T : OrdTree h}, 1 ≤ n → IsUnorderedUniversalTree n h T →
      Nat.choose (Nat.log 2 n + h) h ≤ T.leafCount) ∧
    (∀ {n h : ℕ}, 1 ≤ n →
      IsUniversalTree n h (jlTree n h) ∧
      (jlTree n h).leafCount ≤ n * Nat.choose (Nat.log 2 n + h) h) ∧
    (∀ {n h : ℕ} {T : OrdTree h}, 2 ≤ n → IsUnorderedUniversalTree n h T →
      ((Nat.log 2 n + h) / Nat.log 2 n) ^ Nat.log 2 n ≤ T.leafCount) ∧
    (∀ (d n : ℕ) (T : OrdTree n), 2 ^ (2 * d + 4) ≤ n → IsUnorderedUniversalTree n n T →
      n ^ d < T.leafCount) := by
  have hA : ∀ {n h : ℕ} {T : OrdTree h}, 1 ≤ n → IsUnorderedUniversalTree n h T →
      Nat.choose (Nat.log 2 n + h) h ≤ T.leafCount := fun {n h T} hn hT =>
    le_trans (choose_le_universalTreeLB h hn) (universalTreeLB_le_leafCount hT)
  have hB : ∀ {n h : ℕ} {T : OrdTree h}, 2 ≤ n → IsUnorderedUniversalTree n h T →
      ((Nat.log 2 n + h) / Nat.log 2 n) ^ Nat.log 2 n ≤ T.leafCount := by
    intro n h T hn hT
    let k := Nat.log 2 n
    let q := (k + h) / k
    have hk_pos : 0 < k := Nat.log_pos (by decide) hn
    have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_add_right k h) hk_pos
    calc q ^ k ≤ Nat.choose (q * k) k := by
            simpa only [Nat.choose_self, mul_one] using Nat.pow_mul_choose_le_choose_mul hq1 k k
      _ ≤ Nat.choose (k + h) k := Nat.choose_le_choose k (Nat.div_mul_le_self (k + h) k)
      _ = Nat.choose (k + h) h := Nat.choose_symm_add
      _ ≤ T.leafCount := hA (by omega) hT
  refine ⟨@hA, fun {n h} hn => ⟨(jlTree_isUniversalTree n h).2, jlTree_leafCount_le_choose hn h⟩,
    @hB, fun d n T hn hT => ?_⟩
  let k := Nat.log 2 n
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hk_ge : 2 * d + 4 ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hle_half : k ≤ 2 ^ (k - k / 2) := by
    have h1 : k - k / 2 - 1 < 2 ^ (k - k / 2 - 1) := Nat.lt_two_pow_self
    have hpow : 2 ^ (k - k / 2) = 2 * 2 ^ (k - k / 2 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hdiv_ge : 2 ^ (k / 2) ≤ (k + n) / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 ^ (k / 2) * k
        ≤ 2 ^ (k / 2) * 2 ^ (k - k / 2) := Nat.mul_le_mul_left _ hle_half
      _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]
      _ ≤ k + n := by omega
  have hexp_lt : (k + 1) * d < (k / 2) * k := by
    calc (k + 1) * d = d * k + d := by ring
      _ < d * k + 2 * k := Nat.add_lt_add_left (by omega) _
      _ = (d + 2) * k := by ring
      _ ≤ (k / 2) * k := Nat.mul_le_mul_right k (by omega)
  have h2_le_n : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 4)
    (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn)
  calc n ^ d ≤ (2 ^ (k + 1)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) d
    _ = 2 ^ ((k + 1) * d) := (pow_mul 2 (k + 1) d).symm
    _ < 2 ^ ((k / 2) * k) := Nat.pow_lt_pow_right (by decide) hexp_lt
    _ = (2 ^ (k / 2)) ^ k := pow_mul 2 (k / 2) k
    _ ≤ ((k + n) / k) ^ k := Nat.pow_le_pow_left hdiv_ge k
    _ ≤ T.leafCount := hB h2_le_n hT

end Cslib.Automata.Omega
