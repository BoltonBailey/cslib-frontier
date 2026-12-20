/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import CslibFrontier.Foundations.Data.Nat.PairIdx
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# Binary MSF Decision Trees, Bitmask Encodings, and Optimal Depth

Foundational comparison decision-tree infrastructure toward Theorem 5.8 of
[PettieRamachandran2002] (#8624), supporting Section 4.1 (p. 23) and Section 5.1 (pp. 25–26).
Defines binary comparison decision trees (`MSFTree`, `MSFDT`) for computing minimum spanning
forests (`Cslib.Multigraph.msf`) over edge-weight permutations, canonical bitmask-indexed simple
graphs (`maskEdgePairs`, `endsOfMask`), optimal comparison depth `optDepth`, complete normalized
trees (`MSFDT.padTo`), and the compilation `msfTreeOfFreeM` from any comparison-query algorithm
`FreeM (LEQuery (Fin e)) α`.

## Main definitions

* `Cslib.Query.MinimumSpanningForest.MSFTree`, `Cslib.Query.MinimumSpanningForest.MSFDT`:
  binary comparison decision trees over `Fin e` edges.
* `Cslib.Query.MinimumSpanningForest.MSFDT.Correct`: correctness against `Cslib.Multigraph.msf`
  for all edge-weight permutations.
* `Cslib.Query.MinimumSpanningForest.optDepth`: minimum worst-case comparison depth `T*(G)` of
  an MSF decision tree on a fixed multigraph `ends : Fin e → Sym2 (Fin n)`.
* `Cslib.Query.MinimumSpanningForest.maskEdgePairs`,
  `Cslib.Query.MinimumSpanningForest.endsOfMask`: canonical simple-graph encoding by edge-pair
  bitmasks.
* `Cslib.Query.MinimumSpanningForest.msfTreeOfFreeM`: compile a `FreeM (LEQuery (Fin e)) α`
  program into a decision tree evaluated under `Cslib.Query.LEQuery.keyOracle`.

## Main results

* `Cslib.Query.MinimumSpanningForest.exists_opt_msfDT`: existence of a depth-optimal MSF
  decision tree.
* `Cslib.Query.MinimumSpanningForest.exists_complete_correct_iff`: characterization of `optDepth`
  by complete decision trees of uniform depth.
* `Cslib.Query.MinimumSpanningForest.optDepth_le_of_freeM`: any comparison-query algorithm
  computing `Cslib.Multigraph.msf` with at most `D` queries yields `optDepth ends ≤ D`.
-/

public section

namespace Cslib.Query.MinimumSpanningForest

/-! ## Binary Decision Trees and Optimal Depth -/

/-- Binary comparison decision tree over `e` edges returning leaves of type `α`. -/
inductive MSFTree (e : ℕ) (α : Type) where
  /-- Leaf returning answer `ans`. -/
  | leaf (ans : α) : MSFTree e α
  /-- Internal node comparing edges `i` and `j`, branching on `w(i) < w(j)`. -/
  | node (i j : Fin e) (ltChild geChild : MSFTree e α) : MSFTree e α

/-- Binary MSF decision tree returning a spanning forest edge subset in `Fin e`. -/
abbrev MSFDT (e : ℕ) := MSFTree e (Finset (Fin e))

/-- Worst-case comparison depth of a decision tree. -/
@[expose] def MSFTree.depth {e : ℕ} {α : Type} : MSFTree e α → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + max l.depth r.depth

/-- Evaluate a decision tree on edge-weight permutation `p : Equiv.Perm (Fin e)`. -/
@[expose] def MSFTree.eval {e : ℕ} {α : Type} :
    MSFTree e α → Equiv.Perm (Fin e) → α
  | .leaf ans, _ => ans
  | .node i j l r, p => if (p i).val < (p j).val then l.eval p else r.eval p

/-- Map a leaf transformation across a decision tree without changing its comparisons. -/
@[expose] def MSFTree.mapLeaves {e : ℕ} {α β : Type} (f : α → β) :
    MSFTree e α → MSFTree e β
  | .leaf ans => .leaf (f ans)
  | .node i j l r => .node i j (l.mapLeaves f) (r.mapLeaves f)

@[simp]
theorem MSFTree.mapLeaves_depth {e : ℕ} {α β : Type} (f : α → β) (T : MSFTree e α) :
    (T.mapLeaves f).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ _ ihl ihr => simp [MSFTree.mapLeaves, MSFTree.depth, ihl, ihr]

@[simp]
theorem MSFTree.mapLeaves_eval {e : ℕ} {α β : Type} (f : α → β) (T : MSFTree e α)
    (p : Equiv.Perm (Fin e)) :
    (T.mapLeaves f).eval p = f (T.eval p) := by
  induction T with
  | leaf _ => rfl
  | node i j l r ihl ihr =>
    simp only [MSFTree.mapLeaves, MSFTree.eval]
    split_ifs <;> assumption

@[simp]
theorem MSFTree.mapLeaves_id {e : ℕ} {α : Type} (T : MSFTree e α) :
    T.mapLeaves id = T := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ _ ihl ihr => simp [MSFTree.mapLeaves, ihl, ihr]

/-- Lift edge comparisons of a decision tree along an edge index map `ι : Fin e₁ → Fin e₂`. -/
@[expose] def MSFTree.liftEmb {e₁ e₂ : ℕ} {α : Type} (ι : Fin e₁ → Fin e₂) :
    MSFTree e₁ α → MSFTree e₂ α
  | .leaf ans => .leaf ans
  | .node i j l r => .node (ι i) (ι j) (l.liftEmb ι) (r.liftEmb ι)

@[simp]
theorem MSFTree.liftEmb_depth {e₁ e₂ : ℕ} {α : Type} (ι : Fin e₁ → Fin e₂)
    (T : MSFTree e₁ α) : (T.liftEmb ι).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ _ ihl ihr => simp [MSFTree.liftEmb, MSFTree.depth, ihl, ihr]

theorem MSFTree.liftEmb_eval {e₁ e₂ : ℕ} {α : Type} (ι : Fin e₁ → Fin e₂)
    (T : MSFTree e₁ α) (p₁ : Equiv.Perm (Fin e₁)) (p₂ : Equiv.Perm (Fin e₂))
    (hord : ∀ a b : Fin e₁, (p₁ a).val < (p₁ b).val ↔ (p₂ (ι a)).val < (p₂ (ι b)).val) :
    (T.liftEmb ι).eval p₂ = T.eval p₁ := by
  induction T with
  | leaf _ => rfl
  | node a b l r ihl ihr =>
    simp only [MSFTree.liftEmb, MSFTree.eval, ← hord a b, ihl, ihr]

@[simp]
theorem MSFTree.liftEmb_id {e : ℕ} {α : Type} (T : MSFTree e α) :
    T.liftEmb id = T := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ _ ihl ihr => simp [MSFTree.liftEmb, ihl, ihr]

/-- Correctness of `T : MSFTree e α` computing `f : Equiv.Perm (Fin e) → α` on `P`. -/
def MSFTree.AgreesOn {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (P : Finset (Equiv.Perm (Fin e))) (T : MSFTree e α) : Prop :=
  ∀ p ∈ P, T.eval p = f p

theorem MSFTree.agreesOn_iff {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (P : Finset (Equiv.Perm (Fin e))) (T : MSFTree e α) :
    T.AgreesOn f P ↔ ∀ p ∈ P, T.eval p = f p := Iff.rfl

/-- Correctness of an MSF decision tree `T` for multigraph `ends : Fin e → Sym2 (Fin n)`:
on each `p`, `T.eval p` equals `Cslib.Multigraph.msf ends p Finset.univ`. -/
def MSFDT.Correct {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) (T : MSFDT e) : Prop :=
  ∀ p : Equiv.Perm (Fin e), T.eval p = Cslib.Multigraph.msf ends p Finset.univ

theorem MSFDT.correct_iff {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) (T : MSFDT e) :
    T.Correct ends ↔ ∀ p : Equiv.Perm (Fin e), T.eval p = Cslib.Multigraph.msf ends p Finset.univ :=
  Iff.rfl

/-- `Cslib.Multigraph.msf` depends on edge weights only through their strict order relation. -/
theorem msf_congr_lt {E V W₁ W₂ : Type*} [LinearOrder W₁] [LinearOrder W₂]
    (ends : E → Sym2 V) (w₁ : E → W₁) (w₂ : E → W₂) (S : Finset E)
    (h : ∀ a b, w₁ a < w₁ b ↔ w₂ a < w₂ b) :
    Cslib.Multigraph.msf ends w₁ S = Cslib.Multigraph.msf ends w₂ S := by
  classical
  ext e
  induction he : ends e using Sym2.ind with
  | _ a b => simp only [Cslib.Multigraph.mem_msf_iff _ he, h]

private noncomputable def orderRank {e : ℕ} {W : Type*} [LinearOrder W]
    (w : Fin e → W) (i : Fin e) : Fin e :=
  letI := Classical.propDecidable
  ⟨(Finset.univ.filter fun j : Fin e => w j < w i).card, by
    have hss : Finset.univ.filter (fun j : Fin e => w j < w i) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨i, Finset.mem_univ i, by simp⟩
    simpa using Finset.card_lt_card hss⟩

private theorem orderRank_lt_iff {e : ℕ} {W : Type*} [LinearOrder W]
    (w : Fin e → W) (hw : Function.Injective w) (a b : Fin e) :
    orderRank w a < orderRank w b ↔ w a < w b := by
  let _ := Classical.propDecidable
  have hlt : ∀ {x y : Fin e}, w x < w y → orderRank w x < orderRank w y := fun {x y} hxy =>
    Fin.lt_def.mpr <| Finset.card_lt_card <| (Finset.ssubset_iff_of_subset
      (s₁ := Finset.univ.filter fun j => w j < w x) (s₂ := Finset.univ.filter fun j => w j < w y)
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hj).2 hxy⟩).mpr ⟨x, by simp [hxy], by simp⟩
  exact ⟨fun h => (lt_trichotomy (w a) (w b)).elim id fun h' =>
    h'.elim (fun heq => absurd h (hw heq ▸ lt_irrefl _)) fun hba => absurd (hlt hba) (lt_asymm h),
    hlt⟩

/-- Order-preserving rank permutation induced by an injective weight function `w : Fin e → W`. -/
noncomputable def orderPerm {e : ℕ} {W : Type*} [LinearOrder W]
    (w : Fin e → W) (hw : Function.Injective w) : Equiv.Perm (Fin e) :=
  Equiv.ofBijective (orderRank w) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab =>
    by
    rcases lt_trichotomy (w a) (w b) with hlt | heq | hlt
    · exact absurd ((orderRank_lt_iff w hw a b).mpr hlt) (hab ▸ lt_irrefl _)
    · exact hw heq
    · exact absurd ((orderRank_lt_iff w hw b a).mpr hlt) (hab ▸ lt_irrefl _), rfl⟩)

theorem orderPerm_lt_iff {e : ℕ} {W : Type*} [LinearOrder W]
    (w : Fin e → W) (hw : Function.Injective w) (a b : Fin e) :
    orderPerm w hw a < orderPerm w hw b ↔ w a < w b := by
  simpa only [orderPerm, Equiv.ofBijective_apply] using orderRank_lt_iff w hw a b

/-! ## Bitmask Encoding of Edge Subsets -/

/-- Bitmask `∑ i ∈ S, 2 ^ i.val` encoding `S : Finset (Fin e)` as a natural number `< 2 ^ e`. -/
@[expose] def maskOfFinset {e : ℕ} (S : Finset (Fin e)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private theorem testBit_two_pow_add_of_false {i s : ℕ} (hs : s.testBit i = false) (k : ℕ) :
    (2 ^ i + s).testBit k = (decide (i = k) || s.testBit k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hs ⊢
  rcases lt_trichotomy k i with hki | rfl | hik
  · obtain ⟨d, rfl⟩ : ∃ d, i = k + (d + 1) := ⟨i - k - 1, by omega⟩
    rw [pow_add, pow_succ, Nat.mul_add_div (Nat.two_pow_pos k),
      show (2 ^ d * 2 + s / 2 ^ k) % 2 = (s / 2 ^ k) % 2 by omega]
    simp
  · rw [Nat.add_div_left _ (Nat.two_pow_pos k)]
    simp only [decide_true, Bool.true_or, decide_eq_true_eq]
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
    have hdiv : (2 ^ i + s) / 2 ^ (i + (d + 1)) = s / 2 ^ (i + (d + 1)) := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_div_left _ (Nat.two_pow_pos i), pow_succ', ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [hdiv]
    simp

theorem testBit_maskOfFinset {e : ℕ} (S : Finset (Fin e)) (k : ℕ) :
    (maskOfFinset S).testBit k = decide (∃ h : k < e, ⟨k, h⟩ ∈ S) := by
  induction S using Finset.cons_induction generalizing k with
  | empty => simp [maskOfFinset]
  | cons i S hi ih =>
    rw [maskOfFinset, Finset.sum_cons, ← maskOfFinset,
      testBit_two_pow_add_of_false (by simpa [hi] using ih i.val), ih]
    by_cases hk : k < e
    · by_cases hik : i.val = k
      · subst hik
        simp [Fin.eta]
      · simp [hk, hik, Fin.ext_iff, Ne.symm hik]
    · simp [hk, show i.val ≠ k by omega]

theorem maskOfFinset_lt {e : ℕ} (S : Finset (Fin e)) : maskOfFinset S < 2 ^ e := by
  have hsum : ∀ n, ∑ i : Fin n, 2 ^ i.val < 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, pow_succ, mul_two]
      exact Nat.add_lt_add_right ih _
  have hle : maskOfFinset S ≤ ∑ i : Fin e, 2 ^ i.val := by
    rw [maskOfFinset, ← Finset.sum_sdiff (Finset.subset_univ S)]
    exact Nat.le_add_left _ _
  exact hle.trans_lt (hsum e)

/-! ## Pair Indexing and Canonical Enumeration of Unordered Pairs -/

/-- Canonical ordered list of all `(a, b) : Fin r × Fin r` with `a.val < b.val`, ordered by
`Nat.pairIdx a.val b.val`. -/
@[expose] def allPairs (r : ℕ) : List (Fin r × Fin r) :=
  (List.finRange r).flatMap fun b => (List.finRange b.val).map fun a => (⟨a.val, by omega⟩, b)

private theorem allPairs_prefix_sum : ∀ (r k : ℕ), k ≤ r →
    (((List.finRange r).take k).map
      (fun b : Fin r => ((List.finRange b.val).map fun a =>
        ((⟨a.val, by omega⟩ : Fin r), b)).length)).sum = k.choose 2
  | r, 0, _ => by simp
  | r, k + 1, hk => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      allPairs_prefix_sum r k (by omega), List.length_map, List.length_finRange,
      List.getElem_finRange, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rfl

theorem length_allPairs (r : ℕ) : (allPairs r).length = r.choose 2 := by
  simpa [allPairs, List.length_flatMap] using allPairs_prefix_sum r r le_rfl

theorem getElem_allPairs_pairIdx {r : ℕ} {a b : Fin r} (hab : a.val < b.val) :
    (allPairs r)[Nat.pairIdx a.val b.val]'(by
      rw [length_allPairs]; exact Nat.pairIdx_lt_choose_two hab b.isLt) = (a, b) := by
  let rowFn : Fin r → List (Fin r × Fin r) := fun b =>
    (List.finRange b.val).map fun a => (⟨a.val, by omega⟩, b)
  have hflat : allPairs r = ((List.finRange r).take b.val).flatMap rowFn ++
      (rowFn b ++ ((List.finRange r).drop (b.val + 1)).flatMap rowFn) := by
    have hsplit : List.finRange r =
        (List.finRange r).take b.val ++ b :: (List.finRange r).drop (b.val + 1) := by
      have h := List.take_append_drop b.val (List.finRange r)
      rw [← List.getElem_cons_drop (by simp : b.val < (List.finRange r).length)] at h
      simpa [List.getElem_finRange] using h.symm
    change (List.finRange r).flatMap rowFn = _
    conv_lhs => rw [hsplit]
    simp [List.flatMap_append]
  have hidx : Nat.pairIdx a.val b.val =
      (((List.finRange r).take b.val).flatMap rowFn).length + a.val := by
    rw [List.length_flatMap, allPairs_prefix_sum r b.val b.isLt.le, Nat.choose_two_right]
  rw [List.getElem_of_eq hflat, List.getElem_append_right (by omega),
    List.getElem_append_left (by simp [hidx, rowFn, hab])]
  simp [hidx, rowFn, List.getElem_map, List.getElem_finRange]

theorem mem_allPairs_iff {r : ℕ} {a b : Fin r} :
    (a, b) ∈ allPairs r ↔ a.val < b.val :=
  ⟨fun h => by
      simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
        Prod.mk.injEq] at h
      obtain ⟨_, a', ha', rfl⟩ := h
      exact ha' ▸ a'.isLt,
    fun hab => getElem_allPairs_pairIdx hab ▸ List.getElem_mem _⟩

theorem allPairs_lt {r : ℕ} {p : Fin r × Fin r} (hp : p ∈ allPairs r) : p.1.val < p.2.val :=
  mem_allPairs_iff.mp hp

theorem nodup_allPairs (r : ℕ) : (allPairs r).Nodup := by
  rw [allPairs, List.nodup_flatMap]
  refine ⟨fun b _ => (List.nodup_finRange b.val).map fun _ _ h =>
      Fin.ext (congrArg (fun p : Fin r × Fin r => p.1.val) h),
    List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx1 hx2 => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
  obtain ⟨_, _, heq⟩ := List.mem_map.mp hx2
  exact Nat.ne_of_gt hij
    (by simpa [List.getElem_finRange] using congrArg (fun p : Fin r × Fin r => p.2.val) heq)

theorem pairIdx_getElem_allPairs {r k : ℕ} (hk : k < (allPairs r).length) :
    Nat.pairIdx ((allPairs r)[k]).1.val ((allPairs r)[k]).2.val = k :=
  ((nodup_allPairs r).getElem_inj_iff
    (i := Nat.pairIdx ((allPairs r)[k]).1.val ((allPairs r)[k]).2.val) (j := k)
    (hi := (length_allPairs r).symm ▸ Nat.pairIdx_lt_choose_two (allPairs_lt (List.getElem_mem hk))
      ((allPairs r)[k]).2.isLt)).mp (getElem_allPairs_pairIdx (allPairs_lt (List.getElem_mem hk)))

/-! ## Canonical Bitmask Simple Graphs -/

/-- Edge pairs of the canonical simple graph on `r` vertices encoded by bitmask `mask`. -/
@[expose] def maskEdgePairs (r mask : ℕ) : List (Fin r × Fin r) :=
  ((allPairs r).zipIdx.filter fun p => mask.testBit p.2).map Prod.fst

/-- Canonical simple multigraph on `r` vertices whose edge list corresponds to bitmask `mask`. -/
@[expose] def endsOfMask (r mask : ℕ) : Fin (maskEdgePairs r mask).length → Sym2 (Fin r) :=
  fun i => s((maskEdgePairs r mask)[i].1, (maskEdgePairs r mask)[i].2)

/-- Predicate asserting `ends : Fin e → Sym2 (Fin n)` defines a simple graph (no self-loops
and no parallel edges). -/
def IsSimple {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) : Prop :=
  (∀ i : Fin e, ¬ (ends i).IsDiag) ∧ Function.Injective ends

theorem isSimple_iff {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) :
    IsSimple ends ↔ (∀ i : Fin e, ¬ (ends i).IsDiag) ∧ Function.Injective ends := Iff.rfl

theorem maskEdgePairs_zero (r : ℕ) : maskEdgePairs r 0 = [] := by
  simp [maskEdgePairs]

theorem maskEdgePairs_nodup (r mask : ℕ) : (maskEdgePairs r mask).Nodup := by
  have hfst : ((allPairs r).zipIdx.map Prod.fst) = allPairs r :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  exact (hfst ▸ (List.filter_sublist.map Prod.fst)).nodup (nodup_allPairs r)

theorem length_maskEdgePairs (r mask : ℕ) :
    (maskEdgePairs r mask).length =
      ((Finset.range (r.choose 2)).filter fun j => mask.testBit j).card := by
  have hsnd : (allPairs r).zipIdx.map Prod.snd = List.range (r.choose 2) :=
    List.ext_getElem (by simp [length_allPairs]) fun i _ _ => by simp
  have hlen : (maskEdgePairs r mask).length =
      ((List.range (r.choose 2)).filter fun j => mask.testBit j).length := by
    rw [← hsnd, List.filter_map]
    simp [maskEdgePairs, Function.comp_def]
  rw [hlen, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact congrArg Finset.card (Finset.ext fun j => by simp)

theorem mem_maskEdgePairs_iff {r mask : ℕ} {p : Fin r × Fin r} :
    p ∈ maskEdgePairs r mask ↔
      p.1.val < p.2.val ∧ mask.testBit (Nat.pairIdx p.1.val p.2.val) = true := by
  simp only [maskEdgePairs, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨a, k⟩, ⟨hmem, htb⟩, rfl⟩
    obtain ⟨_, hk, ha⟩ := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hk ha
    rw [ha]
    exact ⟨allPairs_lt (List.getElem_mem hk), by rwa [pairIdx_getElem_allPairs hk]⟩
  · rintro ⟨hlt, htb⟩
    have hj : Nat.pairIdx p.1.val p.2.val < (allPairs r).length :=
      (length_allPairs r).symm ▸ Nat.pairIdx_lt_choose_two hlt p.2.isLt
    refine ⟨(p, Nat.pairIdx p.1.val p.2.val), ⟨?_, htb⟩, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨Nat.pairIdx p.1.val p.2.val, by simpa using hj, by simp [getElem_allPairs_pairIdx hlt]⟩

theorem maskEdgePairs_cast {r₁ r₂ mask : ℕ} (hrr : r₁ ≤ r₂)
    (hmask : mask < 2 ^ r₁.choose 2) :
    maskEdgePairs r₂ mask =
      (maskEdgePairs r₁ mask).map (Prod.map (Fin.castLE hrr) (Fin.castLE hrr)) := by
  let f := Prod.map (Fin.castLE hrr) (Fin.castLE hrr)
  have htake : (allPairs r₂).take (r₁.choose 2) = (allPairs r₁).map f :=
    List.ext_getElem
      (by simp [length_allPairs, Nat.min_eq_left (Nat.choose_le_choose 2 hrr)]) fun k _ hk2 => by
      have hk : k < (allPairs r₁).length := by simpa using hk2
      simpa [f, Prod.map, pairIdx_getElem_allPairs hk] using
        getElem_allPairs_pairIdx (r := r₂) (a := Fin.castLE hrr (allPairs r₁)[k].1)
          (b := Fin.castLE hrr (allPairs r₁)[k].2) (allPairs_lt (List.getElem_mem hk))
  have hdrop_nil : (((allPairs r₂).drop (r₁.choose 2)).zipIdx (r₁.choose 2)).filter
      (fun p => mask.testBit p.2) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by
      simp [Nat.testBit_eq_false_of_lt
        (hmask.trans_le (Nat.pow_le_pow_right (by omega) (List.mem_zipIdx hp).1))]
  unfold maskEdgePairs
  rw [← List.take_append_drop (r₁.choose 2) (allPairs r₂), htake, List.zipIdx_append,
    List.length_map, length_allPairs, Nat.zero_add, List.filter_append, hdrop_nil,
    List.append_nil, List.zipIdx_map, List.filter_map, List.map_map, List.map_map]
  rfl

theorem endsOfMask_isSimple (r mask : ℕ) : IsSimple (endsOfMask r mask) := by
  have hlt (i : Fin (maskEdgePairs r mask).length) :
      (maskEdgePairs r mask)[i].1.val < (maskEdgePairs r mask)[i].2.val :=
    (mem_maskEdgePairs_iff.mp (List.getElem_mem i.isLt)).1
  refine ⟨fun i h => Nat.ne_of_lt (hlt i) (congrArg Fin.val (Sym2.mk_isDiag_iff.mp h)),
    fun i₁ i₂ he => ?_⟩
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((maskEdgePairs_nodup r mask).getElem_inj_iff.mp (Prod.ext h1 h2))
  · have hlt1 := hlt i₁
    have hlt2 := hlt i₂
    rw [congrArg Fin.val h1, congrArg Fin.val h2] at hlt1
    omega

/-! ## Existence and Optimality of MSF Decision Trees -/

private theorem perm_eq_of_forall_lt {e : ℕ} {p q : Equiv.Perm (Fin e)}
    (h : ∀ a b : Fin e, a.val < b.val → ((p a).val < (p b).val ↔ (q a).val < (q b).val)) :
    p = q := by
  have hsm : ∀ {r s : Equiv.Perm (Fin e)},
      (∀ a b : Fin e, a.val < b.val → ((r a).val < (r b).val ↔ (s a).val < (s b).val)) →
      StrictMono (r.symm.trans s) := fun {r s} hrs x y hxy => by
    have hne : r.symm x ≠ r.symm y := fun he => (ne_of_lt hxy) (r.symm.injective he)
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact (hrs _ _ hab).mp (by simpa using hxy)
    · exact lt_of_le_of_ne (not_lt.mp (mt (hrs _ _ hba).mpr (by simpa using not_lt.mpr hxy.le)))
        fun he => hne (s.injective he)
  exact Equiv.ext fun i => le_antisymm
    (by simpa using (hsm h).id_le (p i))
    (by simpa using (hsm fun a b hab => (h a b hab).symm).id_le (q i))

private def buildTreeOfPairs {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (defaultAns : α) : List (Fin e × Fin e) → List (Equiv.Perm (Fin e)) → MSFTree e α
  | _, [] => .leaf defaultAns
  | [], q :: _ => .leaf (f q)
  | (a, b) :: rest, ps =>
    .node a b
      (buildTreeOfPairs f defaultAns rest (ps.filter fun q => decide ((q a).val < (q b).val)))
      (buildTreeOfPairs f defaultAns rest (ps.filter fun q => !decide ((q a).val < (q b).val)))

private theorem buildTreeOfPairs_depth_le {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (d0 : α) (pairs : List (Fin e × Fin e)) (ps : List (Equiv.Perm (Fin e))) :
    (buildTreeOfPairs f d0 pairs ps).depth ≤ pairs.length := by
  induction pairs generalizing ps with
  | nil => cases ps <;> simp [buildTreeOfPairs, MSFTree.depth]
  | cons p rest ih =>
    cases ps with
    | nil => simp [buildTreeOfPairs, MSFTree.depth]
    | cons q qs =>
      simp only [buildTreeOfPairs, MSFTree.depth, List.length_cons]
      have h1 := ih ((q :: qs).filter fun r => decide ((r p.1).val < (r p.2).val))
      have h2 := ih ((q :: qs).filter fun r => !decide ((r p.1).val < (r p.2).val))
      omega

private theorem buildTreeOfPairs_eval {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (d0 : α) (pairs : List (Fin e × Fin e)) (ps : List (Equiv.Perm (Fin e)))
    (p : Equiv.Perm (Fin e)) (hp : p ∈ ps)
    (hinv : ∀ a b : Fin e, a.val < b.val → (a, b) ∈ pairs ∨
      ∀ q ∈ ps, ((q a).val < (q b).val ↔ (p a).val < (p b).val)) :
    (buildTreeOfPairs f d0 pairs ps).eval p = f p := by
  induction pairs generalizing ps with
  | nil =>
    cases ps with
    | nil => simp at hp
    | cons q qs =>
      simp [buildTreeOfPairs, MSFTree.eval, perm_eq_of_forall_lt fun a b hab =>
        (hinv a b hab).resolve_left (by simp) q List.mem_cons_self]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    cases ps with
    | nil => simp at hp
    | cons q qs =>
      have hstep (pred : Equiv.Perm (Fin e) → Bool) (hpp : pred p = true)
          (hpr : ∀ r, pred r = true → ((r a).val < (r b).val ↔ (p a).val < (p b).val)) :
          (buildTreeOfPairs f d0 rest ((q :: qs).filter pred)).eval p = f p :=
        ih _ (List.mem_filter.mpr ⟨hp, hpp⟩) fun x y hxy =>
          if hxyeq : (x, y) = (a, b) then
            .inr fun r hr => (Prod.mk.inj hxyeq).1 ▸ (Prod.mk.inj hxyeq).2 ▸
              hpr r (List.mem_filter.mp hr).2
          else (hinv x y hxy).imp (fun hm => (List.mem_cons.mp hm).resolve_left hxyeq)
            fun ha r hr => ha r (List.mem_filter.mp hr).1
      simp only [buildTreeOfPairs, MSFTree.eval]
      split_ifs with hlt
      · exact hstep _ (decide_eq_true hlt) fun r hr => by simp [hlt, of_decide_eq_true hr]
      · exact hstep _ (by simp [hlt]) fun r hr => by
          simp [hlt, show ¬ (r a).val < (r b).val by simpa using hr]

theorem exists_correct_msfTree {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (P : Finset (Equiv.Perm (Fin e))) :
    ∃ T : MSFTree e α, T.AgreesOn f P ∧ T.depth ≤ e.choose 2 := by
  classical
  let T := buildTreeOfPairs f (f (Equiv.refl _)) (allPairs e) (Finset.univ.toList)
  refine ⟨T, fun p _ => ?_, ?_⟩
  · refine buildTreeOfPairs_eval f (f (Equiv.refl _)) (allPairs e) _ p
      (Finset.mem_toList.mpr (Finset.mem_univ p)) fun x y hxy => .inl (mem_allPairs_iff.mpr hxy)
  · have hd := buildTreeOfPairs_depth_le f (f (Equiv.refl _)) (allPairs e) (Finset.univ.toList)
    rwa [length_allPairs] at hd

theorem exists_correct_msfDT {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) :
    ∃ T : MSFDT e, T.Correct ends ∧ T.depth ≤ e.choose 2 := by
  obtain ⟨T, hAg, hd⟩ :=
    exists_correct_msfTree (fun p => Cslib.Multigraph.msf ends p Finset.univ) Finset.univ
  exact ⟨T, fun p => hAg p (Finset.mem_univ p), hd⟩

/-- Minimum worst-case comparison depth of a decision tree computing `f` on subset `P`. -/
noncomputable def optDepthOn {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (P : Finset (Equiv.Perm (Fin e))) : ℕ :=
  letI := Classical.propDecidable
  Nat.find (⟨e.choose 2, exists_correct_msfTree f P⟩ :
    ∃ d, ∃ T : MSFTree e α, T.AgreesOn f P ∧ T.depth ≤ d)

theorem exists_opt_msfTree {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    (P : Finset (Equiv.Perm (Fin e))) :
    ∃ T : MSFTree e α, T.AgreesOn f P ∧ T.depth = optDepthOn f P := by
  classical
  have hspec := Nat.find_spec (⟨e.choose 2, exists_correct_msfTree f P⟩ :
    ∃ d, ∃ T : MSFTree e α, T.AgreesOn f P ∧ T.depth ≤ d)
  obtain ⟨T, hAg, hle⟩ := hspec
  exact ⟨T, hAg, le_antisymm hle (Nat.find_min' _ ⟨T, hAg, le_rfl⟩)⟩

theorem optDepthOn_le_of_agrees {e : ℕ} {α : Type} {f : Equiv.Perm (Fin e) → α}
    {P : Finset (Equiv.Perm (Fin e))} {T : MSFTree e α} (h : T.AgreesOn f P) :
    optDepthOn f P ≤ T.depth := by
  classical
  exact Nat.find_le ⟨T, h, le_rfl⟩

theorem optDepthOn_mono {e : ℕ} {α : Type} (f : Equiv.Perm (Fin e) → α)
    {P₁ P₂ : Finset (Equiv.Perm (Fin e))} (h : P₁ ⊆ P₂) :
    optDepthOn f P₁ ≤ optDepthOn f P₂ := by
  obtain ⟨T, hAg, hd⟩ := exists_opt_msfTree f P₂
  exact (optDepthOn_le_of_agrees fun p hp => hAg p (h hp)).trans hd.le

/-- Optimal comparison decision-tree depth `T*(G)` for multigraph `ends : Fin e → Sym2 (Fin n)`. -/
noncomputable def optDepth {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) : ℕ :=
  optDepthOn (fun p => Cslib.Multigraph.msf ends p Finset.univ) Finset.univ

theorem optDepth_eq_optDepthOn {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) :
    optDepth ends = optDepthOn (fun p => Cslib.Multigraph.msf ends p Finset.univ) Finset.univ := by
  rfl

theorem exists_opt_msfDT {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) :
    ∃ T : MSFDT e, T.Correct ends ∧ T.depth = optDepth ends := by
  obtain ⟨T, hAg, hd⟩ :=
    exists_opt_msfTree (fun p => Cslib.Multigraph.msf ends p Finset.univ) Finset.univ
  exact ⟨T, fun p => hAg p (Finset.mem_univ p), hd⟩

theorem optDepth_le_of_correct {e n : ℕ} {ends : Fin e → Sym2 (Fin n)} {T : MSFDT e}
    (h : T.Correct ends) : optDepth ends ≤ T.depth :=
  optDepthOn_le_of_agrees fun p _ => h p

theorem optDepth_le_pairs {e n : ℕ} (ends : Fin e → Sym2 (Fin n)) :
    optDepth ends ≤ e.choose 2 := by
  obtain ⟨T, hT, hd⟩ := exists_correct_msfDT ends
  exact (optDepth_le_of_correct hT).trans hd

theorem optDepth_eq_zero_of_le_one {e n : ℕ} (he : e ≤ 1) (ends : Fin e → Sym2 (Fin n)) :
    optDepth ends = 0 := by
  have hsub : Subsingleton (Equiv.Perm (Fin e)) :=
    ⟨fun _ _ => perm_eq_of_forall_lt fun _ y _ => absurd y.isLt (by omega)⟩
  refine Nat.eq_zero_of_le_zero (optDepth_le_of_correct
    (T := .leaf (Cslib.Multigraph.msf ends (Equiv.refl _) Finset.univ)) fun p => ?_)
  rw [Subsingleton.elim p (Equiv.refl _)]
  rfl

/-! ## Complete Binary Trees (`IsComplete` and `padTo`) -/

/-- Complete binary decision tree of uniform depth `d` with ordered distinct comparisons `i < j`. -/
def MSFTree.IsComplete {e : ℕ} {α : Type} : ℕ → MSFTree e α → Prop
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ _ _ => False
  | d + 1, .node i j l r => i.val < j.val ∧ l.IsComplete d ∧ r.IsComplete d

/-- Characterization of `MSFTree.IsComplete` at a leaf of depth `0`. -/
@[simp] theorem MSFTree.isComplete_leaf {e : ℕ} {α : Type} {ans : α} :
    (MSFTree.leaf ans : MSFTree e α).IsComplete 0 :=
  trivial

/-- Characterization of `MSFTree.IsComplete` at depth `0` on an internal node. -/
@[simp] theorem MSFTree.isComplete_zero_node {e : ℕ} {α : Type} {i j : Fin e}
    {l r : MSFTree e α} :
    ¬ (MSFTree.node i j l r).IsComplete 0 :=
  not_false

/-- Characterization of `MSFTree.IsComplete` at positive depth on a leaf. -/
@[simp] theorem MSFTree.isComplete_succ_leaf {e d : ℕ} {α : Type} {ans : α} :
    ¬ (MSFTree.leaf ans : MSFTree e α).IsComplete (d + 1) :=
  not_false

/-- Characterization of `MSFTree.IsComplete` at depth `d + 1` on an internal node. -/
@[simp] theorem MSFTree.isComplete_node {e d : ℕ} {α : Type} {i j : Fin e}
    {l r : MSFTree e α} :
    (MSFTree.node i j l r).IsComplete (d + 1) ↔
      i.val < j.val ∧ l.IsComplete d ∧ r.IsComplete d :=
  Iff.rfl

theorem MSFTree.depth_of_isComplete {e : ℕ} {α : Type} :
    ∀ {d : ℕ} {T : MSFTree e α}, T.IsComplete d → T.depth = d
  | 0, .leaf _, _ => rfl
  | 0, .node _ _ _ _, h => False.elim h
  | _ + 1, .leaf _, h => False.elim h
  | d + 1, .node _ _ l r, ⟨_, hl, hr⟩ => by
    simp only [MSFTree.depth, depth_of_isComplete hl, depth_of_isComplete hr, max_self]
    omega

private def MSFTree.norm {e : ℕ} {α : Type} : MSFTree e α → MSFTree e α
  | .leaf a => .leaf a
  | .node i j l r =>
    if i.val < j.val then .node i j l.norm r.norm
    else if j.val < i.val then .node j i r.norm l.norm
    else r.norm

private def MSFTree.Ordered {e : ℕ} {α : Type} : MSFTree e α → Prop
  | .leaf _ => True
  | .node i j l r => i.val < j.val ∧ l.Ordered ∧ r.Ordered

private theorem MSFTree.norm_ordered {e : ℕ} {α : Type} (T : MSFTree e α) : T.norm.Ordered := by
  induction T with
  | leaf _ => trivial
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.norm]
    split_ifs with h1 h2
    · exact ⟨h1, ihl, ihr⟩
    · exact ⟨h2, ihr, ihl⟩
    · exact ihr

private theorem MSFTree.norm_depth_le {e : ℕ} {α : Type} (T : MSFTree e α) :
    T.norm.depth ≤ T.depth := by
  induction T with
  | leaf _ => rfl
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.norm]
    split_ifs <;> simp only [MSFTree.depth] <;> omega

private theorem MSFTree.norm_eval {e : ℕ} {α : Type} (T : MSFTree e α)
    (p : Equiv.Perm (Fin e)) :
    T.norm.eval p = T.eval p := by
  induction T with
  | leaf _ => rfl
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.norm]
    split_ifs with h1 h2
    · simp only [MSFTree.eval, ihl, ihr]
    · have hne : (p i).val ≠ (p j).val := fun h =>
        Nat.ne_of_lt h2 (congrArg Fin.val (p.injective (Fin.ext h)).symm)
      simp only [MSFTree.eval, ihl, ihr]
      split_ifs <;> first | rfl | omega
    · obtain rfl : i = j := Fin.ext (by omega)
      simpa only [MSFTree.eval, Nat.lt_irrefl, ↓reduceIte] using ihr

private def dummyTree {e : ℕ} (he : 2 ≤ e) {α : Type} (ans : α) : ℕ → MSFTree e α
  | 0 => .leaf ans
  | d + 1 => .node ⟨0, by omega⟩ ⟨1, by omega⟩ (dummyTree he ans d) (dummyTree he ans d)

private theorem dummyTree_isComplete {e : ℕ} (he : 2 ≤ e) {α : Type} (ans : α) (d : ℕ) :
    (dummyTree he ans d).IsComplete d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨by dsimp only; omega, ih, ih⟩

private theorem dummyTree_eval {e : ℕ} (he : 2 ≤ e) {α : Type} (ans : α) (d : ℕ)
    (p : Equiv.Perm (Fin e)) :
    (dummyTree he ans d).eval p = ans := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [dummyTree, MSFTree.eval]
    split_ifs <;> exact ih

private def padOrdered {e : ℕ} (he : 2 ≤ e) {α : Type} :
    ℕ → MSFTree e α → MSFTree e α
  | 0, .leaf a => .leaf a
  | d + 1, .leaf a => dummyTree he a (d + 1)
  | 0, .node _ _ l _ => padOrdered he 0 l
  | d + 1, .node i j l r => .node i j (padOrdered he d l) (padOrdered he d r)

private theorem padOrdered_isComplete {e : ℕ} (he : 2 ≤ e) {α : Type} :
    ∀ (d : ℕ) (T : MSFTree e α), T.Ordered → T.depth ≤ d → (padOrdered he d T).IsComplete d
  | 0, .leaf _, _, _ => trivial
  | d + 1, .leaf a, _, _ => dummyTree_isComplete he a (d + 1)
  | 0, .node _ _ _ _, _, hd => by simp [MSFTree.depth] at hd
  | d + 1, .node i j l r, ⟨hij, hl, hr⟩, hd => by
    simp only [MSFTree.depth] at hd
    exact ⟨hij, padOrdered_isComplete he d l hl (by omega),
      padOrdered_isComplete he d r hr (by omega)⟩

private theorem padOrdered_eval {e : ℕ} (he : 2 ≤ e) {α : Type} (p : Equiv.Perm (Fin e)) :
    ∀ (d : ℕ) (T : MSFTree e α), T.depth ≤ d → (padOrdered he d T).eval p = T.eval p
  | 0, .leaf _, _ => rfl
  | d + 1, .leaf a, _ => dummyTree_eval he a (d + 1) p
  | 0, .node _ _ _ _, hd => by simp [MSFTree.depth] at hd
  | d + 1, .node i j l r, hd => by
    simp only [MSFTree.depth] at hd
    dsimp only [padOrdered, MSFTree.eval]
    split_ifs <;> exact padOrdered_eval he p d _ (by omega)

/-- Normalize and pad `T` into a complete decision tree of uniform depth `d`. -/
def MSFDT.padTo {e : ℕ} (he : 2 ≤ e) (d : ℕ) (T : MSFDT e) : MSFDT e :=
  padOrdered he d T.norm

theorem MSFDT.padTo_isComplete {e : ℕ} (he : 2 ≤ e) (d : ℕ) (T : MSFDT e)
    (hle : T.depth ≤ d) : (T.padTo he d).IsComplete d :=
  padOrdered_isComplete he d T.norm T.norm_ordered (T.norm_depth_le.trans hle)

theorem MSFDT.padTo_eval {e : ℕ} (he : 2 ≤ e) (d : ℕ) (T : MSFDT e)
    (hle : T.depth ≤ d) (p : Equiv.Perm (Fin e)) :
    (T.padTo he d).eval p = T.eval p := by
  rw [MSFDT.padTo, padOrdered_eval he p d T.norm (T.norm_depth_le.trans hle), T.norm_eval]

theorem exists_complete_correct_iff {e n : ℕ} (he : 2 ≤ e)
    (ends : Fin e → Sym2 (Fin n)) (d : ℕ) :
    (∃ T : MSFDT e, T.IsComplete d ∧ T.Correct ends) ↔ optDepth ends ≤ d :=
  ⟨fun ⟨_, hcomp, hcorr⟩ => MSFTree.depth_of_isComplete hcomp ▸ optDepth_le_of_correct hcorr,
    fun hle => let ⟨T, hcorr, hd⟩ := exists_opt_msfDT ends
      ⟨T.padTo he d, T.padTo_isComplete he d (hd ▸ hle),
        fun p => (T.padTo_eval he d (hd ▸ hle) p).trans (hcorr p)⟩⟩

/-! ## Compiling `FreeM (LEQuery (Fin e)) α` Programs to Decision Trees -/

private def permFilterLt {e : ℕ} (P : Finset (Equiv.Perm (Fin e))) (a b : Fin e) :
    Finset (Equiv.Perm (Fin e)) :=
  P.filter fun p => (p a).val < (p b).val

private def permFilterGe {e : ℕ} (P : Finset (Equiv.Perm (Fin e))) (a b : Fin e) :
    Finset (Equiv.Perm (Fin e)) :=
  P.filter fun p => ¬ ((p a).val < (p b).val)

private theorem keyOracle_perm_iff {e : ℕ} (p : Equiv.Perm (Fin e)) {a b : Fin e} (hab : a ≠ b) :
    LEQuery.keyOracle p (.le a b) = decide ((p a).val < (p b).val) := by
  simp only [LEQuery.keyOracle_le, decide_eq_decide]
  have hne : (p a).val ≠ (p b).val := fun h => hab (p.injective (Fin.ext h))
  change (p a).val ≤ (p b).val ↔ (p a).val < (p b).val
  omega

/-- Compile a comparison-query algorithm `prog : FreeM (LEQuery (Fin e)) α` into a
binary decision tree `MSFTree e α` specialized to feasible permutation set `P`. -/
noncomputable def msfTreeOfFreeM {e : ℕ} {α : Type}
    (P : Finset (Equiv.Perm (Fin e))) :
    FreeM (LEQuery (Fin e)) α → MSFTree e α
  | .pure ans => .leaf ans
  | .liftBind op cont =>
    match op, cont with
    | .le a b, cont =>
      if a = b then
        msfTreeOfFreeM P (cont true)
      else
        let Pl := permFilterLt P a b
        let Pr := permFilterGe P a b
        if Pl = ∅ then
          msfTreeOfFreeM P (cont false)
        else if Pr = ∅ then
          msfTreeOfFreeM P (cont true)
        else
          .node a b (msfTreeOfFreeM Pl (cont true)) (msfTreeOfFreeM Pr (cont false))

private theorem keyOracle_of_permFilterLt_empty {e : ℕ} {P : Finset (Equiv.Perm (Fin e))}
    {a b : Fin e} (hab : a ≠ b) (hPl : permFilterLt P a b = ∅) {p : Equiv.Perm (Fin e)}
    (hp : p ∈ P) : LEQuery.keyOracle p (.le a b) = false := by
  rw [keyOracle_perm_iff p hab, decide_eq_false_iff_not]
  exact fun hlt => Finset.notMem_empty p (hPl ▸ Finset.mem_filter.mpr ⟨hp, hlt⟩)

private theorem keyOracle_of_permFilterGe_empty {e : ℕ} {P : Finset (Equiv.Perm (Fin e))}
    {a b : Fin e} (hab : a ≠ b) (hPr : permFilterGe P a b = ∅) {p : Equiv.Perm (Fin e)}
    (hp : p ∈ P) : LEQuery.keyOracle p (.le a b) = true := by
  rw [keyOracle_perm_iff p hab, decide_eq_true_eq]
  exact by_contra fun hnot => Finset.notMem_empty p (hPr ▸ Finset.mem_filter.mpr ⟨hp, hnot⟩)

theorem msfTreeOfFreeM_eval {e : ℕ} {α : Type} :
    ∀ (prog : FreeM (LEQuery (Fin e)) α) (P : Finset (Equiv.Perm (Fin e)))
      (p : Equiv.Perm (Fin e)), p ∈ P →
      (msfTreeOfFreeM P prog).eval p = prog.eval (LEQuery.keyOracle p)
  | .pure _, _, _, _ => rfl
  | .liftBind (.le a b) cont, P, p, hp => by
    dsimp only [msfTreeOfFreeM]
    change _ = (cont (LEQuery.keyOracle p (.le a b))).eval (LEQuery.keyOracle p)
    split_ifs with hab hPl hPr
    · subst hab
      simpa only [LEQuery.keyOracle_le, le_refl, decide_true] using
        msfTreeOfFreeM_eval (cont true) P p hp
    · rw [keyOracle_of_permFilterLt_empty hab hPl hp]
      exact msfTreeOfFreeM_eval (cont false) P p hp
    · rw [keyOracle_of_permFilterGe_empty hab hPr hp]
      exact msfTreeOfFreeM_eval (cont true) P p hp
    · simp only [MSFTree.eval, keyOracle_perm_iff p hab]
      split_ifs with hlt
      · simpa only [decide_eq_true hlt] using
          msfTreeOfFreeM_eval (cont true) (permFilterLt P a b) p (Finset.mem_filter.mpr ⟨hp, hlt⟩)
      · simpa only [decide_eq_false hlt] using
          msfTreeOfFreeM_eval (cont false) (permFilterGe P a b) p (Finset.mem_filter.mpr ⟨hp, hlt⟩)

theorem msfTreeOfFreeM_depth_le {e : ℕ} {α : Type} :
    ∀ (prog : FreeM (LEQuery (Fin e)) α) (P : Finset (Equiv.Perm (Fin e)))
      (D : ℕ), P.Nonempty →
      (∀ p ∈ P, prog.countQueries (LEQuery.keyOracle p) ≤ D) →
      (msfTreeOfFreeM P prog).depth ≤ D
  | .pure _, _, _, _, _ => Nat.zero_le _
  | .liftBind (.le a b) cont, P, D, hP, hD => by
    dsimp only [msfTreeOfFreeM]
    have hq : ∀ {p}, p ∈ P →
        1 + (cont (LEQuery.keyOracle p (.le a b))).countQueries (LEQuery.keyOracle p) ≤ D :=
      fun {p} hp => FreeM.countQueries_liftBind (LEQuery.keyOracle p) (.le a b) cont ▸ hD p hp
    have hstep (r : Bool) (Q : Finset (Equiv.Perm (Fin e))) (hQ : Q.Nonempty) (hQsub : Q ⊆ P)
        (hr : ∀ p ∈ Q, LEQuery.keyOracle p (.le a b) = r) :
        (msfTreeOfFreeM Q (cont r)).depth ≤ D - 1 :=
      msfTreeOfFreeM_depth_le (cont r) Q (D - 1) hQ fun p hp => by
        have := hr p hp ▸ hq (hQsub hp)
        omega
    split_ifs with hab hPl hPr
    · subst hab
      exact (hstep true P hP Finset.Subset.rfl fun _ _ => by simp).trans (Nat.sub_le D 1)
    · exact (hstep false P hP Finset.Subset.rfl fun _ hp =>
        keyOracle_of_permFilterLt_empty hab hPl hp).trans (Nat.sub_le D 1)
    · exact (hstep true P hP Finset.Subset.rfl fun _ hp =>
        keyOracle_of_permFilterGe_empty hab hPr hp).trans (Nat.sub_le D 1)
    · have h0 := hq hP.choose_spec
      have hL := hstep true (permFilterLt P a b) (Finset.ne_empty_iff_nonempty.mp hPl)
        (Finset.filter_subset _ _) fun p hp => by
          rw [keyOracle_perm_iff p hab, decide_eq_true (Finset.mem_filter.mp hp).2]
      have hR := hstep false (permFilterGe P a b) (Finset.ne_empty_iff_nonempty.mp hPr)
        (Finset.filter_subset _ _) fun p hp => by
          rw [keyOracle_perm_iff p hab, decide_eq_false (Finset.mem_filter.mp hp).2]
      simp only [MSFTree.depth]
      omega

/-- Any `FreeM (LEQuery (Fin e)) (Finset (Fin e))` program computing `Cslib.Multigraph.msf`
using at most `D` queries under `Cslib.Query.LEQuery.keyOracle p` yields an MSF decision tree
of depth at most `D`. -/
theorem optDepth_le_of_freeM {e n : ℕ} (ends : Fin e → Sym2 (Fin n))
    (prog : FreeM (LEQuery (Fin e)) (Finset (Fin e))) (D : ℕ)
    (hcorr : ∀ p : Equiv.Perm (Fin e),
      prog.eval (LEQuery.keyOracle p) = Cslib.Multigraph.msf ends p Finset.univ)
    (hdepth : ∀ p : Equiv.Perm (Fin e),
      prog.countQueries (LEQuery.keyOracle p) ≤ D) :
    optDepth ends ≤ D :=
  (optDepth_le_of_correct (T := msfTreeOfFreeM Finset.univ prog) fun p =>
    (msfTreeOfFreeM_eval prog Finset.univ p (Finset.mem_univ p)).trans (hcorr p)).trans
    (msfTreeOfFreeM_depth_le prog Finset.univ D Finset.univ_nonempty fun p _ => hdepth p)

end Cslib.Query.MinimumSpanningForest
