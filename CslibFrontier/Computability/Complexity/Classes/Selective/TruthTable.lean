/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Selective
public import CslibFrontier.Computability.Complexity.Classes.UP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.USAT
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
import CslibFrontier.Computability.Complexity.AcceptCount.Unique
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Classes.Selective.Ko
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Collapse
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.Disjunction
import CslibFrontier.Computability.Complexity.Problems.SAT.LeftSet
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Truth-table reductions from `NP` to `P`-selective sets

This module formalizes an independent native multi-tape development of the collapses induced by
polynomial-time truth-table reductions from `SAT` (and `NP`) to `P`-selective sets via a unified
selector-chain batch engine (`Cslib.Complexity.batchCandidates`), crediting the classical results
without claiming verified primary-source theorem/page correspondences:

1. **Ogihara's membership-comparability theorem** [Ogihara1995]: if `SAT` is
   `c log n`-membership comparable (`Cslib.Complexity.PolyMembershipComparable`) for a constant
   `c < 1`, then `SAT ∈ P` and `P = NP` (`Cslib.Complexity.SAT.mem_P_of_sublogMC`,
   `Cslib.Complexity.P_eq_NP_of_SAT_sublogMC`). Every language reducing to a `P`-selective set via
   a sublinear `O(n^{a/b})-tt` reduction (`a < b`, `Cslib.Complexity.PolyTimeSublinearTTReducible`)
   is `c log n`-membership comparable for `c < 1`
   (`Cslib.Complexity.PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel`). Consequently, no
   `P`-selective set is `≤_{n^α-tt}^p`-hard (`α < 1`) or `≤_{btt}^p`-hard for `NP` (or `coNP`)
   unless `P = NP` (`Cslib.Complexity.P_eq_NP_of_mem_PSel_of_sublinearTT`,
   `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_btt`,
   `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_UNSAT_btt`).
2. **Unbounded truth-table reductions to `P`-selective sets**: whether unbounded `≤ₜₜᵖ`-hardness of
   a `P`-selective set for `NP` implies `P = NP` is a well-known open question
   [BuhrmanFortnowTorenvliet1997]. Unconditionally, an unbounded `≤ₜₜᵖ` reduction from `SAT` to a
   `P`-selective set collapses `UP = P` (`Cslib.Complexity.P_eq_UP_of_SAT_tt_mem_PSel`)
   [Toda1991Selective], collapses `NP = RP` (`Cslib.Complexity.NP_eq_RP_of_SAT_tt_mem_PSel`) via
   Valiant–Vazirani isolation [Toda1991Selective], [ValiantVazirani1986], and collapses `PH = Σ₂^P`
   (`Cslib.Complexity.PH_eq_SigmaP_two_of_SAT_tt_mem_PSel`) via Ko's theorem and Karp–Lipton
   [Ko1983], [KarpLipton1980].

## Main definitions

* `Cslib.Complexity.batchCandidates`: polynomial-time batch candidate enumeration for a
  truth-table reduction to a `P`-selective set.
* `Cslib.Complexity.maxEncodedLen`: maximum encoded length across a list of instances.
* `Cslib.Complexity.PolyMembershipComparable`: Ogihara's `g`-membership comparability.
* `Cslib.Complexity.PolyTimeSublinearTTReducible`: truth-table reduction with query bound
  `r x ^ b ≤ C * (|encA x| + 1) ^ a`.

## Main results

* `Cslib.Complexity.trueVec_mem_batchCandidates`: the true membership vector of any batch appears
  among the `(xs.map r).sum + 1` selector-chain candidates.
* `Cslib.Complexity.SAT.mem_P_of_sublogMC`, `Cslib.Complexity.P_eq_NP_of_SAT_sublogMC`: Ogihara's
  `c log n`-membership-comparability collapse (`c < 1`).
* `Cslib.Complexity.PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_sublinearTT`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_btt`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_UNSAT_btt`: sublinear and bounded truth-table hardness
  for `NP` or `coNP` implies `P = NP`.
* `Cslib.Complexity.P_eq_UP_of_SAT_tt_mem_PSel`,
  `Cslib.Complexity.PromiseUSAT_mem_PromiseP_of_SAT_tt_mem_PSel`,
  `Cslib.Complexity.NP_eq_RP_of_SAT_tt_mem_PSel`,
  `Cslib.Complexity.PolyTimeTruthTableReducible.mem_PPolyOn_of_mem_PSel`,
  `Cslib.Complexity.PH_eq_SigmaP_two_of_SAT_tt_mem_PSel`: unbounded truth-table collapses.

## References

* [M. Ogihara, *Polynomial-Time Membership Comparable Sets*][Ogihara1995]
* [S. Toda, *On polynomial-time truth-table reducibility of intractable sets to P-selective
  sets*][Toda1991Selective]
* [L. A. Hemaspaandra and L. Torenvliet, *Theory of Semi-Feasible
  Algorithms*][HemaspaandraTorenvliet2003]
* [H. Buhrman, L. Fortnow, L. Torenvliet, *Six Hypotheses in Search of a
  Theorem*][BuhrmanFortnowTorenvliet1997]
* [K.-I. Ko, *On self-reducibility and weak P-selectivity*][Ko1983]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [L. G. Valiant, V. V. Vazirani, *NP is as easy as detecting unique
  solutions*][ValiantVazirani1986]
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Logic.PL Circuits.Boolean Probability Turing.MultiTapeTM

/-! ### Batch query sorting and selector-chain candidate enumeration -/

/-- Flatten the truth-table query batches of all inputs in `xs` into a single list. -/
private def batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (xs : List α) : List β :=
  xs.flatMap fun x => (List.range (r x)).map fun i => q (x, i)

private theorem length_batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (xs : List α) :
    (batchQueries r q xs).length = (xs.map r).sum := by
  simp [batchQueries, List.length_flatMap]

/-- Indexing into `batchQueries` at the offset of `xs[m]` plus `i` recovers `q (xs[m], i)`. -/
private theorem getElem_batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) :
    ∀ (xs : List α) {m i : ℕ} (hm : m < xs.length), i < r xs[m] →
      ∃ hlt : ((xs.take m).map r).sum + i < (batchQueries r q xs).length,
        (batchQueries r q xs)[((xs.take m).map r).sum + i]'hlt = q (xs[m], i)
  | [], _, _, hm, _ => (Nat.not_lt_zero _ hm).elim
  | x :: xs, 0, i, _, hi => by
    simp only [List.getElem_cons_zero] at hi
    refine ⟨by simp [batchQueries]; omega, ?_⟩
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, batchQueries,
      List.flatMap_cons, List.getElem_cons_zero]
    rw [List.getElem_append_left (by simp [hi])]
    simp
  | x :: xs, m + 1, i, hm, hi => by
    have hm' : m < xs.length := Nat.lt_of_succ_lt_succ hm
    simp only [List.getElem_cons_succ] at hi
    obtain ⟨hlt, hget⟩ := getElem_batchQueries r q xs hm' hi
    let pre := (List.range (r x)).map fun j => q (x, j)
    have hpre : pre.length = r x := by simp [pre]
    have hidx : ((List.take (m + 1) (x :: xs)).map r).sum + i =
        pre.length + (((xs.take m).map r).sum + i) := by
      simp [hpre, Nat.add_assoc]
    have hlt_app : pre.length + (((xs.take m).map r).sum + i) <
        (pre ++ batchQueries r q xs).length := by
      rw [List.length_append]; omega
    have hlt_orig : ((List.take (m + 1) (x :: xs)).map r).sum + i <
        (batchQueries r q (x :: xs)).length := by
      rw [hidx]; simpa [batchQueries, pre] using hlt_app
    refine ⟨hlt_orig, ?_⟩
    have hget_app : (pre ++ batchQueries r q xs)[pre.length + (((xs.take m).map r).sum + i)]'
        hlt_app = q (xs[m], i) := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simpa using hget
    simpa only [batchQueries, List.flatMap_cons, pre, hidx, List.getElem_cons_succ] using hget_app

/-- Sort all query indices `0, ..., (batchQueries r q xs).length - 1` into a selector covering
chain using `selectorChain` on `(batchQueries r q xs).zipIdx`. -/
private def batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : List ℕ :=
  (selectorChain (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
    (batchQueries r q xs).zipIdx).map Prod.snd

private theorem perm_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) :
    (batchOrder r q g xs).Perm (List.range (batchQueries r q xs).length) := by
  have hperm := (perm_selectorChain (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
    (batchQueries r q xs).zipIdx).map Prod.snd
  exact hperm.trans (List.Perm.of_eq (List.ext_getElem (by simp) fun i hi _ => by simp))

private theorem length_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : (batchOrder r q g xs).length = (xs.map r).sum := by
  rw [(perm_batchOrder r q g xs).length_eq, List.length_range, length_batchQueries]

private theorem nodup_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : (batchOrder r q g xs).Nodup :=
  (perm_batchOrder r q g xs).nodup_iff.mpr List.nodup_range

/-- The candidate decision vector produced by evaluating the combiner `d` on every input in `xs`
at cut `t` of the sorted batch index order. -/
private def batchCutVec {α : Type*} (r : α → ℕ) (d : α × List Bool → Bool) (order : List ℕ)
    (xs : List α) (t : ℕ) : List Bool :=
  xs.zipIdx.map fun p => d (p.1, cutAnswers order ((xs.take p.2).map r).sum (r p.1) t)

/-- Enumerate all `(xs.map r).sum + 1` selector-chain candidate membership vectors for `xs`. -/
def batchCandidates {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) : List (List Bool) :=
  let order := batchOrder r q g xs
  (List.range (order.length + 1)).map (batchCutVec r d order xs)

/-- `batchCandidates` outputs exactly `(xs.map r).sum + 1` candidate vectors. -/
@[simp]
theorem length_batchCandidates {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) :
    (batchCandidates r q d g xs).length = (xs.map r).sum + 1 := by
  simp [batchCandidates, length_batchOrder]

/-- Every candidate vector produced by `batchCandidates` has length `xs.length`. -/
theorem length_of_mem_batchCandidates {α β : Type*} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool} {xs : List α} {v : List Bool}
    (hv : v ∈ batchCandidates r q d g xs) : v.length = xs.length := by
  simp only [batchCandidates, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  simp [batchCutVec]

/-- **Selector-chain batch completeness.** For any truth-table reduction `(r, q, d)` from `L` to
`B` and any Boolean selector `g` for `B`, the true membership vector of `xs` in `L` belongs to
`batchCandidates r q d g xs`. -/
theorem trueVec_mem_batchCandidates {α β : Type*} {L : Set α} {B : Set β}
    {r : α → ℕ} {q : α × ℕ → β} {d : α × List Bool → Bool} {g : β × β → Bool}
    (hsel : ∀ u v, u ∈ B ∨ v ∈ B → (if g (u, v) then u else v) ∈ B)
    (hred : ∀ x, x ∈ L ↔ d (x, truthTableAnswers (q ⁻¹' B) r x) = true)
    (xs : List α) :
    (letI := Classical.propDecidable; xs.map fun x => decide (x ∈ L)) ∈
      batchCandidates r q d g xs := by
  classical
  let qs := batchQueries r q xs
  let g' : (β × ℕ) × (β × ℕ) → Bool := fun p => g (p.1.1, p.2.1)
  let chain := selectorChain g' qs.zipIdx
  let order := batchOrder r q g xs
  have horder : order = chain.map Prod.snd := rfl
  let A' : Set (β × ℕ) := {p | p.1 ∈ B}
  have hsel' : ∀ p₁ p₂, p₁ ∈ A' ∨ p₂ ∈ A' → (if g' (p₁, p₂) then p₁ else p₂) ∈ A' := by
    intro p₁ p₂ hp
    by_cases h : g (p₁.1, p₂.1) = true <;> simpa [g', A', h] using hsel p₁.1 p₂.1 hp
  obtain ⟨k, hk_chain, hcut_chain⟩ := exists_cut_selectorChain hsel' qs.zipIdx
  have hk : k ≤ order.length := by simpa [horder, chain] using hk_chain
  have hperm_zip : chain.Perm qs.zipIdx := perm_selectorChain g' qs.zipIdx
  let P : ℕ → Prop := fun idx => ∃ h : idx < qs.length, qs[idx]'h ∈ B
  have hmem_zip : ∀ {p : β × ℕ}, p ∈ chain → ∃ h : p.2 < qs.length, p.1 = qs[p.2]'h := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm_zip.mem_iff.mp hp)
    simp only [List.length_zipIdx] at hj
    exact ⟨by simpa using hj, by simp⟩
  have hcut : ∀ i (hi : i < order.length), P order[i] ↔ i < k := fun i hi => by
    have hi' : i < chain.length := by simpa [horder] using hi
    obtain ⟨hlt, heq⟩ := hmem_zip (List.getElem_mem hi')
    have hiff : (chain[i]'hi').1 ∈ B ↔ i < k := by simpa [chain, A'] using hcut_chain i hi'
    simp only [horder, List.getElem_map, P]
    exact ⟨fun ⟨_, hB⟩ => hiff.mp (by rwa [heq]),
      fun hik => ⟨hlt, by rw [← heq]; exact hiff.mpr hik⟩⟩
  have hk_mem : k ∈ List.range (order.length + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  refine List.mem_map.mpr ⟨k, hk_mem, ?_⟩
  refine List.ext_getElem (by simp [batchCutVec]) fun m hm _ => ?_
  have hm' : m < xs.length := by simpa [batchCutVec] using hm
  simp only [batchCutVec, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hans : cutAnswers order ((xs.take m).map r).sum (r xs[m]) k =
      truthTableAnswers (q ⁻¹' B) r xs[m] := by
    rw [cutAnswers, truthTableAnswers_eq_map_range]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < r xs[m] := List.mem_range.mp hi
    obtain ⟨hlt, hget⟩ := getElem_batchQueries r q xs hm' hi'
    have hmem : ((xs.take m).map r).sum + i ∈ order :=
      (perm_batchOrder r q g xs).mem_iff.mpr (List.mem_range.mpr hlt)
    rw [any_take_eq_decide_of_cut (nodup_batchOrder r q g xs) hk hcut hmem]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [Set.mem_preimage, P]
    exact ⟨fun ⟨_, hB⟩ => hget ▸ hB, fun hB => ⟨hlt, hget.symm ▸ hB⟩⟩
  rw [hans, Bool.eq_iff_iff, decide_eq_true_eq, hred xs[m]]

private theorem computableInPolyTime_batchQueries {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB) :
    ComputableInPolyTime (batchQueries r q) (encList encA) (encList encB) := by
  unfold batchQueries
  exact ComputableInPolyTime.flatMapWithInput (by polytime)
    (ComputableInPolyTime.listTabulate (by polytime) (by polytime))

private theorem computableInPolyTime_batchOrder {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (batchOrder r q g) (encList encA) (encList encUnary) := by
  have hqs := computableInPolyTime_batchQueries hr hq
  have hg' : ComputableInPolyTime
      (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
      (encProd (encProd encB encUnary) (encProd encB encUnary)) encBool :=
    hg.comp (by polytime)
  have hchain :=
    computableInPolyTime_selectorChain hg' ((ComputableInPolyTime.zipIdx encB).comp hqs)
  exact ComputableInPolyTime.mapWithInput hchain (by polytime)

/-- `batchCandidates` is computable in polynomial time whenever the reduction data and selector
are. -/
theorem computableInPolyTime_batchCandidates {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hd : ComputableInPolyTime d (encProd encA encBits) encBool)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (batchCandidates r q d g) (encList encA) (encList encBits) := by
  have hord := computableInPolyTime_batchOrder hr hq hg
  have hcut : ComputableInPolyTime
      (fun p : (List α × ℕ) × (α × ℕ) =>
        d (p.2.1, cutAnswers (batchOrder r q g p.1.1) ((p.1.1.take p.2.2).map r).sum
          (r p.2.1) p.1.2))
      (encProd (encProd (encList encA) encUnary) (encProd encA encUnary)) encBool := by
    have hoff : ComputableInPolyTime
        (fun p : (List α × ℕ) × (α × ℕ) => ((p.1.1.take p.2.2).map r).sum)
        (encProd (encProd (encList encA) encUnary) (encProd encA encUnary)) encUnary :=
      ComputableInPolyTime.unary_sum.comp
        (ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime))
          (hr.comp (by polytime)))
    exact hd.comp ((by polytime : ComputableInPolyTime
        (fun p : (List α × ℕ) × (α × ℕ) => p.2.1) _ encA).prod
      (computableInPolyTime_cutAnswers (hord.comp (by polytime)) hoff (hr.comp (by polytime))
        (by polytime)))
  have hvec : ComputableInPolyTime
      (fun p : List α × ℕ => batchCutVec r d (batchOrder r q g p.1) p.1 p.2)
      (encProd (encList encA) encUnary) encBits := by
    unfold batchCutVec
    exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encA).comp (by polytime))
        hcut)
  exact ComputableInPolyTime.listTabulate
    (ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.length_list encUnary).comp hord).prod (ComputableInPolyTime.const 1)))
    hvec

/-! ### Membership comparability and sublinear truth-table reductions -/

/-- The maximum encoded length of the elements of `xs` (zero on the empty list). -/
@[expose] def maxEncodedLen {α : Type*} (enc : α ↪ List Bool) (xs : List α) : ℕ :=
  xs.foldl (fun m x => max m (enc x).length) 0

private theorem le_maxEncodedLen_of_mem {α : Type*} (enc : α ↪ List Bool) {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ maxEncodedLen enc xs := by
  have hgen : ∀ (l : List α) (init : ℕ),
      init ≤ l.foldl (fun m y => max m (enc y).length) init ∧
      ∀ y ∈ l, (enc y).length ≤ l.foldl (fun m z => max m (enc z).length) init := fun l => by
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (enc a).length)
      refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (le_max_right _ _).trans h1
      · exact h2 y hy'
  exact (hgen xs 0).2 x hx

private theorem maxEncodedLen_le {α : Type*} (enc : α ↪ List Bool) {xs : List α} {B : ℕ}
    (h : ∀ x ∈ xs, (enc x).length ≤ B) : maxEncodedLen enc xs ≤ B := by
  have hgen : ∀ (l : List α) (init : ℕ), init ≤ B → (∀ x ∈ l, (enc x).length ≤ B) →
      l.foldl (fun m x => max m (enc x).length) init ≤ B := fun l => by
    induction l with
    | nil => exact fun _ h0 _ => h0
    | cons a l ih =>
      exact fun init h0 hl => ih _ (max_le h0 (hl a List.mem_cons_self))
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact hgen xs 0 (Nat.zero_le B) h

/-- **Ogihara's `g`-membership comparability** [Ogihara1995]: a polynomial-time function
`f : List α → List Bool` rules out one length-`xs.length` membership vector for every list `xs`
with `xs.length ≥ g (maxEncodedLen enc xs)`. -/
@[expose] def PolyMembershipComparable {α : Type} (g : ℕ → ℕ) (enc : α ↪ List Bool)
    (A : Set α) : Prop :=
  ∃ f : List α → List Bool,
    ComputableInPolyTime f (encList enc) encBits ∧
    ∀ xs : List α, g (maxEncodedLen enc xs) ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun x => decide (x ∈ A))

/-- No set is `0`-membership comparable: on the empty list, the unique length-`0` vector cannot be
avoided. -/
theorem not_polyMembershipComparable_zero {α : Type} (enc : α ↪ List Bool) (A : Set α) :
    ¬ PolyMembershipComparable (fun _ => 0) enc A := by
  rintro ⟨f, -, hf⟩
  obtain ⟨hlen, hne⟩ := hf [] le_rfl
  exact hne (by simpa using List.eq_nil_of_length_eq_zero hlen)

/-- Increasing the threshold `g` preserves membership comparability. -/
theorem PolyMembershipComparable.mono {α : Type} {g₁ g₂ : ℕ → ℕ} {enc : α ↪ List Bool}
    {A : Set α} (h : PolyMembershipComparable g₁ enc A) (hle : ∀ n, g₁ n ≤ g₂ n) :
    PolyMembershipComparable g₂ enc A :=
  let ⟨f, hf, hspec⟩ := h
  ⟨f, hf, fun xs hxs => hspec xs ((hle _).trans hxs)⟩

/-- `1`-membership comparability characterizes `P` [Ogihara1995]. -/
theorem polyMembershipComparable_one_iff_mem_P {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PolyMembershipComparable (fun _ => 1) enc A ↔ A ∈ P enc := by
  classical
  constructor
  · rintro ⟨f, hf, hspec⟩
    have hf1 : ComputableInPolyTime (fun x : α => !(f [x]).getD 0 false) enc encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (by polytime) (by polytime) false)
    refine ⟨_, hf1, fun x => ?_⟩
    obtain ⟨hlen, hne⟩ := hspec [x] le_rfl
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
    rw [hb] at hne ⊢
    cases b <;> cases h : decide (x ∈ A) <;> simp_all
  · rintro ⟨d, hd, hA⟩
    refine ⟨fun xs => xs.map fun x => !(d x),
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.mapWithInput (by polytime) (by polytime)),
      fun xs hxs => ⟨by simp, fun heq => ?_⟩⟩
    cases xs with
    | nil => simp at hxs
    | cons x rest =>
      have h0 := congrArg List.head? heq
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h0
      have hdx : d x = decide (x ∈ A) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (hA x).symm
      rw [hdx] at h0
      cases decide (x ∈ A) <;> simp at h0

private def pselAvoid {α : Type} (g : α × α → Bool) : List α → List Bool
  | [] => []
  | [_] => [false]
  | x :: y :: rest =>
    (if g (x, y) then [false, true] else [true, false]) ++ List.replicate rest.length false

private theorem computableInPolyTime_pselAvoid {α : Type} {enc : α ↪ List Bool}
    {g : α × α → Bool} (hg : ComputableInPolyTime g (encProd enc enc) encBool) :
    ComputableInPolyTime (pselAvoid g) (encList enc) encBits := by
  have h0 : ComputableInPolyTime (fun xs : List α => xs[0]?) (encList enc)
      (encSilentOption enc) :=
    ComputableInPolyTime.getElem? ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have h1 : ComputableInPolyTime (fun p : List α × α => p.1[1]?)
      (encProd (encList enc) enc) (encSilentOption enc) :=
    ComputableInPolyTime.getElem? (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const 1)
  have hpair : ComputableInPolyTime
      (fun p : (List α × α) × α =>
        (if g (p.1.2, p.2) then [false, true] else [true, false]) ++
          List.replicate (p.1.1.length - 2) false)
      (encProd (encProd (encList enc) enc) enc) encBits := by
    have hrep : ComputableInPolyTime
        (fun p : (List α × α) × α => List.replicate (p.1.1.length - 2) false)
        (encProd (encProd (encList enc) enc) enc) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (by polytime) (ComputableInPolyTime.const false))
    have hpre : ComputableInPolyTime
        (fun p : (List α × α) × α => if g (p.1.2, p.2) then [false, true] else [true, false])
        (encProd (encProd (encList enc) enc) enc) encBits := by polytime
    exact ComputableInPolyTime.bitsAppend hpre hrep
  have hbody := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : List α × α) (y : α) =>
      (if g (p.2, y) then [false, true] else [true, false]) ++
        List.replicate (p.1.length - 2) false)
    h1 (ComputableInPolyTime.const [false]) hpair
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (xs : List α) (x : α) =>
      (xs[1]?).elim [false] fun y =>
        (if g (x, y) then [false, true] else [true, false]) ++
          List.replicate (xs.length - 2) false)
    h0 (ComputableInPolyTime.const []) hbody).of_enc_eq fun xs => by
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil => rfl
        | cons y tl => simp [pselAvoid]

/-- Every `P`-selective set is `2`-membership comparable. -/
theorem PSel.polyMembershipComparable_two {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PSel enc) : PolyMembershipComparable (fun _ => 2) enc A := by
  classical
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hA
  refine ⟨pselAvoid g, computableInPolyTime_pselAvoid hg, fun xs hxs => ?_⟩
  rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hxs
  · simp at hxs
  · refine ⟨by cases hxy : g (x, y) <;> simp [pselAvoid, hxy], fun heq => ?_⟩
    have h0 := congrArg (fun l => l.getD 0 false) heq
    have h1 := congrArg (fun l => l.getD 1 false) heq
    cases hxy : g (x, y)
    · simp only [pselAvoid, hxy, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      have hx : x ∈ A := of_decide_eq_true h0.symm
      have hy : y ∉ A := of_decide_eq_false h1.symm
      exact hy (by simpa [hxy] using hsel x y (.inl hx))
    · simp only [pselAvoid, hxy, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      have hx : x ∉ A := of_decide_eq_false h0.symm
      have hy : y ∈ A := of_decide_eq_true h1.symm
      exact hx (by simpa [hxy] using hsel x y (.inr hy))

/-- A polynomial-time truth-table reduction from `L` to `B` whose query count satisfies
`(r x) ^ b ≤ C * ((encA x).length + 1) ^ a` (`O(n^{a/b})` queries). When `a < b`, this is a
strictly sublinear polynomial query bound. When `b = 0`, `(r x) ^ 0 = 1`, so the bound holds
trivially with `C ≥ 1` for every polynomial-time truth-table reduction (and similarly `a ≥ b` allows
superlinear bounds); the collapse theorems below explicitly guard `a < b` (so `1 ≤ b`). -/
@[expose] def PolyTimeSublinearTTReducible {α β : Type} (a b : ℕ) (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (L : Set α) (B : Set β) : Prop :=
  ∃ (r : α → ℕ) (q : α × ℕ → β) (d : α × List Bool → Bool) (C : ℕ),
    (ComputableInPolyTime r encA encUnary ∧
      ComputableInPolyTime q (encProd encA encUnary) encB ∧
      ComputableInPolyTime d (encProd encA encBits) encBool ∧
      ∀ x, (r x) ^ b ≤ C * ((encA x).length + 1) ^ a) ∧
    ∀ x, x ∈ L ↔ d (x, truthTableAnswers (q ⁻¹' B) r x) = true

/-- Every sublinear truth-table reduction is a polynomial-time truth-table reduction. -/
theorem PolyTimeSublinearTTReducible.polyTimeTruthTableReducible {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeTruthTableReducible encA encB L B :=
  let ⟨r, q, d, _, ⟨hr, hq, hd, _⟩, hred⟩ := h
  ⟨r, q, d, ⟨hr, hq, hd⟩, hred⟩

/-- Complementing the source language preserves sublinear truth-table reducibility. -/
theorem PolyTimeSublinearTTReducible.compl_left {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeSublinearTTReducible a b encA encB Lᶜ B := by
  obtain ⟨r, q, d, C, ⟨hr, hq, hd, hbound⟩, hred⟩ := h
  refine ⟨r, q, fun p => !d p, C, ⟨hr, hq, by fun_prop, hbound⟩, fun x => ?_⟩
  simp [hred x]

/-- Complementing the target language preserves sublinear truth-table reducibility. -/
theorem PolyTimeSublinearTTReducible.compl_right {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeSublinearTTReducible a b encA encB L Bᶜ := by
  obtain ⟨r, q, d, C, ⟨hr, hq, hd, hbound⟩, hred⟩ := h
  refine ⟨r, q, fun p => d (p.1, p.2.map (!·)), C, ⟨hr, hq, by fun_prop, hbound⟩, fun x => ?_⟩
  dsimp only
  rw [hred x, Set.preimage_compl, truthTableAnswers_compl, List.map_map]
  simp [Function.comp_def]

/-- Every bounded truth-table reduction is a sublinear `O(1)` (`a = 0, b = 1`) truth-table
reduction. -/
theorem PolyTimeBTTReducible.polyTimeSublinearTTReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeBTTReducible encA encB L B) :
    PolyTimeSublinearTTReducible 0 1 encA encB L B := by
  obtain ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hred⟩ := h
  exact ⟨r, q, d, k, ⟨hr, hq, hd, fun x => by simpa using hrk x⟩, hred⟩

/-! ### Sublinear truth-table reductions to `P`-selective sets yield `c log n`-MC (`c < 1`) -/

private theorem pow_le_two_pow_add_sq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (k + 1) ^ m ≤ 2 ^ (k + m * m) := by
  set q := k / m
  have h1 : k + 1 ≤ m * (q + 1) := by
    have hdm : m * q + k % m = k := Nat.div_add_mod k m
    have hmod : k % m < m := Nat.mod_lt k (by omega)
    rw [Nat.mul_add_one]
    omega
  have hbase : k + 1 ≤ 2 ^ (q + m) :=
    h1.trans ((Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self).trans_eq
      (by rw [← Nat.pow_add, Nat.add_comm]))
  calc (k + 1) ^ m ≤ (2 ^ (q + m)) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ (q * m + m * m) := by rw [← Nat.pow_mul, Nat.add_mul]
    _ ≤ 2 ^ (k + m * m) := Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (by rw [Nat.mul_comm]; exact Nat.mul_div_le k m) _)

private theorem sublinear_sum_lt_two_pow {a b C k N M : ℕ} (hab : a < b)
    (hMb : (M + 1) ^ b ≤ (k + 1) ^ b * ((C + 1) * (N + 1) ^ a))
    (hk : (2 * a * Nat.log 2 (N + 1) + (4 * b * b + 2 * (C + 1) + 2 * a)) / (2 * b - 1) + 1 ≤ k) :
    M + 1 < 2 ^ k := by
  have hb1 : 1 ≤ b := by omega
  have hsq : (M + 1) ^ (2 * b) ≤ (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := by
    calc (M + 1) ^ (2 * b) = ((M + 1) ^ b) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ ((k + 1) ^ b * ((C + 1) * (N + 1) ^ a)) ^ 2 := Nat.pow_le_pow_left hMb 2
      _ = (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := by
          simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b 2, Nat.mul_comm a 2]
  have hpowk : (k + 1) ^ (2 * b) ≤ 2 ^ (k + 4 * b * b) :=
    (pow_le_two_pow_add_sq (by omega : 1 ≤ 2 * b) k).trans_eq (by congr 1; ring)
  have hpowC : (C + 1) ^ 2 < 2 ^ (2 * (C + 1)) :=
    (Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := C + 1)) (by decide)).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_comm])
  have hpowN : (N + 1) ^ (2 * a) ≤ 2 ^ (2 * a * Nat.log 2 (N + 1) + 2 * a) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 1)).le _).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_comm, Nat.mul_add_one])
  have hexp : k + 4 * b * b + 2 * (C + 1) + (2 * a * Nat.log 2 (N + 1) + 2 * a) ≤ 2 * b * k := by
    set X := 2 * a * Nat.log 2 (N + 1) + (4 * b * b + 2 * (C + 1) + 2 * a)
    have hmul : X < (2 * b - 1) * (X / (2 * b - 1) + 1) := by
      have hdm := Nat.div_add_mod X (2 * b - 1)
      have hmod := Nat.mod_lt X (by omega : 0 < 2 * b - 1)
      rw [Nat.mul_add_one]; omega
    have hle : X ≤ (2 * b - 1) * k := (Nat.le_of_lt hmul).trans (Nat.mul_le_mul_left _ hk)
    have hsplit : (2 * b - 1) * k + k = 2 * b * k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hfinal : (M + 1) ^ (2 * b) < (2 ^ k) ^ (2 * b) := by
    calc (M + 1) ^ (2 * b)
        ≤ (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := hsq
      _ < 2 ^ (k + 4 * b * b) * (2 ^ (2 * (C + 1)) * 2 ^ (2 * a * Nat.log 2 (N + 1) + 2 * a)) :=
          Nat.mul_lt_mul_of_le_of_lt' hpowk
            (Nat.mul_lt_mul_of_lt_of_le' hpowC hpowN (by positivity)) (by positivity)
      _ = 2 ^ (k + 4 * b * b + 2 * (C + 1) + (2 * a * Nat.log 2 (N + 1) + 2 * a)) := by
          simp only [← Nat.pow_add, Nat.add_assoc]
      _ ≤ 2 ^ (2 * b * k) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ k) ^ (2 * b) := by rw [← Nat.pow_mul, Nat.mul_comm]
  by_contra hge
  push Not at hge
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hge (2 * b)) hfinal

private def sublinearAvoid {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) : List Bool :=
  let cands := batchCandidates r q d g xs
  let scan := (List.range (cands.length + 1)).map (lowBits xs.length)
  (scan.find? fun v => !(cands.any fun c => decide (c = v))).getD
    (List.replicate xs.length false)

private theorem computableInPolyTime_sublinearAvoid {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hd : ComputableInPolyTime d (encProd encA encBits) encBool)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (sublinearAvoid r q d g) (encList encA) encBits := by
  have hcands := computableInPolyTime_batchCandidates hr hq hd hg
  refine ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.findWithInput ?_ ?_) ?_
  · exact ComputableInPolyTime.listTabulate (by polytime)
      (ComputableInPolyTime.bitsLow (by polytime)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  · exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput
      (test := fun (p : List α × List Bool) (c : List Bool) => decide (c = p.2))
      (hcands.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
  · exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (by polytime) (ComputableInPolyTime.const false))

/-- **Sublinear truth-table reductions to `P`-selective sets yield `c log n`-membership
comparability (`c < 1`)** [Ogihara1995]. -/
theorem PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (hab : a < b) (hred : PolyTimeSublinearTTReducible a b encA encB L B)
    (hB : B ∈ PSel encB) :
    ∃ C₀ : ℕ, PolyMembershipComparable
      (fun N => (2 * a * Nat.log 2 (N + 1) + C₀) / (2 * b - 1) + 1) encA L := by
  classical
  obtain ⟨r, q, d, C, ⟨hr, hq, hd, hbound⟩, hL⟩ := hred
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  refine ⟨4 * b * b + 2 * (C + 1) + 2 * a, sublinearAvoid r q d g,
    computableInPolyTime_sublinearAvoid hr hq hd hg, fun xs hxs => ?_⟩
  set N := maxEncodedLen encA xs
  set M := (xs.map r).sum
  have hMb : (M + 1) ^ b ≤ (xs.length + 1) ^ b * ((C + 1) * (N + 1) ^ a) := by
    by_cases hxs_nil : xs = []
    · subst hxs_nil
      simp only [M, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add, one_pow, one_mul]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · obtain ⟨x₀, hx₀_fin, hmax⟩ := Finset.exists_max_image xs.toFinset r
        ⟨xs.head hxs_nil, List.mem_toFinset.mpr (List.head_mem hxs_nil)⟩
      have hMle : M ≤ xs.length * r x₀ :=
        List.sum_map_le_length_mul fun x hx => hmax x (List.mem_toFinset.mpr hx)
      have hR_pow : (max (r x₀) 1) ^ b ≤ (C + 1) * (N + 1) ^ a := by
        rcases Nat.eq_zero_or_pos (r x₀) with hr0 | hrpos
        · simp only [hr0, max_eq_right (Nat.zero_le 1), one_pow]
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        · rw [max_eq_left hrpos]
          exact (hbound x₀).trans (Nat.mul_le_mul (Nat.le_succ C) (Nat.pow_le_pow_left
            (Nat.add_le_add_right
              (le_maxEncodedLen_of_mem encA (List.mem_toFinset.mp hx₀_fin)) 1) a))
      have h1 : M + 1 ≤ (xs.length + 1) * max (r x₀) 1 := by
        nlinarith [le_max_right (r x₀) 1, le_max_left (r x₀) 1]
      calc (M + 1) ^ b ≤ ((xs.length + 1) * max (r x₀) 1) ^ b := Nat.pow_le_pow_left h1 b
        _ = (xs.length + 1) ^ b * (max (r x₀) 1) ^ b := Nat.mul_pow _ _ _
        _ ≤ (xs.length + 1) ^ b * ((C + 1) * (N + 1) ^ a) := Nat.mul_le_mul_left _ hR_pow
  set cands := batchCandidates r q d g xs
  set scan := (List.range (cands.length + 1)).map (lowBits xs.length)
  have hnodup : scan.Nodup := List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq => by
    have hMlt : M + 1 < 2 ^ xs.length := sublinear_sum_lt_two_pow hab hMb hxs
    rw [List.mem_range, length_batchCandidates] at hj₁ hj₂
    rw [← ofBits_lowBits (by omega : j₁ < 2 ^ xs.length),
      ← ofBits_lowBits (by omega : j₂ < 2 ^ xs.length), heq]) List.nodup_range
  obtain ⟨v₀, hv₀_mem, hv₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := cands.toFinset) (t := scan.toFinset) (by
      rw [List.toFinset_card_of_nodup hnodup]
      refine (List.toFinset_card_le cands).trans_lt ?_
      dsimp only [scan, cands]
      rw [List.length_map, List.length_range]
      exact Nat.lt_succ_self _)
  have hsome : (scan.find? fun v => !(cands.any fun c => decide (c = v))).isSome = true :=
    List.find?_isSome.mpr ⟨v₀, List.mem_toFinset.mp hv₀_mem, by
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact fun c hc hcv => hv₀_not (List.mem_toFinset.mpr (hcv ▸ hc))⟩
  obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp hsome
  have hv_not_mem : v ∉ cands := fun hv => by
    have htest := List.find?_some hv_eq
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at htest
    exact htest v hv rfl
  have hv_len : v.length = xs.length := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hv_eq)
    exact length_lowBits _ _
  have havoid_eq : sublinearAvoid r q d g xs = v :=
    congrArg (·.getD (List.replicate xs.length false)) hv_eq
  rw [havoid_eq]
  exact ⟨hv_len, fun heq => hv_not_mem (heq ▸ trueVec_mem_batchCandidates hsel hL xs)⟩

/-! ### Ogihara's `c log n`-MC collapse -/

namespace SAT

/-- Formula obtained by fixing the first `u.length` occurrences of `φ` to the bits of `u`. -/
private def prefixFormula (φ : CNF ℕ) (u : List Bool) : CNF ℕ :=
  units (φ.vars.zip u) ++ φ

private theorem vars_prefixFormula_subset (φ : CNF ℕ) (u : List Bool) {v : ℕ}
    (hv : v ∈ (prefixFormula φ u).vars) : v ∈ φ.vars := by
  rw [prefixFormula, vars_units_append, List.mem_append] at hv
  rcases hv with h1 | h2
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h1
    exact (List.of_mem_zip hl).1
  · exact h2

private theorem length_encCNF_prefixFormula_le (φ : CNF ℕ) (u : List Bool) :
    (encCNF (prefixFormula φ u)).length ≤ 20 * ((encCNF φ).length + 1) ^ 2 := by
  rw [prefixFormula, length_encCNF_append]
  have h1 := length_encCNF_units_le (φ := φ) (answers := φ.vars.zip u)
    fun l hl => (List.of_mem_zip hl).1
  have h2 : (φ.vars.zip u).length ≤ (encCNF φ).length := by
    rw [List.length_zip]
    exact (Nat.min_le_left _ _).trans (length_vars_le φ)
  have h3 := Nat.mul_le_mul_right (8 * (encCNF φ).length + 11) h2
  nlinarith

/-- The `t`-th bit-group disjunction over the first `limit` prefixes of `l`. -/
private def ogiharaGroupCNF (φ : CNF ℕ) (limit : ℕ) (l : List (List Bool)) (t : ℕ) : CNF ℕ :=
  let group := ((l.take limit).zipIdx.filter fun p => p.2.testBit t).map
    fun p => prefixFormula φ p.1
  orCNF (freshVar φ) group

private theorem length_encCNF_ogiharaGroupCNF_le (φ : CNF ℕ) (k : ℕ) (l : List (List Bool))
    (t : ℕ) :
    (encCNF (ogiharaGroupCNF φ (2 ^ k) l t)).length + 1 ≤
      2 ^ (k + 10) * ((encCNF φ).length + k + 1) ^ 3 := by
  have hlen : (((l.take (2 ^ k)).zipIdx.filter fun p => p.2.testBit t).map
      fun p => prefixFormula φ p.1).length ≤ 2 ^ k := by
    rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  have hle := length_encCNF_orCNF_le (size_freshVar_le φ) hlen fun ψ hψ => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hψ; exact length_encCNF_prefixFormula_le φ p.1
  have hmul : ∀ L : ℕ, (20 * (L + 1) ^ 2 + 1) * (8 * (2 * L + 2 + k) + 20) ≤
      2 ^ 10 * (L + k + 1) ^ 3 := fun L => by
    have h1 : 20 * (L + 1) ^ 2 + 1 ≤ 21 * (L + k + 1) ^ 2 := by nlinarith [Nat.le_add_right L k]
    have h2 : 8 * (2 * L + 2 + k) + 20 ≤ 36 * (L + k + 1) := by omega
    have hcube : (L + k + 1) ^ 3 = (L + k + 1) ^ 2 * (L + k + 1) := by ring
    nlinarith
  exact (hle.trans_eq (Nat.mul_assoc _ _ _)).trans ((Nat.mul_le_mul_left _
    (hmul (encCNF φ).length)).trans_eq (by rw [← Nat.mul_assoc, ← Nat.pow_add]))

/-- One Ogihara elimination step: if `l.length ≥ limit`, drop the index identified by the
membership-comparability oracle `f` on the `k` bit-group disjunctions. -/
private def ogiharaPruneOne (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ) (k limit : ℕ)
    (l : List (List Bool)) : List (List Bool) :=
  if limit ≤ l.length then
    let queries := (List.range k).map (ogiharaGroupCNF φ limit l)
    let j := min (limit - 1) (ofBits (f queries))
    l.take j ++ l.drop (j + 1)
  else l

/-- Full Ogihara level pruning: repeat `ogiharaPruneOne` `l.length` times so the surviving list
has length `< limit` (at most `limit - 1`). -/
private def ogiharaPrune (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ) (k limit : ℕ)
    (l : List (List Bool)) : List (List Bool) :=
  (ogiharaPruneOne f φ k limit)^[l.length] l

private theorem ogiharaPruneOne_mem {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    {l : List (List Bool)} {u : List Bool} (hu : u ∈ ogiharaPruneOne f φ k limit l) :
    u ∈ l := by
  unfold ogiharaPruneOne at hu
  split_ifs at hu
  · rcases List.mem_append.mp hu with h1 | h2
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop h2
  · exact hu

private theorem ogiharaPruneOne_length {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    (hlim : 1 ≤ limit) (l : List (List Bool)) :
    (ogiharaPruneOne f φ k limit l).length =
      if limit ≤ l.length then l.length - 1 else l.length := by
  unfold ogiharaPruneOne
  split_ifs with hle
  · set j := min (limit - 1) (ofBits (f ((List.range k).map (ogiharaGroupCNF φ limit l))))
    have hj : j < l.length := (Nat.min_le_left _ _).trans_lt (by omega)
    rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hj.le]
    omega
  · rfl

private theorem ogiharaPrune_length_le {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    (hlim : 1 ≤ limit) (l : List (List Bool)) :
    (ogiharaPrune f φ k limit l).length ≤ limit - 1 := by
  have hiter : ∀ t : ℕ, ((ogiharaPruneOne f φ k limit)^[t] l).length ≤
      max (limit - 1) (l.length - t) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ogiharaPruneOne_length hlim]
      split_ifs <;> omega
  simpa [ogiharaPrune] using hiter l.length

private theorem ogiharaPruneOne_iterate_mem {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ}
    {k limit : ℕ} {l : List (List Bool)} (t : ℕ) :
    ∀ u ∈ (ogiharaPruneOne f φ k limit)^[t] l, u ∈ l := by
  induction t with
  | zero => intro _ hu; exact hu
  | succ t ih =>
    intro u hu
    rw [Function.iterate_succ_apply'] at hu
    exact ih u (ogiharaPruneOne_mem hu)

private theorem ogiharaPrune_mem {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    {l : List (List Bool)} {u : List Bool} (hu : u ∈ ogiharaPrune f φ k limit l) : u ∈ l :=
  ogiharaPruneOne_iterate_mem l.length u hu

private theorem ogiharaGroupCNF_mem_SAT_iff_testBit {φ : CNF ℕ} {k j₀ t : ℕ}
    {l : List (List Bool)} (hj₀ : j₀ < l.length) (hj₀2k : j₀ < 2 ^ k)
    (hulen : ∀ u ∈ l, u.length ≤ φ.vars.length)
    (hpref : (φ, l[j₀]) ∈ witnessTree.prefixSet)
    (huniq : ∀ idx (hidx : idx < l.length), (φ, l[idx]) ∈ witnessTree.prefixSet → idx = j₀) :
    ogiharaGroupCNF φ (2 ^ k) l t ∈ SAT ↔ j₀.testBit t = true := by
  rw [ogiharaGroupCNF, orCNF_mem_SAT_iff fun ψ hψ v hv => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hψ
    exact lt_freshVar (vars_prefixFormula_subset φ p.1 hv)]
  constructor
  · rintro ⟨ψ, hψ_mem, hψ_sat⟩
    obtain ⟨⟨u, m⟩, hm_filt, rfl⟩ := List.mem_map.mp hψ_mem
    obtain ⟨hm_zip, hm_bit⟩ := List.mem_filter.mp hm_filt
    obtain ⟨m', hm', hm_eq⟩ := List.getElem_of_mem hm_zip
    have hm_lt : m' < 2 ^ k ∧ m' < l.length := by
      rw [List.length_zipIdx, List.length_take] at hm'; omega
    simp only [List.getElem_zipIdx, List.getElem_take, Nat.zero_add, Prod.mk.injEq] at hm_eq
    rcases hm_eq with ⟨rfl, rfl⟩
    exact (huniq m' hm_lt.2
      ((units_zip_append_mem_SAT_iff (hulen _ (List.getElem_mem hm_lt.2))).mp hψ_sat)) ▸ hm_bit
  · intro htb
    refine ⟨prefixFormula φ l[j₀], List.mem_map.mpr ⟨(l[j₀], j₀), List.mem_filter.mpr
      ⟨List.mem_iff_getElem.mpr ⟨j₀, by rw [List.length_zipIdx, List.length_take]; omega,
        by simp⟩, htb⟩, rfl⟩,
      (units_zip_append_mem_SAT_iff (hulen _ (List.getElem_mem hj₀))).mpr hpref⟩

private theorem ogiharaPruneOne_preserves_prefix {f : List (CNF ℕ) → List Bool}
    {g : ℕ → ℕ} {φ : CNF ℕ} {k B : ℕ}
    (hf : ∀ xs : List (CNF ℕ), g (maxEncodedLen encCNF xs) ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun ψ => decide (ψ ∈ SAT)))
    {l : List (List Bool)} (hulen : ∀ u ∈ l, u.length ≤ φ.vars.length)
    (hB : ∀ t < k, (encCNF (ogiharaGroupCNF φ (2 ^ k) l t)).length + 1 ≤ B) (hB1 : 1 ≤ B)
    (hg : ∀ N, N + 1 ≤ B → g N ≤ k)
    (hex : ∃ u ∈ l, (φ, u) ∈ witnessTree.prefixSet) :
    ∃ u ∈ ogiharaPruneOne f φ k (2 ^ k) l, (φ, u) ∈ witnessTree.prefixSet := by
  classical
  unfold ogiharaPruneOne
  split_ifs with hle
  · set queries := (List.range k).map (ogiharaGroupCNF φ (2 ^ k) l)
    have hq_len : queries.length = k := by simp [queries]
    have hmax_le : maxEncodedLen encCNF queries ≤ B - 1 := maxEncodedLen_le encCNF fun ψ hψ => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
      exact Nat.le_sub_one_of_lt (hB t (List.mem_range.mp ht))
    obtain ⟨hv_len, hv_ne⟩ := hf queries ((hg _ (by omega)).trans_eq hq_len.symm)
    have hlt2k := (hv_len.trans hq_len) ▸ ofBits_lt_two_pow (f queries)
    let j₀ := ofBits (f queries)
    dsimp only
    rw [min_eq_right (by omega)]
    by_contra hnone
    push Not at hnone
    have huniq : ∀ idx (hidx : idx < l.length), (φ, l[idx]) ∈ witnessTree.prefixSet → idx = j₀ :=
      fun idx hidx hpref => by_contra fun hne => hnone l[idx] (by
        have hj₀_lt : j₀ < l.length := hlt2k.trans_le hle
        rw [← List.eraseIdx_eq_take_drop_succ]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact List.mem_iff_getElem.mpr ⟨idx, by rw [List.length_eraseIdx_of_lt hj₀_lt]; omega,
            by rw [List.getElem_eraseIdx_of_lt _ hlt]⟩
        · exact List.mem_iff_getElem.mpr ⟨idx - 1,
            by rw [List.length_eraseIdx_of_lt hj₀_lt]; omega,
            by rw [List.getElem_eraseIdx_of_ge _ (Nat.le_sub_one_of_lt hgt)]; congr 1; omega⟩) hpref
    obtain ⟨u₀, hu₀_mem, hu₀_pref⟩ := hex
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu₀_mem
    obtain rfl := huniq idx hidx hu₀_pref
    refine hv_ne (List.ext_getElem (by simp [hv_len]) fun t ht _ => ?_)
    have ht_k : t < k := by omega
    rw [List.getElem_map, Bool.eq_iff_iff, decide_eq_true_eq,
      show queries[t]'(by omega) = ogiharaGroupCNF φ (2 ^ k) l t from by simp [queries],
      ogiharaGroupCNF_mem_SAT_iff_testBit hidx hlt2k hulen hu₀_pref huniq]
    change (f queries)[t] = true ↔ (ofBits (f queries)).testBit t = true
    rw [ofBits_eq_lsbValue, testBit_lsbValue, List.getD_eq_getElem _ _ ht]
  · exact hex

private theorem ogihara_const_cube {a b C : ℕ} :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let d₁ := 3 * a + 1
    let d₂ := a * (13 + Ec) + C + b + 1
    (d₁ + d₂ + 1) ^ 3 < 2 ^ Ec := by
  intro M₀ Ec d₁ d₂
  have hM0 : 4 ≤ M₀ ∧ a ≤ M₀ := by dsimp [M₀]; omega
  have h2 : d₁ + d₂ + 1 = a * Ec + (16 * a + b + C + 3) := by dsimp [d₁, d₂]; ring
  have h3 : 16 * a + b + C + 3 ≤ M₀ := by dsimp [M₀]; omega
  have hconst_base : d₁ + d₂ + 1 < 2 ^ (2 * M₀ + 4) := by
    have h2M : M₀ ≤ 2 ^ M₀ := Nat.lt_two_pow_self.le
    calc d₁ + d₂ + 1 ≤ M₀ * (Ec + 1) := by nlinarith
      _ ≤ 10 * (M₀ * M₀) := by dsimp [Ec]; nlinarith
      _ < 2 ^ 4 * (2 ^ M₀ * 2 ^ M₀) :=
          (by nlinarith : 10 * (M₀ * M₀) < 16 * (M₀ * M₀)).trans_le
            (Nat.mul_le_mul (by decide) (Nat.mul_le_mul h2M h2M))
      _ = 2 ^ (2 * M₀ + 4) := by simp only [← Nat.pow_add]; ring_nf
  exact (Nat.pow_lt_pow_left hconst_base (by decide)).trans_eq
    (by rw [← Nat.pow_mul]; congr 1; dsimp [Ec]; ring)

private theorem ogihara_param_bound {a b C : ℕ} (hab : a < b) (L N : ℕ) :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let d₁ := 3 * a + 1
    let d₂ := a * (13 + Ec) + C + b + 1
    let k := d₁ * Nat.log 2 (L + 2) + d₂
    N + 1 ≤ 2 ^ (k + 10) * (L + k + 1) ^ 3 → (a * Nat.log 2 (N + 1) + C) / b + 1 ≤ k := by
  intro M₀ Ec d₁ d₂ k hN
  have hLk_le : L + k + 1 ≤ (d₁ + d₂ + 1) * (L + 2) := by
    have hlog : Nat.log 2 (L + 2) ≤ L + 2 := Nat.log_le_self 2 (L + 2)
    dsimp [k]; nlinarith
  have hL2 : (L + 2) ^ 3 < 2 ^ (3 * Nat.log 2 (L + 2) + 3) := calc
    (L + 2) ^ 3 < (2 ^ (Nat.log 2 (L + 2) + 1)) ^ 3 :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) (L + 2)) (by decide)
    _ = 2 ^ (3 * Nat.log 2 (L + 2) + 3) := by rw [← Nat.pow_mul]; ring
  have hN_lt : N + 1 < 2 ^ (k + 13 + 3 * Nat.log 2 (L + 2) + Ec) := calc
    N + 1 ≤ 2 ^ (k + 10) * (L + k + 1) ^ 3 := hN
    _ ≤ 2 ^ (k + 10) * ((d₁ + d₂ + 1) * (L + 2)) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLk_le 3)
    _ < 2 ^ (k + 10) * (2 ^ Ec * 2 ^ (3 * Nat.log 2 (L + 2) + 3)) := by
        rw [Nat.mul_pow]
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul'' ogihara_const_cube hL2) (by positivity)
    _ = 2 ^ (k + 13 + 3 * Nat.log 2 (L + 2) + Ec) := by simp only [← Nat.pow_add]; congr 1; ring
  have hlogN := (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero N) hN_lt).le
  have hmul : a * Nat.log 2 (N + 1) + C + b ≤ b * k := by
    have h1 : a * Nat.log 2 (N + 1) ≤ a * k + 3 * a * Nat.log 2 (L + 2) + a * (13 + Ec) := by
      have := Nat.mul_le_mul_left a hlogN; linarith
    have hlog_mul : 3 * a * Nat.log 2 (L + 2) ≤ d₁ * Nat.log 2 (L + 2) :=
      Nat.mul_le_mul_right _ (by dsimp [d₁]; omega)
    have hk_ge : 3 * a * Nat.log 2 (L + 2) + a * (13 + Ec) + C + b ≤ k := by dsimp [k, d₂]; omega
    have h2 : k ≤ (b - a) * k := Nat.le_mul_of_pos_left k (by omega)
    have hsplit : a * k + (b - a) * k = b * k := by rw [← Nat.add_mul, Nat.add_sub_cancel' hab.le]
    omega
  calc (a * Nat.log 2 (N + 1) + C) / b + 1
      = (a * Nat.log 2 (N + 1) + C + b) / b := (Nat.add_div_right _ (by omega)).symm
    _ ≤ (b * k) / b := Nat.div_le_div_right hmul
    _ = k := Nat.mul_div_cancel_left k (by omega)

private theorem computableInPolyTime_pow_log (d₁ d₂ : ℕ) :
    ComputableInPolyTime (fun L : ℕ => 2 ^ (d₁ * Nat.log 2 (L + 2) + d₂)) encUnary encUnary := by
  have hmin : ComputableInPolyTime
      (fun L : ℕ => min (L + 2) (2 ^ Nat.log 2 (L + 2))) encUnary encUnary :=
    ComputableInPolyTime.binary_min_unary' (by polytime)
      (ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_log_two.comp (by polytime)))
  have hbase := hmin.of_enc_eq fun L =>
    congrArg encUnary (min_eq_right (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))).symm
  exact (by polytime : ComputableInPolyTime
    (fun L : ℕ => 2 ^ d₂ * (2 ^ Nat.log 2 (L + 2)) ^ d₁) encUnary encUnary).of_enc_eq fun L =>
      congrArg encUnary (by rw [Nat.pow_add, Nat.mul_comm (2 ^ d₂), ← Nat.pow_mul, Nat.mul_comm d₁])

private theorem computableInPolyTime_ogiharaGroupCNF :
    ComputableInPolyTime
      (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ =>
        ogiharaGroupCNF p.1.1.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits)) encUnary)
      encCNF := by
  let T := ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ
  let encArg :=
    encProd (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits)) encUnary
  let encRow := encProd encArg (encProd encBits encUnary)
  have hpref : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => prefixFormula p.1 p.2) (encProd encCNF encBits) encCNF := by
    have : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.2)
        (encProd encCNF encBits) (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp (by fun_prop)
    fun_prop [prefixFormula, units, encCNF]
  have htake := (ComputableInPolyTime.zipIdx encBits).comp (ComputableInPolyTime.listTakeWithInput
    (by polytime : ComputableInPolyTime (fun p : T => p.1.2) encArg (encList encBits))
    (by polytime : ComputableInPolyTime (fun p : T => p.1.1.2.2) encArg encUnary))
  have hfilt := ComputableInPolyTime.binary_testBit
    (ComputableInPolyTime.unary_to_binary.comp
      (by polytime : ComputableInPolyTime (fun p : T × (List Bool × ℕ) => p.2.2) encRow encUnary))
    (by polytime : ComputableInPolyTime (fun p : T × (List Bool × ℕ) => p.1.2) encRow encUnary)
  have hpair : ComputableInPolyTime (fun p : T × (List Bool × ℕ) => (p.1.1.1.1, p.2.1))
      encRow (encProd encCNF encBits) := by polytime
  exact computableInPolyTime_orCNF (computableInPolyTime_freshVar.comp (by polytime))
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput htake hfilt)
      (hpref.comp hpair))

private theorem computableInPolyTime_ogiharaPruneOne {f : List (CNF ℕ) → List Bool}
    (hf : ComputableInPolyTime f (encList encCNF) encBits) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        ogiharaPruneOne f p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits))
      (encList encBits) := by
  let T := (CNF ℕ × (ℕ × ℕ)) × List (List Bool)
  let encIn := encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits)
  have hlim : ComputableInPolyTime (fun p : T => p.1.2.2) encIn encUnary := by polytime
  have hl : ComputableInPolyTime (fun p : T => p.2) encIn (encList encBits) := by polytime
  have hqs := ComputableInPolyTime.listTabulate
    (by polytime : ComputableInPolyTime (fun p : T => p.1.2.1) encIn encUnary)
    (g := fun p t => ogiharaGroupCNF p.1.1 p.1.2.2 p.2 t) computableInPolyTime_ogiharaGroupCNF
  have hj := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_sub.comp (hlim.prod (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.bitsToNat.comp (hf.comp hqs))
  have hdel := ComputableInPolyTime.listAppend' (ComputableInPolyTime.listTakeWithInput hl hj)
    (ComputableInPolyTime.listDropWithInput hl
      (ComputableInPolyTime.unary_add.comp (hj.prod (ComputableInPolyTime.const 1))))
  exact (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le.comp
    (hlim.prod ((ComputableInPolyTime.length_list encBits).comp hl))) hdel hl).of_enc_eq
    fun p => by simp [ogiharaPruneOne]

private theorem computableInPolyTime_ogiharaPrune {f : List (CNF ℕ) → List Bool}
    (hf : ComputableInPolyTime f (encList encCNF) encBits) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        ogiharaPrune f p.1.1 p.1.2.1 p.1.2.2 (WitnessTree.expand p.2))
      (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits))
      (encList encBits) := by
  let encP := encProd encCNF (encProd encUnary encUnary)
  have hexp : ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) => WitnessTree.expand p.2)
      (encProd encP (encList encBits)) (encList encBits) := by
    unfold WitnessTree.expand
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd encP _) (by polytime)
  have hsub_len : ∀ (p : CNF ℕ × (ℕ × ℕ)) (l : List (List Bool)) (i : ℕ),
      (encList encBits ((ogiharaPruneOne f p.1 p.2.1 p.2.2)^[i] l)).length ≤
        (encList encBits l).length := fun p l i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine (length_encList_sublist encBits ?_).trans ih
      set cur := (ogiharaPruneOne f p.1 p.2.1 p.2.2)^[i] l
      unfold ogiharaPruneOne; split_ifs
      · set j := min (p.2.2 - 1)
            (ofBits (f ((List.range p.2.1).map (ogiharaGroupCNF p.1 p.2.2 cur))))
        have hdrop : (cur.drop (j + 1)).Sublist (cur.drop j) := by
          rw [← List.drop_drop]; exact List.drop_sublist 1 (cur.drop j)
        simpa [List.take_append_drop] using (List.Sublist.refl (cur.take j)).append hdrop
      · exact List.Sublist.refl cur
  exact ComputableInPolyTime.iterateWith (par := Prod.fst)
    (count := fun p => (WitnessTree.expand p.2).length) (init := fun p => WitnessTree.expand p.2)
    (step := fun par s => ogiharaPruneOne f par.1 par.2.1 par.2.2 s)
    (ComputableInPolyTime.fst encP _) ((ComputableInPolyTime.length_list encBits).comp hexp) hexp
    (computableInPolyTime_ogiharaPruneOne hf)
    (bound := fun p => (encList encBits (WitnessTree.expand p.2)).length)
    hexp.polyBounded_length fun p i _ => hsub_len p.1 (WitnessTree.expand p.2) i

private theorem ogiharaPrune_preserves_prefix {a b C : ℕ} (hab : a < b)
    {f : List (CNF ℕ) → List Bool}
    (hspec : ∀ xs : List (CNF ℕ),
      (a * Nat.log 2 (maxEncodedLen encCNF xs + 1) + C) / b + 1 ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun ψ => decide (ψ ∈ SAT)))
    (φ : CNF ℕ) {depth : ℕ} (hdepth : depth ≤ φ.vars.length) {l : List (List Bool)}
    (hlen : ∀ u ∈ l, u.length = depth)
    (hex : ∃ u ∈ l, (φ, u) ∈ witnessTree.prefixSet) :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let k := (3 * a + 1) * Nat.log 2 ((encCNF φ).length + 2) + (a * (13 + Ec) + C + b + 1)
    ∃ u ∈ ogiharaPrune f φ k (2 ^ k) l, (φ, u) ∈ witnessTree.prefixSet := by
  intro M₀ Ec k
  have hkeep : ∀ t : ℕ, ∃ u ∈ (ogiharaPruneOne f φ k (2 ^ k))^[t] l,
      (φ, u) ∈ witnessTree.prefixSet := fun t => by
    induction t with
    | zero => exact hex
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ogiharaPruneOne_preserves_prefix hspec
        (fun u hu => (hlen u (ogiharaPruneOne_iterate_mem t u hu)).le.trans hdepth)
        (fun r _ => length_encCNF_ogiharaGroupCNF_le φ k _ r)
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _)))
        (fun N hN => ogihara_param_bound hab _ N hN) ih
  exact hkeep l.length

/-- **Ogihara's `c log n`-MC collapse**: if `SAT` is `c log n`-membership comparable for a constant
`c < 1` (expressed rationally as `(a * Nat.log 2 (N + 1) + C) / b + 1` with `a < b`), then
`SAT ∈ P` [Ogihara1995]. -/
theorem mem_P_of_sublogMC {a b C : ℕ} (hab : a < b)
    (hmc : PolyMembershipComparable
      (fun N => (a * Nat.log 2 (N + 1) + C) / b + 1) encCNF SAT) :
    SAT ∈ P encCNF := by
  obtain ⟨f, hf, hspec⟩ := hmc
  let M₀ := 16 * a + b + C + 4
  let Ec := 6 * M₀ + 12
  let d₁ := 3 * a + 1
  let d₂ := a * (13 + Ec) + C + b + 1
  let kFn (L : ℕ) : ℕ := d₁ * Nat.log 2 (L + 2) + d₂
  let par (φ : CNF ℕ) : CNF ℕ × (ℕ × ℕ) :=
    (φ, (kFn (encCNF φ).length, 2 ^ kFn (encCNF φ).length))
  have hkFn : ComputableInPolyTime (fun φ => d₁ * Nat.log 2 ((encCNF φ).length + 2) + d₂)
      encCNF encUnary := by polytime
  have hpar : ComputableInPolyTime par encCNF
      (encProd encCNF (encProd encUnary encUnary)) :=
    ComputableInPolyTime.id'.prod
      (hkFn.prod ((computableInPolyTime_pow_log d₁ d₂).comp (by polytime)))
  have hwidth : PolyBounded (fun φ => (encCNF φ).length)
      (fun φ => 2 ^ kFn (encCNF φ).length) :=
    ((computableInPolyTime_pow_log d₁ d₂).comp (by polytime)).polyBounded
  have hacc_pt : ComputableInPolyTime
      (fun φ => WitnessTree.acceptsWith witnessTree.len witnessTree.verify
        (fun l => ogiharaPrune f (par φ).1 (par φ).2.1 (par φ).2.2 l) φ)
      encCNF encBool :=
    witnessTree.computableInPolyTime_acceptsWith
      (prune := fun (p : CNF ℕ × (ℕ × ℕ)) l => ogiharaPrune f p.1 p.2.1 p.2.2 l)
      hpar (computableInPolyTime_ogiharaPrune hf)
      (fun _ _ _ hu => ogiharaPrune_mem hu) hwidth fun φ l =>
        (ogiharaPrune_length_le Nat.one_le_two_pow l).trans (Nat.sub_le _ 1)
  refine ⟨_, hacc_pt, fun φ => (WitnessTree.acceptsWith_iff_of_exists_mem_prune witnessTree
    (fun _ _ hu => ogiharaPrune_mem hu) fun {depth} hdepth {l} hlen hex =>
      ogiharaPrune_preserves_prefix hab hspec φ (by simpa [witnessTree_len] using hdepth) hlen
        hex).symm⟩

end SAT

/-- **Ogihara's `c log n`-MC collapse (`c < 1`)**: if `SAT` is `c log n`-membership comparable for
`c < 1`, then `P = NP` for every encoding [Ogihara1995]. -/
theorem P_eq_NP_of_SAT_sublogMC {α : Type} {a b C : ℕ} (hab : a < b)
    (hmc : PolyMembershipComparable
      (fun N => (a * Nat.log 2 (N + 1) + C) / b + 1) encCNF SAT)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT.mem_P_of_sublogMC hab hmc) enc

/-- **Ogihara's sublinear truth-table theorem**: if `SAT` reduces to a `P`-selective set via an
`O(n^{a/b})-tt` reduction with `a < b`, then `SAT ∈ P` [Ogihara1995]. -/
theorem SAT.mem_P_of_sublinearTT_mem_PSel {β : Type} {a b : ℕ} {encB : β ↪ List Bool}
    {B : Set β} (hab : a < b)
    (hred : PolyTimeSublinearTTReducible a b encCNF encB SAT B) (hB : B ∈ PSel encB) :
    SAT ∈ P encCNF :=
  let ⟨_, hmc⟩ := hred.mem_sublogMC_of_mem_PSel hab hB
  SAT.mem_P_of_sublogMC (by omega : 2 * a < 2 * b - 1) hmc

/-- **Sublinear `≤_{n^α-tt}^p`-hardness (`α < 1`) of a `P`-selective set for `NP` implies
`P = NP`** [Ogihara1995]. -/
theorem P_eq_NP_of_mem_PSel_of_sublinearTT {α β : Type} {a b : ℕ} {encB : β ↪ List Bool}
    {B : Set β} (hab : a < b)
    (hred : PolyTimeSublinearTTReducible a b encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT.mem_P_of_sublinearTT_mem_PSel hab hred hB) enc

/-- **Bounded truth-table reductions from `SAT` to a `P`-selective set place `SAT` in `P`**
[Ogihara1995]. -/
theorem SAT.mem_P_of_btt_mem_PSel {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    SAT ∈ P encCNF :=
  SAT.mem_P_of_sublinearTT_mem_PSel (by decide : 0 < 1) hred.polyTimeSublinearTTReducible hB

/-- **No `P`-selective set is `≤_{btt}^p`-hard for `NP` unless `P = NP`** [Ogihara1995]. -/
theorem P_eq_NP_of_mem_PSel_of_btt {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_sublinearTT (by decide : 0 < 1) hred.polyTimeSublinearTTReducible hB enc

/-- **No `P`-selective set is `≤_{btt}^p`-hard for `coNP` unless `P = NP`** [Ogihara1995]. -/
theorem P_eq_NP_of_mem_PSel_of_UNSAT_btt {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB UNSAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_btt (by simpa [← compl_SAT, compl_compl] using hred.compl_left) hB enc

/-! ### Unbounded truth-table reductions from `SAT` to `P`-selective sets -/

private theorem witnessBit_mem_NP {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    {q : α × ℕ | ∃ w : List Bool, w.length = p.eval (enc q.1).length ∧
      V (q.1, w) = true ∧ w.getD q.2 false = true} ∈ NP (encProd enc encUnary) := by
  let encIn := encProd (encProd enc encUnary) encBits
  let V' (x : (α × ℕ) × List Bool) : Bool :=
    let w := x.2.take (p.eval (enc x.1.1).length)
    V (x.1.1, w) && w.getD x.1.2 false
  have hV' : ComputableInPolyTime V' encIn encBool := by
    have ha : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => x.1.1) encIn enc := by polytime
    have hi : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => x.1.2) encIn encUnary := by
      polytime
    have hlen : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => p.eval (enc x.1.1).length)
        encIn encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (by polytime)
    have hw : ComputableInPolyTime
        (fun x : (α × ℕ) × List Bool => x.2.take (p.eval (enc x.1.1).length)) encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by polytime) hlen
    exact ComputableInPolyTime.bool_and.comp
      ((hV.comp (ha.prod hw)).prod (ComputableInPolyTime.bitsGetDWithInput hw hi false))
  refine mem_NP.mpr ⟨p, V', hV', fun ⟨a, i⟩ => ?_⟩
  have hle : p.eval (enc a).length ≤ p.eval (encProd enc encUnary (a, i)).length :=
    p.eval_mono (length_le_encProd_left enc encUnary (a, i))
  constructor
  · rintro ⟨w, hw, hVw, hbit⟩
    refine ⟨w ++ List.replicate (p.eval (encProd enc encUnary (a, i)).length - w.length) false,
      by simp only [List.length_append, List.length_replicate, hw]; omega, ?_⟩
    simp only [V', ← hw, List.take_left, hVw, hbit, Bool.and_self]
  · rintro ⟨w, hw, hVw⟩
    simp only [V', Bool.and_eq_true] at hVw
    exact ⟨w.take (p.eval (enc a).length), by rw [List.length_take, hw, Nat.min_eq_left hle],
      hVw.1, hVw.2⟩

/-- **Toda's `P = UP` collapse**: if `SAT` reduces via an unbounded polynomial-time truth-table
reduction to a `P`-selective set, then every language in `UP` lies in `P` [Toda1991Selective]. -/
theorem UP.mem_P_of_SAT_tt_mem_PSel {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {B : Set β} (hL : L ∈ UP enc)
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    L ∈ P enc := by
  classical
  obtain ⟨p, V, hV, hle1, hiff⟩ := mem_UP.mp hL
  let WBit : Set (α × ℕ) := {q | ∃ w : List Bool, w.length = p.eval (enc q.1).length ∧
    V (q.1, w) = true ∧ w.getD q.2 false = true}
  have hWBit_tt : PolyTimeTruthTableReducible (encProd enc encUnary) encB WBit B :=
    ((CookLevin.SAT_npHard _ _ (witnessBit_mem_NP hV)).polyTimeTruthTableReducible).trans hred
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hWred⟩ := hWBit_tt
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  let batch (a : α) : List (α × ℕ) := (List.range (p.eval (enc a).length)).map fun i => (a, i)
  let decider (a : α) : Bool := (batchCandidates r q d g (batch a)).any fun w => V (a, w)
  have hbatch : ComputableInPolyTime batch enc (encList (encProd enc encUnary)) :=
    ComputableInPolyTime.listTabulate
      ((ComputableInPolyTime.unary_eval p).comp (by polytime)) (by polytime)
  have hdec : ComputableInPolyTime decider enc encBool :=
    ComputableInPolyTime.anyWithInput
      ((computableInPolyTime_batchCandidates hr hq hd hg).comp hbatch) hV
  refine ⟨decider, hdec, fun a => ?_⟩
  rw [hiff a]
  constructor
  · intro h1
    set m := p.eval (enc a).length
    obtain ⟨w₀, hw₀_len, hw₀_V⟩ := acceptCount_pos_iff.mp (by omega : 0 < acceptCount V a m)
    have hvec : (batch a).map (fun x => decide (x ∈ WBit)) = w₀ := by
      refine List.ext_getElem (by simp [batch, m, hw₀_len]) fun i hi _ => ?_
      have hi' : i < m := by simpa [batch, m] using hi
      simp only [batch, List.getElem_map, List.getElem_range]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨w, hw, hVw, hbit⟩ => ?_, fun hbit => ⟨w₀, hw₀_len, hw₀_V, ?_⟩⟩
      · rw [← eq_of_acceptCount_le_one (hle1 a) hw₀_len hw₀_V hw hVw] at hbit
        rwa [List.getD_eq_getElem _ _ (by omega : i < w₀.length)] at hbit
      · rwa [List.getD_eq_getElem _ _ (by omega : i < w₀.length)]
    exact List.any_eq_true.mpr
      ⟨w₀, hvec ▸ trueVec_mem_batchCandidates hsel hWred (batch a), hw₀_V⟩
  · intro hdecT
    obtain ⟨w, hw_mem, hw_V⟩ := List.any_eq_true.mp hdecT
    have hw_len : w.length = p.eval (enc a).length := by
      simpa [batch] using length_of_mem_batchCandidates hw_mem
    have hpos : 0 < acceptCount V a (p.eval (enc a).length) :=
      acceptCount_pos_iff.mpr ⟨w, hw_len, hw_V⟩
    have := hle1 a; omega

/-- **Toda's theorem (`P = UP`)**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set, then
`P = UP` for every encoding [Toda1991Selective]. -/
theorem P_eq_UP_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = UP enc :=
  Set.Subset.antisymm P_subset_UP fun _ hL => UP.mem_P_of_SAT_tt_mem_PSel hL hred hB

/-- **Toda's `PromiseUSAT` solver**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set, then
`PromiseUSAT ∈ PromiseP encCNF` [Toda1991Selective]. -/
theorem PromiseUSAT_mem_PromiseP_of_SAT_tt_mem_PSel {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    PromiseUSAT ∈ PromiseP encCNF := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hSAT⟩ := hred
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  let batch (φ : CNF ℕ) : List (CNF ℕ) := φ.vars.map fun v => [(v, true)] :: φ
  let f (φ : CNF ℕ) : Bool :=
    (batchCandidates r q d g (batch φ)).any fun w => SAT.verifier (φ, w)
  have hbatch : ComputableInPolyTime batch encCNF (encList encCNF) :=
    ComputableInPolyTime.mapWithInput SAT.computableInPolyTime_vars
      (SAT.computableInPolyTime_cons
        (ComputableInPolyTime.cons' (by polytime) (by polytime)) (by polytime))
  have hf : ComputableInPolyTime f encCNF encBool :=
    ComputableInPolyTime.anyWithInput
      ((computableInPolyTime_batchCandidates hr hq hd hg).comp hbatch)
      SAT.computableInPolyTime_verifier
  refine mem_PromiseP_iff.mpr
    ⟨f, hf, solvedBy_PromiseUSAT_iff.mpr ⟨fun φ hφ => ?_, fun φ hfT => ?_⟩⟩
  · obtain ⟨σ, hσ, huniq⟩ := hφ
    have hvec : (batch φ).map (fun ψ => decide (ψ ∈ SAT)) = φ.vars.map σ := by
      simp only [batch, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨τ, hτ⟩ => ?_, fun hσv => ⟨σ, by simp [hσ, hσv]⟩⟩
      simp only [CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.and_eq_true, beq_iff_eq] at hτ
      rw [← huniq τ hτ.2 v hv, hτ.1]
    have hver : SAT.verifier (φ, φ.vars.map σ) = true :=
      (CNF.eval_congr fun _ hv => SAT.assignment_vars_map φ σ hv).trans hσ
    exact List.any_eq_true.mpr
      ⟨φ.vars.map σ, hvec ▸ trueVec_mem_batchCandidates hsel hSAT (batch φ), hver⟩
  · obtain ⟨w, -, hV⟩ := List.any_eq_true.mp hfT
    exact ⟨SAT.assignment φ w, hV⟩

/-- **Toda + Valiant–Vazirani (`NP = RP`)**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set,
then `NP = RP` for every encoding [Toda1991Selective], [ValiantVazirani1986]. -/
theorem NP_eq_RP_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : NP enc = RP enc :=
  NP_eq_RP_of_PromiseUSAT_mem_PromiseP (PromiseUSAT_mem_PromiseP_of_SAT_tt_mem_PSel hred hB) enc

/-- **`P`-selective sets only truth-table absorb `P/poly` languages**: if `L ≤ₜₜᵖ B` and
`B ∈ PSel`, then `L ∈ P/poly` [Ko1983]. -/
theorem PolyTimeTruthTableReducible.mem_PPolyOn_of_mem_PSel {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (hred : PolyTimeTruthTableReducible encA encB L B) (hB : B ∈ PSel encB) :
    L ∈ PPolyOn encA :=
  hred.mem_PPolyOn (PSel_subset_PPolyOn hB)

/-- **Ko + Karp–Lipton (`PH = Σ₂^P`)**: if `SAT` is `≤ₜₜᵖ`-reducible to a `P`-selective set, then
the polynomial hierarchy collapses to its second level for every encoding [Ko1983],
[KarpLipton1980]. -/
theorem PH_eq_SigmaP_two_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_SAT (hred.mem_PPolyOn_of_mem_PSel hB)

end Cslib.Complexity
