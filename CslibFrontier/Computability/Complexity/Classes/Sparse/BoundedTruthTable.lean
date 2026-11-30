/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP.WitnessTree
public import CslibFrontier.Computability.Complexity.Classes.Sparse.Hausdorff
public import CslibFrontier.Computability.Complexity.Classes.Sparse.Prune
public import CslibFrontier.Computability.Complexity.Problems.SAT.LeftSet
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Sparse sets hard for `NP` under bounded truth-table reductions

Every problem `A ∈ NP` with a binary witness tree `T : Cslib.Complexity.WitnessTree enc A` whose
left set reduces by a polynomial-time bounded truth-table reduction to a problem that reduces
conjunctively to a sparse problem lies in `P`
(`Cslib.Complexity.BTT.mem_P_of_leftSet_polyTimeCTTReducible`)
[Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992]. Since the left set of `SAT`
reduces to `SAT` (`Cslib.Complexity.SAT.witnessTree_leftSet_polyTimeReducible_SAT`), if `SAT` (or
`UNSAT`, by closure of bounded truth-table reductions under complement) reduces by a bounded
truth-table reduction to a sparse problem (or to a problem conjunctively reducible to a sparse
problem), then `SAT ∈ P` and `P = NP` (`Cslib.Complexity.BTT.P_eq_NP_of_polyTimeCTTReducible`,
`Cslib.Complexity.BTT.P_eq_NP_of_mem_SPARSE`, `Cslib.Complexity.BTT.P_eq_NP_of_UNSAT_mem_SPARSE`),
a theorem of Ogiwara and Watanabe [OgiwaraWatanabe1991],
[Arvind, Köbler and Mundhenk, Section 1][ArvindKoblerMundhenk1992].

The procedure searches the binary witness tree of an instance `x` level by level
(`Cslib.Complexity.WitnessTree.acceptsWith`). A node `u` of length `k ≤ T.len x` padded with
`false` to length `T.len x` belongs to `T.leftSet` exactly when `u` is lexicographically at most
the largest valid prefix of level `k` (`Cslib.Complexity.WitnessTree.pad_mem_leftSet_iff_le`).
The bounded truth-table reduction gives `T.leftSet` a Hausdorff decomposition
`⋃ d < D, C (2 d) \ C (2 d + 1)` with decreasing sets `C j`
(`Cslib.Complexity.BTT.eq_true_iff_exists_hausdorff`), each with a conjunctive reduction to a
tally problem (`Cslib.Complexity.BTT.exists_polyTimeCTTReducible_hausdorff`). Each node asks the
queries of `(x, WitnessTree.pad (T.len x) u)` for each `C j`, and `PRUNE`
(`Cslib.Complexity.BTT.prune`) keeps the largest valid prefix
(`Cslib.Complexity.BTT.getElem_mem_prune`) and polynomially many nodes: the queries are unary
numbers bounded by a polynomial `M` in the encoded length of `x`, so at most `M + 1` of them lie
in a target.

## Main definitions

* `Cslib.Complexity.BTT.accepts`: the left-set decision procedure for any witness tree.

## Main results

* `Cslib.Complexity.BTT.accepts_iff`: the procedure decides membership in `A` when the queries come
  from conjunctive reductions of the sets of a Hausdorff decomposition of `T.leftSet`, with bounded
  values.
* `Cslib.Complexity.BTT.computableInPolyTime_accepts`: the procedure is polynomial-time.
* `Cslib.Complexity.BTT.mem_P_of_leftSet_polyTimeCTTReducible`: **Arvind–Köbler–Mundhenk Theorem
  3.4**, if the left set of `T : WitnessTree enc A` lies in `R_btt(R_ctt(SPARSE))`, then `A ∈ P`.
* `Cslib.Complexity.BTT.SAT_mem_P_of_polyTimeCTTReducible`, `Cslib.Complexity.BTT.SAT_mem_P`,
  `Cslib.Complexity.BTT.SAT_mem_P_of_UNSAT`: `SAT ∈ P` from bounded truth-table reductions of `SAT`
  or `UNSAT` to `R_ctt(SPARSE)` or `SPARSE`.
* `Cslib.Complexity.BTT.P_eq_NP_of_polyTimeCTTReducible`,
  `Cslib.Complexity.BTT.P_eq_NP_of_mem_SPARSE`,
  `Cslib.Complexity.BTT.P_eq_NP_of_UNSAT_mem_SPARSE`: the resulting collapses `P = NP`.

## References

* [V. Arvind, J. Köbler, M. Mundhenk, *On Bounded Truth-Table, Conjunctive, and Randomized
  Reductions to Sparse Sets*][ArvindKoblerMundhenk1992]
* [M. Ogiwara, O. Watanabe, *On polynomial-time bounded truth-table reducibility of NP sets to
  sparse sets*][OgiwaraWatanabe1991]
-/

public section

namespace Cslib.Complexity.BTT

open Turing.MultiTapeTM

/-- **The decision procedure** for a witness tree of depth `len` and verifier `verify`, with queries
`key`, bound `s` and `D` depths: search the binary prefix tree of `x` in decreasing lexicographic
order, pruning each level with `PRUNE` on the level in increasing order, where node `u` asks
`key j (x, WitnessTree.pad (len x) u)` for the `j`-th set; accept when a surviving leaf is accepted
by `verify`. -/
@[expose] def accepts {α : Type} (len : α → ℕ) (verify : α × List Bool → Bool)
    (key : ℕ → α × List Bool → List ℕ) (D s : ℕ) (x : α) : Bool :=
  WitnessTree.acceptsWith len verify
    (fun l => (prune (fun j u => key j (x, WitnessTree.pad (len x) u)) s D l.reverse).reverse) x

/-! ### Correctness -/

section Correctness

variable {α : Type} {enc : α ↪ List Bool} {A : Set α} (T : WitnessTree enc A) {x : α}
  {C : ℕ → α × List Bool → Prop} {key : ℕ → α × List Bool → List ℕ} {K : ℕ → Set ℕ} {D M s : ℕ}

/-- **Pruning keeps the largest valid prefix.** On a level in decreasing order, read in increasing
order, the padded nodes in `T.leftSet` are exactly those up to the largest valid prefix `c`, and
`T.leftSet` has the Hausdorff decomposition given by the sets `C j`. -/
private theorem mem_prune_of_isLargestPrefix (hnest : ∀ j p, C (j + 1) p → C j p)
    (hleft : ∀ p, p ∈ T.leftSet ↔ ∃ d < D, C (2 * d) p ∧ ¬C (2 * d + 1) p)
    (hkey : ∀ j < 2 * D, ∀ p, C j p ↔ ∀ w ∈ key j p, w ∈ K j)
    (hM : ∀ j < 2 * D, ∀ u : List Bool, u.length ≤ T.len x →
      ∀ w ∈ key j (x, WitnessTree.pad (T.len x) u), w ≤ M)
    (hs : M + 1 ≤ s) {k : ℕ} (hk : k ≤ T.len x) {l : List (List Bool)}
    (hlen : ∀ u ∈ l, u.length = k) (hsort : l.Pairwise fun a b => b < a)
    {c : List Bool} (hcl : c ∈ l) (hlarge : T.IsLargestPrefix x c) :
    c ∈ (prune (fun j u => key j (x, WitnessTree.pad (T.len x) u)) s D l.reverse).reverse := by
  set N := l.reverse
  have hsortN := List.pairwise_reverse.2 hsort
  obtain ⟨h, hh, hNh⟩ := List.getElem_of_mem (List.mem_reverse.2 hcl : c ∈ N)
  rw [List.mem_reverse, ← hNh]
  refine getElem_mem_prune (C := fun j u => C j (x, WitnessTree.pad (T.len x) u))
    (K := fun j => {w | w ∈ K j ∧ w ≤ M}) hh (fun j _ _ => hnest j _) (fun i hi => ?_)
    (fun j hj y hy => ?_) (fun _ _ S hS => ?_)
  · rw [← hleft, T.pad_mem_leftSet_iff_le hlarge
      ((hlen _ (List.mem_reverse.1 (List.getElem_mem hi))).trans (hlen c hcl).symm)]
    refine ⟨fun hih => ?_, fun hle => by_contra fun hhi =>
      not_le_of_gt (hNh ▸ List.pairwise_iff_getElem.1 hsortN h i hh hi (by omega)) hle⟩
    rcases Nat.lt_or_eq_of_le hih with hlt | rfl
    · exact hNh ▸ (List.pairwise_iff_getElem.1 hsortN i h hi hh hlt).le
    · exact hNh ▸ le_rfl
  · have hy' : y.length ≤ T.len x := (hlen y (List.mem_reverse.1 hy)).trans_le hk
    exact (hkey j hj _).trans ⟨fun h w hw => ⟨h w hw, hM j hj y hy' w hw⟩,
      fun h w hw => (h w hw).1⟩
  · exact (Finset.card_le_card fun w hw => Finset.mem_range.2 (Nat.lt_succ_of_le (hS w hw).2)).trans
      (by simpa using hs)

/-- **Correctness of the procedure.** Let the sets `C j` decrease and give `T.leftSet` the
Hausdorff decomposition `⋃ d < D, C (2 d) \ C (2 d + 1)`. If, for each `j < 2 D`, the queries
`key j` reduce `C j` conjunctively to a set `K j` of natural numbers, the queries of the padded
nodes of the tree of `x` are at most `M`, and `s ≥ M + 1`, then the procedure accepts `x` iff
`x ∈ A`. -/
theorem accepts_iff (hnest : ∀ j p, C (j + 1) p → C j p)
    (hleft : ∀ p, p ∈ T.leftSet ↔ ∃ d < D, C (2 * d) p ∧ ¬C (2 * d + 1) p)
    (hkey : ∀ j < 2 * D, ∀ p, C j p ↔ ∀ w ∈ key j p, w ∈ K j)
    (hM : ∀ j < 2 * D, ∀ u : List Bool, u.length ≤ T.len x →
      ∀ w ∈ key j (x, WitnessTree.pad (T.len x) u), w ≤ M)
    (hs : M + 1 ≤ s) :
    accepts T.len T.verify key D s x = true ↔ x ∈ A :=
  T.acceptsWith_iff_of_isLargest_mem_prune (fun _ => List.sublist_reverse_iff.1 prune_sublist)
    (mem_prune_of_isLargestPrefix T hnest hleft hkey hM hs)

end Correctness

/-! ### Polynomial time -/

open ComputableInPolyTime

/-- **The procedure is polynomial-time**, for polynomial-time queries `key j`, a fixed number `D`
of depths and a bound `s` computed in unary. Each level keeps at most `2 D (s + 2) ^ (2 D)`
nodes. -/
theorem computableInPolyTime_accepts {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (T : WitnessTree enc A) {key : ℕ → α × List Bool → List ℕ}
    (hkey : ∀ j, ComputableInPolyTime (key j) (encPair enc encBits) (encList encUnary)) (D : ℕ)
    {s : α → ℕ} (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => accepts T.len T.verify key D (s x) x) enc encBool := by
  have hpad := T.computableInPolyTime_pad
  have hlevel : ComputableInPolyTime
      (fun q : (α × ℕ) × List (List Bool) =>
        (prune (fun j u => key j (q.1.1, WitnessTree.pad (T.len q.1.1) u)) q.1.2 D
          (WitnessTree.expand q.2).reverse).reverse)
      (encPair (encPair enc encUnary) (encList encBits)) (encList encBits) := by
    have hprune := computableInPolyTime_prune
      (encIn := encPair (encPair enc encUnary) (encList encBits))
      (encA := encBits) (encK := encUnary)
      (Q := fun (q : (α × ℕ) × List (List Bool)) j u =>
        key j (q.1.1, WitnessTree.pad (T.len q.1.1) u))
      (s := fun q => q.1.2) (N := fun q => (WitnessTree.expand q.2).reverse) D
      (fun j => by
        have hpair : ComputableInPolyTime
            (fun p : ((α × ℕ) × List (List Bool)) × List Bool => (p.1.1.1, p.2))
            (encPair (encPair (encPair enc encUnary) (encList encBits)) encBits)
            (encPair enc encBits) := by fun_prop
        exact (hkey j).comp ((((fst _ _).comp (fst _ _)).comp (fst _ _)).prod (hpad.comp hpair)))
      (by fun_prop) (by unfold WitnessTree.expand; fun_prop)
    fun_prop
  exact T.computableInPolyTime_acceptsWith (par := fun x => (x, s x))
    (prune := fun p l =>
      (prune (fun j u => key j (p.1, WitnessTree.pad (T.len p.1) u)) p.2 D l.reverse).reverse)
    (id'.prod hs) hlevel
    (fun _ _ _ hu => List.mem_reverse.1 (prune_sublist.subset (List.mem_reverse.1 hu)))
    (width := fun x => 2 * D * (s x + 2) ^ (2 * D))
    ((PolyBounded.const _).mul ((hs.polyBounded.add (.const 2)).pow _))
    fun _ _ => by simpa only [List.length_reverse] using length_prune_le

/-! ### Left sets in `R_btt(R_ctt(SPARSE))` -/

/-- **Arvind–Köbler–Mundhenk Theorem 3.4** [Arvind, Köbler and Mundhenk, Theorem 3.4]
[ArvindKoblerMundhenk1992]: if a problem `A` has a binary witness tree `T` (in particular, any
problem in `NP` via `WitnessTree.ofIsVerifier`) whose left set `T.leftSet` reduces by a bounded
truth-table reduction to a problem with a conjunctive reduction to a sparse problem, then
`A ∈ P`. -/
theorem mem_P_of_leftSet_polyTimeCTTReducible {α β γ : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {A : Set α} {B : Set β} {S : Set γ}
    (T : WitnessTree enc A) (hS : S ∈ SPARSE encC) (hB : PolyTimeCTTReducible encB encC B S)
    (h : PolyTimeBTTReducible (encPair enc encBits) encB T.leftSet B) : A ∈ P enc := by
  obtain ⟨k, r, q, d, ⟨hr, hq, hd, hk⟩, hL⟩ := h
  obtain ⟨AS, hAS⟩ := exists_polyTimeCTTReducible_encUnary_of_mem_SPARSE hS
  choose K rj qj hrqj hK using fun j =>
    exists_polyTimeCTTReducible_hausdorff (j := j) ⟨AS, hB.trans hAS⟩ hr hq hd hk
  set D := k / 2 + 1
  set key : ℕ → α × List Bool → List ℕ :=
    fun j p => (List.range (rj j p)).map fun i => qj j (p, i)
  have hkey (j : ℕ) : ComputableInPolyTime (key j) (encPair enc encBits) (encList encUnary) := by
    have := (hrqj j).1
    have := (hrqj j).2
    fun_prop
  have hpad := T.computableInPolyTime_pad
  have hnode (j : ℕ) : ComputableInPolyTime
      (fun p : α × List Bool => key j (p.1, WitnessTree.pad (T.len p.1) p.2))
      (encPair enc encBits) (encList encUnary) :=
    (hkey j).comp ((fst enc encBits).prod hpad)
  choose p hp using fun j => (hnode j).polyBounded_length.exists_polynomial
  obtain ⟨plen, hplen⟩ := T.len_polytime.polyBounded.exists_polynomial
  let M : Polynomial ℕ := ∑ j ∈ Finset.range (2 * D),
    (p j).comp (2 * Polynomial.X + 1 + plen)
  refine ⟨fun x => accepts T.len T.verify key D ((M + 1).eval (enc x).length) x,
    computableInPolyTime_accepts T hkey D ((unary_eval (M + 1)).comp (encoding_length enc)),
    fun x => (accepts_iff T (C := fun j a => Hausdorff (fun v => d (a, v))
        (truthTableAnswers (q ⁻¹' B) r a) j) (K := K) (M := M.eval (enc x).length)
      (fun _ _ ha => ha.of_succ) (fun a => ?_) (fun j _ a => by simpa [key] using hK j a)
      (fun j hj u hu w hw => ?_) (by simp)).symm⟩
  · refine (hL a).trans (eq_true_iff_exists_hausdorff
      (f := fun v => d (a, v)) (b := truthTableAnswers (q ⁻¹' B) r a) ?_)
    rw [length_truthTableAnswers]
    have := hk a
    omega
  · have hw' :=
      SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary) _ w hw
    rw [encUnary_apply, List.length_replicate] at hw'
    refine hw'.trans ((hp j (x, u)).trans ?_)
    simp only [M, Polynomial.eval_finsetSum, Polynomial.eval_comp]
    refine (Polynomial.eval_mono _ ?_).trans
      (Finset.single_le_sum (f := fun j => (p j).eval _) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hj))
    have hulen : u.length ≤ plen.eval (enc x).length := hu.trans (hplen x)
    rw [length_encPair, encBits_apply]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    omega

/-! ### Sparse sets hard for `NP` and `coNP` under bounded truth-table reductions -/

/-- **If `SAT` reduces by a bounded truth-table reduction to a problem with a conjunctive reduction
to a sparse problem, then `SAT` is in `P`** [Arvind, Köbler and Mundhenk, Theorem 3.4]
[ArvindKoblerMundhenk1992]: `SAT.witnessTree.leftSet` reduces to `SAT`, so the general left-set
theorem applies. -/
theorem SAT_mem_P_of_polyTimeCTTReducible {β γ : Type} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {B : Set β} {S : Set γ} (hS : S ∈ SPARSE encC)
    (hB : PolyTimeCTTReducible encB encC B S) (h : PolyTimeBTTReducible encCNF encB SAT B) :
    SAT ∈ P encCNF :=
  mem_P_of_leftSet_polyTimeCTTReducible SAT.witnessTree hS hB
    (SAT.witnessTree_leftSet_polyTimeReducible_SAT.polyTimeBTTReducible.trans h)

/-- **If `SAT` reduces to a sparse problem by a bounded truth-table reduction, then `SAT` is in
`P`**, a theorem of Ogiwara and Watanabe [OgiwaraWatanabe1991],
[Arvind, Köbler and Mundhenk, Section 1][ArvindKoblerMundhenk1992]. -/
theorem SAT_mem_P {β : Type} {encB : β ↪ List Bool} {S : Set β} (hS : S ∈ SPARSE encB)
    (h : PolyTimeBTTReducible encCNF encB SAT S) : SAT ∈ P encCNF :=
  SAT_mem_P_of_polyTimeCTTReducible hS (.refl encB S) h

/-- **If `UNSAT` reduces to a sparse problem by a bounded truth-table reduction, then `SAT` is in
`P`**: bounded truth-table reductions are closed under complementing the source. -/
theorem SAT_mem_P_of_UNSAT {β : Type} {encB : β ↪ List Bool} {S : Set β} (hS : S ∈ SPARSE encB)
    (h : PolyTimeBTTReducible encCNF encB UNSAT S) : SAT ∈ P encCNF :=
  SAT_mem_P hS (by simpa only [← compl_SAT, compl_compl] using h.compl_left)

/-- **`NP ⊆ R_btt(R_ctt(SPARSE))` implies `P = NP`:** if `SAT` reduces by a bounded truth-table
reduction to a problem with a conjunctive reduction to a sparse problem, then `P = NP`, for every
encoding of instances [Arvind, Köbler and Mundhenk, Theorem 3.4][ArvindKoblerMundhenk1992]. -/
theorem P_eq_NP_of_polyTimeCTTReducible {β γ : Type} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {B : Set β} {S : Set γ} (h : PolyTimeBTTReducible encCNF encB SAT B)
    (hB : PolyTimeCTTReducible encB encC B S) (hS : S ∈ SPARSE encC) {α : Type}
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P_of_polyTimeCTTReducible hS hB h) enc

/-- **Sparse sets are not hard for `NP` under bounded truth-table reductions unless `P = NP`**
(Ogiwara and Watanabe [OgiwaraWatanabe1991];
[Arvind, Köbler and Mundhenk, Section 1][ArvindKoblerMundhenk1992]): if `SAT` reduces to a sparse
problem by a polynomial-time bounded truth-table reduction, then `P = NP`, for every encoding of
instances. -/
theorem P_eq_NP_of_mem_SPARSE {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (h : PolyTimeBTTReducible encCNF encB SAT S) (hS : S ∈ SPARSE encB) {α : Type}
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P hS h) enc

/-- **Sparse sets are not hard for `coNP` under bounded truth-table reductions unless `P = NP`:**
if `UNSAT` reduces to a sparse problem by a polynomial-time bounded truth-table reduction, then
`P = NP`, for every encoding of instances. -/
theorem P_eq_NP_of_UNSAT_mem_SPARSE {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (h : PolyTimeBTTReducible encCNF encB UNSAT S) (hS : S ∈ SPARSE encB) {α : Type}
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT_mem_P_of_UNSAT hS h) enc

end Cslib.Complexity.BTT
