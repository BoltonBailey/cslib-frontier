/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# LP-Free SSG CSR Encoding, Sign-Magnitude Bareiss Kernel, and Lexicographic Permutations

Pure specification layer for the Word-RAM LP-free permutation-order Simple Stochastic Game (SSG)
solver, independent of Bareiss M-matrix theory and Word-RAM memory programs:

## Main definitions

* `SSGInstance`, `ssgOffset`, `SSGInstance.encode`: unweighted CSR word-list encoding of a Simple
  Stochastic Game decision instance `(game, start)`.
* `decodeSM`, `signedBareissCell`: canonical sign-magnitude representation and exact cell update
  for `(piv * a - b * c) / det`.
* `revAdj`: reverse adjacency list preserving exact edge multiplicities.
* `nextPermList`, `permOfList`: pure lexicographic next-permutation enumeration on `List ℕ` and
  conversion to `Equiv.Perm (Fin r)`.

## Main results

* `SSGInstance.encode_length`, `SSGInstance.encode_injective`.
* `decodeSM_signedBareissCell`.
* `revAdj_count`, `revAdj_length`, `sum_revAdj_length`.
* `nextPermList_perm`, `nextPermList_lex_lt`, `nextPermList_reaches_all`.
* `permOfList_apply_val`, `listOfPerm_perm`, `permOfList_listOfPerm`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators

/-! ## CSR word encoding of Simple Stochastic Game instances -/

/-- A Simple Stochastic Game decision instance `(game, start)`. -/
structure SSGInstance where
  /-- Underlying Simple Stochastic Game. -/
  game : SimpleStochasticGame
  /-- Starting vertex queried for `v*(start) ≥ 1 / 2`. -/
  start : Fin game.n

/-- Unweighted CSR offset of vertex `u` in `G`, reusing `Cslib.Algorithms.WordRAM.CSR.offset`. -/
@[expose] def ssgOffset (G : SimpleStochasticGame) (u : ℕ) : ℕ :=
  Cslib.Algorithms.WordRAM.CSR.offset G.n (fun x => (G.adj x).map fun w => (w, ())) u

/-- Successor recurrence for CSR offsets `ssgOffset G (u + 1)`. -/
theorem ssgOffset_succ (G : SimpleStochasticGame) {u : ℕ} (hu : u < G.n) :
    ssgOffset G (u + 1) = ssgOffset G u + (G.adj ⟨u, hu⟩).length := by
  simpa [ssgOffset] using
    Cslib.Algorithms.WordRAM.CSR.offset_succ G.n (fun x => (G.adj x).map fun w => (w, ())) hu

/-- Total CSR offset at `G.n` equals the edge count `G.m`. -/
theorem ssgOffset_n (G : SimpleStochasticGame) : ssgOffset G G.n = G.m := by
  simpa [ssgOffset, SimpleStochasticGame.m, Cslib.Algorithms.WordRAM.CSR.m] using
    Cslib.Algorithms.WordRAM.CSR.offset_n G.n (fun x => (G.adj x).map fun w => (w, ()))

/-- Initial CSR offset at `0` is `0`. -/
theorem ssgOffset_zero (G : SimpleStochasticGame) : ssgOffset G 0 = 0 := by
  simp [ssgOffset, Cslib.Algorithms.WordRAM.CSR.offset]

/-- Monotonicity of CSR offsets `ssgOffset G`. -/
theorem ssgOffset_mono {G : SimpleStochasticGame} {a b : ℕ} (hab : a ≤ b) :
    ssgOffset G a ≤ ssgOffset G b :=
  Cslib.Algorithms.WordRAM.CSR.offset_mono G.n (fun x => (G.adj x).map fun w => (w, ())) hab

/-- Upper bound `ssgOffset G u ≤ G.m` for `u ≤ G.n`. -/
theorem ssgOffset_le_m {G : SimpleStochasticGame} {u : ℕ} (hu : u ≤ G.n) :
    ssgOffset G u ≤ G.m :=
  (ssgOffset_mono hu).trans_eq (ssgOffset_n G)

/-- CSR word-list encoding of an `SSGInstance`:
`[n, m, start, r] ++ vtypeTags[0..n-1] ++ offsets[0..n] ++ edgeTargets[0..m-1] ++
 avgLeft[0..n-1] ++ avgRight[0..n-1]`. -/
@[expose] def SSGInstance.encode (inst : SSGInstance) : List ℕ :=
  let G := inst.game
  [G.n, G.m, inst.start.val, G.r] ++
    (List.finRange G.n).map (fun u => (G.vtype u).tag) ++
    (List.range (G.n + 1)).map (ssgOffset G) ++
    (List.finRange G.n).flatMap (fun u => (G.adj u).map Fin.val) ++
    (List.finRange G.n).map (fun u => (G.avgLeft u).val) ++
    (List.finRange G.n).map (fun u => (G.avgRight u).val)

/-- Exact word length of `SSGInstance.encode`. -/
theorem SSGInstance.encode_length (inst : SSGInstance) :
    inst.encode.length = 4 * inst.game.n + inst.game.m + 5 := by
  have hedge : ((List.finRange inst.game.n).flatMap
      (fun u => (inst.game.adj u).map Fin.val)).length = inst.game.m := by
    simp [SimpleStochasticGame.m, List.length_flatMap, ← Fin.sum_univ_def]
  simp only [SSGInstance.encode, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange, List.length_range, hedge]
  omega

private theorem flatMap_adj_eq_of_eq {n : ℕ} {f g : Fin n → List (Fin n)}
    (hoff : ∀ u : Fin n, (f u).length = (g u).length)
    (hflat : (List.finRange n).flatMap (fun u => (f u).map Fin.val) =
      (List.finRange n).flatMap (fun u => (g u).map Fin.val)) :
    f = g := by
  suffices ∀ l : List (Fin n),
      l.flatMap (fun u => (f u).map Fin.val) = l.flatMap (fun u => (g u).map Fin.val) →
      ∀ u ∈ l, f u = g u from funext fun u => this _ hflat u (List.mem_finRange u)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro hfl u hu
    obtain ⟨hhead, htail⟩ := List.append_inj (by simpa only [List.flatMap_cons] using hfl)
      (by simp [hoff])
    rcases List.mem_cons.mp hu with rfl | hxs
    · exact List.map_injective_iff.mpr Fin.val_injective hhead
    · exact ih htail u hxs

/-- Injectivity of the CSR encoding `SSGInstance.encode`. -/
theorem SSGInstance.encode_injective : Function.Injective SSGInstance.encode := by
  rintro ⟨⟨na, vta, adja, la, ra, hnea, havga⟩, sa⟩ ⟨⟨nb, vtb, adjb, lb, rb, hneb, havgb⟩, sb⟩ hab
  have hn : na = nb := by simpa [SSGInstance.encode] using congrArg (·.getD 0 0) hab
  subst hn
  let Ga : SimpleStochasticGame := ⟨na, vta, adja, la, ra, hnea, havga⟩
  let Gb : SimpleStochasticGame := ⟨na, vtb, adjb, lb, rb, hneb, havgb⟩
  simp only [SSGInstance.encode, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq] at hab
  obtain ⟨-, hm, hs, -, hrest⟩ := hab
  have hmap_eq {α : Type} {f g : Fin na → α}
      (h : (List.finRange na).map f = (List.finRange na).map g) (u : Fin na) : f u = g u := by
    simpa using (List.ext_getElem_iff.mp h).2 u.val (by simp) (by simp)
  obtain ⟨hvt_l, hrest1⟩ := List.append_inj hrest (by simp)
  obtain ⟨hoff_l, hrest2⟩ := List.append_inj hrest1 (by simp)
  have hadj_len : ((List.finRange na).flatMap fun u => (adja u).map Fin.val).length =
      ((List.finRange na).flatMap fun u => (adjb u).map Fin.val).length := by
    simpa [Ga, Gb, SimpleStochasticGame.m, List.length_flatMap, ← Fin.sum_univ_def] using hm
  obtain ⟨hflat_l, hrest3⟩ := List.append_inj hrest2 hadj_len
  obtain ⟨hl_l, hr_l⟩ := List.append_inj hrest3 (by simp)
  have hvt : vta = vtb := funext fun u => by
    simpa [SSGVertexType.ofTag_tag] using congrArg SSGVertexType.ofTag (hmap_eq hvt_l u)
  have hoff_eq (u : Fin na) : (adja u).length = (adjb u).length := by
    have h1 : ssgOffset Ga u.val = ssgOffset Gb u.val := by
      simpa using (List.ext_getElem_iff.mp hoff_l).2 u.val (by simp) (by simp)
    have h2 : ssgOffset Ga (u.val + 1) = ssgOffset Gb (u.val + 1) := by
      simpa using (List.ext_getElem_iff.mp hoff_l).2 (u.val + 1) (by simp) (by simp)
    have hs1 : ssgOffset Ga (u.val + 1) = ssgOffset Ga u.val + (adja u).length :=
      ssgOffset_succ Ga u.isLt
    have hs2 : ssgOffset Gb (u.val + 1) = ssgOffset Gb u.val + (adjb u).length :=
      ssgOffset_succ Gb u.isLt
    omega
  have hadj : adja = adjb := flatMap_adj_eq_of_eq hoff_eq hflat_l
  have hl : la = lb := funext fun u => Fin.ext (hmap_eq hl_l u)
  have hr : ra = rb := funext fun u => Fin.ext (hmap_eq hr_l u)
  have hs' : sa = sb := Fin.ext hs
  subst hvt hadj hl hr hs'
  rfl

/-! ## Pure sign-magnitude Bareiss cell and reverse adjacency -/

/-- Decode a sign-magnitude pair `(s, m)` (`s = 0` nonnegative, `s ≠ 0` negative) into `ℤ`. -/
@[expose] def decodeSM (s m : ℕ) : ℤ :=
  if s = 0 then (m : ℤ) else -(m : ℤ)

/-- Single sign-magnitude Bareiss cell update returning `(sign, magnitude)` for
`(piv * a - b * c) / det`. -/
@[expose] def signedBareissCell (piv det sa ma sb mb sc mc : ℕ) : ℕ × ℕ :=
  let p1 := piv * ma
  let p2 := mb * mc
  let s2 := if sb = sc then 1 else 0
  if sa = s2 then
    let q := (p1 + p2) / det
    (if q = 0 then 0 else sa, q)
  else if p2 ≤ p1 then
    let q := (p1 - p2) / det
    (if q = 0 then 0 else sa, q)
  else
    let q := (p2 - p1) / det
    (if q = 0 then 0 else s2, q)

/-- Exactness and canonical sign preservation of `signedBareissCell`. -/
theorem decodeSM_signedBareissCell {piv det sa ma sb mb sc mc : ℕ}
    (hdet : 0 < det) (hsa : sa = 0 ∨ sa = 1) (hsb : sb = 0 ∨ sb = 1) (hsc : sc = 0 ∨ sc = 1)
    (hdvd : (det : ℤ) ∣ ((piv : ℤ) * decodeSM sa ma - decodeSM sb mb * decodeSM sc mc)) :
    let res := signedBareissCell piv det sa ma sb mb sc mc
    decodeSM res.1 res.2 =
      ((piv : ℤ) * decodeSM sa ma - decodeSM sb mb * decodeSM sc mc) / (det : ℤ) ∧
    (res.1 = 0 ∨ res.1 = 1) ∧ (res.2 = 0 → res.1 = 0) := by
  set p1 := piv * ma
  set p2 := mb * mc
  set s2 := if sb = sc then 1 else 0
  have hs2 : s2 = 0 ∨ s2 = 1 := by
    dsimp only [s2]
    split_ifs <;> simp
  have hval : (piv : ℤ) * decodeSM sa ma - decodeSM sb mb * decodeSM sc mc =
      decodeSM sa p1 + decodeSM s2 p2 := by
    rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;> rcases hsc with rfl | rfl <;>
      simp only [decodeSM, p1, p2, s2, Nat.cast_mul, mul_neg, neg_mul, neg_neg, ite_true,
        ite_false, one_ne_zero, zero_ne_one] <;> omega
  have hmk (s x : ℕ) (hs : s = 0 ∨ s = 1) (heq : decodeSM sa p1 + decodeSM s2 p2 = decodeSM s x) :
      decodeSM (if x / det = 0 then 0 else s) (x / det) =
        (decodeSM sa p1 + decodeSM s2 p2) / (det : ℤ) ∧
      ((if x / det = 0 then 0 else s) = 0 ∨ (if x / det = 0 then 0 else s) = 1) ∧
      (x / det = 0 → (if x / det = 0 then 0 else s) = 0) := by
    have hdx : (det : ℤ) ∣ decodeSM s x := heq ▸ hval ▸ hdvd
    rw [heq]
    rcases hs with rfl | rfl <;> simp only [decodeSM] at hdx ⊢
    · simp [Int.natCast_ediv]
    · by_cases hq : x / det = 0
      · have hx : x = 0 := Nat.eq_zero_of_dvd_of_lt
          (Int.natCast_dvd_natCast.mp (Int.dvd_neg.mp hdx)) ((Nat.div_eq_zero_iff_lt hdet).mp hq)
        subst hx
        simp
      · simp [hq, Int.neg_ediv_of_dvd (Int.dvd_neg.mp hdx), Int.natCast_ediv]
  rw [hval]
  dsimp only [signedBareissCell]
  by_cases hss : sa = s2
  · rw [ite_eq_left hss]
    exact hmk sa (p1 + p2) hsa (by
      rw [← hss]
      rcases hsa with rfl | rfl <;> simp [decodeSM, add_comm])
  · rw [ite_eq_right hss]
    by_cases hle : p2 ≤ p1
    · rw [ite_eq_left hle]
      exact hmk sa (p1 - p2) hsa (by
        rcases hsa with rfl | rfl <;> rcases hs2 with h2 | h2 <;> simp [h2] at hss <;>
          simp only [decodeSM, h2, Nat.cast_sub hle, ite_true, ite_false, one_ne_zero] <;> omega)
    · rw [ite_eq_right hle]
      exact hmk s2 (p2 - p1) hs2 (by
        rcases hsa with rfl | rfl <;> rcases hs2 with h2 | h2 <;> simp [h2] at hss <;>
          simp only [decodeSM, h2, Nat.cast_sub (Nat.le_of_not_ge hle), ite_true, ite_false,
            one_ne_zero] <;> omega)

/-- Reverse adjacency list of `v` in `G` (preserving exact edge multiplicities). -/
@[expose] def revAdj (G : SimpleStochasticGame) (v : Fin G.n) : List (Fin G.n) :=
  (List.finRange G.n).flatMap fun u => (G.adj u).filterMap fun w => if w = v then some u else none

/-- Edge multiplicity in `revAdj G v` matches outgoing multiplicity in `G.adj u`. -/
theorem revAdj_count (G : SimpleStochasticGame) (u v : Fin G.n) :
    (revAdj G v).count u = (G.adj u).count v := by
  have hfm (x : Fin G.n) :
      ((G.adj x).filterMap fun w => if w = v then some x else none).count u =
        if x = u then (G.adj x).count v else 0 := by
    induction G.adj x with
    | nil => simp
    | cons y ys ih =>
      simp only [List.filterMap_cons]
      by_cases hyv : y = v <;> simp only [hyv, ite_true, ite_false, List.count_cons, beq_iff_eq, ih]
      · split_ifs <;> omega
      · rfl
  simp [revAdj, List.count_flatMap, Function.comp_def, hfm, ← Fin.sum_univ_def]

private theorem sum_count_fin_eq_length {n : ℕ} (l : List (Fin n)) :
    ∑ x : Fin n, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp [List.count_cons, Finset.sum_add_distrib, ih, beq_iff_eq]

/-- In-degree expression for `(revAdj G v).length`. -/
theorem revAdj_length (G : SimpleStochasticGame) (v : Fin G.n) :
    (revAdj G v).length = ∑ u : Fin G.n, (G.adj u).count v := by
  rw [← sum_count_fin_eq_length (revAdj G v)]
  exact Finset.sum_congr rfl fun u _ => revAdj_count G u v

/-- Total length of all reverse adjacency lists equals the edge count `G.m`. -/
theorem sum_revAdj_length (G : SimpleStochasticGame) :
    ∑ v : Fin G.n, (revAdj G v).length = G.m := by
  simp_rw [revAdj_length]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => sum_count_fin_eq_length (G.adj u)

/-! ## Pure lexicographic next-permutation on `List ℕ` -/

private def findLastAsc (l : List ℕ) : Option ℕ :=
  ((List.range (l.length - 1)).reverse).find? fun i => decide (l.getD i 0 < l.getD (i + 1) 0)

private def findLastGt (l : List ℕ) (piv : ℕ) : ℕ :=
  (((List.range l.length).reverse).find? fun j => decide (l.getD piv 0 < l.getD j 0)).getD piv

private def swapList (l : List ℕ) (i j : ℕ) : List ℕ :=
  let vi := l.getD i 0
  let vj := l.getD j 0
  (l.set i vj).set j vi

private def reverseSuffix (l : List ℕ) (start : ℕ) : List ℕ :=
  l.take start ++ (l.drop start).reverse

/-- Next lexicographic permutation of `l`, or `none` if `l` is nonincreasing. -/
@[expose] def nextPermList (l : List ℕ) : Option (List ℕ) :=
  match ((List.range (l.length - 1)).reverse).find? fun i =>
      decide (l.getD i 0 < l.getD (i + 1) 0) with
  | none => none
  | some i =>
    let j :=
      (((List.range l.length).reverse).find? fun j => decide (l.getD i 0 < l.getD j 0)).getD i
    let vi := l.getD i 0
    let vj := l.getD j 0
    let sw := (l.set i vj).set j vi
    some (sw.take (i + 1) ++ (sw.drop (i + 1)).reverse)

private theorem nextPermList_eq (l : List ℕ) :
    nextPermList l =
      match findLastAsc l with
      | none => none
      | some i => some (reverseSuffix (swapList l i (findLastGt l i)) (i + 1)) :=
  rfl

private theorem lex_of_diff (a b : List ℕ) (k : ℕ) (hka : k < a.length) (hkb : k < b.length)
    (hpre : ∀ t (ht : t < k), a[t]'(Nat.lt_trans ht hka) = b[t]'(Nat.lt_trans ht hkb))
    (hlt : a[k]'hka < b[k]'hkb) :
    List.Lex (· < ·) a b := by
  have htake : a.take k = b.take k := List.ext_getElem (by simp; omega) fun t ht _ => by
    simp [hpre t (by simp at ht; omega)]
  rw [← List.take_append_drop k a, ← List.take_append_drop k b, htake,
    List.drop_eq_getElem_cons hka, List.drop_eq_getElem_cons hkb]
  exact List.Lex.append_left _ (.rel hlt) _

private theorem exists_diff_of_lex {a b : List ℕ} (hlen : a.length = b.length)
    (hlex : List.Lex (· < ·) a b) :
    ∃ k, ∃ (hka : k < a.length) (hkb : k < b.length),
      (∀ t (ht : t < k), a[t]'(Nat.lt_trans ht hka) = b[t]'(Nat.lt_trans ht hkb)) ∧
      a[k]'hka < b[k]'hkb := by
  induction hlex with
  | nil => simp at hlen
  | rel hxy => exact ⟨0, Nat.succ_pos _, Nat.succ_pos _, fun _ ht => by omega, hxy⟩
  | cons _ ih =>
    obtain ⟨k, hka, hkb, hpre, hlt⟩ := ih (by simpa using hlen)
    exact ⟨k + 1, Nat.succ_lt_succ hka, Nat.succ_lt_succ hkb,
      fun t ht => by cases t with | zero => rfl | succ t => exact hpre t (by omega), hlt⟩

private theorem find?_revRange_false {n idx t : ℕ} {P : ℕ → Bool}
    (hf : (List.range n).reverse.find? P = some idx) (hgt : idx < t) (ht : t < n) :
    P t = false := by
  obtain ⟨_, pre, suf, hrev, hpre⟩ := List.find?_eq_some_iff_append.mp hf
  have hmem : t ∈ pre ++ idx :: suf := hrev ▸ List.mem_reverse.mpr (List.mem_range.mpr ht)
  rcases List.mem_append.mp hmem with hp | hs
  · simpa using hpre t hp
  · have hpw : (pre ++ idx :: suf).Pairwise (· > ·) := hrev ▸ List.pairwise_reverse.mpr
      (by simpa [gt_iff_lt] using (List.pairwise_lt_range : (List.range n).Pairwise (· < ·)))
    rcases List.mem_cons.mp hs with rfl | hsuf
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 t hsuf
      omega

private theorem findLastGt_spec_of_findLastAsc {l : List ℕ} {i : ℕ}
    (hf : findLastAsc l = some i) :
    ∃ j, (List.range l.length).reverse.find? (fun k => decide (l.getD i 0 < l.getD k 0)) = some j ∧
      findLastGt l i = j ∧ j < l.length ∧ i < j ∧ l.getD i 0 < l.getD j 0 := by
  have hi_lt : i < l.length - 1 :=
    List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
  have hli : l.getD i 0 < l.getD (i + 1) 0 :=
    of_decide_eq_true (by simpa using List.find?_some hf)
  obtain ⟨j, hfj⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (xs := (List.range l.length).reverse)
      (p := fun k => decide (l.getD i 0 < l.getD k 0))).mpr
      ⟨i + 1, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), decide_eq_true hli⟩)
  have hj_lt : j < l.length :=
    List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hfj))
  have hlj : l.getD i 0 < l.getD j 0 := of_decide_eq_true (by simpa using List.find?_some hfj)
  have hij : i < j := by
    by_contra hle
    have := find?_revRange_false hfj (show j < i + 1 by omega) (by omega)
    exact (decide_eq_false_iff_not.mp this) hli
  exact ⟨j, hfj, by dsimp only [findLastGt]; rw [hfj]; rfl, hj_lt, hij, hlj⟩

/-- `nextPermList` returns a permutation of its input list. -/
theorem nextPermList_perm {l l' : List ℕ} (h : nextPermList l = some l') :
    l'.Perm l := by
  rw [nextPermList_eq] at h
  cases hf : findLastAsc l with
  | none => simp [hf] at h
  | some i =>
    simp only [hf, Option.some.injEq] at h
    obtain ⟨j, _, hj_eq, hj_lt, hij, _⟩ := findLastGt_spec_of_findLastAsc hf
    have hsw : swapList l i j = l.swap i j :=
      List.ext_getElem (by simp [swapList]) fun k hk _ => by
        simp only [swapList, List.getElem_set, List.getElem_swap, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < l.length by omega), List.getElem?_eq_getElem hj_lt,
          Option.getD_some]
        grind
    rw [← h, hj_eq, reverseSuffix]
    exact ((List.Perm.append_left _ (List.reverse_perm _)).trans
      (by rw [List.take_append_drop])).trans (hsw ▸ List.swap_perm l i j)

private theorem exists_drop_index_of_perm_prefix {l q : List ℕ} {k : ℕ}
    (hq : q.Perm l) (hkq : k < q.length) (hkl : k < l.length)
    (hpre_k : ∀ t (ht : t < k), l[t]'(Nat.lt_trans ht hkl) = q[t]'(Nat.lt_trans ht hkq)) :
    ∃ (t : ℕ) (ht : t < l.length - k), l[k + t]'(by omega) = q[k]'hkq := by
  have htake : l.take k = q.take k := List.ext_getElem (by simp; omega) fun t ht _ => by
    simp [hpre_k t (by simp at ht; omega)]
  have hdrop_perm : (q.drop k).Perm (l.drop k) := (List.perm_append_left_iff (l.take k)).mp
    (by rwa [List.take_append_drop, htake, List.take_append_drop])
  have hqk_mem : q[k]'hkq ∈ l.drop k :=
    hdrop_perm.subset (List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩)
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hqk_mem
  exact ⟨t, by simpa using ht, by simpa using hget⟩

private theorem eq_or_lex_of_pairwise_lt_perm :
    ∀ {xs ys : List ℕ}, xs.Pairwise (· < ·) → xs.Perm ys → xs ≤ ys
  | [], ys, _, hp => le_of_eq (List.Perm.nil_eq hp)
  | _ :: _, [], _, hp => absurd hp.symm (by simp)
  | x :: xs, y :: ys, hpw, hp => by
    rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hmem
    · rcases le_iff_eq_or_lt.mp (eq_or_lex_of_pairwise_lt_perm (List.pairwise_cons.mp hpw).2
          (List.Perm.cons_inv hp)) with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt (.cons hlt')
    · exact le_of_lt (.rel ((List.pairwise_cons.mp hpw).1 y hmem))

private theorem reverseSuffix_swapList_length {l : List ℕ} {i j : ℕ} :
    (reverseSuffix (swapList l i j) (i + 1)).length = l.length := by
  simp only [reverseSuffix, swapList, List.length_append, List.length_take, List.length_reverse,
    List.length_drop, List.length_set]
  omega

private theorem reverseSuffix_swapList_getElem_lt {l : List ℕ} {i j t : ℕ}
    (hij : i < j) (hj : j < l.length) (ht : t < i) :
    (reverseSuffix (swapList l i j) (i + 1))[t]'(by rw [reverseSuffix_swapList_length]; omega) =
      l[t]'(by omega) := by
  simp only [reverseSuffix, swapList]
  grind

private theorem reverseSuffix_swapList_getElem_pivot {l : List ℕ} {i j : ℕ}
    (hij : i < j) (hj : j < l.length) :
    (reverseSuffix (swapList l i j) (i + 1))[i]'(by rw [reverseSuffix_swapList_length]; omega) =
      l[j]'hj := by
  simp only [reverseSuffix, swapList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]
  grind

/-- `nextPermList` strictly increases the list in lexicographic order. -/
theorem nextPermList_lex_lt {l l' : List ℕ} (h : nextPermList l = some l') :
    List.Lex (· < ·) l l' := by
  rw [nextPermList_eq] at h
  cases hf : findLastAsc l with
  | none => simp [hf] at h
  | some i =>
    simp only [hf, Option.some.injEq] at h
    obtain ⟨j, _, hj_eq, hj_lt, hij, hlj⟩ := findLastGt_spec_of_findLastAsc hf
    rw [← h, hj_eq]
    have hlen₂ : (reverseSuffix (swapList l i j) (i + 1)).length = l.length :=
      reverseSuffix_swapList_length
    exact lex_of_diff l _ i (by omega) (by omega)
      (fun t ht => (reverseSuffix_swapList_getElem_lt hij hj_lt ht).symm)
      (by
        rw [reverseSuffix_swapList_getElem_pivot hij hj_lt]
        simpa [List.getElem?_eq_getElem (show i < l.length by omega),
          List.getElem?_eq_getElem hj_lt] using hlj)

private theorem strictAnti_of_no_ascent {l : List ℕ} {start : ℕ} (hnd : l.Nodup)
    (hno : ∀ t, start ≤ t → t + 1 < l.length → ¬(l.getD t 0 < l.getD (t + 1) 0)) :
    ∀ a b (_ha : start ≤ a) (hab : a < b) (hb : b < l.length),
      l[b]'hb < l[a]'(Nat.lt_trans hab hb) := by
  have hadj (t : ℕ) (ht1 : start ≤ t) (ht2 : t + 1 < l.length) :
      l[t + 1]'ht2 < l[t]'(by omega) := by
    have hnotlt := hno t ht1 ht2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < l.length by omega),
      List.getElem?_eq_getElem ht2, Option.getD_some] at hnotlt
    have hne : l[t]'(by omega) ≠ l[t + 1]'ht2 :=
      mt (List.Nodup.getElem_inj_iff hnd).mp (by omega)
    omega
  intro a b ha hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hadj a ha hb
  | succ d ih => exact lt_trans (hadj (a + d + 1) (by omega) hb) (ih (by omega) (by omega))

private theorem reverseSuffix_swapList_drop_pairwise_lt {l : List ℕ} {k j : ℕ}
    (hnd : l.Nodup) (hkl : k < l.length) (hj_lt : j < l.length)
    (hfj : (List.range l.length).reverse.find? (fun t => decide (l.getD k 0 < l.getD t 0)) = some j)
    (hlj : l[k]'hkl < l[j]'hj_lt)
    (hsuf_dec : ∀ a b (_ha : k + 1 ≤ a) (hab : a < b) (hb : b < l.length),
      l[b]'hb < l[a]'(Nat.lt_trans hab hb)) :
    ((reverseSuffix (swapList l k j) (k + 1)).drop (k + 1)).Pairwise (· < ·) := by
  have hdrop_eq : (reverseSuffix (swapList l k j) (k + 1)).drop (k + 1) =
      ((swapList l k j).drop (k + 1)).reverse := by
    simp only [reverseSuffix]
    rw [List.drop_append_of_le_length (by simp [swapList]; omega),
      List.drop_of_length_le (by simp [swapList]), List.nil_append]
  rw [hdrop_eq, List.pairwise_reverse, List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_drop, List.getElem_drop, swapList, List.length_set, List.getElem_set,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, List.getElem?_eq_getElem hj_lt,
    Option.getD_some] at ha hb ⊢
  have hka : k ≠ k + 1 + a := by omega
  have hkb : k ≠ k + 1 + b := by omega
  split_ifs with h1 h2
  · omega
  · have hlt := hsuf_dec (k + 1 + a) j (by omega) (by omega) hj_lt
    omega
  · have hf0 : ¬(l.getD k 0 < l.getD (k + 1 + b) 0) := by
      simpa using find?_revRange_false hfj (by omega) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
      List.getElem?_eq_getElem (show k + 1 + b < l.length by omega), Option.getD_some] at hf0
    have hne : l[k + 1 + b]'(by omega) ≠ l[k]'hkl :=
      mt (List.Nodup.getElem_inj_iff hnd).mp (by omega)
    omega
  · exact hsuf_dec (k + 1 + a) (k + 1 + b) (by omega) (by omega) (by omega)

private theorem nextPermList_minimal {l l' q : List ℕ} (h : nextPermList l = some l')
    (hnd : l.Nodup) (hq : q.Perm l) (hlt : List.Lex (· < ·) l q) :
    l' ≤ q := by
  rw [nextPermList_eq] at h
  cases hf : findLastAsc l with
  | none => simp [hf] at h
  | some i =>
    simp only [hf, Option.some.injEq] at h
    obtain ⟨j, hfj, hj_eq, hj_lt, hij, hlj_d⟩ := findLastGt_spec_of_findLastAsc hf
    rw [← h, hj_eq]
    obtain ⟨k, hkl, hkq, hpre_k, hlt_k⟩ := exists_diff_of_lex hq.length_eq.symm hlt
    obtain ⟨t, ht, hget⟩ := exists_drop_index_of_perm_prefix hq hkq hkl hpre_k
    have ht0 : t ≠ 0 := fun h0 => by subst h0; simp at hget; omega
    have hsuf_dec := strictAnti_of_no_ascent (start := i + 1) hnd fun s hs1 hs2 => by
      simpa using find?_revRange_false hf (by omega) (by omega)
    have hki : k ≤ i := by
      by_contra hgt
      have := hsuf_dec k (k + t) (by omega) (by omega) (by omega)
      omega
    have hlj : l[i]'(by omega) < l[j]'hj_lt := by
      simpa [List.getElem?_eq_getElem (show i < l.length by omega),
        List.getElem?_eq_getElem hj_lt] using hlj_d
    set l₂ := reverseSuffix (swapList l i j) (i + 1)
    have hlen₂ : l₂.length = l.length := reverseSuffix_swapList_length
    have hl₂_pre (s : ℕ) (hs : s < i) : l₂[s]'(by omega) = l[s]'(by omega) :=
      reverseSuffix_swapList_getElem_lt hij hj_lt hs
    by_cases hki_lt : k < i
    · exact le_of_lt (lex_of_diff l₂ q k (by omega) hkq
        (fun s hs => (hl₂_pre s (by omega)).trans (hpre_k s hs))
        ((hl₂_pre k hki_lt).symm ▸ hlt_k))
    · obtain rfl : k = i := by omega
      have hle_j : k + t ≤ j := by
        by_contra hgt_j
        have hf0 : ¬(l.getD k 0 < l.getD (k + t) 0) := by
          simpa using find?_revRange_false hfj (by omega) (by omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
          List.getElem?_eq_getElem (show k + t < l.length by omega), Option.getD_some] at hf0
        omega
      have hl₂_le_qk : l₂[k]'(by omega) ≤ q[k]'hkq := by
        rw [reverseSuffix_swapList_getElem_pivot hij hj_lt, ← hget]
        rcases eq_or_lt_of_le hle_j with heq | hlt_j
        · simp [heq]
        · exact le_of_lt (hsuf_dec (k + t) j (by omega) hlt_j hj_lt)
      rcases lt_or_eq_of_le hl₂_le_qk with hlt_qk | heq_qk
      · exact le_of_lt (lex_of_diff l₂ q k (by omega) hkq
          (fun s hs => (hl₂_pre s hs).trans (hpre_k s hs)) hlt_qk)
      · have htake1 : l₂.take (k + 1) = q.take (k + 1) :=
          List.ext_getElem (by simp; omega) fun s hs1 _ => by
            simp only [List.getElem_take]
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa [hlen₂, hkl] using hs1))
              with hsk | rfl
            · exact (hl₂_pre s hsk).trans (hpre_k s hsk)
            · exact heq_qk
        have hdrop_le := eq_or_lex_of_pairwise_lt_perm (ys := q.drop (k + 1))
          (reverseSuffix_swapList_drop_pairwise_lt hnd hkl hj_lt hfj hlj hsuf_dec)
          ((List.perm_append_left_iff (l₂.take (k + 1))).mp (by
            rw [List.take_append_drop, htake1, List.take_append_drop]
            exact (nextPermList_perm (by simp [nextPermList_eq, hf, hj_eq, l₂])).trans hq.symm))
        rw [← List.take_append_drop (k + 1) l₂, ← List.take_append_drop (k + 1) q, htake1]
        rcases le_iff_eq_or_lt.mp hdrop_le with hdeq | hdlt
        · exact le_of_eq (congrArg _ hdeq)
        · exact le_of_lt (List.Lex.append_left _ hdlt _)

private noncomputable def allRangePerms (r : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin r))).image fun π =>
    (List.finRange r).map fun i => (π i).val

private theorem mem_allRangePerms_iff (r : ℕ) (l : List ℕ) :
    l ∈ allRangePerms r ↔ l.Perm (List.range r) := by
  simp only [allRangePerms, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨π, h⟩ => h ▸ ?_, fun hp => ?_⟩
  · have hnd : ((List.finRange r).map fun i => (π i).val).Nodup :=
      (List.nodup_finRange r).map fun _ _ h => π.injective (Fin.ext h)
    exact (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x =>
      ⟨fun hx => by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact List.mem_range.mpr (π i).isLt,
       fun hx => List.mem_map.mpr ⟨π.symm ⟨x, List.mem_range.mp hx⟩, List.mem_finRange _, by simp⟩⟩
  · have hlen : l.length = r := by simpa using hp.length_eq
    let f : Fin r → Fin r :=
      fun i => ⟨l[i.val]'(by omega), List.mem_range.mp (hp.subset (List.getElem_mem _))⟩
    have hfinj : Function.Injective f := fun a b hab =>
      Fin.ext ((hp.nodup_iff.mpr List.nodup_range).getElem_inj_iff.mp (congrArg Fin.val hab))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
      List.ext_getElem (by simp [hlen]) fun k _ _ => by simp [f]⟩

private theorem nextPermList_ne_none_of_lex_lt {p l : List ℕ}
    (hp_nd : p.Nodup) (hperm : l.Perm p) (hlt : List.Lex (· < ·) p l) :
    nextPermList p ≠ none := by
  intro hnp
  rw [nextPermList_eq] at hnp
  cases hf : findLastAsc p with
  | some i => simp [hf] at hnp
  | none =>
    have hdec := strictAnti_of_no_ascent (start := 0) hp_nd fun t _ ht => by
      simpa using List.find?_eq_none.mp hf t (List.mem_reverse.mpr (List.mem_range.mpr (by omega)))
    obtain ⟨k, hkp, hkl, hpre_k, hlt_k⟩ := exists_diff_of_lex hperm.length_eq.symm hlt
    obtain ⟨t, ht, hget⟩ := exists_drop_index_of_perm_prefix hperm hkl hkp hpre_k
    have ht0 : t ≠ 0 := fun h0 => by subst h0; simp at hget; omega
    have := hdec k (k + t) (Nat.zero_le _) (by omega) (by omega)
    omega

/-- Enumerating `nextPermList` starting from `List.range r` reaches every permutation of
`List.range r` in strictly increasing lexicographic order, in at most `r!` steps. -/
theorem nextPermList_reaches_all (r : ℕ) :
    ∀ l : List ℕ, l.Perm (List.range r) →
      ∃ step < r.factorial,
        (fun opt => opt.bind nextPermList)^[step] (some (List.range r)) = some l := by
  classical
  let below (l : List ℕ) : Finset (List ℕ) := (allRangePerms r).filter (· < l)
  have hbelow_lt (l : List ℕ) (hl : l.Perm (List.range r)) : (below l).card < r.factorial := by
    have hss : below l ⊂ allRangePerms r := Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)
      |>.mpr ⟨l, (mem_allRangePerms_iff r l).mpr hl, by simp⟩
    exact (Finset.card_lt_card hss).trans_le
      (Finset.card_image_le.trans (by simp [Fintype.card_perm]))
  suffices ∀ m l, l.Perm (List.range r) → (below l).card = m →
      (fun opt => opt.bind nextPermList)^[m] (some (List.range r)) = some l from
    fun l hl => ⟨(below l).card, hbelow_lt l hl, this _ l hl rfl⟩
  intro m
  induction m with
  | zero =>
    intro l hl hcard0
    rcases le_iff_eq_or_lt.mp (eq_or_lex_of_pairwise_lt_perm List.pairwise_lt_range hl.symm)
      with heq | hlt
    · simp [heq]
    · have : 0 < (below l).card := Finset.card_pos.mpr
        ⟨List.range r, Finset.mem_filter.mpr ⟨(mem_allRangePerms_iff r _).mpr .rfl, hlt⟩⟩
      omega
  | succ m ih =>
    intro l hl hcard
    have hne : (below l).Nonempty := Finset.card_pos.mp (by omega)
    set p := (below l).max' hne
    have hp_in : p ∈ below l := Finset.max'_mem _ hne
    have hp_perm : p.Perm (List.range r) :=
      (mem_allRangePerms_iff r p).mp (Finset.mem_filter.mp hp_in).1
    have hp_lt_l : p < l := (Finset.mem_filter.mp hp_in).2
    have hbelow_p : below p = (below l).erase p := by
      ext x
      simp only [below, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hx, hxp⟩ => ⟨hxp.ne, hx, hxp.trans hp_lt_l⟩, fun ⟨hxp, hx, hxl⟩ => ⟨hx, ?_⟩⟩
      exact lt_of_le_of_ne (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxl⟩)) hxp
    have hih := ih p hp_perm (by rw [hbelow_p, Finset.card_erase_of_mem hp_in, hcard]; rfl)
    rw [Function.iterate_succ_apply', hih]
    cases hnp : nextPermList p with
    | none =>
      exact absurd hnp (nextPermList_ne_none_of_lex_lt
        (hp_perm.nodup_iff.mpr List.nodup_range) (hl.trans hp_perm.symm) hp_lt_l)
    | some p' =>
      rcases le_iff_eq_or_lt.mp (nextPermList_minimal hnp (hp_perm.nodup_iff.mpr List.nodup_range)
          (hl.trans hp_perm.symm) hp_lt_l) with rfl | hp'_lt_l
      · exact hnp
      · have hp'_le_p : p' ≤ p := Finset.le_max' _ p'
          (Finset.mem_filter.mpr ⟨(mem_allRangePerms_iff r p').mpr
            ((nextPermList_perm hnp).trans hp_perm), hp'_lt_l⟩)
        exact absurd (nextPermList_lex_lt hnp) (not_lt_of_ge hp'_le_p)

/-! ## Conversion between permutation lists and `Equiv.Perm (Fin r)` -/

/-- Convert a permutation list `l` of `List.range r` into an `Equiv.Perm (Fin r)`. -/
@[expose] noncomputable def permOfList {r : ℕ} {l : List ℕ} (hl : l.Perm (List.range r)) :
    Equiv.Perm (Fin r) :=
  Equiv.ofBijective
    (fun i : Fin r => ⟨l.getD i.val 0, by
      have hlen : l.length = r := by simpa using hl.length_eq
      have hmem : l[i.val]'(by omega) ∈ List.range r := hl.subset (List.getElem_mem _)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.mem_range.mp hmem⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j hij
      have hlen : l.length = r := by simpa using hl.length_eq
      have hnd : l.Nodup := hl.nodup_iff.mpr List.nodup_range
      have hv : l[i.val]'(by omega) = l[j.val]'(by omega) := by
        have hval : l.getD i.val 0 = l.getD j.val 0 := congrArg Fin.val hij
        rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.getD_some, Option.getD_some] at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv), rfl⟩)

/-- Value of `permOfList hl` at `i : Fin r`. -/
theorem permOfList_apply_val {r : ℕ} {l : List ℕ} (hl : l.Perm (List.range r))
    (i : Fin r) : (permOfList hl i).val = l.getD i.val 0 := rfl

/-- Converting an `Equiv.Perm (Fin r)` to a list via `List.ofFn` yields a permutation of
`List.range r`. -/
theorem listOfPerm_perm {r : ℕ} (π : Equiv.Perm (Fin r)) :
    (List.ofFn fun i : Fin r => (π i).val).Perm (List.range r) := by
  have hnd : (List.ofFn fun i : Fin r => (π i).val).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    exact π.injective (Fin.ext h)
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x => ?_
  simp only [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact (π i).isLt
  · intro hx
    exact ⟨π.symm ⟨x, hx⟩, by simp⟩

/-- Round-trip identity `permOfList (listOfPerm_perm π) = π`. -/
theorem permOfList_listOfPerm {r : ℕ} (π : Equiv.Perm (Fin r)) :
    permOfList (listOfPerm_perm π) = π := by
  ext i
  simp [permOfList_apply_val]

end Cslib.Algorithms.WordRAM.StochasticGame
