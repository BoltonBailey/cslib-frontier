/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.SwitchGadget.Graph
import CslibFrontier.Foundations.Data.List.ConsecutivePairs

/-!
# Explicit Hamiltonian Tour Construction for the Switch-Gadget Graph

This module constructs the forward map of the exact weight-preserving bijection between active
pairs `(α, S)` (a Boolean assignment `α : Fin m → Bool` and an active internal-vertex set
`S : Finset (Fin k)` satisfying `G.IsActivePath α S`) and valid Hamiltonian cycles in the
switch-gadget graph `GatedDAG.hcMatrix G`.

For any `(α, S)`, the tour list `tourList G α S` concatenates three segments:

1. **DAG tour (`dagTour`)**: traverses `G.chainNodes S` from `src` to `snk`, inserting the forward
   switch triple `varSw r l 0 → 1 → 2` for each traversed gated edge and `dagIn i → dagOut i` for
   each active internal vertex `i ∈ S`.
2. **Variable-diamond tour (`varTour`)**: visits each variable diamond `r` left-to-right when
   `α r = true` (detouring in reverse through unused `r`-gated switches and bypassing used ones) or
   right-to-left when `α r = false` (detouring through every `r`-gated switch).
3. **Master-chain tour (`masterTour`)**: traverses each internal equality coupler `i`, bypassing
   `dagIn i → dagOut i` when `i ∈ S` and absorbing it when `i ∉ S`.

Converting `tourList G α S` via `List.formPerm` yields `buildTourPerm G α S`, which is shown to be
a `ValidCycle`, invert `(extractAssign, extractActive)`, and have cycle weight `G.pathWeight α S`.

## Main definitions

* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.buildTourPerm`: explicit Hamiltonian cycle
  permutation built from an active pair `(α, S)` via `List.formPerm`.

## Main results

* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.buildTourPerm_valid`: `buildTourPerm G α S` is a
  `ValidCycle` whenever `G.IsActivePath α S`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.extractAssign_buildTourPerm`:
  `extractAssign G (buildTourPerm G α S) = α`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.extractActive_buildTourPerm`:
  `extractActive G (buildTourPerm G α S) = S`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.prod_hcMatrix_buildTourPerm`: the matrix edge
  product of `buildTourPerm G α S` equals `G.pathWeight α S`.

## Implementation notes

* Duplicate-freeness of `tourList G α S` is deduced via `nodup_of_complete_length` from global
  coverage (`mem_tourList`) and exact cardinality accounting (`tourList_length`), avoiding
  quadratic pairwise disjointness proofs across vertex constructors.
* Every auxiliary tour builder, length lemma, and chain lemma stays `private`; only
  `buildTourPerm` and its four interface theorems are exported to the umbrella module.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget

open MvPolynomial Finset Equiv

universe u

/-! ### 1. List-Tour and `List.formPerm` Helpers -/

section ListHelpers

private theorem formPerm_rel_of_isChain {V : Type*} [DecidableEq V] {R : V → V → Prop} :
    ∀ (L : List V) (_hnd : L.Nodup) (_hmem : ∀ x : V, x ∈ L) (hne : L ≠ []),
      List.IsChain R (L ++ [L.head hne]) → ∀ x : V, R x (L.formPerm x)
  | [], _, _, hne, _, _ => absurd rfl hne
  | a :: tl, hnd, hmem, _, hc, x => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hmem x)
    have hstep := hc.getElem i (by simp only [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left hi] at hstep
    by_cases hlt : i + 1 < (a :: tl).length
    · rw [List.formPerm_apply_lt_getElem (a :: tl) hnd i hlt]
      rwa [List.getElem_append_left hlt] at hstep
    · obtain rfl : i = tl.length := by simp only [List.length_cons] at hi hlt; omega
      rw [List.formPerm_apply_getElem_length]
      rw [List.getElem_append_right (by simp only [List.length_cons]; omega)] at hstep
      simpa only [List.length_cons, Nat.sub_self, List.getElem_singleton,
        List.head_cons] using hstep

private theorem listEdgeProd_eq_prod_fin {V R : Type*} [CommSemiring R] (w : V → V → R) :
    ∀ (L : List V) (a : V),
      listEdgeProd w (L ++ [a]) =
        ∏ i : Fin L.length, w L[i.val] (if h : i.val + 1 < L.length then L[i.val + 1] else a)
  | [], _ => by simp [listEdgeProd]
  | [b], a => by simp [listEdgeProd]
  | b :: c :: tl, a => by
    change w b c * listEdgeProd w ((c :: tl) ++ [a]) = _
    rw [listEdgeProd_eq_prod_fin w (c :: tl) a]
    exact ((Fin.prod_univ_succ (n := (c :: tl).length) fun i =>
      w (b :: c :: tl)[i.val]
        (if h : i.val + 1 < (b :: c :: tl).length then (b :: c :: tl)[i.val + 1] else a)).trans
      (congrArg (w b c * ·) (Finset.prod_congr rfl fun i _ => by
        simp only [Fin.val_succ, List.getElem_cons_succ, List.length_cons,
          Nat.add_lt_add_iff_right]))).symm

private theorem formPerm_prod_eq_listEdgeProd {V R : Type*} [DecidableEq V] [Fintype V]
    [CommSemiring R] (M : Matrix V V R) :
    ∀ (L : List V) (_hnd : L.Nodup) (_hmem : ∀ x : V, x ∈ L) (hne : L ≠ []),
      (∏ x : V, M x (L.formPerm x)) = listEdgeProd (fun a b => M a b) (L ++ [L.head hne])
  | [], _, _, hne => absurd rfl hne
  | a :: tl, hnd, hmem, _ => by
    let e := List.Nodup.getEquivOfForallMemList (a :: tl) hnd hmem
    rw [← Fintype.prod_equiv e (fun i => M (e i) ((a :: tl).formPerm (e i)))
      (fun x => M x ((a :: tl).formPerm x)) (fun _ => rfl), listEdgeProd_eq_prod_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    change M (a :: tl)[i.val] ((a :: tl).formPerm (a :: tl)[i.val]) = _
    by_cases hlt : i.val + 1 < (a :: tl).length
    · rw [dite_eq_left hlt, List.formPerm_apply_lt_getElem (a :: tl) hnd i.val hlt]
    · rw [dite_eq_right hlt, List.head_cons]
      have hil : i.val = tl.length :=
        Nat.le_antisymm (Nat.lt_succ_iff.1 i.isLt)
          (Nat.le_of_not_lt fun h => hlt (Nat.succ_lt_succ h))
      simp only [hil, List.formPerm_apply_getElem_length]

private theorem listEdgeProd_eq_one_of_isChain {V R : Type*} [CommSemiring R] {w : V → V → R} :
    ∀ {L : List V}, List.IsChain (fun a b => w a b = 1) L → listEdgeProd w L = 1
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [listEdgeProd, hc.1, one_mul]
    exact listEdgeProd_eq_one_of_isChain hc.2

private theorem formPerm_apply_of_pair {V : Type*} [DecidableEq V] (L : List V) (hnd : L.Nodup)
    {pre suf : List V} {a b : V} (hL : L = pre ++ a :: b :: suf) :
    L.formPerm a = b := by
  have hi1 : pre.length + 1 < L.length :=
    hL ▸ by simp only [List.length_append, List.length_cons]; omega
  have ha : L[pre.length] = a := by
    simp only [hL, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  have hb : L[pre.length + 1] = b := by
    simp only [hL, List.getElem_append_right (Nat.le_succ _),
      show pre.length + 1 - pre.length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [← ha, List.formPerm_apply_lt_getElem L hnd pre.length hi1, hb]

private theorem isChain_finRange_flatMap {V : Type*} {R : V → V → Prop} :
    ∀ (N : ℕ) (block : Fin N → List V) (headV : Fin N → V) (endV : V),
      (∀ i : Fin N, ∃ rest, block i = headV i :: rest) →
      (∀ i : Fin N, List.IsChain R
        (block i ++ [if h : i.val + 1 < N then headV ⟨i.val + 1, h⟩ else endV])) →
      List.IsChain R ((List.finRange N).flatMap block ++ [endV])
  | 0, _, _, endV, _, _ => List.isChain_singleton endV
  | N + 1, block, headV, endV, hhd, hch => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    cases N with
    | zero => simpa using hch 0
    | succ m' =>
      have hrec := isChain_finRange_flatMap (m' + 1) (fun j => block j.succ)
        (fun j => headV j.succ) endV (fun j => hhd j.succ) fun j => by
          simpa only [Fin.val_succ, Nat.add_lt_add_iff_right, Fin.succ_mk] using hch j.succ
      obtain ⟨rest1, h1⟩ := hhd ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩
      have htail : (List.finRange (m' + 1)).flatMap (fun a => block a.succ) ++ [endV] =
          headV ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩ ::
            (rest1 ++ (List.finRange (m' + 1)).tail.flatMap (fun a => block a.succ) ++ [endV]) := by
        rw [List.finRange_succ, List.flatMap_cons, List.tail_cons, List.append_assoc,
          show Fin.succ (0 : Fin (m' + 1)) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m')⟩ from rfl,
          h1, List.cons_append, List.append_assoc]
      rw [htail] at hrec ⊢
      exact List.isChain_split.2 ⟨by simpa only [Fin.val_zero, Nat.zero_add,
        Nat.one_lt_succ_succ, ↓reduceDIte] using hch 0, hrec⟩

private theorem nodup_of_complete_length {V : Type*} [Fintype V]
    (L : List V) (hmem : ∀ x : V, x ∈ L) (hlen : L.length = Fintype.card V) :
    L.Nodup := by
  classical
  have hdedup_len : L.dedup.length = L.length := by
    rw [← List.card_toFinset, Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hmem x),
      Finset.card_univ, hlen]
  exact ((List.dedup_sublist L).eq_of_length hdedup_len) ▸ List.nodup_dedup L

private theorem finRange_eq_cons_of_pos (N : ℕ) (hN : 0 < N) :
    List.finRange N = ⟨0, hN⟩ :: (List.finRange N).tail := by
  cases N with
  | zero => omega
  | succ _ =>
    rw [List.finRange_succ, List.tail_cons]
    rfl

private theorem sum_map_ite_const {β : Type*} (L : List β) (p : β → Bool) (c₁ c₂ : ℕ) :
    (L.map fun x => if p x then c₁ else c₂).sum + c₂ * (L.filter p).length =
      c₁ * (L.filter p).length + c₂ * L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    cases p a <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.mul_succ] <;> omega

end ListHelpers

/-! ### 2. Explicit Tour List Construction, Coverage, and Exact Length -/

section TourConstruction

variable {K : Type u} {n m k : ℕ} (G : GatedDAG K n m k)

private theorem varBot_ne_varSpine (r r' : Fin m) (j : Fin (max 1 (segCount G r') + 1)) :
    varBot (sc := segCount G) G.pos r ≠ .varSpine r' j := by
  dsimp only [varBot]
  split_ifs <;> intro h <;> cases h

private theorem varBot_ne_varSw (r r' : Fin m) (l : Fin (segCount G r')) (p : Fin 3) :
    varBot (sc := segCount G) G.pos r ≠ .varSw r' l p := by
  dsimp only [varBot]
  split_ifs <;> intro h <;> cases h

/-- Target vertex segment emitted for the destination `v` of a DAG edge along `chainNodes S`. -/
private def dagTargetSeg {sc : Fin m → ℕ} (v : Fin (k + 2)) : List (HCVertex k m sc) :=
  if h0 : v.val = 0 then []
  else if h1 : v.val ≤ k then [.dagIn ⟨v.val - 1, by omega⟩, .dagOut ⟨v.val - 1, by omega⟩]
  else [.snk]

private theorem dagTargetSeg_internal (i : Fin k) :
    dagTargetSeg (sc := segCount G) (G.internal i) = [.dagIn i, .dagOut i] := by
  dsimp only [dagTargetSeg, internal]
  rw [dite_eq_right (Nat.succ_ne_zero _), dite_eq_left (Nat.succ_le_of_lt i.isLt)]
  simp only [Nat.add_sub_cancel, Fin.eta]

private theorem dagTargetSeg_snk :
    dagTargetSeg (sc := segCount G) G.snk = [.snk] := by
  dsimp only [dagTargetSeg, snk, Fin.last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Vertex segment emitted for a single DAG edge `(u, v)` along `chainNodes S`. -/
private def dagEdgeBody (u v : Fin (k + 2)) : List (HCVertex k m (segCount G)) :=
  (match G.edge u v with
   | some (_, some r) =>
     match findGatedIdx G r (u, v) with
     | some l => [.varSw r l 0, .varSw r l 1, .varSw r l 2]
     | none => []
   | _ => []) ++
  dagTargetSeg v

/-- DAG portion of the Hamiltonian tour (`src` through `snk`). -/
private def dagTour (S : Finset (Fin k)) : List (HCVertex k m (segCount G)) :=
  .src :: (((G.chainNodes S).zip (G.chainNodes S).tail).flatMap fun p => dagEdgeBody G p.1 p.2)

/-- One segment of variable diamond `r` when `α r = true` (L→R), ending at `spineRight l`. -/
private def varSegTrue (S : Finset (Fin k)) (r : Fin m) (l : Fin (segCount G r)) :
    List (HCVertex k m (segCount G)) :=
  (if isUsedEdge G S (gatedEdge G r l) then [] else [.varSw r l 2, .varSw r l 1, .varSw r l 0]) ++
    [.varSpine r (spineRight l)]

/-- One segment of variable diamond `r` when `α r = false` (R→L), ending at `spineLeft l`. -/
private def varSegFalse (r : Fin m) (i : Fin (segCount G r)) :
    List (HCVertex k m (segCount G)) :=
  let l : Fin (segCount G r) := ⟨segCount G r - 1 - i.val, by omega⟩
  [.varSw r l 2, .varSw r l 1, .varSw r l 0, .varSpine r (spineLeft l)]

/-- Tour block through variable diamond `r`. -/
private def varBlock (α : Fin m → Bool) (S : Finset (Fin k)) (r : Fin m) :
    List (HCVertex k m (segCount G)) :=
  .varTop r ::
  if α r then
    .varSpine r 0 ::
      if segCount G r = 0 then [.varSpine r (spineLast r)]
      else (List.finRange (segCount G r)).flatMap (varSegTrue G S r)
  else
    .varSpine r (spineLast r) ::
      if segCount G r = 0 then [.varSpine r 0]
      else (List.finRange (segCount G r)).flatMap (varSegFalse G r)

/-- Variable-diamond portion of the Hamiltonian tour. -/
private def varTour (α : Fin m → Bool) (S : Finset (Fin k)) :
    List (HCVertex k m (segCount G)) :=
  (List.finRange m).flatMap (varBlock G α S)

/-- Tour block through internal-vertex equality coupler `i`. -/
private def masterBlock (S : Finset (Fin k)) (i : Fin k) :
    List (HCVertex k m (segCount G)) :=
  if i ∈ S then
    [.master i, .eqSw1 i 2, .eqSw1 i 1, .eqSw1 i 0, .eqSw2 i 2, .eqSw2 i 1, .eqSw2 i 0]
  else
    [.master i, .eqSw1 i 0, .eqSw1 i 1, .eqSw1 i 2, .dagIn i, .dagOut i,
     .eqSw2 i 0, .eqSw2 i 1, .eqSw2 i 2]

/-- Master-chain portion of the Hamiltonian tour. -/
private def masterTour (S : Finset (Fin k)) : List (HCVertex k m (segCount G)) :=
  (List.finRange k).flatMap (masterBlock G S)

/-- Full Hamiltonian tour list corresponding to `(α, S)`. -/
private def tourList (α : Fin m → Bool) (S : Finset (Fin k)) :
    List (HCVertex k m (segCount G)) :=
  dagTour G S ++ varTour G α S ++ masterTour G S

private theorem tourList_ne_nil (α : Fin m → Bool) (S : Finset (Fin k)) :
    tourList G α S ≠ [] := by
  dsimp only [tourList, dagTour]
  simp only [List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem mem_tourList_of_dagEdge (α : Fin m → Bool) (S : Finset (Fin k))
    {p : Fin (k + 2) × Fin (k + 2)} {x : HCVertex k m (segCount G)}
    (hp : p ∈ (G.chainNodes S).zip (G.chainNodes S).tail) (hx : x ∈ dagEdgeBody G p.1 p.2) :
    x ∈ tourList G α S :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨p, hp, hx⟩)))

private theorem mem_tourList_of_varBlock (α : Fin m → Bool) (S : Finset (Fin k))
    (r : Fin m) {x : HCVertex k m (segCount G)} (hx : x ∈ varBlock G α S r) :
    x ∈ tourList G α S :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨r, List.mem_finRange r, hx⟩))

private theorem mem_tourList_of_masterBlock (α : Fin m → Bool) (S : Finset (Fin k))
    (i : Fin k) {x : HCVertex k m (segCount G)} (hx : x ∈ masterBlock G S i) :
    x ∈ tourList G α S :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hx⟩)

/-- Every vertex of `HCVertex` occurs in `tourList G α S`. -/
private theorem mem_tourList (α : Fin m → Bool) (S : Finset (Fin k))
    (x : HCVertex k m (segCount G)) :
    x ∈ tourList G α S := by
  have hdag_io (i : Fin k) :
      HCVertex.dagIn i ∈ tourList G α S ∧ HCVertex.dagOut i ∈ tourList G α S := by
    by_cases hi : i ∈ S
    · obtain ⟨u, hp⟩ := List.exists_mem_consecutivePairs_snd_eq
        ((mem_chainNodes_iff G S _).2 (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
        (fun h => by simp [chainNodes, src, internal] at h)
      have hmem {v} (hv : v ∈ ([.dagIn i, .dagOut i] : List _)) : v ∈ tourList G α S :=
        mem_tourList_of_dagEdge G α S hp
          (List.mem_append_right _ ((dagTargetSeg_internal G i).symm ▸ hv))
      exact ⟨hmem List.mem_cons_self, hmem (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · refine ⟨mem_tourList_of_masterBlock G α S i ?_, mem_tourList_of_masterBlock G α S i ?_⟩ <;>
        simp [masterBlock, hi]
  cases x with
  | src => exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  | snk =>
    obtain ⟨u, hp⟩ := List.exists_mem_consecutivePairs_snd_eq
      ((mem_chainNodes_iff G S _).2 (Or.inr (Or.inr rfl)))
      (fun h => by simp [chainNodes, src, snk] at h)
    exact mem_tourList_of_dagEdge G α S hp
      (List.mem_append_right _ ((dagTargetSeg_snk G).symm ▸ List.mem_singleton_self _))
  | dagIn i => exact (hdag_io i).1
  | dagOut i => exact (hdag_io i).2
  | master i | eqSw1 i p | eqSw2 i p =>
    refine mem_tourList_of_masterBlock G α S i ?_
    dsimp only [masterBlock]
    split_ifs <;> first | exact List.mem_cons_self | (fin_cases p <;> simp)
  | varTop r => exact mem_tourList_of_varBlock G α S r List.mem_cons_self
  | varSpine r j =>
    refine mem_tourList_of_varBlock G α S r (List.mem_cons_of_mem _ ?_)
    by_cases h0 : segCount G r = 0
    · rcases spine_eq_zero_or_last G h0 j with rfl | rfl <;> cases α r <;> simp [h0]
    · cases α r with
      | true =>
        rw [ite_eq_left rfl]
        by_cases hj0 : j.val = 0
        · exact (Fin.ext hj0 : j = 0) ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem _ ?_
          rw [ite_eq_right h0]
          refine List.mem_flatMap.2 ⟨⟨j.val - 1, by omega⟩, List.mem_finRange _,
            List.mem_append_right _ ?_⟩
          have hj : spineRight (⟨j.val - 1, by omega⟩ : Fin (segCount G r)) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hj]
          exact List.mem_singleton_self _
      | false =>
        rw [ite_eq_right (by decide)]
        by_cases hjL : j = spineLast r
        · exact hjL ▸ List.mem_cons_self
        · refine List.mem_cons_of_mem _ ?_
          rw [ite_eq_right h0]
          have hlt : j.val < segCount G r := by
            have hne : j.val ≠ max 1 (segCount G r) := fun h =>
              hjL (Fin.ext (by simp only [Fin.val_last]; omega))
            omega
          refine List.mem_flatMap.2 ⟨⟨segCount G r - 1 - j.val, by omega⟩, List.mem_finRange _, ?_⟩
          simp [varSegFalse, show spineLeft (⟨segCount G r - 1 - (segCount G r - 1 - j.val),
            by omega⟩ : Fin (segCount G r)) = j from Fin.ext (by dsimp only; omega)]
  | varSw r l p =>
    by_cases hused : isUsedEdge G S (gatedEdge G r l) = true
    · refine mem_tourList_of_dagEdge G α S (of_decide_eq_true hused) (List.mem_append_left _ ?_)
      obtain ⟨wt, he⟩ := gatedEdge_spec G r l
      simp only [he, findGatedIdx_gatedEdge G r l]
      fin_cases p <;> simp
    · refine mem_tourList_of_varBlock G α S r (List.mem_cons_of_mem _ ?_)
      have hne0 : segCount G r ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt l.isLt)
      cases α r <;> simp only [Bool.false_eq_true, ↓reduceIte, hne0, List.mem_cons,
        List.mem_flatMap, List.mem_finRange, true_and]
      · refine Or.inr ⟨⟨segCount G r - 1 - l.val, by omega⟩, ?_⟩
        simp only [varSegFalse, show (⟨segCount G r - 1 - (segCount G r - 1 - l.val), by omega⟩ :
          Fin (segCount G r)) = l from Fin.ext (by dsimp only; omega)]
        fin_cases p <;> simp
      · refine Or.inr ⟨l, ?_⟩
        fin_cases p <;> simp [varSegTrue, hused]

private theorem isUsedEdge_eq_false_of_assign_false {α : Fin m → Bool} {S : Finset (Fin k)}
    (hact : G.IsActivePath α S) {r : Fin m} (hα : α r = false) (l : Fin (segCount G r)) :
    isUsedEdge G S (gatedEdge G r l) = false := by
  rw [isUsedEdge, decide_eq_false_iff_not]
  intro hused
  obtain ⟨_, _, hedge, hact_e⟩ := List.isChain_iff_forall_mem_consecutivePairs.1 hact _ hused
  obtain ⟨_, he'⟩ := gatedEdge_spec G r l
  rw [hedge] at he'
  cases hα.symm.trans (hact_e r (Prod.mk.inj (Option.some.inj he')).2)

private theorem toFinset_filter_finRange_mem (S : Finset (Fin k)) :
    ((List.finRange k).filter fun i => decide (i ∈ S)).toFinset = S :=
  Finset.ext fun i => by
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Number of gated edges traversed by `G.chainNodes S`. -/
private def gUsedCount (S : Finset (Fin k)) : ℕ :=
  (((G.chainNodes S).zip (G.chainNodes S).tail).filter
    fun p => ((G.edge p.1 p.2).bind Prod.snd).isSome).length

private theorem length_dagTour (S : Finset (Fin k)) :
    (dagTour G S).length = 2 + 2 * S.card + 3 * gUsedCount G S := by
  let pairs := (G.chainNodes S).zip (G.chainNodes S).tail
  dsimp only [dagTour, gUsedCount]
  rw [List.length_cons, List.length_flatMap]
  have hbody : ∀ p ∈ pairs,
      (dagEdgeBody G p.1 p.2).length =
        (if ((G.edge p.1 p.2).bind Prod.snd).isSome then 3 else 0) +
        (dagTargetSeg (sc := segCount G) p.2).length := fun p _ => by
    dsimp only [dagEdgeBody]
    rw [List.length_append]
    congr 1
    rcases he : G.edge p.1 p.2 with _ | ⟨wt, _ | r⟩
    · rfl
    · rfl
    · obtain ⟨_, hf, _⟩ := findGatedIdx_of_edge G he
      dsimp only
      rw [hf]
      rfl
  rw [List.map_congr_left hbody, List.sum_map_add]
  have hsum_g := sum_map_ite_const pairs (fun p => ((G.edge p.1 p.2).bind Prod.snd).isSome) 3 0
  have hsum_v : (pairs.map fun p => (dagTargetSeg (sc := segCount G) p.2).length).sum =
      2 * S.card + 1 := by
    change (pairs.map ((fun v => (dagTargetSeg (sc := segCount G) v).length) ∘ Prod.snd)).sum = _
    rw [← List.map_map, List.map_snd_consecutivePairs]
    simp only [chainNodes, List.cons_append, List.tail_cons, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, dagTargetSeg_snk, List.length_cons, List.length_nil,
      List.map_map]
    rw [List.map_congr_left (g := fun _ => 2) (fun i _ => by
      simp only [Function.comp_apply, dagTargetSeg_internal, List.length_cons, List.length_nil]),
      List.map_const', List.sum_replicate, smul_eq_mul,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _),
      toFinset_filter_finRange_mem]
    omega
  change (pairs.map _).sum + (pairs.map _).sum + 1 = _
  rw [hsum_v]
  dsimp only [pairs] at hsum_g ⊢
  omega

private theorem length_masterTour (S : Finset (Fin k)) :
    (masterTour G S).length + 2 * S.card = 9 * k := by
  dsimp only [masterTour]
  rw [List.length_flatMap, List.map_congr_left (g := fun i => if decide (i ∈ S) then 7 else 9)
    fun i _ => by
      dsimp only [masterBlock]
      by_cases hi : i ∈ S <;> simp [hi]]
  have h1 := sum_map_ite_const (List.finRange k) (fun i => decide (i ∈ S)) 7 9
  rw [List.length_finRange, ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _),
    toFinset_filter_finRange_mem] at h1
  omega

private theorem length_varTour (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (varTour G α S).length + 3 * gUsedCount G S =
      m + (∑ r : Fin m, (max 1 (segCount G r) + 1)) + ∑ r : Fin m, segCount G r * 3 := by
  let gUsedR (r : Fin m) : ℕ :=
    ((List.finRange (segCount G r)).filter fun l => isUsedEdge G S (gatedEdge G r l)).length
  have hblock : ∀ r : Fin m,
      (varBlock G α S r).length + 3 * gUsedR r =
        1 + (max 1 (segCount G r) + 1) + segCount G r * 3 := fun r => by
    dsimp only [varBlock, gUsedR]
    by_cases h0 : segCount G r = 0
    · have hlen0 := (List.length_filter_le (fun l => isUsedEdge G S (gatedEdge G r l))
        (List.finRange (segCount G r))).trans_eq List.length_finRange
      cases α r <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil] <;> omega
    · cases hα : α r with
      | true =>
        rw [ite_eq_left rfl, ite_eq_right h0, List.length_cons, List.length_cons,
          List.length_flatMap, List.map_congr_left
            (g := fun l => if isUsedEdge G S (gatedEdge G r l) then 1 else 4)
            fun l _ => by
              dsimp only [varSegTrue]
              split_ifs <;> rfl]
        have h1 := sum_map_ite_const (List.finRange (segCount G r))
          (fun l => isUsedEdge G S (gatedEdge G r l)) 1 4
        rw [List.length_finRange] at h1
        omega
      | false =>
        rw [List.filter_eq_nil_iff.2 fun l _ => by
          simp [isUsedEdge_eq_false_of_assign_false G hact hα l]]
        simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_flatMap,
          varSegFalse, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul,
          List.length_finRange]
        omega
  have hsum_gUsedR : ∑ r : Fin m, gUsedR r = gUsedCount G S := by
    let grFin (r : Fin m) : Finset (Fin (k + 2) × Fin (k + 2)) :=
      (Finset.univ.filter fun l : Fin (segCount G r) => isUsedEdge G S (gatedEdge G r l)).image
        (gatedEdge G r)
    have hcard_r : ∀ r : Fin m, gUsedR r = (grFin r).card := fun r => by
      dsimp only [gUsedR, grFin]
      rw [Finset.card_image_of_injective _ (fun _ _ h => gatedEdge_inj_same G r h),
        ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      exact congrArg Finset.card (Finset.ext fun l => by simp)
    simp_rw [hcard_r]
    rw [← Finset.card_biUnion]
    · dsimp only [gUsedCount]
      rw [← List.toFinset_card_of_nodup
        ((List.Nodup.consecutivePairs ((pairwise_lt_chainNodes G S).imp ne_of_lt)).filter _)]
      refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, grFin, Finset.mem_image,
        Finset.mem_filter, List.mem_toFinset, List.mem_filter, isUsedEdge, decide_eq_true_eq]
      constructor
      · rintro ⟨r, l, hp_in, rfl⟩
        obtain ⟨_, he⟩ := gatedEdge_spec G r l
        exact ⟨hp_in, he ▸ rfl⟩
      · rintro ⟨hp_in, hsome⟩
        rcases he : G.edge p.1 p.2 with _ | ⟨_, _ | r⟩
        · exact Bool.noConfusion (he ▸ hsome)
        · exact Bool.noConfusion (he ▸ hsome)
        · obtain ⟨l, _, hl⟩ := findGatedIdx_of_edge G he
          exact ⟨r, l, hl.symm ▸ hp_in, hl⟩
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
      obtain ⟨l₁, _, rfl⟩ := Finset.mem_image.1 hp1
      obtain ⟨l₂, _, heq⟩ := Finset.mem_image.1 hp2
      exact hne (gatedEdge_gate_eq G heq.symm)
  dsimp only [varTour]
  rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange,
    ← hsum_gUsedR, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hblock, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Exact length identity: `(tourList G α S).length = Fintype.card (HCVertex k m (segCount G))`
whenever `G.IsActivePath α S`. -/
private theorem tourList_length (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (tourList G α S).length = Fintype.card (HCVertex k m (segCount G)) := by
  have hdag := length_dagTour G S
  have hmas := length_masterTour G S
  have hvar := length_varTour G α S hact
  dsimp only [tourList]
  rw [List.length_append, List.length_append, card_hcVertex]
  omega

private theorem tourList_nodup (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) : (tourList G α S).Nodup :=
  nodup_of_complete_length (tourList G α S) (mem_tourList G α S) (tourList_length G α S hact)

/-! ### 3. Chain Validity, Weight Product, and Exported Tour Permutation -/

section ChainAndWeight

variable [CommSemiring K]

private theorem hcAllow_of_label {x y : HCVertex k m (segCount G)} {w : Fin n ⊕ K}
    (h : hcEdgeLabel G x y = some w) : hcAllow G x y :=
  show (hcEdgeLabel G x y).isSome = true from h ▸ rfl

private theorem hcMatrix_eq_one_of_label_one
    {x y : HCVertex k m (segCount G)} (h : hcEdgeLabel G x y = some (.inr 1)) :
    hcMatrix G x y = 1 := by
  rw [hcMatrix_eq_of_label G h]
  simp only [Sum.elim_inr, map_one]

/-- Every edge of `masterBlock G S i ++ [nextMaster i]` has label `some (.inr 1)`. -/
private theorem isChain_masterBlock (S : Finset (Fin k)) (i : Fin k) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (masterBlock G S i ++ [nextMaster i]) := by
  dsimp only [masterBlock]
  split_ifs <;> simp [hcEdgeLabel]

/-- Every edge of `masterTour G S ++ [.src]` has label `some (.inr 1)`. -/
private theorem isChain_masterTour (S : Finset (Fin k)) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (masterTour G S ++ [.src]) :=
  isChain_finRange_flatMap k (masterBlock G S) HCVertex.master .src
    (fun i => by
      dsimp only [masterBlock]
      split_ifs <;> exact ⟨_, rfl⟩)
    (isChain_masterBlock G S)

omit [CommSemiring K] in
private theorem masterTour_cons (S : Finset (Fin k)) :
    ∃ rest, masterTour G S = .master ⟨0, G.pos⟩ :: rest := by
  dsimp only [masterTour]
  rw [finRange_eq_cons_of_pos k G.pos, List.flatMap_cons]
  dsimp only [masterBlock]
  split_ifs <;> exact ⟨_, rfl⟩

/-- Reverse 4-edge switch traversal `varSpine r j₁ → varSw r l 2 → 1 → 0 → varSpine r j₂`. -/
private theorem isChain_varSw_rev {r : Fin m} {l : Fin (segCount G r)}
    {j₁ j₂ : Fin (max 1 (segCount G r) + 1)} (h0 : segCount G r ≠ 0)
    (hj₁ : l.val = j₁.val ∨ l.val + 1 = j₁.val)
    (hj₂ : j₂ = spineLeft l ∨ j₂ = spineRight l) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      [.varSpine r j₁, .varSw r l 2, .varSw r l 1, .varSw r l 0, .varSpine r j₂] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  refine ⟨?_, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl),
    ite_eq_left (Or.inr (hj₂.imp (congrArg (HCVertex.varSpine r))
      (congrArg (HCVertex.varSpine r))))⟩
  dsimp only [hcEdgeLabel]
  rw [ite_eq_right (fun h => varBot_ne_varSw G r r l 2 h.1.symm), ite_eq_right h0]
  exact ite_eq_left ⟨rfl, rfl, hj₁⟩

/-- Every edge of `varBlock G α S r ++ [varBot G.pos r]` has label `some (.inr 1)`. -/
private theorem isChain_varBlock (α : Fin m → Bool) (S : Finset (Fin k)) (r : Fin m) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varBlock G α S r ++ [varBot G.pos r]) := by
  let R (a b : HCVertex k m (segCount G)) : Prop := hcEdgeLabel G a b = some (.inr 1)
  change List.IsChain R (varBlock G α S r ++ [varBot G.pos r])
  have htop {y} (hy : y = .varSpine r 0 ∨ y = .varSpine r (spineLast r)) : R (.varTop r) y := by
    dsimp only [R, hcEdgeLabel]
    exact ite_eq_left hy
  have hbot {j} (hj : j = 0 ∨ j = spineLast r) : R (.varSpine r j) (varBot G.pos r) := by
    dsimp only [R, hcEdgeLabel]
    exact ite_eq_left ⟨rfl, hj⟩
  have hsegs : ∀ (N : ℕ) (node : Fin (N + 1) → HCVertex k m (segCount G))
      (seg : Fin N → List (HCVertex k m (segCount G))),
      (∀ i : Fin N, ∃ mid, seg i = mid ++ [node i.succ] ∧
        List.IsChain R (node i.castSucc :: mid ++ [node i.succ])) →
      R (node (Fin.last N)) (varBot G.pos r) →
      List.IsChain R (node 0 :: (List.finRange N).flatMap seg ++ [varBot G.pos r]) := by
    intro N
    induction N with
    | zero =>
      intro node _ _ hend
      exact List.isChain_cons_cons.2 ⟨hend, List.isChain_singleton _⟩
    | succ N ih =>
      intro node seg hstep hend
      obtain ⟨mid, hseg0, hch0⟩ := hstep 0
      rw [show node 0 :: (List.finRange (N + 1)).flatMap seg ++ [varBot G.pos r] =
          (node 0 :: mid) ++ node (Fin.succ 0) ::
            ((List.finRange N).flatMap (seg ∘ Fin.succ) ++ [varBot G.pos r]) by
        simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, hseg0,
          List.cons_append, List.append_assoc, List.nil_append, Function.comp_def]]
      exact List.isChain_split.2 ⟨hch0, ih (node ∘ Fin.succ) (seg ∘ Fin.succ)
        (fun i => hstep i.succ) hend⟩
  dsimp only [varBlock]
  rw [List.cons_append]
  by_cases h0 : segCount G r = 0
  · cases α r <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    · refine ⟨htop (Or.inr rfl), ?_, hbot (Or.inl rfl)⟩
      dsimp only [R, hcEdgeLabel]
      rw [ite_eq_right (fun h => varBot_ne_varSpine G r r 0 h.1.symm), ite_eq_left h0]
      exact ite_eq_left (Or.inr ⟨rfl, rfl⟩)
    · refine ⟨htop (Or.inl rfl), ?_, hbot (Or.inr rfl)⟩
      dsimp only [R, hcEdgeLabel]
      rw [ite_eq_right (fun h => varBot_ne_varSpine G r r (spineLast r) h.1.symm), ite_eq_left h0]
      exact ite_eq_left (Or.inl ⟨rfl, rfl⟩)
  · cases α r with
    | true =>
      rw [ite_eq_left rfl, ite_eq_right h0, List.cons_append]
      have hbody := hsegs (segCount G r) (fun j => .varSpine r ⟨j.val, by omega⟩) (varSegTrue G S r)
        (fun l => by
          refine ⟨_, rfl, ?_⟩
          by_cases hu : isUsedEdge G S (gatedEdge G r l) = true
          · rw [ite_eq_left hu, List.singleton_append, List.isChain_cons_cons]
            refine ⟨?_, List.isChain_singleton _⟩
            dsimp only [R, hcEdgeLabel]
            rw [ite_eq_right (fun h => varBot_ne_varSpine G r r _ h.1.symm), ite_eq_right h0]
            exact ite_eq_left ⟨rfl, rfl⟩
          · rw [ite_eq_right hu]
            exact isChain_varSw_rev G h0 (Or.inl rfl) (Or.inr rfl))
        (hbot (Or.inr (Fin.ext (by simp only [Fin.val_last]; omega))))
      exact List.isChain_cons_cons.2 ⟨htop (Or.inl rfl), hbody⟩
    | false =>
      rw [ite_eq_right (by decide), ite_eq_right h0, List.cons_append]
      have hbody := hsegs (segCount G r) (fun j => .varSpine r ⟨segCount G r - j.val, by omega⟩)
        (varSegFalse G r) (fun i => by
          let l : Fin (segCount G r) := ⟨segCount G r - 1 - i.val, by omega⟩
          have hleft : spineLeft l = ⟨segCount G r - i.succ.val, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ, l]; omega)
          have hright : spineRight l = ⟨segCount G r - i.castSucc.val, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_castSucc, l]; omega)
          exact ⟨[.varSw r l 2, .varSw r l 1, .varSw r l 0],
            by simp only [varSegFalse, l, hleft, List.cons_append, List.nil_append],
            by simpa only [List.cons_append, List.nil_append, hleft, hright] using
              isChain_varSw_rev G (l := l) (j₁ := spineRight l) (j₂ := spineLeft l) h0
                (Or.inr rfl) (Or.inl rfl)⟩)
        (hbot (Or.inl (Fin.ext (by simp only [Fin.val_last, Nat.sub_self, Fin.val_zero]))))
      have hnode0 : (⟨segCount G r - (0 : Fin (segCount G r + 1)).val, by omega⟩ :
          Fin (max 1 (segCount G r) + 1)) = spineLast r :=
        Fin.ext (by simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]; omega)
      rw [hnode0] at hbody
      exact List.isChain_cons_cons.2 ⟨htop (Or.inr rfl), hbody⟩

/-- Every edge of `varTour G α S ++ [.master ⟨0, G.pos⟩]` has label `some (.inr 1)`. -/
private theorem isChain_varTour (α : Fin m → Bool) (S : Finset (Fin k)) :
    List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varTour G α S ++ [.master ⟨0, G.pos⟩]) :=
  isChain_finRange_flatMap m (varBlock G α S) HCVertex.varTop (.master ⟨0, G.pos⟩)
    (fun _ => ⟨_, rfl⟩)
    (isChain_varBlock G α S)

omit [CommSemiring K] in
private theorem varTour_append_master_cons (α : Fin m → Bool) (S : Finset (Fin k)) :
    ∃ rest, varTour G α S ++ masterTour G S = afterSnk G.pos :: rest := by
  dsimp only [afterSnk, varTour]
  by_cases hm : 0 < m
  · rw [dite_eq_left hm, finRange_eq_cons_of_pos m hm, List.flatMap_cons, List.append_assoc]
    exact ⟨_, rfl⟩
  · have hnil : List.finRange m = [] :=
      List.eq_nil_iff_length_eq_zero.2 (List.length_finRange ▸ Nat.eq_zero_of_not_pos hm)
    rw [dite_eq_right hm, hnil, List.flatMap_nil, List.nil_append]
    exact masterTour_cons G S

/-- Single-edge chain validity and weight product for `dagEdgeBody G u v`. -/
private theorem dagEdgeBody_chain_and_prod (α : Fin m → Bool) {u v : Fin (k + 2)}
    (hlt_uv : u.val < v.val) (hact_e : G.IsActiveEdge α u v) :
    ∃ pre : List (HCVertex k m (segCount G)),
      dagEdgeBody G u v = pre ++ [dagSrcV v] ∧
      List.IsChain (hcAllow G) ((dagSrcV u :: pre) ++ [dagSrcV v]) ∧
      listEdgeProd (fun a b => hcMatrix G a b) ((dagSrcV u :: pre) ++ [dagSrcV v]) =
        G.edgeWeight α u v := by
  obtain ⟨wt, g, hedge, hact_g⟩ := hact_e
  have hu_cases : u = G.src ∨ ∃ i : Fin k, u = G.internal i :=
    if h0 : u.val = 0 then Or.inl (Fin.ext h0)
    else Or.inr ⟨⟨u.val - 1, by omega⟩, Fin.ext (Nat.sub_add_cancel (by omega)).symm⟩
  have hv_cases : (∃ j : Fin k, v = G.internal j) ∨ v = G.snk :=
    if hle : v.val ≤ k then
      Or.inl ⟨⟨v.val - 1, by omega⟩, Fin.ext (Nat.sub_add_cancel (by omega)).symm⟩
    else Or.inr (Fin.ext (by dsimp only [snk, Fin.last]; omega))
  have hd_chain (w : Fin n ⊕ K) (x : HCVertex k m (segCount G))
      (hx : hcEdgeLabel G x (dagDstV v) = some w) :
      ∃ pre',
        dagTargetSeg (sc := segCount G) v = pre' ++ [dagSrcV v] ∧
        List.IsChain (hcAllow G) ((x :: pre') ++ [dagSrcV v]) ∧
        listEdgeProd (fun a b => hcMatrix G a b) ((x :: pre') ++ [dagSrcV v]) =
          Sum.elim X C w := by
    rcases hv_cases with ⟨j, rfl⟩ | rfl
    · rw [dagTargetSeg_internal, dagSrcV_internal]
      rw [dagDstV_internal] at hx
      have hio : hcEdgeLabel G (.dagIn j) (.dagOut j) = some (.inr 1) := ite_eq_left rfl
      refine ⟨[.dagIn j], rfl,
        by simpa only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.isChain_singleton, and_true] using ⟨hcAllow_of_label G hx, hcAllow_of_label G hio⟩,
        by simp only [List.cons_append, List.nil_append, listEdgeProd, mul_one,
          hcMatrix_eq_of_label G hx, hcMatrix_eq_one_of_label_one G hio]⟩
    · rw [dagTargetSeg_snk, dagSrcV_snk]
      rw [dagDstV_snk] at hx
      exact ⟨[], rfl, List.isChain_cons_cons.2 ⟨hcAllow_of_label G hx, List.isChain_singleton _⟩, by
        simp only [List.cons_append, List.nil_append, listEdgeProd, mul_one,
          hcMatrix_eq_of_label G hx]⟩
  cases g with
  | none =>
    have hlab : hcEdgeLabel G (dagSrcV u) (dagDstV v) = some wt := by
      rcases hu_cases with rfl | ⟨i, rfl⟩ <;> rcases hv_cases with ⟨j, rfl⟩ | rfl
      · simp only [dagSrcV_src, dagDstV_internal, hcEdgeLabel, hedge]
      · exact nomatch G.no_st.symm.trans hedge
      · simp only [dagSrcV_internal, dagDstV_internal, hcEdgeLabel, hedge]
      · simp only [dagSrcV_internal, dagDstV_snk, hcEdgeLabel, hedge]
    obtain ⟨pre', hpre', hch', hpr'⟩ := hd_chain wt (dagSrcV u) hlab
    exact ⟨pre', by simp only [dagEdgeBody, hedge, List.nil_append, hpre'], hch',
      hpr'.trans (by simp only [edgeWeight, hedge])⟩
  | some r =>
    obtain ⟨l, hf, hl⟩ := findGatedIdx_of_edge G (p := (u, v)) hedge
    have hwt_eq : gatedEdgeWeight G r l = wt := gatedEdgeWeight_eq G hl hedge
    have hlab0 : hcEdgeLabel G (dagSrcV u) (.varSw r l 0) = some wt := by
      rcases hu_cases with rfl | ⟨i, rfl⟩ <;>
        simp only [dagSrcV_src, dagSrcV_internal, hcEdgeLabel, hl, hwt_eq, and_self, ↓reduceIte]
    have hlab01 : hcEdgeLabel G (.varSw r l 0) (.varSw r l 1) = some (.inr 1) :=
      ite_eq_left (Or.inl rfl)
    have hlab12 : hcEdgeLabel G (.varSw r l 1) (.varSw r l 2) = some (.inr 1) :=
      ite_eq_left (Or.inr rfl)
    have hlab2 : hcEdgeLabel G (.varSw r l 2) (dagDstV v) = some (.inr 1) :=
      ite_eq_left (Or.inr (congrArg dagDstV (congrArg Prod.snd hl).symm))
    obtain ⟨pre', hpre', hch', hpr'⟩ := hd_chain (.inr 1) (.varSw r l 2) hlab2
    refine ⟨[.varSw r l 0, .varSw r l 1, .varSw r l 2] ++ pre',
      by simp only [dagEdgeBody, hedge, hf, hpre', List.append_assoc],
      by
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch' ⊢
        exact ⟨hcAllow_of_label G hlab0, hcAllow_of_label G hlab01,
          hcAllow_of_label G hlab12, hch'⟩,
      by
        simp only [List.cons_append, List.nil_append, listEdgeProd] at hpr' ⊢
        simp only [hcMatrix_eq_of_label G hlab0, hcMatrix_eq_one_of_label_one G hlab01,
          hcMatrix_eq_one_of_label_one G hlab12, hpr', Sum.elim_inr, map_one, mul_one,
          edgeWeight, hedge, ite_eq_left (hact_g r rfl)]⟩

/-- Chain validity and exact weight-product identity on the DAG tour segment. -/
private theorem dagTour_chain_and_prod (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    List.IsChain (hcAllow G) (dagTour G S ++ [afterSnk G.pos]) ∧
    listEdgeProd (fun a b => hcMatrix G a b) (dagTour G S ++ [afterSnk G.pos]) =
      G.pathWeight α S := by
  have haux : ∀ (L : List (Fin (k + 2))) (hne : L ≠ []),
      L.Pairwise (· < ·) → List.IsChain (G.IsActiveEdge α) L → L.getLast hne = G.snk →
      let tour := dagSrcV (sc := segCount G) (L.head hne) ::
        (L.zip L.tail).flatMap (fun p => dagEdgeBody G p.1 p.2)
      List.IsChain (hcAllow G) (tour ++ [afterSnk G.pos]) ∧
      listEdgeProd (fun a b => hcMatrix G a b) (tour ++ [afterSnk G.pos]) =
        listEdgeProd (G.edgeWeight α) L := fun L => by
    induction L with
    | nil => exact fun hne => absurd rfl hne
    | cons u rest ih =>
      intro hne hpw hch hlast
      cases rest with
      | nil =>
        subst hlast
        have hlab : hcEdgeLabel G .snk (afterSnk G.pos) = some (.inr 1) := ite_eq_left rfl
        simpa only [List.head_cons, List.tail_cons, List.zip_nil_right, List.flatMap_nil,
          List.singleton_append, dagSrcV_snk, List.isChain_cons_cons, List.isChain_singleton,
          and_true, listEdgeProd, mul_one] using
          ⟨hcAllow_of_label G hlab, hcMatrix_eq_one_of_label_one G hlab⟩
      | cons v tl =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨ih_ch, ih_prod⟩ := ih (List.cons_ne_nil v tl) (List.pairwise_cons.1 hpw).2 hch.2
          (by simpa only [List.getLast_cons (List.cons_ne_nil v tl)] using hlast)
        dsimp only [List.head_cons] at ih_ch ih_prod
        obtain ⟨pre, hpre, hch_pre, hpr_pre⟩ := dagEdgeBody_chain_and_prod G α
          ((List.pairwise_cons.1 hpw).1 v List.mem_cons_self) hch.1
        have hstep_list :
            (dagSrcV (sc := segCount G) u ::
              ((u :: v :: tl).zip (u :: v :: tl).tail).flatMap
                (fun p => dagEdgeBody G p.1 p.2)) ++ [afterSnk G.pos] =
            (dagSrcV u :: pre) ++
              dagSrcV v ::
                (((v :: tl).zip (v :: tl).tail).flatMap (fun p => dagEdgeBody G p.1 p.2) ++
                  [afterSnk G.pos]) := by
          simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons, hpre,
            List.cons_append, List.append_assoc]
          rfl
        dsimp only [List.head_cons, listEdgeProd]
        rw [hstep_list, listEdgeProd_append_mid, hpr_pre]
        exact ⟨List.isChain_split.2 ⟨hch_pre, ih_ch⟩, congrArg (G.edgeWeight α u v * ·) ih_prod⟩
  have hne : G.chainNodes S ≠ [] :=
    List.ne_nil_of_length_pos
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (chainNodes_length_ge_two G S))
  simpa only [show (G.chainNodes S).head hne = G.src from rfl, dagSrcV_src, dagTour,
    pathWeight] using haux (G.chainNodes S) hne (pairwise_lt_chainNodes G S) hact
      ((List.getLast_eq_getElem hne).trans (chainNodes_getElem_last G S))

/-- Full cyclic tour `tourList G α S ++ [.src]` uses only allowed edges and has edge-weight
product equal to `G.pathWeight α S`. -/
private theorem tourList_chain_and_prod (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    List.IsChain (hcAllow G) (tourList G α S ++ [.src]) ∧
    listEdgeProd (fun a b => hcMatrix G a b) (tourList G α S ++ [.src]) = G.pathWeight α S := by
  have ⟨hdag_ch, hdag_pr⟩ := dagTour_chain_and_prod G α S hact
  obtain ⟨restM, hmas_hd⟩ := masterTour_cons G S
  have hvm_lab : List.IsChain (fun a b => hcEdgeLabel G a b = some (.inr 1))
      (varTour G α S ++ masterTour G S ++ [.src]) := by
    have hmas_ch := isChain_masterTour G S
    rw [hmas_hd, List.cons_append] at hmas_ch
    rw [List.append_assoc, hmas_hd, List.cons_append]
    exact List.isChain_split.2 ⟨isChain_varTour G α S, hmas_ch⟩
  have hvm_allow : List.IsChain (hcAllow G) (varTour G α S ++ masterTour G S ++ [.src]) :=
    hvm_lab.imp fun _ _ h => hcAllow_of_label G h
  have hvm_prod : listEdgeProd (fun a b => hcMatrix G a b)
      (varTour G α S ++ masterTour G S ++ [.src]) = 1 :=
    listEdgeProd_eq_one_of_isChain (hvm_lab.imp fun _ _ h => hcMatrix_eq_one_of_label_one G h)
  obtain ⟨restVM, hvm_hd⟩ := varTour_append_master_cons G α S
  rw [hvm_hd, List.cons_append] at hvm_allow hvm_prod
  rw [show tourList G α S ++ [.src] = dagTour G S ++ (afterSnk G.pos :: (restVM ++ [.src])) by
    dsimp only [tourList]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (varTour G α S), hvm_hd,
      List.cons_append],
    listEdgeProd_append_mid, hdag_pr, hvm_prod, mul_one]
  exact ⟨List.isChain_split.2 ⟨hdag_ch, hvm_allow⟩, rfl⟩

/-- Permutation built from `(α, S)` via `List.formPerm`. -/
def buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k)) :
    Perm (HCVertex k m (segCount G)) :=
  (tourList G α S).formPerm

/-- `buildTourPerm G α S` is a valid Hamiltonian cycle whenever `G.IsActivePath α S`. -/
theorem buildTourPerm_valid (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) : ValidCycle G (buildTourPerm G α S) :=
  ⟨(Set.eq_univ_iff_forall (s := {a | a ∈ tourList G α S}).2 (mem_tourList G α S)) ▸
      (tourList_nodup G α S hact).isCycleOn_formPerm,
    formPerm_rel_of_isChain (tourList G α S) (tourList_nodup G α S hact)
      (mem_tourList G α S) (tourList_ne_nil G α S) (tourList_chain_and_prod G α S hact).1⟩

omit [CommSemiring K] in
/-- Extracting the Boolean assignment from `buildTourPerm G α S` recovers `α`. -/
theorem extractAssign_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    extractAssign G (buildTourPerm G α S) = α := by
  funext r
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange r)
  have hpair (v : HCVertex k m (segCount G))
      (hb : ∃ suf, varBlock G α S r = .varTop r :: v :: suf) :
      buildTourPerm G α S (.varTop r) = v := by
    obtain ⟨suf, hb⟩ := hb
    exact formPerm_apply_of_pair (tourList G α S) (tourList_nodup G α S hact)
      (pre := dagTour G S ++ l₁.flatMap (varBlock G α S))
      (suf := suf ++ l₂.flatMap (varBlock G α S) ++ masterTour G S) (by
        simp only [tourList, varTour, hl, List.flatMap_append, List.flatMap_cons, hb,
          List.append_assoc, List.cons_append])
  dsimp only [extractAssign]
  cases hα : α r
  · rw [hpair (.varSpine r (spineLast r)) (by
      simp only [varBlock, hα, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩)]
    exact decide_eq_false fun h =>
      zero_ne_spineLast G r (eq_of_heq (HCVertex.varSpine.inj h).2).symm
  · rw [hpair (.varSpine r 0) (by
      simp only [varBlock, hα, ↓reduceIte]
      exact ⟨_, rfl⟩)]
    exact decide_eq_true rfl

omit [CommSemiring K] in
/-- Extracting the active internal-vertex set from `buildTourPerm G α S` recovers `S`. -/
theorem extractActive_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    extractActive G (buildTourPerm G α S) = S := by
  ext i
  simp only [extractActive, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange i)
  have hpair {pre suf a b} (hb : masterBlock G S i = pre ++ a :: b :: suf) :
      buildTourPerm G α S a = b :=
    formPerm_apply_of_pair (tourList G α S) (tourList_nodup G α S hact)
      (pre := dagTour G S ++ varTour G α S ++ l₁.flatMap (masterBlock G S) ++ pre)
      (suf := suf ++ l₂.flatMap (masterBlock G S)) (by
        simp only [tourList, masterTour, hl, List.flatMap_append, List.flatMap_cons, hb,
          List.append_assoc, List.cons_append])
  by_cases hi : i ∈ S
  · have h1 := hpair (pre := [.master i, .eqSw1 i 2]) (a := .eqSw1 i 1) (b := .eqSw1 i 0)
      (suf := [.eqSw2 i 2, .eqSw2 i 1, .eqSw2 i 0])
      (by simp only [masterBlock, hi, ↓reduceIte, List.cons_append, List.nil_append])
    exact ⟨fun _ => hi, fun _ => h1⟩
  · have h1 := hpair (pre := [.master i, .eqSw1 i 0]) (a := .eqSw1 i 1) (b := .eqSw1 i 2)
      (suf := [.dagIn i, .dagOut i, .eqSw2 i 0, .eqSw2 i 1, .eqSw2 i 2])
      (by simp only [masterBlock, hi, ↓reduceIte, List.cons_append, List.nil_append])
    exact ⟨(fun h => nomatch h1.symm.trans h), fun h => absurd h hi⟩

/-- The matrix weight product along `buildTourPerm G α S` equals `G.pathWeight α S`. -/
theorem prod_hcMatrix_buildTourPerm (α : Fin m → Bool) (S : Finset (Fin k))
    (hact : G.IsActivePath α S) :
    (∏ x, hcMatrix G x (buildTourPerm G α S x)) = G.pathWeight α S := by
  dsimp only [buildTourPerm]
  rw [formPerm_prod_eq_listEdgeProd (hcMatrix G) (tourList G α S)
    (tourList_nodup G α S hact) (mem_tourList G α S) (tourList_ne_nil G α S)]
  exact (tourList_chain_and_prod G α S hact).2

end ChainAndWeight

end TourConstruction

end Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget
