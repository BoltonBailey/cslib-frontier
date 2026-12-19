/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.BentleyDominance.Defs
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Exactness & Potential Bound of the Bentley Dominance Engine

Proves exact preservation of `domPairCount`, maintenance of `BentleyInv`, and monotonicity of
the binomial work potential `totalPot` across every iteration of `bentleyPass`, together with
exactness of the 1D leaf tally `countLeafSorted` on grouped leaf streams.

## Main results

* `Cslib.Algorithms.BentleyDominance.bentleyPass_iterate_spec`: multi-round exactness of
  `domPairCount`, preservation of `BentleyInv`, and monotonicity of `totalPot`.
* `Cslib.Algorithms.BentleyDominance.countLeafSorted_flatMap_range_eq_domPairCount`: leaf-tally
  exactness on grouped leaf streams.

## References

* [ImpagliazzoPaturiSchneider2013]: Russell Impagliazzo, Ramamohan Paturi, and Stefan Schneider,
  *A Satisfiability Algorithm for Sparse Depth Two Threshold Circuits*, FOCS 2013, pp. 479–488.
-/

public section

namespace Cslib.Algorithms.BentleyDominance

open Cslib.BitString Turing.MultiTapeTM Internal

/-! ### Bilinear Pair Sums, Potential, & Group-Stream Helpers -/

private abbrev runLenStream :=
  streamRun (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
    (fun r => runLenEmit r.1 r.2)

private abbrev splitStream (topW : List ℤ) :=
  streamRun (fun r : SplitState × Sum ℕ DomPoint => splitNext r.1 r.2)
    (fun r => splitEmit topW r.1 r.2)

private def domPairSum (topW : List ℤ) (P : ℤ → ℤ → Bool) (A B : List DomPoint) : ℕ :=
  (A.map fun r => (B.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum

private lemma domPairCount_eq_domPairSum (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (pts : List DomPoint) : domPairCount topW P pts = domPairSum topW P pts pts := rfl

private lemma domPairSum_append_left (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (A₁ A₂ B : List DomPoint) :
    domPairSum topW P (A₁ ++ A₂) B = domPairSum topW P A₁ B + domPairSum topW P A₂ B := by
  simp only [domPairSum, List.map_append, List.sum_append]

private lemma domPairSum_append_right (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (A B₁ B₂ : List DomPoint) :
    domPairSum topW P A (B₁ ++ B₂) = domPairSum topW P A B₁ + domPairSum topW P A B₂ := by
  simp only [domPairSum, List.map_append, List.sum_append, List.sum_map_add]

private lemma domPairSum_eq_zero {topW : List ℤ} {P : ℤ → ℤ → Bool} {A B : List DomPoint}
    (h : ∀ r ∈ A, ∀ b ∈ B, domPairMatch topW P r b = false) : domPairSum topW P A B = 0 :=
  List.sum_eq_zero fun _ hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact List.sum_eq_zero fun _ hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      simp [h r hr b hb]

private lemma domPairCount_flatMap_disjoint {α : Type*} (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (xs : List α) (f : α → List DomPoint)
    (hdisj : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
      ∀ p ∈ f xs[i], ∀ q ∈ f xs[j], p.subId ≠ q.subId) :
    domPairCount topW P (xs.flatMap f) = (xs.map fun a => domPairCount topW P (f a)).sum := by
  induction xs with
  | nil => simp [domPairCount]
  | cons x xs ih =>
    have hcross : ∀ p ∈ f x, ∀ q ∈ xs.flatMap f, p.subId ≠ q.subId := fun p hp q hq => by
      obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.mp hq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact hdisj 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (by omega) p hp q hqy
    rw [List.flatMap_cons, List.map_cons, List.sum_cons,
      domPairCount_eq_domPairSum topW P (f x ++ xs.flatMap f), domPairSum_append_left,
      domPairSum_append_right, domPairSum_append_right,
      domPairSum_eq_zero (A := f x) (B := xs.flatMap f)
        (fun r hr b hb => by simp [domPairMatch, hcross r hr b hb]),
      domPairSum_eq_zero (A := xs.flatMap f) (B := f x)
        (fun r hr b hb => by simp [domPairMatch, (hcross b hb r hr).symm]),
      ← domPairCount_eq_domPairSum, ← domPairCount_eq_domPairSum,
      ih fun i j hi hj hne => hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (by omega)]
    omega

private lemma subId_groups_rec {σ : Type*} (hasCur : σ → Bool) (curId : σ → ℕ)
    {P : List (ℕ × List DomPoint) → σ → Prop} {gs : List (ℕ × List DomPoint)} {st : σ}
    (hnd : (gs.map Prod.fst).Nodup) (hmem : ∀ g ∈ gs, ∀ p ∈ g.2, p.subId = g.1)
    (hnot : hasCur st = true → curId st ∉ gs.map Prod.fst)
    (hnil : ∀ st, P [] st) (hempty : ∀ id gs st, P gs st → P ((id, []) :: gs) st)
    (hcons : ∀ id p ps gs st, p.subId = id → (∀ q ∈ ps, q.subId = id) →
      (hasCur st && (id == curId st)) = false →
      (∀ st', hasCur st' = true → curId st' = id → P gs st') → P ((id, p :: ps) :: gs) st) :
    P gs st := by
  induction gs generalizing st with
  | nil => exact hnil st
  | cons g gs ih =>
    rcases g with ⟨id, pts⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    have hmem' : ∀ x ∈ gs, ∀ q ∈ x.2, q.subId = x.1 := fun x hx =>
      hmem x (List.mem_cons_of_mem _ hx)
    cases pts with
    | nil =>
      exact hempty id gs st
        (ih (st := st) hnd.2 hmem' fun h hm => hnot h (List.mem_cons_of_mem _ hm))
    | cons p ps =>
      have hreset : (hasCur st && (id == curId st)) = false := by
        cases hhas : hasCur st
        · rfl
        · exact Bool.true_and _ ▸ beq_eq_false_iff_ne.mpr
            fun e : id = curId st => hnot hhas (e ▸ List.mem_cons_self ..)
      exact hcons id p ps gs st
        (hmem _ (List.mem_cons_self ..) p (List.mem_cons_self ..))
        (fun q hq => hmem _ (List.mem_cons_self ..) q (List.mem_cons_of_mem _ hq))
        hreset (fun st' _ hid' => ih (st := st') hnd.2 hmem' fun _ => hid' ▸ hnd.1)

private lemma potFactor_pascal (k d : ℕ) :
    1 + potFactor k (d + 1) + potFactor (k + 1) d = potFactor (k + 1) (d + 1) := by
  have h1 : 1 ≤ Nat.choose (k + d + 2) (d + 2) := Nat.choose_pos (by omega)
  have h2 : 1 ≤ Nat.choose (k + d + 2) (d + 1) := Nat.choose_pos (by omega)
  have hch := Nat.choose_succ_succ (k + d + 2) (d + 1)
  grind [potFactor]

private lemma groupPot_mono_k {m k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) :
    m * potFactor k₁ d ≤ m * potFactor k₂ d :=
  Nat.mul_le_mul_left m (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left 2 (Nat.choose_le_choose (d + 1) (by omega))) 1)

private lemma sum_natAbs_take_succ (ws : List ℤ) (d : ℕ) :
    ((ws.take (d + 1)).map Int.natAbs).sum =
      ((ws.take d).map Int.natAbs).sum + (ws.getD d 0).natAbs := by
  by_cases hd : d < ws.length
  · rw [List.take_succ_eq_append_getElem hd, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hd, Option.getD_some]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-! ### Per-Group Sorting & Median-Split Model -/

private def sortKeyVal (par : DomPassParams) (p : DomPoint) : ℕ :=
  p.isRed.toNat + 2 * evalBits par.bCoord
    (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat)

private lemma sortKeyVal_lt (par : DomPassParams) (p : DomPoint) :
    sortKeyVal par p < 2 ^ (1 + par.bCoord) := by
  have := evalBits_lt par.bCoord
    (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat)
  rw [Nat.add_comm 1 par.bCoord, pow_succ']
  dsimp only [sortKeyVal]
  cases p.isRed <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private def sortGroup (par : DomPassParams) (G : List DomPoint) : List DomPoint :=
  (List.range (2 ^ (1 + par.bCoord))).flatMap fun u =>
    G.filter fun p => decide (sortKeyVal par p = u)

private def passGroup (par : DomPassParams) (pts : List DomPoint) (id : ℕ) : List DomPoint :=
  sortGroup par (pts.filter fun p => p.subId == id)

private lemma sortGroup_perm (par : DomPassParams) (G : List DomPoint) :
    (sortGroup par G).Perm G :=
  List.flatMap_filter_key_perm (sortKeyVal par) List.nodup_range fun p _ =>
    List.mem_range.mpr (sortKeyVal_lt par p)

private lemma passGroup_perm (par : DomPassParams) (pts : List DomPoint) (id : ℕ) :
    (passGroup par pts id).Perm (pts.filter fun p => p.subId == id) := sortGroup_perm par _

private lemma passGroup_subId {par : DomPassParams} {pts : List DomPoint} {id : ℕ} {p : DomPoint}
    (hp : p ∈ passGroup par pts id) : p.subId = id :=
  beq_iff_eq.mp (List.mem_filter.mp ((passGroup_perm par pts id).subset hp)).2

private lemma passGroup_mem {par : DomPassParams} {pts : List DomPoint} {id : ℕ} {p : DomPoint}
    (hp : p ∈ passGroup par pts id) : p ∈ pts :=
  (List.mem_filter.mp ((passGroup_perm par pts id).subset hp)).1

private lemma passGroup_unif {par : DomPassParams} {R A D₀ t : ℕ} {pts : List DomPoint}
    (hinv : BentleyInv par R A D₀ t pts) (id : ℕ) :
    ∀ p ∈ passGroup par pts id, ∀ q ∈ passGroup par pts id, p.coords.length = q.coords.length :=
  fun p hp q hq => hinv.hunif p (passGroup_mem hp) q (passGroup_mem hq)
    ((passGroup_subId hp).trans (passGroup_subId hq).symm)

private def splitGroup (topW : List ℤ) (G : List DomPoint) : List DomPoint :=
  G.zipIdx.flatMap fun q => splitEmit topW ⟨G.length, q.2⟩ (.inr q.1)

private lemma evalBits_domSortKey (par : DomPassParams) (p : DomPoint)
    (hs : p.subId < 2 ^ par.bSub) :
    evalBits (1 + par.bCoord + par.bSub) (domSortKey par p) =
      sortKeyVal par p + 2 ^ (1 + par.bCoord) * p.subId := by
  unfold domSortKey sortKeyVal
  have h2 : 2 ^ (1 + par.bCoord) = 2 * 2 ^ par.bCoord := by
    rw [Nat.add_comm 1 par.bCoord, pow_succ']
  rw [show 1 + par.bCoord + par.bSub = (par.bCoord + par.bSub) + 1 by omega, evalBits_cons,
    evalBits_append par.bSub (length_lowBits _ _), evalBits_lowBits par.bSub _ hs, h2, mul_add]
  cases p.isRed <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> ring

private lemma sortGroup_sorted (par : DomPassParams) (G : List DomPoint)
    (hc0 : ∀ p ∈ G, 0 ≤ p.coords.headD 0 + par.coordShift)
    (hc : ∀ p ∈ G, (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord) :
    let S := sortGroup par G
    ∀ i j (hi : i < S.length) (hj : j < S.length), i < j →
      S[i].coords.headD 0 < S[j].coords.headD 0 ∨
        (S[i].coords.headD 0 = S[j].coords.headD 0 ∧ (S[i].isRed = false ∨ S[j].isRed = true)) := by
  intro S i j hi hj hij
  have hpw : S.Pairwise (fun x y => sortKeyVal par x ≤ sortKeyVal par y) :=
    List.pairwise_flatMap.mpr ⟨fun u _ => List.pairwise_iff_getElem.mpr fun _ _ ha hb _ => by
        have := (List.mem_filter.mp (List.getElem_mem ha)).2
        have := (List.mem_filter.mp (List.getElem_mem hb)).2
        grind,
      List.pairwise_lt_range.imp fun hu x hx y hy => by grind⟩
  have hle := List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hmi := (sortGroup_perm par G).subset (List.getElem_mem hi)
  have hmj := (sortGroup_perm par G).subset (List.getElem_mem hj)
  have := hc0 S[i] hmi
  have := hc0 S[j] hmj
  dsimp only [sortKeyVal] at hle
  rw [evalBits_lowBits par.bCoord _ (hc S[i] hmi),
    evalBits_lowBits par.bCoord _ (hc S[j] hmj)] at hle
  cases hri : S[i].isRed <;> cases hrj : S[j].isRed <;> grind

private lemma splitGroup_of_coords_nil (topW : List ℤ) (G : List DomPoint)
    (h : ∀ p ∈ G, p.coords = []) :
    splitGroup topW G = G.map fun p => ⟨4 * p.subId + 0, p.isRed, p.coords, p.acc⟩ := by
  have hcongr : splitGroup topW G = G.zipIdx.flatMap fun q =>
      [DomPoint.mk (4 * q.1.subId + 0) q.1.isRed q.1.coords q.1.acc] :=
    List.flatMap_congr fun q hq => by
      obtain ⟨_, _, hget⟩ := List.mem_zipIdx hq
      simp [splitEmit, h q.1 (hget ▸ List.getElem_mem _)]
  rw [hcongr]
  conv_rhs => rw [← List.zipIdx_map_fst 0 G, List.map_map, List.map_eq_flatMap]
  rfl

private lemma splitGroup_of_length_le_one (topW : List ℤ) (G : List DomPoint)
    (hlen : G.length ≤ 1) (h : ∀ p ∈ G, p.coords ≠ []) : splitGroup topW G = [] :=
  List.flatMap_eq_nil_iff.mpr fun q hq => by
    obtain ⟨_, _, hget⟩ := List.mem_zipIdx hq
    have := h q.1 (hget ▸ List.getElem_mem _)
    cases hc : q.1.coords <;> grind [splitEmit]

private lemma splitGroup_mem_source (topW : List ℤ) {G : List DomPoint} {p : DomPoint}
    (hp : p ∈ splitGroup topW G) :
    ∃ q ∈ G, 4 * q.subId ≤ p.subId ∧ p.subId < 4 * q.subId + 4 ∧
      ((p.coords = q.coords ∧ p.acc = q.acc) ∨
        (p.coords = q.coords.tail ∧ 0 < q.coords.length ∧
          (p.acc = q.acc ∨ p.acc = q.acc + topW.getD (q.coords.length - 1) 0))) := by
  obtain ⟨⟨q, i⟩, hq, hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨_, _, hget⟩ := List.mem_zipIdx hq
  exact ⟨q, hget ▸ List.getElem_mem _, mem_splitEmit hp'⟩

private def splitChild (topW : List ℤ) (d' : ℕ) (G : List DomPoint) : Fin 4 → List DomPoint
  | ⟨0, _⟩ => (G.take (G.length / 2)).map fun p => ⟨4 * p.subId, p.isRed, p.coords, p.acc⟩
  | ⟨1, _⟩ => (G.drop (G.length / 2)).map fun p => ⟨4 * p.subId + 1, p.isRed, p.coords, p.acc⟩
  | ⟨2, _⟩ =>
    ((G.take (G.length / 2)).filter (!·.isRed)).map
      (fun p => ⟨4 * p.subId + 2, false, p.coords.tail, p.acc⟩) ++
    ((G.drop (G.length / 2)).filter (·.isRed)).map
      (fun p => ⟨4 * p.subId + 2, true, p.coords.tail, p.acc + topW.getD d' 0⟩)
  | ⟨3, _⟩ =>
    ((G.take (G.length / 2)).filter (·.isRed)).map
      (fun p => ⟨4 * p.subId + 3, true, p.coords.tail, p.acc⟩) ++
    ((G.drop (G.length / 2)).filter (!·.isRed)).map
      (fun p => ⟨4 * p.subId + 3, false, p.coords.tail, p.acc⟩)

private lemma perm_flatMap_pair {α β : Type*} (xs : List α) (f g h : α → β) (p : α → Bool) :
    (xs.flatMap fun a => [f a, if p a then g a else h a]).Perm
      (xs.map f ++ (xs.filter p).map g ++ (xs.filter fun a => !p a).map h) := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;>
    · simp only [List.flatMap_cons, List.map_cons, List.filter_cons, hp, Bool.false_eq_true,
        Bool.not_false, Bool.not_true, ↓reduceIte]
      refine (List.Perm.append_left _ ih).trans (List.perm_iff_count.mpr fun x => ?_)
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega

private lemma perm_splitGroup_children (topW : List ℤ) (d' : ℕ) (G : List DomPoint)
    (hlen : 2 ≤ G.length) (hdim : ∀ p ∈ G, p.coords.length = d' + 1) :
    (splitGroup topW G).Perm ((List.finRange 4).flatMap (splitChild topW d' G)) := by
  set mid := G.length / 2
  let L := G.take mid
  let R := G.drop mid
  have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
  have hzip : G.zipIdx = L.zipIdx ++ R.zipIdx mid := by
    conv_lhs => rw [← List.take_append_drop mid G]
    rw [List.zipIdx_append, Nat.zero_add, hLlen]
  have hnot1 : ¬ G.length ≤ 1 := by omega
  have hhalf (xs : List DomPoint) (off : ℕ) (isRight : Bool)
      (hxs : ∀ p ∈ xs, p.coords.length = d' + 1)
      (hoff : ∀ i < xs.length, (off + i < mid) ↔ isRight = false) :
      ((xs.zipIdx off).flatMap fun q => splitEmit topW ⟨G.length, q.2⟩ (.inr q.1)) =
        xs.flatMap fun p =>
          [⟨4 * p.subId + (if isRight then 1 else 0), p.isRed, p.coords, p.acc⟩,
           if p.isRed then ⟨4 * p.subId + (if isRight then 2 else 3), true, p.coords.tail,
             p.acc + (if isRight then topW.getD d' 0 else 0)⟩
           else ⟨4 * p.subId + (if isRight then 3 else 2), false, p.coords.tail, p.acc⟩] := by
    conv_rhs => rw [← List.zipIdx_map_fst off xs, List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    obtain ⟨hle, hlt, hget⟩ := List.mem_zipIdx hq
    have hqd := hxs q.1 (hget ▸ List.getElem_mem _)
    have hcmp : (q.2 < G.length / 2) ↔ isRight = false := by
      simpa only [show off + (q.2 - off) = q.2 by omega] using hoff (q.2 - off) (by omega)
    cases hc : q.1.coords with
    | nil => simp [hc] at hqd
    | cons _ rest =>
      have hrest : rest.length = d' := by grind
      cases isRight <;> cases hr : q.1.isRed <;>
        simp [splitEmit, hc, hnot1, hcmp, hrest, hr]
  have hL := hhalf L 0 false (fun p hp => hdim p (List.mem_of_mem_take hp)) (by simp [hLlen])
  have hR := hhalf R mid true (fun p hp => hdim p (List.mem_of_mem_drop hp)) fun _ _ => by
    simp only [Bool.true_eq_false, iff_false]
    omega
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hL hR
  rw [splitGroup, hzip, List.flatMap_append, hL, hR]
  refine ((perm_flatMap_pair L _ _ _ (·.isRed)).append
    (perm_flatMap_pair R _ _ _ (·.isRed))).trans (List.perm_iff_count.mpr fun x => ?_)
  change _ = (splitChild topW d' G 0 ++ (splitChild topW d' G 1 ++
    (splitChild topW d' G 2 ++ (splitChild topW d' G 3 ++ [])))).count x
  simp only [splitChild, L, R, mid, List.count_append, List.count_nil]
  omega

private lemma splitChild_mem {topW : List ℤ} {d' : ℕ} {G : List DomPoint} (c : Fin 4)
    {p : DomPoint} (hp : p ∈ splitChild topW d' G c) :
    ∃ q ∈ G, p.subId = 4 * q.subId + c.val ∧
      p.coords.length = if c.val < 2 then q.coords.length else q.coords.length - 1 := by
  match c with
  | 0 | 1 =>
    simp only [splitChild, List.mem_map] at hp
    grind [List.mem_of_mem_take, List.mem_of_mem_drop]
  | 2 | 3 =>
    simp only [splitChild, List.mem_append, List.mem_map, List.mem_filter] at hp
    grind [List.mem_of_mem_take, List.mem_of_mem_drop]

private lemma splitChild_mem_subId {topW : List ℤ} {d' id : ℕ} {G : List DomPoint}
    (hid : ∀ p ∈ G, p.subId = id) (c : Fin 4) :
    ∀ p ∈ splitChild topW d' G c, p.subId = 4 * id + c.val := fun p hp => by
  obtain ⟨q, hq, hsub, _⟩ := splitChild_mem c hp
  rw [hsub, hid q hq]

private lemma splitChild_mem_length {topW : List ℤ} {d' : ℕ} {G : List DomPoint}
    (hdim : ∀ p ∈ G, p.coords.length = d' + 1) (c : Fin 4) :
    ∀ p ∈ splitChild topW d' G c, p.coords.length = if c.val < 2 then d' + 1 else d' :=
  fun p hp => by
    obtain ⟨q, hq, _, hlen⟩ := splitChild_mem c hp
    rw [hlen, hdim q hq]
    split_ifs <;> omega

/-! ### Exactness of `splitGroup` on `domPairCount` -/

private lemma domPairCount_map_shift_subId (topW : List ℤ) (P : ℤ → ℤ → Bool) (c : ℕ)
    (xs : List DomPoint) :
    domPairCount topW P (xs.map fun p => ⟨4 * p.subId + c, p.isRed, p.coords, p.acc⟩) =
      domPairCount topW P xs := by
  unfold domPairCount
  simp only [List.map_map, Function.comp_def, domPairMatch]
  exact congrArg List.sum (List.map_congr_left fun r _ =>
    congrArg List.sum (List.map_congr_left fun b _ => by grind))

private lemma domScore_eq_of_length_succ (topW : List ℤ) {d' : ℕ} {csR csB : List ℤ}
    (hR : csR.length = d' + 1) (hB : csB.length = d' + 1) :
    domScore topW csR csB =
      (if csB.headD 0 ≤ csR.headD 0 then topW.getD d' 0 else 0) +
        domScore topW csR.tail csB.tail := by
  rcases csR with _ | ⟨_, _⟩ <;> rcases csB with _ | ⟨_, _⟩ <;> simp_all [domScore]

private lemma domPairCount_cross_eq (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (A B : List DomPoint) (off : ℕ) (δ : ℤ)
    (hmatch : ∀ r ∈ A, r.isRed = true → ∀ b ∈ B, b.isRed = false →
      r.acc + δ + domScore topW r.coords.tail b.coords.tail =
        r.acc + domScore topW r.coords b.coords) :
    domPairCount topW P
      ((A.filter fun p => p.isRed).map
          (fun p => ⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩) ++
        (B.filter fun p => !p.isRed).map
          (fun p => ⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩)) =
      domPairSum topW P A B := by
  let A' := (A.filter fun p => p.isRed).map
    fun p => (⟨4 * p.subId + off, true, p.coords.tail, p.acc + δ⟩ : DomPoint)
  let B' := (B.filter fun p => !p.isRed).map
    fun p => (⟨4 * p.subId + off, false, p.coords.tail, p.acc⟩ : DomPoint)
  rw [show domPairCount topW P (A' ++ B') = domPairSum topW P A' B' by
      rw [domPairCount_eq_domPairSum, domPairSum_append_left, domPairSum_append_right,
        domPairSum_eq_zero (A := A') (B := A') (fun _ _ _ hb => by grind [domPairMatch]),
        domPairSum_eq_zero (A := B') (B := A' ++ B') (fun _ hr _ _ => by grind [domPairMatch]),
        zero_add, add_zero]]
  simp only [domPairSum, A', B', List.map_map, List.sum_map_filter]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  cases hrT : r.isRed
  · exact (List.sum_eq_zero fun _ _ => by grind [domPairMatch]).symm
  · simp only [↓reduceIte, Function.comp_apply]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    cases hbF : b.isRed
    · have := hmatch r hr hrT b hb hbF
      grind [domPairMatch]
    · simp [domPairMatch, hbF]

private lemma domPairCount_splitGroup_internal (topW : List ℤ) (P : ℤ → ℤ → Bool)
    {id d' : ℕ} {G : List DomPoint} (hlen : 2 ≤ G.length)
    (hid : ∀ p ∈ G, p.subId = id) (hdim : ∀ p ∈ G, p.coords.length = d' + 1)
    (hsort : ∀ i j (hi : i < G.length) (hj : j < G.length), i < j →
      G[i].coords.headD 0 < G[j].coords.headD 0 ∨
        (G[i].coords.headD 0 = G[j].coords.headD 0 ∧ (G[i].isRed = false ∨ G[j].isRed = true))) :
    domPairCount topW P (splitGroup topW G) = domPairCount topW P G := by
  set mid := G.length / 2
  let L := G.take mid
  let R := G.drop mid
  have hLlen : L.length = mid := List.length_take_of_le (Nat.div_le_self _ _)
  let C := splitChild topW d' G
  rw [domPairCount_perm topW P (perm_splitGroup_children topW d' G hlen hdim),
    domPairCount_flatMap_disjoint topW P (List.finRange 4) C
      (fun i j hi hj hne p hp q hq => by
        rw [splitChild_mem_subId hid _ p hp, splitChild_mem_subId hid _ q hq]
        simp only [List.getElem_finRange, Fin.val_cast]
        omega)]
  have hG_quad : domPairCount topW P G =
      domPairSum topW P L L + domPairSum topW P R R +
        domPairSum topW P R L + domPairSum topW P L R := by
    conv_lhs => rw [← List.take_append_drop mid G]
    simp only [L, R, domPairCount_eq_domPairSum, domPairSum_append_left, domPairSum_append_right]
    omega
  have hLR_ord : ∀ b ∈ L, ∀ r ∈ R,
      b.coords.headD 0 < r.coords.headD 0 ∨
        (b.coords.headD 0 = r.coords.headD 0 ∧ (b.isRed = false ∨ r.isRed = true)) :=
    fun b hb r hr => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      simpa only [L, R, List.getElem_take, List.getElem_drop] using
        hsort i (mid + j) (by grind) (by grind) (by grind)
  have hC0 : domPairCount topW P (C 0) = domPairSum topW P L L := by
    simpa only [C, splitChild, L, mid, add_zero, domPairCount_eq_domPairSum] using
      domPairCount_map_shift_subId topW P 0 L
  have hC1 : domPairCount topW P (C 1) = domPairSum topW P R R := by
    simpa only [C, splitChild, R, mid, domPairCount_eq_domPairSum] using
      domPairCount_map_shift_subId topW P 1 R
  have hC2 : domPairCount topW P (C 2) = domPairSum topW P R L := by
    dsimp only [C, splitChild]
    rw [domPairCount_perm topW P List.perm_append_comm]
    refine domPairCount_cross_eq topW P R L 2 (topW.getD d' 0) fun r hrR _ b hbL _ => ?_
    rw [domScore_eq_of_length_succ topW (hdim r (List.mem_of_mem_drop hrR))
      (hdim b (List.mem_of_mem_take hbL)), ite_eq_left (by grind)]
    ring
  have hC3 : domPairCount topW P (C 3) = domPairSum topW P L R := by
    simpa only [C, splitChild, L, R, mid, add_zero] using
      domPairCount_cross_eq topW P L R 3 0 fun r hrL hrT b hbR hbF => by
        rw [domScore_eq_of_length_succ topW (hdim r (List.mem_of_mem_take hrL))
          (hdim b (List.mem_of_mem_drop hbR)), ite_eq_right (not_le.mpr (by grind))]
        ring
  change domPairCount topW P (C 0) + (domPairCount topW P (C 1) +
    (domPairCount topW P (C 2) + (domPairCount topW P (C 3) + 0))) = _
  rw [hC0, hC1, hC2, hC3, hG_quad]
  omega

private lemma domPairCount_splitGroup_eq (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (id : ℕ) (G : List DomPoint) (hid : ∀ p ∈ G, p.subId = id)
    (hunif : ∀ p ∈ G, ∀ q ∈ G, p.coords.length = q.coords.length)
    (hsort : (∀ p ∈ G, p.coords ≠ []) →
      ∀ i j (hi : i < G.length) (hj : j < G.length), i < j →
        G[i].coords.headD 0 < G[j].coords.headD 0 ∨
          (G[i].coords.headD 0 = G[j].coords.headD 0 ∧ (G[i].isRed = false ∨ G[j].isRed = true))) :
    domPairCount topW P (splitGroup topW G) = domPairCount topW P G := by
  cases hG : G with
  | nil => simp [splitGroup, domPairCount]
  | cons p₀ rest =>
    rw [← hG]
    have hdim : ∀ p ∈ G, p.coords.length = p₀.coords.length :=
      fun p hp => hunif p hp p₀ (hG ▸ List.mem_cons_self ..)
    cases hd : p₀.coords.length with
    | zero =>
      rw [splitGroup_of_coords_nil topW G fun p hp =>
        List.eq_nil_of_length_eq_zero ((hdim p hp).trans hd), domPairCount_map_shift_subId]
    | succ d' =>
      have hdim' : ∀ p ∈ G, p.coords.length = d' + 1 := fun p hp => (hdim p hp).trans hd
      have hnonnil : ∀ p ∈ G, p.coords ≠ [] := fun p hp h => by grind
      by_cases hlen : G.length ≤ 1
      · rw [splitGroup_of_length_le_one topW G hlen hnonnil]
        rcases G with _ | ⟨p, _ | ⟨q, t⟩⟩
        · rfl
        · cases hr : p.isRed <;> simp [domPairCount, domPairMatch, hr]
        · simp at hlen
      · exact domPairCount_splitGroup_internal topW P (by omega) hid hdim' (hsort hnonnil)

/-! ### Structural Factorization of `bentleyPass` -/

private lemma streamRun_runLen_same (id cnt : ℕ) (xs : List DomPoint)
    (tail : List (Option DomPoint)) (hxs : ∀ p ∈ xs, p.subId = id) :
    runLenStream ⟨true, id, cnt⟩ (xs.map some ++ tail) =
      runLenStream ⟨true, id, cnt + xs.length⟩ tail := by
  induction xs generalizing cnt with
  | nil => simp
  | cons p xs ih =>
    have hp := hxs p (List.mem_cons_self ..)
    rw [List.map_cons, List.cons_append, runLenStream, streamRun]
    have hstep : runLenEmit ⟨true, id, cnt⟩ (some p) = [] ∧
        runLenNext ⟨true, id, cnt⟩ (some p) = ⟨true, id, cnt + 1⟩ := by
      simp [runLenEmit, runLenNext, hp]
    rw [hstep.1, hstep.2, List.nil_append, List.length_cons]
    simpa only [Nat.add_assoc, Nat.add_comm 1 xs.length] using
      ih (cnt + 1) fun q hq => hxs q (List.mem_cons_of_mem _ hq)

private lemma streamRun_runLen_groups (gs : List (ℕ × List DomPoint)) (st : RunLenState)
    (hnd : (gs.map Prod.fst).Nodup) (hmem : ∀ g ∈ gs, ∀ p ∈ g.2, p.subId = g.1)
    (hnot : st.hasCur = true → st.curId ∉ gs.map Prod.fst) :
    runLenStream st ((gs.flatMap Prod.snd).map some ++ [none]) =
      (if st.hasCur then [(st.curId, st.curCnt)] else []) ++
        (gs.filter fun g => !g.2.isEmpty).map fun g => (g.1, g.2.length) := by
  apply subId_groups_rec RunLenState.hasCur RunLenState.curId hnd hmem hnot
  · intro st
    simp [runLenStream, streamRun, runLenEmit]
  · intro _ _ _ ih
    simpa only [List.flatMap_cons, List.nil_append, List.filter_cons,
      List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using ih
  · intro id p ps gs st hp_id hps_id hreset ih
    simp only [List.flatMap_cons, List.map_append, List.append_assoc, List.map_cons,
      List.cons_append, List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
      List.length_cons]
    rw [runLenStream, streamRun]
    have hstep : runLenEmit st (some p) = (if st.hasCur then [(st.curId, st.curCnt)] else []) ∧
        runLenNext st (some p) = ⟨true, id, 1⟩ := by
      simp only [runLenEmit, runLenNext, Option.elim_some, hp_id, hreset]
      simp
    rw [hstep.1, hstep.2, show streamRun _ _ _ _ = runLenStream _ _ from rfl,
      streamRun_runLen_same id 1 ps _ hps_id, Nat.add_comm 1 ps.length]
    simpa only [↓reduceIte, List.singleton_append] using
      congrArg ((if st.hasCur then [(st.curId, st.curCnt)] else []) ++ ·)
        (ih ⟨true, id, ps.length + 1⟩ rfl rfl)

private lemma bentleySorted_eq_flatMap_sortGroup (par : DomPassParams) (pts : List DomPoint)
    (hsub : ∀ p ∈ pts, p.subId < 2 ^ par.bSub) :
    bentleySorted par pts = (List.range (2 ^ par.bSub)).flatMap (passGroup par pts) := by
  rw [bentleySorted, radixSortLSB_eq, List.map_flatMap,
    show 2 ^ (1 + par.bCoord + par.bSub) = 2 ^ par.bSub * 2 ^ (1 + par.bCoord) by
      rw [← pow_add, Nat.add_comm],
    ← List.flatMap_range_mul, List.flatMap_assoc]
  refine List.flatMap_congr fun id _ => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun u hu => ?_
  have hu_lt := List.mem_range.mp hu
  rw [List.filter_map, List.map_map, List.filter_filter]
  simpa only [Function.comp_def, List.map_id'] using List.filter_congr (l := pts) fun p hp => by
    rw [evalBits_domSortKey par p (hsub p hp)]
    have hkey_lt := sortKeyVal_lt par p
    rw [Bool.eq_iff_iff, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h
      have hid : p.subId = id := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with _ | _ <;> nlinarith
      exact ⟨by nlinarith, hid⟩
    · rintro ⟨rfl, rfl⟩
      ring

private lemma streamRun_split_map_inr (topW : List ℤ) (len pos : ℕ)
    (ys : List DomPoint) (rest : List (Sum ℕ DomPoint)) :
    splitStream topW ⟨len, pos⟩ (ys.map Sum.inr ++ rest) =
      ((ys.zipIdx pos).flatMap fun q => splitEmit topW ⟨len, q.2⟩ (.inr q.1)) ++
        splitStream topW ⟨len, pos + ys.length⟩ rest := by
  induction ys generalizing pos with
  | nil => simp
  | cons p ys ih =>
    rw [List.map_cons, List.cons_append, splitStream, streamRun]
    change splitEmit topW ⟨len, pos⟩ (.inr p) ++
      splitStream topW ⟨len, pos + 1⟩ (ys.map Sum.inr ++ rest) = _
    rw [ih (pos + 1), List.zipIdx_cons, List.flatMap_cons, List.append_assoc, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1 ys.length]

private lemma runSplitStream_groups (topW : List ℤ) (grp : ℕ → List DomPoint) (xs : List ℕ)
    (st : SplitState) :
    splitStream topW st (xs.flatMap fun id =>
        if (grp id).isEmpty then [] else Sum.inl (grp id).length :: (grp id).map Sum.inr) =
      xs.flatMap fun id => splitGroup topW (grp id) := by
  induction xs generalizing st with
  | nil => rfl
  | cons id xs ih =>
    simp only [List.flatMap_cons]
    cases hemp : (grp id).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
      rw [splitStream, streamRun]
      change [] ++ splitStream topW ⟨(grp id).length, 0⟩ ((grp id).map Sum.inr ++ _) = _
      rw [List.nil_append, streamRun_split_map_inr, ih]
      rfl
    · simp only [↓reduceIte, List.nil_append, List.isEmpty_iff.mp hemp, splitGroup, List.zipIdx_nil,
        List.flatMap_nil]
      exact ih st

private lemma bentleyPass_eq_flatMap_splitGroup (par : DomPassParams) (pts : List DomPoint)
    (hsub : ∀ p ∈ pts, p.subId < 2 ^ par.bSub) :
    bentleyPass par pts =
      (List.range (2 ^ par.bSub)).flatMap fun id =>
        splitGroup par.topWeights (passGroup par pts id) := by
  dsimp only [bentleyPass]
  let grp := passGroup par pts
  have hrls : computeRunLengths ((List.range (2 ^ par.bSub)).flatMap grp) =
      ((List.range (2 ^ par.bSub)).filter fun id => !(grp id).isEmpty).map
        fun id => (id, (grp id).length) := by
    rw [computeRunLengths, ← List.flatMap_map (f := fun id => (id, grp id)) (g := Prod.snd),
      show streamRun _ _ _ _ = runLenStream _ _ from rfl,
      streamRun_runLen_groups _ ⟨false, 0, 0⟩
        (by simpa only [List.map_map, Function.comp_def, List.map_id'] using List.nodup_range)
        (fun g hg p hp => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
          exact passGroup_subId hp)
        (by simp)]
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.filter_map, List.map_map]
    rfl
  rw [bentleySorted_eq_flatMap_sortGroup par pts hsub, hrls]
  refine (congrArg (runSplitStream par.topWeights) ?_).trans
    (runSplitStream_groups par.topWeights grp (List.range (2 ^ par.bSub)) ⟨0, 0⟩)
  rw [radixSortLSB_interleaved_even_odd (1 + par.bSub) _ _
        (fun x => evalBits par.bSub x.1.tail) (fun x => Sum.elim (fun _ => 0) DomPoint.subId x.2)
        (fun x hx => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          rw [Nat.add_comm 1 par.bSub, evalBits_cons]
          simp)
        (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          obtain ⟨id', hid', hpg⟩ := List.mem_flatMap.mp hp
          rw [Nat.add_comm 1 par.bSub, evalBits_cons,
            evalBits_lowBits par.bSub _ (passGroup_subId hpg ▸ List.mem_range.mp hid')]
          rfl),
      Nat.add_sub_cancel_left, List.map_flatMap]
  refine List.flatMap_congr fun id hid => ?_
  rw [List.map_append]
  refine (congrArg₂ (· ++ ·) (x' := if (grp id).isEmpty then [] else [Sum.inl (grp id).length])
    (y' := (grp id).map Sum.inr) ?_ ?_).trans ?_
  · rw [List.map_map, List.filter_map, List.map_map,
      List.filter_congr (q := fun k => k == id) fun k hk => by
        simp only [Function.comp_apply, List.tail_cons,
          evalBits_lowBits par.bSub k (List.mem_range.mp (List.mem_filter.mp hk).1)],
      List.filter_comm,
      list_range_filter_unique (List.mem_range.mp hid) (· == id) (by simp)
        fun _ _ hne => beq_eq_false_iff_ne.mpr hne]
    cases hemp : (grp id).isEmpty <;> simp [hemp]
  · rw [List.filter_map, List.map_map, List.filter_flatMap,
      List.flatMap_eq_if_mem_of_eq_nil List.nodup_range _ id fun k _ hne =>
        List.filter_eq_nil_iff.mpr fun p hp => by simp [passGroup_subId hp, hne],
      ite_eq_left hid, List.filter_eq_self.mpr fun p hp => by simp [passGroup_subId hp]]
    rfl
  · cases hemp : (grp id).isEmpty
    · rfl
    · simp [List.isEmpty_iff.mp hemp]

/-! ### Invariant & Potential Preservation Across One Pass -/

private lemma filter_splitChild_subId {SG : List DomPoint} {C : Fin 4 → List DomPoint} {id : ℕ}
    (hperm : SG.Perm ((List.finRange 4).flatMap C))
    (hsub : ∀ c : Fin 4, ∀ p ∈ C c, p.subId = 4 * id + c.val) (c : Fin 4) :
    (SG.filter fun p => p.subId == 4 * id + c.val).Perm (C c) := by
  have hf := hperm.filter (fun p => p.subId == 4 * id + c.val)
  rw [List.filter_flatMap,
    List.flatMap_eq_if_mem_of_eq_nil (List.nodup_finRange 4) _ c fun k _ hne =>
      List.filter_eq_nil_iff.mpr fun p hp => by
        have := hsub k p hp
        have := Fin.val_ne_of_ne hne
        grind,
    ite_eq_left (List.mem_finRange c),
    List.filter_eq_self.mpr fun p hp => beq_iff_eq.mpr (hsub c p hp)] at hf
  exact hf

private lemma groupPot_of_perm {Gc Cc : List DomPoint} {dc : ℕ} (hp : Gc.Perm Cc)
    (hd : ∀ p ∈ Cc, p.coords.length = dc) :
    groupPot Gc = Cc.length * potFactor (Nat.clog 2 Cc.length) dc := by
  unfold groupPot
  rw [hp.length_eq]
  cases hGc : Gc with
  | nil =>
    have h0 : Cc.length = 0 := hp.length_eq.symm.trans (by simp [hGc])
    simp [h0]
  | cons q _ => simp only [List.headD_cons, hd q (hp.subset (hGc ▸ List.mem_cons_self ..))]

private lemma groupPot_perm {l₁ l₂ : List DomPoint} (hp : l₁.Perm l₂)
    (hunif : ∀ p ∈ l₂, ∀ q ∈ l₂, p.coords.length = q.coords.length) :
    groupPot l₁ = groupPot l₂ := by
  cases hl₂ : l₂ with
  | nil => rw [(hp.trans (hl₂ ▸ .refl _)).eq_nil]
  | cons q _ =>
    rw [groupPot_of_perm hp fun p h => hunif p h q (hl₂ ▸ List.mem_cons_self ..)]
    simp [groupPot, hl₂]

private lemma splitGroup_internal_child_pot (topW : List ℤ) {R t id d' : ℕ} {G : List DomPoint}
    (hlen : 2 ≤ G.length) (hG_id : ∀ p ∈ G, p.subId = id)
    (hG_d : ∀ p ∈ G, p.coords.length = d' + 1) (hbud : Nat.clog 2 G.length + (d' + 1) ≤ R - t) :
    let SG := splitGroup topW G
    (∀ c < 4, let Gc := SG.filter fun p => p.subId == 4 * id + c
      (∀ p ∈ Gc, ∀ q ∈ Gc, p.coords.length = q.coords.length) ∧
      (∀ p ∈ Gc, p.coords.length = 0 ∨ Nat.clog 2 Gc.length + p.coords.length ≤ R - (t + 1))) ∧
    ((List.range 4).map fun c => groupPot (SG.filter fun p => p.subId == 4 * id + c)).sum ≤
      groupPot G := by
  intro SG
  set C := splitChild topW d' G
  have hP (c : Fin 4) := filter_splitChild_subId
    (perm_splitGroup_children topW d' G hlen hG_d) (splitChild_mem_subId hG_id) c
  have hC_d (c : Fin 4) := splitChild_mem_length (topW := topW) hG_d c
  set k := Nat.clog 2 G.length
  have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
  have hC0_len : (C 0).length = G.length / 2 := by simp [C, splitChild, Nat.div_le_self]
  have hC1_len : (C 1).length = G.length - G.length / 2 := by simp [C, splitChild]
  have hC23_len : (C 2).length + (C 3).length = G.length := by
    have hL := List.length_eq_length_filter_add (l := G.take (G.length / 2)) (·.isRed)
    have hR := List.length_eq_length_filter_add (l := G.drop (G.length / 2)) (·.isRed)
    simp only [C, splitChild, List.length_append, List.length_map, List.length_take,
      List.length_drop, Nat.min_eq_left (Nat.div_le_self _ _)] at hL hR ⊢
    omega
  have hclog (c : Fin 4) : Nat.clog 2 (C c).length + (if c.val < 2 then 1 else 0) ≤ k := by
    match c with
    | 0 | 1 => exact Nat.clog_add_one_le_of_le_div (by decide) (by omega) (by omega)
    | 2 | 3 => exact Nat.clog_mono_right 2 (by omega)
  refine ⟨fun c hc4 => ?_, ?_⟩
  · have hcl := hclog ⟨c, hc4⟩
    dsimp only [C] at hcl
    exact ⟨fun p hp q hq =>
        (hC_d ⟨c, hc4⟩ p ((hP ⟨c, hc4⟩).subset hp)).trans
          (hC_d ⟨c, hc4⟩ q ((hP ⟨c, hc4⟩).subset hq)).symm,
      fun p hp => Or.inr (by
        rw [(hP ⟨c, hc4⟩).length_eq, hC_d ⟨c, hc4⟩ p ((hP ⟨c, hc4⟩).subset hp)]
        split_ifs at hcl ⊢ <;> omega)⟩
  · let gp (c : ℕ) := groupPot (SG.filter fun p => p.subId == 4 * id + c)
    have hC_pot (c : Fin 4) :
        gp c.val ≤ (C c).length * potFactor (if c.val < 2 then k - 1 else k)
          (if c.val < 2 then d' + 1 else d') := by
      rw [show gp c.val = _ from groupPot_of_perm (hP c) (hC_d c)]
      have hcl := hclog c
      dsimp only [C] at hcl
      exact groupPot_mono_k (by split_ifs at hcl ⊢ <;> omega)
    have hpas := potFactor_pascal (k - 1) d'
    rw [Nat.sub_add_cancel hk1] at hpas
    have h01 : (C 0).length + (C 1).length = G.length := by omega
    have h0 : gp 0 ≤ (C 0).length * potFactor (k - 1) (d' + 1) := hC_pot 0
    have h1 : gp 1 ≤ (C 1).length * potFactor (k - 1) (d' + 1) := hC_pot 1
    have h2 : gp 2 ≤ (C 2).length * potFactor k d' := hC_pot 2
    have h3 : gp 3 ≤ (C 3).length * potFactor k d' := hC_pot 3
    change ((List.range 4).map gp).sum ≤ groupPot G
    rw [show List.range 4 = [0, 1, 2, 3] from rfl, groupPot_of_perm (.refl G) hG_d]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    nlinarith

private lemma splitGroup_child_pot (topW : List ℤ) (R t id : ℕ) (G : List DomPoint)
    (hG_id : ∀ p ∈ G, p.subId = id)
    (hG_unif : ∀ p ∈ G, ∀ q ∈ G, p.coords.length = q.coords.length)
    (hG_bud : ∀ p ∈ G, p.coords.length = 0 ∨ Nat.clog 2 G.length + p.coords.length ≤ R - t) :
    let SG := splitGroup topW G
    (∀ c < 4, let Gc := SG.filter fun p => p.subId == 4 * id + c
      (∀ p ∈ Gc, ∀ q ∈ Gc, p.coords.length = q.coords.length) ∧
      (∀ p ∈ Gc, p.coords.length = 0 ∨ Nat.clog 2 Gc.length + p.coords.length ≤ R - (t + 1))) ∧
    ((List.range 4).map fun c => groupPot (SG.filter fun p => p.subId == 4 * id + c)).sum ≤
      groupPot G := by
  set SG := splitGroup topW G
  cases hG_nil : G with
  | nil => simp [SG, hG_nil, splitGroup, groupPot, List.range_succ]
  | cons p₀ restG =>
    have hp₀_G : p₀ ∈ G := hG_nil ▸ List.mem_cons_self ..
    have hdim_all (p : DomPoint) (hp : p ∈ G) : p.coords.length = p₀.coords.length :=
      hG_unif p hp p₀ hp₀_G
    cases hd0 : p₀.coords.length with
    | zero =>
      have hSG_eq : SG = G.map fun p => ⟨4 * p.subId + 0, p.isRed, p.coords, p.acc⟩ :=
        splitGroup_of_coords_nil topW G fun p hp =>
          List.eq_nil_of_length_eq_zero ((hdim_all p hp).trans hd0)
      have hSG_nil : ∀ p ∈ SG, p.coords = [] := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hSG_eq ▸ hp)
        exact List.eq_nil_of_length_eq_zero ((hdim_all q hq).trans hd0)
      have hfilt (c : ℕ) :
          SG.filter (fun p => p.subId == 4 * id + c) = if c = 0 then SG else [] := by
        have hSG_id : ∀ p ∈ SG, p.subId = 4 * id := fun p hp => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hSG_eq ▸ hp)
          simp [hG_id q hq]
        split_ifs with hc
        · exact List.filter_eq_self.mpr fun p hp => by simp [hSG_id p hp, hc]
        · exact List.filter_eq_nil_iff.mpr fun p hp => by simp [hSG_id p hp, hc]
      refine ⟨fun c _ => ?_, ?_⟩
      · rw [hfilt c]
        split_ifs <;> grind
      · rw [List.map_congr_left fun c _ => congrArg groupPot (hfilt c)]
        simp [groupPot, hSG_eq, hG_nil, hd0, List.range_succ]
    | succ d' =>
      have hG_d (p : DomPoint) (hp : p ∈ G) : p.coords.length = d' + 1 := (hdim_all p hp).trans hd0
      have hbud_nz : Nat.clog 2 G.length + (d' + 1) ≤ R - t :=
        (hd0 ▸ hG_bud p₀ hp₀_G).resolve_left (Nat.succ_ne_zero d')
      by_cases hlen1 : G.length ≤ 1
      · have hSG : SG = [] := splitGroup_of_length_le_one topW G hlen1 fun p hp h => by grind
        simp [hSG, groupPot, List.range_succ]
      · exact hG_nil ▸ splitGroup_internal_child_pot topW (by omega) hG_id hG_d hbud_nz

private lemma bentleyPass_eq_flatMap_range (par : DomPassParams) {M : ℕ}
    (hM : M ≤ 2 ^ par.bSub) {pts : List DomPoint} (hsub : ∀ p ∈ pts, p.subId < M) :
    bentleyPass par pts =
      (List.range M).flatMap fun id => splitGroup par.topWeights (passGroup par pts id) := by
  rw [bentleyPass_eq_flatMap_splitGroup par pts (fun p hp => (hsub p hp).trans_le hM),
    show 2 ^ par.bSub = M + (2 ^ par.bSub - M) by omega, List.range_add, List.flatMap_append,
    (List.flatMap_eq_nil_iff (l := (List.range (2 ^ par.bSub - M)).map (M + ·))).mpr
      fun id hid => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hid
        have hf : (pts.filter fun p => p.subId == M + k) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by
            have := hsub p hp
            grind
        rw [passGroup, hf,
          show sortGroup par [] = [] from List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]
        rfl,
    List.append_nil]

private lemma splitGroup_passGroup_subId {par : DomPassParams} {pts : List DomPoint} {id : ℕ}
    {p : DomPoint} (hp : p ∈ splitGroup par.topWeights (passGroup par pts id)) :
    4 * id ≤ p.subId ∧ p.subId < 4 * id + 4 := by
  obtain ⟨q, hq, hlo, hhi, _⟩ := splitGroup_mem_source par.topWeights hp
  rw [passGroup_subId hq] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma filter_bentleyPass_subId {par : DomPassParams} {M : ℕ} (hM : M ≤ 2 ^ par.bSub)
    {pts : List DomPoint} (hsub : ∀ p ∈ pts, p.subId < M) {id c : ℕ} (hid : id < M) (hc : c < 4) :
    ((bentleyPass par pts).filter fun p => p.subId == 4 * id + c) =
      (splitGroup par.topWeights (passGroup par pts id)).filter fun p =>
        p.subId == 4 * id + c := by
  rw [bentleyPass_eq_flatMap_range par hM hsub, List.filter_flatMap,
    List.flatMap_eq_if_mem_of_eq_nil List.nodup_range _ id fun k _ hne =>
      List.filter_eq_nil_iff.mpr fun p hp => by
        have := splitGroup_passGroup_subId hp
        grind,
    ite_eq_left (List.mem_range.mpr hid)]

private lemma domPairCount_bentleyPass_eq (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ t : ℕ)
    (hbSub : 4 ^ t ≤ 2 ^ par.bSub) (pts : List DomPoint) (hinv : BentleyInv par R A D₀ t pts) :
    domPairCount par.topWeights P (bentleyPass par pts) = domPairCount par.topWeights P pts := by
  have hpts_perm : pts.Perm ((List.range (4 ^ t)).flatMap (passGroup par pts)) := by
    have hkey := List.flatMap_filter_key_perm DomPoint.subId (keys := List.range (4 ^ t))
      List.nodup_range fun p hp => List.mem_range.mpr (hinv.hsub p hp)
    have hcongr : ((List.range (4 ^ t)).flatMap fun id => pts.filter fun p => p.subId == id) =
        (List.range (4 ^ t)).flatMap fun id => pts.filter fun p => decide (p.subId = id) :=
      List.flatMap_congr fun _ _ => List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr (by simp)
    exact ((List.Perm.flatMap_left _ fun id _ => passGroup_perm par pts id).trans
      (hcongr ▸ hkey)).symm
  rw [bentleyPass_eq_flatMap_range par hbSub hinv.hsub,
    domPairCount_perm par.topWeights P hpts_perm,
    domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t)) _
      (fun i j hi hj hne p hp q hq => by
        have hi' := splitGroup_passGroup_subId hp
        have hj' := splitGroup_passGroup_subId hq
        simp only [List.getElem_range] at hi' hj'
        omega),
    domPairCount_flatMap_disjoint par.topWeights P (List.range (4 ^ t)) (passGroup par pts)
      (fun i j hi hj hne p hp q hq => by
        rw [passGroup_subId hp, passGroup_subId hq]
        simpa only [List.getElem_range] using hne)]
  refine congrArg List.sum (List.map_congr_left fun id _ =>
    domPairCount_splitGroup_eq par.topWeights P id (passGroup par pts id) (fun _ => passGroup_subId)
      (passGroup_unif hinv id) fun hnonnil => ?_)
  have hhd (p : DomPoint) (hp : p ∈ pts.filter fun p => p.subId == id) :
      0 ≤ p.coords.headD 0 + par.coordShift ∧
        (p.coords.headD 0 + par.coordShift).toNat < 2 ^ par.bCoord := by
    cases hpc : p.coords with
    | nil => exact absurd hpc (hnonnil p ((passGroup_perm par pts id).symm.subset hp))
    | cons a _ => exact hinv.hcoord p (List.mem_filter.mp hp).1 a (hpc ▸ List.mem_cons_self ..)
  exact sortGroup_sorted par _ (fun p hp => (hhd p hp).1) (fun p hp => (hhd p hp).2)

private lemma bentleyPass_mem_bounds {par : DomPassParams} {R A D₀ t : ℕ}
    (hbSub : 4 ^ t ≤ 2 ^ par.bSub) {pts : List DomPoint} (hinv : BentleyInv par R A D₀ t pts)
    {p : DomPoint} (hp : p ∈ bentleyPass par pts) :
    p.subId < 4 ^ (t + 1) ∧ p.coords.length ≤ D₀ ∧
    (∀ a ∈ p.coords, 0 ≤ a + par.coordShift ∧ (a + par.coordShift).toNat < 2 ^ par.bCoord) ∧
    p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A := by
  obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp
    (bentleyPass_eq_flatMap_range par hbSub hinv.hsub ▸ hp)
  obtain ⟨q, hq, _, hhi, hcase⟩ := splitGroup_mem_source par.topWeights hpsg
  have hq_pts := passGroup_mem hq
  have hsub' : p.subId < 4 ^ (t + 1) := by
    have := List.mem_range.mp hid
    rw [passGroup_subId hq] at hhi
    rw [pow_succ]
    omega
  rcases hcase with ⟨hcs, hacc⟩ | ⟨hcs, hpos, hacc⟩
  · exact ⟨hsub', hcs ▸ hinv.hlen q hq_pts, fun a ha => hinv.hcoord q hq_pts a (hcs ▸ ha),
      hcs ▸ hacc ▸ hinv.hacc q hq_pts⟩
  · have haccq := hinv.hacc q hq_pts
    rw [show q.coords.length = (q.coords.length - 1) + 1 by omega, sum_natAbs_take_succ] at haccq
    have := Int.natAbs_add_le q.acc (par.topWeights.getD (q.coords.length - 1) 0)
    have := hinv.hlen q hq_pts
    rw [hcs, List.length_tail]
    exact ⟨hsub', by omega, fun a ha => hinv.hcoord q hq_pts a (List.mem_of_mem_tail (hcs ▸ ha)),
      by rcases hacc with h | h <;> rw [h] <;> omega⟩

private lemma bentleyPass_step_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ t : ℕ)
    (hbSub : 4 ^ t ≤ 2 ^ par.bSub)
    (pts : List DomPoint) (hinv : BentleyInv par R A D₀ t pts) :
    domPairCount par.topWeights P (bentleyPass par pts) = domPairCount par.topWeights P pts ∧
      BentleyInv par R A D₀ (t + 1) (bentleyPass par pts) ∧
      totalPot (4 ^ (t + 1)) (bentleyPass par pts) ≤ totalPot (4 ^ t) pts := by
  have hgp (id : ℕ) (hid : id < 4 ^ t) :=
    splitGroup_child_pot par.topWeights R t id (passGroup par pts id) (fun _ => passGroup_subId)
      (passGroup_unif hinv id) fun p hp => (passGroup_perm par pts id).length_eq ▸
        hinv.hbud id hid p ((passGroup_perm par pts id).subset hp)
  have hsrc (p : DomPoint) (hp : p ∈ bentleyPass par pts) := bentleyPass_mem_bounds hbSub hinv hp
  refine ⟨domPairCount_bentleyPass_eq par P R A D₀ t hbSub pts hinv,
      ⟨fun p hp => (hsrc p hp).1, fun p hp => (hsrc p hp).2.1,
       fun p hp => (hsrc p hp).2.2.1, fun p hp => (hsrc p hp).2.2.2,
       fun p hp q hq heq => ?_, fun id' hid' p hp => ?_⟩, ?_⟩
  · obtain ⟨id, hid, hpsg⟩ := List.mem_flatMap.mp
      (bentleyPass_eq_flatMap_range par hbSub hinv.hsub ▸ hp)
    have hpid := splitGroup_passGroup_subId hpsg
    have hfilt := filter_bentleyPass_subId hbSub hinv.hsub (List.mem_range.mp hid)
      (c := p.subId - 4 * id) (by omega)
    exact ((hgp id (List.mem_range.mp hid)).1 (p.subId - 4 * id) (by omega)).1
      p (hfilt ▸ List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr (by omega)⟩)
      q (hfilt ▸ List.mem_filter.mpr ⟨hq, beq_iff_eq.mpr (by omega)⟩)
  · have hdiv_lt : id' / 4 < 4 ^ t := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])
    have hdecomp : 4 * (id' / 4) + id' % 4 = id' := Nat.div_add_mod id' 4
    have hfilt := hdecomp ▸ filter_bentleyPass_subId hbSub hinv.hsub hdiv_lt
      (Nat.mod_lt _ (by decide))
    simpa only [hdecomp, ← hfilt] using
      ((hgp (id' / 4) hdiv_lt).1 (id' % 4) (Nat.mod_lt _ (by decide))).2 p
        (by rwa [hdecomp, ← hfilt])
  · unfold totalPot
    rw [pow_succ, ← List.flatMap_range_mul, List.map_flatMap, List.flatMap, List.sum_flatten,
      List.map_map]
    refine List.sum_le_sum fun id hid => ?_
    have hid_lt := List.mem_range.mp hid
    dsimp only [Function.comp_apply]
    rw [groupPot_perm (passGroup_perm par pts id).symm (passGroup_unif hinv id), List.map_map,
      List.map_congr_left (g := fun c => groupPot ((splitGroup par.topWeights
        (passGroup par pts id)).filter fun p => p.subId == 4 * id + c)) fun c hc => by
          dsimp only [Function.comp_apply]
          rw [Nat.mul_comm id 4, filter_bentleyPass_subId hbSub hinv.hsub hid_lt
            (List.mem_range.mp hc)]]
    exact (hgp id hid_lt).2

/-- Multi-round Bentley dominance invariant across all `t ≤ R` iterations. -/
lemma bentleyPass_iterate_spec (par : DomPassParams) (P : ℤ → ℤ → Bool) (R A D₀ : ℕ)
    (hbSub : 4 ^ (R - 1) ≤ 2 ^ par.bSub)
    (pts : List DomPoint) (hinv0 : BentleyInv par R A D₀ 0 pts) :
    ∀ t ≤ R,
      domPairCount par.topWeights P ((bentleyPass par)^[t] pts) =
        domPairCount par.topWeights P pts ∧
      BentleyInv par R A D₀ t ((bentleyPass par)^[t] pts) ∧
      totalPot (4 ^ t) ((bentleyPass par)^[t] pts) ≤ totalPot 1 pts := by
  intro t ht
  induction t with
  | zero => exact ⟨rfl, hinv0, le_rfl⟩
  | succ t ih =>
    obtain ⟨hc, hi, hp⟩ := ih (by omega)
    have h4t : 4 ^ t ≤ 2 ^ par.bSub :=
      (Nat.pow_le_pow_right (by omega) (by omega : t ≤ R - 1)).trans hbSub
    obtain ⟨hc', hi', hp'⟩ := bentleyPass_step_spec par P R A D₀ t h4t _ hi
    rw [Function.iterate_succ_apply']
    exact ⟨hc'.trans hc, hi', hp'.trans hp⟩

/-! ### Exact Leaf Tally Correctness -/

private def redBeforeBlueCount : List DomPoint → ℕ
  | [] => 0
  | p :: xs =>
      (if p.isRed then (xs.filter fun q => !q.isRed).length else 0) + redBeforeBlueCount xs

private lemma foldl_leafTallyStep_same (id seen tot : ℕ) (xs : List DomPoint)
    (hxs : ∀ p ∈ xs, p.subId = id) :
    xs.foldl leafTallyStep ⟨true, id, seen, tot⟩ =
      ⟨true, id, seen + (xs.filter fun p => p.isRed).length,
        tot + seen * (xs.filter fun p => !p.isRed).length + redBeforeBlueCount xs⟩ := by
  induction xs generalizing seen tot with
  | nil => simp [redBeforeBlueCount]
  | cons p xs ih =>
    have hp := hxs p (List.mem_cons_self ..)
    have hxs' : ∀ q ∈ xs, q.subId = id := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, leafTallyStep, hp, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.filter_cons, redBeforeBlueCount]
    cases p.isRed
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons, zero_add]
      rw [ih seen (tot + seen) hxs']
      congr 1
      ring
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
      rw [ih (seen + 1) tot hxs']
      congr 1 <;> ring

private lemma foldl_leafTallyStep_groups (gs : List (ℕ × List DomPoint)) (st : LeafTallyState)
    (hnd : (gs.map Prod.fst).Nodup) (hmem : ∀ g ∈ gs, ∀ p ∈ g.2, p.subId = g.1)
    (hnot : st.hasCur = true → st.curId ∉ gs.map Prod.fst) :
    ((gs.flatMap Prod.snd).foldl leafTallyStep st).total =
      st.total + (gs.map fun g => redBeforeBlueCount g.2).sum := by
  apply subId_groups_rec LeafTallyState.hasCur LeafTallyState.curId hnd hmem hnot
  · intro st
    simp
  · intro _ _ _ ih
    simpa only [List.flatMap_cons, List.nil_append, List.map_cons, List.sum_cons,
      redBeforeBlueCount, zero_add] using ih
  · intro id p ps gs st hp_id hps_id hreset ih
    simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons,
      List.foldl_cons, leafTallyStep, redBeforeBlueCount, hp_id, hreset, Bool.false_eq_true,
      ↓reduceIte]
    cases p.isRed <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
      rw [foldl_leafTallyStep_same id _ st.total ps hps_id, ih _ rfl rfl]
      dsimp only
      omega

private lemma redBeforeBlueCount_eq_domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool) (id : ℕ)
    (G : List DomPoint) (hid : ∀ p ∈ G, p.subId = id) (hleaf : ∀ p ∈ G, p.coords = [])
    (hiff : ∀ i j (hi : i < G.length) (hj : j < G.length),
      G[i].isRed = true → G[j].isRed = false → (i < j ↔ P G[i].acc G[j].acc = true)) :
    redBeforeBlueCount G = domPairCount topW P G := by
  induction G with
  | nil => rfl
  | cons p xs ih =>
    have hp_id := hid p (List.mem_cons_self ..)
    have hp_leaf := hleaf p (List.mem_cons_self ..)
    have hxs_id : ∀ q ∈ xs, q.subId = id := fun q hq => hid q (List.mem_cons_of_mem _ hq)
    have hxs_leaf : ∀ q ∈ xs, q.coords = [] := fun q hq => hleaf q (List.mem_cons_of_mem _ hq)
    have hih := ih hxs_id hxs_leaf fun i j hi hj hri hbj => by
      simpa only [Nat.succ_lt_succ_iff, List.getElem_cons_succ] using
        hiff (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hri hbj
    have hsplit : domPairCount topW P (p :: xs) =
        domPairSum topW P [p] [p] + domPairSum topW P [p] xs +
          domPairSum topW P xs [p] + domPairCount topW P xs := by
      rw [show p :: xs = [p] ++ xs from rfl]
      simp only [domPairCount_eq_domPairSum, domPairSum_append_left, domPairSum_append_right]
      omega
    have hpp : domPairSum topW P [p] [p] = 0 :=
      domPairSum_eq_zero fun _ _ _ _ => by grind [domPairMatch]
    have hxs_p : domPairSum topW P xs [p] = 0 :=
      domPairSum_eq_zero fun r hr b hb => by
        rw [List.mem_singleton.mp hb]
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        cases hrr : xs[i].isRed <;> cases hpr : p.isRed <;> simp [domPairMatch, hrr, hpr]
        have hPf : P xs[i].acc p.acc = false := Bool.eq_false_iff.mpr fun ht =>
          Nat.not_lt_zero _
            ((hiff (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.succ_pos _) hrr hpr).mpr ht)
        simp [hxs_leaf xs[i] (List.getElem_mem hi), hp_leaf, domScore, hPf]
    have hp_xs : domPairSum topW P [p] xs =
        if p.isRed then (xs.filter fun q => !q.isRed).length else 0 := by
      cases hpr : p.isRed
      · simpa only [Bool.false_eq_true, ↓reduceIte] using
          domPairSum_eq_zero (topW := topW) (P := P) (A := [p]) (B := xs) fun _ _ _ _ => by
            grind [domPairMatch]
      · simp only [↓reduceIte, domPairSum, List.map_singleton, List.sum_singleton,
          List.length_filter_eq_sum]
        refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        cases hbr : xs[j].isRed
        · have hP := (hiff 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) hpr hbr).mp
            (Nat.succ_pos _)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hP
          simp [domPairMatch, hp_id, hxs_id _ hb, hp_leaf, hxs_leaf _ hb, domScore, hpr, hbr, hP]
        · simp [domPairMatch, hbr]
    rw [redBeforeBlueCount, hsplit, hpp, hxs_p, hp_xs, hih]
    omega

/-- `countLeafSorted` on a grouped leaf stream equals `domPairCount`. -/
lemma countLeafSorted_flatMap_range_eq_domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool)
    (N : ℕ) (grp : ℕ → List DomPoint)
    (hsub : ∀ id < N, ∀ p ∈ grp id, p.subId = id)
    (hleaf : ∀ id < N, ∀ p ∈ grp id, p.coords = [])
    (hord : ∀ id < N, ∀ (i j : ℕ) (hi : i < (grp id).length) (hj : j < (grp id).length),
      (grp id)[i].isRed = true → (grp id)[j].isRed = false →
        (i < j ↔ P (grp id)[i].acc (grp id)[j].acc = true)) :
    countLeafSorted ((List.range N).flatMap grp) =
      domPairCount topW P ((List.range N).flatMap grp) := by
  let groups : List (ℕ × List DomPoint) := (List.range N).map fun id => (id, grp id)
  have hcnt := foldl_leafTallyStep_groups groups ⟨false, 0, 0, 0⟩
    (by simpa only [groups, List.map_map, Function.comp_def, List.map_id'] using List.nodup_range)
    (fun g hg p hp => by
      obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hg
      exact hsub id (List.mem_range.mp hid) p hp)
    (by simp)
  rw [show (List.range N).flatMap grp = groups.flatMap Prod.snd by simp [groups, List.flatMap_map],
    countLeafSorted, hcnt, zero_add,
    ← show (List.range N).flatMap grp = groups.flatMap Prod.snd by simp [groups, List.flatMap_map],
    domPairCount_flatMap_disjoint topW P (List.range N) grp fun i j hi hj hne p hp q hq => by
      have := hsub _ (by grind) p hp
      have := hsub _ (by grind) q hq
      grind]
  simp only [groups, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun id hid =>
    redBeforeBlueCount_eq_domPairCount topW P id (grp id) (hsub id (List.mem_range.mp hid))
      (hleaf id (List.mem_range.mp hid)) (hord id (List.mem_range.mp hid)))

/-! ### Non-Vacuity & Boundary Witnesses -/

section Witnesses

-- Positive 2D instance with negative coordinates, ties, and a negative weight (`R = 4`).
private example :
    let par : DomPassParams := { topWeights := [-2, 5], bSub := 6, bCoord := 4, coordShift := 4 }
    let pts : List DomPoint :=
      [⟨0, true, [1, -2], 0⟩, ⟨0, true, [-1, 2], 2⟩,
       ⟨0, false, [-1, -2], 3⟩, ⟨0, false, [1, 0], 1⟩]
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    BentleyInv par 4 20 2 0 pts ∧
    domPairCount par.topWeights P ((bentleyPass par)^[4] pts) = 3 ∧
    (∀ p ∈ (bentleyPass par)^[4] pts, p.coords = []) := by
  intro par pts P
  have hinv : BentleyInv par 4 20 2 0 pts := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have h := bentleyPass_iterate_spec par P 4 20 2 (by decide) pts hinv 4 le_rfl
  refine ⟨hinv, h.1.trans (by decide), fun p hp => ?_⟩
  have hbud := h.2.1.hbud p.subId (h.2.1.hsub p hp) p (List.mem_filter.mpr ⟨hp, beq_self_eq_true _⟩)
  exact List.eq_nil_of_length_eq_zero (by rcases hbud with h0 | hle <;> omega)

-- Boundary witness at tight `R = 1, bSub = 0` with negative `coordShift`.
private example :
    let par : DomPassParams := { topWeights := [4], bSub := 0, bCoord := 2, coordShift := -2 }
    let pts : List DomPoint := [⟨0, true, [], 5⟩, ⟨0, false, [], 4⟩]
    domPairCount par.topWeights (fun s t => decide (t ≤ s)) ((bentleyPass par)^[1] pts) = 1 :=
  (bentleyPass_iterate_spec { topWeights := [4], bSub := 0, bCoord := 2, coordShift := -2 }
    (fun s t => decide (t ≤ s)) 1 10 0 (by decide) [⟨0, true, [], 5⟩, ⟨0, false, [], 4⟩]
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide) 1 le_rfl).1.trans (by decide)

-- Non-leaf witness with negative `coordShift = -10` on positive coordinates `[10, 13]`.
private example :
    let par : DomPassParams := { topWeights := [3], bSub := 4, bCoord := 2, coordShift := -10 }
    let pts : List DomPoint := [⟨0, true, [12], 0⟩, ⟨0, false, [10], 3⟩, ⟨0, false, [13], 3⟩]
    domPairCount par.topWeights (fun s t => decide (t ≤ s)) ((bentleyPass par)^[3] pts) = 1 :=
  (bentleyPass_iterate_spec { topWeights := [3], bSub := 4, bCoord := 2, coordShift := -10 }
    (fun s t => decide (t ≤ s)) 3 10 1 (by decide)
    [⟨0, true, [12], 0⟩, ⟨0, false, [10], 3⟩, ⟨0, false, [13], 3⟩]
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide) 3 le_rfl).1.trans (by decide)

-- Negative witness: mixed `coords.length` within the same `subId` violates `BentleyInv`.
private example :
    let par : DomPassParams := { topWeights := [3, 5], bSub := 6, bCoord := 4, coordShift := 4 }
    ¬ BentleyInv par 4 20 2 0 [⟨0, true, [2], 0⟩, ⟨0, false, [1, 1], 0⟩] := by
  intro par h
  have := h.hunif ⟨0, true, [2], 0⟩ (by simp) ⟨0, false, [1, 1], 0⟩ (by simp) rfl
  simp at this

-- Leaf tally witness across two groups exercising `countLeafSorted_flatMap_range_eq_domPairCount`.
private example :
    let P (s t : ℤ) : Bool := decide (t ≤ s)
    let grp : ℕ → List DomPoint := fun id =>
      if id == 0 then [⟨0, true, [], 5⟩, ⟨0, false, [], 4⟩, ⟨0, true, [], 1⟩]
      else if id == 1 then [⟨1, true, [], 6⟩, ⟨1, false, [], 6⟩]
      else []
    countLeafSorted ((List.range 2).flatMap grp) =
      domPairCount [3, 5] P ((List.range 2).flatMap grp) ∧
    countLeafSorted ((List.range 2).flatMap grp) = 2 := by
  intro P grp
  have hord : ∀ id : Fin 2, ∀ i j : Fin (grp id.val).length,
      (grp id.val)[i.val].isRed = true → (grp id.val)[j.val].isRed = false →
        (i.val < j.val ↔ P (grp id.val)[i.val].acc (grp id.val)[j.val].acc = true) := by
    decide
  have h := countLeafSorted_flatMap_range_eq_domPairCount [3, 5] P 2 grp
    (by decide) (by decide) (fun id hid i j hi hj => hord ⟨id, hid⟩ ⟨i, hi⟩ ⟨j, hj⟩)
  exact ⟨h, h.trans (by decide)⟩

end Witnesses

end Cslib.Algorithms.BentleyDominance
