/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.BipartiteMatcher
public import Mathlib.Computability.Partrec
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Canonical Computable Halving Expanders and Online Layered Matching on `List ℕ`

This module makes the existential halving expanders (`exists_isHalvingExpander_fin`) and layered
online bipartite matchers (`LayeredMatcher`, `onlineLayeredMatch`) from `BipartiteMatcher`
explicitly computable:

1. **Flat table representation (`ValidLayerTable`):** A `(2 ^ (j + 1), 2 ^ j)`-halving expander
   from `Fin (2 ^ n)` to `Fin (4 * 2 ^ (j + 1))` of degree `n + 5` is encoded as a `List ℕ` of
   length `2 ^ n * (n + 5)`. Its validity predicate is expressed via primitive recursive bitmask
   folds (`countBits`, `trappedCount`) and proved to be a `ComputablePred`.
2. **Canonical computable search (`canonicalLayerTable`, `canonicalLayeredMatcher`):** Combining
   `exists_isHalvingExpander_fin` with `Nat.rfind`, we obtain a total `Computable₂` function
   `canonicalLayerTable n j` returning the canonical valid table for `(n, j)`, and assemble these
   into `canonicalLayeredMatcher n k : LayeredMatcher n k`.
3. **Computable online layered matching (`onlineLayeredMatchCanonical`):** We implement the
   top-down greedy online layered matcher directly on `List ℕ` tables, prove `Computable` for it,
   and establish exact agreement (`onlineLayeredMatchCanonical_eq`) with
   `onlineLayeredMatch (canonicalLayeredMatcher n k)` under `encodeMatchedLabel`.

## Main definitions

* `Cslib.Kolmogorov.canonicalLayerTable`: total computable canonical halving expander table.
* `Cslib.Kolmogorov.canonicalLayeredMatcher`: canonical `LayeredMatcher n k`.
* `Cslib.Kolmogorov.onlineLayeredMatchCanonical`: computable online layered matcher on `List ℕ`.

## Main results

* `Cslib.Kolmogorov.canonicalLayerTable_length`, `Cslib.Kolmogorov.canonicalLayerTable_getD_lt`,
  `Cslib.Kolmogorov.computable₂_canonicalLayerTable`: size, entry bound, and total computability
  of `canonicalLayerTable`.
* `Cslib.Kolmogorov.canonicalLayeredMatcher_layer_val`: lookup formula for
  `(canonicalLayeredMatcher n k).layer`.
* `Cslib.Kolmogorov.computable_onlineLayeredMatchCanonical`: computability of
  `onlineLayeredMatchCanonical`.
* `Cslib.Kolmogorov.onlineLayeredMatchCanonical_eq`: exact agreement between
  `onlineLayeredMatchCanonical` and `onlineLayeredMatch` under `encodeMatchedLabel`.

## References

* [A. A. Muchnik, *Conditional complexity and codes*][Muchnik2002]
* [D. Musatov, A. Romashchenko, and A. Shen, *Variations on Muchnik's Conditional Complexity
  Theorem*][MusatovRomashchenkoShen2011]
-/

public section

namespace Cslib.Kolmogorov

open Encodable

/-! ### Bitmask encoding of finite subsets -/

private def countBits (mask M : ℕ) : ℕ :=
  (List.range M).countP (mask.testBit ·)

private def allNeighborsInMask (g : List ℕ) (n mask x : ℕ) : Bool :=
  (List.range (n + 5)).all fun s => mask.testBit (g.getD (x * (n + 5) + s) 0)

private def trappedCount (g : List ℕ) (n mask : ℕ) : ℕ :=
  (List.range (2 ^ n)).countP (allNeighborsInMask g n mask)

private theorem countP_range_eq_card_filter (M : ℕ) (p : ℕ → Bool) :
    (List.range M).countP p = (Finset.univ.filter fun w : Fin M => p w.val = true).card := by
  rw [← List.map_coe_finRange_eq_range, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
  congr 1
  ext w
  simp

/-! ### Flat table validity and correspondence with `IsHalvingExpander` -/

private def ValidLayerMask (n j : ℕ) (g : List ℕ) (mask : ℕ) : Prop :=
  countBits mask (4 * 2 ^ (j + 1)) ≤ 2 ^ (j + 1) → trappedCount g n mask ≤ 2 ^ j

private def ValidLayerTable (n j : ℕ) (g : List ℕ) : Prop :=
  g.length = 2 ^ n * (n + 5) ∧
  (∀ i < g.length, g.getD i 0 < 4 * 2 ^ (j + 1)) ∧
  (∀ mask < 2 ^ (4 * 2 ^ (j + 1)), ValidLayerMask n j g mask)

private def layerOfTable (n j : ℕ) (g : List ℕ) (hg : ValidLayerTable n j g) :
    Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ (j + 1)) :=
  fun s x => ⟨g.getD (x.val * (n + 5) + s.val) 0, by
    refine hg.2.1 _ ?_
    rw [hg.1]
    have hx : x.val + 1 ≤ 2 ^ n := x.isLt
    have hs : s.val < n + 5 := s.isLt
    nlinarith⟩

private theorem isHalvingExpander_layerOfTable {n j : ℕ} {g : List ℕ}
    (hg : ValidLayerTable n j g) :
    IsHalvingExpander (layerOfTable n j g hg) (2 ^ (j + 1)) (2 ^ j) := by
  classical
  intro B hB
  let mask := Nat.ofBits fun w : Fin (4 * 2 ^ (j + 1)) => decide (w ∈ B)
  have hbit : ∀ w : Fin (4 * 2 ^ (j + 1)), mask.testBit w.val = true ↔ w ∈ B := fun w => by
    simp [mask, Nat.testBit_ofBits_lt _ _ w.isLt]
  have hcnt : countBits mask (4 * 2 ^ (j + 1)) = B.card := by
    rw [countBits, countP_range_eq_card_filter]
    congr 1
    ext w
    simp [hbit]
  have htrap : trappedCount g n mask =
      (Finset.univ.filter fun x : Fin (2 ^ n) =>
        ∀ s : Fin (n + 5), layerOfTable n j g hg s x ∈ B).card := by
    rw [trappedCount, countP_range_eq_card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, allNeighborsInMask,
      List.all_eq_true, List.mem_range, Fin.forall_iff]
    exact forall_congr' fun s => forall_congr' fun hs => hbit (layerOfTable n j g hg ⟨s, hs⟩ x)
  convert htrap ▸ hg.2.2 mask (Nat.ofBits_lt_two_pow _) (hcnt ▸ hB)

private theorem exists_validLayerTable (n j : ℕ) : ∃ g : List ℕ, ValidLayerTable n j g := by
  obtain ⟨h, hh⟩ := exists_isHalvingExpander_fin n (j + 1) (Nat.succ_pos j)
  let D := n + 5
  let g : List ℕ := List.ofFn fun idx : Fin (2 ^ n * D) =>
    (h ⟨idx.val % D, Nat.mod_lt _ (by positivity)⟩
      ⟨idx.val / D, Nat.div_lt_of_lt_mul (mul_comm (2 ^ n) D ▸ idx.isLt)⟩).val
  have hg_get : ∀ (x : Fin (2 ^ n)) (s : Fin D), g.getD (x.val * D + s.val) 0 = (h s x).val := by
    intro x s
    have hlen : x.val * D + s.val < g.length := List.length_ofFn ▸ by nlinarith [x.isLt, s.isLt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some, g,
      List.getElem_ofFn]
    exact congrArg Fin.val <| congrArg₂ h
      (Fin.ext (by simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.isLt]))
      (Fin.ext (by simp [Nat.mul_comm x.val D, Nat.mul_add_div (by positivity : 0 < D),
        Nat.div_eq_of_lt s.isLt]))
  refine ⟨g, List.length_ofFn, fun i hi => ?_, fun mask _ hcnt => ?_⟩
  · simp only [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_ofFn]
    exact (h _ _).isLt
  · let B : Finset (Fin (4 * 2 ^ (j + 1))) := Finset.univ.filter fun w => mask.testBit w.val = true
    have hBcard : B.card ≤ 2 ^ (j + 1) := by rwa [← countP_range_eq_card_filter]
    rw [trappedCount, countP_range_eq_card_filter]
    have hfilt :
        (Finset.univ.filter fun x : Fin (2 ^ n) => allNeighborsInMask g n mask x.val = true) =
        Finset.univ.filter fun x : Fin (2 ^ n) => ∀ s : Fin D, h s x ∈ B := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, allNeighborsInMask,
        List.all_eq_true, List.mem_range, Fin.forall_iff, B]
      exact forall_congr' fun s => forall_congr' fun hs => by rw [hg_get x ⟨s, hs⟩]
    rw [hfilt]
    simpa only [Nat.add_sub_cancel] using (by convert hh B hBcard : _ ≤ 2 ^ (j + 1 - 1))

/-! ### Computability of `ValidLayerTable` and `canonicalLayerTable` -/

private theorem primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec₂_testBit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp .fst (primrec₂_pow.comp (.const 2) .snd))
      (.const 2))
    (.const 1)).to₂.of_eq fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

private theorem primrec_list_countP {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).countP (p a) :=
  (Primrec.list_sum (Primrec.list_map hf
    (Primrec.cond hp (.const 1) (.const 0)).to₂)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, Bool.cond_eq_ite] at ih ⊢
      rw [ih, add_comm]

open Primrec in
private theorem primrec_trappedCount :
    Primrec fun p : (List ℕ × ℕ) × ℕ => trappedCount p.1.1 p.1.2 p.2 :=
  primrec_list_countP (list_range.comp (primrec₂_pow.comp (const 2) (snd.comp fst)))
    ((list_all (list_range.comp (nat_add.comp (snd.comp fst) (const 5)))
      (primrec₂_testBit.comp (fst.comp (snd.comp fst))
        ((list_getD 0).comp (fst.comp (fst.comp fst))
          (nat_add.comp
            (nat_mul.comp (snd.comp (snd.comp fst))
              (nat_add.comp (snd.comp (fst.comp fst)) (const 5)))
            snd))).to₂).comp (pair (fst.comp fst) (pair (snd.comp fst) snd)))

open Computable in
private theorem computablePred_validLayerTable :
    ComputablePred fun p : (ℕ × ℕ) × List ℕ => ValidLayerTable p.1.1 p.1.2 p.2 := by
  let P := (ℕ × ℕ) × List ℕ
  have hpow : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := primrec₂_pow.to_comp
  have hn : Computable fun p : P => p.1.1 := fst.comp fst
  have hj : Computable fun p : P => p.1.2 := snd.comp fst
  have hg : Computable fun p : P => p.2 := snd
  have hM : Computable fun p : P => 4 * 2 ^ (p.1.2 + 1) :=
    Primrec.nat_mul.to_comp.comp (const 4) (hpow.comp (const 2) (succ.comp hj))
  have hcntBits : Primrec₂ countBits :=
    primrec_list_countP (Primrec.list_range.comp Primrec.snd)
      (primrec₂_testBit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hmask : ComputablePred fun q : P × ℕ => ValidLayerMask q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    (ComputablePred.imp
      (ComputablePred.nat_le (hcntBits.to_comp.comp snd (hM.comp fst))
        (hpow.comp (const 2) (succ.comp (hj.comp fst))))
      (ComputablePred.nat_le
        (primrec_trappedCount.to_comp.comp (pair (pair (hg.comp fst) (hn.comp fst)) snd))
        (hpow.comp (const 2) (hj.comp fst)))).of_eq fun _ => Iff.rfl
  exact ForMathlib.ComputablePred.and
    (ComputablePred.eq (list_length.comp hg)
      (Primrec.nat_mul.to_comp.comp (hpow.comp (const 2) hn)
        (Primrec.nat_add.to_comp.comp hn (const 5))))
    (ForMathlib.ComputablePred.and
      (ComputablePred.forall_lt
        (p := fun (p : P) (i : ℕ) => p.2.getD i 0 < 4 * 2 ^ (p.1.2 + 1))
        (ComputablePred.nat_lt ((Primrec.list_getD 0).to_comp.comp (hg.comp fst) snd)
          (hM.comp fst))
        (list_length.comp hg))
      (ComputablePred.forall_lt
        (p := fun (p : P) (mask : ℕ) => ValidLayerMask p.1.1 p.1.2 p.2 mask)
        hmask (hpow.comp (const 2) hM)))

private theorem computablePred_validLayerCode :
    ComputablePred fun p : (ℕ × ℕ) × ℕ =>
      ∃ g ∈ Encodable.decode (α := List ℕ) p.2, ValidLayerTable p.1.1 p.1.2 g :=
  ComputablePred.exists_mem_option
    (computablePred_validLayerTable.comp (Computable.pair (Computable.fst.comp .fst) .snd))
    (Computable.decode.comp .snd)

private noncomputable def validLayerCodeIndicator : (ℕ × ℕ) × ℕ → Bool :=
  (ComputablePred.computable_iff.mp computablePred_validLayerCode).choose

private noncomputable def canonicalLayerCodePart (nj : ℕ × ℕ) : Part ℕ :=
  Nat.rfind fun code => Part.some (validLayerCodeIndicator (nj, code))

private theorem dom_canonicalLayerCodePart (nj : ℕ × ℕ) : (canonicalLayerCodePart nj).Dom := by
  obtain ⟨g, hg⟩ := exists_validLayerTable nj.1 nj.2
  have hspec := congrFun
    (ComputablePred.computable_iff.mp computablePred_validLayerCode).choose_spec.2
    (nj, Encodable.encode g)
  exact Nat.rfind_dom.mpr ⟨Encodable.encode g,
    Part.mem_some_iff.mpr ((eq_iff_iff.mp hspec).mp ⟨g, Encodable.encodek g, hg⟩).symm,
    fun _ => trivial⟩

/-- The canonical computable halving expander table for `(n, j)`, obtained by searching for the
first valid table code under `validLayerCodeIndicator`. -/
noncomputable def canonicalLayerTable (n j : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ)
    ((canonicalLayerCodePart (n, j)).get (dom_canonicalLayerCodePart (n, j)))).getD []

private theorem validLayerTable_canonical (n j : ℕ) :
    ValidLayerTable n j (canonicalLayerTable n j) := by
  let code := (canonicalLayerCodePart (n, j)).get (dom_canonicalLayerCodePart (n, j))
  have htrue : validLayerCodeIndicator ((n, j), code) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (dom_canonicalLayerCodePart (n, j))))).symm
  obtain ⟨g, hdec, hg⟩ := (eq_iff_iff.mp (congrFun
    (ComputablePred.computable_iff.mp computablePred_validLayerCode).choose_spec.2
    ((n, j), code))).mpr htrue
  change ValidLayerTable n j ((Encodable.decode (α := List ℕ) code).getD [])
  rwa [Option.mem_def.mp hdec]

/-- The canonical table for `(n, j)` has length `2 ^ n * (n + 5)`. -/
@[simp]
theorem canonicalLayerTable_length (n j : ℕ) :
    (canonicalLayerTable n j).length = 2 ^ n * (n + 5) :=
  (validLayerTable_canonical n j).1

/-- Every entry of `canonicalLayerTable n j` lies strictly below `4 * 2 ^ (j + 1)`. -/
theorem canonicalLayerTable_getD_lt {n j i : ℕ} (hi : i < 2 ^ n * (n + 5)) :
    (canonicalLayerTable n j).getD i 0 < 4 * 2 ^ (j + 1) :=
  (validLayerTable_canonical n j).2.1 i ((canonicalLayerTable_length n j).symm ▸ hi)

/-- `canonicalLayerTable` is a total computable function of `(n, j)`. -/
theorem computable₂_canonicalLayerTable : Computable₂ canonicalLayerTable := by
  have hcode : Computable fun nj : ℕ × ℕ =>
      (canonicalLayerCodePart nj).get (dom_canonicalLayerCodePart nj) :=
    (Partrec.rfind (Computable₂.partrec₂
      (ComputablePred.computable_iff.mp computablePred_validLayerCode).choose_spec.1.to₂)).of_eq
      fun nj => (Part.some_get (dom_canonicalLayerCodePart nj)).symm
  exact (Computable.option_getD (Computable.decode.comp hcode) (Computable.const [])).to₂

/-- The canonical computable `k`-layer online bipartite matcher on `Fin (2 ^ n)` (realizing the
layered online matching of [Muchnik][Muchnik2002] and
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011] with computable halving tables). -/
noncomputable def canonicalLayeredMatcher (n k : ℕ) : LayeredMatcher n k where
  layer j := layerOfTable n j.val (canonicalLayerTable n j.val) (validLayerTable_canonical n j.val)
  isHalving j := isHalvingExpander_layerOfTable (validLayerTable_canonical n j.val)

/-- Lookup formula for the layers of `canonicalLayeredMatcher`. -/
theorem canonicalLayeredMatcher_layer_val (n k : ℕ) (j : Fin k) (s : Fin (n + 5))
    (x : Fin (2 ^ n)) :
    ((canonicalLayeredMatcher n k).layer j s x).val =
      (canonicalLayerTable n j.val).getD (x.val * (n + 5) + s.val) 0 := by
  dsimp only [canonicalLayeredMatcher, layerOfTable]

/-! ### Computable online layered matching on `List ℕ` -/

private def firstUnusedNeighbor (g : List ℕ) (D : ℕ) (used : List ℕ) (x : ℕ) : Option ℕ :=
  (((List.range D).map fun s => g.getD (x * D + s) 0).filter fun v => decide (v ∉ used)).head?

private theorem firstUnusedNeighbor_eq_find (g : List ℕ) (D : ℕ) (used : List ℕ) (x : ℕ) :
    firstUnusedNeighbor g D used x =
      ((List.finRange D).find? fun s => decide (g.getD (x * D + s.val) 0 ∉ used)).map
        fun s => g.getD (x * D + s.val) 0 := by
  rw [firstUnusedNeighbor, List.head?_filter, ← List.map_coe_finRange_eq_range,
    List.map_map, List.find?_map]
  rfl

private def greedyLayerMatchNatStep (g : List ℕ) (D : ℕ)
    (st : List (ℕ × ℕ) × List ℕ × List ℕ) (x : ℕ) :
    List (ℕ × ℕ) × List ℕ × List ℕ :=
  match firstUnusedNeighbor g D st.2.2 x with
  | some v => (st.1 ++ [(x, v)], st.2.1, st.2.2 ++ [v])
  | none => (st.1, st.2.1 ++ [x], st.2.2)

private theorem greedyLayerMatchNat_eq {n j : ℕ} {g : List ℕ} (hg : ValidLayerTable n j g)
    (xs : List (Fin (2 ^ n))) :
    let stNat := (xs.map Fin.val).foldl (greedyLayerMatchNatStep g (n + 5)) ([], [], [])
    let stFin := xs.foldl (greedyLayerMatchStep (layerOfTable n j g hg)) ([], [], [])
    stNat.1 = (stFin.1.map fun t => (t.1.val, t.2.2.val)) ∧
      stNat.2.1 = stFin.2.1.map Fin.val ∧
      stNat.2.2 = stFin.2.2.map Fin.val := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rcases ih with ⟨ih1, ih2, ih3⟩
    set stFin := xs.foldl (greedyLayerMatchStep (layerOfTable n j g hg)) ([], [], [])
    simp only [greedyLayerMatchNatStep, greedyLayerMatchStep, firstUnusedNeighbor_eq_find, ih3]
    have hpred : (fun s : Fin (n + 5) =>
        decide (g.getD (x.val * (n + 5) + s.val) 0 ∉ stFin.2.2.map Fin.val)) =
        (fun s : Fin (n + 5) => decide (layerOfTable n j g hg s x ∉ stFin.2.2)) := by
      funext s
      exact decide_eq_decide.mpr
        (not_iff_not.mpr
          (List.mem_map_of_injective Fin.val_injective (a := layerOfTable n j g hg s x)))
    rw [hpred]
    cases (List.finRange (n + 5)).find?
        (fun s : Fin (n + 5) => decide (layerOfTable n j g hg s x ∉ stFin.2.2)) with
    | none => simp [ih1, ih2]
    | some s => simp [ih1, ih2, layerOfTable]

private def layerMatchStep (D : ℕ) (acc : List (ℕ × ℕ) × List ℕ) (jg : ℕ × List ℕ) :
    List (ℕ × ℕ) × List ℕ :=
  let st := acc.2.foldl (greedyLayerMatchNatStep jg.2 D) ([], [], [])
  (acc.1 ++ st.1.map fun p => (p.1, 8 * 2 ^ jg.1 - 7 + p.2), st.2.1)

private def onlineLayeredMatchTables (D : ℕ) (ts : List (ℕ × List ℕ)) (xs : List ℕ) :
    List (ℕ × ℕ) :=
  let final := ts.foldl (layerMatchStep D) ([], xs)
  match final.2 with
  | [] => final.1
  | x :: _ => final.1 ++ [(x, 0)]

private noncomputable def canonicalLayerTables (n k : ℕ) : List (ℕ × List ℕ) :=
  Nat.rec [] (fun j acc => (j, canonicalLayerTable n j) :: acc) k

/-- Computable online layered matching on `List ℕ` using `canonicalLayerTable`, outputting
`(x, encodedLabel)` pairs. -/
noncomputable def onlineLayeredMatchCanonical (n k : ℕ) (xs : List ℕ) : List (ℕ × ℕ) :=
  onlineLayeredMatchTables (n + 5) (canonicalLayerTables n k) xs

private theorem foldl_layerMatchStep_append (D : ℕ) (ts : List (ℕ × List ℕ))
    (acc : List (ℕ × ℕ)) (xs : List ℕ) :
    ts.foldl (layerMatchStep D) (acc, xs) =
      let r := ts.foldl (layerMatchStep D) ([], xs)
      (acc ++ r.1, r.2) := by
  induction ts generalizing acc xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, layerMatchStep, List.nil_append]
    set top := (xs.foldl (greedyLayerMatchNatStep t.2 D) ([], [], [])).1.map
      fun p => (p.1, 8 * 2 ^ t.1 - 7 + p.2)
    set ovf := (xs.foldl (greedyLayerMatchNatStep t.2 D) ([], [], [])).2.1
    rw [ih (acc ++ top) ovf, ih top ovf]
    dsimp only
    rw [List.append_assoc]

/-- Exact agreement between the computable `List ℕ` matcher `onlineLayeredMatchCanonical` and the
typed matcher `onlineLayeredMatch (canonicalLayeredMatcher n k)` under `encodeMatchedLabel`. -/
theorem onlineLayeredMatchCanonical_eq (n : ℕ) :
    ∀ (k : ℕ) (xs : List (Fin (2 ^ n))),
      onlineLayeredMatchCanonical n k (xs.map Fin.val) =
        (onlineLayeredMatch (canonicalLayeredMatcher n k) xs).map
          fun (x, _, lbl) => (x.val, encodeMatchedLabel lbl)
  | 0, [] => by simp [onlineLayeredMatchCanonical, onlineLayeredMatchTables, canonicalLayerTables,
      onlineLayeredMatch]
  | 0, x :: _ => by simp [onlineLayeredMatchCanonical, onlineLayeredMatchTables,
      canonicalLayerTables, onlineLayeredMatch, encodeMatchedLabel]
  | k + 1, xs => by
    have hstep := greedyLayerMatchNat_eq (validLayerTable_canonical n k) xs
    set stNat := (xs.map Fin.val).foldl
      (greedyLayerMatchNatStep (canonicalLayerTable n k) (n + 5)) ([], [], [])
    set stFin := xs.foldl
      (greedyLayerMatchStep ((canonicalLayeredMatcher n (k + 1)).layer (Fin.last k))) ([], [], [])
    have hst1 : stNat.1 = stFin.1.map fun t => (t.1.val, t.2.2.val) := hstep.1
    have hst2 : stNat.2.1 = stFin.2.1.map Fin.val := hstep.2.1
    have htop_eq : onlineLayeredMatchCanonical n (k + 1) (xs.map Fin.val) =
        (stNat.1.map fun p => (p.1, 8 * 2 ^ k - 7 + p.2)) ++
          onlineLayeredMatchCanonical n k stNat.2.1 := by
      change onlineLayeredMatchTables (n + 5)
        ((k, canonicalLayerTable n k) :: canonicalLayerTables n k) (xs.map Fin.val) = _
      simp only [onlineLayeredMatchCanonical, onlineLayeredMatchTables, List.foldl_cons,
        layerMatchStep, List.nil_append]
      rw [foldl_layerMatchStep_append]
      cases ((canonicalLayerTables n k).foldl (layerMatchStep (n + 5)) ([], stNat.2.1)).2 <;>
        simp [stNat, List.append_assoc]
    rw [htop_eq, hst2, onlineLayeredMatchCanonical_eq n k stFin.2.1, hst1]
    simp only [onlineLayeredMatch, greedyLayerMatch, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) rfl (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_def]
    cases t.2.2 <;> simp [MatchedLabel.castSucc, encodeMatchedLabel]

open Primrec in
private theorem primrec_greedyLayerMatchNatStep :
    Primrec fun p : (List ℕ × ℕ) × ((List (ℕ × ℕ) × List ℕ × List ℕ) × ℕ) =>
      greedyLayerMatchNatStep p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (List ℕ × ℕ) × ((List (ℕ × ℕ) × List ℕ × List ℕ) × ℕ)
  have hnotmem : PrimrecRel fun (v : ℕ) (used : List ℕ) => v ∉ used :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp snd fst).not.of_eq fun _ => by simp
  have hcands : Primrec fun p : P =>
      (List.range p.1.2).map fun s => p.1.1.getD (p.2.2 * p.1.2 + s) 0 :=
    list_map (list_range.comp (snd.comp fst))
      ((list_getD 0).comp (fst.comp (fst.comp fst))
        (nat_add.comp (nat_mul.comp (snd.comp (snd.comp fst)) (snd.comp (fst.comp fst))) snd))
  have hfun : Primrec fun p : P => firstUnusedNeighbor p.1.1 p.1.2 p.2.1.2.2 p.2.2 :=
    list_head?.comp (hnotmem.listFilter.comp hcands (snd.comp (snd.comp (fst.comp snd))))
  have hnone : Primrec fun p : P => (p.2.1.1, p.2.1.2.1 ++ [p.2.2], p.2.1.2.2) :=
    pair (fst.comp (fst.comp snd))
      (pair (list_concat.comp (fst.comp (snd.comp (fst.comp snd))) (snd.comp snd))
        (snd.comp (snd.comp (fst.comp snd))))
  have hsome : Primrec₂ fun (p : P) (v : ℕ) =>
      (p.2.1.1 ++ [(p.2.2, v)], p.2.1.2.1, p.2.1.2.2 ++ [v]) :=
    Primrec₂.mk <| pair
      (list_concat.comp (fst.comp (fst.comp (snd.comp fst))) (pair (snd.comp (snd.comp fst)) snd))
      (pair (fst.comp (snd.comp (fst.comp (snd.comp fst))))
        (list_concat.comp (snd.comp (snd.comp (fst.comp (snd.comp fst)))) snd))
  exact (option_casesOn hfun hnone hsome).of_eq fun p => by
    unfold greedyLayerMatchNatStep
    cases firstUnusedNeighbor p.1.1 p.1.2 p.2.1.2.2 p.2.2 <;> rfl

/-- `onlineLayeredMatchCanonical` is computable in `(n, k, xs)`. -/
theorem computable_onlineLayeredMatchCanonical :
    Computable fun (((n, k), xs) : (ℕ × ℕ) × List ℕ) => onlineLayeredMatchCanonical n k xs := by
  have htables : Computable₂ canonicalLayerTables :=
    open Computable in
    nat_rec snd (const [])
      (list_cons.comp
        (pair (fst.comp snd) (computable₂_canonicalLayerTable.comp (fst.comp fst) (fst.comp snd)))
        (snd.comp snd)).to₂
  have htables_prim : Primrec fun a : ℕ × List (ℕ × List ℕ) × List ℕ =>
      onlineLayeredMatchTables a.1 a.2.1 a.2.2 := by
    let Q := (ℕ × List (ℕ × List ℕ) × List ℕ) × ((List (ℕ × ℕ) × List ℕ) × (ℕ × List ℕ))
    have hst : Primrec fun q : Q =>
        q.2.1.2.foldl (greedyLayerMatchNatStep q.2.2.2 q.1.1) ([], [], []) :=
      open Primrec in
      list_foldl (snd.comp (fst.comp snd)) (const ([], [], []))
        (primrec_greedyLayerMatchNatStep.comp
          (pair (pair (snd.comp (snd.comp (snd.comp fst))) (fst.comp (fst.comp fst))) snd)).to₂
    have hlayer : Primrec fun q : Q => layerMatchStep q.1.1 q.2.1 q.2.2 :=
      open Primrec in
      pair (list_append.comp (fst.comp (fst.comp snd))
        (list_map (fst.comp hst)
          (pair (fst.comp snd) (nat_add.comp (nat_sub.comp (nat_mul.comp (const 8)
            (primrec₂_pow.comp (const 2) (fst.comp (snd.comp (snd.comp fst))))) (const 7))
            (snd.comp snd))).to₂))
        (fst.comp (snd.comp hst))
    exact (open Primrec in (list_casesOn snd fst
      (list_concat.comp (fst.comp fst) (pair (fst.comp snd) (const 0))).to₂).comp
      (list_foldl (fst.comp snd) (pair (const []) (snd.comp snd)) hlayer.to₂)).of_eq fun a => by
        dsimp only [onlineLayeredMatchTables]
        cases (a.2.1.foldl (layerMatchStep a.1) ([], a.2.2)).2 <;> rfl
  exact (open Computable in htables_prim.to_comp.comp
    (pair (Primrec.nat_add.to_comp.comp (fst.comp fst) (const 5))
      (pair (htables.comp (fst.comp fst) (snd.comp fst)) snd))).of_eq fun ⟨⟨_, _⟩, _⟩ => rfl

end Cslib.Kolmogorov
