/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega.HaltingProbability
public import CslibFrontier.Probability.BitString.CoinFlips
import CslibFrontier.Foundations.Data.BitString.Primrec
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Primrec
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Martin-Löf randomness and randomness of Chaitin's `Ω`

Defines prefix cylinders `prefixCylinderList`, Martin-Löf randomness tests `MartinLofTest`, and
`IsMartinLofRandom` under `Cslib.BitString.coinFlips`. Via online disjointification and the
Kraft–Chaitin theorem, every infinite binary sequence whose initial segments satisfy
`n ≤ K(x ↾ n) + O(1)` is Martin-Löf random (`isMartinLofRandom_of_le_complexity`). In particular,
`realBit (chaitinOmega universalPrefix)` is Martin-Löf random (`isMartinLofRandom_chaitinOmega`),
whereas no computable sequence is random (`not_isMartinLofRandom_of_computable`).

## Main definitions

* `Cslib.Kolmogorov.prefixCylinderList`: cylinder set of infinite sequences starting with a finite
  binary word.
* `Cslib.Kolmogorov.MartinLofTest`, `Cslib.Kolmogorov.IsMartinLofRandom`: Martin-Löf tests and
  randomness under `coinFlips`.

## Main results

* `Cslib.Kolmogorov.not_isMartinLofRandom_of_computable`: computable bit sequences fail a
  Martin-Löf test.
* `Cslib.Kolmogorov.isMartinLofRandom_of_le_complexity`: prefix-free incompressibility implies
  Martin-Löf randomness.
* `Cslib.Kolmogorov.isMartinLofRandom_chaitinOmega`: Chaitin's `Ω` is Martin-Löf random.

## References

* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
* [A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic
  Randomness*][ShenUspenskyVereshchagin2017]
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.Kolmogorov

open Encodable Denumerable Nat.Partrec MeasureTheory

/-! ### Prefix cylinders and Martin-Löf tests -/

/-- Cylinder set of infinite bit sequences starting with the finite binary word `w`. -/
@[expose] def prefixCylinderList (w : List Bool) : Set (ℕ → Bool) :=
  Cslib.BitString.prefixCylinder (fun i : Fin w.length => w[i])

theorem mem_prefixCylinderList {w : List Bool} {x : ℕ → Bool} :
    x ∈ prefixCylinderList w ↔ ∀ i : Fin w.length, x i = w[i] :=
  Cslib.BitString.mem_prefixCylinder

theorem measurableSet_prefixCylinderList (w : List Bool) : MeasurableSet (prefixCylinderList w) :=
  Cslib.BitString.measurableSet_prefixCylinder _

theorem coinFlips_prefixCylinderList (w : List Bool) :
    Cslib.BitString.coinFlips (prefixCylinderList w) = (2 ^ w.length)⁻¹ :=
  Cslib.BitString.coinFlips_prefixCylinder _

theorem prefixCylinderList_subset_of_isPrefix {u v : List Bool} (huv : u <+: v) :
    prefixCylinderList v ⊆ prefixCylinderList u := by
  intro x hx
  rw [mem_prefixCylinderList] at hx ⊢
  intro i
  rw [hx ⟨i.val, i.isLt.trans_le huv.length_le⟩]
  exact (List.IsPrefix.getElem huv i.isLt).symm

theorem disjoint_prefixCylinderList_of_prefixDisjoint {u v : List Bool}
    (huv : PrefixDisjoint u v) : Disjoint (prefixCylinderList u) (prefixCylinderList v) := by
  refine Set.disjoint_left.mpr fun x hxu hxv => ?_
  have hpref : ∀ {a b : List Bool}, a.length ≤ b.length →
      x ∈ prefixCylinderList a → x ∈ prefixCylinderList b → a <+: b := by
    intro a b hle hxa hxb
    rw [mem_prefixCylinderList] at hxa hxb
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hle]) fun i hi _ => ?_
    simp only [List.getElem_take]
    exact (hxa ⟨i, hi⟩).symm.trans (hxb ⟨i, hi.trans_le hle⟩)
  rcases le_total u.length v.length with hle | hle
  · exact huv.1 (hpref hle hxu hxv)
  · exact huv.2 (hpref hle hxv hxu)

/-- A **Martin-Löf randomness test**: a computably enumerable family of prefix covers
`cover m` whose union has `coinFlips`-measure at most `(2 : ℝ≥0∞)⁻¹ ^ m`. -/
structure MartinLofTest where
  /-- Level-`m` set of binary prefixes covering the test at error bound `2⁻¹ ^ m`. -/
  cover : ℕ → Set (List Bool)
  /-- Uniform computable enumerability of `(m, w) ↦ w ∈ cover m`. -/
  re : REPred fun p : ℕ × List Bool => p.2 ∈ cover p.1
  /-- Fair-coin measure bound `coinFlips (⋃ w ∈ cover m, prefixCylinderList w) ≤ 2⁻¹ ^ m`. -/
  measure_le : ∀ m : ℕ,
    Cslib.BitString.coinFlips (⋃ w ∈ cover m, prefixCylinderList w) ≤ (2 : ℝ≥0∞)⁻¹ ^ m

/-- An infinite bit sequence is **Martin-Löf random** when it passes every `MartinLofTest`. -/
@[expose] def IsMartinLofRandom (x : ℕ → Bool) : Prop :=
  ∀ T : MartinLofTest, ∃ m : ℕ, x ∉ ⋃ w ∈ T.cover m, prefixCylinderList w

/-- No computable infinite bit sequence is Martin-Löf random. -/
theorem not_isMartinLofRandom_of_computable {x : ℕ → Bool} (hx : Computable x) :
    ¬ IsMartinLofRandom x := by
  let pref : ℕ → List Bool := fun m => (List.range m).map x
  have hpref : Computable pref := by
    have hstep : Computable₂ fun (_ : ℕ) (p : ℕ × List Bool) => p.2 ++ [x p.1] :=
      Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp (hx.comp (Computable.fst.comp Computable.snd))
          (Computable.const []))
    refine (Computable.nat_rec Computable.id (Computable.const []) hstep).of_eq fun m => ?_
    dsimp only [id_eq]
    induction m with
    | zero => simp [pref]
    | succ n ih =>
      change Nat.rec [] _ n ++ [x n] = pref (n + 1)
      rw [ih]
      simp [pref, List.range_succ]
  let T : MartinLofTest :=
    { cover := fun m => {pref m}
      re := ((Primrec.eq.decide.to_comp.comp Computable.snd
          (hpref.comp Computable.fst)).computablePred).to_re
      measure_le := fun m => by
        simp [pref, coinFlips_prefixCylinderList, ENNReal.inv_pow] }
  intro hrand
  obtain ⟨m, hm⟩ := hrand T
  apply hm
  exact Set.mem_iUnion₂.mpr ⟨pref m, rfl, mem_prefixCylinderList.mpr fun i => by simp [pref]⟩

/-! ### Online disjointification for Martin-Löf randomness -/

-- Expands a new cover word `w` down to `max |w| (maxLen seen)` and filters out extensions of
-- previously seen prefixes.
private def mlExpand (w : List Bool) (seen : List (List Bool)) : List (List Bool) :=
  let M := (seen.map List.length).foldr max 0
  let L := max w.length M
  ((Cslib.BitString.enumList (L - w.length)).map (w ++ ·)).filter
    fun v => decide (¬ ∃ u ∈ seen, u <+: v)

private theorem primrec₂_mlExpand : Primrec₂ mlExpand := by
  have hM : Primrec fun seen : List (List Bool) => (seen.map List.length).foldr max 0 :=
    (Primrec.list_foldr (Primrec.list_map Primrec.id (Primrec.list_length.comp Primrec.snd).to₂)
      (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl
  have hL : Primrec₂ fun (w : List Bool) (seen : List (List Bool)) =>
      max w.length ((seen.map List.length).foldr max 0) :=
    Primrec₂.mk <| Primrec.nat_max.comp
      (Primrec.list_length.comp Primrec.fst) (hM.comp Primrec.snd)
  have hext : Primrec₂ fun (w : List Bool) (seen : List (List Bool)) =>
      (Cslib.BitString.enumList
        (max w.length ((seen.map List.length).foldr max 0) - w.length)).map (w ++ ·) :=
    Primrec₂.mk <| Primrec.list_map
      (Cslib.BitString.primrec_enumList.comp (Primrec.nat_sub.comp (hL.comp Primrec.fst Primrec.snd)
        (Primrec.list_length.comp Primrec.fst)))
      (Primrec₂.mk <| Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hpref_rel : PrimrecRel fun (seen : List (List Bool)) (v : List Bool) =>
      ∃ u ∈ seen, u <+: v :=
    PrimrecRel.exists_mem_list Primrec.list_isPrefix
  exact Primrec₂.mk <|
    (hpref_rel.not.swap.listFilter.comp (hext.comp Primrec.fst Primrec.snd) Primrec.snd).of_eq
      fun _ => rfl

-- Stage enumeration for level `2 * k + 2` of a code `e`.
private def levelStageWord (e : Code) (k j : ℕ) : Option (List Bool) :=
  (decode (α := List Bool × ℕ) j).bind fun wf =>
    (Code.evaln wf.2 e (encode (2 * k + 2, wf.1))).map fun _ => wf.1

private theorem primrec₂_levelStageWord (e : Code) : Primrec₂ (levelStageWord e) := by
  have hev : Primrec fun arg : ℕ × (List Bool × ℕ) =>
      Code.evaln arg.2.2 e (encode (2 * arg.1 + 2, arg.2.1)) :=
    Code.primrec_evaln.comp <| Primrec.pair
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const e))
      (Primrec.encode.comp <| Primrec.pair
        (Primrec.nat_add.comp (Primrec.nat_double.comp Primrec.fst) (Primrec.const 2))
        (Primrec.fst.comp Primrec.snd))
  have hmap : Primrec₂ fun (k : ℕ) (wf : List Bool × ℕ) =>
      (Code.evaln wf.2 e (encode (2 * k + 2, wf.1))).map fun _ => wf.1 :=
    Primrec₂.mk <| Primrec.option_map hev (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).to₂
  exact Primrec₂.mk <| (Primrec.option_bind (Primrec.decode.comp Primrec.snd)
    (hmap.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun _ => rfl

-- Disjointifying trace at level `k` across dovetailing steps `j`, producing
-- `(seen, newlyEmitted)`.
private def mlLevelTrace (e : Code) (k : ℕ) : ℕ → List (List Bool) × List (List Bool)
  | 0 => ([], [])
  | j + 1 =>
    let seen := (mlLevelTrace e k j).1
    match levelStageWord e k j with
    | Option.none => (seen, [])
    | some w =>
      let new := mlExpand w seen
      (seen ++ new, new)

private theorem primrec₂_mlLevelTrace (e : Code) : Primrec₂ (mlLevelTrace e) := by
  have hh : Primrec₂ fun (k : ℕ) (p : ℕ × (List (List Bool) × List (List Bool))) =>
      match levelStageWord e k p.1 with
      | Option.none => (p.2.1, [])
      | some w => (p.2.1 ++ mlExpand w p.2.1, mlExpand w p.2.1) := by
    have hseen : Primrec fun arg :
        (ℕ × (ℕ × (List (List Bool) × List (List Bool)))) × List Bool => arg.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hsome : Primrec₂ fun (kp : ℕ × (ℕ × (List (List Bool) × List (List Bool))))
        (w : List Bool) => (kp.2.2.1 ++ mlExpand w kp.2.2.1, mlExpand w kp.2.2.1) :=
      Primrec₂.mk <| Primrec.pair
        (Primrec.list_append.comp hseen (primrec₂_mlExpand.comp Primrec.snd hseen))
        (primrec₂_mlExpand.comp Primrec.snd hseen)
    refine Primrec₂.mk <| (Primrec.option_casesOn
      ((primrec₂_levelStageWord e).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
      hsome).of_eq fun ⟨k, j, _⟩ => by cases levelStageWord e k j <;> rfl
  refine (Primrec.nat_rec (Primrec.const ([], [])) hh).of_eq fun k j => ?_
  let step (y : ℕ) (IH : List (List Bool) × List (List Bool)) :
      List (List Bool) × List (List Bool) :=
    match levelStageWord e k y with
    | Option.none => (IH.1, [])
    | some w => (IH.1 ++ mlExpand w IH.1, mlExpand w IH.1)
  change Nat.rec ([], []) step j = mlLevelTrace e k j
  induction j with
  | zero => rfl
  | succ j ih =>
    change step j (Nat.rec ([], []) step j) = _
    rw [ih]
    dsimp only [step, mlLevelTrace]

-- Online Kraft–Chaitin request stream associated with a code `e` for a Martin-Löf test.
private def mlReq (e : Code) (i : ℕ) : Option (ℕ × List Bool) :=
  (decode (α := (ℕ × ℕ) × ℕ) i).bind fun ⟨⟨k, j⟩, idx⟩ =>
    ((mlLevelTrace e k (j + 1)).2[idx]?).map fun v => (v.length - k, v)

private theorem primrec_mlReq (e : Code) : Primrec (mlReq e) := by
  have hget : Primrec fun kji : (ℕ × ℕ) × ℕ =>
      (mlLevelTrace e kji.1.1 (kji.1.2 + 1)).2[kji.2]? :=
    Primrec.list_getElem?.comp
      (Primrec.snd.comp ((primrec₂_mlLevelTrace e).comp
        (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))
      Primrec.snd
  have hmap : Primrec fun kji : (ℕ × ℕ) × ℕ =>
      ((mlLevelTrace e kji.1.1 (kji.1.2 + 1)).2[kji.2]?).map fun v => (v.length - kji.1.1, v) :=
    Primrec.option_map hget <| Primrec₂.mk <| Primrec.pair
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.snd
  exact (Primrec.option_bind Primrec.decode (hmap.comp Primrec.snd).to₂).of_eq fun _ => rfl

private theorem mlExpand_spec (w : List Bool) (seen : List (List Bool)) :
    let L := max w.length ((seen.map List.length).foldr max 0)
    (∀ v ∈ mlExpand w seen, w <+: v ∧ v.length = L ∧ ∀ u ∈ seen, ¬ (u <+: v)) ∧
      (mlExpand w seen).Pairwise PrefixDisjoint ∧
      (∀ u ∈ seen, ∀ v ∈ mlExpand w seen, PrefixDisjoint u v) := by
  set M := (seen.map List.length).foldr max 0
  set L := max w.length M
  have hprop : ∀ v ∈ mlExpand w seen, w <+: v ∧ v.length = L ∧ ∀ u ∈ seen, ¬ (u <+: v) := by
    intro v hv
    simp only [mlExpand, List.mem_filter, List.mem_map, decide_eq_true_eq, not_exists,
      not_and] at hv
    obtain ⟨⟨t, htE, rfl⟩, hvnot⟩ := hv
    have htlen := Cslib.BitString.length_of_mem_enumList htE
    refine ⟨List.prefix_append w t, ?_, hvnot⟩
    rw [List.length_append, htlen]
    have hwL : w.length ≤ L := le_max_left _ _
    omega
  have hnodup : (mlExpand w seen).Nodup :=
    ((Cslib.BitString.nodup_enumList (L - w.length)).map
      (List.append_right_injective w)).filter _
  have hpair : (mlExpand w seen).Pairwise PrefixDisjoint :=
    hnodup.imp_of_mem fun {a b} ha hb hne =>
      ⟨fun h => hne (h.eq_of_length ((hprop a ha).2.1.trans (hprop b hb).2.1.symm)),
        fun h => hne (h.eq_of_length ((hprop b hb).2.1.trans (hprop a ha).2.1.symm)).symm⟩
  have hcross : ∀ u ∈ seen, ∀ v ∈ mlExpand w seen, PrefixDisjoint u v := by
    intro u hu v hv
    obtain ⟨_, hvlen, hvnot⟩ := hprop v hv
    refine ⟨hvnot u hu, fun hvu => ?_⟩
    have hle : v.length ≤ u.length := hvu.length_le
    have huM : u.length ≤ M := (List.foldr_map_max_le_iff List.length).mp le_rfl u hu
    have hML : M ≤ L := le_max_right _ _
    exact hvnot u hu (by rw [hvu.eq_of_length (by omega)])
  exact ⟨hprop, hpair, hcross⟩

private theorem mlLevelTrace_pairwise_and_dom (e : Code) (k j : ℕ) :
    (mlLevelTrace e k j).1.Pairwise PrefixDisjoint ∧
      ∀ v ∈ (mlLevelTrace e k j).1, ∃ w, (e.eval (encode (2 * k + 2, w))).Dom ∧ w <+: v := by
  induction j with
  | zero => simp [mlLevelTrace]
  | succ j ih =>
    obtain ⟨hpair, hdom⟩ := ih
    simp only [mlLevelTrace]
    cases hst : levelStageWord e k j with
    | none => exact ⟨hpair, hdom⟩
    | some w =>
      have hw_dom : (e.eval (encode (2 * k + 2, w))).Dom := by
        simp only [levelStageWord, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hst
        obtain ⟨⟨_, _⟩, -, ⟨_, hf, rfl⟩⟩ := hst
        exact Part.dom_iff_mem.mpr ⟨_, Code.evaln_sound hf⟩
      obtain ⟨hprop, hnew_pair, hcross⟩ := mlExpand_spec w (mlLevelTrace e k j).1
      refine ⟨List.pairwise_append.mpr ⟨hpair, hnew_pair, hcross⟩, fun v hv => ?_⟩
      rcases List.mem_append.mp hv with hv_seen | hv_new
      · exact hdom v hv_seen
      · exact ⟨w, hw_dom, (hprop v hv_new).1⟩

private theorem mlLevelTrace_covers (e : Code) (x : ℕ → Bool) (k j : ℕ) :
    ∀ i < j, ∀ w, levelStageWord e k i = some w → x ∈ prefixCylinderList w →
      ∃ u ∈ (mlLevelTrace e k j).1, x ∈ prefixCylinderList u := by
  induction j with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ j ih =>
    intro i hi w' hiw' hx
    simp only [mlLevelTrace]
    cases hst : levelStageWord e k j with
    | none =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih i hlt w' hiw' hx
      · simp [hst] at hiw'
    | some w =>
      set seen := (mlLevelTrace e k j).1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · obtain ⟨u, hu_seen, hxu⟩ := ih i hlt w' hiw' hx
        exact ⟨u, List.mem_append_left _ hu_seen, hxu⟩
      · rw [hst, Option.some.injEq] at hiw'
        subst hiw'
        by_cases hex_seen : ∃ u ∈ seen, x ∈ prefixCylinderList u
        · obtain ⟨u, hu_seen, hxu⟩ := hex_seen
          exact ⟨u, List.mem_append_left _ hu_seen, hxu⟩
        · let L := max w.length ((seen.map List.length).foldr max 0)
          let v : List Bool := (List.range L).map x
          have hv_len : v.length = L := by simp [v]
          have hw_le_L : w.length ≤ L := le_max_left _ _
          have hwv : w <+: v := by
            rw [List.prefix_iff_eq_take]
            refine List.ext_getElem (by simp [hv_len, hw_le_L]) fun t ht _ => ?_
            simp only [v, List.getElem_take, List.getElem_map, List.getElem_range]
            exact (mem_prefixCylinderList.mp hx ⟨t, ht⟩).symm
          rcases hwv with ⟨suf, hsuf⟩
          have hsuf_len : suf.length = L - w.length := by
            have := congrArg List.length hsuf
            rw [List.length_append, hv_len] at this
            omega
          have hv_mem : x ∈ prefixCylinderList v :=
            mem_prefixCylinderList.mpr fun idx => by simp [v]
          have hv_new : v ∈ mlExpand w seen := by
            simp only [mlExpand, List.mem_filter, List.mem_map, decide_eq_true_eq, not_exists,
              not_and]
            exact ⟨⟨suf, Cslib.BitString.mem_enumList.mpr hsuf_len, hsuf⟩,
              fun u hu huv => hex_seen ⟨u, hu, prefixCylinderList_subset_of_isPrefix huv hv_mem⟩⟩
          exact ⟨v, List.mem_append_right _ hv_new, hv_mem⟩

private theorem mlLevelTrace_mono (e : Code) (k : ℕ) {m n : ℕ} (hmn : m ≤ n) {v : List Bool}
    (hv : v ∈ (mlLevelTrace e k m).1) : v ∈ (mlLevelTrace e k n).1 := by
  induction hmn with
  | refl => exact hv
  | step _ ih =>
    simp only [mlLevelTrace]
    cases levelStageWord e k _ with
    | none => exact ih
    | some _ => exact List.mem_append_left _ ih

private theorem mlLevelTrace_new_mem (e : Code) (k j : ℕ) {v : List Bool}
    (hv : v ∈ (mlLevelTrace e k (j + 1)).2) : v ∈ (mlLevelTrace e k (j + 1)).1 := by
  simp only [mlLevelTrace] at hv ⊢
  cases hst : levelStageWord e k j with
  | none => simp [hst] at hv
  | some _ =>
    simp only [hst] at hv ⊢
    exact List.mem_append_right _ hv

private theorem mlLevelTrace_disjoint_prev (e : Code) (k j₁ j₂ : ℕ) {v₁ v₂ : List Bool}
    (hlt : j₁ < j₂) (hv₁ : v₁ ∈ (mlLevelTrace e k (j₁ + 1)).2)
    (hv₂ : v₂ ∈ (mlLevelTrace e k (j₂ + 1)).2) : PrefixDisjoint v₁ v₂ := by
  have hv₁_seen : v₁ ∈ (mlLevelTrace e k j₂).1 :=
    mlLevelTrace_mono e k hlt (mlLevelTrace_new_mem e k j₁ hv₁)
  simp only [mlLevelTrace] at hv₂
  cases hst : levelStageWord e k j₂ with
  | none => simp [hst] at hv₂
  | some _ =>
    simp only [hst] at hv₂
    have hpair_j₂ := (mlLevelTrace_pairwise_and_dom e k (j₂ + 1)).1
    simp only [mlLevelTrace, hst] at hpair_j₂
    exact (List.pairwise_append.mp hpair_j₂).2.2 v₁ hv₁_seen v₂ hv₂

private theorem mlLevelTrace_nodup_snd (e : Code) (k j : ℕ) :
    ((mlLevelTrace e k (j + 1)).2).Nodup := by
  simp only [mlLevelTrace]
  cases levelStageWord e k j with
  | none => simp
  | some w =>
    exact ((Cslib.BitString.nodup_enumList _).map (List.append_right_injective w)).filter _

private theorem mlLevelTrace_level_bound (T : MartinLofTest) {e : Code}
    (he : ∀ p : ℕ × List Bool, p.2 ∈ T.cover p.1 ↔ (e.eval (encode p)).Dom)
    (k J : ℕ) (F : Finset (List Bool)) (hF : ∀ v ∈ F, v ∈ (mlLevelTrace e k J).1) :
    (∀ v ∈ F, 2 * k + 2 ≤ v.length) ∧
      ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length ≤ (2 : ℝ)⁻¹ ^ (2 * k + 2) := by
  have htrace := mlLevelTrace_pairwise_and_dom e k J
  have : Std.Symm PrefixDisjoint := ⟨fun _ _ => PrefixDisjoint.symm⟩
  have hdisj : (F : Set (List Bool)).PairwiseDisjoint prefixCylinderList := fun v₁ hv₁ v₂ hv₂ hne =>
    disjoint_prefixCylinderList_of_prefixDisjoint (htrace.1.forall (hF v₁ hv₁) (hF v₂ hv₂) hne)
  have hsub : (⋃ v ∈ F, prefixCylinderList v) ⊆
      ⋃ w ∈ T.cover (2 * k + 2), prefixCylinderList w := by
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain ⟨w, hw_dom, hwv⟩ := htrace.2 v (hF v hv)
    exact (prefixCylinderList_subset_of_isPrefix hwv).trans fun _ hy =>
      Set.mem_iUnion₂.mpr ⟨w, (he (2 * k + 2, w)).mpr hw_dom, hy⟩
  have hmeas_F : ∑ v ∈ F, (2 : ℝ≥0∞)⁻¹ ^ v.length ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) := by
    calc ∑ v ∈ F, (2 : ℝ≥0∞)⁻¹ ^ v.length
      _ = ∑ v ∈ F, Cslib.BitString.coinFlips (prefixCylinderList v) :=
          Finset.sum_congr rfl fun v _ => by rw [coinFlips_prefixCylinderList, ENNReal.inv_pow]
      _ = Cslib.BitString.coinFlips (⋃ v ∈ F, prefixCylinderList v) := by
          rw [measure_biUnion_finset hdisj fun v _ => measurableSet_prefixCylinderList v]
      _ ≤ Cslib.BitString.coinFlips (⋃ w ∈ T.cover (2 * k + 2), prefixCylinderList w) :=
          measure_mono hsub
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) := T.measure_le (2 * k + 2)
  have hlen_ge : ∀ v ∈ F, 2 * k + 2 ≤ v.length := by
    intro v hv
    have hsingle : (2 : ℝ≥0∞)⁻¹ ^ v.length ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 2) :=
      (Finset.single_le_sum (fun _ _ => by positivity) hv).trans hmeas_F
    ennreal_to_real at hsingle
    by_contra! hlt
    have hpow_lt : (2 : ℝ)⁻¹ ^ (2 * k + 2) < (2 : ℝ)⁻¹ ^ v.length :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
    linarith
  exact ⟨hlen_ge, by ennreal_to_real using hmeas_F⟩

private theorem mlReq_decode_of_isSome {e : Code} {k i : ℕ}
    (hk : (decode (α := (ℕ × ℕ) × ℕ) i).get!.1.1 = k)
    (hsome : (mlReq e i).isSome) :
    ∃ j idx v,
      decode (α := (ℕ × ℕ) × ℕ) i = some ((k, j), idx) ∧
      (mlLevelTrace e k (j + 1)).2[idx]? = some v ∧
      mlReq e i = some (v.length - k, v) := by
  cases hdec : decode (α := (ℕ × ℕ) × ℕ) i with
  | none =>
    rw [mlReq, hdec] at hsome
    simp at hsome
  | some kji =>
    rcases kji with ⟨⟨k', j⟩, idx⟩
    have hk' : k' = k := by
      rw [hdec] at hk
      exact hk
    subst hk'
    rw [mlReq, hdec] at hsome
    simp only [Option.bind_some, Option.isSome_map] at hsome
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨j, idx, v, rfl, hv, ?_⟩
    dsimp only [mlReq]
    rw [hdec, Option.bind_some, hv]
    rfl

private theorem mlReq_word_inj {e : Code} {k i₁ i₂ ℓ₁ ℓ₂ : ℕ} {v : List Bool}
    (hk₁ : (decode (α := (ℕ × ℕ) × ℕ) i₁).get!.1.1 = k)
    (hk₂ : (decode (α := (ℕ × ℕ) × ℕ) i₂).get!.1.1 = k)
    (hml₁ : mlReq e i₁ = some (ℓ₁, v)) (hml₂ : mlReq e i₂ = some (ℓ₂, v)) : i₁ = i₂ := by
  obtain ⟨j₁, idx₁, v₁, hdec₁, hv₁, hml₁'⟩ :=
    mlReq_decode_of_isSome hk₁ (Option.isSome_iff_exists.mpr ⟨_, hml₁⟩)
  obtain ⟨j₂, idx₂, v₂, hdec₂, hv₂, hml₂'⟩ :=
    mlReq_decode_of_isSome hk₂ (Option.isSome_iff_exists.mpr ⟨_, hml₂⟩)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hml₁'.symm.trans hml₁))
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hml₂'.symm.trans hml₂))
  have hj_eq : j₁ = j₂ := by
    clear hdec₁ hdec₂
    by_contra hjne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂ idx₁ idx₂
    · exact this (j₁ := j₂) (j₂ := j₁) (idx₁ := idx₂) (idx₂ := idx₁) hv₁ hv₂ (Ne.symm hjne)
        (by omega)
    exact (mlLevelTrace_disjoint_prev e k j₁ j₂ hlt
      (List.mem_of_getElem? hv₁) (List.mem_of_getElem? hv₂)).1 List.prefix_rfl
  subst hj_eq
  have hidx_eq : idx₁ = idx₂ :=
    ((mlLevelTrace_nodup_snd e k j₁).getElem_inj_iff).mp <|
      (List.getElem?_eq_some_iff.mp hv₁).2.trans (List.getElem?_eq_some_iff.mp hv₂).2.symm
  subst hidx_eq
  have hof : ofNat ((ℕ × ℕ) × ℕ) i₁ = ofNat ((ℕ × ℕ) × ℕ) i₂ :=
    Option.some.inj <| (Denumerable.decode_eq_ofNat _ i₁).symm.trans <|
      hdec₁.trans <| hdec₂.symm.trans (Denumerable.decode_eq_ofNat _ i₂)
  simpa only [Denumerable.encode_ofNat] using congrArg encode hof

private theorem mlReq_fiber_sum_le (T : MartinLofTest) {e : Code}
    (he : ∀ p : ℕ × List Bool, p.2 ∈ T.cover p.1 ↔ (e.eval (encode p)).Dom) (n k : ℕ) :
    ∑ i ∈ (Finset.range n).filter (fun i => (decode (α := (ℕ × ℕ) × ℕ) i).get!.1.1 = k),
      (match mlReq e i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤
      (2 : ℝ)⁻¹ ^ (k + 2) := by
  let kOf : ℕ → ℕ := fun i => (decode (α := (ℕ × ℕ) × ℕ) i).get!.1.1
  let jOf : ℕ → ℕ := fun i => (decode (α := (ℕ × ℕ) × ℕ) i).get!.1.2
  let wordOf : ℕ → List Bool := fun i =>
    match mlReq e i with | Option.none => [] | some (_, v) => v
  let s := ((Finset.range n).filter (fun i => kOf i = k)).filter (fun i => (mlReq e i).isSome)
  have hs_eq :
      ∑ i ∈ (Finset.range n).filter (fun i => kOf i = k),
        (match mlReq e i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) =
        ∑ i ∈ s, (2 : ℝ)⁻¹ ^ ((wordOf i).length - k) := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => by
      have hnot : ¬ (mlReq e i).isSome := fun hs => hni (Finset.mem_filter.mpr ⟨hi, hs⟩)
      rw [Option.not_isSome_iff_eq_none.mp hnot]]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_, _, _, _, _, hml⟩ := mlReq_decode_of_isSome
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mp hi).2
    simp [wordOf, hml]
  rw [hs_eq]
  let J : ℕ := s.sup jOf + 1
  let F := s.image wordOf
  have hF_sub : ∀ v ∈ F, v ∈ (mlLevelTrace e k J).1 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j', _, v', hdec, hv', hml⟩ := mlReq_decode_of_isSome
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mp hi).2
    have hj_le : j' + 1 ≤ J := Nat.succ_le_succ <| by
      have hle := Finset.le_sup (f := jOf) hi
      dsimp only [jOf] at hle
      rw [hdec] at hle
      exact hle
    simpa [wordOf, hml] using
      mlLevelTrace_mono e k hj_le (mlLevelTrace_new_mem e k j' (List.mem_of_getElem? hv'))
  have hinj : Set.InjOn wordOf (s : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heqw
    have h₁ := Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)
    have h₂ := Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)
    obtain ⟨⟨_, v₁⟩, hml₁⟩ := Option.isSome_iff_exists.mp h₁.2
    obtain ⟨⟨_, v₂⟩, hml₂⟩ := Option.isSome_iff_exists.mp h₂.2
    simp only [wordOf, hml₁, hml₂] at heqw
    subst heqw
    exact mlReq_word_inj (Finset.mem_filter.mp h₁.1).2 (Finset.mem_filter.mp h₂.1).2 hml₁ hml₂
  obtain ⟨hlen_ge, hF_sum⟩ := mlLevelTrace_level_bound T he k J F hF_sub
  calc ∑ i ∈ s, (2 : ℝ)⁻¹ ^ ((wordOf i).length - k)
    _ = ∑ v ∈ F, (2 : ℝ)⁻¹ ^ (v.length - k) :=
        (Finset.sum_image (f := fun v : List Bool => (2 : ℝ)⁻¹ ^ (v.length - k))
          fun _ hi₁ _ hi₂ => hinj hi₁ hi₂).symm
    _ = ∑ v ∈ F, (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ v.length :=
        Finset.sum_congr rfl fun v hv => by
          rw [pow_sub₀ _ (by positivity) (le_trans (by omega) (hlen_ge v hv)), ← inv_pow, inv_inv,
            mul_comm]
    _ = (2 : ℝ) ^ k * ∑ v ∈ F, (2 : ℝ)⁻¹ ^ v.length := by rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (2 * k + 2) := by gcongr
    _ = (2 : ℝ)⁻¹ ^ (k + 2) := by
        rw [show 2 * k + 2 = k + (k + 2) by omega, pow_add, ← mul_assoc, inv_pow,
          mul_inv_cancel₀ (by positivity), one_mul]

private theorem mlReq_sum_le_one (T : MartinLofTest) {e : Code}
    (he : ∀ p : ℕ × List Bool, p.2 ∈ T.cover p.1 ↔ (e.eval (encode p)).Dom) (n : ℕ) :
    ∑ i ∈ Finset.range n,
      (match mlReq e i with | Option.none => (0 : ℝ) | some (ℓ, _) => (2 : ℝ)⁻¹ ^ ℓ) ≤ 1 := by
  let kOf : ℕ → ℕ := fun i => (decode (α := (ℕ × ℕ) × ℕ) i).get!.1.1
  let K : ℕ := (Finset.range n).sup kOf + 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := kOf) (t := Finset.range K)
    (fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi)))]
  have hgeom : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 2) ≤ 1 := by
    have hsum2 : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ k ≤ 2 := by
      simpa only [one_div] using
        (summable_geometric_two.sum_le_tsum (Finset.range K) fun _ _ => by positivity).trans_eq
          tsum_geometric_two
    have hmul4 : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 2) =
        (4 : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring
    linarith
  exact (Finset.sum_le_sum fun k _ => mlReq_fiber_sum_le T he n k).trans hgeom

private theorem mem_mlLevelTrace_exists_emit (e : Code) (k : ℕ) :
    ∀ N : ℕ, ∀ {u : List Bool}, u ∈ (mlLevelTrace e k N).1 →
      ∃ j < N, u ∈ (mlLevelTrace e k (j + 1)).2 := by
  intro N
  induction N with
  | zero => simp [mlLevelTrace]
  | succ m ihm =>
    intro u hu
    simp only [mlLevelTrace] at hu
    cases hst : levelStageWord e k m with
    | none =>
      rw [hst] at hu
      obtain ⟨j, hj, hju⟩ := ihm hu
      exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
    | some _ =>
      rw [hst] at hu
      rcases List.mem_append.mp hu with hseen | hnew
      · obtain ⟨j, hj, hju⟩ := ihm hseen
        exact ⟨j, Nat.lt_succ_of_lt hj, hju⟩
      · exact ⟨m, Nat.lt_succ_self _, by simp [mlLevelTrace, hst, hnew]⟩

/-- **Incompressibility implies Martin-Löf randomness**: any tape `x : ℕ → Bool` whose initial
segments are incompressible (`n ≤ K(x ↾ n) + c`) passes every `MartinLofTest`. -/
theorem isMartinLofRandom_of_le_complexity {x : ℕ → Bool}
    (hincomp : ∃ c : ℕ, ∀ n : ℕ,
      n ≤ DescriptionMethod.universalPrefixBits.complexity
        (List.ofFn fun i : Fin n => x i) + c) :
    IsMartinLofRandom x := by
  obtain ⟨c, hc⟩ := hincomp
  intro T
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp T.re
  obtain ⟨C, hC⟩ :=
    DescriptionMethod.minorizesPrefixPartrec_universalPrefixBits.kraftChaitin_of_sum_le_one
      (primrec_mlReq e).to_comp fun n =>
        le_of_eq_of_le
          (Finset.sum_congr rfl fun i _ => by cases mlReq e i <;> rfl)
          (mlReq_sum_le_one T he n)
  let k : ℕ := c + C + 1
  by_contra! hfail
  obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hfail (2 * k + 2))
  obtain ⟨y₀, hy₀⟩ := Part.dom_iff_mem.mp ((he (2 * k + 2, w)).mp hw)
  obtain ⟨f₀, hf₀⟩ := Code.evaln_complete.mp hy₀
  let j₀ : ℕ := encode (w, f₀)
  have hj₀ : levelStageWord e k j₀ = some w := by
    dsimp only [levelStageWord, j₀]
    rw [encodek, Option.bind_some, Option.map_eq_some_iff]
    exact ⟨y₀, Option.mem_def.mp hf₀, rfl⟩
  obtain ⟨u, hu_seen, hxu⟩ :=
    mlLevelTrace_covers e x k (j₀ + 1) j₀ (Nat.lt_succ_self _) w hj₀ hxw
  obtain ⟨j, -, hj_mem⟩ := mem_mlLevelTrace_exists_emit e k (j₀ + 1) hu_seen
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj_mem
  have hreq_eq : mlReq e (encode ((k, j), idx)) = some (u.length - k, u) := by
    dsimp only [mlReq]
    rw [encodek, Option.bind_some, Option.map_eq_some_iff]
    exact ⟨u, List.getElem?_eq_some_iff.mpr ⟨hidx_lt, hidx_eq⟩, rfl⟩
  have hK_ub_nat : DescriptionMethod.universalPrefixBits.complexity u ≤ (u.length - k) + C :=
    DescriptionMethod.complexity_le_of_ecomplexity_le
      (mod_cast hC (encode ((k, j), idx)) (u.length - k) u hreq_eq)
  have hu_eq : u = List.ofFn fun i : Fin u.length => x i := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simpa using (mem_prefixCylinderList.mp hxu ⟨i, hi⟩).symm
  have hK_lb := hc u.length
  rw [← hu_eq] at hK_lb
  have hlen_u : 2 * k + 2 ≤ u.length :=
    (mlLevelTrace_level_bound T he k (j₀ + 1) {u} fun _ hv => by
      simpa using (Finset.mem_singleton.mp hv) ▸ hu_seen).1 u
      (Finset.mem_singleton_self u)
  omega

/-- **Chaitin's `Ω` is Martin-Löf random** [LiVitanyi2019, ShenUspenskyVereshchagin2017]. -/
theorem isMartinLofRandom_chaitinOmega :
    IsMartinLofRandom
      (realBit (DescriptionMethod.chaitinOmega DescriptionMethod.universalPrefix)) := by
  refine isMartinLofRandom_of_le_complexity ?_
  obtain ⟨c, hc⟩ := DescriptionMethod.exists_le_complexity_realPrefix_chaitinOmega
  refine ⟨c, fun n => ?_⟩
  have heq : (List.ofFn fun i : Fin n =>
      realBit (DescriptionMethod.chaitinOmega DescriptionMethod.universalPrefix) i) =
      realPrefix (DescriptionMethod.chaitinOmega DescriptionMethod.universalPrefix) n :=
    List.ext_getElem (by simp) fun _ _ hi2 => by simp [getElem_realPrefix hi2]
  rw [heq]
  exact hc n

end Cslib.Kolmogorov
