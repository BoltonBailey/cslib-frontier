/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.GreedySlotScore
public import CslibFrontier.Foundations.Combinatorics.PacketPacking
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.Fold

/-!
# Native packet packing algorithm and semantic correctness (Lemma D.3)

Concrete list- and natural-number definitions for the bipartite packet packing of Lemma D.3 of
[OpenAI2026ETH] (§D.4.2, pp. 58–59) and exact correctness bridges to
`CslibFrontier.Foundations.Combinatorics.PacketPacking`, supporting
`CslibFrontier.Computability.PolyTime.PacketPacking`:

* **Label pass**: `WordParams`, `LabelParams`, `cappedLength`, `bestLabel`, `labelStep`,
  `labelSlots`, `labelPass`, `labelWords`, with `labelPass_eq` and `labelWords_eq` bridging to
  `partialLabels`, `rowLabels`, and `colLabels` in the active regime `0 < r ∧ r ^ a ≤ m`, and
  `labelPass_eq_of_not_active` / `labelWords_eq_of_not_active` characterizing the clamped regime.
* **Packets and slots**: `edgeWordPairs`, `classIndices`, `maxLoadOf`, `numPacketsOf`, `slotOf`,
  `packetOf`, `packingOfWords`, `nativePacking`, and `packetSymbols`, with `packingOfWords_eq`,
  `packetSymbols_eq`, `nativePacking_eq`, and `numPackets_nativePacking_mul_le`.

## References

* [OpenAI2026ETH], Appendix D.4.2, Lemma D.3 and its proof, pp. 58–59.
-/

public section

namespace Cslib.PacketPacking

open Finset Cslib.BalancedSchedules Cslib.GenericRAM Turing.MultiTapeTM
open scoped Cslib.BalancedSchedules

/-! ### The label pass -/

/-- Label-word parameters `(wordLen, alphabet)`: label word length `a` in unary and alphabet size
`r` in binary. -/
structure WordParams where
  /-- Label word length `a` (encoded in unary). -/
  wordLen : ℕ
  /-- Label alphabet size `r` (encoded in binary). -/
  alphabet : ℕ
  deriving DecidableEq

/-- Parameters of the label pass: label-word parameters `(wordLen, alphabet)` and the bipartite
incidences `(column, row)`. The pass operates in the active regime when
`0 < alphabet ∧ alphabet ^ wordLen ≤ incidences.length`, and clamps the streamed word length to `0`
via `cappedLength` otherwise. -/
structure LabelParams extends WordParams where
  /-- Bipartite incidence list `(column, row)` (encoded in binary). -/
  incidences : List (ℕ × ℕ)
  deriving DecidableEq

/-- The label length that the selector streams: `a` in the active regime `0 < r ∧ r ^ a ≤ m`
(nonempty alphabet and at most `m` candidates), and `0` otherwise. -/
@[expose] def cappedLength (a r m : ℕ) : ℕ := if 0 < r ∧ r ^ a ≤ m then a else 0

/-- With word length `0`, `cappedLength` is `0`. -/
@[simp, scoped grind =] theorem cappedLength_zero_left (r m : ℕ) : cappedLength 0 r m = 0 := by
  simp only [cappedLength, ite_self]

/-- With an empty alphabet (`r = 0`), `cappedLength` clamps to `0` even when `0 ^ a = 0 ≤ m`. -/
@[simp, scoped grind =] theorem cappedLength_zero_base (a m : ℕ) : cappedLength a 0 m = 0 := by
  simp only [cappedLength, lt_self_iff_false, false_and, ↓reduceIte]

/-- With zero edges (`m = 0`), `cappedLength` clamps to `0`. -/
@[simp, scoped grind =] theorem cappedLength_zero_right (a r : ℕ) : cappedLength a r 0 = 0 := by
  unfold cappedLength
  split_ifs with h
  · exact absurd (Nat.pow_pos (n := a) h.1) (not_lt.mpr h.2)
  · rfl

/-- In the active regime `0 < r` and `r ^ a ≤ m`, `cappedLength` preserves `a`. -/
@[simp, scoped grind =] theorem cappedLength_of_pos_le {a r m : ℕ} (hr : 0 < r) (hK : r ^ a ≤ m) :
    cappedLength a r m = a :=
  ite_eq_left ⟨hr, hK⟩

/-- Outside the candidate budget (`m < r ^ a`), `cappedLength` clamps to `0`. -/
@[simp, scoped grind =] theorem cappedLength_of_gt {a r m : ℕ} (hgt : m < r ^ a) :
    cappedLength a r m = 0 :=
  ite_eq_right fun h => absurd h.2 (not_le.mpr hgt)

/-- `cappedLength` never exceeds the requested word length `a`. -/
theorem cappedLength_le (a r m : ℕ) : cappedLength a r m ≤ a := by
  unfold cappedLength
  split_ifs <;> omega

scoped grind_pattern cappedLength_le => cappedLength a r m

/-- The candidate count streamed under `cappedLength` is at most `max m 1` (`≤ m` in the active
regime, and `1` when clamped to length `0`). -/
theorem pow_cappedLength_le (a r m : ℕ) : r ^ cappedLength a r m ≤ max m 1 := by
  unfold cappedLength
  split_ifs with h
  · exact h.2.trans (le_max_left _ _)
  · rw [pow_zero]
    exact le_max_right _ _

scoped grind_pattern pow_cappedLength_le => r ^ cappedLength a r m

/-- The label of a slot chosen by the conditional expectation of the incidence potential:
`streamBestSlotLabel` with no group term (zero variables) and unit weight, over the capped label
length (`a` in the active regime `0 < r ∧ r ^ a ≤ p.incidences.length`, and `0` otherwise). -/
@[expose] def bestLabel (p : LabelParams) (words : PartialSchedules) (slot : Bool × ℕ) : List ℕ :=
  streamBestSlotLabel 0 (cappedLength p.wordLen p.alphabet p.incidences.length) p.alphabet 1
    p.incidences words slot

/-- Every word returned by `bestLabel` has length `cappedLength p.wordLen p.alphabet
p.incidences.length`. -/
@[simp, scoped grind =]
theorem length_bestLabel (p : LabelParams) (words : PartialSchedules) (slot : Bool × ℕ) :
    (bestLabel p words slot).length = cappedLength p.wordLen p.alphabet p.incidences.length :=
  length_streamBestSlotLabel 0 _ p.alphabet 1 p.incidences words slot

/-- Every digit of `bestLabel` is strictly below `p.alphabet`, including at `p.alphabet = 0` where
`cappedLength` clamps the word to `[]`. -/
theorem mem_bestLabel_lt {p : LabelParams} {words : PartialSchedules} {slot : Bool × ℕ} {x : ℕ}
    (hx : x ∈ bestLabel p words slot) : x < p.alphabet := by
  rcases Nat.eq_zero_or_pos p.alphabet with h0 | hr
  · have hlen : (bestLabel p words slot).length = 0 := by
      simp only [length_bestLabel, h0, cappedLength_zero_base]
    exact absurd (List.eq_nil_of_length_eq_zero hlen ▸ hx) List.not_mem_nil
  · exact mem_streamBestSlotLabel_lt hr 0 _ 1 p.incidences words slot hx

/-- One step of the pass: a slot without a word gets `bestLabel`. -/
@[expose] def labelStep (p : LabelParams) (words : PartialSchedules) (slot : Bool × ℕ) :
    PartialSchedules :=
  if (readSlotSchedule slot words).isSome then words
  else updateSlotSchedules slot (some (bestLabel p words slot)) words

/-- The slots of the pass: the rows `(false, v)`, then the columns `(true, w)`. -/
@[expose] def labelSlots (nR nC : ℕ) : List (Bool × ℕ) :=
  (List.range nR).map (fun v => (false, v)) ++ (List.range nC).map fun w => (true, w)

/-- **The label pass** on `nR` rows and `nC` columns, with the edges given as `(row, column)`
pairs. -/
@[expose] def labelPass (nR nC a r : ℕ) (edges : List (ℕ × ℕ)) : PartialSchedules :=
  (labelSlots nR nC).foldl (labelStep ⟨⟨a, r⟩, edges.map Prod.swap⟩)
    ⟨List.replicate nR none, List.replicate nC none⟩

/-- **The row and column words**: the pass, with the capped-length zero word where none was fixed.
In the active regime `0 < r ∧ r ^ a ≤ edges.length`, every word has length `a` with digits below
`r`; outside it (`r = 0` or `edges.length < r ^ a`), `cappedLength` clamps to `0` and every word
is `[]` (`labelWords_eq_of_not_active`). -/
@[expose] def labelWords (nR nC a r : ℕ) (edges : List (ℕ × ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let len := cappedLength a r edges.length
  ((labelPass nR nC a r edges).varSched.map (·.getD (List.replicate len 0)),
    (labelPass nR nC a r edges).facSched.map (·.getD (List.replicate len 0)))

/-- Outside the active regime (`r = 0` or `edges.length < r ^ a`), `labelPass` assigns every row
and column slot `some []`. -/
theorem labelPass_eq_of_not_active {nR nC a r : ℕ} {edges : List (ℕ × ℕ)}
    (h : ¬ (0 < r ∧ r ^ a ≤ edges.length)) :
    labelPass nR nC a r edges = ⟨List.replicate nR (some []), List.replicate nC (some [])⟩ := by
  set p : LabelParams := ⟨⟨a, r⟩, edges.map Prod.swap⟩
  have hcap : cappedLength p.wordLen p.alphabet p.incidences.length = 0 := by
    simp only [p, List.length_map]
    exact ite_eq_right h
  have hbest (words : PartialSchedules) (slot : Bool × ℕ) : bestLabel p words slot = [] :=
    List.eq_nil_of_length_eq_zero (by rw [length_bestLabel, hcap])
  let mk (isCol : Bool) (l other : List (Option (List ℕ))) : PartialSchedules :=
    if isCol then ⟨other, l⟩ else ⟨l, other⟩
  have hread (isCol : Bool) (k : ℕ) (l other : List (Option (List ℕ))) :
      readSlotSchedule (isCol, k) (mk isCol l other) = l.getD k none := by
    cases isCol <;> rfl
  have hupd (isCol : Bool) (k : ℕ) (v : Option (List ℕ)) (l other : List (Option (List ℕ))) :
      updateSlotSchedules (isCol, k) v (mk isCol l other) = mk isCol (l.set k v) other := by
    cases isCol <;> rfl
  have hside (isCol : Bool) (n : ℕ) (other : List (Option (List ℕ))) : ∀ k ≤ n,
      ((List.range k).map fun i => (isCol, i)).foldl (labelStep p)
        (mk isCol (List.replicate n none) other) =
        mk isCol (List.replicate k (some []) ++ List.replicate (n - k) none) other := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        ih (Nat.le_of_succ_le hk), List.foldl_cons, List.foldl_nil]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, List.replicate_succ]
      simp only [labelStep, hread, hupd, hbest]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp : (List.replicate k (some [])).length ≤ k),
        List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.set_append,
        List.length_replicate, lt_self_iff_false, Nat.sub_self, List.set_cons_zero,
        List.replicate_succ', List.append_assoc, List.singleton_append]
  have hrows := hside false nR (List.replicate nC none) nR le_rfl
  have hcols := hside true nC (List.replicate nR (some [])) nC le_rfl
  simp only [mk, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.replicate_zero,
    List.append_nil] at hrows hcols
  rw [labelPass, labelSlots, List.foldl_append, hrows, hcols]

/-- Outside the active regime (`r = 0` or `edges.length < r ^ a`), `labelWords` returns empty
words for every row and column. -/
theorem labelWords_eq_of_not_active {nR nC a r : ℕ} {edges : List (ℕ × ℕ)}
    (h : ¬ (0 < r ∧ r ^ a ≤ edges.length)) :
    labelWords nR nC a r edges = (List.replicate nR [], List.replicate nC []) := by
  simp only [labelWords, labelPass_eq_of_not_active h, List.map_replicate, Option.getD_some]

/-! ### Correctness of the label pass -/

/-- The words `[r]^a` with digits in base `r`, in the radix order of the selector. -/
theorem labelCandidates_eq {r : ℕ} (hr : 1 ≤ r) (a : ℕ) :
    labelCandidates a r =
      (List.range (r ^ a)).map fun j => wordToSchedule hr a (decodeLabelWord r a j) := by
  apply List.ext_getElem (by simp [labelCandidates])
  intro j h₁ h₂
  simp only [labelCandidates, List.getElem_map, List.getElem_finRange, List.getElem_range]
  exact (wordToSchedule_decodeLabelWord_eq_finFunctionFinEquiv_symm hr a ⟨j, by simpa
    [labelCandidates] using h₁⟩).symm

/-- The enumeration of `Fin n` lists `0, …, n - 1`. -/
theorem toList_fin (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n := by
  change (List.finRange (List.finRange n).dedup.length).map (List.finRange n).dedup.get = _
  rw [List.map_get_finRange, (List.nodup_finRange n).dedup]

/-- The second inequality of (D.6), `L D ≤ M`, implies that there are at most `M` candidate
labels. -/
theorem pow_le_card_of_packing {a r M : ℕ} (hr : 1 ≤ r) (hL : 2 ^ a * r ^ (2 * a) ≤ M) :
    r ^ a ≤ M :=
  (Nat.pow_le_pow_right hr (by omega)).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans
    hL)

/-- The first minimizer of a score over `0, …, K - 1` is the argmin. -/
private theorem argmin_map_range {α : Type} (g : ℕ → α) (f : α → ℚ) {K jStar : ℕ}
    (hle : ∀ j < K, f (g jStar) ≤ f (g j)) (hlt : ∀ j < jStar, f (g jStar) < f (g j))
    (hj : jStar < K) : ((List.range K).map g).argmin f = some (g jStar) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.argmin_concat]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [ih (fun j hj => hle j (Nat.lt_succ_of_lt hj)) hj']
      have : ¬ f (g K) < f (g jStar) := not_lt.mpr (hle K (Nat.lt_succ_self K))
      simp only [this, ↓reduceIte]
    · cases harg : ((List.range jStar).map g).argmin f with
      | none => rfl
      | some c =>
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.argmin_mem harg)
        have := hlt j (List.mem_range.mp hj)
        simp only [this, ↓reduceIte]

/-- With zero variables and unit weight, the joint score of the selector is the cleared incidence
potential scaled by `r`, so it orders the candidates as `partialIncidencePotential` does. -/
theorem clearedJointScore_zero_one {E nC nR a r : ℕ} (hr : 1 ≤ r) (hE : 0 < E)
    (edge : Fin E → Fin nC × Fin nR) (rows : Fin nR → Option (Fin a → Fin r))
    (cols : Fin nC → Option (Fin a → Fin r)) :
    (clearedJointScore 0 a r 1 (edgesOfFin edge) (partialScheduleListOfFin rows)
      (partialScheduleListOfFin cols) : ℚ) =
      ((r : ℚ) * ((r ^ a : ℕ) : ℚ) ^ 2) * partialIncidencePotential edge rows cols := by
  have h := clearedIncidencePotential_eq_mul hr edge rows cols
  simp only [clearedJointScore, length_edgesOfFin, Nat.mul_one, Nat.mul_zero, hE.ne',
    ↓reduceIte, Nat.add_zero, max_eq_right (Nat.zero_le 1), Nat.cast_mul, h]
  ring

/-- Two scores that are the same positive multiple of two rationals compare as they do. -/
private theorem cast_le_lt_iff {s₁ s₂ : ℕ} {f₁ f₂ c : ℚ} (hc : 0 < c) (h₁ : (s₁ : ℚ) = c * f₁)
    (h₂ : (s₂ : ℚ) = c * f₂) : (s₁ ≤ s₂ ↔ f₁ ≤ f₂) ∧ (s₁ < s₂ ↔ f₁ < f₂) := by
  rw [← Nat.cast_le (α := ℚ), ← Nat.cast_lt (α := ℚ), h₁, h₂]
  exact ⟨mul_le_mul_iff_right₀ hc, mul_lt_mul_iff_right₀ hc⟩

section Bridge

variable {m nR nC a r : ℕ} [NeZero r] (rowOf : Fin m → Fin nR) (colOf : Fin m → Fin nC)

/-- Partial labels on `Fin` vertices as lists of words. -/
@[expose] def toWords
    (assigned : (Fin nR → Option (Fin a → Fin r)) × (Fin nC → Option (Fin a → Fin r))) :
    PartialSchedules :=
  ⟨partialScheduleListOfFin assigned.1, partialScheduleListOfFin assigned.2⟩

/-- A row or column of `Fin` vertices as a slot of the pass. -/
@[expose] def slotPair : Fin nR ⊕ Fin nC → Bool × ℕ
  | .inl v => (false, v)
  | .inr w => (true, w)

include rowOf colOf in
/-- **One step of the pass** is one step of `greedyLabelPassBy` for the incidence potential,
in the active regime `0 < r` (`[NeZero r]`) and `r ^ a ≤ m`. -/
theorem labelStep_toWords (hK : r ^ a ≤ m)
    (assigned : (Fin nR → Option (Fin a → Fin r)) × (Fin nC → Option (Fin a → Fin r)))
    (s : Fin nR ⊕ Fin nC) :
    labelStep ⟨⟨a, r⟩, edgesOfFin fun e => (colOf e, rowOf e)⟩ (toWords assigned) (slotPair s) =
      toWords (greedyLabelStepBy (partialIncidencePotential fun e => (colOf e, rowOf e))
        (labelCandidates a r) assigned s) := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hpos : 0 < r ^ a := Nat.pow_pos hr
  have hm : 0 < m := hpos.trans_le hK
  set edges := edgesOfFin fun e => (colOf e, rowOf e)
  have hcap : cappedLength a r edges.length = a := by
    simp only [edges, length_edgesOfFin, cappedLength_of_pos_le hr hK]
  have hc : (0 : ℚ) < (r : ℚ) * ((r ^ a : ℕ) : ℚ) ^ 2 := by
    have : (0 : ℚ) < r := by exact_mod_cast hr
    have : (0 : ℚ) < ((r ^ a : ℕ) : ℚ) := by exact_mod_cast hpos
    positivity
  obtain ⟨jStar, hj, hw, hle, hlt⟩ :=
    exists_min_index_streamBestSlotLabel 0 a r 1 edges (toWords assigned) (slotPair s) hpos
  have hset (k : ℕ) {N : ℕ} (labels : Fin N → Option (Fin a → Fin r)) (i : Fin N) :=
    set_partialScheduleListOfFin (hr := hr) labels i (decodeLabelWord r a k)
      (length_decodeLabelWord r a k) (fun _ hx => mem_decodeLabelWord_lt hr hx)
  have harg (f : (Fin a → Fin r) → ℚ)
      (hscore : ∀ k, (candidateSlotScore 0 a r 1 edges (toWords assigned) (slotPair s) k : ℚ) =
        ((r : ℚ) * ((r ^ a : ℕ) : ℚ) ^ 2) * f (wordToSchedule hr a (decodeLabelWord r a k))) :
      (labelCandidates a r).argmin f =
        some (wordToSchedule hr a (decodeLabelWord r a jStar)) := by
    rw [labelCandidates_eq hr]
    exact argmin_map_range _ _
      (fun j hj' => (cast_le_lt_iff hc (hscore jStar) (hscore j)).1.mp (hle j hj'))
      (fun j hj' => (cast_le_lt_iff hc (hscore jStar) (hscore j)).2.mp (hlt j hj')) hj
  rcases s with v | w
  · simp only [slotPair, toWords] at hw
    cases hv : assigned.1 v <;>
      simp only [labelStep, slotPair, toWords, readSlotSchedule_false,
        getD_partialScheduleListOfFin, hv,
        Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, greedyLabelStepBy, bestLabel, hcap, hw,
        updateSlotSchedules_false]
    rw [harg _ fun k => by
        simp only [slotPair, candidateSlotScore, toWords, updateSlotSchedules_false,
          hset k assigned.1 v]
        exact clearedJointScore_zero_one hr hm _ _ _,
      hset jStar assigned.1 v]
  · simp only [slotPair, toWords] at hw
    cases hw' : assigned.2 w <;>
      simp only [labelStep, slotPair, toWords, readSlotSchedule_true,
        getD_partialScheduleListOfFin, hw',
        Option.map_some, Option.map_none, Option.isSome_some, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, greedyLabelStepBy, bestLabel, hcap, hw,
        updateSlotSchedules_true]
    rw [harg _ fun k => by
        simp only [slotPair, candidateSlotScore, toWords, updateSlotSchedules_true,
          hset k assigned.2 w]
        exact clearedJointScore_zero_one hr hm _ _ _,
      hset jStar assigned.2 w]

/-- The edges of `rowOf` and `colOf` as `(row, column)` pairs. -/
@[expose] def edgeList : List (ℕ × ℕ) := List.ofFn fun e => ((rowOf e : ℕ), (colOf e : ℕ))

/-- **The pass computes `partialLabels`** in the active regime `0 < r` (`[NeZero r]`) and
`r ^ a ≤ m`. -/
theorem labelPass_eq (hK : r ^ a ≤ m) :
    labelPass nR nC a r (edgeList rowOf colOf) = toWords (partialLabels rowOf colOf a r) := by
  have hedges : (edgeList rowOf colOf).map Prod.swap = edgesOfFin fun e => (colOf e, rowOf e) := by
    simp only [edgeList, edgesOfFin, List.map_ofFn, Function.comp_def, Prod.swap_prod_mk]
  have hslots : labelSlots nR nC =
      ((FinEnum.toList (Fin nR)).map Sum.inl ++ (FinEnum.toList (Fin nC)).map Sum.inr).map
        slotPair := by
    simp only [labelSlots, toList_fin, List.map_append, List.map_map, Function.comp_def, slotPair,
      ← List.map_coe_finRange_eq_range (n := nR), ← List.map_coe_finRange_eq_range (n := nC)]
  have hinit : (⟨List.replicate nR (none : Option (List ℕ)), List.replicate nC none⟩ :
      PartialSchedules) =
      toWords ((fun _ => none, fun _ => none) :
        (Fin nR → Option (Fin a → Fin r)) × (Fin nC → Option (Fin a → Fin r))) := by
    simp only [toWords, partialScheduleListOfFin_const_none]
  rw [labelPass, hedges, hslots, List.foldl_map, hinit, partialLabels, greedyLabelPassBy]
  exact List.foldl_hom _ fun assigned s => labelStep_toWords rowOf colOf hK assigned s

/-- **The words are `rowLabels` and `colLabels`** in the active regime `0 < r` (`[NeZero r]`) and
`r ^ a ≤ m`. -/
theorem labelWords_eq (hK : r ^ a ≤ m) :
    labelWords nR nC a r (edgeList rowOf colOf) =
      (List.ofFn fun v => scheduleToWord (rowLabels rowOf colOf a r v),
        List.ofFn fun w => scheduleToWord (colLabels rowOf colOf a r w)) := by
  have hcap : cappedLength a r (edgeList rowOf colOf).length = a := by
    simp only [edgeList, List.length_ofFn, cappedLength_of_pos_le (NeZero.pos r) hK]
  have hzero : scheduleToWord (fun _ : Fin a => (0 : Fin r)) = List.replicate a 0 := by
    simp only [scheduleToWord, Fin.val_zero, List.ofFn_const]
  have hget {N : ℕ} (labels : Fin N → Option (Fin a → Fin r)) :
      (partialScheduleListOfFin labels).map (·.getD (List.replicate a 0)) =
        List.ofFn fun v => scheduleToWord (completeLabels labels (fun _ _ => 0) v) := by
    simp only [partialScheduleListOfFin, List.map_ofFn, Function.comp_def, completeLabels]
    congr 1 with v : 1
    cases labels v <;> simp only [Option.map_none, Option.getD_none, Option.map_some,
      Option.getD_some, hzero]
  simp only [labelWords, hcap, labelPass_eq rowOf colOf hK, toWords, hget, rowLabels, colLabels]

end Bridge

/-! ### Packets and slots -/

/-- The pairs of words at the two ends of the `(row, column)` edges. -/
@[expose] def edgeWordPairs (rowWords colWords : List (List ℕ)) (edges : List (ℕ × ℕ)) :
    List (List ℕ × List ℕ) :=
  edges.map fun e => (rowWords.getD e.1 [], colWords.getD e.2 [])

/-- The number of each edge within its class: how many earlier edges have the same pair of
words. -/
@[expose] def classIndices (pairs : List (List ℕ × List ℕ)) : List ℕ :=
  (List.range pairs.length).map fun i =>
    (List.range i).countP fun j => decide (pairs.getD j ([], []) = pairs.getD i ([], []))

/-- The largest class size: one more than the largest class number, or zero without edges. -/
@[expose] def maxLoadOf (indices : List ℕ) : ℕ :=
  (indices.map (· + 1)).foldl max 0

/-- The number of packets: the blocks of `2 ^ a` slots needed for the largest class, times the
`(r * r) ^ a` words of pairs of symbols. -/
@[expose] def numPacketsOf (a r : ℕ) (indices : List ℕ) : ℕ :=
  (maxLoadOf indices + (2 ^ a - 1)) / 2 ^ a * (r * r) ^ a

/-- The slot of an edge with row word `ρ`, column word `κ` and class number `c`. Where the two
symbols differ, digit `i` is `1` when the row symbol is the larger; where they agree, it is
digit `i` of `c`. -/
@[expose] def slotOf (a : ℕ) (ρ κ : List ℕ) (c : ℕ) : ℕ :=
  ((List.range a).map fun i =>
    if (if ρ.getD i 0 = κ.getD i 0 then c.testBit i else decide (κ.getD i 0 < ρ.getD i 0))
    then 2 ^ i else 0).sum

/-- The packet of an edge with row word `ρ`, column word `κ` and class number `c`: its block
`c / 2 ^ a`, and in each coordinate the sorted pair of symbols, swapped when digit `i` of `c` is
`1`, numbered as `Cslib.PacketPacking.packetEquiv` numbers them. -/
@[expose] def packetOf (a r : ℕ) (ρ κ : List ℕ) (c : ℕ) : ℕ :=
  ((List.range a).map fun i =>
    (if c.testBit i then min (ρ.getD i 0) (κ.getD i 0) + r * max (ρ.getD i 0) (κ.getD i 0)
      else max (ρ.getD i 0) (κ.getD i 0) + r * min (ρ.getD i 0) (κ.getD i 0)) * (r * r) ^ i).sum +
    (r * r) ^ a * (c / 2 ^ a)

/-- **The packing for given words**: the number of packets, and the packet and slot of each
`(row, column)` edge. -/
@[expose] def packingOfWords (a r : ℕ) (rowWords colWords : List (List ℕ))
    (edges : List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) :=
  (numPacketsOf a r (classIndices (edgeWordPairs rowWords colWords edges)),
    ((edgeWordPairs rowWords colWords edges).zip
      (classIndices (edgeWordPairs rowWords colWords edges))).map fun ((ρ, κ), c) =>
        (packetOf a r ρ κ c, slotOf a ρ κ c))

/-- **The packing of Lemma D.3**, natively: the row and column words, the number of packets, and
the packet and slot of each `(row, column)` edge. -/
@[expose] def nativePacking (nR nC a r : ℕ) (edges : List (ℕ × ℕ)) :
    (List (List ℕ) × List (List ℕ)) × ℕ × List (ℕ × ℕ) :=
  (labelWords nR nC a r edges,
    packingOfWords a r (labelWords nR nC a r edges).1 (labelWords nR nC a r edges).2 edges)

/-- The symbols of packet `p` in coordinate `i`, as `Packing.symbols` decodes them: digit `i` of
`p mod (r * r) ^ a` in base `r * r`, split into two digits in base `r` and sorted. -/
@[expose] def packetSymbols (a r p i : ℕ) : ℕ × ℕ :=
  let d := p % (r * r) ^ a / (r * r) ^ i % (r * r)
  (min (d / r) (d % r), max (d / r) (d % r))

section PacketBridge

variable {m nR nC a r : ℕ} (rowOf : Fin m → Fin nR) (colOf : Fin m → Fin nC)
  (ρ : Fin nR → Fin a → Fin r) (κ : Fin nC → Fin a → Fin r)

/-- A digit of a word. -/
private theorem getD_scheduleToWord (w : Fin a → Fin r) (i : Fin a) :
    (scheduleToWord w).getD i 0 = (w i : ℕ) := by
  rw [scheduleToWord, List.getD_ofFn]

/-- The words of the edges. -/
private theorem edgeWordPairs_eq :
    edgeWordPairs (List.ofFn fun v => scheduleToWord (ρ v))
        (List.ofFn fun w => scheduleToWord (κ w)) (edgeList rowOf colOf) =
      List.ofFn fun e => (scheduleToWord (ρ (rowOf e)), scheduleToWord (κ (colOf e))) := by
  simp only [edgeWordPairs, edgeList, List.map_ofFn, Function.comp_def, List.getD_ofFn]

/-- Counting earlier indices with a property counts the earlier edges with it. -/
private theorem countP_range_eq_card (P : Fin m → Prop) [DecidablePred P] (q : ℕ → Bool)
    (e : Fin m) (hq : ∀ j (hj : j < m), q j = decide (P ⟨j, hj⟩)) :
    (List.range e).countP q = #{e' | e' < e ∧ P e'} := by
  rw [List.countP_range_eq_card_filter]
  refine Finset.card_bij (fun j _ => Fin.castLE e.isLt.le j) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨j.isLt, ?_⟩
    change P ⟨j, j.isLt.trans e.isLt⟩
    simpa only [hq j (j.isLt.trans e.isLt), decide_eq_true_eq] using hj
  · exact fun _ _ _ _ h => Fin.castLE_injective _ h
  · intro j hj
    obtain ⟨_, he, hP⟩ := mem_filter.mp hj
    exact ⟨⟨j, he⟩, by simp [hq j j.isLt, hP], Fin.ext rfl⟩

/-- The class numbers. -/
private theorem classIndices_eq [NeZero r] :
    classIndices (List.ofFn fun e => (scheduleToWord (ρ (rowOf e)), scheduleToWord (κ (colOf e)))) =
      List.ofFn (classIndex rowOf colOf ρ κ) := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  set p := fun e : Fin m => (scheduleToWord (ρ (rowOf e)), scheduleToWord (κ (colOf e)))
  apply List.ext_getElem (by simp [classIndices])
  intro i h₁ h₂
  have hi : i < m := by simpa using h₂
  simp only [classIndices, List.length_ofFn, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  refine countP_range_eq_card _ _ ⟨i, hi⟩ fun j hj => ?_
  rw [show (List.ofFn p).getD j ([], []) = p ⟨j, hj⟩ from List.getD_ofFn p ⟨j, hj⟩ _,
    show (List.ofFn p).getD i ([], []) = p ⟨i, hi⟩ from List.getD_ofFn p ⟨i, hi⟩ _]
  simp only [p, pairLabel, Prod.mk.injEq]
  congr 1
  exact propext ⟨fun h => ⟨scheduleToWord_inj hr h.1, scheduleToWord_inj hr h.2⟩,
    fun h => ⟨h.1 ▸ rfl, h.2 ▸ rfl⟩⟩

/-- The largest class size. -/
private theorem maxLoadOf_eq :
    maxLoadOf (List.ofFn (classIndex rowOf colOf ρ κ)) = maxLoad rowOf colOf ρ κ := by
  rw [maxLoadOf, List.foldl_eq_foldr, maxLoad, Finset.sup_def, Fin.univ_val_map, Multiset.sup_coe,
    List.map_ofFn]
  simp only [Function.comp_def, Nat.bot_eq_zero]

/-- The slots. -/
private theorem slotOf_eq (e : Fin m) :
    slotOf a (scheduleToWord (ρ (rowOf e))) (scheduleToWord (κ (colOf e)))
        (classIndex rowOf colOf ρ κ e) = ((Packing.ofLabels rowOf colOf ρ κ).slot e : ℕ) := by
  simp only [slotOf, List.sum_map_range, Packing.ofLabels, BitString.val_equivFin_eq_sum,
    slotBits, getD_scheduleToWord, Fin.val_inj, Fin.val_fin_lt]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

/-- The packets. -/
private theorem packetOf_eq (e : Fin m) :
    packetOf a r (scheduleToWord (ρ (rowOf e))) (scheduleToWord (κ (colOf e)))
        (classIndex rowOf colOf ρ κ e) = ((Packing.ofLabels rowOf colOf ρ κ).packet e : ℕ) := by
  simp only [packetOf, List.sum_map_range, Packing.ofLabels, packetEquiv, packetData,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    finProdFinEquiv_apply_val, finFunctionFinEquiv_apply, Equiv.arrowCongr_apply,
    Function.comp_def, getD_scheduleToWord, Equiv.refl_symm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (classIndex rowOf colOf ρ κ e).testBit i <;> simp [h, Fin.val_max, Fin.val_min]

/-- **The packing for given words** is `Packing.ofLabels`. -/
theorem packingOfWords_eq [NeZero r] :
    packingOfWords a r (List.ofFn fun v => scheduleToWord (ρ v))
        (List.ofFn fun w => scheduleToWord (κ w)) (edgeList rowOf colOf) =
      ((Packing.ofLabels rowOf colOf ρ κ).numPackets,
        List.ofFn fun e => (((Packing.ofLabels rowOf colOf ρ κ).packet e : ℕ),
          ((Packing.ofLabels rowOf colOf ρ κ).slot e : ℕ))) := by
  simp only [packingOfWords, edgeWordPairs_eq, classIndices_eq]
  refine Prod.ext ?_ ?_
  · simp only [numPacketsOf, maxLoadOf_eq, Packing.ofLabels, numBlocks]
  · apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, packetOf_eq, slotOf_eq]

/-- **The symbols of a packet** are those of `Packing.ofLabels`. -/
theorem packetSymbols_eq (p : Fin (Packing.ofLabels rowOf colOf ρ κ).numPackets)
    (i : Fin a) :
    packetSymbols a r p i = ((((Packing.ofLabels rowOf colOf ρ κ).symbols p i).1 : ℕ),
      (((Packing.ofLabels rowOf colOf ρ κ).symbols p i).2 : ℕ)) := by
  simp only [packetSymbols, Packing.ofLabels, packetEquiv, Equiv.symm_trans_apply,
    finProdFinEquiv_symm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_def, Equiv.refl_symm,
    Equiv.refl_apply, Fin.val_max, Fin.val_min, Fin.coe_divNat, Fin.coe_modNat,
    finFunctionFinEquiv_symm_apply_val]
  rfl

end PacketBridge

/-- **The native packing is the packing of Lemma D.3** in the active regime `0 < r` (`[NeZero r]`)
and `r ^ a ≤ m`, which (D.6) implies (`pow_le_card_of_packing`): the words of `rowLabels` and
`colLabels`, the number of packets, and the packet and slot of each edge. So Lemma D.3 (1) and (3)
hold for its output. -/
theorem nativePacking_eq {m nR nC a r : ℕ} [NeZero r] (rowOf : Fin m → Fin nR)
    (colOf : Fin m → Fin nC) (hK : r ^ a ≤ m) :
    nativePacking nR nC a r (edgeList rowOf colOf) =
      ((List.ofFn fun v => scheduleToWord ((packing rowOf colOf a r).rowLabel v),
          List.ofFn fun w => scheduleToWord ((packing rowOf colOf a r).colLabel w)),
        (packing rowOf colOf a r).numPackets,
        List.ofFn fun e => (((packing rowOf colOf a r).packet e : ℕ),
          ((packing rowOf colOf a r).slot e : ℕ))) := by
  simp only [nativePacking, labelWords_eq rowOf colOf hK, packingOfWords_eq]
  rfl

/-- **Lemma D.3 (1) for the native packing.** Under (D.6), `2 Δ D² ≤ M` and `L D ≤ M`, the native
packing has at most `3M / L` packets. -/
theorem numPackets_nativePacking_mul_le {m nR nC a r Δ : ℕ} [NeZero r] (rowOf : Fin m → Fin nR)
    (colOf : Fin m → Fin nC) (hrow : ∀ v, #{e | rowOf e = v} ≤ Δ)
    (hcol : ∀ w, #{e | colOf e = w} ≤ Δ) (hM : 2 * Δ * (r ^ (2 * a)) ^ 2 ≤ m)
    (hL : 2 ^ a * r ^ (2 * a) ≤ m) :
    let (_, numPackets, _) := nativePacking nR nC a r (edgeList rowOf colOf)
    numPackets * 2 ^ a ≤ 3 * m := by
  dsimp only
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  rw [nativePacking_eq rowOf colOf (pow_le_card_of_packing hr hL)]
  simpa using numPackets_packing_mul_le rowOf colOf a r hrow hcol (by simpa using hM)
    (by simpa using hL)

end Cslib.PacketPacking
