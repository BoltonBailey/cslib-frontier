/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree

import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Cook–Levin-free two-tree Range Avoidance in single-valued `FS₂P`

This module implements Zeyong Li's deterministic range-avoidance selector (`avoidSelect`,
`avoidSelectBits`) via two stacked height-`4 * N` GGM `HistreeDesc` selectors without invoking
Cook–Levin, CNF formulas, or randomness [Li2024]:

1. **Tree 1 (`validLeaf1`, `leafBit1`, `inRangeViaG1`):** self-reduces membership `y ∈ Range(C)`
   in reverse unary prefix order (`r = 0, …, N`). If Tree 1 fails, its failing node immediately
   yields a non-image `vL ++ vR ∉ Range(C)`. If Tree 1 compresses to `r₁`, then
   `inRangeViaG1 C N r₁` decides `y ∈ Range(C)` deterministically in polynomial time.
2. **Tree 2 (`validLeaf2`, `leafBit2`, `lexFirstNonImage`):** parameterized by `r₁`, self-reduces
   the outer existential predicate `∃ suf, q ++ suf ∉ Range(C)` (tested via
   `inRangeViaG1 C N r₁`). If Tree 2 fails, its failing node yields a non-image; if Tree 2
   compresses to `r₂`, `lexFirstNonImage` deterministically recovers the lexicographically first
   non-image of `C`.

## Main definitions

* `Cslib.Complexity.avoidWitnessLen`: fixed witness length `2 * descBitLen N (4 * N)`.
* `Cslib.Complexity.avoidSelect`, `Cslib.Complexity.avoidSelectBits`: two-tree range-avoidance
  selector on `HistreeDesc` pairs and on raw bit strings.
* `Cslib.Complexity.avoidCircuitSelector`: single-valued `FS₂P` selector for De Morgan circuits
  mapping `N` inputs to `2 * N` outputs.

## Main results

* `Cslib.Complexity.avoidSelectBits_spec`: for every `1 ≤ N` and every length-doubling map
  `C : {0, 1}^N → {0, 1}^{2N}`, there exist a canonical witness `w*` and non-image `y*` selected
  symmetrically against every challenger `w'`.
* `Cslib.Complexity.computableInPolyTime_avoidSelectBits`: polynomial-time computability of
  `avoidSelectBits` parametric in any polynomial-time map `C`.
* `Cslib.Complexity.rangeAvoidance_sv_FS2P`: single-valued `FS₂P` range avoidance for multi-output
  De Morgan circuits [Li2024].

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-! ### Unary reverse-prefix ordering helper -/

/-- Flipping the leading `true` of a reverse-unary block `0^(K - r) 1^r` (`1 ≤ r ≤ K`) to `false`
strictly decreases `binaryValue` regardless of trailing bits. -/
theorem binaryValue_unary_step_lt {K r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K)
    {head tail₁ tail₂ : List Bool} (ht : tail₁.length = tail₂.length) :
    let u := List.replicate (K - r) false ++ List.replicate r true
    let u' := List.replicate (K - (r - 1)) false ++ List.replicate (r - 1) true
    BitString.binaryValue (head ++ u' ++ tail₁) < BitString.binaryValue (head ++ u ++ tail₂) := by
  intro u u'
  let pre := head ++ List.replicate (K - r) false
  have hu' : head ++ u' ++ tail₁ = pre ++ false :: (List.replicate (r - 1) true ++ tail₁) := by
    dsimp only [u', pre]
    rw [show K - (r - 1) = (K - r) + 1 by omega]
    simp only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
  have hu : head ++ u ++ tail₂ = pre ++ true :: (List.replicate (r - 1) true ++ tail₂) := by
    dsimp only [u, pre]
    rw [show List.replicate r true = true :: List.replicate (r - 1) true by
      rw [← List.replicate_succ, Nat.sub_add_cancel hr1]]
    simp only [List.append_assoc, List.cons_append]
  rw [hu', hu]
  refine binaryValue_lt_of_prefix_false_true (i := pre.length) (by simp [ht]) (by simp)
    (fun j hj => by rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ hj])
    (by simp) (by simp)

/-- Shared bit-leaf resolver comparing two `N`-bit labels against a single expected head bit
(requiring trailing `N - 1` zeros). -/
private def resolveBitLeaf (N : ℕ) (targetBit : Bool) (a₁ a₂ : List Bool) : Bool :=
  if a₁.drop 1 != List.replicate (N - 1) false then false
  else if a₂.drop 1 != List.replicate (N - 1) false then true
  else decide (a₁.getD 0 false = targetBit)

/-- Correctness of `resolveBitLeaf` for any canonical bit-padded leaf function `f` matching
`valid`/`target`. -/
private theorem resolveBitLeaf_of_pad {N : ℕ} (hN : 1 ≤ N)
    {valid target : List Bool → Bool} {f : List Bool → List Bool} {lbit : Bool}
    (hf : ∀ j, f j = if valid j then (target j :: List.replicate (N - 1) false).take N
      else List.replicate N false)
    {j a₁ a₂ : List Bool} (ha₁ : a₁.length = N) (hor : a₁ = f j ∨ a₂ = f j)
    (hlbit : lbit = if valid j then target j else false) :
    resolveBitLeaf N lbit a₁ a₂ = decide (a₁ = f j) := by
  have hf_eq : f j = lbit :: List.replicate (N - 1) false := by
    rw [hf j, hlbit]
    split_ifs
    · exact List.take_of_length_le (by
        simp only [List.length_cons, List.length_replicate]
        omega)
    · conv_lhs => rw [show N = (N - 1) + 1 by omega, List.replicate_succ]
  cases a₁ with
  | nil => grind
  | cons b rest =>
    unfold resolveBitLeaf
    rw [hf_eq] at hor ⊢
    by_cases hr : rest = List.replicate (N - 1) false
    · subst hr
      by_cases hr2 : a₂.drop 1 = List.replicate (N - 1) false
      · simp [hr2]
      · rcases hor with h1 | h2
        · simp [h1]
        · exact absurd (by simp [h2]) hr2
    · simp [hr]

/-- Shared reverse-unary self-reduction step for `evalDesc` on height-`4 * N` leaves
`head ++ u ++ p`. -/
private theorem evalDesc_unary_selfReduce {C : List Bool → List Bool} {N K : ℕ}
    {De : HistreeDesc} {head u p : List Bool} (P : List Bool → Prop)
    (hu_len : u.length = K) (hp_len : p.length = K) (hr1 : 1 ≤ u.count true)
    (hu_eq : u = List.replicate (K - u.count true) false ++ List.replicate (u.count true) true)
    (hprev : ∀ u' p' : List Bool, u'.length = K → p'.length = K →
      u' = List.replicate (K - u'.count true) false ++ List.replicate (u'.count true) true →
      p'.drop (K - u'.count true) = List.replicate (u'.count true) false →
      BitString.binaryValue (head ++ u' ++ p') < BitString.binaryValue (head ++ u ++ p) →
      ((evalDesc C N De (head ++ u' ++ p')).getD []).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = u'.count true ∧
          P (p'.take (K - u'.count true) ++ suf)) (Classical.propDecidable _)) :
    let r := u.count true
    let u' := List.replicate (K - (r - 1)) false ++ List.replicate (r - 1) true
    let pref := p.take (K - r)
    (((evalDesc C N De
          (head ++ u' ++ pref ++ [false] ++ List.replicate (r - 1) false)).getD []).getD 0 false ||
      ((evalDesc C N De
          (head ++ u' ++ pref ++ [true] ++ List.replicate (r - 1) false)).getD []).getD 0 false) =
      @decide (∃ suf : List Bool, suf.length = r ∧ P (pref ++ suf))
        (Classical.propDecidable _) := by
  intro r u' pref
  have hrK : r ≤ K := hu_len ▸ List.count_le_length
  have hu'_len : u'.length = K := by grind
  have hu'_cnt : u'.count true = r - 1 := by simp [u', List.count_append, List.count_replicate]
  have hpref_len : pref.length = K - r := by simp [pref, hp_len]
  have hchild (b : Bool) :
      ((evalDesc C N De
          (head ++ u' ++ pref ++ [b] ++ List.replicate (r - 1) false)).getD []).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = r - 1 ∧ P (pref ++ [b] ++ suf))
          (Classical.propDecidable _) := by
    let pb := pref ++ [b] ++ List.replicate (r - 1) false
    have hpb_len : pb.length = K := by grind
    have hlen_pb : (pref ++ [b]).length = K - (r - 1) := by grind
    have h := hprev u' pb hu'_len hpb_len (by simp [u', hu'_cnt])
      (by simpa [pb, hu'_cnt] using List.drop_left' hlen_pb)
      (hu_eq ▸ binaryValue_unary_step_lt hr1 hrK (hpb_len.trans hp_len.symm))
    rw [hu'_cnt, show pb.take (K - (r - 1)) = pref ++ [b] from List.take_left' hlen_pb] at h
    simpa only [pb, List.append_assoc] using h
  rw [hchild false, hchild true]
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.append_assoc, List.singleton_append]
  exact ⟨fun h => h.elim (fun ⟨s, hs, hP⟩ => ⟨false :: s, by grind, hP⟩)
      (fun ⟨s, hs, hP⟩ => ⟨true :: s, by grind, hP⟩),
    fun ⟨s, hs, hP⟩ => by
      cases s with
      | nil => grind
      | cons b rest =>
        cases b
        · exact Or.inl ⟨rest, by grind, hP⟩
        · exact Or.inr ⟨rest, by grind, hP⟩⟩

/-- Shared prefix-search completeness for `ggmEval`: iterating `K` steps recovers a `K`-bit witness
satisfying `P` whenever `ggmEval C N r` answers prefix-extension queries correctly. -/
private theorem ggmPrefixSearch_spec {C : List Bool → List Bool} {N K : ℕ}
    {r head : List Bool} {step : List Bool → List Bool} {P : List Bool → Prop}
    (hstep : ∀ p : List Bool, step p =
      let t := p.length
      let r_next := K - 1 - t
      let u_next := List.replicate (t + 1) false ++ List.replicate r_next true
      let p_try := p ++ [false] ++ List.replicate r_next false
      p ++ [!(ggmEval C N r (head ++ u_next ++ p_try)).getD 0 false])
    (hr : ∀ t < K, ∀ p : List Bool, p.length = t →
      let r_next := K - 1 - t
      let u_next := List.replicate (t + 1) false ++ List.replicate r_next true
      let p_try := p ++ [false] ++ List.replicate r_next false
      (ggmEval C N r (head ++ u_next ++ p_try)).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = r_next ∧ P (p ++ [false] ++ suf))
          (Classical.propDecidable _))
    (hex : ∃ x : List Bool, x.length = K ∧ P x) :
    (step^[K] []).length = K ∧ P (step^[K] []) := by
  classical
  have hinv (t : ℕ) (ht : t ≤ K) :
      (step^[t] []).length = t ∧
      ∃ suf : List Bool, suf.length = K - t ∧ P (step^[t] [] ++ suf) := by
    induction t with
    | zero => exact ⟨rfl, hex⟩
    | succ t ih =>
      obtain ⟨hp_len, suf, hsuf, hP⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', hstep]
      dsimp only
      rw [hp_len, hr t (by omega) _ hp_len]
      refine ⟨by simp [hp_len], ?_⟩
      by_cases hex0 : ∃ s : List Bool, s.length = K - 1 - t ∧ P (step^[t] [] ++ [false] ++ s)
      · rw [decide_eq_true hex0, Bool.not_true]
        exact let ⟨s, hs, h0⟩ := hex0; ⟨s, by omega, h0⟩
      · rw [decide_eq_false hex0, Bool.not_false]
        cases suf with
        | nil => grind
        | cons b rest =>
          cases b
          · exact absurd ⟨rest, by grind, by simpa [List.append_assoc] using hP⟩ hex0
          · exact ⟨rest, by grind, by simpa [List.append_assoc] using hP⟩
  obtain ⟨hlen, suf, hsuf, hP⟩ := hinv K le_rfl
  obtain rfl : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨hlen, by simpa using hP⟩

/-! ### Tree 1: Self-reducing `y ∈ Range(C)` -/

/-- Well-formedness of a height-`4 * N` Tree-1 leaf `j = y ++ u ++ p`. -/
@[expose] def validLeaf1 (N : ℕ) (j : List Bool) : Bool :=
  let u := (j.drop (2 * N)).take N
  let p := j.drop (3 * N)
  let r := u.count true
  decide (j.length = 4 * N) &&
    decide (u = List.replicate (N - r) false ++ List.replicate r true) &&
    decide (p.drop (N - r) = List.replicate r false)

open Classical in
/-- Canonical Tree-1 leaf function `f₁(y, r, p) = [∃ suf, C(p.take(N-r) ++ suf) = y] ++ 0^(N-1)`. -/
private noncomputable def f1 (C : List Bool → List Bool) (N : ℕ) (j : List Bool) : List Bool :=
  if validLeaf1 N j then
    let y := j.take (2 * N)
    let u := (j.drop (2 * N)).take N
    let p := j.drop (3 * N)
    let r := u.count true
    let b : Bool := decide (∃ suf : List Bool, suf.length = r ∧ C (p.take (N - r) ++ suf) = y)
    (b :: List.replicate (N - 1) false).take N
  else List.replicate N false

private theorem length_f1 (C : List Bool → List Bool) (N : ℕ) (j : List Bool) :
    (f1 C N j).length = N := by
  unfold f1
  split_ifs
  · simp only [List.length_take, List.length_cons, List.length_replicate]; omega
  · exact List.length_replicate

/-- Tree-1 local target leaf bit computed from strictly lex-earlier leaves via `evalDesc`. -/
@[expose] def leafBit1 (C : List Bool → List Bool) (N : ℕ) (j : List Bool)
    (De : HistreeDesc) : Bool :=
  if !validLeaf1 N j then false
  else
    let y := j.take (2 * N)
    let u := (j.drop (2 * N)).take N
    let p := j.drop (3 * N)
    let r := u.count true
    if r == 0 then decide (clampOut C N p = y)
    else
      let u' := List.replicate (N - (r - 1)) false ++ List.replicate (r - 1) true
      let pref := p.take (N - r)
      let j₀ := y ++ u' ++ pref ++ [false] ++ List.replicate (r - 1) false
      let j₁ := y ++ u' ++ pref ++ [true] ++ List.replicate (r - 1) false
      ((evalDesc C N De j₀).getD []).getD 0 false ||
        ((evalDesc C N De j₁).getD []).getD 0 false

private theorem validLeaf1_parts {N : ℕ} {y u p : List Bool}
    (hy : y.length = 2 * N) (hu : u.length = N) (hp : p.length = N)
    (hu_eq : u = List.replicate (N - u.count true) false ++ List.replicate (u.count true) true)
    (hp_drop : p.drop (N - u.count true) = List.replicate (u.count true) false) :
    (y ++ u ++ p).length = 4 * N ∧ validLeaf1 N (y ++ u ++ p) = true ∧
      (y ++ u ++ p).take (2 * N) = y ∧ ((y ++ u ++ p).drop (2 * N)).take N = u ∧
      (y ++ u ++ p).drop (3 * N) = p := by
  have hlen : (y ++ u ++ p).length = 4 * N := by grind
  have hy' : (y ++ u ++ p).take (2 * N) = y := by rw [List.append_assoc, List.take_left' hy]
  have hu' : ((y ++ u ++ p).drop (2 * N)).take N = u := by
    rw [List.append_assoc, List.drop_left' hy, List.take_left' hu]
  have hp' : (y ++ u ++ p).drop (3 * N) = p := List.drop_left' (by grind)
  refine ⟨hlen, ?_, hy', hu', hp'⟩
  dsimp only [validLeaf1]
  rw [hlen, hu', hp', ← hu_eq, hp_drop]
  simp

/-- Self-reduction correctness of `leafBit1`: if `evalDesc C N De` returns the true Tree-1
existential bit at index `0` on every strictly lex-earlier valid `4 * N`-bit leaf, then
`leafBit1 C N j De` equals the true Tree-1 existential bit on `j` (and `false` when
`validLeaf1 N j = false`). -/
theorem leafBit1_eq {C : List Bool → List Bool} {N : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    {j : List Bool} {De : HistreeDesc} (hj : j.length = 4 * N)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N → validLeaf1 N j' = true →
      BitString.binaryValue j' < BitString.binaryValue j →
      ((evalDesc C N De j').getD []).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = ((j'.drop (2 * N)).take N).count true ∧
          C ((j'.drop (3 * N)).take (N - ((j'.drop (2 * N)).take N).count true) ++ suf) =
            j'.take (2 * N)) (Classical.propDecidable _)) :
    leafBit1 C N j De =
      if validLeaf1 N j then
        @decide (∃ suf : List Bool, suf.length = ((j.drop (2 * N)).take N).count true ∧
          C ((j.drop (3 * N)).take (N - ((j.drop (2 * N)).take N).count true) ++ suf) =
            j.take (2 * N)) (Classical.propDecidable _)
      else false := by
  unfold leafBit1
  cases hval : validLeaf1 N j
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set y := j.take (2 * N)
    set u := (j.drop (2 * N)).take N
    set p := j.drop (3 * N)
    set r := u.count true
    have hy_len : y.length = 2 * N := by grind
    have hu_len : u.length = N := by grind
    have hp_len : p.length = N := by grind
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq, hr0, Nat.sub_zero, List.take_of_length_le hp_len.le,
        clampOut_eq (hC p hp_len)]
      exact ⟨fun h => ⟨[], rfl, by simpa using h⟩, fun ⟨s, hs, hCs⟩ => by
        obtain rfl : s = [] := List.eq_nil_of_length_eq_zero hs
        simpa using hCs⟩
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hu_eq : u = List.replicate (N - r) false ++ List.replicate r true := by
        simp only [validLeaf1, Bool.and_eq_true, decide_eq_true_eq] at hval
        exact hval.1.2
      have hj_split : j = y ++ u ++ p := by
        rw [List.append_assoc, show p = (j.drop (2 * N)).drop N by
          rw [List.drop_drop, show 2 * N + N = 3 * N by omega],
          List.take_append_drop, List.take_append_drop]
      refine evalDesc_unary_selfReduce (fun x => C x = y) hu_len hp_len (by omega) hu_eq
        fun u' p' hu' hp' hu'_eq hp'_drop hlt => ?_
      obtain ⟨hlen, hv', hy', hu'_s, hp'_s⟩ := validLeaf1_parts hy_len hu' hp' hu'_eq hp'_drop
      have h := hprev (y ++ u' ++ p') hlen hv' (hj_split ▸ hlt)
      rwa [hy', hu'_s, hp'_s] at h

/-- Oracle-free deterministic leaf resolver for Tree 1. -/
private def res1 (C : List Bool → List Bool) (N : ℕ)
    (j a₁ a₂ : List Bool) (De : HistreeDesc) : Bool :=
  resolveBitLeaf N (leafBit1 C N j De) a₁ a₂

private theorem res1_correct {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N)
    (j a₁ a₂ : List Bool) (De : HistreeDesc)
    (hj : j.length = 4 * N) (ha₁ : a₁.length = N)
    (hor : a₁ = f1 C N j ∨ a₂ = f1 C N j)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N →
      BitString.binaryValue j' < BitString.binaryValue j →
      (evalDesc C N De j').getD [] = f1 C N j') :
    res1 C N j a₁ a₂ De = decide (a₁ = f1 C N j) := by
  have hhead (b : Bool) : (b :: List.replicate (N - 1) false).take N =
      b :: List.replicate (N - 1) false := List.take_of_length_le (by simp; omega)
  exact resolveBitLeaf_of_pad hN (valid := validLeaf1 N) (f := f1 C N) (fun _ => rfl) ha₁ hor <|
    leafBit1_eq hC hj fun j' hj' hv' hlt' => by
      rw [hprev j' hj' hlt']
      unfold f1
      simp only [hv', ↓reduceIte, hhead, List.getD_cons_zero]

/-- One prefix-search step of `inRangeViaG1`: append `false` if GGM Tree 1 predicts a solution
starting with `p ++ [false]`, else append `true`. -/
private def inRangeStep (C : List Bool → List Bool) (N : ℕ) (r₁ y p : List Bool) : List Bool :=
  let t := p.length
  let r_next := N - 1 - t
  let u_next := List.replicate (t + 1) false ++ List.replicate r_next true
  let p_try := p ++ [false] ++ List.replicate r_next false
  let b := (ggmEval C N r₁ (y ++ u_next ++ p_try)).getD 0 false
  p ++ [!b]

/-- Deterministic `y ∈ Range(C)` decider powered by a compressed Tree-1 root seed `r₁`, verifying
its final candidate preimage `p` directly against `C` [Li2024]. -/
def inRangeViaG1 (C : List Bool → List Bool) (N : ℕ) (r₁ y : List Bool) : Bool :=
  let p := (inRangeStep C N r₁ y)^[N] []
  decide (clampOut C N p = y)

private theorem length_inRangeStep_iterate (C : List Bool → List Bool) (N : ℕ)
    (r₁ y : List Bool) (t : ℕ) : ((inRangeStep C N r₁ y)^[t] []).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp [inRangeStep, ih]

/-- Soundness of `inRangeViaG1` (unconditional, for ANY `r₁`!). -/
theorem inRangeViaG1_sound {C : List Bool → List Bool} {N : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) (r₁ y : List Bool)
    (h : inRangeViaG1 C N r₁ y = true) :
    ∃ x : List Bool, x.length = N ∧ C x = y := by
  unfold inRangeViaG1 at h
  dsimp only at h
  have hlen : ((inRangeStep C N r₁ y)^[N] []).length = N := length_inRangeStep_iterate C N r₁ y N
  rw [clampOut_eq (hC _ hlen), decide_eq_true_eq] at h
  exact ⟨_, hlen, h⟩

/-- Exact completeness of `inRangeViaG1` whenever `ggmEval C N r₁` outputs the Tree-1 bit on every
valid leaf `j` of length `4 * N`. -/
theorem inRangeViaG1_iff_of_validLeaf1 {C : List Bool → List Bool} {N : ℕ}
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ : List Bool}
    (hr₁ : ∀ j : List Bool, j.length = 4 * N → validLeaf1 N j = true →
      (ggmEval C N r₁ j).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = ((j.drop (2 * N)).take N).count true ∧
          C ((j.drop (3 * N)).take (N - ((j.drop (2 * N)).take N).count true) ++ suf) =
            j.take (2 * N)) (Classical.propDecidable _))
    {y : List Bool} (hy : y.length = 2 * N) :
    inRangeViaG1 C N r₁ y = true ↔ ∃ x : List Bool, x.length = N ∧ C x = y := by
  refine ⟨inRangeViaG1_sound hC r₁ y, fun hex => ?_⟩
  obtain ⟨hlen, hCeq⟩ := ggmPrefixSearch_spec (C := C) (N := N) (K := N) (r := r₁) (head := y)
    (step := inRangeStep C N r₁ y) (P := fun x => C x = y) (fun _ => rfl) (fun t ht p hp => by
      set rn := N - 1 - t
      set u := List.replicate (t + 1) false ++ List.replicate rn true
      set pt := p ++ [false] ++ List.replicate rn false
      have hcnt : u.count true = rn := by simp [u, List.count_append, List.count_replicate]
      have hlen_p0 : (p ++ [false]).length = t + 1 := by simp [hp]
      obtain ⟨hleaf, hv, hy', hu', hp'⟩ := validLeaf1_parts (u := u) (p := pt) hy
        (by grind) (by grind)
        (by simp [u, hcnt, show N - rn = t + 1 by omega])
        (by simpa [pt, hcnt, show N - rn = t + 1 by omega] using List.drop_left' hlen_p0)
      have h := hr₁ (y ++ u ++ pt) hleaf hv
      rwa [hy', hu', hp', hcnt, show N - rn = t + 1 by omega,
        show pt.take (t + 1) = p ++ [false] from List.take_left' hlen_p0] at h) hex
  simp [inRangeViaG1, clampOut_eq (hC _ hlen), hCeq]

/-! ### Tree 2: Self-reducing `∃ suf, q ++ suf ∉ Range(C)` -/

/-- Well-formedness of a height-`4 * N` Tree-2 leaf `j = u ++ q`. -/
@[expose] def validLeaf2 (N : ℕ) (j : List Bool) : Bool :=
  let u := j.take (2 * N)
  let q := j.drop (2 * N)
  let r := u.count true
  decide (j.length = 4 * N) &&
    decide (u = List.replicate (2 * N - r) false ++ List.replicate r true) &&
    decide (q.drop (2 * N - r) = List.replicate r false)

open Classical in
/-- Canonical Tree-2 leaf function `f₂(r, q)` deciding whether some `r`-bit suffix extends
`q.take (2N - r)` outside `inRangeViaG1`. -/
private noncomputable def f2 (C : List Bool → List Bool) (N : ℕ) (r₁ j : List Bool) :
    List Bool :=
  if validLeaf2 N j then
    let u := j.take (2 * N)
    let q := j.drop (2 * N)
    let r := u.count true
    let b : Bool := decide (∃ suf : List Bool, suf.length = r ∧
      inRangeViaG1 C N r₁ (q.take (2 * N - r) ++ suf) = false)
    (b :: List.replicate (N - 1) false).take N
  else List.replicate N false

private theorem length_f2 (C : List Bool → List Bool) (N : ℕ) (r₁ j : List Bool) :
    (f2 C N r₁ j).length = N := by
  unfold f2
  split_ifs
  · simp only [List.length_take, List.length_cons, List.length_replicate]; omega
  · exact List.length_replicate

/-- Tree-2 local target leaf bit computed from strictly lex-earlier leaves via `evalDesc`. -/
@[expose] def leafBit2 (C : List Bool → List Bool) (N : ℕ) (r₁ : List Bool) (j : List Bool)
    (De : HistreeDesc) : Bool :=
  if !validLeaf2 N j then false
  else
    let u := j.take (2 * N)
    let q := j.drop (2 * N)
    let r := u.count true
    if r == 0 then !inRangeViaG1 C N r₁ q
    else
      let u' := List.replicate (2 * N - (r - 1)) false ++ List.replicate (r - 1) true
      let pref := q.take (2 * N - r)
      let j₀ := u' ++ pref ++ [false] ++ List.replicate (r - 1) false
      let j₁ := u' ++ pref ++ [true] ++ List.replicate (r - 1) false
      ((evalDesc C N De j₀).getD []).getD 0 false ||
        ((evalDesc C N De j₁).getD []).getD 0 false

private theorem validLeaf2_parts {N : ℕ} {u q : List Bool}
    (hu : u.length = 2 * N) (hq : q.length = 2 * N)
    (hu_eq : u = List.replicate (2 * N - u.count true) false ++ List.replicate (u.count true) true)
    (hq_drop : q.drop (2 * N - u.count true) = List.replicate (u.count true) false) :
    (u ++ q).length = 4 * N ∧ validLeaf2 N (u ++ q) = true ∧
      (u ++ q).take (2 * N) = u ∧ (u ++ q).drop (2 * N) = q := by
  have hlen : (u ++ q).length = 4 * N := by grind
  refine ⟨hlen, ?_, List.take_left' hu, List.drop_left' hu⟩
  dsimp only [validLeaf2]
  rw [hlen, List.take_left' hu, List.drop_left' hu, ← hu_eq, hq_drop]
  simp

/-- Self-reduction correctness of `leafBit2`: if `evalDesc C N De` returns the true Tree-2
existential bit at index `0` on every strictly lex-earlier valid `4 * N`-bit leaf, then
`leafBit2 C N r₁ j De` equals the true Tree-2 existential bit on `j` (and `false` when
`validLeaf2 N j = false`). -/
theorem leafBit2_eq {C : List Bool → List Bool} {N : ℕ} (r₁ : List Bool)
    {j : List Bool} {De : HistreeDesc} (hj : j.length = 4 * N)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N → validLeaf2 N j' = true →
      BitString.binaryValue j' < BitString.binaryValue j →
      ((evalDesc C N De j').getD []).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = (j'.take (2 * N)).count true ∧
          inRangeViaG1 C N r₁
            ((j'.drop (2 * N)).take (2 * N - (j'.take (2 * N)).count true) ++ suf) =
            false) (Classical.propDecidable _)) :
    leafBit2 C N r₁ j De =
      if validLeaf2 N j then
        @decide (∃ suf : List Bool, suf.length = (j.take (2 * N)).count true ∧
          inRangeViaG1 C N r₁
            ((j.drop (2 * N)).take (2 * N - (j.take (2 * N)).count true) ++ suf) =
            false) (Classical.propDecidable _)
      else false := by
  unfold leafBit2
  cases hval : validLeaf2 N j
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set u := j.take (2 * N)
    set q := j.drop (2 * N)
    set r := u.count true
    have hu_len : u.length = 2 * N := by grind
    have hq_len : q.length = 2 * N := by grind
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.2
      simp only [Bool.not_eq_true', decide_eq_true_eq, hr0, Nat.sub_zero,
        List.take_of_length_le hq_len.le]
      exact ⟨fun h => ⟨[], rfl, by simpa using h⟩, fun ⟨s, hs, hCs⟩ => by
        obtain rfl : s = [] := List.eq_nil_of_length_eq_zero hs
        simpa using hCs⟩
    · simp only [beq_eq_false_iff_ne.2 hr0, Bool.false_eq_true, ↓reduceIte]
      have hu_eq : u = List.replicate (2 * N - r) false ++ List.replicate r true := by
        simp only [validLeaf2, Bool.and_eq_true, decide_eq_true_eq] at hval
        exact hval.1.2
      have hj_split : j = u ++ q := (List.take_append_drop (2 * N) j).symm
      simpa only [List.nil_append] using
        evalDesc_unary_selfReduce (head := []) (fun x => inRangeViaG1 C N r₁ x = false)
          hu_len hq_len (by omega) hu_eq fun u' q' hu' hq' hu'_eq hq'_drop hlt => by
            obtain ⟨hlen, hv', hu'_s, hq'_s⟩ := validLeaf2_parts hu' hq' hu'_eq hq'_drop
            have h := hprev (u' ++ q') hlen hv'
              (by simpa only [List.nil_append, ← hj_split] using hlt)
            rw [hu'_s, hq'_s] at h
            simpa only [List.nil_append] using h

/-- Oracle-free deterministic leaf resolver for Tree 2. -/
private def res2 (C : List Bool → List Bool) (N : ℕ) (r₁ : List Bool)
    (j a₁ a₂ : List Bool) (De : HistreeDesc) : Bool :=
  resolveBitLeaf N (leafBit2 C N r₁ j De) a₁ a₂

private theorem res2_correct {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N) (r₁ : List Bool)
    (j a₁ a₂ : List Bool) (De : HistreeDesc)
    (hj : j.length = 4 * N) (ha₁ : a₁.length = N)
    (hor : a₁ = f2 C N r₁ j ∨ a₂ = f2 C N r₁ j)
    (hprev : ∀ j' : List Bool, j'.length = 4 * N →
      BitString.binaryValue j' < BitString.binaryValue j →
      (evalDesc C N De j').getD [] = f2 C N r₁ j') :
    res2 C N r₁ j a₁ a₂ De = decide (a₁ = f2 C N r₁ j) := by
  have hhead (b : Bool) : (b :: List.replicate (N - 1) false).take N =
      b :: List.replicate (N - 1) false := List.take_of_length_le (by simp; omega)
  exact resolveBitLeaf_of_pad hN (valid := validLeaf2 N) (f := f2 C N r₁) (fun _ => rfl) ha₁ hor <|
    leafBit2_eq r₁ hj fun j' hj' hv' hlt' => by
      rw [hprev j' hj' hlt']
      unfold f2
      simp only [hv', ↓reduceIte, hhead, List.getD_cons_zero]

/-- One prefix-search step of `lexFirstNonImage`. -/
private def lexFirstStep (C : List Bool → List Bool) (N : ℕ) (r₂ q : List Bool) : List Bool :=
  let t := q.length
  let r_next := 2 * N - 1 - t
  let u_next := List.replicate (t + 1) false ++ List.replicate r_next true
  let q_try := q ++ [false] ++ List.replicate r_next false
  let b := (ggmEval C N r₂ (u_next ++ q_try)).getD 0 false
  q ++ [!b]

/-- Recover the lexicographically first non-image of `C` from compressed Tree-2 root seed `r₂`. -/
def lexFirstNonImage (C : List Bool → List Bool) (N : ℕ) (r₂ : List Bool) : List Bool :=
  (lexFirstStep C N r₂)^[2 * N] []

private theorem length_lexFirstStep_iterate (C : List Bool → List Bool) (N : ℕ)
    (r₂ : List Bool) (t : ℕ) : ((lexFirstStep C N r₂)^[t] []).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp [lexFirstStep, ih]

/-- Pigeonhole principle: for `1 ≤ N`, any map `C : {0, 1}^N → {0, 1}^{2N}` misses some `2N`-bit
string. -/
private theorem exists_nonImage {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N) :
    ∃ y : List Bool, y.length = 2 * N ∧ ∀ x : List Bool, x.length = N → C x ≠ y := by
  classical
  let g : BitString N → BitString (2 * N) := fun x => BitString.ofList (2 * N) (C (List.ofFn x))
  have hcard : Fintype.card (BitString N) < Fintype.card (BitString (2 * N)) := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hns : ¬Function.Surjective g := fun h =>
    not_lt_of_ge (Fintype.card_le_of_surjective g h) hcard
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨y, hy⟩ := hns
  refine ⟨List.ofFn y, List.length_ofFn, fun x hx hCx => hy (BitString.ofList N x) ?_⟩
  simp [g, BitString.ofFn_ofList hx, hCx, BitString.ofList_ofFn]

/-- Whenever `inRangeViaG1 C N r₁` decides membership in `Range(C)` on `2 * N`-bit strings and
`ggmEval C N r₂` outputs the Tree-2 bit on every valid leaf `j` of length `4 * N`,
`lexFirstNonImage C N r₂` outputs a `2 * N`-bit non-image of `C`. -/
theorem lexFirstNonImage_spec_of_validLeaf2 {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) {r₁ r₂ : List Bool}
    (hr₁ : ∀ y : List Bool, y.length = 2 * N →
      (inRangeViaG1 C N r₁ y = true ↔ ∃ x : List Bool, x.length = N ∧ C x = y))
    (hr₂ : ∀ j : List Bool, j.length = 4 * N → validLeaf2 N j = true →
      (ggmEval C N r₂ j).getD 0 false =
        @decide (∃ suf : List Bool, suf.length = (j.take (2 * N)).count true ∧
          inRangeViaG1 C N r₁ ((j.drop (2 * N)).take (2 * N - (j.take (2 * N)).count true) ++
            suf) = false) (Classical.propDecidable _)) :
    (lexFirstNonImage C N r₂).length = 2 * N ∧
      ∀ x : List Bool, x.length = N → C x ≠ lexFirstNonImage C N r₂ := by
  obtain ⟨y₀, hy₀, hny₀⟩ := exists_nonImage (C := C) hN
  have hex : ∃ y : List Bool, y.length = 2 * N ∧ inRangeViaG1 C N r₁ y = false :=
    ⟨y₀, hy₀, Bool.eq_false_iff.2 fun h =>
      let ⟨x, hx, hCx⟩ := inRangeViaG1_sound hC r₁ y₀ h; hny₀ x hx hCx⟩
  obtain ⟨hlen, hfalse⟩ := ggmPrefixSearch_spec (C := C) (N := N) (K := 2 * N) (r := r₂)
    (head := []) (step := lexFirstStep C N r₂) (P := fun y => inRangeViaG1 C N r₁ y = false)
    (fun _ => by simp [lexFirstStep]) (fun t ht q hq => by
      set rn := 2 * N - 1 - t
      set u := List.replicate (t + 1) false ++ List.replicate rn true
      set qt := q ++ [false] ++ List.replicate rn false
      have hcnt : u.count true = rn := by simp [u, List.count_append, List.count_replicate]
      have hlen_q0 : (q ++ [false]).length = t + 1 := by simp [hq]
      obtain ⟨hleaf, hv, hu', hq'⟩ :=
        validLeaf2_parts (N := N) (u := u) (q := qt) (by grind) (by grind)
        (by simp [u, hcnt, show 2 * N - rn = t + 1 by omega])
        (by simpa [qt, hcnt, show 2 * N - rn = t + 1 by omega] using List.drop_left' hlen_q0)
      have h := hr₂ (u ++ qt) hleaf hv
      rw [hu', hq', hcnt, show 2 * N - rn = t + 1 by omega,
        show qt.take (t + 1) = q ++ [false] from List.take_left' hlen_q0] at h
      simpa only [List.nil_append] using h) hex
  exact ⟨hlen, fun x hx hCx =>
    Bool.false_ne_true (hfalse.symm.trans ((hr₁ _ hlen).2 ⟨x, hx, hCx⟩))⟩

/-! ### Two-tree `avoidSelect` and `avoidSelectBits` -/

/-- Fixed witness bit-length for the two-tree `Histree` range-avoidance selector at width `N`. -/
@[expose] def avoidWitnessLen (N : ℕ) : ℕ := 2 * descBitLen N (4 * N)

/-- Two-tree deterministic range-avoidance selector on pairs of `HistreeDesc`s [Li2024]. -/
def avoidSelect (C : List Bool → List Bool) (N : ℕ)
    (D_Y D_N : HistreeDesc × HistreeDesc) : List Bool :=
  let D₁ := selectDesc C N (4 * N) (res1 C N) D_Y.1 D_N.1
  if D₁.isFailed then D₁.vL ++ D₁.vR
  else
    let D₂ := selectDesc C N (4 * N) (res2 C N D₁.rootSeed) D_Y.2 D_N.2
    if D₂.isFailed then D₂.vL ++ D₂.vR
    else lexFirstNonImage C N D₂.rootSeed

/-- Two-tree deterministic range-avoidance selector operating directly on raw bit strings. -/
def avoidSelectBits (C : List Bool → List Bool) (N : ℕ) (wY wN : List Bool) : List Bool :=
  let L := descBitLen N (4 * N)
  let D_Y := (decodeDesc N (4 * N) (wY.take L), decodeDesc N (4 * N) (wY.drop L))
  let D_N := (decodeDesc N (4 * N) (wN.take L), decodeDesc N (4 * N) (wN.drop L))
  avoidSelect C N D_Y D_N

/-- **Master Range-Avoidance Specification (`Avoid ∈ sv-FS₂P`)** [Li2024]:
for every `1 ≤ N` and every length-doubling map `C : {0, 1}^N → {0, 1}^{2N}`, there exist a
canonical witness `w*` (`|w*| = avoidWitnessLen N`) and a canonical `2 * N`-bit string
`y* ∉ Range(C)` such that `avoidSelectBits C N w* w' = avoidSelectBits C N w' w* = y*` for EVERY
`w' : List Bool`. -/
theorem avoidSelectBits_spec {C : List Bool → List Bool} {N : ℕ} (hN : 1 ≤ N)
    (hC : ∀ x, x.length = N → (C x).length = 2 * N) :
    ∃ (wstar ystar : List Bool),
      wstar.length = avoidWitnessLen N ∧
      ystar.length = 2 * N ∧
      (∀ x : List Bool, x.length = N → C x ≠ ystar) ∧
      ∀ w' : List Bool,
        avoidSelectBits C N wstar w' = ystar ∧ avoidSelectBits C N w' wstar = ystar := by
  let D1star := canonicalHistreeDesc C N (4 * N) (f1 C N)
  let r₁ := D1star.rootSeed
  let D2star := canonicalHistreeDesc C N (4 * N) (f2 C N r₁)
  have hwf1 : D1star.wellFormed N (4 * N) = true :=
    canonicalHistreeDesc_wellFormed (fun j _ => length_f1 C N j)
  have hwf2 : D2star.wellFormed N (4 * N) = true :=
    canonicalHistreeDesc_wellFormed (fun j _ => length_f2 C N r₁ j)
  let L := descBitLen N (4 * N)
  let wstar := encodeDesc N (4 * N) D1star ++ encodeDesc N (4 * N) D2star
  have hl1 : (encodeDesc N (4 * N) D1star).length = L := length_encodeDesc hwf1
  have hdec1 : decodeDesc N (4 * N) (wstar.take L) = D1star := by
    simpa only [wstar, List.take_left' hl1, List.append_nil] using
      decodeDesc_encodeDesc_append hwf1 []
  have hdec2 : decodeDesc N (4 * N) (wstar.drop L) = D2star := by
    simpa only [wstar, List.drop_left' hl1, List.append_nil] using
      decodeDesc_encodeDesc_append hwf2 []
  let ystar : List Bool :=
    if D1star.isFailed then D1star.vL ++ D1star.vR
    else if D2star.isFailed then D2star.vL ++ D2star.vR
    else lexFirstNonImage C N D2star.rootSeed
  have hsel1 := selectDesc_honest hC (fun j _ => length_f1 C N j)
    fun _ _ _ _ hj ha₁ _ _ => res1_correct hN hC _ _ _ _ hj ha₁
  have hsel2 := selectDesc_honest hC (fun j _ => length_f2 C N r₁ j)
    fun _ _ _ _ hj ha₁ _ _ => res2_correct hN r₁ _ _ _ _ hj ha₁
  have hfail_spec (f : List Bool → List Bool) (hf_len : ∀ j, j.length = 4 * N → (f j).length = N)
      (hf : (canonicalHistreeDesc C N (4 * N) f).isFailed = true) :=
    let D := canonicalHistreeDesc C N (4 * N) f
    have ⟨_, _, _, _, hvL, hvR⟩ :=
      (HistreeDesc.wellFormed_iff_of_isFailed_true hf).1
        (canonicalHistreeDesc_wellFormed (C := C) hf_len)
    And.intro (by grind : (D.vL ++ D.vR).length = 2 * N)
      (canonicalHistreeDesc_failed_not_in_range hf_len hf)
  have hystar : ystar.length = 2 * N ∧ ∀ x : List Bool, x.length = N → C x ≠ ystar := by
    dsimp only [ystar]
    cases hf1 : D1star.isFailed
    · cases hf2 : D2star.isFailed
      · have hr₁_eval := canonicalHistreeDesc_inRange_eval hC (fun j _ => length_f1 C N j) hf1
        have hr₂_eval := canonicalHistreeDesc_inRange_eval hC (fun j _ => length_f2 C N r₁ j) hf2
        have htake_N (b : Bool) : (b :: List.replicate (N - 1) false).take N =
            b :: List.replicate (N - 1) false := List.take_of_length_le (by grind)
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          lexFirstNonImage_spec_of_validLeaf2 (r₁ := r₁) hN hC
            (fun y hy => inRangeViaG1_iff_of_validLeaf1 hC (fun j hj hv => by
              rw [hr₁_eval j hj, f1]
              simp only [hv, ↓reduceIte, htake_N, List.getD_cons_zero]) hy)
            fun j hj hv => by
              rw [hr₂_eval j hj, f2]
              simp only [hv, ↓reduceIte, htake_N, List.getD_cons_zero]
      · simpa only [Bool.false_eq_true, ↓reduceIte] using
          hfail_spec (f2 C N r₁) (fun j _ => length_f2 C N r₁ j) hf2
    · simpa only [↓reduceIte] using hfail_spec (f1 C N) (fun j _ => length_f1 C N j) hf1
  refine ⟨wstar, ystar, by grind [avoidWitnessLen, length_encodeDesc hwf2], hystar.1, hystar.2,
    fun w' => ?_⟩
  constructor <;>
    · unfold avoidSelectBits avoidSelect
      dsimp only
      rw [hdec1, hdec2]
      first | rw [(hsel1 _).1] | rw [(hsel1 _).2]
      cases hf1 : D1star.isFailed
      · simp only [hf1, Bool.false_eq_true, ↓reduceIte, ystar]
        first | rw [(hsel2 _).1] | rw [(hsel2 _).2]
      · simp [ystar, hf1, D1star]

/-! ### Polynomial-time computability of `avoidSelectBits` and `rangeAvoidance_sv_FS2P` -/

/-- Polynomial-time computability of `inRangeViaG1`, parametric in any polynomial-time map `C`. -/
theorem computableInPolyTime_inRangeViaG1 {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {r₁ y : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hr₁ : ComputableInPolyTime r₁ encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => inRangeViaG1 (C (par a)) (N a) (r₁ a) (y a)) encIn encBool := by
  let encPar := encProd (encProd encP encUnary) (encProd encBits encBits)
  have hstep : ComputableInPolyTime
      (fun p : ((π × ℕ) × (List Bool × List Bool)) × List Bool =>
        inRangeStep (C p.1.1.1) p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd encPar encBits) encBits := by
    have hggm := computableInPolyTime_ggmEval (encIn := encProd encPar encBits) (encP := encP)
      (C := C) (par := fun p : ((π × ℕ) × (List Bool × List Bool)) × List Bool => p.1.1.1)
      (N := fun p => p.1.1.2) (seed := fun p => p.1.2.1)
      (path := fun p => p.1.2.2 ++ (List.replicate (p.2.length + 1) false ++
        List.replicate (p.1.1.2 - 1 - p.2.length) true) ++
        (p.2 ++ [false] ++ List.replicate (p.1.1.2 - 1 - p.2.length) false))
      (by polytime) (by polytime) (by polytime) (by polytime) hC
    polytime [inRangeStep]
  have hloop : ComputableInPolyTime
      (fun a => (inRangeStep (C (par a)) (N a) (r₁ a) (y a))^[N a] []) encIn encBits :=
    ComputableInPolyTime.iterateWith (encPar := encPar) (encState := encBits)
      (par := fun a => ((par a, N a), (r₁ a, y a))) (count := N) (init := fun _ => [])
      (step := fun q p => inRangeStep (C q.1.1) q.1.2 q.2.1 q.2.2 p)
      (by polytime) hN (by polytime) hstep hN.polyBounded fun a i hi => by
        rwa [encBits_apply, length_inRangeStep_iterate]
  have hcl := computableInPolyTime_clampOut (encIn := encIn) hpar hN hloop hC
  polytime [inRangeViaG1]

/-- Polynomial-time computability of `lexFirstNonImage`, parametric in any polynomial-time map `C`.
-/
theorem computableInPolyTime_lexFirstNonImage {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {r₂ : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hr₂ : ComputableInPolyTime r₂ encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => lexFirstNonImage (C (par a)) (N a) (r₂ a)) encIn encBits := by
  let encPar := encProd (encProd encP encUnary) encBits
  have hstep : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × List Bool =>
        lexFirstStep (C p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd encPar encBits) encBits := by
    have hggm := computableInPolyTime_ggmEval (encIn := encProd encPar encBits) (encP := encP)
      (C := C) (par := fun p : ((π × ℕ) × List Bool) × List Bool => p.1.1.1)
      (N := fun p => p.1.1.2) (seed := fun p => p.1.2)
      (path := fun p => (List.replicate (p.2.length + 1) false ++
        List.replicate (2 * p.1.1.2 - 1 - p.2.length) true) ++
        (p.2 ++ [false] ++ List.replicate (2 * p.1.1.2 - 1 - p.2.length) false))
      (by polytime) (by polytime) (by polytime) (by polytime) hC
    polytime [lexFirstStep]
  exact ComputableInPolyTime.iterateWith (encPar := encPar) (encState := encBits)
    (par := fun a => ((par a, N a), r₂ a)) (count := fun a => 2 * N a) (init := fun _ => [])
    (step := fun q acc => lexFirstStep (C q.1.1) q.1.2 q.2 acc)
    (by polytime) (by polytime) (by polytime) hstep
    ((PolyBounded.const 2).mul hN.polyBounded) fun a i hi => by
      rwa [encBits_apply, length_lexFirstStep_iterate]

/-- Polynomial-time computability of `leafBit1`, parametric in any polynomial-time map `C`. -/
theorem computableInPolyTime_leafBit1 {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {j : γ → List Bool}
    {De : γ → HistreeDesc} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hj : ComputableInPolyTime j encIn encBits)
    (hDe : ComputableInPolyTime De encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => leafBit1 (C (par a)) (N a) (j a) (De a)) encIn encBool := by
  have hcl := computableInPolyTime_clampOut (encIn := encIn) (encP := encP) (C := C)
    hpar hN (by polytime : ComputableInPolyTime (fun a => (j a).drop (3 * N a)) encIn encBits) hC
  have hev (b : Bool) := computableInPolyTime_evalDesc (encIn := encIn) (encP := encP) (C := C)
    hpar hN hDe
    (node := fun a =>
      let r := (((j a).drop (2 * N a)).take (N a)).count true
      (j a).take (2 * N a) ++
        (List.replicate (N a - (r - 1)) false ++ List.replicate (r - 1) true) ++
        ((j a).drop (3 * N a)).take (N a - r) ++ [b] ++ List.replicate (r - 1) false)
    (by polytime) hC
  have hev0 := hev false
  have hev1 := hev true
  polytime [leafBit1, validLeaf1]

/-- Polynomial-time computability of `leafBit2`, parametric in any polynomial-time map `C`. -/
theorem computableInPolyTime_leafBit2 {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {r₁ j : γ → List Bool}
    {De : γ → HistreeDesc} {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hr₁ : ComputableInPolyTime r₁ encIn encBits)
    (hj : ComputableInPolyTime j encIn encBits)
    (hDe : ComputableInPolyTime De encIn encHistreeDesc)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime
      (fun a => leafBit2 (C (par a)) (N a) (r₁ a) (j a) (De a)) encIn encBool := by
  have hir := computableInPolyTime_inRangeViaG1 (encIn := encIn) (encP := encP) (C := C)
    hpar hN hr₁ (by polytime : ComputableInPolyTime (fun a => (j a).drop (2 * N a)) encIn encBits)
    hC
  have hev (b : Bool) := computableInPolyTime_evalDesc (encIn := encIn) (encP := encP) (C := C)
    hpar hN hDe
    (node := fun a =>
      let r := ((j a).take (2 * N a)).count true
      (List.replicate (2 * N a - (r - 1)) false ++ List.replicate (r - 1) true) ++
        ((j a).drop (2 * N a)).take (2 * N a - r) ++ [b] ++ List.replicate (r - 1) false)
    (by polytime) hC
  have hev0 := hev false
  have hev1 := hev true
  polytime [leafBit2, validLeaf2]

/-- **Polynomial-time computability of `avoidSelectBits`**, parametric in any polynomial-time
map `C : π → List Bool → List Bool`. -/
theorem computableInPolyTime_avoidSelectBits {γ π : Type} {encIn : γ ↪ List Bool}
    {encP : π ↪ List Bool} {par : γ → π} {N : γ → ℕ} {wY wN : γ → List Bool}
    {C : π → List Bool → List Bool}
    (hpar : ComputableInPolyTime par encIn encP)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hwY : ComputableInPolyTime wY encIn encBits)
    (hwN : ComputableInPolyTime wN encIn encBits)
    (hC : ComputableInPolyTime (fun p : π × List Bool => C p.1 p.2)
      (encProd encP encBits) encBits) :
    ComputableInPolyTime (fun a => avoidSelectBits (C (par a)) (N a) (wY a) (wN a))
      encIn encBits := by
  let encTail := encProd encBits (encProd encBits (encProd encBits encHistreeDesc))
  let encR1 := encProd (encProd encP encUnary) encTail
  let encR2 := encProd (encProd (encProd encP encUnary) encBits) encTail
  have hres1 : ComputableInPolyTime
      (fun p : (π × ℕ) × (List Bool × (List Bool × (List Bool × HistreeDesc))) =>
        res1 (C p.1.1) p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encR1 encBool := by
    have hlb1 := computableInPolyTime_leafBit1 (encIn := encR1) (encP := encP) (C := C)
      (par := fun p : (π × ℕ) × (List Bool × (List Bool × (List Bool × HistreeDesc))) => p.1.1)
      (N := fun p => p.1.2) (j := fun p => p.2.1) (De := fun p => p.2.2.2.2)
      (by polytime) (by polytime) (by polytime) (by polytime) hC
    polytime [res1, resolveBitLeaf]
  let D1Fn : γ → HistreeDesc := fun a =>
    selectDesc (C (par a)) (N a) (4 * N a) (res1 (C (par a)) (N a))
      (decodeDesc (N a) (4 * N a) ((wY a).take (descBitLen (N a) (4 * N a))))
      (decodeDesc (N a) (4 * N a) ((wN a).take (descBitLen (N a) (4 * N a))))
  have hD1 : ComputableInPolyTime D1Fn encIn encHistreeDesc :=
    computableInPolyTime_selectDesc (encIn := encIn) (C := fun (q : π × ℕ) => C q.1)
      (resolveLeaf := fun (q : π × ℕ) => res1 (C q.1) q.2)
      (hpar.prod hN) hN (by polytime) (by polytime) (by polytime) (by polytime) hres1
  have hres2 : ComputableInPolyTime
      (fun p : ((π × ℕ) × List Bool) × (List Bool × (List Bool × (List Bool × HistreeDesc))) =>
        res2 (C p.1.1.1) p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encR2 encBool := by
    have hlb2 := computableInPolyTime_leafBit2 (encIn := encR2) (encP := encP) (C := C)
      (par := fun p : ((π × ℕ) × List Bool) ×
          (List Bool × (List Bool × (List Bool × HistreeDesc))) => p.1.1.1)
      (N := fun p => p.1.1.2) (r₁ := fun p => p.1.2) (j := fun p => p.2.1)
      (De := fun p => p.2.2.2.2)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) hC
    polytime [res2, resolveBitLeaf]
  let D2Fn : γ → HistreeDesc := fun a =>
    selectDesc (C (par a)) (N a) (4 * N a) (res2 (C (par a)) (N a) (D1Fn a).rootSeed)
      (decodeDesc (N a) (4 * N a) ((wY a).drop (descBitLen (N a) (4 * N a))))
      (decodeDesc (N a) (4 * N a) ((wN a).drop (descBitLen (N a) (4 * N a))))
  have hD2 : ComputableInPolyTime D2Fn encIn encHistreeDesc :=
    computableInPolyTime_selectDesc (encIn := encIn)
      (C := fun (q : (π × ℕ) × List Bool) => C q.1.1)
      (resolveLeaf := fun (q : (π × ℕ) × List Bool) => res2 (C q.1.1) q.1.2 q.2)
      ((hpar.prod hN).prod (by polytime)) hN (by polytime) (by polytime) (by polytime)
      (by polytime) hres2
  have hlex := computableInPolyTime_lexFirstNonImage (encIn := encIn) hpar hN
    (r₂ := fun a => (D2Fn a).rootSeed) (by polytime) hC
  polytime [avoidSelectBits, avoidSelect]

/-- Single-valued `FS₂P` Range-Avoidance selector for multi-output De Morgan circuits
(`CircuitCode` with `2 * N` output wires) [Li2024]. -/
def avoidCircuitSelector : CircuitCode × (List Bool × List Bool) → List Bool
  | (code, (wY, wN)) => avoidSelectBits (evalCircuitOutputs code) (code.2.length / 2) wY wN

/-- **Single-valued `FS₂P` Range Avoidance for De Morgan circuits** (`Avoid ∈ sv-FS₂P`) [Li2024]:
`avoidCircuitSelector` runs in polynomial time, and for every `1 ≤ N` and every De Morgan circuit
`c : Circuit signature N (2 * N)`, there exist a canonical witness `w*` of polynomial length and a
canonical non-image `y* ∉ Range(c)` selected symmetrically against every challenger `w'`. -/
theorem rangeAvoidance_sv_FS2P :
    ComputableInPolyTime avoidCircuitSelector (encProd encCode (encProd encBits encBits)) encBits ∧
    ∃ p : Polynomial ℕ, ∀ {N : ℕ}, 1 ≤ N → ∀ c : Circuit signature N (2 * N),
      ∃ (wstar ystar : List Bool),
        wstar.length = p.eval (encCode c.code).length ∧
        ystar.length = 2 * N ∧
        (∀ x : Fin N → Bool, List.ofFn (c.eval interpretation x) ≠ ystar) ∧
        ∀ w' : List Bool, w'.length = p.eval (encCode c.code).length →
          avoidCircuitSelector (c.code, (wstar, w')) = ystar ∧
          avoidCircuitSelector (c.code, (w', wstar)) = ystar := by
  obtain ⟨p, hp⟩ := (show ComputableInPolyTime
      (fun code : CircuitCode => avoidWitnessLen (code.2.length / 2)) encCode encUnary by
    polytime [avoidWitnessLen]).polyBounded.exists_polynomial
  refine ⟨(computableInPolyTime_avoidSelectBits (C := evalCircuitOutputs)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).of_enc_eq fun _ => rfl,
    p, fun {N} hN c => ?_⟩
  have hN_eq : c.code.2.length / 2 = N := by grind [Circuit.code]
  obtain ⟨wstar₀, ystar, hw₀, hystar_len, hnon, hsel⟩ :=
    avoidSelectBits_spec (C := evalCircuitOutputs c.code) hN fun x hx => by
      rw [← BitString.ofFn_ofList hx, evalCircuitOutputs_code, List.length_ofFn]
  have hle_p : avoidWitnessLen N ≤ p.eval (encCode c.code).length := by
    simpa only [hN_eq] using hp c.code
  let wstar := wstar₀ ++ List.replicate (p.eval (encCode c.code).length - avoidWitnessLen N) false
  have hL_le : descBitLen N (4 * N) ≤ wstar₀.length := by grind [avoidWitnessLen]
  have htake : wstar.take (descBitLen N (4 * N)) = wstar₀.take (descBitLen N (4 * N)) :=
    List.take_append_of_le_length hL_le
  have hdec_drop : decodeDesc N (4 * N) (wstar.drop (descBitLen N (4 * N))) =
      decodeDesc N (4 * N) (wstar₀.drop (descBitLen N (4 * N))) := by
    rw [List.drop_append_of_le_length hL_le]
    exact decodeDesc_append_of_le (by grind [avoidWitnessLen]) _
  exact ⟨wstar, ystar, by grind, hystar_len,
    fun x hx => hnon (List.ofFn x) List.length_ofFn ((evalCircuitOutputs_code c x).trans hx),
    fun w' _ => by
      simpa only [avoidCircuitSelector, avoidSelectBits, hN_eq, htake, hdec_drop] using hsel w'⟩

end Cslib.Complexity
