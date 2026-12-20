/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.DepthHierarchy
public import CslibFrontier.Computability.Complexity.Classes.P.Slices
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time witness languages for the Raz–McKenzie monotone depth hierarchy

This module proves that the separating languages of
`CslibFrontier/Computability/Circuit/Monotone/DepthHierarchy.lean` lie in canonical polynomial time
`Cslib.Complexity.P encBits` (decided by explicit multi-tape Turing machines with zero smuggled
witnesses). [RazMcKenzie1999] (Combinatorica 19(3):403–435; exact theorem/page locators unverified
against the journal PDF) separates the monotone `NC` hierarchy (`i ≥ 1`) and `mNC ⊊ mP` via
`DART`/`Gen` with an index-style gadget, and [GoosPitassiWatson2018] (Theorem 3) proves
index-gadget deterministic lifting; this formalization lifts `PebblingSearch (pyramid h)` with the
inner-product-mod-2 gadget via `BitStringLifting` ([ChattopadhyayFilmusKorothMeirPitassi2021],
arXiv:1904.13056v4, Lemma 3.9 and Section 4.1; main theorem locator unverified) and certifies
`P encBits` membership of the resulting separating languages:

1. **Polynomial-time bottom-up pyramid evaluator (`pyramidListEval`):** given unary parameters
   `(h, M)` (with `M = 2 ^ b`) and a bit string `w : List Bool` of length `pyramidInputSize h b`,
   bottom-up dynamic programming across the `h + 1` levels of `pyramid h` evaluates
   `pyramidPebbleFn h b` directly on the explicit computable indexing `pyramidInputEquiv h b` in
   polynomial time on multi-tape Turing machines.
2. **Strict hierarchy inside `P` (`monotoneHierarchyLang_mem_P`,
   `P_inter_MonotoneNC_ssubset_succ`):** for every `i : ℕ`, the witness language
   `monotoneHierarchyLang i` lies in `P encBits ∩ MonotoneNC (i + 1)` and outside `MonotoneNC i`,
   yielding `(P encBits ∩ MonotoneNC i) ⊂ (P encBits ∩ MonotoneNC (i + 1))`.
3. **Strict separation `P ∩ mNC ⊊ P ∩ mP/poly` (`monotonePolyLang_mem_P`,
   `P_inter_MonotoneNCAll_ssubset_MonotonePPoly`):** the witness language `monotonePolyLang` lies
   in `P encBits ∩ MonotonePPoly` (with `≤ 3 * n + 1`-gate monotone circuits) yet outside
   `MonotoneNCAll`, yielding `(P encBits ∩ MonotoneNCAll) ⊂ (P encBits ∩ MonotonePPoly)`.

**Scope note.** The circuit classes `MonotoneNC i`, `MonotoneNCAll`, and `MonotonePPoly` are
non-uniform (matching `Cslib.Circuits.Monotone.DepthHierarchy`); this module proves polynomial-time
decidability of the separating languages in `P encBits`, not uniform generation of the witness
monotone circuits.

## Main results

* `Cslib.Circuits.Monotone.monotoneHierarchyLang_mem_P`:
  `(monotoneHierarchyLang i : Set (List Bool)) ∈ P encBits` for every `i : ℕ`.
* `Cslib.Circuits.Monotone.monotonePolyLang_mem_P`:
  `(monotonePolyLang : Set (List Bool)) ∈ P encBits`.
* `Cslib.Circuits.Monotone.P_inter_MonotoneNC_ssubset_succ`:
  `(P encBits ∩ MonotoneNC i) ⊂ (P encBits ∩ MonotoneNC (i + 1))` for every `i : ℕ`.
* `Cslib.Circuits.Monotone.P_inter_MonotoneNCAll_ssubset_MonotonePPoly`:
  `(P encBits ∩ MonotoneNCAll) ⊂ (P encBits ∩ MonotonePPoly)`.

## References

* [R. Raz and P. McKenzie, *Separation of the Monotone NC Hierarchy*][RazMcKenzie1999] (locator
  unverified)
* [M. Göös, T. Pitassi, and T. Watson, *Deterministic Communication vs. Partition
  Number*][GoosPitassiWatson2018], Theorem 3
* [A. Chattopadhyay, Y. Filmus, S. Koroth, O. Meir, and T. Pitassi, *Query-to-Communication Lifting
  Using Low-Discrepancy Gadgets*][ChattopadhyayFilmusKorothMeirPitassi2021], arXiv:1904.13056v4,
  Lemma 3.9 and Section 4.1 (main theorem locator unverified)
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.BitString Cslib.Complexity Cslib.Pebbling Turing.MultiTapeTM

/-! ## Bottom-up list evaluator for `pyramidPebbleFn` -/

/-- Level-`0` reachability table of `pyramid h` stored as a flat `List Bool` of length
`(h + 1) * M` (where `M = 2 ^ b`), indexed at `j * M + a`. -/
private def pyramidInitLevel (h M : ℕ) (w : List Bool) : List Bool :=
  let M3 := M * (M * M)
  let base := h * (h + 1) / 2
  (List.range ((h + 1) * M)).map fun p =>
    let j := p / M
    let a := p % M
    (w[(base + j) * M3 + a]?).getD false

/-- One bottom-up dynamic-programming layer step from level `k` (`cur` of length `(h + 1 - k) * M`)
to level `k + 1` (`next` of length `(h - k) * M`). -/
private def pyramidNextLevel (h M : ℕ) (w : List Bool) (state : ℕ × List Bool) : ℕ × List Bool :=
  let k := state.1
  let cur := state.2
  let M2 := M * M
  let M3 := M * M2
  let base := (h - (k + 1)) * (h - (k + 1) + 1) / 2
  let next := (List.range ((h - k) * M)).map fun p =>
    let j := p / M
    let a := p % M
    (List.range M2).any fun q =>
      let a₁ := q / M
      let a₂ := q % M
      ((cur[j * M + a₁]?).getD false && (cur[(j + 1) * M + a₂]?).getD false) &&
        (w[(base + j) * M3 + q * M + a]?).getD false
  (k + 1, next)

/-- Complete bottom-up evaluator for `pyramidPebbleFn h b` on a raw bit list `w` with unary
parameters `h` and `M = 2 ^ b`. -/
private def pyramidListEval (h M : ℕ) (w : List Bool) : Bool :=
  let M3 := M * (M * M)
  let top := ((pyramidNextLevel h M w)^[h] (0, pyramidInitLevel h M w)).2
  let sinkBase := PyramidVertex.count h * M3
  (List.range M).any fun a =>
    (top[a]?).getD false && (w[sinkBase + a]?).getD false

private theorem fst_iterate_pyramidNextLevel (h M : ℕ) (w : List Bool) (r : ℕ) :
    ((pyramidNextLevel h M w)^[r] (0, pyramidInitLevel h M w)).1 = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (· + 1) ih

private theorem length_snd_iterate_pyramidNextLevel (h M : ℕ) (w : List Bool) (r : ℕ) :
    ((pyramidNextLevel h M w)^[r] (0, pyramidInitLevel h M w)).2.length = (h + 1 - r) * M := by
  cases r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, pyramidInitLevel, List.length_map,
      List.length_range]
  | succ r =>
    rw [Function.iterate_succ_apply']
    simp only [pyramidNextLevel, fst_iterate_pyramidNextLevel, List.length_map, List.length_range,
      Nat.succ_sub_succ]

private theorem pyramidInitLevel_spec (h b : ℕ) (w : List Bool)
    (j : ℕ) (hj : 0 + j ≤ h) (a : BitString b) :
    ((pyramidInitLevel h (2 ^ b) w)[j * 2 ^ b + (BitString.equivFin b a).val]?).getD false =
      pyramidReachable h b (ofList (pyramidInputSize h b) w ∘ pyramidInputEquiv h b) 0 j hj a := by
  have ha_lt := (BitString.equivFin b a).isLt
  have hp_lt : j * 2 ^ b + (BitString.equivFin b a).val < (h + 1) * 2 ^ b := by nlinarith
  have h8 : 8 ^ b = 2 ^ b * (2 ^ b * 2 ^ b) := by rw [← mul_pow, ← mul_pow]; rfl
  have hidx : (h * (h + 1) / 2 + j) * (2 ^ b * (2 ^ b * 2 ^ b)) +
        (BitString.equivFin b a).val =
      (pyramidInputEquiv h b (.node ⟨0, j, hj⟩ (fun _ => false) (fun _ => false) a)).val := by
    rw [val_pyramidInputEquiv_node]
    simp only [PyramidVertex.index, Nat.sub_zero, val_equivFin_false, zero_mul, zero_add, h8]
  simp only [pyramidInitLevel, List.getElem?_map, List.getElem?_range hp_lt, Option.map_some,
    Option.getD_some, Nat.mul_add_div_of_lt j ha_lt, Nat.mul_add_mod_of_lt (a := j) ha_lt,
    pyramidReachable, Function.comp_apply, ofList, List.getD_eq_getElem?_getD, hidx]

private theorem pyramidNextEntry_idx (h b k j : ℕ) (hj : k + 1 + j ≤ h)
    (a₁ a₂ a : BitString b) :
    ((h - (k + 1)) * (h - (k + 1) + 1) / 2 + j) * (2 ^ b * (2 ^ b * 2 ^ b)) +
      ((BitString.equivFin b a₁).val * 2 ^ b + (BitString.equivFin b a₂).val) * 2 ^ b +
      (BitString.equivFin b a).val =
    (pyramidInputEquiv h b (.node ⟨k + 1, j, hj⟩ a₁ a₂ a)).val := by
  have h8 : 8 ^ b = 2 ^ b * (2 ^ b * 2 ^ b) := by rw [← mul_pow, ← mul_pow]; rfl
  rw [val_pyramidInputEquiv_node]
  simp only [PyramidVertex.index, h8]
  ring

private theorem pyramidNextLevel_step_spec (h b : ℕ) (w : List Bool) (k : ℕ) (hk : k + 1 ≤ h)
    (ih : ∀ (j : ℕ) (hj : k + j ≤ h) (a : BitString b),
      (((pyramidNextLevel h (2 ^ b) w)^[k]
        (0, pyramidInitLevel h (2 ^ b) w)).2[j * 2 ^ b + (BitString.equivFin b a).val]?).getD
        false =
        pyramidReachable h b (ofList (pyramidInputSize h b) w ∘ pyramidInputEquiv h b) k j hj a)
    (j : ℕ) (hj : k + 1 + j ≤ h) (a : BitString b) :
    (((pyramidNextLevel h (2 ^ b) w)^[k + 1]
      (0, pyramidInitLevel h (2 ^ b) w)).2[j * 2 ^ b + (BitString.equivFin b a).val]?).getD
      false =
      pyramidReachable h b (ofList (pyramidInputSize h b) w ∘ pyramidInputEquiv h b)
        (k + 1) j hj a := by
  have hMpos := Nat.two_pow_pos b
  have ha_lt := (BitString.equivFin b a).isLt
  have hp_lt : j * 2 ^ b + (BitString.equivFin b a).val < (h - k) * 2 ^ b := by
    nlinarith [show j + 1 ≤ h - k by omega]
  rw [Function.iterate_succ_apply']
  simp only [pyramidNextLevel, fst_iterate_pyramidNextLevel, List.getElem?_map,
    List.getElem?_range hp_lt, Option.map_some, Option.getD_some,
    Nat.mul_add_div_of_lt j ha_lt, Nat.mul_add_mod_of_lt (a := j) ha_lt]
  rw [pyramidReachable, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨q, hq_lt, ⟨h1, h2⟩, h3⟩
    let a₁ := (BitString.equivFin b).symm ⟨q / 2 ^ b, (Nat.div_lt_iff_lt_mul hMpos).2 hq_lt⟩
    let a₂ := (BitString.equivFin b).symm ⟨q % 2 ^ b, Nat.mod_lt q hMpos⟩
    have ha₁ := ih j (by omega) a₁
    have ha₂ := ih (j + 1) (by omega) a₂
    simp only [a₁, a₂, Equiv.apply_symm_apply] at ha₁ ha₂
    refine ⟨a₁, a₂, ha₁.symm.trans h1, ha₂.symm.trans h2, ?_⟩
    simpa only [Function.comp_apply, ofList, List.getD_eq_getElem?_getD,
      ← pyramidNextEntry_idx h b k j hj a₁ a₂ a, a₁, a₂, Equiv.apply_symm_apply,
      mul_comm (q / 2 ^ b), Nat.div_add_mod] using h3
  · rintro ⟨a₁, a₂, h₁, h₂, hnode⟩
    have hi₁ := (BitString.equivFin b a₁).isLt
    have hi₂ := (BitString.equivFin b a₂).isLt
    refine ⟨(BitString.equivFin b a₁).val * 2 ^ b + (BitString.equivFin b a₂).val, by nlinarith,
      ⟨by rwa [Nat.mul_add_div_of_lt _ hi₂, ih j (by omega) a₁],
       by rwa [Nat.mul_add_mod_of_lt (a := _) hi₂, ih (j + 1) (by omega) a₂]⟩, ?_⟩
    simpa only [Function.comp_apply, ofList, List.getD_eq_getElem?_getD,
      ← pyramidNextEntry_idx h b k j hj a₁ a₂ a] using hnode

private theorem iterate_pyramidNextLevel_spec (h b : ℕ) (w : List Bool) :
    ∀ (k : ℕ), k ≤ h →
      ∀ (j : ℕ) (hj : k + j ≤ h) (a : BitString b),
        (((pyramidNextLevel h (2 ^ b) w)^[k]
          (0, pyramidInitLevel h (2 ^ b) w)).2[j * 2 ^ b + (BitString.equivFin b a).val]?).getD
          false =
          pyramidReachable h b (ofList (pyramidInputSize h b) w ∘ pyramidInputEquiv h b) k j hj a
  | 0, _, j, hj, a => pyramidInitLevel_spec h b w j hj a
  | k + 1, hk, j, hj, a =>
    pyramidNextLevel_step_spec h b w k hk (iterate_pyramidNextLevel_spec h b w k (by omega)) j hj a

private theorem pyramidListEval_eq_pyramidPebbleFn (h b : ℕ) (w : List Bool) :
    pyramidListEval h (2 ^ b) w =
      pyramidPebbleFn h b (ofList (pyramidInputSize h b) w) := by
  rw [pyramidListEval, pyramidPebbleFn_apply, pyramidEval, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true]
  have htop := iterate_pyramidNextLevel_spec h b w h le_rfl 0 (by omega)
  have h8 : 8 ^ b = 2 ^ b * (2 ^ b * 2 ^ b) := by rw [← mul_pow, ← mul_pow]; rfl
  constructor
  · rintro ⟨ia, hia, hr, hs⟩
    let a := (BitString.equivFin b).symm ⟨ia, hia⟩
    have ha := htop a
    simp only [a, Equiv.apply_symm_apply, zero_mul, zero_add] at ha
    refine ⟨a, ha.symm.trans hr,
      by simpa only [Function.comp_apply, ofList, List.getD_eq_getElem?_getD,
        val_pyramidInputEquiv_sink, a, Equiv.apply_symm_apply, h8] using hs⟩
  · rintro ⟨a, hr, hs⟩
    exact ⟨(BitString.equivFin b a).val, (BitString.equivFin b a).isLt,
      by simpa only [zero_mul, zero_add] using (htop a).trans hr,
      by simpa only [Function.comp_apply, ofList, List.getD_eq_getElem?_getD,
        val_pyramidInputEquiv_sink, h8] using hs⟩

/-! ## Polynomial-time certificates for `pyramidListEval` and scheduled pyramid languages -/

/-- Input parameters `(height, fanout, word)` for bottom-up pyramid evaluation. -/
private structure PyramidEvalArgs where
  /-- Pyramid height `h` (in unary). -/
  height : ℕ
  /-- Branching fanout `M = 2 ^ b` (in unary). -/
  fanout : ℕ
  /-- Flattened input bitstring `w`. -/
  word : List Bool

/-- Right-nested `encProd` layout for `PyramidEvalArgs`:
`encProd encUnary (encProd encUnary encBits)` in field order `(height, fanout, word)`, with
`height` and `fanout` in unary (`encUnary`) and `word` as raw bits (`encBits`). Purely private
flattened helper layout; no public encoded words change. -/
private enc_structure encEvalArgs : PyramidEvalArgs where
  height : encUnary,
  fanout : encUnary,
  word : encBits

/-- Inner entry-evaluation query `(args, level, cur, pos, quad)` for `pyramidNextLevel`. -/
private structure PyramidNextEntryIn where
  /-- Pyramid evaluation parameters `(h, M, w)`. -/
  args : PyramidEvalArgs
  /-- Completed level index `k` (in unary). -/
  level : ℕ
  /-- Bitvector of the current level `cur`. -/
  cur : List Bool
  /-- Target vertex-label index `p = j * M + a` (in unary). -/
  pos : ℕ
  /-- Candidate child-pair index `q = a₁ * M + a₂` (in unary). -/
  quad : ℕ

/-- Right-nested `encProd` layout for `PyramidNextEntryIn`:
`encProd encEvalArgs (encProd encUnary (encProd encBits (encProd encUnary encUnary)))` in field
order `(args, level, cur, pos, quad)`, with `level`, `pos`, and `quad` in unary (`encUnary`) and
`cur` as raw bits (`encBits`). Purely private flattened helper layout; no public encoded words
change. -/
private enc_structure encNextEntryIn : PyramidNextEntryIn where
  args : encEvalArgs,
  level : encUnary,
  cur : encBits,
  pos : encUnary,
  quad : encUnary

private abbrev encLayerState : (ℕ × List Bool) ↪ List Bool :=
  encProd encUnary encBits

@[fun_prop]
private theorem computableInPolyTime_pyramidVertexCount {α : Type} {input : α ↪ List Bool}
    {hFn : α → ℕ} (hh : ComputableInPolyTime hFn input encUnary) :
    ComputableInPolyTime (fun a => PyramidVertex.count (hFn a)) input encUnary := by
  unfold PyramidVertex.count
  polytime

private theorem computableInPolyTime_pyramidInitLevel :
    ComputableInPolyTime
      (fun p : PyramidEvalArgs => (0, pyramidInitLevel p.height p.fanout p.word))
      encEvalArgs encLayerState := by
  polytime [pyramidInitLevel]

private theorem computableInPolyTime_pyramidNextEntry :
    ComputableInPolyTime
      (fun s : PyramidNextEntryIn =>
        let h := s.args.height
        let M := s.args.fanout
        let w := s.args.word
        let k := s.level
        let cur := s.cur
        let p := s.pos
        let q := s.quad
        let j := p / M
        let a := p % M
        let a₁ := q / M
        let a₂ := q % M
        let base := (h - (k + 1)) * (h - (k + 1) + 1) / 2
        let M3 := M * (M * M)
        ((cur[j * M + a₁]?).getD false && (cur[(j + 1) * M + a₂]?).getD false) &&
          (w[(base + j) * M3 + q * M + a]?).getD false)
      encNextEntryIn encBool := by
  polytime

private theorem computableInPolyTime_pyramidNextLevel :
    ComputableInPolyTime
      (fun q : PyramidEvalArgs × (ℕ × List Bool) =>
        pyramidNextLevel q.1.height q.1.fanout q.1.word q.2)
      (encProd encEvalArgs encLayerState) encLayerState := by
  unfold pyramidNextLevel
  refine (by polytime : ComputableInPolyTime
    (fun q : PyramidEvalArgs × (ℕ × List Bool) => q.2.1 + 1)
    (encProd encEvalArgs encLayerState) encUnary).prod ?_
  refine ComputableInPolyTime.mapToBitsWithInput (by polytime) ?_
  have hmk : ComputableInPolyTime
      (fun s : ((PyramidEvalArgs × (ℕ × List Bool)) × ℕ) × ℕ =>
        PyramidNextEntryIn.mk s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2)
      (encProd (encProd (encProd encEvalArgs encLayerState) encUnary) encUnary)
      encNextEntryIn := by
    polytime
  exact ComputableInPolyTime.anyWithEncoding (encA := encUnary) (encL := encList encUnary)
    (computableInPolyTime_pyramidNextEntry.comp hmk) .id' (by polytime)

private theorem computableInPolyTime_pyramidListEval :
    ComputableInPolyTime (fun p : PyramidEvalArgs => pyramidListEval p.height p.fanout p.word)
      encEvalArgs encBool := by
  have hiter : ComputableInPolyTime
      (fun p : PyramidEvalArgs =>
        (pyramidNextLevel p.height p.fanout p.word)^[p.height]
          (0, pyramidInitLevel p.height p.fanout p.word))
      encEvalArgs encLayerState :=
    ComputableInPolyTime.iterateWith (encPar := encEvalArgs) (encState := encLayerState)
      .id' (by polytime) computableInPolyTime_pyramidInitLevel computableInPolyTime_pyramidNextLevel
      (bound := fun p => 2 * p.height + 1 + (p.height + 1) * p.fanout)
      (by simpa only [encUnary_apply, List.length_replicate] using
        (by polytime : ComputableInPolyTime
          (fun p : PyramidEvalArgs => 2 * p.height + 1 + (p.height + 1) * p.fanout)
          encEvalArgs encUnary).polyBounded_length)
      fun p r hr => by
        simp only [encLayerState, length_encProd, encUnary_apply, encBits_apply,
          List.length_replicate, fst_iterate_pyramidNextLevel,
          length_snd_iterate_pyramidNextLevel]
        have := Nat.mul_le_mul_right p.fanout (Nat.sub_le (p.height + 1) r)
        omega
  dsimp only [pyramidListEval]
  refine ComputableInPolyTime.anyWithEncoding (encA := encUnary) (encL := encList encUnary)
    (test := fun q : PyramidEvalArgs × ℕ =>
      (((pyramidNextLevel q.1.height q.1.fanout q.1.word)^[q.1.height]
        (0, pyramidInitLevel q.1.height q.1.fanout q.1.word)).2[q.2]?).getD false &&
        (q.1.word[PyramidVertex.count q.1.height *
          (q.1.fanout * (q.1.fanout * q.1.fanout)) + q.2]?).getD false)
    ?_ .id' (by polytime)
  have htop : ComputableInPolyTime
      (fun q : PyramidEvalArgs × ℕ =>
        ((pyramidNextLevel q.1.height q.1.fanout q.1.word)^[q.1.height]
          (0, pyramidInitLevel q.1.height q.1.fanout q.1.word)).2)
      (encProd encEvalArgs encUnary) encBits := by polytime
  polytime

private theorem computableInPolyTime_pyramidInputSize_binary {α : Type} {input : α ↪ List Bool}
    {hFn bFn : α → ℕ}
    (hh : ComputableInPolyTime hFn input encUnary)
    (hb : ComputableInPolyTime bFn input encUnary) :
    ComputableInPolyTime (fun a => pyramidInputSize (hFn a) (bFn a)) input encNat := by
  polytime [pyramidInputSize]

private theorem findGreatest_eq_unique {L : ℕ → ℕ} (hmono : StrictMono L) {n B r : ℕ}
    (hr : L r = n) (hrB : r ≤ B) :
    Nat.findGreatest (fun k => L k = n) B = r := by
  have hspec : L (Nat.findGreatest (fun k => L k = n) B) = n :=
    Nat.findGreatest_spec (P := fun k => L k = n) hrB hr
  exact hmono.injective (hspec.trans hr.symm)

private theorem computableInPolyTime_pyramidScheduleDecider
    {hFn bFn : ℕ → ℕ} {boundFn : ℕ → ℕ}
    (hh_r : ComputableInPolyTime hFn encUnary encUnary)
    (hb_r : ComputableInPolyTime bFn encUnary encUnary)
    (hbound : ComputableInPolyTime (fun w : List Bool => boundFn w.length) encBits encUnary) :
    ComputableInPolyTime
      (fun w : List Bool =>
        let r₀ := Nat.findGreatest (fun r => pyramidInputSize (hFn r) (bFn r) = w.length)
          (boundFn w.length)
        decide (pyramidInputSize (hFn r₀) (bFn r₀) = w.length) &&
          pyramidListEval (hFn r₀) (min w.length (2 ^ bFn r₀)) w)
      encBits encBool := by
  have hpred : ComputableInPolyTime
      (fun p : List Bool × ℕ => decide (pyramidInputSize (hFn p.2) (bFn p.2) = p.1.length))
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.decide_eq'
      (computableInPolyTime_pyramidInputSize_binary (by polytime) (by polytime))
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have hr0 := ComputableInPolyTime.findGreatest
    (predicate := fun w r => pyramidInputSize (hFn r) (bFn r) = w.length) hbound hpred
  have hM_w := ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.length_bits
    (ComputableInPolyTime.binary_two_pow.comp (hb_r.comp hr0))
  have heval := computableInPolyTime_pyramidListEval.comp
    (encEvalArgs_mk_polyTime (hh_r.comp hr0) hM_w .id')
  polytime

open Classical in
private theorem pyramidScheduleLang_mem_P
    {hFn bFn : ℕ → ℕ} {boundFn : ℕ → ℕ}
    (hmono : StrictMono fun r => pyramidInputSize (hFn r) (bFn r))
    (hle : ∀ {r n : ℕ}, pyramidInputSize (hFn r) (bFn r) = n → r ≤ boundFn n)
    (hh_r : ComputableInPolyTime hFn encUnary encUnary)
    (hb_r : ComputableInPolyTime bFn encUnary encUnary)
    (hbound : ComputableInPolyTime (fun w : List Bool => boundFn w.length) encBits encUnary)
    {L : Language Bool}
    (hmem : ∀ w : List Bool, w ∈ L ↔
      (if h : ∃ r : ℕ, pyramidInputSize (hFn r) (bFn r) = w.length then
        fun x => pyramidPebbleFn (hFn (Classical.choose h)) (bFn (Classical.choose h))
          (x ∘ Fin.cast (Classical.choose_spec h))
      else fun _ => false) (ofList w.length w) = true) :
    (L : Set (List Bool)) ∈ P encBits := by
  refine ⟨_, computableInPolyTime_pyramidScheduleDecider hh_r hb_r hbound, fun w => ?_⟩
  change w ∈ L ↔ _
  rw [hmem w]
  set r₀ := Nat.findGreatest (fun r => pyramidInputSize (hFn r) (bFn r) = w.length)
    (boundFn w.length)
  by_cases hex : ∃ r : ℕ, pyramidInputSize (hFn r) (bFn r) = w.length
  · obtain ⟨r, hr⟩ := hex
    simp only [show ∃ r' : ℕ, pyramidInputSize (hFn r') (bFn r') = w.length from ⟨r, hr⟩,
      ↓reduceDIte]
    generalize_proofs hp pf
    have hcr : Classical.choose hp = r := hmono.injective ((Classical.choose_spec hp).trans hr.symm)
    generalize Classical.choose hp = c at pf hcr ⊢
    subst c
    rw [show r₀ = r from findGreatest_eq_unique hmono hr (hle hr), decide_eq_true hr,
      Nat.min_eq_right (by rw [← hr]; simp only [pyramidInputSize]; omega),
      pyramidListEval_eq_pyramidPebbleFn, Bool.true_and]
    rfl
  · simp only [hex, ↓reduceDIte, show pyramidInputSize (hFn r₀) (bFn r₀) ≠ w.length from
      fun h => hex ⟨r₀, h⟩, decide_false, Bool.false_and]

/-! ## `P`-membership of `monotoneHierarchyLang i` and `monotonePolyLang` -/

private theorem le_log_of_hierInputLen_eq {i r n : ℕ} (h : hierInputLen i r = n) :
    r ≤ Nat.log 2 n := by
  have hpow : 2 ^ (r + 1) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (r + 1) _)).trans
      ((Nat.le_add_left (2 ^ hierBits i r) _).trans_eq h)
  have := Nat.le_log_of_pow_le (by decide) hpow
  omega

/-- **Polynomial-time decidability of `monotoneHierarchyLang i`**: for every `i : ℕ`, the monotone
hierarchy witness language `monotoneHierarchyLang i` belongs to `Cslib.Complexity.P encBits` on
canonical multi-tape Turing machines. -/
theorem monotoneHierarchyLang_mem_P (i : ℕ) :
    (monotoneHierarchyLang i : Set (List Bool)) ∈ P encBits :=
  pyramidScheduleLang_mem_P (hFn := hierHeight i) (bFn := hierBits i) (boundFn := Nat.log 2)
    (hierInputLen_strictMono i) le_log_of_hierInputLen_eq
    (by polytime [hierHeight]) (by polytime [hierBits, hierHeight])
    (ComputableInPolyTime.unary_log_two.comp ComputableInPolyTime.length_bits)
    fun _ => mem_ofSlices_iff _ _

private theorem le_of_polyInputLen_eq {r n : ℕ} (h : polyInputLen r = n) : r ≤ n := by
  rw [← h]
  simp only [polyInputLen, pyramidInputSize, PyramidVertex.count]
  have hv : r + 1 ≤ (r + 1 + 1) * (r + 1 + 2) / 2 := by
    have : 2 * (r + 1) ≤ (r + 1 + 1) * (r + 1 + 2) := by nlinarith
    omega
  exact (Nat.le_succ r).trans ((Nat.mul_one _).symm.trans_le
    (Nat.mul_le_mul hv (Nat.one_le_pow _ _ (by decide))) |>.trans (Nat.le_add_right _ _))

/-- **Polynomial-time decidability of `monotonePolyLang`**: the linear-size monotone-circuit
witness language `monotonePolyLang` (separating `MonotoneNCAll` from `MonotonePPoly`) belongs to
`Cslib.Complexity.P encBits` on canonical multi-tape Turing machines. -/
theorem monotonePolyLang_mem_P :
    (monotonePolyLang : Set (List Bool)) ∈ P encBits :=
  pyramidScheduleLang_mem_P (hFn := fun r => r + 1) (bFn := polyBits) (boundFn := id)
    polyInputLen_strictMono le_of_polyInputLen_eq (by polytime) (by polytime [polyBits])
    ComputableInPolyTime.length_bits fun _ => mem_ofSlices_iff _ _

/-! ## Strict separations `P ∩ mNCⁱ ⊊ P ∩ mNCⁱ⁺¹` and `P ∩ mNC ⊊ P ∩ mP/poly` -/

/-- **Raz–McKenzie monotone NC hierarchy witnessed inside `P`** [RazMcKenzie1999] (Combinatorica
19(3):403–435, locator unverified): for every `i : ℕ`,
`(P encBits ∩ MonotoneNC i) ⊂ (P encBits ∩ MonotoneNC (i + 1))`, witnessed by the polynomial-time
decidable language `monotoneHierarchyLang i` (with non-uniform `MonotoneNC (i + 1)` circuits). -/
theorem P_inter_MonotoneNC_ssubset_succ (i : ℕ) :
    ((P encBits : Set (Language Bool)) ∩ MonotoneNC i) ⊂
      ((P encBits : Set (Language Bool)) ∩ MonotoneNC (i + 1)) :=
  Set.ssubset_iff_subset_ne.2
    ⟨Set.inter_subset_inter_right _ (MonotoneNC_mono (Nat.le_succ i)), fun heq =>
      monotoneHierarchyLang_notMem i
        ((heq ▸ ⟨monotoneHierarchyLang_mem_P i, monotoneHierarchyLang_mem_succ i⟩ :
          monotoneHierarchyLang i ∈ ((P encBits : Set (Language Bool)) ∩ MonotoneNC i)).2)⟩

/-- **Strict separation `P ∩ mNC ⊊ P ∩ mP/poly`** [RazMcKenzie1999] (Combinatorica 19(3):403–435,
locator unverified): `(P encBits ∩ MonotoneNCAll) ⊂ (P encBits ∩ MonotonePPoly)`, witnessed by the
polynomial-time decidable language `monotonePolyLang` (which has non-uniform `≤ 3 * n + 1`-gate
monotone circuits yet lies outside `MonotoneNCAll`). -/
theorem P_inter_MonotoneNCAll_ssubset_MonotonePPoly :
    ((P encBits : Set (Language Bool)) ∩ MonotoneNCAll) ⊂
      ((P encBits : Set (Language Bool)) ∩ MonotonePPoly) :=
  Set.ssubset_iff_subset_ne.2
    ⟨Set.inter_subset_inter_right _ MonotoneNCAll_subset_MonotonePPoly, fun heq =>
      monotonePolyLang_notMem_MonotoneNCAll
        ((heq ▸ ⟨monotonePolyLang_mem_P, monotonePolyLang_mem_MonotonePPoly⟩ :
          monotonePolyLang ∈ ((P encBits : Set (Language Bool)) ∩ MonotoneNCAll)).2)⟩

end Cslib.Circuits.Monotone
