/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.BitonicTrace
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Input-sorted Bitonic-trace constant-width 3-CNF encoding for `NTIME(n)`

Extends `Cslib.Circuits.Boolean.Tableau.BitonicTrace` with a second Bitonic sorting network over
the read-only input tape so that every `MultiTapeNTM` running in time `2 ^ m - 1` (with
`x.length + 2 ≤ 2 ^ m`) reduces to a 3-CNF formula `LinTable.formula tbl x : CNF ℕ` of
`O(2 ^ m * m ^ 3)` clauses where:

1. Every variable index lies in `[2 ^ B, 2 ^ (B + 1) - 1]`, so every variable has exact binary
   length `B + 1` under `encNat`.
2. Every clause has exactly 3 literals, so every framed clause under `encCNF` has exact constant
   bit-length `24 * B + 55`.
3. All clauses except `2 * x.length` trailing unit clauses depend only on `n = x.length`.

This constant-width structure serves as the combinatorial input to the follow-up streaming
reduction to `SAT` and virtual-input oracle (not proved in this module). Unlike
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear` (which compiles an
input-sweeping NTM with machine-specialized clause generators and relies on post-hoc variable
shifting in `CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability`), the
encoding here compiles directly from `Tableau.BitonicTrace`, natively band-shifts every variable
into `[2 ^ B, 2 ^ (B + 1))`, and supports `encLinTable`-uniform fixed-degree clause generation in
`BitonicFormulaPolyTime`.

## Main definitions

* `Cslib.Complexity.TimeSpace.InputSortValid`: Bitonic-sort memory-check validity for the read-only
  input tape.
* `Cslib.Complexity.TimeSpace.LinTable`: finite transition lookup table for a fixed `MultiTapeNTM`.
* `Cslib.Complexity.TimeSpace.LinTable.varIdx`,
  `Cslib.Complexity.TimeSpace.LinTable.clauseBitWidth`: constant-width variable indexing and framed
  3-literal clause width.
* `Cslib.Complexity.TimeSpace.LinTable.tautCl`, `Cslib.Complexity.TimeSpace.LinTable.unitCl`,
  `Cslib.Complexity.TimeSpace.LinTable.binCl`, `Cslib.Complexity.TimeSpace.LinTable.triCl`,
  `Cslib.Complexity.TimeSpace.LinTable.xorCl`, `Cslib.Complexity.TimeSpace.LinTable.xnorCl`,
  `Cslib.Complexity.TimeSpace.LinTable.andCl`, `Cslib.Complexity.TimeSpace.LinTable.orCl`,
  `Cslib.Complexity.TimeSpace.LinTable.guardEqCl`, `Cslib.Complexity.TimeSpace.LinTable.eqCl`,
  `Cslib.Complexity.TimeSpace.LinTable.oneHotCl`: constant-width 3-CNF clause primitives.

## Main results

* `Cslib.Complexity.TimeSpace.inRead_iff_exists_inputSortValid`: Bitonic-sort equivalence for the
  input-read relation `∀ t, inSym t = inputSymAt x (inPos t).val`.
* `Cslib.Complexity.TimeSpace.LinTable.varIdx_inj`: injectivity of the shifted mixed-radix variable
  layout.
* `Cslib.Complexity.TimeSpace.LinTable.length_frame_encClause_eq`: exact constant framed bit-length
  `24 * B + 55` for every band-bounded 3-literal clause.
* `Cslib.Complexity.TimeSpace.LinTable.oneHotCl_eval_iff`: prefix-OR 1-hot equivalence for
  `oneHotCl`.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [L. Fortnow, *Time-space tradeoffs for satisfiability*][Fortnow2000]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-Space Lower Bounds for
  Satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Fact 3.1][Williams2014]
-/

public section

namespace Cslib.Complexity.TimeSpace

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity

/-! ### Part 1: Bitonic-sort memory verification for the read-only input tape -/

/-- Bitonic-sort validity predicate for verifying `∀ t, inSym t = inputSymAt x (inPos t).val`
using a `2 ^ (m + 1)`-wire sorting network. Wires `0 .. 2 ^ m - 1` hold initial input-tape write
records `(p + 1, 0, none, some x[p])` for `p < x.length` (and distinct dummy records at positions
`2 ^ (m + 1) + p` for `p ≥ x.length`); wires `2 ^ m .. 2 ^ (m + 1) - 1` hold read-only step
records `(inPos t, t + 1, inSym t, inSym t)`. -/
structure InputSortValid (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2))
    (inSym : Fin (2 ^ m) → Option Bool)
    (inLayer : Fin (numBitonicLayers (m + 1) + 1) → Fin (2 ^ (m + 1)) → TapeRec (m + 1)) :
    Prop where
  /-- Layer `0` wires `0 .. 2 ^ m - 1` hold initial input writes and dummy sentinel records. -/
  layer0_init : ∀ p : Fin (2 ^ m),
    inLayer 0 ⟨p.val, by rw [pow_succ]; omega⟩ =
      if hp : p.val < x.length then
        ⟨⟨p.val + 1, by rw [pow_succ, pow_succ]; omega⟩, ⟨0, Nat.two_pow_pos _⟩,
          none, some (x[p.val]'hp)⟩
      else
        ⟨⟨2 ^ (m + 1) + p.val, by rw [pow_succ, pow_succ]; omega⟩, ⟨0, Nat.two_pow_pos _⟩,
          none, none⟩
  /-- Layer `0` wires `2 ^ m .. 2 ^ (m + 1) - 1` hold per-step read-only input-tape accesses. -/
  layer0_read : ∀ t : Fin (2 ^ m),
    inLayer 0 ⟨2 ^ m + t.val, by rw [pow_succ]; omega⟩ =
      ⟨⟨(inPos t).val, by have := (inPos t).isLt; rw [pow_succ, pow_succ]; omega⟩,
       ⟨t.val + 1, by rw [pow_succ]; omega⟩,
       inSym t, inSym t⟩
  /-- Each sorting layer advances `inLayer` by one `xorBitonicLayer` step keyed by `tapeRecKey`. -/
  layer_step : ∀ ℓ : Fin (numBitonicLayers (m + 1)),
    let p :=
      (bitonicLayerParams (m + 1))[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams _).symm)
    inLayer ℓ.succ =
      xorBitonicLayer tapeRecKey (m + 1) (bitonicDir (m + 1) true p.1) (p.1 - p.2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
        (inLayer ℓ.castSucc)
  /-- The first record after sorting reads blank (`none`). -/
  sorted_first : (inLayer (Fin.last _) ⟨0, Nat.two_pow_pos _⟩).readSym = none
  /-- Each adjacent sorted record reads the previous written symbol at the same position, or
  `none` when moving to a new tape position. -/
  sorted_adj : ∀ (u : ℕ) (hu : u + 1 < 2 ^ (m + 1)),
    let prev := inLayer (Fin.last _) ⟨u, by omega⟩
    let curr := inLayer (Fin.last _) ⟨u + 1, hu⟩
    curr.readSym = if curr.pos = prev.pos then prev.writtenSym else none

/-- Initial layer `0` for the input-tape Bitonic sorting network. -/
private def initInLayer (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2))
    (inSym : Fin (2 ^ m) → Option Bool) : Fin (2 ^ (m + 1)) → TapeRec (m + 1) :=
  have h1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
  fun i =>
    if hi : i.val < 2 ^ m then
      if hp : i.val < x.length then
        ⟨⟨i.val + 1, by omega⟩, ⟨0, Nat.two_pow_pos _⟩, none, some (x[i.val]'hp)⟩
      else
        ⟨⟨2 ^ (m + 1) + i.val, by omega⟩, ⟨0, Nat.two_pow_pos _⟩, none, none⟩
    else
      let t : Fin (2 ^ m) := ⟨i.val - 2 ^ m, by have := i.isLt; omega⟩
      ⟨⟨(inPos t).val, by have := (inPos t).isLt; omega⟩,
       ⟨t.val + 1, by omega⟩, inSym t, inSym t⟩

private theorem initInLayer_lt (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool)
    {i : Fin (2 ^ (m + 1))} (hi : i.val < 2 ^ m) :
    initInLayer x hx inPos inSym i =
      if hp : i.val < x.length then
        ⟨⟨i.val + 1, by have := pow_succ 2 m; have := pow_succ 2 (m + 1); omega⟩,
          ⟨0, Nat.two_pow_pos _⟩, none, some (x[i.val]'hp)⟩
      else
        ⟨⟨2 ^ (m + 1) + i.val, by have := pow_succ 2 m; have := pow_succ 2 (m + 1); omega⟩,
          ⟨0, Nat.two_pow_pos _⟩, none, none⟩ := by
  simp only [initInLayer, hi, ↓reduceDIte]

private theorem initInLayer_ge (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool)
    {i : Fin (2 ^ (m + 1))} (hi : ¬ i.val < 2 ^ m) :
    let t : Fin (2 ^ m) := ⟨i.val - 2 ^ m, by have := i.isLt; have := pow_succ 2 m; omega⟩
    initInLayer x hx inPos inSym i =
      ⟨⟨(inPos t).val, by
          have := (inPos t).isLt; have := pow_succ 2 m; have := pow_succ 2 (m + 1); omega⟩,
       ⟨t.val + 1, by have := pow_succ 2 m; omega⟩, inSym t, inSym t⟩ := by
  simp only [initInLayer, hi, ↓reduceDIte]

private theorem initInLayer_key_inj (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool) :
    Function.Injective (tapeRecKey ∘ initInLayer x hx inPos inSym) := by
  intro a b hab
  obtain ⟨hpos, htime⟩ := Nat.mul_add_inj_right (initInLayer x hx inPos inSym a).time.isLt
    (initInLayer x hx inPos inSym b).time.isLt hab
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  dsimp only [initInLayer] at hpos htime
  split_ifs at hpos htime <;> dsimp only at hpos htime <;> exact Fin.ext (by omega)

/-- Any layer sequence advancing by `xorBitonicLayer` along `bitonicLayerParams d` ends at
`xorBitonicSort`. -/
private theorem eq_xorBitonicSort_of_layer_step {α κ : Type*} [LinearOrder κ]
    (key : α → κ) {d : ℕ} (layers : Fin (numBitonicLayers d + 1) → Fin (2 ^ d) → α)
    (hstep : ∀ ℓ : Fin (numBitonicLayers d),
      let p := (bitonicLayerParams d)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams d).symm)
      layers ℓ.succ =
        xorBitonicLayer key d (bitonicDir d true p.1) (p.1 - p.2)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
          (layers ℓ.castSucc)) :
    layers (Fin.last _) = xorBitonicSort key d true (layers 0) := by
  have hrec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ numBitonicLayers d),
      layers ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ =
        applyBitonicLayers key d true ((bitonicLayerParams d).take ℓ) (layers 0) := fun ℓ => by
    induction ℓ with
    | zero => exact fun _ => rfl
    | succ ℓ ih =>
      exact fun hℓ => (hstep ⟨ℓ, hℓ⟩).trans <|
        (congrArg _ (ih (Nat.le_of_succ_le hℓ))).trans
          (applyBitonicLayers_take_succ key d true (layers 0) ⟨ℓ, hℓ⟩ _).symm
  exact (hrec _ le_rfl).trans (congrArg (applyBitonicLayers key d true · (layers 0))
    (List.take_of_length_le (length_bitonicLayerParams d).le))

/-- Structural properties of the sorted `initInLayer` array: surjectivity, distinctness of
`time = 0` positions from predecessors, initial/read record dichotomy, and blankness at first
occurrence of read-only positions. -/
private theorem initInLayer_spec (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool) :
    let out := xorBitonicSort tapeRecKey (m + 1) true (initInLayer x hx inPos inSym)
    (∀ i, ∃ u, out u = initInLayer x hx inPos inSym i) ∧
    (∀ (u : ℕ) (hu : u + 1 < 2 ^ (m + 1)),
      (out ⟨u + 1, hu⟩).time.val = 0 → (out ⟨u + 1, hu⟩).pos ≠ (out ⟨u, by omega⟩).pos) ∧
    (∀ u, ((out u).time.val = 0 → (out u).readSym = none ∧
        ((out u).pos.val < x.length + 2 → (out u).writtenSym = inputSymAt x (out u).pos.val)) ∧
      ((out u).time.val ≠ 0 → (out u).pos.val < x.length + 2 ∧
        (out u).writtenSym = (out u).readSym ∧
        ∃ t : Fin (2 ^ m), (out u).pos.val = (inPos t).val ∧ (out u).readSym = inSym t)) ∧
    (∀ u : Fin (2 ^ (m + 1)), (out u).time.val ≠ 0 →
      (∀ _ : 0 < u.val, (out u).pos ≠ (out ⟨u.val - 1, by omega⟩).pos) →
      inputSymAt x (out u).pos.val = none) := by
  intro out
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hperm := xorBitonicSort_perm tapeRecKey (m + 1) true (initInLayer x hx inPos inSym)
  have hsurj2 : ∀ i, ∃ u, out u = initInLayer x hx inPos inSym i :=
    fun i => List.mem_ofFn.1 (hperm.symm.subset (List.mem_ofFn.2 ⟨i, rfl⟩))
  have hnod : (List.ofFn (tapeRecKey ∘ out)).Nodup := by
    simpa only [List.map_ofFn] using (hperm.map tapeRecKey).nodup_iff.2
      (by simpa only [List.map_ofFn] using List.nodup_ofFn.2 (initInLayer_key_inj x hx inPos inSym))
  have hstrict : StrictMono (tapeRecKey ∘ out) :=
    (monotone_xorBitonicSort tapeRecKey (m + 1) _).strictMono_of_injective (List.nodup_ofFn.1 hnod)
  refine ⟨hsurj2, fun u hu ht heq => ?_, fun u => ?_, fun u ht0 hd => ?_⟩
  · have := @hstrict ⟨u, by omega⟩ ⟨u + 1, hu⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self u))
    simp only [Function.comp_apply, tapeRecKey, heq, ht] at this
    omega
  · obtain ⟨i, hi⟩ := List.mem_ofFn.1 (hperm.subset (List.mem_ofFn.2 ⟨u, rfl⟩))
    rw [show out u = initInLayer x hx inPos inSym i from hi.symm]
    by_cases hlt : i.val < 2 ^ m
    · rw [initInLayer_lt x hx inPos inSym hlt]
      split_ifs with hp
      · exact ⟨fun _ => ⟨rfl, fun _ => by simp [inputSymAt, Nat.succ_lt_succ hp]⟩,
          fun h => absurd rfl h⟩
      · exact ⟨fun _ => ⟨rfl, fun h => by simp only at h; omega⟩, fun h => absurd rfl h⟩
    · rw [initInLayer_ge x hx inPos inSym hlt]
      exact ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨(inPos _).isLt, rfl, _, rfl, rfl⟩⟩
  · unfold inputSymAt
    split_ifs with h0 hlt <;> try rfl
    obtain ⟨u', hu'⟩ := hsurj2 ⟨(out u).pos.val - 1, by omega⟩
    rw [initInLayer_lt _ _ _ _ (show (out u).pos.val - 1 < 2 ^ m by omega),
      dite_eq_left (show (out u).pos.val - 1 < x.length by omega)] at hu'
    have hlt' : u'.val < u.val := hstrict.lt_iff_lt.1 (by
      simp only [Function.comp_apply, tapeRecKey, hu', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      omega)
    have hpos_le {a b : Fin _} (h : a.val ≤ b.val) : (out a).pos.val ≤ (out b).pos.val := by
      have hk := hstrict.monotone (Fin.le_def.2 h)
      dsimp only [Function.comp_apply, tapeRecKey] at hk
      nlinarith [(out b).time.isLt]
    have h1 := hpos_le (a := u') (b := ⟨u.val - 1, by omega⟩) (show u'.val ≤ u.val - 1 by omega)
    have h2 := hpos_le (a := ⟨u.val - 1, by omega⟩) (b := u) (Nat.sub_le _ _)
    exact absurd (Fin.ext (by simp only [hu'] at h1; omega)) (hd (by omega))

/-- **Input-tape Bitonic-sort equivalence:** all `2 ^ m` input reads agree with `inputSymAt x`
if and only if there exists a valid `2 ^ (m + 1)`-wire Bitonic sorting trace `inLayer`. -/
theorem inRead_iff_exists_inputSortValid (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool) :
    (∀ t : Fin (2 ^ m), inSym t = inputSymAt x (inPos t).val) ↔
      ∃ inLayer, InputSortValid x hx inPos inSym inLayer := by
  obtain ⟨hsurj2, hne, hout, hblank⟩ := initInLayer_spec x hx inPos inSym
  set out := xorBitonicSort tapeRecKey (m + 1) true (initInLayer x hx inPos inSym)
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  refine ⟨fun hread => ?_, fun ⟨inLayer, hv⟩ => ?_⟩
  · have hwr (v) (hpos : (out v).pos.val < x.length + 2) :=
      if ht : (out v).time.val = 0 then ((hout v).1 ht).2 hpos
      else let ⟨_, hwr, t, hpt, hrt⟩ := (hout v).2 ht
        hwr.trans (hrt.trans ((hread t).trans (congrArg _ hpt.symm)))
    let L (ℓ : Fin (numBitonicLayers (m + 1) + 1)) :=
      applyBitonicLayers tapeRecKey (m + 1) true
        ((bitonicLayerParams (m + 1)).take ℓ.val) (initInLayer x hx inPos inSym)
    have hlast : L (Fin.last _) = out := eq_xorBitonicSort_of_layer_step tapeRecKey L fun ℓ =>
      applyBitonicLayers_take_succ tapeRecKey (m + 1) true _ ℓ _
    refine ⟨L, fun p => initInLayer_lt x hx inPos inSym p.isLt, fun t => by
        simpa only [L, applyBitonicLayers, Fin.val_zero, List.take_zero, Nat.add_sub_cancel_left,
          Fin.eta] using initInLayer_ge x hx inPos inSym
          (i := ⟨2 ^ m + t.val, by omega⟩) (Nat.not_lt.2 (Nat.le_add_right _ _)),
      fun ℓ => applyBitonicLayers_take_succ tapeRecKey (m + 1) true _ ℓ _,
      hlast.symm ▸ if ht : (out ⟨0, Nat.two_pow_pos _⟩).time.val = 0 then ((hout _).1 ht).1
        else ((hout _).2 ht).2.1.symm.trans
          ((hwr _ ((hout _).2 ht).1).trans (hblank _ ht (by simp))),
      fun u hu => by
        simp only [hlast]
        by_cases ht : (out ⟨u + 1, hu⟩).time.val = 0
        · simpa only [hne u hu ht, ↓reduceIte] using ((hout _).1 ht).1
        · rw [← ((hout _).2 ht).2.1, hwr _ ((hout _).2 ht).1]
          split_ifs with hsame
          · exact hsame ▸ (hwr _ (hsame ▸ ((hout _).2 ht).1)).symm
          · exact hblank _ ht fun _ => by simpa only [Nat.add_sub_cancel] using hsame⟩
  · have hlast : inLayer (Fin.last _) = out :=
      (eq_xorBitonicSort_of_layer_step tapeRecKey inLayer hv.layer_step).trans
        (congrArg _ (funext fun i => if hi : i.val < 2 ^ m then
          (hv.layer0_init ⟨i.val, hi⟩).trans (initInLayer_lt x hx inPos inSym hi).symm
        else by
          rw [initInLayer_ge x hx inPos inSym hi, ← hv.layer0_read ⟨i.val - 2 ^ m, by omega⟩]
          exact congrArg (inLayer 0) (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi)).symm)))
    have hval : ∀ (u : ℕ) (hu : u < 2 ^ (m + 1)), (out ⟨u, hu⟩).pos.val < x.length + 2 →
        (out ⟨u, hu⟩).writtenSym = inputSymAt x (out ⟨u, hu⟩).pos.val := by
      refine fun u => Nat.strong_induction_on u fun u ih hu hpos =>
        if ht : (out ⟨u, hu⟩).time.val = 0 then ((hout _).1 ht).2 hpos
        else ((hout _).2 ht).2.1.trans ?_
      rcases u with _ | u
      · exact (hlast ▸ hv.sorted_first).trans (hblank ⟨0, hu⟩ ht (by simp)).symm
      · rw [← hlast, hv.sorted_adj u hu, hlast]
        split_ifs with hsame
        · exact hsame ▸ ih u (Nat.lt_succ_self u) (by omega) (hsame ▸ hpos)
        · exact (hblank ⟨u + 1, hu⟩ ht fun _ => by simpa only [Nat.add_sub_cancel] using hsame).symm
    intro t
    obtain ⟨u, hu⟩ := hsurj2 ⟨2 ^ m + t.val, by omega⟩
    rw [initInLayer_ge x hx inPos inSym (Nat.not_lt.2 (Nat.le_add_right _ _))] at hu
    simpa only [hu, Nat.add_sub_cancel_left] using
      hval u.val u.isLt (by simpa only [hu, Nat.add_sub_cancel_left] using (inPos t).isLt)

/-! ### Part 2: Finite NTM lookup table and constant-width 3-CNF primitives -/

/-- Pure finite Boolean-table summary of a fixed `MultiTapeNTM` and linear time parameters
`c₁ * n + c₂`. -/
structure LinTable where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Number of valid transitions (`≥ 1` for tables built via `LinTable.ofNTM`). -/
  numTr : ℕ
  /-- `initOk[a]` iff transition `a` starts in `some q₀`. -/
  initOk : List Bool
  /-- `acceptOk[a]` iff transition `a` is halted (`curState = none`). -/
  acceptOk : List Bool
  /-- `stepStateOk[a * numTr + b]` iff `tr_b.curState = tr_a.action.state`. -/
  stepStateOk : List Bool
  /-- `outStepOk[(v * numTr + a) * 3 + v']` iff `v' = outViewStep v tr_a.action.output`. -/
  outStepOk : List Bool
  /-- `inDirOk[a * 3 + d]` iff input-head move of `a` has code `d ∈ {0: -1, 1: 0, 2: +1}`. -/
  inDirOk : List Bool
  /-- `wkDirOk[(j * numTr + a) * 3 + d]` iff work-tape `j` move of `a` has code `d`. -/
  wkDirOk : List Bool
  /-- Low bit of the 2-bit `(present, value)` encoding of `tr_a.workSyms j` at `j * numTr + a`. -/
  wkRead0 : List Bool
  /-- High bit of the 2-bit `(present, value)` encoding of `tr_a.workSyms j` at `j * numTr + a`. -/
  wkRead1 : List Bool
  /-- Low bit of the 2-bit `(present, value)` encoding of `tr_a.writtenSym j` at `j * numTr + a`. -/
  wkWrite0 : List Bool
  /-- High bit of the 2-bit encoding of `tr_a.writtenSym j` at `j * numTr + a`. -/
  wkWrite1 : List Bool
  /-- Multiplicative linear-time constant `c₁`. -/
  c₁ : ℕ
  /-- Additive linear-time constant `c₂`. -/
  c₂ : ℕ
  /-- Low bit of the 2-bit `(present, value)` encoding of `tr_a.inSym` at index `a`. -/
  inRead0 : List Bool
  /-- High bit of the 2-bit `(present, value)` encoding of `tr_a.inSym` at index `a`. -/
  inRead1 : List Bool

namespace LinTable

variable (tbl : LinTable)

/-- Step exponent `m(n) = max 2 (Nat.size (c₁ * n + c₂ + n + 3))` so `2 ^ m(n) = Θ(n)`,
`n + 2 ≤ 2 ^ m(n)`, and `c₁ * n + c₂ ≤ 2 ^ m(n) - 1`. -/
@[expose] def m (n : ℕ) : ℕ := max 2 (tbl.c₁ * n + tbl.c₂ + n + 3).size

theorem two_le_m (n : ℕ) : 2 ≤ tbl.m n := le_max_left _ _

theorem one_le_m (n : ℕ) : 1 ≤ tbl.m n := by have := tbl.two_le_m n; omega

private theorem bound_lt_two_pow_m (n : ℕ) : tbl.c₁ * n + tbl.c₂ + n + 3 < 2 ^ tbl.m n :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem n_add_two_le_two_pow_m (n : ℕ) : n + 2 ≤ 2 ^ tbl.m n := by
  have := tbl.bound_lt_two_pow_m n
  omega

theorem time_le_two_pow_m_sub_one (n : ℕ) : tbl.c₁ * n + tbl.c₂ ≤ 2 ^ tbl.m n - 1 := by
  have := tbl.bound_lt_two_pow_m n
  omega

theorem two_pow_m_le (n : ℕ) : 2 ^ tbl.m n ≤ 2 * (tbl.c₁ + tbl.c₂ + 4) * (n + 2) := by
  rcases max_choice 2 (tbl.c₁ * n + tbl.c₂ + n + 3).size with h | h <;> rw [m, h]
  · nlinarith
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_one.mpr
      (Nat.size_pos.mpr (by omega : 0 < tbl.c₁ * n + tbl.c₂ + n + 3))
    have hlt : 2 ^ r ≤ tbl.c₁ * n + tbl.c₂ + n + 3 := Nat.lt_size.mp (by omega)
    rw [hr, pow_succ]
    nlinarith

theorem m_le_log2 (n : ℕ) :
    tbl.m n ≤ Nat.log2 (n + 2) + (tbl.c₁ + tbl.c₂ + 4).size + 3 := by
  have := Nat.size_le.2 (lt_of_le_of_lt (by nlinarith : tbl.c₁ * n + tbl.c₂ + n + 3 ≤
      (tbl.c₁ + tbl.c₂ + 4) * (n + 2))
    ((Nat.mul_lt_mul'' (Nat.lt_size_self _) Nat.lt_log2_self).trans_eq (pow_add ..).symm))
  dsimp only [m]
  omega

/-- Mixed-radix variable stride dimensions at input length `n`. -/
@[expose] def rSub (n : ℕ) : ℕ := 6 * tbl.m n + tbl.numTr + 24
/-- Mixed-radix layer-coordinate stride at input length `n`. -/
@[expose] def rLay (n : ℕ) : ℕ := (tbl.m n + 3) * (tbl.m n + 3)
/-- Number of tape tracks (`k` work tapes plus the read-only input tape). -/
@[expose] def rTape : ℕ := tbl.k + 1
/-- Number of variable-block tags (`0..15`) in the mixed-radix layout. -/
@[expose] def rBlk : ℕ := 16

/-- Raw mixed-radix variable index before power-of-2 constant-width shifting. -/
@[expose] def rawVar (n wire blk tape layer sub : ℕ) : ℕ :=
  (((wire * rBlk + blk) * tbl.rTape + tape) * tbl.rLay n + layer) * tbl.rSub n + sub

/-- Strict upper bound on all in-range `rawVar` indices. -/
@[expose] def maxRawVar (n : ℕ) : ℕ :=
  2 ^ (tbl.m n + 1) * rBlk * tbl.rTape * tbl.rLay n * tbl.rSub n

/-- Constant bit-width exponent `B(n) = (maxRawVar n).size` so every shifted variable lies in
`[2 ^ B(n), 2 ^ (B(n) + 1) - 1]`. -/
@[expose] def varBitWidth (n : ℕ) : ℕ := (tbl.maxRawVar n).size

/-- Shifted variable index `2 ^ B(n) + rawVar ...`, having constant binary length `B(n) + 1`. -/
@[expose] def varIdx (n wire blk tape layer sub : ℕ) : ℕ :=
  2 ^ tbl.varBitWidth n + tbl.rawVar n wire blk tape layer sub

/-- Constant-width padding variable `2 ^ B(n)` (equal to `varIdx n 0 0 0 0 0`, used only in
tautologies `[(v0, true), (v0, false), (v0, false)]`, which evaluate to `true` regardless of its
truth value). -/
@[expose] def padVar (n : ℕ) : ℕ := 2 ^ tbl.varBitWidth n

theorem rawVar_lt_maxRawVar (n : ℕ) {wire blk tape layer sub : ℕ}
    (hw : wire < 2 ^ (tbl.m n + 1)) (hb : blk < rBlk) (ht : tape < tbl.rTape)
    (hl : layer < tbl.rLay n) (hs : sub < tbl.rSub n) :
    tbl.rawVar n wire blk tape layer sub < tbl.maxRawVar n := by
  have step : ∀ {a A b B : ℕ}, a < A → b < B → a * B + b < A * B :=
    fun {a A b B} ha hb => by nlinarith [Nat.mul_le_mul_right B ha]
  exact step (step (step (step hw hb) ht) hl) hs

theorem varIdx_inj (n : ℕ) {w₁ w₂ b₁ b₂ t₁ t₂ l₁ l₂ s₁ s₂ : ℕ}
    (hb₁ : b₁ < rBlk) (hb₂ : b₂ < rBlk)
    (ht₁ : t₁ < tbl.rTape) (ht₂ : t₂ < tbl.rTape)
    (hl₁ : l₁ < tbl.rLay n) (hl₂ : l₂ < tbl.rLay n)
    (hs₁ : s₁ < tbl.rSub n) (hs₂ : s₂ < tbl.rSub n)
    (heq : tbl.varIdx n w₁ b₁ t₁ l₁ s₁ = tbl.varIdx n w₂ b₂ t₂ l₂ s₂) :
    w₁ = w₂ ∧ b₁ = b₂ ∧ t₁ = t₂ ∧ l₁ = l₂ ∧ s₁ = s₂ := by
  obtain ⟨hr1, hs_eq⟩ := Nat.mul_add_inj_right hs₁ hs₂ (Nat.add_left_cancel heq)
  obtain ⟨hr2, hl_eq⟩ := Nat.mul_add_inj_right hl₁ hl₂ hr1
  obtain ⟨hr3, ht_eq⟩ := Nat.mul_add_inj_right ht₁ ht₂ hr2
  obtain ⟨hw_eq, hb_eq⟩ := Nat.mul_add_inj_right hb₁ hb₂ hr3
  exact ⟨hw_eq, hb_eq, ht_eq, hl_eq, hs_eq⟩

/-- Every natural in `[2 ^ B, 2 ^ (B + 1) - 1]` has exact `encNat` bit length `B + 1`. -/
private theorem length_encNat_eq_of_band {B v : ℕ} (hlo : 2 ^ B ≤ v) (hhi : v < 2 ^ (B + 1)) :
    (encNat v).length = B + 1 := by
  have := Nat.size_le.2 hhi
  have := Nat.lt_size.2 hlo
  rw [encNat_apply, Nat.size_eq_bits_len]
  omega

/-- Exact framed bit-length of any 3-literal clause whose variables all lie in `[2^B, 2^(B+1))`. -/
@[expose] def clauseBitWidth (B : ℕ) : ℕ := 24 * B + 55

theorem length_frame_encClause_eq {B : ℕ} {l₀ l₁ l₂ : Literal ℕ}
    (h0 : 2 ^ B ≤ l₀.1 ∧ l₀.1 < 2 ^ (B + 1))
    (h1 : 2 ^ B ≤ l₁.1 ∧ l₁.1 < 2 ^ (B + 1))
    (h2 : 2 ^ B ≤ l₂.1 ∧ l₂.1 < 2 ^ (B + 1)) :
    (delimit (encList (encProd encNat encBool) [l₀, l₁, l₂])).length = clauseBitWidth B := by
  simp only [length_delimit, encList_cons, encList_nil, List.append_nil, List.length_append,
    length_encProd, encBool_apply, List.length_singleton, clauseBitWidth,
    length_encNat_eq_of_band h0.1 h0.2, length_encNat_eq_of_band h1.1 h1.2,
    length_encNat_eq_of_band h2.1 h2.2]; omega

/-- Constant-width 3-literal clause constructors (padding 1- and 2-literal clauses to 3). -/
@[expose] def tautCl (n : ℕ) : Clause ℕ :=
  [(tbl.padVar n, true), (tbl.padVar n, false), (tbl.padVar n, false)]

/-- Constant-width 3-literal unit clause `[l, l, l]`. -/
@[expose] def unitCl (l : Literal ℕ) : Clause ℕ := [l, l, l]
/-- Constant-width 3-literal binary clause `[l₀, l₁, l₁]`. -/
@[expose] def binCl (l₀ l₁ : Literal ℕ) : Clause ℕ := [l₀, l₁, l₁]
/-- Constant-width 3-literal ternary clause `[l₀, l₁, l₂]`. -/
@[expose] def triCl (l₀ l₁ l₂ : Literal ℕ) : Clause ℕ := [l₀, l₁, l₂]

/-- Clause `off < 4` of the 3-CNF gadget enforcing `s = (a ^^ b)`. -/
@[expose] def xorCl (n : ℕ) (a b s : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then triCl (a, false) (b, false) (s, false)
  else if off == 1 then triCl (a, true) (b, true) (s, false)
  else if off == 2 then triCl (a, false) (b, true) (s, true)
  else if off == 3 then triCl (a, true) (b, false) (s, true)
  else tbl.tautCl n

/-- Clause `off < 4` of the 3-CNF gadget enforcing `e = (a == b)`. -/
@[expose] def xnorCl (n : ℕ) (a b e : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then triCl (a, false) (b, false) (e, true)
  else if off == 1 then triCl (a, true) (b, true) (e, true)
  else if off == 2 then triCl (a, false) (b, true) (e, false)
  else if off == 3 then triCl (a, true) (b, false) (e, false)
  else tbl.tautCl n

/-- Clause `off < 3` of the 3-CNF gadget enforcing `o = (a && b)`. -/
@[expose] def andCl (n : ℕ) (a b o : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then binCl (o, false) (a, true)
  else if off == 1 then binCl (o, false) (b, true)
  else if off == 2 then triCl (a, false) (b, false) (o, true)
  else tbl.tautCl n

/-- Clause `off < 3` of the 3-CNF gadget enforcing `o = (a || b)`. -/
@[expose] def orCl (n : ℕ) (a b o : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then binCl (a, false) (o, true)
  else if off == 1 then binCl (b, false) (o, true)
  else if off == 2 then triCl (o, false) (a, true) (b, true)
  else tbl.tautCl n

/-- Clause `off < 2` of the 3-CNF gadget enforcing `g.eval = false → (a = b)`. -/
@[expose] def guardEqCl (n : ℕ) (g : Literal ℕ) (a b : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then triCl g (a, false) (b, true)
  else if off == 1 then triCl g (a, true) (b, false)
  else tbl.tautCl n

/-- Clause `off < 2` of the 3-CNF gadget enforcing `a = b`. -/
@[expose] def eqCl (n : ℕ) (a b : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then binCl (a, false) (b, true)
  else if off == 1 then binCl (a, true) (b, false)
  else tbl.tautCl n

/-- Prefix-OR 1-hot clause gadget for `len` slots at `idx < len`, `csel < 5`. -/
@[expose] def oneHotCl (n wire blkHot blkOr len idx csel : ℕ) : Clause ℕ :=
  if idx < len then
    if idx == 0 then
      if csel == 0 then binCl (tbl.varIdx n wire blkOr 0 0 0, true)
          (tbl.varIdx n wire blkHot 0 0 0, false)
      else if csel == 1 then binCl (tbl.varIdx n wire blkOr 0 0 0, false)
          (tbl.varIdx n wire blkHot 0 0 0, true)
      else if csel == 4 && (idx + 1 == len) then unitCl (tbl.varIdx n wire blkOr 0 0 0, true)
      else tbl.tautCl n
    else
      if csel == 0 then binCl (tbl.varIdx n wire blkOr 0 0 idx, true)
          (tbl.varIdx n wire blkOr 0 0 (idx - 1), false)
      else if csel == 1 then binCl (tbl.varIdx n wire blkOr 0 0 idx, true)
          (tbl.varIdx n wire blkHot 0 0 idx, false)
      else if csel == 2 then
        triCl (tbl.varIdx n wire blkOr 0 0 idx, false)
          (tbl.varIdx n wire blkOr 0 0 (idx - 1), true)
          (tbl.varIdx n wire blkHot 0 0 idx, true)
      else if csel == 3 then binCl (tbl.varIdx n wire blkOr 0 0 (idx - 1), false)
          (tbl.varIdx n wire blkHot 0 0 idx, false)
      else if csel == 4 && (idx + 1 == len) then unitCl (tbl.varIdx n wire blkOr 0 0 idx, true)
      else tbl.tautCl n
  else tbl.tautCl n

theorem tautCl_eval (n : ℕ) (σ : ℕ → Bool) : (tbl.tautCl n).eval σ = true := by
  simp [tautCl]

theorem unitCl_eval_iff (σ : ℕ → Bool) (l : Literal ℕ) :
    (unitCl l).eval σ = true ↔ σ l.1 = l.2 := by
  simp only [unitCl, Clause.eval_cons, Clause.eval_nil, Literal.eval]
  cases σ l.1 <;> cases l.2 <;> decide

theorem binCl_eval_iff (σ : ℕ → Bool) (l₀ l₁ : Literal ℕ) :
    (binCl l₀ l₁).eval σ = true ↔ σ l₀.1 = l₀.2 ∨ σ l₁.1 = l₁.2 := by
  simp only [binCl, Clause.eval_cons, Clause.eval_nil, Literal.eval]
  cases σ l₀.1 <;> cases l₀.2 <;> cases σ l₁.1 <;> cases l₁.2 <;> decide

theorem triCl_eval_iff (σ : ℕ → Bool) (l₀ l₁ l₂ : Literal ℕ) :
    (triCl l₀ l₁ l₂).eval σ = true ↔ σ l₀.1 = l₀.2 ∨ σ l₁.1 = l₁.2 ∨ σ l₂.1 = l₂.2 := by
  simp only [triCl, Clause.eval_cons, Clause.eval_nil, Literal.eval]
  cases σ l₀.1 <;> cases l₀.2 <;> cases σ l₁.1 <;> cases l₁.2 <;> cases σ l₂.1 <;> cases l₂.2 <;>
    decide

attribute [local simp] tautCl_eval unitCl_eval_iff binCl_eval_iff triCl_eval_iff

theorem xorCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b s : ℕ) :
    (∀ off < 4, (tbl.xorCl n a b s off).eval σ = true) ↔ σ s = (σ a ^^ σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 4 => (tbl.xorCl n a b s off.val).eval σ = true)]
  simp [Fin.forall_fin_succ, xorCl]; grind

theorem xnorCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b e : ℕ) :
    (∀ off < 4, (tbl.xnorCl n a b e off).eval σ = true) ↔ σ e = (σ a == σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 4 => (tbl.xnorCl n a b e off.val).eval σ = true)]
  simp [Fin.forall_fin_succ, xnorCl]; grind

theorem andCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.andCl n a b o off).eval σ = true) ↔ σ o = (σ a && σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 3 => (tbl.andCl n a b o off.val).eval σ = true)]
  simp [Fin.forall_fin_succ, andCl]; grind

theorem orCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.orCl n a b o off).eval σ = true) ↔ σ o = (σ a || σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 3 => (tbl.orCl n a b o off.val).eval σ = true)]
  simp [Fin.forall_fin_succ, orCl]; grind

theorem guardEqCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (g : Literal ℕ) (a b : ℕ) :
    (∀ off < 2, (tbl.guardEqCl n g a b off).eval σ = true) ↔ (σ g.1 = !g.2 → σ a = σ b) := by
  rcases g with ⟨gv, gb⟩
  rw [← Fin.forall_iff (p := fun o : Fin 2 => (tbl.guardEqCl n (gv, gb) a b o.val).eval σ = true)]
  cases gb <;> simp [Fin.forall_fin_succ, guardEqCl] <;> grind

theorem eqCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b : ℕ) :
    (∀ off < 2, (tbl.eqCl n a b off).eval σ = true) ↔ σ a = σ b := by
  rw [← Fin.forall_iff (p := fun off : Fin 2 => (tbl.eqCl n a b off.val).eval σ = true)]
  simp [Fin.forall_fin_succ, eqCl]; grind

/-- Prefix-OR 1-hot equivalence for `oneHotCl`. -/
theorem oneHotCl_eval_iff (n wire blkHot blkOr len : ℕ) (hlen : 1 ≤ len) (σ : ℕ → Bool) :
    (∀ idx < len, ∀ csel < 5, (tbl.oneHotCl n wire blkHot blkOr len idx csel).eval σ = true) ↔
      ∃ a : Fin len,
        (∀ i < len, σ (tbl.varIdx n wire blkHot 0 0 i) = decide (i = a.val)) ∧
        (∀ i < len, σ (tbl.varIdx n wire blkOr 0 0 i) = decide (a.val ≤ i)) := by
  let H := fun i => σ (tbl.varIdx n wire blkHot 0 0 i)
  let O := fun i => σ (tbl.varIdx n wire blkOr 0 0 i)
  constructor
  · intro h
    have h0 : O 0 = H 0 := by
      have hc (c : Fin 2) := h 0 (by omega) c.val (by omega)
      simp [Fin.forall_fin_succ, oneHotCl, show 0 < len by omega] at hc; grind
    have hstep (i : ℕ) (hi : i + 1 < len) :
        O (i + 1) = (O i || H (i + 1)) ∧ ¬(O i = true ∧ H (i + 1) = true) := by
      have hc (c : Fin 4) := h (i + 1) hi c.val (by omega)
      simp [Fin.forall_fin_succ, oneHotCl, hi] at hc; grind
    have hlast : O (len - 1) = true := by
      have c4 := h (len - 1) (by omega) 4 (by omega)
      by_cases h1 : len = 1 <;>
        simpa [oneHotCl, h1, show len - 1 < len by omega, Nat.sub_add_cancel hlen,
          show len ≠ 1 → len - 1 ≠ 0 by omega, O] using c4
    have hex : ∃ i, O i = true := ⟨len - 1, hlast⟩
    set a := Nat.find hex
    have hO_eq : ∀ i < len, O i = decide (a ≤ i) := fun i => by
      induction i using Nat.strong_induction_on with | ind i ih =>
      intro hi
      rcases lt_trichotomy i a with hlt | heq | hgt
      · simp [Nat.not_le_of_gt hlt, Bool.eq_false_iff.2 (Nat.find_min hex hlt)]
      · simp [heq, a, Nat.find_spec hex]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        simp [Nat.le_of_lt hgt, (hstep j hi).1, ih j (Nat.lt_succ_self j) (by omega),
          Nat.le_of_lt_succ hgt]
    refine ⟨⟨a, Nat.lt_of_le_of_lt (Nat.find_min' hex hlast) (by omega)⟩, fun i hi => ?_, hO_eq⟩
    rcases i with _ | i
    · exact h0.symm.trans ((hO_eq 0 hi).trans (by simp [eq_comm]))
    · obtain ⟨hs1, hs2⟩ := hstep i hi
      simp only [hO_eq i (by omega), hO_eq (i + 1) hi] at hs1 hs2
      cases hH : H (i + 1) <;> simp [H, hH] at hs1 hs2 ⊢ <;> omega
  · rintro ⟨a, hH, hO⟩ idx hidx csel _
    have ⟨_, _, _⟩ : a.val < len ∧ _ ∧ _ := ⟨a.isLt, hH idx hidx, hO idx hidx⟩
    rcases idx with _ | idx
    · simp only [oneHotCl, hidx, beq_self_eq_true, ↓reduceIte]
      split_ifs <;> simp_all <;> omega
    · have := hO idx (by omega)
      simp only [oneHotCl, hidx, beq_eq_false_iff_ne.2 (Nat.succ_ne_zero _),
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs <;> simp_all <;> omega

end LinTable

end Cslib.Complexity.TimeSpace
