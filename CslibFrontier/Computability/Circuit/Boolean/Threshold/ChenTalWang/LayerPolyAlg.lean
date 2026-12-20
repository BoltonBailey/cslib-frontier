/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.F2Poly
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.WindowPolynomial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.CombinatorialLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.List.IterateFlatMap
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit backward layer recursion for list-approximating `1hotSUM`

This module implements the explicit computable window indicators and iterative backward layer
recursion (`layerPolyTagged`) realizing the polynomials `A_{k, s}` of
[Chen, Tal, Wang, Section 5.1, Lemma 5.1][ChenTalWang2026] on a native deterministic multi-tape
Turing machine (`Turing.MultiTapeTM`).

Given nested duplicate-free layer lists `layers = [L_0, …, L_K]` (`L_k ⊆ [m]`), integer advice
`advice = [a_0, …, a_K]`, and half-window width `w`, `layerPolyTagged m w layers advice` runs a
single `(K + 1) * (2 * w + 1)`-step `iterFlatMap` over `LayerBuildState` to produce a tagged
monomial list `(s, mon) : List (ℕ × List ℕ)` representing all `m + 1` output coordinate
polynomials `A_{0, 0}, …, A_{0, m}` simultaneously:

* `eval_layerPolyCoord`: under `|weightOn L_k x - 2 weightOn L_{k+1} x - a_k| ≤ w` and
  `|weightOn L_K x - a_K| ≤ w`, coordinate `s` evaluates to `decide (weightOn L_0 x = s)`.
* `degree_layerPolyCoord_le`: every coordinate has degree at most `(K + 1) * (2 * w)`.
* `computableInPolyTime_layerBuildStep`, `layerBuildStep_iter_bounds`,
  `encLayerBuildState_iter_length_le`: per-step polynomial time and uniform stream/encoding bounds.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.LayerBuildCtx`, `.encLayerBuildCtx`,
  `.LayerBuildState`, `.encLayerBuildState`, `.layerBuildStep`: iterative backward builder state.
* `Cslib.Circuits.Boolean.ChenTalWang.layerPolyTagged`, `.layerPolyCoord`: tagged monomial list
  for `(A_{0, 0}, …, A_{0, m})` and coordinate extraction.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.eval_layerPolyCoord`
* `Cslib.Circuits.Boolean.ChenTalWang.degree_layerPolyCoord_le`
* `Cslib.Circuits.Boolean.ChenTalWang.layerBuildStep_iter_bounds`
* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_layerBuildStep`
* `Cslib.Circuits.Boolean.ChenTalWang.encLayerBuildState_iter_length_le`

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Computable window indicator coefficients -/

private def windowCoeffs (w : ℕ) (c : ℤ) (s : ℕ) : List Bool :=
  let a := (c - (w : ℤ)).toNat
  chooseInterpolantF2 a ((List.range (2 * w + 1)).map fun u => decide (a + u = s))

private theorem length_windowCoeffs (w : ℕ) (c : ℤ) (s : ℕ) :
    (windowCoeffs w c s).length = 2 * w + 1 := by
  simp [windowCoeffs]

private theorem evalChooseBasisF2_windowCoeffs (w : ℕ) (c : ℤ) (s v : ℕ) (hv : |(v : ℤ) - c| ≤ w) :
    evalChooseBasisF2 (windowCoeffs w c s) v = decide (v = s) := by
  unfold windowCoeffs
  set a := (c - (w : ℤ)).toNat
  rw [abs_le] at hv
  have hto := Int.self_le_toNat (c - (w : ℤ))
  have ha_le : a ≤ v := by omega
  have hlt : v - a < 2 * w + 1 := by omega
  have hv_eq : a + (v - a) = v := Nat.add_sub_of_le ha_le
  have h := evalChooseBasisF2_chooseInterpolantF2 a
    ((List.range (2 * w + 1)).map fun u => decide (a + u = s)) (v - a) (by simpa using hlt)
  simpa [hv_eq] using h

private theorem computableInPolyTime_windowCoeffs :
    ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => windowCoeffs p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encIntBin) encNat) encBits := by
  have hcast : ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => (p.1.1 : ℤ))
      (encProd (encProd encUnary encIntBin) encNat) encIntBin :=
    intBin_natCast_unary.comp (by polytime)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => (p.1.2 - (p.1.1 : ℤ)).toNat)
      (encProd (encProd encUnary encIntBin) encNat) encNat := by
    have _ := hcast
    polytime
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => List.range (2 * p.1.1 + 1))
      (encProd (encProd encUnary encIntBin) encNat) (encList encNat) :=
    ComputableInPolyTime.range_binary' (by polytime)
  have hvals : ComputableInPolyTime
      (fun p : (ℕ × ℤ) × ℕ =>
        let a := (p.1.2 - (p.1.1 : ℤ)).toNat
        (List.range (2 * p.1.1 + 1)).map fun u => decide (a + u = p.2))
      (encProd (encProd encUnary encIntBin) encNat) encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrange
      ((by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
          (encProd encNat encNat) encBool).comp
        ((binary_add.comp ((ha.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
  exact computableInPolyTime_chooseInterpolantF2.comp (ComputableInPolyTime.pair ha hvals)

/-! ### 2. Iterative backward layer recursion (`layerPolyTagged`) -/

/-- Immutable context carried during iterative backward layer polynomial construction. -/
structure LayerBuildCtx where
  /-- Number of input variables (`m`, encoded in unary). -/
  m : ℕ
  /-- Half-window width (`w`, encoded in unary; each window polynomial has degree `≤ 2 * w`). -/
  w : ℕ
  /-- Reversed layer list `[Layer_K, …, Layer_0]`. -/
  layersRev : List (List ℕ)
  /-- Reversed advice list `[a_K, …, a_0]`. -/
  adviceRev : List ℤ
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `LayerBuildCtx` (unary `m` and `w`, binary lists). -/
enc_structure encLayerBuildCtx : LayerBuildCtx where
  m : encUnary,
  w : encUnary,
  layersRev : (encList (encList encNat)),
  adviceRev : (encList encIntBin)

/-- State of the unified `iterFlatMap` backward layer polynomial builder. -/
structure LayerBuildState where
  /-- Shared problem context. -/
  ctx : LayerBuildCtx
  /-- Number of layers already branched (`0, …, K + 1`). -/
  layerIdx : ℕ
  /-- Remaining pick substeps inside the current layer (`0` means ready to branch next layer). -/
  substep : ℕ
  /-- Remaining variables to pick from `tail` in the current window monomial. -/
  rem : ℕ
  /-- Current output coordinate `s ≤ m`. -/
  s : ℕ
  /-- Remaining suffix of the current layer to pick variables from. -/
  tail : List ℕ
  /-- Accumulated monomial (list of variable indices). -/
  mon : List ℕ
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `LayerBuildState`. -/
enc_structure encLayerBuildState : LayerBuildState where
  ctx : encLayerBuildCtx,
  layerIdx : encNat,
  substep : encNat,
  rem : encNat,
  s : encNat,
  tail : (encList encNat),
  mon : (encList encNat)

/-- One `flatMap` step of iterative backward layer recursion. -/
def layerBuildStep (st : LayerBuildState) : List LayerBuildState :=
  match st.substep with
  | 0 =>
    let L := st.ctx.layersRev.getD st.layerIdx []
    let a := st.ctx.adviceRev.getD st.layerIdx 0
    (List.range (st.ctx.m + 1)).flatMap fun s' =>
      let coeffs := windowCoeffs st.ctx.w (2 * (st.s : ℤ) + a) s'
      ((List.range coeffs.length).filter fun d => coeffs.getD d false).map fun d =>
        ⟨st.ctx, st.layerIdx + 1, 2 * st.ctx.w, d, s', L, st.mon⟩
  | u + 1 =>
    match st.rem with
    | 0 => [⟨st.ctx, st.layerIdx, u, 0, st.s, [], st.mon⟩]
    | r + 1 =>
      (List.range st.tail.length).map fun idx =>
        ⟨st.ctx, st.layerIdx, u, r, st.s, st.tail.drop (idx + 1), st.tail.getD idx 0 :: st.mon⟩

/-- Construct all tagged monomials `(s, mon)` of the backward layer polynomials
`A_{0, 0}, …, A_{0, m}` for `layers = [L_0, …, L_K]` and `advice = [a_0, …, a_K]`. -/
@[expose] def layerPolyTagged (m w : ℕ) (layers : List (List ℕ)) (advice : List ℤ) :
    List (ℕ × List ℕ) :=
  let ctx : LayerBuildCtx := ⟨m, w, layers.reverse, advice.reverse⟩
  let init : List LayerBuildState := [⟨ctx, 0, 0, 0, 0, [], []⟩]
  let final := (fun L => L.flatMap layerBuildStep)^[layers.length * (2 * w + 1)] init
  final.map fun st => (st.s, st.mon)

/-- Extract the `s`-th coordinate `F2Poly` from a tagged monomial list. -/
@[expose] def layerPolyCoord (pairs : List (ℕ × List ℕ)) (s : ℕ) : F2Poly :=
  ⟨(pairs.filter fun p => decide (p.1 = s)).map Prod.snd⟩

/-! ### 3. Semantic exactness and degree bound -/

private theorem layerBuildStep_pick_iter (ctx : LayerBuildCtx) (idx s : ℕ) :
    ∀ (u r : ℕ) (tail mon : List ℕ),
      ((fun L => L.flatMap layerBuildStep)^[u] [⟨ctx, idx, u, r, s, tail, mon⟩]) =
        ((fun L => L.flatMap sublistsStep)^[u] [(r, tail, mon)]).map fun p =>
          ⟨ctx, idx, 0, p.1, s, p.2.1, p.2.2⟩ := by
  intro u
  induction u with
  | zero => intro r tail mon; rfl
  | succ u ih =>
    intro r tail mon
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layerBuildStep, sublistsStep]
    cases r with
    | zero => exact ih 0 [] mon
    | succ r =>
      rw [ForMathlib.List.flatMap_iterate_eq_flatMap layerBuildStep u,
        ForMathlib.List.flatMap_iterate_eq_flatMap sublistsStep u,
        List.map_flatMap, List.flatMap_map, List.flatMap_map]
      exact List.flatMap_congr fun i _ => ih r _ _

private theorem eval_filter_append {m : ℕ} (x : BitString m) (s : ℕ)
    (l₁ l₂ : List (ℕ × List ℕ)) :
    (layerPolyCoord (l₁ ++ l₂) s).eval x =
      ((layerPolyCoord l₁ s).eval x ^^ (layerPolyCoord l₂ s).eval x) := by
  have h : layerPolyCoord (l₁ ++ l₂) s = (layerPolyCoord l₁ s).add (layerPolyCoord l₂ s) := by
    simp [layerPolyCoord, F2Poly.add, List.filter_append]
  rw [h, F2Poly.eval_add]

private theorem xor_evalMonomial_sublistsOfLen {m : ℕ} (x : BitString m) (k : ℕ) (xs : List ℕ) :
    ((sublistsOfLen k xs).map (F2Poly.evalMonomial x)).foldl xor false =
      chooseMod2 (xs.countP fun i => if h : i < m then x ⟨i, h⟩ else false) k := by
  rw [foldl_xor_eq_countP_mod2, List.countP_map, chooseMod2_eq]
  change decide ((sublistsOfLen k xs).countP
    (fun s => s.all fun i => if h : i < m then x ⟨i, h⟩ else false) % 2 = 1) = _
  rw [countP_all_sublistsOfLen]

private theorem eval_flatMap_sublists {m : ℕ} (x : BitString m) (L mon : List ℕ) (ds : List ℕ) :
    (⟨ds.flatMap fun d => (sublistsOfLen d L).map (· ++ mon)⟩ : F2Poly).eval x =
      (F2Poly.evalMonomial x mon &&
        (ds.map fun d =>
          chooseMod2 (L.countP fun i => if h : i < m then x ⟨i, h⟩ else false) d).foldl
            xor false) := by
  induction ds with
  | nil => simp [F2Poly.eval]
  | cons d ds ihd =>
    rw [show (⟨(d :: ds).flatMap fun d => (sublistsOfLen d L).map (· ++ mon)⟩ : F2Poly) =
        (⟨(sublistsOfLen d L).map (· ++ mon)⟩ : F2Poly).add
          ⟨ds.flatMap fun d => (sublistsOfLen d L).map (· ++ mon)⟩ from rfl,
      F2Poly.eval_add, ihd, F2Poly.eval, F2Poly.foldl_evalMonomial_eq_map, List.map_map,
      List.map_congr_left
        (g := (F2Poly.evalMonomial x mon && ·) ∘ F2Poly.evalMonomial x)
        fun s _ => by simp [F2Poly.evalMonomial_append, Bool.and_comm],
      ← List.map_map, foldl_xor_map_and, xor_evalMonomial_sublistsOfLen, List.map_cons,
      List.foldl_cons, Bool.false_xor, foldl_xor_init (chooseMod2 _ d),
      Bool.and_xor_distrib_left]

private theorem evalChooseBasisF2_eq_filter_xor (cs : List Bool) (wL : ℕ) :
    (((List.range cs.length).filter fun d => cs.getD d false).map
      fun d => chooseMod2 wL d).foldl xor false = evalChooseBasisF2 cs wL := by
  unfold evalChooseBasisF2
  rw [show (cs.zipIdx.map fun p => p.1 && chooseMod2 wL p.2) =
      (List.range cs.length).map fun d => cs.getD d false && chooseMod2 wL d from
    List.ext_getElem (by simp) fun i _ h2 => by
      simp [List.getD_eq_getElem?_getD, show i < cs.length by simpa using h2]]
  induction (List.range cs.length) with
  | nil => rfl
  | cons d ds ihd =>
    cases hcd : cs.getD d false <;>
      simp only [List.filter_cons, hcd, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        Bool.false_and, Bool.true_and, List.foldl_cons, Bool.false_xor]
    · exact ihd
    · rw [foldl_xor_init (chooseMod2 wL d), foldl_xor_init (chooseMod2 wL d), ihd]

private theorem eval_layerBuildStep_macro_one {m : ℕ} (x : BitString m)
    (ctx : LayerBuildCtx) (idx rem t : ℕ) (tail mon : List ℕ) (s' : ℕ) (hs' : s' ≤ ctx.m) :
    let L := ctx.layersRev.getD idx []
    let a := ctx.adviceRev.getD idx 0
    (layerPolyCoord (((fun M => M.flatMap layerBuildStep)^[2 * ctx.w + 1]
      [⟨ctx, idx, 0, rem, t, tail, mon⟩]).map fun st => (st.s, st.mon)) s').eval x =
      (F2Poly.evalMonomial x mon &&
        evalChooseBasisF2 (windowCoeffs ctx.w (2 * (t : ℤ) + a) s')
          (L.countP fun i => if h : i < m then x ⟨i, h⟩ else false)) := by
  intro L a
  have hout : (((fun M => M.flatMap layerBuildStep)^[2 * ctx.w + 1]
        [⟨ctx, idx, 0, rem, t, tail, mon⟩]).map fun st => (st.s, st.mon)) =
      (List.range (ctx.m + 1)).flatMap fun s₀ =>
        let cs := windowCoeffs ctx.w (2 * (t : ℤ) + a) s₀
        (((List.range cs.length).filter fun d => cs.getD d false).flatMap fun d =>
          (sublistsOfLen d L).map (· ++ mon)).map fun z => (s₀, z) := by
    rw [Function.iterate_succ_apply,
      ForMathlib.List.flatMap_iterate_eq_flatMap layerBuildStep (2 * ctx.w)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layerBuildStep,
      List.flatMap_assoc, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun s₀ _ => List.flatMap_congr fun d hd => ?_
    have hd_le : d ≤ 2 * ctx.w := Nat.lt_succ_iff.mp <| by
      simpa [length_windowCoeffs] using List.mem_range.mp (List.mem_filter.mp hd).1
    rw [layerBuildStep_pick_iter, ← sublistsStep_iter_extra L (2 * ctx.w) d hd_le,
      ← sublistsStep_iter_map_append L (2 * ctx.w) d mon hd_le, List.map_map, List.map_map]
    rfl
  rw [hout, layerPolyCoord, ForMathlib.List.filter_flatMap_tagged s' (List.range (ctx.m + 1)) _
    List.nodup_range (List.mem_range.mpr (by omega)), eval_flatMap_sublists,
    evalChooseBasisF2_eq_filter_xor]

private theorem xor_indicator_pick (ts : List ℕ) (v : ℕ) (g : ℕ → Bool)
    (hnd : ts.Nodup) (hv : v ∈ ts) :
    (ts.map fun t => decide (v = t) && g t).foldl xor false = g v := by
  induction ts with
  | nil => simp at hv
  | cons t ts ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.foldl_cons, Bool.false_xor, foldl_xor_init]
    by_cases hvt : v = t
    · subst hvt
      simp only [decide_true, Bool.true_and]
      rw [foldl_xor_eq_false fun b hb => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        simp [show v ≠ u from fun h => hnd.1 (h ▸ hu)], Bool.xor_false]
    · simp only [decide_eq_false hvt, Bool.false_and, Bool.false_xor]
      exact ih hnd.2 ((List.mem_cons.mp hv).resolve_left hvt)

private theorem xor_group_by_coord {m : ℕ} (x : BitString m) (g : ℕ → Bool)
    (ts : List ℕ) (ps : List (ℕ × List ℕ)) (hnd : ts.Nodup) (hmem : ∀ p ∈ ps, p.1 ∈ ts) :
    (ps.map fun p => F2Poly.evalMonomial x p.2 && g p.1).foldl xor false =
      (ts.map fun t => (layerPolyCoord ps t).eval x && g t).foldl xor false := by
  induction ps with
  | nil => exact (foldl_xor_eq_false fun b hb => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp [layerPolyCoord, F2Poly.eval]).symm
  | cons p ps ih =>
    rw [List.map_cons, List.foldl_cons, Bool.false_xor, foldl_xor_init,
      ih fun q hq => hmem q (List.mem_cons_of_mem p hq),
      List.map_congr_left fun t _ => (by
        rw [← List.singleton_append, eval_filter_append]
        by_cases hpt : p.1 = t <;>
          simp [layerPolyCoord, F2Poly.eval, hpt, Bool.and_xor_distrib_right] :
        ((layerPolyCoord (p :: ps) t).eval x && g t) =
          ((decide (p.1 = t) && (F2Poly.evalMonomial x p.2 && g t)) ^^
            ((layerPolyCoord ps t).eval x && g t))),
      foldl_xor_map_xor, xor_indicator_pick ts p.1 _ hnd (hmem p List.mem_cons_self)]

private theorem eval_layerBuildStep_macro_list {m : ℕ} (x : BitString m)
    (ctx : LayerBuildCtx) (idx : ℕ) (sts : List LayerBuildState) (s' : ℕ) (hs' : s' ≤ ctx.m)
    (hsts : ∀ st ∈ sts, st.ctx = ctx ∧ st.layerIdx = idx ∧ st.substep = 0 ∧ st.s ≤ ctx.m) :
    (layerPolyCoord (((fun M => M.flatMap layerBuildStep)^[2 * ctx.w + 1] sts).map
      fun st => (st.s, st.mon)) s').eval x =
      ((List.range (ctx.m + 1)).map fun t =>
        (layerPolyCoord (sts.map fun st => (st.s, st.mon)) t).eval x &&
          evalChooseBasisF2 (windowCoeffs ctx.w (2 * (t : ℤ) + ctx.adviceRev.getD idx 0) s')
            ((ctx.layersRev.getD idx []).countP fun i =>
              if h : i < m then x ⟨i, h⟩ else false)).foldl xor false := by
  set g : ℕ → Bool := fun t => evalChooseBasisF2
    (windowCoeffs ctx.w (2 * (t : ℤ) + ctx.adviceRev.getD idx 0) s')
    ((ctx.layersRev.getD idx []).countP fun i => if h : i < m then x ⟨i, h⟩ else false)
  refine Eq.trans ?_ (xor_group_by_coord x g (List.range (ctx.m + 1)) _ List.nodup_range fun p hp =>
    let ⟨st, hst, hpeq⟩ := List.mem_map.mp hp
    hpeq ▸ List.mem_range.mpr (Nat.lt_succ_of_le (hsts st hst).2.2.2))
  induction sts with
  | nil => simp [ForMathlib.List.flatMap_iterate_nil, layerPolyCoord, F2Poly.eval]
  | cons st rest ih =>
    rcases st with ⟨c0, i0, u0, r0, s0, t0, m0⟩
    obtain ⟨rfl, rfl, rfl, _⟩ := hsts _ List.mem_cons_self
    rw [← List.singleton_append, ForMathlib.List.flatMap_iterate_append, List.map_append,
      eval_filter_append, ih fun q hq => hsts q (List.mem_cons_of_mem _ hq), List.singleton_append,
      List.map_cons, List.map_cons, List.foldl_cons, Bool.false_xor,
      foldl_xor_init (F2Poly.evalMonomial x m0 && g s0),
      eval_layerBuildStep_macro_one x c0 i0 r0 s0 t0 m0 s' hs']

private theorem layerBuildStep_macro_shape (ctx : LayerBuildCtx) (j : ℕ) :
    ∀ st ∈ (fun M => M.flatMap layerBuildStep)^[j * (2 * ctx.w + 1)]
      [⟨ctx, 0, 0, 0, 0, [], []⟩],
      st.ctx = ctx ∧ st.layerIdx = j ∧ st.substep = 0 ∧ st.s ≤ ctx.m ∧
        st.mon.length ≤ j * (2 * ctx.w) := by
  induction j with
  | zero =>
    intro st hst
    simp only [Nat.zero_mul, Function.iterate_zero_apply, List.mem_singleton] at hst
    subst hst
    simp
  | succ j ih =>
    intro st hst
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply,
      ForMathlib.List.flatMap_iterate_eq_flatMap layerBuildStep (2 * ctx.w + 1)] at hst
    obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
    obtain ⟨hc, hi, hu, hs, hml⟩ := ih prev hprev
    rcases prev with ⟨c0, i0, u0, r0, s0, t0, m0⟩
    dsimp only at hc hi hu
    subst hc hi hu
    rw [Function.iterate_succ_apply,
      ForMathlib.List.flatMap_iterate_eq_flatMap layerBuildStep (2 * c0.w)] at hst'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, layerBuildStep] at hst'
    obtain ⟨mid, hmid, hst''⟩ := List.mem_flatMap.mp hst'
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hmid
    rcases hmid with ⟨s', hs', d, ⟨hd, _⟩, rfl⟩
    rw [length_windowCoeffs] at hd
    rw [layerBuildStep_pick_iter, List.mem_map] at hst''
    rcases hst'' with ⟨p, hp, rfl⟩
    have hlen : p.2.2 ∈ ((fun M => M.flatMap sublistsStep)^[2 * c0.w]
        [(d, c0.layersRev.getD i0 [], m0)]).map (·.2.2) := List.mem_map_of_mem hp
    rw [sublistsStep_iter_map_append _ (2 * c0.w) d m0 (by omega),
      sublistsStep_iter_extra _ (2 * c0.w) d (by omega), List.mem_map] at hlen
    rcases hlen with ⟨sub, hsub, hsub_eq⟩
    refine ⟨rfl, rfl, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [← hsub_eq, List.length_append, (mem_sublistsOfLen_spec hsub).1]
    nlinarith

private theorem getD_reverse_eq {α : Type*} (l : List α) (dflt : α) {j : ℕ} (hj : j < l.length) :
    l.reverse.getD j dflt = l.getD (l.length - 1 - j) dflt := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hj), List.getElem?_eq_getElem (by omega),
    List.getElem_reverse]

private theorem countP_eq_weightOn {m : ℕ} (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ i ∈ L, i < m)
    (x : BitString m) :
    (L.countP fun i => if h : i < m then x ⟨i, h⟩ else false) =
      weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ L) x := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _), weightOn]
  refine Finset.card_bij (fun a ha => ⟨a, hlt a (List.mem_filter.mp (List.mem_toFinset.mp ha)).1⟩)
    (fun a ha => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
      simpa [h1, hlt a h1] using h2)
    (fun _ _ _ _ h => congrArg Fin.val h) (fun i hi => ⟨i.val, by simp_all [i.isLt], rfl⟩)

/-- **Exactness of `layerPolyTagged`**: given `layers = [L_0, …, L_K]` (`K + 1` duplicate-free
lists of indices `< m`) and `advice = [a_0, …, a_K]`, under `LayerCondition` at every `k < K` and
`|weightOn (L_K) x - a_K| ≤ w`, the `s`-th coordinate of `layerPolyTagged` evaluates to
`decide (weightOn (L_0) x = s)` for every `s : ℕ`. -/
theorem eval_layerPolyCoord {m : ℕ} (w : ℕ) (layers : List (List ℕ)) (advice : List ℤ)
    (hlen : 0 < layers.length) (hadv : advice.length = layers.length)
    (hnd : ∀ L ∈ layers, L.Nodup) (hlt : ∀ L ∈ layers, ∀ i ∈ L, i < m)
    (x : BitString m)
    (hK : |(weightOn (Finset.univ.filter fun i : Fin m =>
        i.val ∈ layers.getD (layers.length - 1) []) x : ℤ) -
      advice.getD (layers.length - 1) 0| ≤ w)
    (hB : ∀ k, k + 1 < layers.length →
      |(weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD k []) x : ℤ) -
        2 * weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD (k + 1) []) x -
        advice.getD k 0| ≤ w)
    (s : ℕ) :
    (layerPolyCoord (layerPolyTagged m w layers advice) s).eval x =
      decide (weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD 0 []) x = s) := by
  let ctx : LayerBuildCtx := ⟨m, w, layers.reverse, advice.reverse⟩
  let wIdx (k : ℕ) := weightOn (Finset.univ.filter fun i : Fin m => i.val ∈ layers.getD k []) x
  let tgt (j : ℕ) := if j = 0 then 0 else wIdx (layers.length - j)
  by_cases hs : s ≤ m
  · suffices ∀ j ≤ layers.length, ∀ s' ≤ m,
        (layerPolyCoord (((fun M => M.flatMap layerBuildStep)^[j * (2 * w + 1)]
          [⟨ctx, 0, 0, 0, 0, [], []⟩]).map fun st => (st.s, st.mon)) s').eval x =
          decide (tgt j = s') by
      simpa [layerPolyTagged, tgt, wIdx, Nat.ne_of_gt hlen] using this layers.length le_rfl s hs
    intro j
    induction j with
    | zero =>
      intro _ s' _
      by_cases h0 : s' = 0 <;> simp [tgt, layerPolyCoord, F2Poly.eval, F2Poly.evalMonomial, h0,
        Ne.symm]
    | succ j ih =>
      intro hj s' hs'
      have hmem : layers.getD (layers.length - 1 - j) [] ∈ layers := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show layers.length - 1 - j < layers.length by omega)]
      have htgt_le : tgt j ≤ m := by
        dsimp only [tgt]
        split_ifs
        · exact Nat.zero_le _
        · exact (Finset.card_le_univ _).trans (by simp)
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply,
        eval_layerBuildStep_macro_list x ctx j _ s' hs' fun st hst =>
          let h := layerBuildStep_macro_shape ctx j st hst; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
        getD_reverse_eq layers [] (by omega), countP_eq_weightOn _ (hnd _ hmem) (hlt _ hmem) x,
        getD_reverse_eq advice 0 (by omega), hadv,
        List.map_congr_left fun t ht =>
          congrArg (· && _) (ih (by omega) t (Nat.lt_succ_iff.mp (List.mem_range.mp ht))),
        xor_indicator_pick _ (tgt j) _ List.nodup_range (List.mem_range.mpr (by omega))]
      refine (evalChooseBasisF2_windowCoeffs w _ s' _ ?_).trans (by
        simp [tgt, wIdx, show layers.length - (j + 1) = layers.length - 1 - j by omega])
      cases j with
      | zero => simpa [tgt, wIdx] using hK
      | succ j =>
        simpa [tgt, wIdx, show layers.length - 1 - (j + 1) + 1 = layers.length - (j + 1) by omega,
          sub_sub, add_comm] using hB (layers.length - 1 - (j + 1)) (by omega)
  · rw [layerPolyTagged, layerPolyCoord, F2Poly.eval,
      List.filter_eq_nil_iff.mpr fun p hp => by
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hp
        have : st.s ≤ m := (layerBuildStep_macro_shape ctx layers.length st hst).2.2.2.1
        simp [show st.s ≠ s by omega]]
    have : wIdx 0 ≤ m := (Finset.card_le_univ _).trans (by simp)
    exact (decide_eq_false (show wIdx 0 ≠ s by omega)).symm

/-- Degree bound for every coordinate polynomial of `layerPolyTagged`: at most
`layers.length * (2 * w)`. -/
theorem degree_layerPolyCoord_le (m w : ℕ) (layers : List (List ℕ)) (advice : List ℤ) (s : ℕ) :
    (layerPolyCoord (layerPolyTagged m w layers advice) s).degree ≤ layers.length * (2 * w) := by
  rw [F2Poly.degree_le_iff]
  intro mon hmon
  simp only [layerPolyCoord, layerPolyTagged, List.mem_map, List.mem_filter] at hmon
  rcases hmon with ⟨⟨s', mon'⟩, ⟨⟨st, hst, hp⟩, _⟩, rfl⟩
  have hshape := layerBuildStep_macro_shape ⟨m, w, layers.reverse, advice.reverse⟩ layers.length
    st hst
  injection hp with _ hm
  subst hm
  exact hshape.2.2.2.2

/-! ### 4. Size bounds and `MultiTapeTM` `linearPolyBox` certificate -/

private theorem layerBuildStep_card_le (ctx : LayerBuildCtx) (st : LayerBuildState)
    (hctx : st.ctx = ctx) (htail : st.tail.length ≤ ctx.m) :
    (layerBuildStep st).length ≤
      if st.substep = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1 := by
  cases hu : st.substep with
  | zero =>
    simp only [layerBuildStep, hu, ↓reduceIte, List.length_flatMap]
    calc _ ≤ ((List.range (st.ctx.m + 1)).map fun _ => 2 * st.ctx.w + 1).sum := by
          refine List.sum_le_sum fun s' _ => ?_
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp [length_windowCoeffs])
      _ = (ctx.m + 1) * (2 * ctx.w + 1) := by simp [hctx]
  | succ u =>
    simp only [layerBuildStep, hu, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    cases hr : st.rem with
    | zero => simp
    | succ r =>
      simp only [List.length_map, List.length_range]
      omega

private def layerStepInv (ctx : LayerBuildCtx) (j u : ℕ) (st : LayerBuildState) : Prop :=
  st.ctx = ctx ∧ st.layerIdx = j ∧ st.substep = u ∧ st.rem ≤ 2 * ctx.w ∧
    st.s ≤ ctx.m ∧ st.tail.length ≤ ctx.m ∧ (∀ i ∈ st.tail, i < ctx.m) ∧
    st.mon.length + u ≤ j * (2 * ctx.w) + 2 * ctx.w ∧ (∀ i ∈ st.mon, i < ctx.m)

private theorem layerBuildStep_step_inv (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m)
    (M : List LayerBuildState) (j u : ℕ) (hu_le : u ≤ 2 * ctx.w)
    (hM : ∀ st ∈ M, layerStepInv ctx j u st) :
    (M.flatMap layerBuildStep).length ≤
        M.length * (if u = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1) ∧
      ∀ st ∈ M.flatMap layerBuildStep,
        layerStepInv ctx (if u = 0 then j + 1 else j) (if u = 0 then 2 * ctx.w else u - 1) st := by
  have hlen : (M.flatMap layerBuildStep).length ≤
      M.length * (if u = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1) := by
    rw [List.length_flatMap]
    calc _ ≤ (M.map fun _ => if u = 0 then (ctx.m + 1) * (2 * ctx.w + 1) else ctx.m + 1).sum := by
          refine List.sum_le_sum fun st hst => ?_
          have h := hM st hst
          simpa [h.2.2.1] using layerBuildStep_card_le ctx st h.1 h.2.2.2.2.2.1
      _ = M.length * _ := by simp
  refine ⟨hlen, fun st hst => ?_⟩
  obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
  obtain ⟨hc, hi, hu, hr, hs, htl, hte, hml, hme⟩ := hM prev hprev
  cases u with
  | zero =>
    simp only [layerBuildStep, hu, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter] at hst'
    rcases hst' with ⟨s', hs', d, ⟨hd, _⟩, rfl⟩
    rw [length_windowCoeffs, hc] at hd
    rw [hc] at hs'
    have hL_in := List.getD_mem_or prev.ctx.layersRev prev.layerIdx []
    refine ⟨hc, by simp [hi], by simp [hc], by dsimp only; omega, by dsimp only; omega,
      hL_in.elim (fun hm => hlenL _ (hc ▸ hm))
        (fun h0 => by dsimp only; rw [h0]; exact Nat.zero_le _),
      fun i hi' => hL_in.elim (fun hm => helemL _ (hc ▸ hm) i hi')
        (fun h0 => by dsimp only at hi'; rw [h0] at hi'; cases hi'),
      by simp only [↓reduceIte]; nlinarith, hme⟩
  | succ u =>
    simp only [layerBuildStep, hu] at hst'
    cases hpr : prev.rem with
    | zero =>
      simp only [hpr, List.mem_singleton] at hst'
      subst hst'
      refine ⟨hc, by simp [hi], by simp, Nat.zero_le _, hs, Nat.zero_le _, by simp, ?_, hme⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      omega
    | succ r =>
      simp only [hpr, List.mem_map, List.mem_range] at hst'
      rcases hst' with ⟨idx, hidx, rfl⟩
      have hget : prev.tail.getD idx 0 < ctx.m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        exact hte _ (List.getElem_mem hidx)
      refine ⟨hc, by simp [hi], by simp, by dsimp only; omega, hs,
        (List.length_drop ..).trans_le (Nat.sub_le_of_le_add (by omega)),
        fun i hi' => hte i (List.mem_of_mem_drop hi'), ?_,
        fun i hi' => (List.mem_cons.mp hi').elim (fun h => h ▸ hget) (hme i)⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        List.length_cons]
      omega

private theorem layerBuildStep_mon_step {prev st : LayerBuildState}
    (hst : st ∈ layerBuildStep prev) :
    st.mon.length ≤ prev.mon.length + if prev.substep = 0 then 0 else 1 := by
  cases hu : prev.substep with
  | zero =>
    simp only [layerBuildStep, hu, List.mem_flatMap, List.mem_map] at hst
    rcases hst with ⟨_, _, _, _, rfl⟩
    simp
  | succ u =>
    simp only [layerBuildStep, hu] at hst
    cases hpr : prev.rem with
    | zero =>
      simp only [hpr, List.mem_singleton] at hst
      subst hst
      simp
    | succ r =>
      simp only [hpr, List.mem_map] at hst
      rcases hst with ⟨_, _, rfl⟩
      simp

private theorem layerBuildStep_iter_qr_step (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m) (q : ℕ)
    (hbase :
      let L := (fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1)]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]
      L.length ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q ∧
        ∀ st ∈ L, layerStepInv ctx q 0 st ∧ st.mon.length ≤ q * (2 * ctx.w)) :
    ∀ r ≤ 2 * ctx.w,
      let L := (fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1) + r]
        [⟨ctx, 0, 0, 0, 0, [], []⟩]
      let B := (ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)
      L.length ≤ (if r = 0 then B ^ q else B ^ q * ((ctx.m + 1) * (2 * ctx.w + 1)) *
        (ctx.m + 1) ^ (r - 1)) ∧
      ∀ st ∈ L,
        layerStepInv ctx (if r = 0 then q else q + 1)
          (if r = 0 then 0 else 2 * ctx.w + 1 - r) st ∧
        st.mon.length + (if r = 0 then 0 else 2 * ctx.w + 1 - r) ≤
          (if r = 0 then q else q + 1) * (2 * ctx.w) := by
  intro r hr
  induction r with
  | zero => simpa only [Nat.add_zero, ↓reduceIte] using hbase
  | succ r ihr =>
    obtain ⟨hl, hm⟩ := ihr (by omega)
    have hstep := layerBuildStep_step_inv ctx hlenL helemL
      ((fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1) + r]
        [⟨ctx, 0, 0, 0, 0, [], []⟩])
      (if r = 0 then q else q + 1) (if r = 0 then 0 else 2 * ctx.w + 1 - r)
      (by split_ifs <;> omega) (fun st hst => (hm st hst).1)
    rw [Nat.add_succ, Function.iterate_succ_apply']
    refine ⟨hstep.1.trans ?_, fun st hst => ?_⟩
    · cases r with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self,
          pow_zero, Nat.mul_one] at hl ⊢
        exact Nat.mul_le_mul_right _ hl
      | succ r =>
        have hnz : 2 * ctx.w + 1 - (r + 1) ≠ 0 := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnz,
          Nat.add_sub_cancel] at hl ⊢
        calc _ ≤ (((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q *
                ((ctx.m + 1) * (2 * ctx.w + 1)) * (ctx.m + 1) ^ r) * (ctx.m + 1) :=
              Nat.mul_le_mul_right _ hl
          _ = _ := by rw [pow_succ]; ring
    · obtain ⟨prev, hprev, hst_mem⟩ := List.mem_flatMap.mp hst
      have hmon := layerBuildStep_mon_step hst_mem
      have hst' := hstep.2 st hst
      have hpm := (hm prev hprev).2
      have hpu := (hm prev hprev).1.2.2.1
      cases r with
      | zero =>
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at hst' hpm hpu ⊢
        rw [hpu] at hmon
        simp only [↓reduceIte, Nat.add_zero] at hmon hpm
        exact ⟨hst', by nlinarith⟩
      | succ r =>
        have hnz : 2 * ctx.w + 1 - (r + 1) ≠ 0 := by omega
        have hsub : 2 * ctx.w + 1 - (r + 1) - 1 = 2 * ctx.w + 1 - (r + 1 + 1) := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnz, hsub]
          at hst' hpm hpu ⊢
        rw [hpu] at hmon
        simp only [hnz, ↓reduceIte] at hmon
        exact ⟨hst', by omega⟩

private theorem layerBuildStep_iter_base (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m) (q : ℕ) :
    let L := (fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1)]
      [⟨ctx, 0, 0, 0, 0, [], []⟩]
    L.length ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q ∧
      ∀ st ∈ L, layerStepInv ctx q 0 st ∧ st.mon.length ≤ q * (2 * ctx.w) := by
  induction q with
  | zero =>
    refine ⟨by simp, fun st hst => ?_⟩
    simp only [Nat.zero_mul, Function.iterate_zero_apply, List.mem_singleton] at hst
    subst hst
    exact ⟨⟨rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp,
      by simp, by simp⟩, by simp⟩
  | succ q ih =>
    obtain ⟨hl, hm⟩ := layerBuildStep_iter_qr_step ctx hlenL helemL q ih (2 * ctx.w) le_rfl
    have hstep := layerBuildStep_step_inv ctx hlenL helemL
      ((fun M => M.flatMap layerBuildStep)^[q * (2 * ctx.w + 1) + 2 * ctx.w]
        [⟨ctx, 0, 0, 0, 0, [], []⟩])
      (if 2 * ctx.w = 0 then q else q + 1)
      (if 2 * ctx.w = 0 then 0 else 2 * ctx.w + 1 - 2 * ctx.w)
      (by split_ifs <;> omega) (fun st hst => (hm st hst).1)
    rw [show (q + 1) * (2 * ctx.w + 1) = (q * (2 * ctx.w + 1) + 2 * ctx.w) + 1 by ring,
      Function.iterate_succ_apply']
    refine ⟨hstep.1.trans ?_, fun st hst => ?_⟩
    · by_cases hw : ctx.w = 0
      · simp only [hw, Nat.mul_zero, ↓reduceIte, pow_zero, Nat.mul_one, Nat.zero_add] at hl ⊢
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ hl
      · have h2w : 2 * ctx.w ≠ 0 := by omega
        have hsub : 2 * ctx.w + 1 - 2 * ctx.w = 1 := by omega
        simp only [h2w, hsub, ↓reduceIte, one_ne_zero] at hl ⊢
        calc _ ≤ (((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ q *
                ((ctx.m + 1) * (2 * ctx.w + 1)) * (ctx.m + 1) ^ (2 * ctx.w - 1)) *
                (ctx.m + 1) := Nat.mul_le_mul_right _ hl
          _ = _ := by
              rw [pow_succ, Nat.mul_assoc, Nat.mul_assoc, ← pow_succ,
                Nat.sub_add_cancel (by omega)]
    · obtain ⟨prev, hprev, hst_mem⟩ := List.mem_flatMap.mp hst
      have hmon := layerBuildStep_mon_step hst_mem
      have hst' := hstep.2 st hst
      have hpm := (hm prev hprev).2
      have hpu := (hm prev hprev).1.2.2.1
      by_cases hw : ctx.w = 0
      · simp only [hw, Nat.mul_zero, ↓reduceIte] at hst' hpm hpu ⊢
        rw [hpu] at hmon
        simp only [↓reduceIte, Nat.add_zero] at hmon hpm
        exact ⟨hst', by omega⟩
      · have h2w : 2 * ctx.w ≠ 0 := by omega
        have hsub : 2 * ctx.w + 1 - 2 * ctx.w = 1 := by omega
        simp only [h2w, hsub, ↓reduceIte, one_ne_zero, Nat.sub_self] at hst' hpm hpu ⊢
        rw [hpu] at hmon
        simp only [one_ne_zero, ↓reduceIte] at hmon
        exact ⟨hst', by omega⟩

/-- Exact length and field-size invariants for `k` iterations of `layerBuildStep`. -/
theorem layerBuildStep_iter_bounds (ctx : LayerBuildCtx)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m) (k : ℕ) :
    let L := (fun M => M.flatMap layerBuildStep)^[k] [⟨ctx, 0, 0, 0, 0, [], []⟩]
    let j := (k + 2 * ctx.w) / (2 * ctx.w + 1)
    L.length ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^ j ∧
      ∀ st ∈ L, st.ctx = ctx ∧ st.layerIdx = j ∧ st.substep ≤ 2 * ctx.w ∧
        st.rem ≤ 2 * ctx.w ∧ st.s ≤ ctx.m ∧ st.tail.length ≤ ctx.m ∧
        (∀ i ∈ st.tail, i < ctx.m) ∧ st.mon.length ≤ j * (2 * ctx.w) ∧
        (∀ i ∈ st.mon, i < ctx.m) := by
  intro L j
  have hdiv : k = (k / (2 * ctx.w + 1)) * (2 * ctx.w + 1) + k % (2 * ctx.w + 1) :=
    (Nat.div_add_mod' k (2 * ctx.w + 1)).symm
  have hmod_lt : k % (2 * ctx.w + 1) < 2 * ctx.w + 1 := Nat.mod_lt k (by omega)
  obtain ⟨hl, hm⟩ := layerBuildStep_iter_qr_step ctx hlenL helemL (k / (2 * ctx.w + 1))
    (layerBuildStep_iter_base ctx hlenL helemL _) (k % (2 * ctx.w + 1)) (by omega)
  rw [← hdiv] at hl hm
  have hj_eq : j = if k % (2 * ctx.w + 1) = 0 then k / (2 * ctx.w + 1)
      else k / (2 * ctx.w + 1) + 1 := by
    dsimp only [j]
    split_ifs with h0
    · conv_lhs => rw [show k = (k / (2 * ctx.w + 1)) * (2 * ctx.w + 1) by omega]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
        Nat.zero_add]
    · have h1 : k + 2 * ctx.w = (k / (2 * ctx.w + 1) + 1) * (2 * ctx.w + 1) +
          (k % (2 * ctx.w + 1) - 1) := by
        have hsub : k % (2 * ctx.w + 1) = (k % (2 * ctx.w + 1) - 1) + 1 := by omega
        conv_lhs => rw [hdiv, hsub]
        ring
      rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
        Nat.zero_add]
  refine ⟨?_, fun st hst => ?_⟩
  · rw [hj_eq]
    split_ifs with h0
    · simpa only [h0, ↓reduceIte] using hl
    · simp only [h0, ↓reduceIte] at hl
      refine hl.trans ?_
      rw [pow_succ]
      have hpow := Nat.pow_le_pow_right (Nat.succ_pos ctx.m)
        (show k % (2 * ctx.w + 1) - 1 ≤ 2 * ctx.w by omega)
      calc _ ≤ ((ctx.m + 1) * (2 * ctx.w + 1) * (ctx.m + 1) ^ (2 * ctx.w)) ^
              (k / (2 * ctx.w + 1)) * ((ctx.m + 1) * (2 * ctx.w + 1)) *
              (ctx.m + 1) ^ (2 * ctx.w) := Nat.mul_le_mul_left _ hpow
        _ = _ := by ring
  · obtain ⟨⟨hc, hi, hu, hrm, hs, htl, hte, _, hme⟩, hml⟩ := hm st hst
    refine ⟨hc, by rw [hi, hj_eq], by rw [hu]; split_ifs <;> omega, hrm, hs, htl, hte, ?_, hme⟩
    rw [hj_eq]
    split_ifs at hml ⊢ <;> omega

/-- Polynomial-time computability of one `layerBuildStep`. -/
@[fun_prop]
theorem computableInPolyTime_layerBuildStep :
    ComputableInPolyTime layerBuildStep encLayerBuildState (encList encLayerBuildState) := by
  let encP := encProd encLayerBuildState encNat
  have hrangeM : ComputableInPolyTime (fun st : LayerBuildState => List.range (st.ctx.m + 1))
      encLayerBuildState (encList encNat) :=
    ComputableInPolyTime.range_binary' (by polytime)
  have h2w : ComputableInPolyTime (fun p : LayerBuildState × ℕ => 2 * p.1.ctx.w) encP encNat :=
    unary_to_binary.comp (by polytime)
  have hadv : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ => p.1.ctx.adviceRev.getD p.1.layerIdx 0) encP encIntBin := by
    simpa only [List.getD_eq_getElem?_getD] using
      optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin) (by polytime) (by polytime))
        (const (encOut := encIntBin) (0 : ℤ))
  have hcenter : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ => 2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0)
      encP encIntBin := by
    have _ := hadv
    polytime
  have hcoeffs : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        windowCoeffs p.1.ctx.w (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2)
      encP encBits :=
    computableInPolyTime_windowCoeffs.comp
      (((by polytime : ComputableInPolyTime (fun p : LayerBuildState × ℕ => p.1.ctx.w)
        encP encUnary).prod hcenter).prod (ComputableInPolyTime.snd _ _))
  have hrangeC : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        List.range (windowCoeffs p.1.ctx.w
          (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2).length)
      encP (encList encNat) :=
    (ComputableInPolyTime.range_binary'
      (by polytime : ComputableInPolyTime (fun p : LayerBuildState × ℕ => 2 * p.1.ctx.w + 1)
        encP encUnary)).of_enc_eq fun _ => congrArg (encList encNat) (by simp [length_windowCoeffs])
  have hfilt : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        let cs := windowCoeffs p.1.ctx.w
          (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2
        (List.range cs.length).filter fun d => cs.getD d false)
      encP (encList encNat) :=
    ComputableInPolyTime.filterWithInput hrangeC
      (by have _ := hcoeffs.comp (ComputableInPolyTime.fst encP encNat); polytime)
  have hinner : ComputableInPolyTime
      (fun p : LayerBuildState × ℕ =>
        let cs := windowCoeffs p.1.ctx.w
          (2 * (p.1.s : ℤ) + p.1.ctx.adviceRev.getD p.1.layerIdx 0) p.2
        ((List.range cs.length).filter fun d => cs.getD d false).map fun d =>
          (⟨p.1.ctx, p.1.layerIdx + 1, 2 * p.1.ctx.w, d, p.2,
            p.1.ctx.layersRev.getD p.1.layerIdx [], p.1.mon⟩ : LayerBuildState))
      encP (encList encLayerBuildState) :=
    ComputableInPolyTime.mapWithInput hfilt
      (by have _ := h2w.comp (ComputableInPolyTime.fst encP encNat); polytime)
  have hbranch := ComputableInPolyTime.flatMapWithInput
    (f := fun (st : LayerBuildState) (s : ℕ) =>
      let cs := windowCoeffs st.ctx.w (2 * (st.s : ℤ) + st.ctx.adviceRev.getD st.layerIdx 0) s
      ((List.range cs.length).filter fun d => cs.getD d false).map fun d =>
        (⟨st.ctx, st.layerIdx + 1, 2 * st.ctx.w, d, s,
          st.ctx.layersRev.getD st.layerIdx [], st.mon⟩ : LayerBuildState))
    hrangeM hinner
  have hpick : ComputableInPolyTime
      (fun st : LayerBuildState =>
        if decide (st.rem = 0) then
          [(⟨st.ctx, st.layerIdx, st.substep - 1, 0, st.s, [], st.mon⟩ : LayerBuildState)]
        else
          (List.range st.tail.length).map fun idx =>
            ⟨st.ctx, st.layerIdx, st.substep - 1, st.rem - 1, st.s,
              st.tail.drop (idx + 1), st.tail.getD idx 0 :: st.mon⟩)
      encLayerBuildState (encList encLayerBuildState) := by polytime
  exact (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun st : LayerBuildState => decide (st.substep = 0))
        encLayerBuildState encBool)
      hbranch hpick).of_enc_eq fun st =>
    congrArg (encList encLayerBuildState) <| by
      cases hu : st.substep with
      | zero => simp [layerBuildStep, hu]
      | succ u => cases hr : st.rem <;> simp [layerBuildStep, hu, hr]

/-- Uniform encoded-length bound for every `LayerBuildState` reachable within the schedule. -/
theorem encLayerBuildState_iter_length_le (ctx : LayerBuildCtx) (W cCtx cCnt : ℕ)
    (hlenL : ∀ L ∈ ctx.layersRev, L.length ≤ ctx.m)
    (helemL : ∀ L ∈ ctx.layersRev, ∀ i ∈ L, i < ctx.m)
    (hcCtx : (encLayerBuildCtx ctx).length ≤ cCtx * (W + 1))
    (hcCnt : ctx.layersRev.length * (2 * ctx.w + 1) ≤ cCnt * (W + 1))
    (k : ℕ) (hk : k ≤ ctx.layersRev.length * (2 * ctx.w + 1))
    (st : LayerBuildState)
    (hst : st ∈ (fun M => M.flatMap layerBuildStep)^[k] [⟨ctx, 0, 0, 0, 0, [], []⟩]) :
    (encLayerBuildState st).length ≤ 512 * (cCtx + cCnt + 1) ^ 2 * (W + 1) ^ 2 := by
  obtain ⟨hc, hi, hu, hr, hs, htl, hte, hml, hme⟩ :=
    (layerBuildStep_iter_bounds ctx hlenL helemL k).2 st hst
  have hm_le : ctx.m ≤ (encLayerBuildCtx ctx).length := by
    simpa [encUnary_apply] using encLayerBuildCtx_m_length_le ctx
  have hw_le : ctx.w ≤ (encLayerBuildCtx ctx).length := by
    simpa [encUnary_apply] using encLayerBuildCtx_w_length_le ctx
  have hL_le : ctx.layersRev.length ≤ (encLayerBuildCtx ctx).length :=
    (length_le_length_encList (encList encNat) ctx.layersRev).trans
      (encLayerBuildCtx_layersRev_length_le ctx)
  have hj_le : (k + 2 * ctx.w) / (2 * ctx.w + 1) ≤ ctx.layersRev.length :=
    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
  have hmon_le : st.mon.length ≤ ctx.layersRev.length * (2 * ctx.w + 1) :=
    hml.trans (Nat.mul_le_mul hj_le (by omega))
  have htail_enc : (encList encNat st.tail).length ≤ ctx.m * (2 * ctx.m + 1) :=
    length_encList_le_mul encNat htl fun i hi' =>
      (length_encNat_le_self i).trans (hte i hi').le
  have hmon_enc : (encList encNat st.mon).length ≤
      (ctx.layersRev.length * (2 * ctx.w + 1)) * (2 * ctx.m + 1) :=
    length_encList_le_mul encNat hmon_le fun i hi' =>
      (length_encNat_le_self i).trans (hme i hi').le
  have h1 : (encNat st.layerIdx).length ≤ ctx.layersRev.length :=
    (length_encNat_le_self _).trans (hi.le.trans hj_le)
  have h2 : (encNat st.substep).length ≤ 2 * ctx.w := (length_encNat_le_self _).trans hu
  have h3 : (encNat st.rem).length ≤ 2 * ctx.w := (length_encNat_le_self _).trans hr
  have h4 : (encNat st.s).length ≤ ctx.m := (length_encNat_le_self _).trans hs
  have hst_len : (encLayerBuildState st).length ≤
      64 * (encLayerBuildCtx st.ctx).length + 64 * (encNat st.layerIdx).length +
      64 * (encNat st.substep).length + 64 * (encNat st.rem).length +
      64 * (encNat st.s).length + 64 * (encList encNat st.tail).length +
      64 * (encList encNat st.mon).length + 64 := by
    enc_len [encLayerBuildState_apply]
  rw [hc] at hst_len
  set C := (cCtx + cCnt + 1) * (W + 1)
  have hC1 : (encLayerBuildCtx ctx).length ≤ C := hcCtx.trans (Nat.mul_le_mul_right _ (by omega))
  have hC2 : ctx.layersRev.length * (2 * ctx.w + 1) ≤ C :=
    hcCnt.trans (Nat.mul_le_mul_right _ (by omega))
  have hC_pos : 1 ≤ C := Nat.mul_pos (by omega) (Nat.succ_pos W)
  have hsq : C * C = (cCtx + cCnt + 1) ^ 2 * (W + 1) ^ 2 := by dsimp only [C]; ring
  nlinarith

end Cslib.Circuits.Boolean.ChenTalWang
