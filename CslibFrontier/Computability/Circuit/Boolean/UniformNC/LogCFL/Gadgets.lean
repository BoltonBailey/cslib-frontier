/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation

import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Leaf truth-table gadgets and flat radix indexing for `LogCFL` balanced contraction

Shared low-level building blocks for
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL.Contraction`:

* Flat radix-`S` 4-tuple indexing (`quadIdx`, `quadU`, `quadV`, `quadX`, `quadY`) with
  round-trip and range-bound lemmas.
* Tag/arity `Unbounded.signature` gate constructors (`opOfTag`, `opNumOfTag`, `mkGate`) with
  code-level depth and evaluation lemmas (`wireDepthsCode_mkGate_le`, `evalCode_mkAnd2_iff`,
  `evalCode_mkOr_iff`).
* Semi-unbounded NNF 1-bit (`oneBitTagArity`, depth `≤ 1`) and 2-bit (`twoBitTagArity`,
  `twoBitWireAt`, 6 gates, depth `≤ 3`) truth-table gadgets.

## Main definitions

* `Cslib.Circuits.Boolean.BalancedContraction.quadIdx`,
  `Cslib.Circuits.Boolean.BalancedContraction.quadU`,
  `Cslib.Circuits.Boolean.BalancedContraction.quadV`,
  `Cslib.Circuits.Boolean.BalancedContraction.quadX`,
  `Cslib.Circuits.Boolean.BalancedContraction.quadY`
* `Cslib.Circuits.Boolean.BalancedContraction.opOfTag`,
  `Cslib.Circuits.Boolean.BalancedContraction.opNumOfTag`,
  `Cslib.Circuits.Boolean.BalancedContraction.mkGate`,
  `Cslib.Circuits.Boolean.BalancedContraction.isSemiUnbNNFTag`
* `Cslib.Circuits.Boolean.BalancedContraction.oneBitTagArity`,
  `Cslib.Circuits.Boolean.BalancedContraction.twoBitTagArity`,
  `Cslib.Circuits.Boolean.BalancedContraction.twoBitWireAt`

## Main results

* `Cslib.Circuits.Boolean.BalancedContraction.wireDepthsCode_mkGate_le`,
  `Cslib.Circuits.Boolean.BalancedContraction.evalCode_mkAnd2_iff`,
  `Cslib.Circuits.Boolean.BalancedContraction.evalCode_mkOr_iff`
* `Cslib.Circuits.Boolean.BalancedContraction.depth_oneBit_le`,
  `Cslib.Circuits.Boolean.BalancedContraction.eval_oneBit`,
  `Cslib.Circuits.Boolean.BalancedContraction.depth_twoBit_le`,
  `Cslib.Circuits.Boolean.BalancedContraction.eval_twoBit`
-/

public section

namespace Cslib.Circuits.Boolean.BalancedContraction

open Cslib.Circuits

/-! ### Flat radix-`S` indexing of quadruples `(u, v, x, y)` -/

/-- Flat index `((u * S + v) * S + x) * S + y` of a quadruple `(u, v, x, y) ∈ (Fin S)⁴`. -/
@[expose] def quadIdx (S u v x y : ℕ) : ℕ := ((u * S + v) * S + x) * S + y

/-- Fourth coordinate `y = q % S` of a flat quadruple index `q`. -/
@[expose] def quadY (S q : ℕ) : ℕ := q % S

/-- Third coordinate `x = (q / S) % S` of a flat quadruple index `q`. -/
@[expose] def quadX (S q : ℕ) : ℕ := (q / S) % S

/-- Second coordinate `v = ((q / S) / S) % S` of a flat quadruple index `q`. -/
@[expose] def quadV (S q : ℕ) : ℕ := ((q / S) / S) % S

/-- First coordinate `u = ((q / S) / S) / S` of a flat quadruple index `q`. -/
@[expose] def quadU (S q : ℕ) : ℕ := ((q / S) / S) / S

/-- `quadIdx` maps `(Fin S)⁴` into `[0, S⁴)`. -/
theorem quadIdx_lt {S u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    quadIdx S u v x y < (S * S) * (S * S) := by
  have h1 : u * S + v < S * S := by nlinarith
  have h2 : (u * S + v) * S + x < (S * S) * S := by nlinarith
  dsimp only [quadIdx]
  nlinarith

/-- `quadY S q` is strictly less than `S` for `0 < S`. -/
theorem quadY_lt {S q : ℕ} (hS : 0 < S) : quadY S q < S := Nat.mod_lt q hS

/-- `quadX S q` is strictly less than `S` for `0 < S`. -/
theorem quadX_lt {S q : ℕ} (hS : 0 < S) : quadX S q < S := Nat.mod_lt (q / S) hS

/-- `quadV S q` is strictly less than `S` for `0 < S`. -/
theorem quadV_lt {S q : ℕ} (hS : 0 < S) : quadV S q < S := Nat.mod_lt ((q / S) / S) hS

/-- `quadU S q` is strictly less than `S` whenever `q < (S * S) * (S * S)`. -/
theorem quadU_lt {S q : ℕ} (hq : q < (S * S) * (S * S)) : quadU S q < S := by
  have h1 : q / S < (S * S) * S :=
    Nat.div_lt_of_lt_mul
      (by rwa [show S * ((S * S) * S) = (S * S) * (S * S) by rw [Nat.mul_comm S, Nat.mul_assoc]])
  exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using h1))

/-- `quadY` recovers `y` from `quadIdx S u v x y` when `y < S`. -/
theorem quadY_quadIdx {S u v x y : ℕ} (hy : y < S) : quadY S (quadIdx S u v x y) = y :=
  Nat.mul_add_mod_of_lt hy

/-- `quadX` recovers `x` from `quadIdx S u v x y` when `x, y < S`. -/
theorem quadX_quadIdx {S u v x y : ℕ} (hx : x < S) (hy : y < S) :
    quadX S (quadIdx S u v x y) = x := by
  dsimp only [quadX, quadIdx]
  rw [Nat.mul_add_div_of_lt _ hy, Nat.mul_add_mod_of_lt hx]

/-- `quadV` recovers `v` from `quadIdx S u v x y` when `v, x, y < S`. -/
theorem quadV_quadIdx {S u v x y : ℕ} (hv : v < S) (hx : x < S) (hy : y < S) :
    quadV S (quadIdx S u v x y) = v := by
  dsimp only [quadV, quadIdx]
  rw [Nat.mul_add_div_of_lt _ hy, Nat.mul_add_div_of_lt _ hx, Nat.mul_add_mod_of_lt hv]

/-- `quadU` recovers `u` from `quadIdx S u v x y` when `v, x, y < S`. -/
theorem quadU_quadIdx {S u v x y : ℕ} (hv : v < S) (hx : x < S) (hy : y < S) :
    quadU S (quadIdx S u v x y) = u := by
  dsimp only [quadU, quadIdx]
  rw [Nat.mul_add_div_of_lt _ hy, Nat.mul_add_div_of_lt _ hx, Nat.mul_add_div_of_lt _ hv]

/-! ### Tag/arity gate representation and `evalCode` / depth lemmas -/

/-- Decode `(tag, arity)` into an `Unbounded.Op`: `0 ↦ .not`, `1 ↦ .and ar`, `_ ↦ .or ar`. -/
@[expose] def opOfTag (tag ar : ℕ) : Unbounded.Op :=
  if tag = 0 then .not else if tag = 1 then .and ar else .or ar

/-- Unary operation code `Op.toNat` corresponding to `(tag, ar)`. -/
@[expose] def opNumOfTag (tag ar : ℕ) : ℕ :=
  if tag = 0 then 0 else if tag = 1 then 2 * ar + 1 else 2 * ar + 2

/-- Build an encoded `Unbounded.signature` gate `(opOfTag tag ar, (List.range ar).map w)`. -/
@[expose] def mkGate (tag ar : ℕ) (w : ℕ → ℕ) : Unbounded.Op × List ℕ :=
  (opOfTag tag ar, (List.range ar).map w)

/-- Semi-unbounded NNF predicate on `(tag, ar, w)`: `.and` has arity `≤ 2`, and `.not` has arity
`1` reading an input wire `< n`. -/
@[expose] def isSemiUnbNNFTag (n tag ar : ℕ) (w : ℕ → ℕ) : Prop :=
  (tag = 1 → ar ≤ 2) ∧ (tag = 0 → ar = 1 ∧ w 0 < n)

private theorem opOfTag_zero (ar : ℕ) : opOfTag 0 ar = .not := rfl

private theorem opOfTag_one (ar : ℕ) : opOfTag 1 ar = .and ar := rfl

private theorem opOfTag_two (ar : ℕ) : opOfTag 2 ar = .or ar := rfl

/-- `Op.toNat` of `opOfTag tag ar` equals `opNumOfTag tag ar`. -/
theorem toNat_opOfTag (tag ar : ℕ) : (opOfTag tag ar).toNat = opNumOfTag tag ar := by
  dsimp only [opOfTag, opNumOfTag]
  split_ifs <;> rfl

/-- The arity of `opOfTag tag ar` is `ar` whenever `tag = 0 → ar = 1`. -/
theorem arity_opOfTag {tag ar : ℕ} (h : tag = 0 → ar = 1) : (opOfTag tag ar).arity = ar := by
  dsimp only [opOfTag]
  split_ifs with h0
  · exact (h h0).symm
  · rfl
  · rfl

/-- Well-formedness of `mkGate tag ar w` relative to wire bound `k`. -/
theorem mkGate_wf {tag ar k : ℕ} {w : ℕ → ℕ} (h0 : tag = 0 → ar = 1)
    (hw : ∀ j < ar, w j < k) :
    (mkGate tag ar w).2.length = Unbounded.signature.Arity (mkGate tag ar w).1 ∧
      ∀ u ∈ (mkGate tag ar w).2, u < k := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [mkGate, List.length_map, List.length_range]
    exact (arity_opOfTag h0).symm
  · simp only [mkGate, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨j, hj, rfl⟩
    exact hw j hj

private theorem wireDepthsCode_input {n w : ℕ} {gs : List (Unbounded.Op × List ℕ)} (hw : w < n) :
    (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0) gs).getD
      w 0 = 0 := by
  rw [getD_evalCode_of_lt _ _ _ _ (by simpa only [List.length_replicate] using hw)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hw, ↓reduceIte, Option.getD_some]

/-- One-step depth bound for a `mkGate` entry in a well-formed `Unbounded.signature` gate list. -/
theorem wireDepthsCode_mkGate_le {n idx tag ar D : ℕ} {w : ℕ → ℕ}
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? = some (mkGate tag ar w))
    (hw : ∀ j < ar,
      (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0) gs).getD
        (w j) 0 ≤ D) :
    (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0) gs).getD
      (n + idx) 0 ≤ D + 1 := by
  obtain ⟨hidx, hgs⟩ := List.getElem?_eq_some_iff.mp hget
  have har : (opOfTag tag ar).arity = ar := by
    have hlen := (hwf.getElem idx hidx).1
    simpa only [hgs, mkGate, List.length_map, List.length_range] using hlen.symm
  have hg := getD_evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
    (List.replicate n 0) (by simpa only [List.length_replicate] using hwf) hget
  rw [List.length_replicate] at hg
  rw [hg]
  simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Nat.zero_max, Pi.one_apply]
  refine Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 1
  have ha : a.val < ar := by simpa only [mkGate, har] using a.isLt
  simp only [mkGate, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.elim_some]
  exact hw a.val ha

private theorem getD_evalCode_mkGate {n idx tag ar : ℕ} {w : ℕ → ℕ} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? = some (mkGate tag ar w)) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false =
      Unbounded.interpretation (opOfTag tag ar) fun a =>
        ((List.range ar).map w)[a.val]?.elim false
          ((evalCode Unbounded.interpretation false (List.ofFn x) gs).getD · false) := by
  have hg := getD_evalCode Unbounded.interpretation false (List.ofFn x)
    (by simpa only [List.length_ofFn] using hwf) hget
  rwa [List.length_ofFn] at hg

/-- Semantics of a binary `AND` gate `mkGate 1 2 w` under `evalCode`. -/
theorem evalCode_mkAnd2_iff {n idx : ℕ} {w : ℕ → ℕ} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? = some (mkGate 1 2 w)) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false = true ↔
      (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (w 0) false = true ∧
      (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (w 1) false = true := by
  rw [getD_evalCode_mkGate x hwf hget, opOfTag_one, Unbounded.interpretation_and,
    decide_eq_true_eq, Fin.forall_fin_two]
  rfl

/-- Semantics of an `m`-ary `OR` gate `mkGate 2 m w` under `evalCode`. -/
theorem evalCode_mkOr_iff {n idx m : ℕ} {w : ℕ → ℕ} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? = some (mkGate 2 m w)) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false = true ↔
      ∃ j < m,
        (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (w j) false = true := by
  rw [getD_evalCode_mkGate x hwf hget, opOfTag_two, Unbounded.interpretation_or,
    decide_eq_true_eq]
  refine ⟨fun ⟨a, ha⟩ => ⟨a.val, a.isLt, ?_⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩⟩
  · simpa only [List.getElem?_map, List.getElem?_range a.isLt, Option.map_some,
      Option.elim_some] using ha
  · simpa only [List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.elim_some] using h

private theorem evalCode_mkOr2_iff {n idx : ℕ} {w : ℕ → ℕ} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? = some (mkGate 2 2 w)) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false = true ↔
      (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (w 0) false = true ∨
      (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (w 1) false = true := by
  rw [getD_evalCode_mkGate x hwf hget, opOfTag_two, Unbounded.interpretation_or,
    decide_eq_true_eq, Fin.exists_fin_two]
  rfl

private theorem evalCode_mkNot {n idx : ℕ} {w : ℕ → ℕ} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? = some (mkGate 0 1 w)) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false =
      !((evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (w 0) false) := by
  rw [getD_evalCode_mkGate x hwf hget, opOfTag_zero]
  rfl

private theorem evalCode_mkAnd0 {n idx : ℕ} {w : ℕ → ℕ} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? = some (mkGate 1 0 w)) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false = true := by
  rw [getD_evalCode_mkGate x hwf hget, opOfTag_one, Unbounded.interpretation_and,
    decide_eq_true_eq]
  exact fun a => a.elim0

private theorem evalCode_input_getD {n q : ℕ} (x : BitString n)
    (gs : List (Unbounded.Op × List ℕ)) (hq : q < n) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD q false =
      (List.ofFn x).getD q false :=
  getD_evalCode_of_lt Unbounded.interpretation false (List.ofFn x) gs
    (by simpa only [List.length_ofFn])

private theorem list_ofFn_getD_ge {n q : ℕ} (x : BitString n) (hq : ¬ q < n) :
    (List.ofFn x).getD q false = false :=
  List.getD_eq_default _ _ (Nat.le_of_not_lt (by rwa [List.length_ofFn]))

/-! ### 1-bit and 2-bit semi-unbounded NNF truth-table gadgets -/

/-- `(tag, arity)` for a single depth-1 semi-unbounded NNF gate computing
`if x.getD q false then f1 else f0` on `n` inputs (reading wire `q` on every input slot). -/
@[expose] def oneBitTagArity (n q : ℕ) (f0 f1 : Bool) : ℕ × ℕ :=
  if f0 then (if f1 then (1, 0) else if q < n then (0, 1) else (1, 0))
  else if f1 then (if q < n then (2, 1) else (2, 0)) else (2, 0)

/-- The 1-bit gadget satisfies the semi-unbounded NNF tag/arity invariant. -/
theorem oneBitTagArity_nnf (n q : ℕ) (f0 f1 : Bool) :
    isSemiUnbNNFTag n (oneBitTagArity n q f0 f1).1 (oneBitTagArity n q f0 f1).2 (fun _ => q) := by
  unfold oneBitTagArity isSemiUnbNNFTag
  cases f0 <;> cases f1 <;> grind

/-- Every 1-bit gadget gate has arity at most `1`. -/
theorem oneBitTagArity_arity_le (n q : ℕ) (f0 f1 : Bool) :
    (oneBitTagArity n q f0 f1).2 ≤ 1 := by
  unfold oneBitTagArity
  cases f0 <;> cases f1 <;> grind

/-- Whenever a 1-bit gadget has an incoming wire, that wire is the input wire `q < n`. -/
theorem oneBit_wire_lt {n q j : ℕ} {f0 f1 : Bool} (hj : j < (oneBitTagArity n q f0 f1).2) :
    q < n := by
  unfold oneBitTagArity at hj
  cases f0 <;> cases f1 <;> grind

/-- A 1-bit gadget gate has wire depth at most `1`. -/
theorem depth_oneBit_le {n q idx : ℕ} {f0 f1 : Bool} {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? =
      some (mkGate (oneBitTagArity n q f0 f1).1 (oneBitTagArity n q f0 f1).2 fun _ => q)) :
    (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0) gs).getD
      (n + idx) 0 ≤ 1 :=
  wireDepthsCode_mkGate_le (D := 0) hwf hget
    fun _ hj => (wireDepthsCode_input (oneBit_wire_lt hj)).le

/-- Exact truth-table evaluation of a 1-bit gadget gate. -/
theorem eval_oneBit {n q idx : ℕ} {f0 f1 : Bool} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : gs[idx]? =
      some (mkGate (oneBitTagArity n q f0 f1).1 (oneBitTagArity n q f0 f1).2 fun _ => q)) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + idx) false =
      if (List.ofFn x).getD q false then f1 else f0 := by
  unfold oneBitTagArity at hget
  cases f0 <;> cases f1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hget
  · rw [Bool.eq_iff_iff, evalCode_mkOr_iff x hwf hget]
    cases (List.ofFn x).getD q false <;> simp
  · by_cases hq : q < n
    · simp only [hq, ↓reduceIte] at hget
      rw [Bool.eq_iff_iff, evalCode_mkOr_iff x hwf hget]
      simp only [evalCode_input_getD x gs hq, Nat.lt_one_iff, exists_eq_left]
      cases (List.ofFn x).getD q false <;> simp
    · simp only [hq, ↓reduceIte] at hget
      rw [Bool.eq_iff_iff, evalCode_mkOr_iff x hwf hget, list_ofFn_getD_ge x hq]
      simp
  · by_cases hq : q < n
    · simp only [hq, ↓reduceIte] at hget
      rw [evalCode_mkNot x hwf hget, evalCode_input_getD x gs hq]
      cases (List.ofFn x).getD q false <;> rfl
    · simp only [hq, ↓reduceIte] at hget
      rw [evalCode_mkAnd0 x hwf hget, list_ofFn_getD_ge x hq]
      rfl
  · rw [evalCode_mkAnd0 x hwf hget]
    cases (List.ofFn x).getD q false <;> rfl

/-- `(tag, arity)` for offset `off ∈ {0..5}` of the 6-gate, depth-3 semi-unbounded NNF gadget
computing the 2-bit truth table `(f00, f01, f10, f11)` on `(x[q1], x[q2])`. -/
@[expose] def twoBitTagArity (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) (off : ℕ) : ℕ × ℕ :=
  if off = 0 then oneBitTagArity n q2 f00 f01
  else if off = 1 then oneBitTagArity n q2 f10 f11
  else if off = 2 then if q1 < n then (0, 1) else (1, 0)
  else if off = 3 then (1, 2)
  else if off = 4 then if q1 < n then (1, 2) else (2, 0)
  else (2, 2)

/-- Wire index `wIdx` for offset `off ∈ {0..5}` of the 6-gate 2-bit gadget starting at `base`. -/
@[expose] def twoBitWireAt (n base q1 q2 off wIdx : ℕ) : ℕ :=
  if off = 0 then q2
  else if off = 1 then q2
  else if off = 2 then q1
  else if off = 3 then if wIdx = 0 then n + base + 2 else n + base
  else if off = 4 then if wIdx = 0 then q1 else n + base + 1
  else if wIdx = 0 then n + base + 3 else n + base + 4

private theorem twoBitTagArity_0 (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) :
    twoBitTagArity n q1 q2 f00 f01 f10 f11 0 = oneBitTagArity n q2 f00 f01 := rfl
private theorem twoBitTagArity_1 (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) :
    twoBitTagArity n q1 q2 f00 f01 f10 f11 1 = oneBitTagArity n q2 f10 f11 := rfl
private theorem twoBitTagArity_2 (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) :
    twoBitTagArity n q1 q2 f00 f01 f10 f11 2 = if q1 < n then (0, 1) else (1, 0) := rfl
private theorem twoBitTagArity_3 (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) :
    twoBitTagArity n q1 q2 f00 f01 f10 f11 3 = (1, 2) := rfl
private theorem twoBitTagArity_4 (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) :
    twoBitTagArity n q1 q2 f00 f01 f10 f11 4 = if q1 < n then (1, 2) else (2, 0) := rfl
private theorem twoBitTagArity_5 (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) :
    twoBitTagArity n q1 q2 f00 f01 f10 f11 5 = (2, 2) := rfl
private theorem twoBitWireAt_0 (n base q1 q2 : ℕ) :
    twoBitWireAt n base q1 q2 0 = fun _ => q2 := rfl
private theorem twoBitWireAt_1 (n base q1 q2 : ℕ) :
    twoBitWireAt n base q1 q2 1 = fun _ => q2 := rfl
private theorem twoBitWireAt_2 (n base q1 q2 wIdx : ℕ) :
    twoBitWireAt n base q1 q2 2 wIdx = q1 := rfl
private theorem twoBitWireAt_3 (n base q1 q2 wIdx : ℕ) :
    twoBitWireAt n base q1 q2 3 wIdx = if wIdx = 0 then n + base + 2 else n + base := rfl
private theorem twoBitWireAt_4 (n base q1 q2 wIdx : ℕ) :
    twoBitWireAt n base q1 q2 4 wIdx = if wIdx = 0 then q1 else n + base + 1 := rfl
private theorem twoBitWireAt_5 (n base q1 q2 wIdx : ℕ) :
    twoBitWireAt n base q1 q2 5 wIdx = if wIdx = 0 then n + base + 3 else n + base + 4 := rfl

/-- Every gate of the 2-bit gadget satisfies the semi-unbounded NNF invariant. -/
theorem twoBitTagArity_nnf (n base q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) (off : ℕ) :
    isSemiUnbNNFTag n (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).1
      (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).2 (twoBitWireAt n base q1 q2 off) := by
  match off with
  | 0 => simpa only [twoBitTagArity_0, twoBitWireAt_0] using oneBitTagArity_nnf n q2 f00 f01
  | 1 => simpa only [twoBitTagArity_1, twoBitWireAt_1] using oneBitTagArity_nnf n q2 f10 f11
  | 2 =>
    simp only [twoBitTagArity_2, twoBitWireAt_2, isSemiUnbNNFTag]
    split_ifs <;> grind
  | 3 =>
    simp only [twoBitTagArity_3, isSemiUnbNNFTag]
    grind
  | 4 =>
    simp only [twoBitTagArity_4, isSemiUnbNNFTag]
    split_ifs <;> grind
  | off + 5 =>
    unfold twoBitTagArity isSemiUnbNNFTag
    simp only [show off + 5 ≠ 0 by omega, show off + 5 ≠ 1 by omega, show off + 5 ≠ 2 by omega,
      show off + 5 ≠ 3 by omega, show off + 5 ≠ 4 by omega, ↓reduceIte]
    grind

/-- Every gate of the 2-bit gadget has arity at most `2`. -/
theorem twoBitTagArity_arity_le (n q1 q2 : ℕ) (f00 f01 f10 f11 : Bool) (off : ℕ) :
    (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).2 ≤ 2 := by
  unfold twoBitTagArity
  split_ifs <;> first | exact (oneBitTagArity_arity_le ..).trans (by decide) | decide

/-- Every incoming wire of gate `off` in the 2-bit gadget precedes wire `n + (base + off)`. -/
theorem twoBit_wire_lt {n base q1 q2 off wIdx : ℕ} {f00 f01 f10 f11 : Bool}
    (hw : wIdx < (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).2) :
    twoBitWireAt n base q1 q2 off wIdx < n + (base + off) := by
  match off with
  | 0 => exact (oneBit_wire_lt hw).trans_le (by omega)
  | 1 => exact (oneBit_wire_lt hw).trans_le (by omega)
  | 2 =>
    simp only [twoBitTagArity_2] at hw
    simp only [twoBitWireAt_2]
    split_ifs at hw <;> omega
  | 3 =>
    simp only [twoBitWireAt_3]
    split_ifs <;> omega
  | 4 =>
    simp only [twoBitTagArity_4] at hw
    simp only [twoBitWireAt_4]
    grind
  | off + 5 =>
    unfold twoBitWireAt
    simp only [show off + 5 ≠ 0 by omega, show off + 5 ≠ 1 by omega, show off + 5 ≠ 2 by omega,
      show off + 5 ≠ 3 by omega, show off + 5 ≠ 4 by omega, ↓reduceIte]
    split_ifs <;> omega

/-- The output wire `n + (base + 5)` of the 6-gate 2-bit gadget has depth at most `3`. -/
theorem depth_twoBit_le {n base q1 q2 : ℕ} {f00 f01 f10 f11 : Bool}
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : ∀ off < 6, gs[base + off]? =
      some (mkGate (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).1
        (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).2 (twoBitWireAt n base q1 q2 off))) :
    (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0) gs).getD
      (n + (base + 5)) 0 ≤ 3 := by
  set wd := evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0) gs
  have h0 : wd.getD (n + (base + 0)) 0 ≤ 1 := depth_oneBit_le hwf (hget 0 (by decide))
  have h1 : wd.getD (n + (base + 1)) 0 ≤ 1 := depth_oneBit_le hwf (hget 1 (by decide))
  have h2 : wd.getD (n + (base + 2)) 0 ≤ 1 :=
    wireDepthsCode_mkGate_le (D := 0) hwf (hget 2 (by decide)) fun j hj => by
      simp only [twoBitTagArity_2] at hj
      simp only [twoBitWireAt_2]
      split_ifs at hj with hq
      · exact (wireDepthsCode_input hq).le
      · omega
  have h3 : wd.getD (n + (base + 3)) 0 ≤ 2 :=
    wireDepthsCode_mkGate_le (D := 1) hwf (hget 3 (by decide)) fun j _ => by
      simp only [twoBitWireAt_3]
      split_ifs
      · simpa only [Nat.add_assoc] using h2
      · simpa only [Nat.add_assoc, Nat.add_zero] using h0
  have h4 : wd.getD (n + (base + 4)) 0 ≤ 2 :=
    wireDepthsCode_mkGate_le (D := 1) hwf (hget 4 (by decide)) fun j hj => by
      simp only [twoBitTagArity_4] at hj
      simp only [twoBitWireAt_4]
      split_ifs at hj with hq
      · split_ifs
        · exact (wireDepthsCode_input hq).le.trans (by decide)
        · simpa only [Nat.add_assoc] using h1
      · omega
  exact wireDepthsCode_mkGate_le (D := 2) hwf (hget 5 (by decide)) fun j _ => by
    simp only [twoBitWireAt_5]
    split_ifs
    · simpa only [Nat.add_assoc] using h3
    · simpa only [Nat.add_assoc] using h4

/-- Exact truth-table evaluation of the 6-gate 2-bit gadget at its output wire `n + (base + 5)`. -/
theorem eval_twoBit {n base q1 q2 : ℕ} {f00 f01 f10 f11 : Bool} (x : BitString n)
    {gs : List (Unbounded.Op × List ℕ)}
    (hwf : Program.IsCodeFrom Unbounded.signature n 0 gs)
    (hget : ∀ off < 6, gs[base + off]? =
      some (mkGate (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).1
        (twoBitTagArity n q1 q2 f00 f01 f10 f11 off).2 (twoBitWireAt n base q1 q2 off))) :
    (evalCode Unbounded.interpretation false (List.ofFn x) gs).getD (n + (base + 5)) false =
      if (List.ofFn x).getD q1 false then
        (if (List.ofFn x).getD q2 false then f11 else f10)
      else
        (if (List.ofFn x).getD q2 false then f01 else f00) := by
  set ev := evalCode Unbounded.interpretation false (List.ofFn x) gs
  have h0 : ev.getD (n + (base + 0)) false = if (List.ofFn x).getD q2 false then f01 else f00 :=
    eval_oneBit x hwf (hget 0 (by decide))
  have h1 : ev.getD (n + (base + 1)) false = if (List.ofFn x).getD q2 false then f11 else f10 :=
    eval_oneBit x hwf (hget 1 (by decide))
  have h2 : ev.getD (n + (base + 2)) false = !((List.ofFn x).getD q1 false) := by
    have h2g := hget 2 (by decide)
    simp only [twoBitTagArity_2] at h2g
    by_cases hq : q1 < n
    · simp only [hq, ↓reduceIte] at h2g
      rw [evalCode_mkNot x hwf h2g, twoBitWireAt_2, evalCode_input_getD x gs hq]
    · simp only [hq, ↓reduceIte] at h2g
      rw [evalCode_mkAnd0 x hwf h2g, list_ofFn_getD_ge x hq]
      rfl
  have h3 : ev.getD (n + (base + 3)) false = true ↔
      ev.getD (n + (base + 2)) false = true ∧ ev.getD (n + (base + 0)) false = true := by
    simpa only [twoBitWireAt_3, ↓reduceIte, Nat.one_ne_zero, Nat.add_assoc, Nat.add_zero] using
      evalCode_mkAnd2_iff x hwf (hget 3 (by decide))
  have h4 : ev.getD (n + (base + 4)) false = true ↔
      (List.ofFn x).getD q1 false = true ∧ ev.getD (n + (base + 1)) false = true := by
    have h4g := hget 4 (by decide)
    simp only [twoBitTagArity_4] at h4g
    by_cases hq : q1 < n
    · simp only [hq, ↓reduceIte] at h4g
      simpa only [twoBitWireAt_4, ↓reduceIte, Nat.one_ne_zero, Nat.add_assoc,
        evalCode_input_getD x gs hq] using evalCode_mkAnd2_iff x hwf h4g
    · simp only [hq, ↓reduceIte] at h4g
      rw [evalCode_mkOr_iff x hwf h4g, list_ofFn_getD_ge x hq]
      simp
  have h5g := hget 5 (by decide)
  rw [twoBitTagArity_5] at h5g
  rw [Bool.eq_iff_iff, evalCode_mkOr2_iff x hwf h5g]
  simp only [twoBitWireAt_5, ↓reduceIte, Nat.one_ne_zero, Nat.add_assoc]
  change ev.getD (n + (base + 3)) false = true ∨ ev.getD (n + (base + 4)) false = true ↔ _
  rw [h3, h4, h2, h0, h1]
  cases (List.ofFn x).getD q1 false <;> simp

end Cslib.Circuits.Boolean.BalancedContraction
