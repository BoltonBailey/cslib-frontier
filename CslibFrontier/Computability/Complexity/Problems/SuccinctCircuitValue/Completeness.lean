/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SuccinctCircuitValue
import CslibFrontier.Computability.Complexity.Classes.EXP.SuccinctTableau
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# `EXP`-completeness of the succinct circuit value problem

This module proves that `Cslib.Complexity.SuccinctCVP` is `EXP`-hard
(`Cslib.Complexity.SuccinctCVP.polyTimeHard_EXP`), and hence `EXP`-complete
(`Cslib.Complexity.SuccinctCVP.polyTimeComplete_EXP`), under polynomial-time many-one reductions.

Here `Cslib.Complexity.SuccinctCVPInstance` is the library's succinct circuit value formulation: a
unary gate-index bit-width `W` together with a single circuit `code` returning a 3-bit operation
tag and both `W`-bit predecessor indices in one query, with unrestricted fan-out, strict
topological gate order (`pred < i`), and fixed final output gate `2 ^ W - 1` (contrasting
Papadimitriou's neighbor-selector, bounded-successor-degree encoding in
[Papadimitriou94, §20.1, pp. 493–494] and Corollary 2 on p. 495).

Given any problem `A ∈ EXP enc`, `Cslib.Complexity.nonempty_expTableau_of_mem_EXP` supplies a
deterministic multi-tape machine `tm` deciding padded instances
`delimit (enc a) ++ 1 ^ (2 ^ f |enc a|)` of length `n a` within
`T a = CircuitValue.timeBound C d (n a)` steps. Its uniform tableau circuit
(`Cslib.Circuits.Boolean.Tableau.gateCode`) has `n a` input wires and `numGates k State (T a)`
internal De Morgan gates, and every gate index and predecessor wire fits in
`W a = (n a + numGates k State (T a)).size` bits. We show that the per-gate description function
mapping `(a, lowBits (W a) i)` to the `(3 + 2 * W a)`-bit encoding of gate `i` is computable in
polynomial time, and compile it uniformly via
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily_exact` into a succinct De Morgan
circuit.

As an immediate consequence of `P ⊊ EXP` (`Cslib.Complexity.P_ssubset_EXP`), `SuccinctCVP` does
not belong to `P` (`Cslib.Complexity.SuccinctCVP.notMem_P`). Background on succinct representations
of graphs and their complexity appears in [GalperinWigderson1983] and
[PapadimitriouYannakakis1986], and [BalcazarLozanoToran1992, §3] studies succinct encodings of
arbitrary words and a general conversion lemma.

## Main results

* `Cslib.Complexity.SuccinctCVP.polyTimeHard_EXP`: `SuccinctCVP` is `EXP`-hard under
  polynomial-time many-one reductions.
* `Cslib.Complexity.SuccinctCVP.polyTimeComplete_EXP`: `SuccinctCVP` is `EXP`-complete under
  polynomial-time many-one reductions.
* `Cslib.Complexity.SuccinctCVP.notMem_P`: `SuccinctCVP` is not in `P`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [J. L. Balcázar, A. Lozano, and J. Torán, *The Complexity of Algorithmic Problems on Succinct
  Instances*, Section 3][BalcazarLozanoToran1992]
* [H. Galperin, A. Wigderson, *Succinct Representations of Graphs*][GalperinWigderson1983]
* [C. H. Papadimitriou, *Computational Complexity*, Section 20.1, Corollary 2,
  pp. 493–495][Papadimitriou94]
* [C. H. Papadimitriou and M. Yannakakis, *A Note on Succinct Representations of
  Graphs*][PapadimitriouYannakakis1986]
-/

public section

namespace Cslib.Complexity.SuccinctCVP

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Polynomial-time evaluation of uniform tableau gate descriptions -/

section TableauPolyTime

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

private abbrev Nat3 : Type := ℕ × ℕ × ℕ

private abbrev encNat3 : Nat3 ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

private abbrev Nat4 : Type := (ℕ × ℕ) × (ℕ × ℕ)

private abbrev encNat4 : Nat4 ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd encNat encNat)

omit [Fintype State] [DecidableEq State] in
private theorem computableInPolyTime_guardTest (gd : Guard) :
    ComputableInPolyTime (fun p : Nat4 => gd.test p.1.1 p.1.2 p.2.2) encNat4 encBool := by
  cases gd <;> simp only [Guard.test, numCols] <;> polytime

omit [Fintype State] [DecidableEq State] in
private theorem computableInPolyTime_colSelApply (cs : ColSel) :
    ComputableInPolyTime (fun p : Nat4 => cs.apply p.1.2 p.2.2) encNat4 encNat := by
  cases cs <;> simp only [ColSel.apply] <;> polytime

omit [DecidableEq State] in
private theorem computableInPolyTime_layout {α : Type} {encIn : α ↪ List Bool}
    {T : α → ℕ} (hT : ComputableInPolyTime T encIn encNat) :
    ComputableInPolyTime (fun a => globStart k (T a)) encIn encNat ∧
    ComputableInPolyTime (fun a => gfStart k State (T a)) encIn encNat ∧
    ComputableInPolyTime (fun a => colStart k State (T a)) encIn encNat ∧
    ComputableInPolyTime (fun a => blockSize k State (T a)) encIn encNat := by
  have hgs : ComputableInPolyTime (fun a => globStart k (T a)) encIn encNat := by
    unfold globStart numCols; fun_prop
  have hgf : ComputableInPolyTime (fun a => gfStart k State (T a)) encIn encNat :=
    binary_add' hgs (const (globWidth k State))
  have hcs : ComputableInPolyTime (fun a => colStart k State (T a)) encIn encNat :=
    binary_add' hgf (const (gfWidth State))
  have hbs : ComputableInPolyTime (fun a => blockSize k State (T a)) encIn encNat := by
    unfold blockSize numCols; fun_prop
  exact ⟨hgs, hgf, hcs, hbs⟩

omit [DecidableEq State] in
private theorem computableInPolyTime_locOffset (l : Loc k State)
    {c : Nat4 → ℕ} (hc : ComputableInPolyTime c encNat4 encNat) :
    ComputableInPolyTime (fun p : Nat4 => l.offset p.1.2 (c p)) encNat4 encNat := by
  have hT : ComputableInPolyTime (fun p : Nat4 => p.1.2) encNat4 encNat := by polytime
  obtain ⟨hgs, hgf, hcs, _⟩ := computableInPolyTime_layout (k := k) (State := State) hT
  rcases l with l | l | ⟨f, b, j⟩ | ⟨f, b, j⟩ <;> simp only [Loc.offset] <;> polytime

omit [DecidableEq State] in
private theorem computableInPolyTime_outWire {α : Type} {encIn : α ↪ List Bool} {n T : α → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hT : ComputableInPolyTime T encIn encNat) :
    ComputableInPolyTime (fun a => outWire k State (n a) (T a)) encIn encNat := by
  have hbs := (computableInPolyTime_layout (k := k) (State := State) hT).2.2.2
  have hloc := (computableInPolyTime_locOffset (k := k) (State := State)
    (.gf (.out (.one true)) true 7) (c := fun _ => 0) (const 0)).comp'
    (by polytime : ComputableInPolyTime (fun a => ((n a, T a), (0, 0))) encIn encNat4)
  unfold outWire wire
  polytime

omit [DecidableEq State] in
private theorem computableInPolyTime_resolve_fixed (r : Ref k State) :
    ComputableInPolyTime (fun p : Nat4 => r.resolve p.1.1 p.1.2 p.2.1 p.2.2) encNat4 encNat := by
  rcases r with _ | _ | _ | ⟨prev, l, cs, gd⟩
  · polytime [Ref.resolve]
  · polytime [Ref.resolve]
  · polytime [Ref.resolve]
  · have hT : ComputableInPolyTime (fun p : Nat4 => p.1.2) encNat4 encNat := by polytime
    have hgd := computableInPolyTime_guardTest gd
    have hbs := (computableInPolyTime_layout (k := k) (State := State) hT).2.2.2
    have hloc := computableInPolyTime_locOffset l (computableInPolyTime_colSelApply cs)
    cases prev <;> simp only [Ref.resolve, wire] <;> polytime

private theorem computableInPolyTime_initBit_fixed (tm : MultiTapeTM k Bool State)
    (l : Loc k State) :
    ComputableInPolyTime (fun p : Nat4 => initBit tm p.1.2 p.2.2 l) encNat4 encBool := by
  rcases l with _ | _ | ⟨f, b, j⟩ | ⟨f, b, j⟩
  · polytime [initBit]
  · polytime [initBit]
  · cases b <;> simp only [initBit] <;> polytime
  · cases b
    · polytime [initBit]
    · cases f <;> simp only [initBit, colInit] <;> polytime

private noncomputable def gateTriple (tm : MultiTapeTM k Bool State) (n T g : ℕ) : ℕ × ℕ × ℕ :=
  let gc := gateCode tm n T g
  (gc.1.toNat, gc.2.getD 0 0, gc.2.getD 1 0)

private theorem computableInPolyTime_gateAt_fixed (tm : MultiTapeTM k Bool State)
    (l : Loc k State) :
    ComputableInPolyTime (fun p : Nat4 =>
      let g := gateAt tm p.1.1 p.1.2 p.2.1 p.2.2 l
      (g.1.toNat, g.2.getD 0 0, g.2.getD 1 0))
      encNat4 (encProd encUnary (encProd encNat encNat)) := by
  have h1 := (of_finite (encOut := encUnary) fun b : Bool => (Op.const b).toNat).comp
    (computableInPolyTime_initBit_fixed tm l)
  let op := (table tm l).1
  have hp1 := computableInPolyTime_resolve_fixed (table tm l).2.1
  have hp2 := computableInPolyTime_resolve_fixed (table tm l).2.2
  refine (by by_cases h2 : 2 ≤ op.toNat <;> by_cases h3 : 3 ≤ op.toNat <;>
      simp only [h2, h3, ↓reduceIte] <;> polytime : ComputableInPolyTime (fun p : Nat4 =>
      if p.2.1 = 0 then ((Op.const (initBit tm p.1.2 p.2.2 l)).toNat, (0, 0))
      else (op.toNat, ((if 2 ≤ op.toNat then (table tm l).2.1.resolve p.1.1 p.1.2 p.2.1 p.2.2
        else 0), (if 3 ≤ op.toNat then (table tm l).2.2.resolve p.1.1 p.1.2 p.2.1 p.2.2
        else 0)))) encNat4 (encProd encUnary (encProd encNat encNat))).of_enc_eq fun p =>
    congrArg _ (if ht0 : p.2.1 = 0 then by simp [gateAt, ht0]
      else by rcases hop : (table tm l).1 with (_ | _) | _ | _ | _ <;>
        simp [gateAt, ht0, op, hop, argsOf, Boolean.Op.toNat])

private theorem computableInPolyTime_finMod_binary {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) {B : ℕ} (hB : 0 < B) :
    ComputableInPolyTime (fun a => (⟨f a % B, Nat.mod_lt _ hB⟩ : Fin B))
      encIn (encFinEnum (Fin B)) := by
  have hu : ComputableInPolyTime (fun a => min B (f a % B)) encIn encUnary :=
    binary_min_unary' (by polytime : ComputableInPolyTime (fun _ : α => B) encIn encUnary)
      (binary_mod.comp (hf.prod (const B)))
  refine ((unary_finMod hB (encFinEnum (Fin B))).comp hu).of_enc_eq fun a => ?_
  have hlt : f a % B < B := Nat.mod_lt _ hB
  simp [Nat.min_eq_right hlt.le, Nat.mod_eq_of_lt hlt]

omit [DecidableEq State] in
private theorem computableInPolyTime_finLoc {B : ℕ} (hB : 0 < B) (f : ℕ × ℕ → ℕ)
    (hf : ComputableInPolyTime f (encProd encNat encNat) encNat) (g : Fin B → Loc k State) :
    ComputableInPolyTime (fun p => g ⟨f p % B, Nat.mod_lt _ hB⟩)
      (encProd encNat encNat) (encFinite (Loc k State)) :=
  (of_finite (encOut := encFinite (Loc k State)) g).comp (computableInPolyTime_finMod_binary hf hB)

omit [DecidableEq State] in
private theorem computableInPolyTime_finSubLoc {B : ℕ} (hB : 0 < B) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime (fun p : ℕ × ℕ => s p.1) (encProd encNat encNat) encNat)
    (g : Fin B → Loc k State) :
    ComputableInPolyTime (fun p : ℕ × ℕ => g ⟨(p.2 - s p.1) % B, Nat.mod_lt _ hB⟩)
      (encProd encNat encNat) (encFinite (Loc k State)) :=
  computableInPolyTime_finLoc (k := k) (State := State) hB _
    (binary_sub.comp ((snd encNat encNat).prod hs)) g

omit [DecidableEq State] in
private theorem computableInPolyTime_posOf_loc :
    ComputableInPolyTime (fun p : ℕ × ℕ => (posOf (k := k) (State := State) p.1 p.2).2)
      (encProd encNat encNat) (encFinite (Loc k State)) := by
  let eNN := encProd encNat encNat
  obtain ⟨hgs, hgf, hcs, _⟩ := computableInPolyTime_layout (k := k) (State := State)
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eNN encNat)
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) eNN encNat := by polytime
  have hl1 := computableInPolyTime_finLoc (k := k) (State := State) scanWidth_pos _ hs Loc.scanOfFin
  have hl2 := computableInPolyTime_finSubLoc (k := k) (State := State) globWidth_pos hgs
    Loc.globOfFin
  have hl3 := computableInPolyTime_finSubLoc (k := k) (State := State) gfWidth_pos hgf Loc.gfOfFin
  have hl4 := computableInPolyTime_finSubLoc (k := k) (State := State) colWidth_pos hcs Loc.colOfFin
  exact ((binary_lt' hs hgs).ite hl1
    ((binary_lt' hs hgf).ite hl2 ((binary_lt' hs hcs).ite hl3 hl4))).of_enc_eq fun p =>
    congrArg _ (by simpa only [decide_eq_true_eq] using posOf_snd p.1 p.2)

omit [DecidableEq State] in
private theorem computableInPolyTime_posOf_col :
    ComputableInPolyTime (fun p : ℕ × ℕ => (posOf (k := k) (State := State) p.1 p.2).1)
      (encProd encNat encNat) encNat := by
  let eNN := encProd encNat encNat
  obtain ⟨hgs, _, hcs, _⟩ := computableInPolyTime_layout (k := k) (State := State)
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eNN encNat)
  have hd1 := binary_div.comp ((by polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ => p.2) eNN encNat).prod (const (scanWidth k)))
  have hd2 := binary_div.comp ((by polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ => p.2 - colStart k State p.1) eNN encNat).prod (const (colWidth k)))
  exact (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ =>
      if p.2 < globStart k p.1 then p.2 / scanWidth k
      else if p.2 < colStart k State p.1 then 0
      else (p.2 - colStart k State p.1) / colWidth k) eNN encNat).of_enc_eq
    fun p => congrArg _ (posOf_fst p.1 p.2)

private theorem computableInPolyTime_gateTriple (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun p : Nat3 => gateTriple tm p.1 p.2.1 p.2.2)
      encNat3 (encProd encUnary (encProd encNat encNat)) := by
  have hB := (computableInPolyTime_layout (k := k) (State := State)
    (by polytime : ComputableInPolyTime (fun p : Nat3 => p.2.1) encNat3 encNat)).2.2.2
  have hdiff : ComputableInPolyTime (fun p : Nat3 => p.2.2 - 2) encNat3 encNat := by polytime
  have hq := binary_div.comp (hdiff.prod hB)
  have hr := binary_mod.comp (hdiff.prod hB)
  have hposIn : ComputableInPolyTime (fun p : Nat3 =>
      (p.2.1, (p.2.2 - 2) % blockSize k State p.2.1)) encNat3 (encProd encNat encNat) := by polytime
  have hcol := (computableInPolyTime_posOf_col (k := k) (State := State)).comp' hposIn
  have hloc := (computableInPolyTime_posOf_loc (k := k) (State := State)).comp' hposIn
  have hargs : ComputableInPolyTime (fun p : Nat3 => ((p.1, p.2.1),
      ((p.2.2 - 2) / blockSize k State p.2.1,
        (posOf (k := k) (State := State) p.2.1 ((p.2.2 - 2) % blockSize k State p.2.1)).1)))
      encNat3 encNat4 := by polytime
  have hmain := finite_cases (tagEncoding := encFinite (Loc k State)) hloc fun l =>
    (computableInPolyTime_gateAt_fixed tm l).comp' hargs
  have hs := (of_finite (encOut := encUnary) fun b : Bool => (Op.const b).toNat).comp'
    (by polytime : ComputableInPolyTime (fun p : Nat3 => decide (p.2.2 = 1)) encNat3 encBool)
  refine ((binary_lt' (by polytime : ComputableInPolyTime (fun p : Nat3 => p.2.2) encNat3 encNat)
    (const 2)).ite (hs.prod (const (0, 0))) hmain).of_enc_eq fun p => congrArg _ ?_
  by_cases hlt : p.2.2 < 2 <;> simp [gateTriple, gateCode, hlt]

end TableauPolyTime

/-! ### 2. Compiling `ExpTableau` into `SuccinctCVP` -/

section Reduction

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

private def padInput (et : ExpTableau enc A) (a : α) : List Bool :=
  delimit (enc a) ++ List.replicate (2 ^ et.f (enc a).length) true

private theorem length_padInput (et : ExpTableau enc A) (a : α) :
    (padInput et a).length = et.n a := by simp [padInput, et.n_eq]

private theorem mem_iff_outView_padInput (et : ExpTableau enc A) (a : α) :
    a ∈ A ↔ OutView.ofList (et.tm.runFrom (et.tm.initCfg (padInput et a)) (et.T a)).output =
      OutView.one true := by
  refine ⟨et.accepts a, fun h => (et.satisfiable_iff a).2 ?_⟩
  rw [Tableau.satisfiable_succinctCNF_iff et.tm (et.n_lt a) (et.length_delimit_le a)]
  exact ⟨padInput et a, length_padInput et a, List.prefix_append _ _, h⟩

private theorem mem_iff_tableauVal_outWire (et : ExpTableau enc A) (a : α) :
    a ∈ A ↔
      Tableau.val et.tm (et.T a) (padInput et a)
        (outWire et.k et.State (et.n a) (et.T a)) = true := by
  have hlen : (padInput et a).length = et.n a := length_padInput et a
  have hout := evalOutput_gates et.tm (hlen ▸ et.n_lt a)
  rw [mem_iff_outView_padInput et a]
  rw [← decide_eq_true_iff (p := OutView.ofList _ = OutView.one true), ← hout]
  simp [Tableau.val, evalOutput, hlen]

private def totalWires (et : ExpTableau enc A) (a : α) : ℕ :=
  et.n a + numGates et.k et.State (et.T a)

private def width (et : ExpTableau enc A) (a : α) : ℕ := (totalWires et a).size

private theorem totalWires_lt_two_pow_width (et : ExpTableau enc A) (a : α) :
    totalWires et a < 2 ^ width et a := Nat.lt_size_self _

private def packGate (W tag p₁ p₂ : ℕ) : List Bool :=
  BitString.lowBits 3 tag ++ BitString.lowBits W p₁ ++ BitString.lowBits W p₂

private theorem length_packGate (W tag p₁ p₂ : ℕ) :
    (packGate W tag p₁ p₂).length = 3 + 2 * W := by
  simp only [packGate, List.length_append, BitString.length_lowBits]; omega

private theorem ofBits_packGate_fields {W tag p₁ p₂ : ℕ}
    (htag : tag < 8) (hp₁ : p₁ < 2 ^ W) (hp₂ : p₂ < 2 ^ W) :
    ofBits ((packGate W tag p₁ p₂).take 3) = tag ∧
      ofBits (((packGate W tag p₁ p₂).drop 3).take W) = p₁ ∧
      ofBits (((packGate W tag p₁ p₂).drop (3 + W)).take W) = p₂ := by
  have h1 : (BitString.lowBits 3 tag).length = 3 := BitString.length_lowBits 3 tag
  have h2 : (BitString.lowBits W p₁).length = W := BitString.length_lowBits W p₁
  have h3 : (BitString.lowBits W p₂).length = W := BitString.length_lowBits W p₂
  refine ⟨?_, ?_, ?_⟩
  · rw [packGate, List.append_assoc, List.take_left' h1]; exact ofBits_lowBits htag
  · rw [packGate, List.append_assoc, List.drop_left' h1, List.take_left' h2]
    exact ofBits_lowBits hp₁
  · rw [packGate, List.drop_left' (by simp [h1, h2]), List.take_of_length_le h3.le]
    exact ofBits_lowBits hp₂

private noncomputable def gateSpec (et : ExpTableau enc A) (p : α × List Bool) : List Bool :=
  let a := p.1
  let W := width et a
  let idx := ofBits p.2
  if idx < et.n a then
    let d := delimit (enc a)
    let b := if idx < d.length then d.getD (min d.length idx) false else true
    packGate W (if b then 1 else 0) 0 0
  else if idx < totalWires et a then
    let t := gateTriple et.tm (et.n a) (et.T a) (idx - et.n a)
    packGate W t.1 t.2.1 t.2.2
  else if idx = 2 ^ W - 1 then
    let ow := outWire et.k et.State (et.n a) (et.T a)
    packGate W 3 ow ow
  else
    packGate W 0 0 0

private theorem length_gateSpec (et : ExpTableau enc A) (a : α) (u : List Bool) :
    (gateSpec et (a, u)).length = 3 + 2 * width et a := by
  dsimp only [gateSpec]; split_ifs <;> exact length_packGate _ _ _ _

private theorem computableInPolyTime_n (et : ExpTableau enc A) :
    ComputableInPolyTime et.n enc encNat := by
  have hlen : ComputableInPolyTime (fun a : α => (delimit (enc a)).length) enc encNat :=
    unary_to_binary.comp (by polytime)
  have h2 : ComputableInPolyTime (fun a : α => 2 ^ et.f (enc a).length) enc encNat :=
    binary_two_pow.comp (et.f_polyTime.comp (ComputableInPolyTime.length_bits.comp
      (.of_eq fun _ => rfl)))
  exact (by polytime : ComputableInPolyTime
    (fun a : α => (delimit (enc a)).length + 2 ^ et.f (enc a).length) enc encNat).of_enc_eq
    fun a => by rw [et.n_eq a]

private theorem computableInPolyTime_T (et : ExpTableau enc A) :
    ComputableInPolyTime et.T enc encNat := by
  have hn := computableInPolyTime_n et
  have hpow : ComputableInPolyTime (fun a => (et.n a + 1) ^ et.d) enc encNat :=
    binary_pow' (by polytime) (const et.d)
  exact (binary_add' (binary_add' (binary_mul' (const et.C) hpow) hn) (const 1)).of_enc_eq
    fun a => by rw [et.T_eq a]; rfl

private theorem computableInPolyTime_totalWires (et : ExpTableau enc A) :
    ComputableInPolyTime (totalWires et) enc encNat := by
  have hn := computableInPolyTime_n et
  have hT := computableInPolyTime_T et
  have hbs := (computableInPolyTime_layout (k := et.k) (State := et.State) hT).2.2.2
  unfold totalWires numGates; polytime

private theorem computableInPolyTime_width (et : ExpTableau enc A) :
    ComputableInPolyTime (width et) enc encUnary :=
  binary_size.comp (computableInPolyTime_totalWires et)

private theorem computableInPolyTime_packGate {β : Type} {encIn : β ↪ List Bool}
    {W tag p₁ p₂ : β → ℕ}
    (hW : ComputableInPolyTime W encIn encUnary) (htag : ComputableInPolyTime tag encIn encUnary)
    (hp₁ : ComputableInPolyTime p₁ encIn encNat) (hp₂ : ComputableInPolyTime p₂ encIn encNat) :
    ComputableInPolyTime (fun b => packGate (W b) (tag b) (p₁ b) (p₂ b)) encIn encBits := by
  have htagN : ComputableInPolyTime tag encIn encNat := unary_to_binary.comp htag
  polytime [packGate]

private theorem computableInPolyTime_gateSpec (et : ExpTableau enc A) :
    ComputableInPolyTime (gateSpec et) (encProd enc encBits) encBits := by
  have ha : ComputableInPolyTime Prod.fst (encProd enc encBits) enc := by polytime
  have hn := (computableInPolyTime_n et).comp' ha
  have hT := (computableInPolyTime_T et).comp' ha
  have htw := (computableInPolyTime_totalWires et).comp' ha
  have hW := (computableInPolyTime_width et).comp' ha
  have hidx : ComputableInPolyTime (fun p : α × List Bool => ofBits p.2)
      (encProd enc encBits) encNat := Decoder.nat.computableInPolyTime.comp' (by polytime)
  have hdelLenU : ComputableInPolyTime (fun p : α × List Bool => (delimit (enc p.1)).length)
      (encProd enc encBits) encUnary := by polytime
  have hget := bitsGetDWithInput (by polytime : ComputableInPolyTime
    (fun p : α × List Bool => delimit (enc p.1)) (encProd enc encBits) encBits)
    (binary_min_unary' hdelLenU hidx) false
  have hbr1 := computableInPolyTime_packGate hW ((of_finite fun b : Bool => if b then (1 : ℕ)
    else 0).comp' ((binary_lt' hidx (unary_to_binary.comp' hdelLenU)).ite hget (const true)))
    (const 0) (const 0)
  have htr := (computableInPolyTime_gateTriple et.tm).comp'
    (by polytime : ComputableInPolyTime (fun p : α × List Bool =>
      (et.n p.1, et.T p.1, ofBits p.2 - et.n p.1)) (encProd enc encBits) _)
  have how := computableInPolyTime_outWire (k := et.k) (State := et.State) hn hT
  exact ((binary_lt' hidx hn).ite hbr1
    ((binary_lt' hidx htw).ite
      (computableInPolyTime_packGate hW htr.fst' htr.snd'.fst' htr.snd'.snd')
      ((hidx.decide_eq' (binary_sub.comp ((binary_two_pow.comp' hW).prod (const 1)))).ite
        (computableInPolyTime_packGate hW (const 3) how how)
        (computableInPolyTime_packGate hW (const 0) (const 0) (const 0))))).of_enc_eq
    fun p => by simp [gateSpec]

private noncomputable def compiledGate (et : ExpTableau enc A) (a : α) (i : ℕ) :
    Boolean.Op × List ℕ :=
  if h1 : i < et.n a then
    (.const ((padInput et a)[i]'(h1.trans_eq (length_padInput et a).symm)), [])
  else if i < totalWires et a then gateCode et.tm (et.n a) (et.T a) (i - et.n a)
  else if i = 2 ^ width et a - 1 then
    (.and, [outWire et.k et.State (et.n a) (et.T a), outWire et.k et.State (et.n a) (et.T a)])
  else (.const false, [])

private theorem compiledGate_wf (et : ExpTableau enc A) (a : α) {i : ℕ}
    (hi : i < 2 ^ width et a) :
    let g := compiledGate et a i
    g.2.length = Boolean.signature.Arity g.1 ∧ ∀ w ∈ g.2, w < i := by
  have htw := totalWires_lt_two_pow_width et a
  by_cases h1 : i < et.n a
  · simp [compiledGate, h1]
  · by_cases h2 : i < totalWires et a
    · have hwf := gateCode_wf et.tm (n := et.n a) (T := et.T a)
        (show i - et.n a < numGates et.k et.State (et.T a) by simp only [totalWires] at h2; omega)
      simp only [compiledGate, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact ⟨hwf.1, fun w hw => by have := hwf.2 w hw; omega⟩
    · by_cases h3 : i = 2 ^ width et a - 1
      · have how : outWire et.k et.State (et.n a) (et.T a) < 2 ^ width et a - 1 := by
          have := outWire_lt (k := et.k) (State := et.State) (et.n a) (et.T a)
          change outWire et.k et.State (et.n a) (et.T a) < totalWires et a at this
          omega
        subst h3
        simp [compiledGate, h1, h2, how]
      · simp [compiledGate, h1, h2, h3]

private theorem gateSpec_eq_packGate (et : ExpTableau enc A) (a : α) {i : ℕ}
    (hi : i < 2 ^ width et a) :
    let g := compiledGate et a i
    gateSpec et (a, BitString.lowBits (width et a) i) =
      packGate (width et a) g.1.toNat (g.2.getD 0 0) (g.2.getD 1 0) := by
  by_cases h1 : i < et.n a
  · have hb : (if i < (delimit (enc a)).length then
        (delimit (enc a)).getD (min (delimit (enc a)).length i) false else true) =
        (padInput et a)[i]'(h1.trans_eq (length_padInput et a).symm) := by
      by_cases hd : i < (delimit (enc a)).length
      · simp only [padInput, hd, ↓reduceIte, Nat.min_eq_right hd.le, List.getD_eq_getElem _ _ hd,
          List.getElem_append_left hd]
      · simp only [padInput, hd, ↓reduceIte, List.getElem_append_right (Nat.le_of_not_lt hd),
          List.getElem_replicate]
    simp only [gateSpec, compiledGate, ofBits_lowBits hi, h1, ↓reduceIte, ↓reduceDIte, hb]
    cases (padInput et a)[i]'(h1.trans_eq (length_padInput et a).symm) <;> rfl
  · by_cases h2 : i < totalWires et a
    · simp only [gateSpec, compiledGate, ofBits_lowBits hi, h1, h2, ↓reduceIte, ↓reduceDIte,
        gateTriple]
    · by_cases h3 : i = 2 ^ width et a - 1
      · subst h3
        simp [gateSpec, compiledGate, ofBits_lowBits hi, h1, h2, Boolean.Op.toNat]
      · simp [gateSpec, compiledGate, ofBits_lowBits hi, h1, h2, h3, Boolean.Op.toNat]

private theorem op_toNat_lt_eight (op : Boolean.Op) : op.toNat < 8 := by
  rcases op with (_ | _) | _ | _ | _ <;> decide

private theorem compiledGate_decoded (et : ExpTableau enc A) (a : α)
    {c : Circuit Boolean.signature (width et a) (3 + 2 * width et a)}
    (heval : ∀ u, u.length = width et a → evalCircuitOutputs c.code u = gateSpec et (a, u))
    {i : ℕ} (hi : i < 2 ^ width et a) :
    (SuccinctCVPInstance.mk (width et a) c.code).gateOp i = (compiledGate et a i).1 ∧
      (SuccinctCVPInstance.mk (width et a) c.code).gateArgs i = (compiledGate et a i).2 ∧
      (SuccinctCVPInstance.mk (width et a) c.code).gateValid i = true := by
  let inst : SuccinctCVPInstance := ⟨width et a, c.code⟩
  obtain ⟨hlen, hlt⟩ := compiledGate_wf et a hi
  have harg_lt (j : ℕ) : (compiledGate et a i).2.getD j 0 < 2 ^ width et a := by
    by_cases hj : j < (compiledGate et a i).2.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (hlt _ (List.getElem_mem hj)).trans hi
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      exact Nat.two_pow_pos _
  have hgb : inst.gateBits i = packGate (width et a) (compiledGate et a i).1.toNat
      ((compiledGate et a i).2.getD 0 0) ((compiledGate et a i).2.getD 1 0) :=
    (heval _ (BitString.length_lowBits _ _)).trans (gateSpec_eq_packGate et a hi)
  obtain ⟨htag, hp1, hp2⟩ := ofBits_packGate_fields (op_toNat_lt_eight _) (harg_lt 0) (harg_lt 1)
  have hopTag : inst.gateOpTag i = (compiledGate et a i).1.toNat := by
    rw [SuccinctCVPInstance.gateOpTag, hgb]
    exact htag
  have hpred1 : inst.gatePred1 i = (compiledGate et a i).2.getD 0 0 := by
    rw [SuccinctCVPInstance.gatePred1, hgb]
    exact hp1
  have hpred2 : inst.gatePred2 i = (compiledGate et a i).2.getD 1 0 := by
    rw [SuccinctCVPInstance.gatePred2, hgb]
    exact hp2
  have hop : inst.gateOp i = (compiledGate et a i).1 := by
    simp only [SuccinctCVPInstance.gateOp, hopTag, SuccinctCVPInstance.decodeOp_toNat,
      Option.getD_some]
  have hga : inst.gateArgs i = (compiledGate et a i).2 ∧ inst.gateValid i = true := by
    rw [SuccinctCVPInstance.gateArgs, hop, hpred1, hpred2, SuccinctCVPInstance.gateValid, hopTag,
      SuccinctCVPInstance.decodeOp_toNat, hpred1, hpred2]
    rcases hg : (compiledGate et a i).1 with (_ | _) | _ | _ | _ <;>
      rcases ha : (compiledGate et a i).2 with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, t⟩⟩⟩ <;>
      rw [hg] at hlen <;> rw [ha] at hlen hlt <;>
      simp_all [Boolean.signature]
  exact ⟨hop, hga.1, hga.2⟩

private theorem interpretation_gate_eq {op₁ op₂ : Boolean.Op} {a₁ a₂ : List ℕ}
    (h1 : op₁ = op₂) (h2 : a₁ = a₂) (f : ℕ → Bool) :
    Boolean.interpretation op₁ (fun j => a₁[j.val]?.elim false f) =
      Boolean.interpretation op₂ (fun j => a₂[j.val]?.elim false f) := by
  subst h1 h2
  rfl

private theorem evalOutput_expandGates_eq (x : SuccinctCVPInstance)
    (hv : ∀ j < 2 ^ x.numBits, x.gateValid j = true) {i : ℕ} (hi : i < 2 ^ x.numBits) :
    Boolean.evalOutput [] x.expandGates i = Boolean.interpretation (x.gateOp i)
      fun j => (x.gateArgs i)[j.val]?.elim false (Boolean.evalOutput [] x.expandGates) := by
  have hi' : i < x.expandGates.length := by
    simp only [SuccinctCVPInstance.expandGates, List.length_map, List.length_range]
    exact hi
  have hg : x.expandGates[i]? = some (x.gateOp i, x.gateArgs i) := by
    rw [List.getElem?_eq_getElem hi']
    simp only [SuccinctCVPInstance.expandGates, List.getElem_map, List.getElem_range]
  have hcode := getD_evalCode Boolean.interpretation false [] (x.isCodeFrom_expandGates hv) hg
  rw [List.length_nil, Nat.zero_add] at hcode
  exact hcode

private theorem evalOutput_compiled_eq (et : ExpTableau enc A) (a : α)
    {c : Circuit Boolean.signature (width et a) (3 + 2 * width et a)}
    (heval : ∀ u, u.length = width et a → evalCircuitOutputs c.code u = gateSpec et (a, u))
    (hv : ∀ j < 2 ^ width et a, (SuccinctCVPInstance.mk (width et a) c.code).gateValid j = true)
    {i : ℕ} (hi : i < 2 ^ width et a) {op : Boolean.Op} {args : List ℕ}
    (hg : compiledGate et a i = (op, args)) :
    Boolean.evalOutput [] (SuccinctCVPInstance.mk (width et a) c.code).expandGates i =
      Boolean.interpretation op fun j => args[j.val]?.elim false
        (Boolean.evalOutput [] (SuccinctCVPInstance.mk (width et a) c.code).expandGates) := by
  obtain ⟨hop, hargs, -⟩ := compiledGate_decoded et a heval hi
  exact (evalOutput_expandGates_eq (SuccinctCVPInstance.mk (width et a) c.code) hv hi).trans
    (interpretation_gate_eq (hop.trans (congrArg Prod.fst hg))
      (hargs.trans (congrArg Prod.snd hg))
      (Boolean.evalOutput [] (SuccinctCVPInstance.mk (width et a) c.code).expandGates))

private theorem eval_compiled_eq_tableauVal (et : ExpTableau enc A) (a : α)
    {c : Circuit Boolean.signature (width et a) (3 + 2 * width et a)}
    (heval : ∀ u, u.length = width et a → evalCircuitOutputs c.code u = gateSpec et (a, u))
    (hv : ∀ j < 2 ^ width et a, (SuccinctCVPInstance.mk (width et a) c.code).gateValid j = true)
    {i : ℕ} (hi : i < totalWires et a) :
    Boolean.evalOutput [] (SuccinctCVPInstance.mk (width et a) c.code).expandGates i =
      Tableau.val et.tm (et.T a) (padInput et a) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hiW : i < 2 ^ width et a := hi.trans (totalWires_lt_two_pow_width et a)
    by_cases h1 : i < et.n a
    · exact (evalOutput_compiled_eq et a heval hv hiW (op := .const _) (args := []) (by
        simp only [compiledGate, h1, ↓reduceDIte])).trans
        (Tableau.val_input et.tm (h1.trans_eq (length_padInput et a).symm)).symm
    · have hg_lt := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) hi
      have hwf := gateCode_wf et.tm (n := et.n a) (T := et.T a) hg_lt
      have hadd := Tableau.val_add et.tm (T := et.T a) (x := padInput et a) (g := i - et.n a) hg_lt
      rw [length_padInput et a, Nat.add_sub_cancel' (Nat.le_of_not_lt h1)] at hadd
      have hcg : compiledGate et a i =
          ((gateCode et.tm (et.n a) (et.T a) (i - et.n a)).1,
            (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).2) := by
        simp [compiledGate, h1, hi]
      rw [evalOutput_compiled_eq et a heval hv hiW hcg, hadd]
      refine congrArg (Boolean.interpretation _) (funext fun j => ?_)
      by_cases hj : j.val < (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).2.length
      · have hlt : (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).2[j.val] < i :=
          Nat.lt_of_lt_of_eq (hwf.2 _ (List.getElem_mem hj))
            (Nat.add_sub_cancel' (Nat.le_of_not_lt h1))
        simp [List.getElem?_eq_getElem hj, ih _ hlt (hlt.trans hi)]
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt hj)]

end Reduction

/-! ### 3. `EXP`-hardness, `EXP`-completeness, and separation from `P` -/

/-- **`SuccinctCVP` is `EXP`-hard** under polynomial-time many-one reductions: every problem in
`EXP` has a succinct exponential tableau (`nonempty_expTableau_of_mem_EXP`), whose uniform gate
description compiles in polynomial time into a well-formed `SuccinctCVPInstance`. -/
theorem polyTimeHard_EXP : PolyTimeHard @EXP encSuccinctCVP SuccinctCVP := by
  intro α enc A hA
  obtain ⟨et⟩ := nonempty_expTableau_of_mem_EXP hA
  have hW := computableInPolyTime_width et
  obtain ⟨cs, _, hcode, _, heval⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    hW (unary_add' (const 3) (unary_mul' (const 2) hW))
    (computableInPolyTime_gateSpec et) (fun a u _ => length_gateSpec et a u)
  refine ⟨fun a => ⟨width et a, (cs a).code⟩, encSuccinctCVP_mk_polyTime hW hcode, fun a => ?_⟩
  have hv : ∀ i < 2 ^ width et a,
      (SuccinctCVPInstance.mk (width et a) (cs a).code).gateValid i = true :=
    fun i hi => (compiledGate_decoded et a (heval a) hi).2.2
  have htw := totalWires_lt_two_pow_width et a
  have : et.n a ≤ totalWires et a := Nat.le_add_right _ _
  have hcg : compiledGate et a (2 ^ width et a - 1) =
      (.and, [outWire et.k et.State (et.n a) (et.T a),
        outWire et.k et.State (et.n a) (et.T a)]) := by
    simp [compiledGate, show ¬ 2 ^ width et a - 1 < et.n a by omega,
      show ¬ 2 ^ width et a - 1 < totalWires et a by omega]
  have hev := evalOutput_compiled_eq et a (heval a) hv
    (Nat.sub_lt (Nat.two_pow_pos (width et a)) Nat.zero_lt_one) hcg
  simp only [Boolean.interpretation, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.elim_some, show (0 : Fin (Boolean.signature.Arity .and)).val = 0 from rfl,
    show (1 : Fin (Boolean.signature.Arity .and)).val = 1 from rfl, Bool.and_self] at hev
  rw [mem_iff_tableauVal_outWire et a, ← eval_compiled_eq_tableauVal et a (heval a) hv
    (outWire_lt (k := et.k) (State := et.State) (et.n a) (et.T a)), ← hev]
  exact ⟨fun h => ⟨⟨(SuccinctCVPInstance.codeValid_eq_true_iff _).2 ⟨cs a, rfl⟩, hv⟩, h⟩,
    And.right⟩

/-- **`SuccinctCVP` is `EXP`-complete** under polynomial-time many-one reductions. -/
theorem polyTimeComplete_EXP : PolyTimeComplete @EXP encSuccinctCVP SuccinctCVP :=
  ⟨mem_EXP, polyTimeHard_EXP⟩

/-- **`SuccinctCVP` is not in `P`**: otherwise every problem in `EXP` would lie in `P`,
contradicting `P ⊊ EXP` (`Cslib.Complexity.P_ssubset_EXP`). -/
theorem notMem_P : SuccinctCVP ∉ P encSuccinctCVP := fun h =>
  let ⟨_, hA, hAP⟩ := Set.exists_of_ssubset P_ssubset_EXP
  hAP ((polyTimeHard_EXP encBits _ hA).mem_P h)

end Cslib.Complexity.SuccinctCVP
