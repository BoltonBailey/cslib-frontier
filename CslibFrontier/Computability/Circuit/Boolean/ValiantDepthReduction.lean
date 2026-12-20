/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.CriticalPath
import CslibFrontier.Computability.Circuit.CutProgram
import CslibFrontier.Foundations.Combinatorics.DepthReduction
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valiant's (1977) Boolean Circuit Depth Reduction and Linear-Size Log-Depth `B₂` Transfer

This file formalizes **Valiant's depth reduction for fan-in-`≤ 2` Boolean circuits** [Valiant1977],
[Jukna, Section 1.1, Lemma 1.4 & Section 11.1, Lemma 11.1][Jukna2012], applying
`Cslib.IsGrading.exists_sdiff` (`CslibFrontier.Foundations.Combinatorics.DepthReduction`) to reduce
any fan-in-`≤ 2` circuit over an arbitrary signature `σ` (covering both the full binary basis `B₂`
= `fullSignature 2 Bool` and the De Morgan basis `Boolean.signature`) to a depth-3 `OR ∘ AND ∘ OR`
alternating formula (`AltFormula n 3`) of bounded bottom clause width:

1. **Concrete fan-in-`≤ 2` depth reduction (`exists_depthThree_valiant_of_fanIn_le_two`):** for any
   `C : Circuit σ n 1` with `C.depth < 2 ^ k`, `r ≤ k`, and `0 < k`, setting
   `K := 2 ^ (2 ^ (k - r) - 1)`, there exist `B ≤ (2 * r * C.size) / k` and `F : AltFormula n 3`
   computing `C.eval I · 0` with bottom clause width at most `K` and size
   `F.size ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K)`.
2. **Asymptotic `O(n)`-size `O(log n)`-depth reduction (`valiant_depth_reduction_linear_log`):**
   every language with `O(n)`-size, `O(log n)`-depth fan-in-`≤ 2` circuits admits, for every
   `ε > 0`, a constant `K` such that for all sufficiently large `n`, `L.slice n` is computed by a
   depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
   `≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`.
3. **Linear-size log-depth `B₂` & De Morgan transfer criteria
   (`not_linear_size_log_depth_b2_of_depthThree_lb`,
   `not_linear_size_log_depth_deMorgan_of_depthThree_lb`):** contrapositive transfer showing that
   proving strong depth-3 `AltFormula n 3` lower bounds with bottom fan-in `n ^ ε` rules out
   simultaneous `O(n)`-size, `O(log n)`-depth (`SIZE-DEPTH(O(n), O(log n))`) circuit families over
   the full binary basis `B₂` or De Morgan basis.

## Scope

* Applies to fan-in-`≤ 2` Boolean circuits of simultaneous linear size `O(n)` and logarithmic depth
  `O(log n)` (`SIZE-DEPTH(O(n), O(log n))`). Unrestricted-depth superlinear `B₂` lower bounds are
  outside the scope of Valiant's depth-reduction transfer.

## Main definitions

* `Cslib.Circuits.Boolean.AltFormula.BottomWidthAtMost`: bottom-clause width bound for a depth-3
  `OR ∘ AND ∘ OR` alternating formula `F : AltFormula n 3`.

## Main results

* `Cslib.Circuits.Boolean.exists_depthThree_valiant_of_fanIn_le_two`: finite Valiant (1977)
  fan-in-`≤ 2` circuit-to-depth-3 reduction.
* `Cslib.Circuits.Boolean.valiant_depth_reduction_linear_log`: asymptotic `2 ^ O(n / log log n)`
  depth-3 reduction for `O(n)`-size, `O(log n)`-depth circuits.
* `Cslib.Circuits.Boolean.not_linear_size_log_depth_of_depthThree_lb`,
  `Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_depthThree_lb`,
  `Cslib.Circuits.Boolean.not_linear_size_log_depth_deMorgan_of_depthThree_lb`: linear-size
  log-depth (`SIZE-DEPTH(O(n), O(log n))`) fan-in-`≤ 2`, `B₂`, and De Morgan lower-bound transfer
  criteria.

## References

* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Logic.PL Filter Finset

/-! ### Section 1: Bottom-width predicate and restricted `K`-CNF builder -/

/-- A depth-3 alternating formula (`OR` of `AND`s of `OR`-clauses) has **bottom width at most `w`**
when every bottom `OR`-clause contains at most `w` literals. -/
@[expose] def AltFormula.BottomWidthAtMost {n : ℕ} (F : AltFormula n 3) (w : ℕ) : Prop :=
  ∀ andBranch ∈ F, ∀ orClause ∈ andBranch, orClause.length ≤ w

section RestrictedCNF

variable {n : ℕ}

/-- `K`-CNF over the coordinates in `S` computing a Boolean function `h` that depends only on `S`,
built by restricting `AltFormula.cnf` to `S`. -/
private noncomputable def restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool) :
    AltFormula n 2 :=
  AltFormula.mapInputs (fun i : Fin S.card => ((S.equivFin.symm i).val, true))
    (AltFormula.cnf fun a : BitString S.card =>
      h fun j => if hj : j ∈ S then a (S.equivFin ⟨j, hj⟩) else false)

private theorem length_mem_restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool)
    {c : AltFormula n 1} (hc : c ∈ restrictedCNF S h) : c.length = S.card := by
  simp only [restrictedCNF, AltFormula.mapInputs, AltFormula.cnf, AltFormula.gate,
    AltFormula.excludingClause, List.mem_map] at hc
  obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hc
  simp

private theorem length_restrictedCNF_le (S : Finset (Fin n)) (h : BitString n → Bool) :
    (restrictedCNF S h).length ≤ 2 ^ S.card := by
  simpa [restrictedCNF, AltFormula.mapInputs, AltFormula.cnf, AltFormula.gate] using
    Fintype.card_subtype_le (p := fun a : BitString S.card =>
      h (fun j => if hj : j ∈ S then a (S.equivFin ⟨j, hj⟩) else false) = false)

private theorem eval_restrictedCNF (S : Finset (Fin n)) (h : BitString n → Bool)
    (hdep : ∀ x x' : BitString n, (∀ i ∈ S, x i = x' i) → h x = h x') (x : BitString n) :
    AltFormula.eval .and (restrictedCNF S h) x = h x := by
  rw [restrictedCNF, AltFormula.eval_mapInputs, AltFormula.eval_cnf]
  exact hdep _ x fun j hj => by simp [hj, Literal.eval]

end RestrictedCNF

/-! ### Section 2: Concrete Valiant (1977) fan-in-`≤ 2` depth reduction -/

section ConcreteReduction

variable {σ : Signature} {U : Type*} {n g : ℕ}

/-- Cone of input coordinates influencing `Program.residualEval p I T y · w`: stops at cut wires in
`T`. -/
private def residualDep (p : Program σ n g) (T : Finset (Wire n g)) (w : Wire n g) :
    Finset (Fin n) :=
  if w ∈ T then ∅
  else
    match w with
    | .input i => {i}
    | .gate j => Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a)
termination_by w.rank
decreasing_by exact p.rank_lt_of_lines_eq j rfl a

/-- Cone of input coordinates influencing `gateCheck p I T y · w`. -/
private def gateCheckDep (p : Program σ n g) (T : Finset (Wire n g)) :
    Wire n g → Finset (Fin n)
  | .input i => {i}
  | .gate j => Finset.univ.biUnion fun a => residualDep p T ((p.lines j).wires a)

private theorem residualDep_eq (p : Program σ n g) (T : Finset (Wire n g)) (w : Wire n g) :
    residualDep p T w = if w ∈ T then ∅ else gateCheckDep p T w := by
  unfold residualDep
  cases w <;> rfl

private theorem residualEval_congr_on_dep (p : Program σ n g) (I : Interpretation σ U)
    (T : Finset (Wire n g)) (y : Wire n g → U) (x x' : Fin n → U) :
    ∀ w, (∀ i ∈ residualDep p T w, x i = x' i) →
      p.residualEval I T y x w = p.residualEval I T y x' w :=
  p.wire_induction
    (fun i hi => by
      by_cases hm : Wire.input i ∈ T
      · simp [p.residualEval_of_mem _ _ _ _ hm]
      · rw [p.residualEval_of_notMem_input _ _ _ _ hm, p.residualEval_of_notMem_input _ _ _ _ hm]
        exact hi i (residualDep_eq .. ▸ ite_eq_right hm ▸ Finset.mem_singleton_self i))
    (fun j ih hj => by
      by_cases hm : Wire.gate j ∈ T
      · simp [p.residualEval_of_mem _ _ _ _ hm]
      · rw [p.residualEval_of_notMem_gate _ _ _ _ hm, p.residualEval_of_notMem_gate _ _ _ _ hm]
        exact congrArg _ (funext fun a => ih a fun i hi => hj i
          (residualDep_eq .. ▸ ite_eq_right hm ▸
            Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hi⟩)))

/-- Active edge set of `C`: all edges `(line.wires a, .gate j)` entering gates of depth at most
`C.depth`. Restricting to active gates avoids dead high-depth gates while containing every wire
reachable from `C.outputs 0`. -/
private def activeEdges (C : Circuit σ n 1) : Finset (Wire n C.size × Wire n C.size) :=
  (Finset.univ.filter fun j : Fin C.size => C.program.depths j ≤ C.depth).biUnion fun j =>
    Finset.univ.image fun a : Fin (σ.Arity (C.program.lines j).op) =>
      ((C.program.lines j).wires a, Wire.gate j)

private theorem card_dep_le_two_pow_grading (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {F : Finset (Wire n C.size × Wire n C.size)} {D : ℕ}
    {g' : Wire n C.size → ℕ} (hg' : IsGrading (activeEdges C \ F) D g') :
    ∀ w : Wire n C.size, C.program.wireDepths w ≤ C.depth →
      (gateCheckDep C.program (F.image Prod.fst) w).card ≤ 2 ^ g' w :=
  C.program.wire_induction (fun i _ => by simpa [gateCheckDep] using Nat.one_le_two_pow)
    fun j ih hj => by
      have hper (a : Fin _) :
          2 * (residualDep C.program (F.image Prod.fst) ((C.program.lines j).wires a)).card ≤
            2 ^ g' (.gate j) := by
        rw [residualDep_eq]
        split_ifs with hm
        · simp
        · have hlt : g' ((C.program.lines j).wires a) < g' (.gate j) :=
            hg'.2 _ <| Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
                Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩,
               fun hF => hm (Finset.mem_image.mpr ⟨_, hF, rfl⟩)⟩
          exact ((Nat.mul_le_mul_left 2
            (ih a ((Nat.le_of_lt (C.program.wireDepths_lines_lt j a)).trans hj))).trans_eq
            (pow_succ' ..).symm).trans (Nat.pow_le_pow_right (by decide) hlt)
      exact Nat.le_of_mul_le_mul_left
        (((Nat.mul_le_mul_left 2 Finset.card_biUnion_le).trans_eq (Finset.mul_sum ..)).trans <|
          (Finset.sum_le_sum fun a _ => hper a).trans (by simpa using hσ (C.program.lines j).op))
        (by decide : 0 < 2)

private theorem exists_cutWires_of_fanIn_le_two (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {k r : ℕ} (hk : C.depth < 2 ^ k) (hr : r ≤ k) (hk_pos : 0 < k) :
    ∃ T : Finset (Wire n C.size),
      T.card ≤ (2 * r * C.size) / k ∧
      (∀ t ∈ T, C.program.wireDepths t ≤ C.depth) ∧
      ∀ w : Wire n C.size, C.program.wireDepths w ≤ C.depth →
        (gateCheckDep C.program T w).card ≤ 2 ^ (2 ^ (k - r) - 1) := by
  have hgrad : IsGrading (activeEdges C) (2 ^ k)
      (fun w => if C.program.wireDepths w ≤ C.depth then C.program.wireDepths w else 0) :=
    ⟨fun w => by
       have := Nat.two_pow_pos k
       dsimp only
       split_ifs <;> omega,
     fun e he => by
       obtain ⟨j, hj, a, rfl⟩ := by simpa [activeEdges] using he
       have hlt := C.program.wireDepths_lines_lt j a
       simpa [(Nat.le_of_lt hlt).trans hj, hj] using hlt⟩
  obtain ⟨F_cut, hF_sub, hF_card, g', hg'⟩ := hgrad.exists_sdiff hr
  refine ⟨F_cut.image Prod.fst, ?_, ?_, fun w hw =>
    (card_dep_le_two_pow_grading hσ C hg' w hw).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (hg'.1 w)))⟩
  · have hedge_card : (activeEdges C).card ≤ 2 * C.size :=
      (Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ =>
        Finset.card_image_le.trans (by simpa using hσ _)).trans <|
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq (by simp [mul_comm])
    rw [Nat.le_div_iff_mul_le hk_pos]
    linarith [Nat.mul_le_mul_left k (Finset.card_image_le (s := F_cut) (f := Prod.fst)),
      Nat.mul_le_mul_left r hedge_card]
  · intro t ht
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, hj, a, rfl⟩ := by simpa [activeEdges] using hF_sub heF
    exact (Nat.le_of_lt (C.program.wireDepths_lines_lt j a)).trans hj

private theorem exists_depthThree_of_cutWires {I : Interpretation σ Bool}
    (C : Circuit σ n 1) (T : Finset (Wire n C.size)) {K : ℕ}
    (hout : (residualDep C.program T (C.outputs 0)).card ≤ K)
    (hT : ∀ t : T, (gateCheckDep C.program T t.val).card ≤ K) :
    ∃ F : AltFormula n 3,
      F.BottomWidthAtMost K ∧
      AltFormula.size F ≤ 1 + 2 ^ T.card * (1 + (T.card + 1) * 2 ^ K) ∧
      (∀ x : BitString n, AltFormula.eval .or F x = C.eval I x 0) := by
  let ext (y : T → Bool) : Wire n C.size → Bool := fun u => if h : u ∈ T then y ⟨u, h⟩ else false
  let part (y : T → Bool) : Option T → AltFormula n 2
    | none => restrictedCNF (residualDep C.program T (C.outputs 0))
        (fun x => C.program.residualEval I T (ext y) x (C.outputs 0))
    | some t => restrictedCNF (gateCheckDep C.program T t.val)
        (fun x => C.program.gateCheck I T (ext y) x t.val == y t)
  let F : AltFormula n 3 := AltFormula.gate fun y => AltFormula.merge (part y)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro andBranch hand orClause hor
    obtain ⟨y, rfl⟩ : ∃ y, AltFormula.merge (part y) = andBranch := by
      simpa [F, AltFormula.gate] using hand
    obtain ⟨_, ⟨o, rfl⟩, hor⟩ : ∃ l, (∃ o, part y o = l) ∧ orClause ∈ l := by
      simpa [AltFormula.merge] using hor
    cases o with
    | none => exact (length_mem_restrictedCNF _ _ hor).trans_le hout
    | some t => exact (length_mem_restrictedCNF _ _ hor).trans_le (hT t)
  · have hmerge (y : T → Bool) :
        AltFormula.size (AltFormula.merge (part y)) ≤ 1 + (T.card + 1) * 2 ^ K := by
      rw [show AltFormula.size (AltFormula.merge (part y)) = 1 + ∑ o, (part y o).length by
        simp [AltFormula.size, AltFormula.merge, List.map_map, Function.comp_def,
          Finset.sum_map_toList]]
      exact Nat.add_le_add_left ((Finset.sum_le_sum (g := fun _ => 2 ^ K) fun o _ => match o with
        | none => (length_restrictedCNF_le ..).trans (Nat.pow_le_pow_right (by decide) hout)
        | some t => (length_restrictedCNF_le ..).trans (Nat.pow_le_pow_right (by decide) (hT t))
        ).trans_eq (by simp)) 1
    rw [show F = AltFormula.gate _ from rfl, AltFormula.size_gate]
    exact Nat.add_le_add_left ((Finset.sum_le_sum fun y _ => hmerge y).trans_eq (by simp)) 1
  · intro x
    rw [Bool.eq_iff_iff]
    change AltFormula.eval .or (AltFormula.gate _) x = true ↔
      C.program.trace I x (C.outputs 0) = true
    rw [C.program.trace_eq_iff_exists_cutAssign I T x (C.outputs 0) true, AltFormula.eval_gate_or]
    have hbranch (y : T → Bool) : AltFormula.eval .and (AltFormula.merge (part y)) x = true ↔
        C.program.residualEval I T (ext y) x (C.outputs 0) = true ∧
        ∀ t : T, C.program.gateCheck I T (ext y) x t.val = y t := by
      rw [AltFormula.eval_merge_and, Option.forall]
      refine and_congr
        (by rw [eval_restrictedCNF _ _ fun z z' => residualEval_congr_on_dep _ _ _ _ z z' _])
        (forall_congr' fun t => ?_)
      rw [eval_restrictedCNF _ _ (fun z z' hz => congrArg (· == y t) <| by
        cases ht : t.val with
        | input i => exact hz i (by simp [ht, gateCheckDep])
        | gate j =>
          exact congrArg _ (funext fun a => residualEval_congr_on_dep _ _ _ _ z z' _ fun i hi =>
            hz i (by simpa [ht, gateCheckDep] using ⟨a, hi⟩))), beq_iff_eq]
    simp only [hbranch]
    exact ⟨fun ⟨y, hout_y, hT_y⟩ =>
        ⟨ext y, hout_y, fun t ht => by simpa [ext, ht] using hT_y ⟨t, ht⟩⟩,
      fun ⟨y, hout_y, hT_y⟩ =>
        have hy : ∀ u ∈ T, ext (fun t => y t.val) u = y u := fun u hu => by simp [ext, hu]
        ⟨fun t => y t.val, (C.program.residualEval_congr I T hy x _).trans hout_y,
          fun t => (C.program.gateCheck_congr I T hy x _).trans (hT_y t.val t.property)⟩⟩

/-- **Valiant (1977) finite circuit-to-depth-3 reduction** over any fan-in-`≤ 2` Boolean signature
`σ` (covering both `fullSignature 2 Bool` = `B₂` and `Boolean.signature` = De Morgan)
[Valiant1977], [Jukna, Section 11.1, Lemma 11.1][Jukna2012]. For any `C : Circuit σ n 1` with
`C.depth < 2 ^ k`, `r ≤ k`, and `0 < k`, setting `K := 2 ^ (2 ^ (k - r) - 1)`, there exist
`B ≤ (2 * r * C.size) / k` and a depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula n 3` computing
`C.eval I · 0` with bottom clause width at most `K` and
`F.size ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K)`. -/
theorem exists_depthThree_valiant_of_fanIn_le_two
    {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (C : Circuit σ n 1) {k r : ℕ} (hk : C.depth < 2 ^ k) (hr : r ≤ k) (hk_pos : 0 < k) :
    ∃ (B : ℕ) (F : AltFormula n 3),
      B ≤ (2 * r * C.size) / k ∧
      F.BottomWidthAtMost (2 ^ (2 ^ (k - r) - 1)) ∧
      AltFormula.size F ≤ 1 + 2 ^ B * (1 + (B + 1) * 2 ^ (2 ^ (2 ^ (k - r) - 1))) ∧
      (∀ x : BitString n, AltFormula.eval .or F x = C.eval I x 0) := by
  obtain ⟨T, hB, hT_active', hK_active⟩ := exists_cutWires_of_fanIn_le_two hσ C hk hr hk_pos
  have hout : (residualDep C.program T (C.outputs 0)).card ≤ 2 ^ (2 ^ (k - r) - 1) := by
    rw [residualDep_eq]
    split_ifs
    · simp
    · exact hK_active (C.outputs 0) (C.outputDepths_le_depth 0)
  obtain ⟨F, hFw, hFsz, hFev⟩ := exists_depthThree_of_cutWires (I := I) C T hout
    (fun t => hK_active t.val (hT_active' t.val t.property))
  exact ⟨T.card, F, hB, hFw, hFsz, hFev⟩

end ConcreteReduction

/-! ### Section 3: Asymptotic `O(n)`-size `O(log n)`-depth reduction and `B₂` transfer -/

private theorem valiant_linear_log_kw_bounds {c_d' q r n : ℕ} {ε : ℝ}
    (hc_d : 1 ≤ c_d') (hq4 : 4 ≤ q) (hq_inv : (q : ℝ)⁻¹ ≤ ε)
    (hr_pow : 6 * c_d' * q ≤ 2 ^ r) (hn : 2 ^ (2 ^ r) ≤ n) :
    let D := c_d' * (Nat.log 2 (n + 1) + 1)
    let k := Nat.log 2 (D + 1) + 1
    let K_w := 2 ^ (2 ^ (k - r) - 1)
    let L2 := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
    r ≤ k ∧ K_w ≤ ⌊(n : ℝ) ^ ε⌋₊ ∧ L2 ≤ 2 * k ∧ (K_w + 2) * L2 ≤ n := by
  set D := c_d' * (Nat.log 2 (n + 1) + 1)
  set k := Nat.log 2 (D + 1) + 1
  set K_w := 2 ^ (2 ^ (k - r) - 1)
  set L2 := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  set m := Nat.log 2 n / q
  have hlog_r : 2 ^ r ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  have h6q : 6 * q ≤ Nat.log 2 n :=
    (Nat.mul_le_mul_right q (Nat.le_mul_of_pos_right 6 hc_d)).trans (hr_pow.trans hlog_r)
  have hn1 : 1 ≤ n := Nat.one_le_two_pow.trans hn
  have hD_lo : Nat.log 2 (n + 1) + 1 ≤ D := Nat.le_mul_of_pos_left _ hc_d
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 := by nat_log
  have hlog_n2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by nat_log
  have hr_le_k : r ≤ k := Nat.le_succ_of_le (by nat_log)
  have hKw_le_2m : K_w ≤ 2 ^ m := by
    have h2k : 2 ^ k ≤ 6 * (c_d' * Nat.log 2 n) := by
      have hD2 : D ≤ 2 * (c_d' * Nat.log 2 n) :=
        (Nat.mul_le_mul_left c_d' (by omega : Nat.log 2 (n + 1) + 1 ≤ 2 * Nat.log 2 n)).trans_eq
          (by ring)
      linarith [show 2 ^ k ≤ 2 * (D + 1) by nat_log,
        show 1 ≤ c_d' * Nat.log 2 n from Nat.mul_pos hc_d (by omega)]
    have hkr : 2 ^ (k - r) * q ≤ Nat.log 2 n := Nat.le_of_mul_le_mul_left
      ((show 6 * c_d' * (2 ^ (k - r) * q) = 6 * c_d' * q * 2 ^ (k - r) by ring).trans_le <|
        (Nat.mul_le_mul_right _ hr_pow).trans <| by
          rwa [← pow_add, Nat.add_sub_cancel' hr_le_k, mul_assoc]) (by positivity)
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.sub_le _ 1).trans ((Nat.le_div_iff_mul_le (by omega)).mpr hkr))
  refine ⟨hr_le_k, ?_, ?_, ?_⟩
  · have hpow := Real.rpow_le_rpow (by positivity) (show (K_w : ℝ) ^ q ≤ n by
      exact_mod_cast ((Nat.pow_le_pow_left hKw_le_2m q).trans_eq (pow_mul ..).symm).trans <|
        (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)).trans
          (Nat.pow_log_le_self 2 (by omega))) (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hpow
    exact Nat.le_floor <| hpow.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hq_inv)
  · have := (Nat.log_mono_right (b := 2) (by omega : Nat.log 2 (n + 2) + 2 ≤ (D + 1) * 2)).trans_eq
      (Nat.log_mul_base one_lt_two (by omega))
    omega
  · have h4m : 4 * m ≤ Nat.log 2 n := (Nat.mul_le_mul_right m hq4).trans (Nat.mul_div_le _ _)
    have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (Nat.div_pos (by omega) (by omega)).ne' 2
    have hlog_le := Nat.log_le_self 2 (Nat.log 2 (n + 2) + 2)
    have hL : L2 ≤ 2 ^ (Nat.log 2 n - (m + 1)) :=
      ((by omega : L2 ≤ 2 * (Nat.log 2 n - m - 2 + 1)).trans
        (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self)).trans_eq
        (by rw [← pow_succ', show Nat.log 2 n - m - 2 + 1 = Nat.log 2 n - (m + 1) by omega])
    exact (Nat.mul_le_mul (by linarith [pow_succ 2 m] : K_w + 2 ≤ 2 ^ (m + 1)) hL).trans <|
      (by rw [← pow_add, Nat.add_sub_cancel' (by omega)] : _ = 2 ^ Nat.log 2 n).trans_le
        (Nat.pow_log_le_self 2 (by omega))

/-- **Valiant (1977) asymptotic depth reduction for `O(n)`-size, `O(log n)`-depth circuits:**
over any fan-in-`≤ 2` Boolean signature `σ` (`B₂` or De Morgan), every language with linear-size,
logarithmic-depth circuits admits, for every `ε > 0`, a constant `K` such that for all sufficiently
large `n`, `L.slice n` is computed by a depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula n 3` with
bottom fan-in `≤ ⌊n ^ ε⌋₊` and size `≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`
[Valiant1977], [Jukna, Section 11.1, Lemma 11.1][Jukna2012]. -/
theorem valiant_depth_reduction_linear_log
    {σ : Signature} {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (L : Language Bool) {c_s c_d : ℕ}
    (hC : ∀ n, ∃ C : Circuit σ n 1,
      C.Computes I (single (L.slice n)) ∧ C.size ≤ c_s * (n + 1) ∧
      C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ), ∀ᶠ n : ℕ in atTop,
      ∃ F : AltFormula n 3,
        F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ ∧
        AltFormula.size F ≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) ∧
        (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) := by
  let c_d' := max 1 c_d
  let q := max 4 ⌈(1 : ℝ) / ε⌉₊
  let r := Nat.clog 2 (6 * c_d' * q) + 1
  have hq_inv : (q : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ (by positivity) hε).mpr <|
    one_div ε ▸ (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈(1 : ℝ) / ε⌉₊)
  have hr_pow : 6 * c_d' * q ≤ 2 ^ r := by nat_log
  refine ⟨16 * r * c_s + 2, Filter.eventually_atTop.mpr ⟨2 ^ (2 ^ r), fun n hn => ?_⟩⟩
  have hn1 : 1 ≤ n := Nat.one_le_two_pow.trans hn
  obtain ⟨hr_le_k, hKw_width, hL2_le_2k, hKw2_mul⟩ :=
    valiant_linear_log_kw_bounds (le_max_left 1 c_d) (le_max_left 4 _) hq_inv hr_pow hn
  obtain ⟨C, hcomp, hsz, hdep₀⟩ := hC n
  set D := c_d' * (Nat.log 2 (n + 1) + 1)
  set k := Nat.log 2 (D + 1) + 1
  set K_w := 2 ^ (2 ^ (k - r) - 1)
  set L2 := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  obtain ⟨B, F, hB_le, hF_w, hF_sz, hF_ev⟩ :=
    exists_depthThree_valiant_of_fanIn_le_two (I := I) hσ C
      ((hdep₀.trans (Nat.mul_le_mul_right _ (le_max_right 1 c_d))).trans_lt
        ((Nat.lt_succ_self D).trans (Nat.lt_pow_succ_log_self one_lt_two (D + 1))))
      hr_le_k (show 0 < k from Nat.succ_pos _)
  have hexp_le : 2 * B + K_w + 2 ≤ (16 * r * c_s + 2) * n / L2 :=
    (Nat.le_div_iff_mul_le (show 0 < L2 from Nat.succ_pos _)).mpr <| by
      have hB_mul : B * L2 ≤ 8 * r * c_s * n :=
        ((Nat.mul_le_mul_left B hL2_le_2k).trans_eq (by ring)).trans <|
          (Nat.mul_le_mul_left 2 (((Nat.le_div_iff_mul_le (show 0 < k from Nat.succ_pos _)).mp
            hB_le).trans <| Nat.mul_le_mul_left _ <|
            hsz.trans (Nat.mul_le_mul_left _ (by omega : n + 1 ≤ 2 * n)))).trans_eq (by ring)
      linarith [show (2 * B + K_w + 2) * L2 = 2 * (B * L2) + (K_w + 2) * L2 by ring]
  have hpow_sz : 1 + 2 ^ B * (1 + (B + 1) * 2 ^ K_w) ≤ 2 ^ (2 * B + K_w + 2) := by
    clear * -
    nat_log
  refine ⟨F, fun a ha c hc => (hF_w a ha c hc).trans hKw_width,
    (hF_sz.trans hpow_sz).trans (Nat.pow_le_pow_right (by decide) hexp_le),
    fun x => (hF_ev x).trans (congrFun (hcomp x) 0)⟩

/-- **General fan-in-`≤ 2` linear-size log-depth lower-bound transfer criterion (Valiant's
program):** if for some `ε > 0` and every constant `K`, infinitely many slices `L.slice n` cannot
be computed by any depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
`≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`, then `L` has no `O(n)`-size,
`O(log n)`-depth circuit family over any fan-in-`≤ 2` signature `σ` [Valiant1977]. -/
theorem not_linear_size_log_depth_of_depthThree_lb
    {σ : Signature} {I : Interpretation σ Bool} (hσ : ∀ op : σ.Op, σ.Arity op ≤ 2)
    (L : Language Bool) {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit σ n 1,
      C.Computes I (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) := by
  rintro ⟨c_s, c_d, hC⟩
  obtain ⟨K, hEv⟩ := valiant_depth_reduction_linear_log hσ L hC hε
  obtain ⟨_, hEx, F, hFw, hFsz, hFev⟩ := ((hlb K).and_eventually hEv).exists
  exact (hEx F hFw hFev).not_ge hFsz

/-- **Linear-size log-depth `B₂` lower-bound transfer criterion (Valiant's program):** if for some
`ε > 0` and every constant `K`, infinitely many slices `L.slice n` cannot be computed by any
depth-3 `AltFormula n 3` with bottom fan-in `≤ ⌊n ^ ε⌋₊` and size
`≤ 2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1))`, then `L` has no `O(n)`-size,
`O(log n)`-depth (`SIZE-DEPTH(O(n), O(log n))`) circuit family over the full binary basis `B₂`
[Valiant1977]. -/
theorem not_linear_size_log_depth_b2_of_depthThree_lb (L : Language Bool)
    {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) :=
  not_linear_size_log_depth_of_depthThree_lb
    (fun op => by cases op <;> simp [fullSignature]) L hε hlb

/-- **Linear-size log-depth De Morgan lower-bound transfer criterion:** the same depth-3
lower-bound criterion rules out simultaneous `O(n)`-size, `O(log n)`-depth De Morgan circuit
families. -/
theorem not_linear_size_log_depth_deMorgan_of_depthThree_lb (L : Language Bool)
    {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ K : ℕ, ∃ᶠ n : ℕ in atTop, ∀ F : AltFormula n 3,
      F.BottomWidthAtMost ⌊(n : ℝ) ^ ε⌋₊ →
      (∀ x : BitString n, AltFormula.eval .or F x = L.slice n x) →
      2 ^ (K * n / (Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1)) < AltFormula.size F) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit Boolean.signature n 1,
      C.Computes Boolean.interpretation (single (L.slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) :=
  not_linear_size_log_depth_of_depthThree_lb Boolean.arity_le_two L hε hlb

end Cslib.Circuits.Boolean
