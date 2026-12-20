/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedStep
import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterAffineRep
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Packed affine representations and the steps that use them

The affine-representation oracle `findAffineRep` of the `4n - 9d` refuter
(`Cslib.Circuits.Boolean.AffineDisperser4n`) on the packed state `PackedState`, and the two steps
that call it: `(D4)` (`unitDelete`) and the swap of an auxiliary argument of the minimal gate
(`applyStep` of `.swapAuxIn`). This is part of the pure layer of the step programs of issue
`#4322` (Milestone 4); no program and no running time is claimed here.

`evaluateAux S a val` decides a dense `XORSAT` system of width `varBound S`. The packed
`pEvaluateAux` decides the same equations at width `N` instead, on packed rows only: the alive
equation words below their alive flag (`eqnWord_mod`), the unit rows `unitWord` of the parameters
and of `a`, eliminated by the packed columns `XORSATDense.cols`. Every name of a represented state
is below `N`, so the extra columns are zero and the answer is the same
(`Rep.pEvaluateAux_eq`).

* **Oracle.** `pEvaluateAux`, `pFindAffineRep` (`Rep.pEvaluateAux_eq`, `Rep.pFindAffineRep_eq`);
  the representation set is returned as a mask.
* **Unit deletion.** `pUnitDelete` (`Rep.unitDelete`), hence the `(D4)` step
  (`Rep.applyStep_deleteUnitParam`).
* **Swapping an auxiliary argument.** `pAuxArgs`, `pPaired` and `pSwapAuxIn`
  (`Rep.pAuxArgs_eq`, `Rep.pPaired_eq`, `Rep.applyStep_swapAuxIn`).

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.unitWord`, `eqnAuxRow`, `paramAuxRow`, `auxWords`: the
  packed rows queried by `evaluateAux`.
* `Cslib.Algorithms.WordRAM.Refuter4n.pEvaluateAux`, `pFindAffineRep`: `evaluateAux` and
  `findAffineRep` on the packed state.
* `Cslib.Algorithms.WordRAM.Refuter4n.swapWord`: the substitution word of the affine
  reparameterisation from a constant and a mask.
* `Cslib.Algorithms.WordRAM.Refuter4n.pUnitDelete`: `unitDelete` on the packed state.
* `Cslib.Algorithms.WordRAM.Refuter4n.pAuxArgs`, `pPaired`, `pSwapAuxIn`: `auxArgs`,
  `State.Paired` and the `.swapAuxIn` step on the packed state.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.unitWord_eq`, `swapWord_eq`: the words are packed dense
  rows.
* `Cslib.Algorithms.WordRAM.Refuter4n.sum_map_two_pow_filter_range_lt`: a sum of `2 ^ i` over
  the indices `i < j` that pass a test is below `2 ^ j`; hence `pFindAffineRep_snd_lt`: the mask
  of `pFindAffineRep` is below `2 ^ N`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.pEvaluateAux_eq`, `Rep.pFindAffineRep_eq`: on a
  bounded well-formed represented state, the packed oracle is `evaluateAux` and `findAffineRep` at
  every auxiliary variable.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.unitDelete`, `Rep.applyStep_deleteUnitParam`: the
  packed `(D4)`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.pAuxArgs_eq`, `Rep.pPaired_eq`: auxiliary arguments and
  pairing.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.applyStep_swapAuxIn`: the packed `.swapAuxIn` step.

Supporting lemmas, not results: `maskOf_eq_zero_iff` (the mask of a set is zero exactly when the
set is empty) and `maskOf_or_rhs` (the mask of a set with a constant bit at `N` is the packed dense
row of the equation).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Complexity.XORSAT.Dense Cslib.Algorithms.WordRAM.XORSATDense

variable {n : ℕ}

/-! ### Packed rows of the oracle -/

/-- The packed row of `x_p = b` at width `N`: bit `p`, and the right-hand side `b` at bit `N`. -/
@[expose] def unitWord (N p : ℕ) (b : Bool) : ℕ :=
  2 ^ p ||| (if b then 2 ^ N else 0)

/-- The packed dense row of `∑ T = c`, for a set `T` of names below `N`, is the mask of `T` with
`c` at bit `N`. -/
theorem maskOf_or_rhs {N : ℕ} {T : Finset ℕ} (hT : ∀ j ∈ T, j < N) (c : Bool) :
    maskOf T ||| (if c then 2 ^ N else 0) = rowWord (toDenseRow N T c) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, testBit_maskOf, testBit_rowWord_toDenseRow]
  rcases lt_trichotomy i N with hi | rfl | hi
  · cases c <;> simp [hi, show N ≠ i by omega]
  · cases c <;> simp [show i ∉ T from fun hm => lt_irrefl i (hT i hm)]
  · cases c <;> simp [show ¬ i < N by omega, show i ≠ N by omega, show N ≠ i by omega,
      show i ∉ T from fun hm => absurd (hT i hm) (by omega)]

/-- `unitWord` is the packed dense row of `x_p = b`. -/
theorem unitWord_eq {N p : ℕ} (hp : p < N) (b : Bool) :
    unitWord N p b = rowWord (toDenseRow N {p} b) := by
  rw [← maskOf_or_rhs (T := {p}) (fun j hj => Finset.mem_singleton.1 hj ▸ hp) b]
  simp [unitWord, maskOf]

/-- The packed row of the equation word `e`, if it is alive: the word below its alive flag. -/
@[expose] def eqnAuxRow (N : ℕ) (P : PackedState) (e : ℕ) : Option ℕ :=
  if (P.eqnRows.getD e 0).testBit (N + 1) then some (P.eqnRows.getD e 0 % 2 ^ (N + 1)) else none

/-- The packed row `x_p = val p` of the name `p`, if it is a parameter. -/
@[expose] def paramAuxRow (N : ℕ) (P : PackedState) (val : ℕ → Bool) (p : ℕ) : Option ℕ :=
  if P.params.testBit p then some (unitWord N p (val p)) else none

/-- The packed rows of the system queried by `evaluateAux S a val`, at width `N`: the alive
equation words below their alive flag (`eqnAuxRow`), the rows `x_p = val p` of the parameters
(`paramAuxRow`), and `x_a = 0`. -/
@[expose] def auxWords (N E a : ℕ) (P : PackedState) (val : ℕ → Bool) : List ℕ :=
  (List.range E).filterMap (eqnAuxRow N P) ++ (List.range N).filterMap (paramAuxRow N P val) ++
    [unitWord N a false]

/-- `evaluateAux` on the packed state: `false` exactly when the packed elimination
(`XORSATDense.cols`) of `auxWords` leaves no row `0 = 1`. -/
@[expose] def pEvaluateAux (N E a : ℕ) (P : PackedState) (val : ℕ → Bool) : Bool :=
  !(cols (auxWords N E a P val) N).all (fun x => !x.testBit N)

/-- `findAffineRep` on the packed state: the constant, and the mask of the parameters `y` whose
unit assignment changes the value. -/
@[expose] def pFindAffineRep (N E a : ℕ) (P : PackedState) : Bool × ℕ :=
  let c := pEvaluateAux N E a P (fun _ => false)
  (c, (((List.range N).filter fun y =>
    P.params.testBit y && (pEvaluateAux N E a P (fun j => j == y) != c)).map (2 ^ ·)).sum)

/-- A sum of the powers `2 ^ i` over the indices `i < j` that pass a test is below `2 ^ j`. -/
theorem sum_map_two_pow_filter_range_lt (j : ℕ) (q : ℕ → Bool) :
    (((List.range j).filter q).map (2 ^ ·)).sum < 2 ^ j := by
  rw [← List.sum_toFinset (fun i => 2 ^ i) (List.nodup_range.filter _)]
  exact maskOf_lt fun i hi => List.mem_range.1 (List.mem_of_mem_filter (List.mem_toFinset.1 hi))

/-- The mask of `pFindAffineRep` is below `2 ^ N`. -/
theorem pFindAffineRep_snd_lt (N E a : ℕ) (P : PackedState) :
    (pFindAffineRep N E a P).2 < 2 ^ N := by
  dsimp only [pFindAffineRep]
  exact sum_map_two_pow_filter_range_lt N _

/-! ### Correctness of the oracle -/

/-- The rows of `auxWords` as dense rows, in the same order. -/
private def auxRows (N E a : ℕ) (S : State n) (val : ℕ → Bool) : System :=
  (List.range E).filterMap (fun e => if e ∈ S.eqns then
      some (toDenseRow N (S.eqn e).terms (S.eqn e).rhs) else none) ++
    (List.range N).filterMap (fun p => if p ∈ S.params then some (toDenseRow N {p} (val p))
      else none) ++
    [toDenseRow N {a} false]

private theorem forall_mem_filterMap_ite {α β : Type*} (l : List α) (q : α → Prop)
    [DecidablePred q] (g : α → β) (R : β → Prop) :
    (∀ r ∈ l.filterMap (fun x => if q x then some (g x) else none), R r) ↔
      ∀ x ∈ l, q x → R (g x) := by
  simp only [List.mem_filterMap]
  refine ⟨fun H x hx hq => H _ ⟨x, hx, by simp [hq]⟩, fun H _ ⟨x, hx, hr⟩ => ?_⟩
  by_cases hq : q x <;> simp only [hq, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hr
  exact hr ▸ H x hx hq

private theorem width_auxRows (N E a : ℕ) (S : State n) (val : ℕ → Bool) :
    Width N (auxRows N E a S val) := by
  simp only [Width, auxRows, List.forall_mem_append, List.forall_mem_singleton,
    forall_mem_filterMap_ite]
  exact ⟨⟨fun _ _ _ => by simp [toDenseRow], fun _ _ _ => by simp [toDenseRow]⟩,
    by simp [toDenseRow]⟩

private theorem holds_auxRows_iff {N E : ℕ} {S : State n} (hB : Bounded N S)
    (hE : ∀ e ∈ S.eqns, e < E) (hp : ∀ p ∈ S.params, p < N) {a : ℕ} (ha : a < N)
    (val v : ℕ → Bool) :
    Holds (auxRows N E a S val) ((List.range N).map v) ↔
      S.EqnsHold v ∧ (∀ p ∈ S.params, v p = val p) ∧ v a = false := by
  simp only [Holds, auxRows, List.forall_mem_append, List.forall_mem_singleton,
    forall_mem_filterMap_ite, and_assoc, List.mem_range]
  have hdot {T : Finset ℕ} {c : Bool} (hT : ∀ i ∈ T, i < N) :
      BitString.listDot (toDenseRow N T c).coeffs ((List.range N).map v) = (toDenseRow N T c).rhs ↔
        (∑ i ∈ T, v i) = c :=
    congrArg (· = c) (dot_toDenseRow hT c v) ▸ Iff.rfl
  have hsing {q : ℕ} (hq : q < N) (c : Bool) :=
    Finset.sum_singleton v q ▸ hdot (c := c) (T := {q}) fun _ hi => Finset.mem_singleton.1 hi ▸ hq
  exact and_congr
    ⟨fun H e he => (hdot (hB.terms e he)).1 (H e (hE e he) he),
      fun H e _ he => (hdot (hB.terms e he)).2 (H e he)⟩
    (and_congr
      ⟨fun H q hq => (hsing (hp q hq) _).1 (H q (hp q hq) hq),
        fun H q _ hq => (hsing (hp q hq) _).2 (H q hq)⟩
      (hsing ha false))

private theorem satisfiable_auxRows_iff {N E : ℕ} {S : State n} (hB : Bounded N S)
    (hE : ∀ e ∈ S.eqns, e < E) (hp : ∀ p ∈ S.params, p < N) {a : ℕ} (ha : a < N)
    (val : ℕ → Bool) :
    Satisfiable N (auxRows N E a S val) ↔
      ∃ v, S.EqnsHold v ∧ (∀ p ∈ S.params, v p = val p) ∧ v a = false := by
  refine ⟨fun ⟨l, hl, hH⟩ => ⟨fun i => l.getD i false, ?_⟩,
    fun ⟨v, hv⟩ => ⟨_, by simp, (holds_auxRows_iff hB hE hp ha val v).2 hv⟩⟩
  have hl' : ((List.range N).map fun i => l.getD i false) = l :=
    List.ext_getElem (by simp [hl]) fun i _ h₂ => by simp [h₂]
  rwa [← holds_auxRows_iff hB hE hp ha, hl']

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

private theorem auxWords_eq (h : Rep N E P S) {a : ℕ} (ha : a < N)
    (val : ℕ → Bool) : auxWords N E a P val = (auxRows N E a S val).map rowWord := by
  unfold auxWords auxRows eqnAuxRow paramAuxRow
  rw [List.map_append, List.map_append, List.map_filterMap, List.map_filterMap,
    List.map_singleton, unitWord_eq ha]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) rfl
  · refine List.filterMap_congr rfl fun e he => ?_
    rw [h.eqnRow_alive e (List.mem_range.1 he)]
    by_cases hm : e ∈ S.eqns
    · rw [h.eqnRow e hm, eqnWord_mod]
      simp [hm]
    · simp [hm]
  · refine List.filterMap_congr rfl fun p hp => ?_
    by_cases hm : p ∈ S.params <;> simp [h.testBit_params, hm, unitWord_eq (List.mem_range.1 hp)]

/-- **The packed oracle.** On a bounded well-formed represented state, `pEvaluateAux` is
`evaluateAux` at every auxiliary variable and every parameter assignment. -/
theorem pEvaluateAux_eq (h : Rep N E P S) (hB : Bounded N S) (hwf : S.WellFormed) {a : ℕ}
    (ha : a ∈ S.aux) (val : ℕ → Bool) : pEvaluateAux N E a P val = evaluateAux S a val := by
  have haN := h.lt_of_mem_aux ha
  obtain ⟨w, hw, hweq⟩ := hwf.solvable val
  have hd := decide_eq_cols ⟨N, auxRows N E a S val⟩ (width_auxRows N E a S val)
  rw [evaluateAux_eq hwf ha hw hweq, pEvaluateAux, h.auxWords_eq haN, ← hd, Bool.eq_iff_iff,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Cslib.Complexity.XORSAT.Dense.decide_eq_true_iff,
    and_iff_right (width_auxRows N E a S val),
    satisfiable_auxRows_iff hB (fun _ he => Finset.mem_range.1 (h.eqns he))
      (fun _ => h.lt_of_mem_params) haN]
  exact ⟨fun H => Bool.eq_true_of_not_eq_false fun hwa => H ⟨w, hweq, hw, hwa⟩,
    fun hwa ⟨v, hv, hvp, hva⟩ => by
      have := hwf.unique w v (fun j hj => (hw j hj).trans (hvp j hj).symm) hweq hv a ha
      simp [hwa, hva] at this⟩

/-- **The packed affine representation.** On a bounded well-formed represented state,
`pFindAffineRep` is `findAffineRep` at every auxiliary variable, with the representation set as
its mask. -/
theorem pFindAffineRep_eq (h : Rep N E P S) (hB : Bounded N S) (hwf : S.WellFormed) {a : ℕ}
    (ha : a ∈ S.aux) :
    pFindAffineRep N E a P = ((findAffineRep S a).1, maskOf (findAffineRep S a).2) := by
  simp only [pFindAffineRep, findAffineRep, h.pEvaluateAux_eq hB hwf ha]
  refine Prod.ext rfl ((List.nodup_range.filter _).sum_map_eq_sum_of_mem_iff fun y => ?_)
  simp only [List.mem_filter, List.mem_range, Finset.mem_filter, h.params,
    testBit_maskOf, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, hy, hne⟩ => ⟨hy, hne⟩, fun ⟨hy, hne⟩ => ⟨h.lt_of_mem_params hy, hy, hne⟩⟩

end Rep

/-! ### Unit deletion -/

/-- The substitution word of the affine reparameterisation of `x` by `Q = c + ∑ T`, from the
constant `c` and the mask of `T`: for `T` and `Q` below `N`, the packed row of
`c + ∑ (T \ {x}) Δ {Q}` (`swapWord_eq`). -/
@[expose] def swapWord (N x Q : ℕ) (rep : Bool × ℕ) : ℕ :=
  (clearBit rep.2 x ^^^ 2 ^ Q) ||| (if rep.1 then 2 ^ N else 0)

/-- On a constant `c` and the mask of a set `T` of names below `N`, and for `Q` below `N`,
`swapWord` is the packed dense row with terms `(T \ {x}) ∆ {Q}` and right-hand side `c` (the word
that `Rep.swap` takes). -/
theorem swapWord_eq {N x Q : ℕ} {T : Finset ℕ} (hT : ∀ j ∈ T, j < N) (hQ : Q < N) (c : Bool) :
    swapWord N x Q (c, maskOf T) = rowWord (toDenseRow N (symmDiff (T.erase x) {Q}) c) := by
  have hsymm : ∀ j ∈ symmDiff (T.erase x) {Q}, j < N := fun j hj =>
    (Finset.mem_symmDiff.1 hj).elim (fun h => hT j (Finset.mem_of_mem_erase h.1))
      fun h => Finset.mem_singleton.1 h.1 ▸ hQ
  rw [swapWord, ← maskOf_erase, ← maskOf_or_rhs hsymm c]
  refine congrArg (· ||| _) (Nat.eq_of_testBit_eq fun i => ?_)
  rw [Nat.testBit_xor, testBit_maskOf, testBit_maskOf, Nat.testBit_two_pow]
  rcases eq_or_ne Q i with rfl | hQi
  · by_cases h1 : Q ∈ T.erase x <;> simp [h1, Finset.mem_symmDiff]
  · by_cases h1 : i ∈ T.erase x <;> simp [h1, hQi, hQi.symm, Finset.mem_symmDiff]

/-- `unitDelete` on the packed state: swap `x` with the least auxiliary variable whose packed
representation mask has bit `x`, then drop the equation `e` and `x`. -/
@[expose] def pUnitDelete (N E x e : ℕ) (P : PackedState) : PackedState :=
  match (List.range N).find? (fun Q => P.aux.testBit Q && (pFindAffineRep N E Q P).2.testBit x)
    with
  | some Q => (P.swap x Q (swapWord N x Q (pFindAffineRep N E Q P))).dropEqn e x
  | none => P

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

private theorem rep_lt (h : Rep N E P S) (hwf : S.WellFormed) {Q : ℕ} (hQ : Q ∈ S.aux) :
    ∀ j ∈ (findAffineRep S Q).2, j < N := fun _ hj =>
  h.lt_of_mem_params ((findAffineRep_spec hwf hQ).1 hj)

/-- **Unit deletion.** On a bounded well-formed represented state, for `x` below `N`, the packed
unit deletion represents `unitDelete`. -/
theorem unitDelete (h : Rep N E P S) (hB : Bounded N S) (hwf : S.WellFormed) {x : ℕ} (hx : x < N)
    (e : ℕ) :
    Rep N E (pUnitDelete N E x e P)
      (Cslib.Circuits.Boolean.AffineDisperser4n.unitDelete S x e) := by
  have hfind : (List.range N).find?
      (fun Q => P.aux.testBit Q && (pFindAffineRep N E Q P).2.testBit x) =
      (S.aux.sort (· ≤ ·)).find? (fun Q => decide (x ∈ (findAffineRep S Q).2)) := by
    rw [find?_sort_eq_find?_range (N := N) fun _ => h.lt_of_mem_aux, ← h.aux]
    refine List.find?_congr rfl fun Q _ => ?_
    by_cases hQ : Q ∈ S.aux
    · simp [h.testBit_aux, hQ, h.pFindAffineRep_eq hB hwf hQ]
    · simp [h.testBit_aux, hQ]
  unfold pUnitDelete Cslib.Circuits.Boolean.AffineDisperser4n.unitDelete
  rw [hfind]
  rcases hQ : (S.aux.sort (· ≤ ·)).find? (fun Q => decide (x ∈ (findAffineRep S Q).2)) with _ | Q
  · exact h
  · have hQaux : Q ∈ S.aux := (Finset.mem_sort _).1 (List.mem_of_find?_eq_some hQ)
    dsimp only
    rw [h.pFindAffineRep_eq hB hwf hQaux, swapWord_eq (h.rep_lt hwf hQaux) (h.lt_of_mem_aux hQaux)]
    exact (h.swap hx (h.lt_of_mem_aux hQaux) (h.rep_lt hwf hQaux) _).dropEqn e x

/-- **`(D4)`.** The packed unit deletion of `x` below `N` represents `applyStep` of
`.deleteUnitParam x e`. -/
theorem applyStep_deleteUnitParam (h : Rep N E P S) (hS : S.Valid f) {x : ℕ} (hx : x < N)
    (e : ℕ) : Rep N E (pUnitDelete N E x e P) (applyStep S (.deleteUnitParam x e)) :=
  h.unitDelete (h.bounded hS) hS.wf hx e

end Rep

/-! ### Swapping an auxiliary argument of the minimal gate -/

/-- `auxArgs` on a gate row: an auxiliary argument with the other argument, read off the
argument codes and the auxiliary mask. -/
@[expose] def pAuxArgs (P : PackedState) (r : GateRow) : Option (ℕ × ℕ) :=
  if 2 ≤ r.left ∧ 2 ≤ r.right then
    if P.aux.testBit (r.left - 2) then some (r.left - 2, r.right - 2)
    else if P.aux.testBit (r.right - 2) then some (r.right - 2, r.left - 2)
    else none
  else none

/-- `State.Paired` on the packed state: some pair record names `y`, that is, does not avoid it
(`pairAvoids`). -/
@[expose] def pPaired (P : PackedState) (y : ℕ) : Bool :=
  P.pairs.any fun c => !pairAvoids y c

/-- The `.swapAuxIn G` step on the packed state, with `(c, T)` the packed representation of the
auxiliary argument `a` of `G` and `b` its other argument: if `T ⊆ {b}`, delete `G` as its literal
after substituting the representation of `a`; otherwise swap `a` with the least unpaired parameter
of `T` other than `b`, if there is one. -/
@[expose] def pSwapAuxIn (N E G : ℕ) (P : PackedState) : PackedState :=
  match pAuxArgs P (P.gateRows.getD G ⟨0, 0, 0⟩) with
  | some (a, b) =>
    let rep := pFindAffineRep N E a P
    if clearBit rep.2 b = 0 then
      let la := if rep.2 = 0 then rep.1.toNat else b + 2
      let ln := if rep.2 = 0 then 0 else rep.1.toNat
      let lit := rowLit (substRow a la ln (P.gateRows.getD G ⟨0, 0, 0⟩))
      P.deleteGate N G lit.1 lit.2
    else
      match (List.range N).find? (fun y => rep.2.testBit y && (y != b) && P.params.testBit y &&
          !pPaired P y) with
      | some y => P.swap y a (swapWord N y a rep)
      | none => P
  | none => P

/-- The mask of a set is zero exactly when the set is empty. -/
theorem maskOf_eq_zero_iff (s : Finset ℕ) : maskOf s = 0 ↔ s = ∅ := by
  rw [maskOf, Finset.sum_eq_zero_iff, ← Finset.not_nonempty_iff_eq_empty]
  exact ⟨fun H ⟨i, hi⟩ => pow_ne_zero i two_ne_zero (H i hi),
    fun H i hi => absurd ⟨i, hi⟩ H⟩

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- The packed auxiliary arguments of a gate are `auxArgs`. -/
theorem pAuxArgs_eq (h : Rep N E P S) (g : Gate) : pAuxArgs P (rowOf g) = auxArgs S g := by
  rcases g with ⟨op, b | u, r⟩
  · simp [pAuxArgs, auxArgs, rowOf, argCode, Nat.not_le.2 b.toNat_lt]
  rcases r with c | v
  · simp [pAuxArgs, auxArgs, rowOf, argCode, Nat.not_le.2 c.toNat_lt]
  simp only [pAuxArgs, auxArgs, rowOf, argCode, le_add_iff_nonneg_left, zero_le, and_self,
    ↓reduceIte, Nat.add_sub_cancel, h.testBit_aux]
  by_cases hu : u ∈ S.aux <;> by_cases hv : v ∈ S.aux <;> simp [hu, hv]

/-- The packed pairing test is `State.Paired`. -/
theorem pPaired_eq (h : Rep N E P S) (y : ℕ) : pPaired P y = decide (S.Paired y) := by
  obtain ⟨l, -, hS, hP⟩ := h.pairs
  rw [pPaired, hP, List.any_map, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  simp only [Function.comp_apply, pairAvoids, pairCode_fst_div, pairCode_snd_div, bne,
    Bool.not_and, Bool.not_not, Bool.or_eq_true, beq_iff_eq]
  exact ⟨fun ⟨pr, hpr, hc⟩ => ⟨pr, hS ▸ List.mem_toFinset.2 hpr, hc⟩,
    fun ⟨pr, hpr, hc⟩ => ⟨pr, List.mem_toFinset.1 (hS ▸ hpr), hc⟩⟩

/-- **Swapping an auxiliary argument.** On a valid represented state, for a gate `G` of the
state, the packed `.swapAuxIn` step represents `applyStep` of `.swapAuxIn G`. -/
theorem applyStep_swapAuxIn (h : Rep N E P S) (hS : S.Valid f) {G : ℕ} (hG : G ∈ S.gates) :
    Rep N E (pSwapAuxIn N E G P) (applyStep S (.swapAuxIn G)) := by
  have hB := h.bounded hS
  have hrow := h.gateRow G hG
  simp only [pSwapAuxIn, applyStep, hrow, h.pAuxArgs_eq]
  rcases hargs : auxArgs S (S.gate G) with _ | ⟨a, b⟩
  · exact h
  · obtain ⟨ha, hra, hrb⟩ : a ∈ S.aux ∧ (S.gate G).Reads a ∧ (S.gate G).Reads b := by
      rcases hg : S.gate G with ⟨op, _ | u, _ | v⟩ <;>
        simp only [auxArgs, hg, reduceCtorEq] at hargs
      split_ifs at hargs with hu hv <;> cases hargs
      · exact ⟨hu, .inl rfl, .inr rfl⟩
      · exact ⟨hv, .inr rfl, .inl rfl⟩
    have haN := hB.reads G hG a hra
    have hbN := hB.reads G hG b hrb
    have hT := h.rep_lt hS.wf ha
    simp only [h.pFindAffineRep_eq hB hS.wf ha]
    set c := (findAffineRep S a).1
    set T := (findAffineRep S a).2
    have hsub : clearBit (maskOf T) b = 0 ↔ T ⊆ {b} := by
      rw [← maskOf_erase, maskOf_eq_zero_iff, Finset.erase_eq_empty_iff,
        Finset.subset_singleton_iff]
    by_cases hTb : T ⊆ {b}
    · rw [ite_eq_left (hsub.2 hTb), ite_eq_left hTb]
      set ℓ : Lit := if T = ∅ then Lit.const c else ⟨.node b, c⟩
      have hℓ : (if maskOf T = 0 then c.toNat else b + 2) = argCode ℓ.arg ∧
          (if maskOf T = 0 then 0 else c.toNat) = ℓ.neg.toNat ∧ ∀ y, ℓ.Reads y → y < N := by
        by_cases hT0 : T = ∅ <;>
          simp [ℓ, hT0, maskOf_eq_zero_iff, Lit.const, argCode, Lit.Reads, hbN]
      rw [hℓ.1, hℓ.2.1, substRow_rowOf, rowLit_rowOf]
      exact h.deleteGate hB (h.lt_of_mem_gates hG) fun y hy =>
        (Gate.reads_of_reads_subst (Gate.reads_of_lit_reads hy)).elim
          (hB.reads G hG y) fun hy' => hℓ.2.2 y hy'.2
    · rw [ite_eq_right (mt hsub.1 hTb), ite_eq_right hTb]
      have hfind : (List.range N).find? (fun y => (maskOf T).testBit y && (y != b) &&
          P.params.testBit y && !pPaired P y) =
          (T.sort (· ≤ ·)).find? (fun y => decide (y ≠ b ∧ y ∈ S.unpaired)) := by
        rw [find?_sort_eq_find?_range (N := N) hT]
        refine List.find?_congr rfl fun y _ => ?_
        by_cases hyT : y ∈ T
        · by_cases hyb : y = b <;>
            simp [h.testBit_params, h.pPaired_eq, hyT, hyb, (findAffineRep_spec hS.wf ha).1 hyT,
              State.unpaired]
        · simp [hyT]
      rw [hfind]
      rcases hy : (T.sort (· ≤ ·)).find? (fun y => decide (y ≠ b ∧ y ∈ S.unpaired)) with _ | y
      · exact h
      · dsimp only
        exact (swapWord_eq hT haN c).symm ▸
          h.swap (hT y ((Finset.mem_sort _).1 (List.mem_of_find?_eq_some hy))) haN hT c

end Rep

end Cslib.Algorithms.WordRAM.Refuter4n
