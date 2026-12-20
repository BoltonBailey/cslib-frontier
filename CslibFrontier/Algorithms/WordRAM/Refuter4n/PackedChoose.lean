/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply

/-!
# The packed step choice of the `4n - 9d` refuter

`pChooseStep?` chooses the step of the refuter (`chooseStep?`,
`Cslib.Circuits.Boolean.AffineDisperser4n`) on the packed state `PackedState`. On a valid
represented state it returns the choice of `chooseStep?` (`Rep.pChooseStep?_eq`). This is the pure
layer of the choice program of issue `#4322` (Milestone 4); no program and no running time is
claimed here.

The searches of `chooseStep?` quantify over children, degrees and pairs inside their tests. Here
they are flat: a few masks are computed first, by one fold over the gate rows, one over the
equation words and one over the pair records, and then every search is an ascending scan whose
test reads a row or a word and the masks (two scans one after the other for `(D4)`: the name,
then its equation).

* **Degree masks.** `degFold` folds a list of masks, one per constraint, into the names that occur
  in at least one and in at least two of them (`testBit_degFold`). With the mask of the names read
  by a gate (`gateMask`) and the word of an alive equation (`eqnMask`), this gives the names read
  by some gate, the names in some equation, and the names of degree exactly one (`pDegOne`).
* **Pair masks.** `pPairMasks` folds the pair records into the mask of the paired names and the
  mask of the first members whose pair shares a child (`pSharesGate`, `pSharesEqn`).
* **Scans.** `lowBit?` is the least set bit of a word below `N`. `(D2)` and Cases 2, 3 and 4 are
  the least bits of the words `pDeadMask`, `pDegPairMask`, `pShareMask` and `pInSystemMask`;
  `(D4)` (`pFindD4`) is the least bit of `pUnitMask`, then the least alive equation with that
  name; `(D1)` (`pFindD1`), `(D3)` (`pFindD3`), the movable gate (`pFindMovable`) and Case 5a
  (`pFindAndOnPair`) test a row or a word; the minimal gate is the least bit of the gate mask.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.codeBit`, `codeIn`, `andNot`, `lowBit?`: the bit of an
  argument code, membership of an argument code in a mask, mask difference and the least bit.
* `Cslib.Algorithms.WordRAM.Refuter4n.gateMask`, `eqnMask`, `degStep`, `degFold`, `pGateDeg`,
  `pEqnDeg`, `pDegOne`: the degree masks.
* `Cslib.Algorithms.WordRAM.Refuter4n.pSharesGate`, `pSharesEqn`, `pairStep`, `pPairMasks`: the
  pair masks.
* `Cslib.Algorithms.WordRAM.Refuter4n.pDeadMask`, `atMostTwo`, `pFindD3`, `pUnitMask`, `pFindD4`,
  `rowAffine`, `rowMovable`, `pFindMovable`, `pDegPairMask`, `pShareMask`, `pInSystemMask`,
  `rowAndOnPair`, `pFindAndOnPair`, `rowAuxIn`: the searches.
* `Cslib.Algorithms.WordRAM.Refuter4n.pChooseMin`, `pChooseAndOnPair`, `pChooseInSystem`,
  `pChooseShare`, `pChooseDegPair`, `pChooseMovable`, `pChooseD4`, `pChooseD3`, `pChooseD2`,
  `pChooseD1`, `pChooseStep?`: the choice, one definition per search, each falling through to the
  next.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.testBit_codeBit`, `codeIn_maskOf_argCode`,
  `testBit_andNot`, `testBit_gateMask`, `testBit_eqnMask`, `testBit_degFold`, `testBit_pDegOne`,
  `testBit_pPairMasks_fst`, `testBit_pPairMasks_snd`: the bits of the masks, with no hypothesis on
  the packed state.
* `Cslib.Algorithms.WordRAM.Refuter4n.gateMask_eq_mul`, `eqnMask_eq_mul`: the two masks as a bit
  times a word, the form in which a program computes them.
* `Cslib.Algorithms.WordRAM.Refuter4n.codeBit_lt`, `andNot_lt`, `gateMask_lt`, `eqnMask_le`,
  `foldl_degStep_lt`, `foldl_pairStep_lt`: the masks stay within the bit range of their inputs;
  `lowBit?_lt`: the least bit below `N` is below `N`.
* `Cslib.Algorithms.WordRAM.Refuter4n.atMostTwo_maskOf`: clearing the lowest bit twice tests for
  at most two elements.
* `Cslib.Algorithms.WordRAM.Refuter4n.rowAffine_rowOf`: the affine test on a truth table.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.pFindD2_eq`, `Rep.pFindD3_eq`, `Rep.pFindD4_eq`,
  `Rep.pFindMovable_eq`, `Rep.pFindDegeneratePair_eq`, `Rep.pFindPartnersShareChild_eq`,
  `Rep.pFindPairInSystem_eq`, `Rep.pFindAndOnPair_eq`: on a valid represented state, each packed
  search is the search of the refuter.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.andOnPair_body`: the Case 5a test of the refuter at one
  gate is the row test `rowAndOnPair` on its row.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.pChooseStep?_eq`: on a valid represented state,
  `pChooseStep?` is `chooseStep?`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Finset
open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-! ### Word primitives -/

/-- The bit of the name of an argument code: `2 ^ i` for the code `i + 2` of a node, `0` for the
code of a constant. -/
@[expose] def codeBit (c : ℕ) : ℕ :=
  (1 <<< c) >>> 2

/-- Bit `i` of `codeBit c` says that `c` is the code of the node `i`. -/
theorem testBit_codeBit (c i : ℕ) : (codeBit c).testBit i = decide (c = i + 2) := by
  rw [codeBit, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow]
  exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩

/-- The bit of an argument code below `N + 2` is below `2 ^ N`. -/
theorem codeBit_lt {N c : ℕ} (hc : c < N + 2) : codeBit c < 2 ^ N := by
  rw [codeBit, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide),
    ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) hc

/-- Whether the argument code `c` is the code of a node in the mask `m`. -/
@[expose] def codeIn (m c : ℕ) : Bool :=
  (m <<< 2).testBit c

/-- `codeIn` on the code of an argument: a node of the set. -/
theorem codeIn_maskOf_argCode (s : Finset ℕ) (a : Arg) :
    codeIn (maskOf s) (argCode a) = decide (∃ i ∈ s, a = .node i) := by
  rw [codeIn, Nat.testBit_shiftLeft, testBit_maskOf]
  rcases a with (_ | _) | i <;> simp [argCode]

/-- The bits of `x` that are not bits of `y`. -/
@[expose] def andNot (x y : ℕ) : ℕ :=
  x ^^^ (x &&& y)

/-- Bit `i` of `andNot x y`. -/
theorem testBit_andNot (x y i : ℕ) :
    (andNot x y).testBit i = (x.testBit i && !y.testBit i) := by
  rw [andNot, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-- The difference of a word below `2 ^ k` is below `2 ^ k`. -/
theorem andNot_lt {k x : ℕ} (y : ℕ) (hx : x < 2 ^ k) : andNot x y < 2 ^ k :=
  Nat.xor_lt_two_pow hx (lt_of_le_of_lt Nat.and_le_left hx)

/-- The least bit of `W` below `N`. -/
@[expose] def lowBit? (N W : ℕ) : Option ℕ :=
  (List.range N).find? fun i => W.testBit i

/-- The least bit below `N` is below `N`. -/
theorem lowBit?_lt {N W j : ℕ} (h : lowBit? N W = some j) : j < N :=
  List.mem_range.1 (List.mem_of_find?_eq_some h)

/-! ### Degree masks -/

/-- The names read by the gate `J`, as a mask; `0` if `J` is not a gate. -/
@[expose] def gateMask (P : PackedState) (J : ℕ) : ℕ :=
  if P.gates.testBit J then
    codeBit (P.gateRows.getD J ⟨0, 0, 0⟩).left ||| codeBit (P.gateRows.getD J ⟨0, 0, 0⟩).right
  else 0

/-- Bit `i` of `gateMask P J`: `J` is a gate whose row reads `i`. -/
theorem testBit_gateMask (P : PackedState) (J i : ℕ) :
    (gateMask P J).testBit i = (P.gates.testBit J && rowReads (P.gateRows.getD J ⟨0, 0, 0⟩) i) := by
  by_cases h : P.gates.testBit J <;> simp [gateMask, h, Nat.testBit_or, testBit_codeBit, rowReads]

/-- The mask of a gate whose row is within range is below `2 ^ N`. -/
theorem gateMask_lt {N : ℕ} {P : PackedState} {J : ℕ}
    (hl : (P.gateRows.getD J ⟨0, 0, 0⟩).left < N + 2)
    (hr : (P.gateRows.getD J ⟨0, 0, 0⟩).right < N + 2) : gateMask P J < 2 ^ N := by
  by_cases h : P.gates.testBit J
  · simpa [gateMask, h] using Nat.or_lt_two_pow (codeBit_lt hl) (codeBit_lt hr)
  · simp [gateMask, h]

/-- As a number, `gateMask` is the gate bit times the mask of the row. -/
theorem gateMask_eq_mul (P : PackedState) (J : ℕ) :
    gateMask P J = (P.gates.testBit J).toNat *
      (codeBit (P.gateRows.getD J ⟨0, 0, 0⟩).left |||
        codeBit (P.gateRows.getD J ⟨0, 0, 0⟩).right) := by
  unfold gateMask
  cases P.gates.testBit J <;> simp

/-- The word of the equation `e` if it is alive, else `0`. -/
@[expose] def eqnMask (N : ℕ) (P : PackedState) (e : ℕ) : ℕ :=
  if (P.eqnRows.getD e 0).testBit (N + 1) then P.eqnRows.getD e 0 else 0

/-- Bit `i` of `eqnMask N P e`: `e` is alive and its word has bit `i`. -/
theorem testBit_eqnMask (N : ℕ) (P : PackedState) (e i : ℕ) :
    (eqnMask N P e).testBit i =
      ((P.eqnRows.getD e 0).testBit (N + 1) && (P.eqnRows.getD e 0).testBit i) := by
  cases h : (P.eqnRows.getD e 0).testBit (N + 1) <;>
    simp only [eqnMask, h, ↓reduceIte, Bool.true_and, Bool.false_and, Nat.zero_testBit,
      Bool.false_eq_true]

/-- As a number, `eqnMask` is the alive bit times the word. -/
theorem eqnMask_eq_mul (N : ℕ) (P : PackedState) (e : ℕ) :
    eqnMask N P e = ((P.eqnRows.getD e 0).testBit (N + 1)).toNat * P.eqnRows.getD e 0 := by
  unfold eqnMask
  cases (P.eqnRows.getD e 0).testBit (N + 1) <;> simp

/-- `eqnMask` is at most the word. -/
theorem eqnMask_le (N : ℕ) (P : PackedState) (e : ℕ) : eqnMask N P e ≤ P.eqnRows.getD e 0 := by
  unfold eqnMask
  split_ifs <;> omega

/-- One step of the degree fold: `a.1` holds the names seen at least once, `a.2` the names seen
at least twice. -/
@[expose] def degStep (a : ℕ × ℕ) (m : ℕ) : ℕ × ℕ :=
  (a.1 ||| m, a.2 ||| (a.1 &&& m))

/-- The names in at least one and in at least two masks of the list. -/
@[expose] def degFold (ms : List ℕ) : ℕ × ℕ :=
  ms.foldl degStep (0, 0)

private theorem testBit_foldl_degStep (ms : List ℕ) (a : ℕ × ℕ) (i : ℕ) :
    (ms.foldl degStep a).1.testBit i =
        (a.1.testBit i || decide (0 < ms.countP (·.testBit i))) ∧
      (ms.foldl degStep a).2.testBit i =
        (a.2.testBit i || (a.1.testBit i && decide (0 < ms.countP (·.testBit i))) ||
          decide (2 ≤ ms.countP (·.testBit i))) := by
  induction ms generalizing a with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨h₁, h₂⟩ := ih (degStep a m)
    rw [List.foldl_cons, h₁, h₂, List.countP_cons]
    simp only [degStep, Nat.testBit_or, Nat.testBit_and]
    generalize ms.countP (·.testBit i) = c
    cases m.testBit i
    · simp
    · rcases c with _ | _ | c <;> cases a.1.testBit i <;> cases a.2.testBit i <;> simp

/-- **The degree fold.** Bit `i` of the first mask says that some mask of the list has bit `i`;
bit `i` of the second that at least two have it. -/
theorem testBit_degFold (ms : List ℕ) (i : ℕ) :
    (degFold ms).1.testBit i = decide (0 < ms.countP (·.testBit i)) ∧
      (degFold ms).2.testBit i = decide (2 ≤ ms.countP (·.testBit i)) := by
  simpa [degFold] using testBit_foldl_degStep ms (0, 0) i

/-- The degree fold from masks below `2 ^ k` stays below `2 ^ k`. -/
theorem foldl_degStep_lt {k : ℕ} (ms : List ℕ) (a : ℕ × ℕ) (h₁ : a.1 < 2 ^ k)
    (h₂ : a.2 < 2 ^ k) (hms : ∀ m ∈ ms, m < 2 ^ k) :
    (ms.foldl degStep a).1 < 2 ^ k ∧ (ms.foldl degStep a).2 < 2 ^ k := by
  induction ms generalizing a with
  | nil => exact ⟨h₁, h₂⟩
  | cons m ms ih =>
    have hm := hms m List.mem_cons_self
    exact ih _ (Nat.or_lt_two_pow h₁ hm) (Nat.or_lt_two_pow h₂ (Nat.and_lt_two_pow _ hm))
      fun _ h' => hms _ (List.mem_cons_of_mem _ h')

/-- The degree fold of the gates: the names read by a gate, and by at least two gates. -/
@[expose] def pGateDeg (N : ℕ) (P : PackedState) : ℕ × ℕ :=
  degFold ((List.range N).map (gateMask P))

/-- The degree fold of the equations: the bits of an alive equation word, and of at least two. -/
@[expose] def pEqnDeg (N E : ℕ) (P : PackedState) : ℕ × ℕ :=
  degFold ((List.range E).map (eqnMask N P))

/-- The names of degree exactly one. -/
@[expose] def pDegOne (N E : ℕ) (P : PackedState) : ℕ :=
  andNot ((pGateDeg N P).1 ||| (pEqnDeg N E P).1)
    ((pGateDeg N P).2 ||| (pEqnDeg N E P).2 ||| ((pGateDeg N P).1 &&& (pEqnDeg N E P).1))

private theorem length_filterMap_ite {α β : Type*} (l : List α) (q : α → Bool) (g : α → β) :
    (l.filterMap fun a => if q a then some (g a) else none).length = l.countP q := by
  rw [List.length_filterMap_eq_countP]
  exact List.countP_congr fun a _ => by cases q a <;> rfl

/-- Bit `p` of `pDegOne`: the packed children of `p` are exactly one. -/
theorem testBit_pDegOne (N E p : ℕ) (P : PackedState) :
    (pDegOne N E P).testBit p = decide ((pGetChildren N E p P).length = 1) := by
  obtain ⟨g₁, g₂⟩ := testBit_degFold ((List.range N).map (gateMask P)) p
  obtain ⟨e₁, e₂⟩ := testBit_degFold ((List.range E).map (eqnMask N P)) p
  rw [pDegOne, testBit_andNot, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
    pGateDeg, pEqnDeg, g₁, g₂, e₁, e₂, pGetChildren, List.length_append, length_filterMap_ite,
    length_filterMap_ite, List.countP_map, List.countP_map, Bool.eq_iff_iff]
  simp only [Function.comp_def, testBit_gateMask, testBit_eqnMask, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-! ### Pair masks -/

/-- The least gate whose row reads both `a` and `b`. -/
@[expose] def pSharesGate (N : ℕ) (P : PackedState) (a b : ℕ) : Option ℕ :=
  (List.range N).find? fun J => (gateMask P J).testBit a && (gateMask P J).testBit b

/-- The least alive equation whose word has the bits `a` and `b`. -/
@[expose] def pSharesEqn (N E : ℕ) (P : PackedState) (a b : ℕ) : Option ℕ :=
  (List.range E).find? fun e => (eqnMask N P e).testBit a && (eqnMask N P e).testBit b

/-- One step of the pair fold on the record `c`: its two names go into the paired mask `m.1`, and
its first name into `m.2` if the two names share a gate or an equation. -/
@[expose] def pairStep (N E : ℕ) (P : PackedState) (m : ℕ × ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (m.1 ||| 2 ^ (c.1 / 2) ||| 2 ^ (c.2 / 2),
    if (pSharesGate N P (c.1 / 2) (c.2 / 2)).isSome ||
        (pSharesEqn N E P (c.1 / 2) (c.2 / 2)).isSome then m.2 ||| 2 ^ (c.1 / 2) else m.2)

/-- The mask of the names in the pair records, and the mask of the first names of the records
whose two names share a gate or an equation. -/
@[expose] def pPairMasks (N E : ℕ) (P : PackedState) : ℕ × ℕ :=
  P.pairs.foldl (pairStep N E P) (0, 0)

private theorem testBit_foldl_pairStep (N E : ℕ) (P : PackedState) (l : List (ℕ × ℕ))
    (m : ℕ × ℕ) (y : ℕ) :
    (l.foldl (pairStep N E P) m).1.testBit y =
        (m.1.testBit y || l.any fun c => c.1 / 2 == y || c.2 / 2 == y) ∧
      (l.foldl (pairStep N E P) m).2.testBit y =
        (m.2.testBit y || l.any fun c => c.1 / 2 == y &&
          ((pSharesGate N P (c.1 / 2) (c.2 / 2)).isSome ||
            (pSharesEqn N E P (c.1 / 2) (c.2 / 2)).isSome)) := by
  induction l generalizing m with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h₁, h₂⟩ := ih (pairStep N E P m c)
    rw [List.foldl_cons, h₁, h₂]
    simp only [pairStep, List.any_cons, beq_eq_decide, Nat.testBit_or, Nat.testBit_two_pow]
    refine ⟨by simp [Bool.or_assoc], ?_⟩
    split_ifs with hs <;> simp [hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc]

/-- The pair fold over records below `2 N` stays below `2 ^ N`. -/
theorem foldl_pairStep_lt {N : ℕ} (K E : ℕ) (P : PackedState) (l : List (ℕ × ℕ)) (m : ℕ × ℕ)
    (h₁ : m.1 < 2 ^ N) (h₂ : m.2 < 2 ^ N) (hl : ∀ c ∈ l, c.1 < 2 * N ∧ c.2 < 2 * N) :
    (l.foldl (pairStep K E P) m).1 < 2 ^ N ∧ (l.foldl (pairStep K E P) m).2 < 2 ^ N := by
  induction l generalizing m with
  | nil => exact ⟨h₁, h₂⟩
  | cons c l ih =>
    obtain ⟨hc₁, hc₂⟩ := hl c List.mem_cons_self
    have p₁ := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : c.1 / 2 < N)
    have p₂ := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : c.2 / 2 < N)
    refine ih _ (Nat.or_lt_two_pow (Nat.or_lt_two_pow h₁ p₁) p₂) ?_
      fun _ h' => hl _ (List.mem_cons_of_mem _ h')
    dsimp only [pairStep]
    split_ifs
    · exact Nat.or_lt_two_pow h₂ p₁
    · exact h₂

/-- A bit of the first pair mask says whether the name is in a pair record (`pPaired`). -/
theorem testBit_pPairMasks_fst (N E : ℕ) (P : PackedState) (y : ℕ) :
    (pPairMasks N E P).1.testBit y = pPaired P y := by
  rw [pPairMasks, (testBit_foldl_pairStep N E P P.pairs (0, 0) y).1, pPaired]
  simp [pairAvoids, bne]

/-- A bit of the second pair mask says whether the name is the first name of a record whose two
names share a gate or an equation. -/
theorem testBit_pPairMasks_snd (N E : ℕ) (P : PackedState) (y : ℕ) :
    (pPairMasks N E P).2.testBit y = P.pairs.any fun c => c.1 / 2 == y &&
      ((pSharesGate N P (c.1 / 2) (c.2 / 2)).isSome ||
        (pSharesEqn N E P (c.1 / 2) (c.2 / 2)).isSome) := by
  simpa [pPairMasks] using (testBit_foldl_pairStep N E P P.pairs (0, 0) y).2

/-! ### The searches -/

/-- `(D2)`: the gates that no gate and not the output reads. -/
@[expose] def pDeadMask (N : ℕ) (P : PackedState) : ℕ :=
  andNot P.gates ((pGateDeg N P).1 ||| codeBit (P.out / 2))

/-- Whether clearing the lowest bit of a word twice leaves `0`. On the mask of a set this says
that the set has at most two elements (`atMostTwo_maskOf`). -/
@[expose] def atMostTwo (t : ℕ) : Bool :=
  (t &&& (t - 1)) &&& ((t &&& (t - 1)) - 1) == 0

/-- `(D3)`: the least alive equation with at most two terms. -/
@[expose] def pFindD3 (N E : ℕ) (P : PackedState) : Option ℕ :=
  (List.range E).find? fun e => (P.eqnRows.getD e 0).testBit (N + 1) &&
    atMostTwo (P.eqnRows.getD e 0 % 2 ^ N)

/-- `(D4)`: the unpaired parameters of degree one, in an equation, that the output does not
read. -/
@[expose] def pUnitMask (N E : ℕ) (P : PackedState) : ℕ :=
  andNot (P.params &&& pDegOne N E P &&& (pEqnDeg N E P).1)
    ((pPairMasks N E P).1 ||| codeBit (P.out / 2))

/-- `(D4)`: the least name of `pUnitMask` with the least alive equation containing it. -/
@[expose] def pFindD4 (N E : ℕ) (P : PackedState) : Option (ℕ × ℕ) :=
  (lowBit? N (pUnitMask N E P)).bind fun x =>
    ((List.range E).find? fun e => (eqnMask N P e).testBit x).map fun e => (x, e)

/-- Whether the truth table of a row is affine: the parity of its four bits is even. -/
@[expose] def rowAffine (r : GateRow) : Bool :=
  (r.tt ^^^ (r.tt >>> 1) ^^^ (r.tt >>> 2) ^^^ (r.tt >>> 3)) &&& 1 == 0

/-- Whether a row is an affine gate reading no gate. -/
@[expose] def rowMovable (P : PackedState) (r : GateRow) : Bool :=
  rowAffine r && !codeIn P.gates r.left && !codeIn P.gates r.right

/-- The least affine gate reading no gate. -/
@[expose] def pFindMovable (N : ℕ) (P : PackedState) : Option ℕ :=
  (List.range N).find? fun J => P.gates.testBit J && rowMovable P (P.gateRows.getD J ⟨0, 0, 0⟩)

/-- Case 2: the paired parameters of degree other than one. -/
@[expose] def pDegPairMask (N E : ℕ) (P : PackedState) : ℕ :=
  andNot (P.params &&& (pPairMasks N E P).1) (pDegOne N E P)

/-- Case 3: the parameters that are first members of a pair sharing a child. -/
@[expose] def pShareMask (N E : ℕ) (P : PackedState) : ℕ :=
  P.params &&& (pPairMasks N E P).2

/-- Case 4: the paired parameters in an equation. -/
@[expose] def pInSystemMask (N E : ℕ) (P : PackedState) : ℕ :=
  P.params &&& (pPairMasks N E P).1 &&& (pEqnDeg N E P).1

/-- Case 5a on a row: not affine, two distinct parameters as arguments, one of them in the mask
`paired`. -/
@[expose] def rowAndOnPair (P : PackedState) (paired : ℕ) (r : GateRow) : Bool :=
  !rowAffine r && codeIn P.params r.left && codeIn P.params r.right && (r.left != r.right) &&
    (paired.testBit (r.left - 2) || paired.testBit (r.right - 2))

/-- Case 5a: the least gate with `rowAndOnPair`, with its left argument if that is paired and its
right argument otherwise. -/
@[expose] def pFindAndOnPair (N : ℕ) (P : PackedState) (paired : ℕ) : Option (ℕ × ℕ) :=
  ((List.range N).find? fun G => P.gates.testBit G &&
    rowAndOnPair P paired (P.gateRows.getD G ⟨0, 0, 0⟩)).map fun G =>
      (G, if paired.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) then
        (P.gateRows.getD G ⟨0, 0, 0⟩).left - 2 else (P.gateRows.getD G ⟨0, 0, 0⟩).right - 2)

/-- Whether a row has an auxiliary argument. -/
@[expose] def rowAuxIn (P : PackedState) (r : GateRow) : Bool :=
  codeIn P.aux r.left || codeIn P.aux r.right

/-! ### The choice -/

/-- Case 5b on the minimal gate, for the output name `u`. -/
@[expose] def pChooseMin (N : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match lowBit? N P.gates with
  | some G =>
    if rowAuxIn P (P.gateRows.getD G ⟨0, 0, 0⟩) then some (.swapAuxIn G)
    else if u = G then none
    else some (.pairCreation G)
  | none => none

/-- Case 5a, then `pChooseMin`. -/
@[expose] def pChooseAndOnPair (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match pFindAndOnPair N P (pPairMasks N E P).1 with
  | some (G, p) => if u = G then none else some (.andOnPair G p)
  | none => pChooseMin N P u

/-- Case 4, then `pChooseAndOnPair`. -/
@[expose] def pChooseInSystem (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match lowBit? N (pInSystemMask N E P) with
  | some p => some (.pairInSystem p)
  | none => pChooseAndOnPair N E P u

/-- Case 3, then `pChooseInSystem`. -/
@[expose] def pChooseShare (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match lowBit? N (pShareMask N E P) with
  | some p => some (.partnersShareChild p)
  | none => pChooseInSystem N E P u

/-- Case 2, then `pChooseShare`. -/
@[expose] def pChooseDegPair (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match lowBit? N (pDegPairMask N E P) with
  | some p => some (.degeneratePair p)
  | none => pChooseShare N E P u

/-- The movable gate, then `pChooseDegPair`. -/
@[expose] def pChooseMovable (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match pFindMovable N P with
  | some J => some (.moveAffine J)
  | none => pChooseDegPair N E P u

/-- `(D4)`, then `pChooseMovable`. -/
@[expose] def pChooseD4 (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match pFindD4 N E P with
  | some (x, e) => some (.deleteUnitParam x e)
  | none => pChooseMovable N E P u

/-- `(D3)`, then `pChooseD4`. -/
@[expose] def pChooseD3 (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match pFindD3 N E P with
  | some e => some (.deleteShortEqn e)
  | none => pChooseD4 N E P u

/-- `(D2)`, then `pChooseD3`. -/
@[expose] def pChooseD2 (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match lowBit? N (pDeadMask N P) with
  | some J => some (.deleteDeadGate J)
  | none => pChooseD3 N E P u

/-- `(D1)`, then `pChooseD2`. -/
@[expose] def pChooseD1 (N E : ℕ) (P : PackedState) (u : ℕ) : Option StepChoice :=
  match pFindD1 P with
  | some J => some (.deleteConstantGate J)
  | none => pChooseD2 N E P u

/-- The step of the refuter on the packed state, or `none` when the state is terminal: no step
when the output is a constant or a parameter, else the first search that succeeds. -/
@[expose] def pChooseStep? (N E : ℕ) (P : PackedState) : Option StepChoice :=
  if P.out / 2 < 2 then none
  else if P.params.testBit (P.out / 2 - 2) then none
  else pChooseD1 N E P (P.out / 2 - 2)

/-! ### The tests on the row of a gate and on the word of an equation -/

/-- On the row of a gate, `rowAffine` says that the operation is affine. -/
theorem rowAffine_rowOf (g : Gate) : rowAffine (rowOf g) = decide (IsAffineOp g.op) := by
  obtain ⟨op, l, r⟩ := g
  cases h₁ : op false false <;> cases h₂ : op false true <;> cases h₃ : op true false <;>
    cases h₄ : op true true <;> simp only [rowAffine, rowOf, ttOf, IsAffineOp, h₁, h₂, h₃, h₄] <;>
    decide

/-- Clearing the lowest bit of a mask erases the least element. -/
private theorem and_pred_maskOf {T : Finset ℕ} (hT : T.Nonempty) :
    maskOf T &&& (maskOf T - 1) = maskOf (T.erase (T.min' hT)) := by
  set k := T.min' hT
  have hkT : k ∈ T := T.min'_mem hT
  obtain ⟨q, hq⟩ : 2 ^ (k + 1) ∣ maskOf (T.erase k) :=
    Finset.dvd_sum fun i hi => Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt
      (lt_of_le_of_ne (T.min'_le i (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm))
  have hpos := Nat.two_pow_pos k
  have hlt : 2 ^ k - 1 < 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  have hpred : maskOf T - 1 = 2 ^ (k + 1) * q + (2 ^ k - 1) := by
    rw [maskOf, ← Finset.sum_erase_add _ _ hkT, ← maskOf, hq]
    omega
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, hpred, Nat.testBit_two_pow_mul_add q hlt j, Nat.testBit_two_pow_sub_one,
    testBit_maskOf, testBit_maskOf]
  by_cases hj : j < k + 1
  · rcases eq_or_ne j k with rfl | hne
    · simp [hj]
    · simp [hj, show j ∉ T from fun hm => absurd (T.min'_le j hm) (by omega)]
  · have hR := Nat.testBit_two_pow_mul_add q (Nat.two_pow_pos (k + 1)) j
    rw [Nat.add_zero, ← hq, testBit_maskOf, ite_eq_right hj] at hR
    simp [hj, ← hR, show j ≠ k by omega]

/-- **At most two bits.** On the mask of a set, `atMostTwo` says that the set has at most two
elements. -/
theorem atMostTwo_maskOf (T : Finset ℕ) : atMostTwo (maskOf T) = decide (T.card ≤ 2) := by
  unfold atMostTwo
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [maskOf]
  have hc₁ := Finset.card_erase_add_one (T.min'_mem hT)
  rw [and_pred_maskOf hT]
  rcases (T.erase (T.min' hT)).eq_empty_or_nonempty with he | hT₁
  · rw [he] at hc₁ ⊢
    simp [maskOf, show T.card ≤ 2 by simp at hc₁; omega]
  have hc₂ := Finset.card_erase_add_one (Finset.min'_mem _ hT₁)
  rw [and_pred_maskOf hT₁, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, maskOf_eq_zero_iff,
    ← Finset.card_eq_zero]
  omega

/-- Below bit `N`, the word of an equation with terms below `N` is the mask of its terms. -/
private theorem eqnWord_mod_terms {N : ℕ} {e : Equation} (he : ∀ j ∈ e.terms, j < N)
    (alive : Bool) : eqnWord N e alive % 2 ^ N = maskOf e.terms := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, testBit_eqnWord, testBit_maskOf]
  by_cases hi : i < N
  · simp [hi, show i ≠ N + 1 by omega]
  · simp [hi, show i ∉ e.terms from fun hm => hi (he i hm)]

/-! ### Searches as scans -/

private theorem findSome?_congr_mem {α β : Type*} {l : List α} {g g' : α → Option β}
    (h : ∀ a ∈ l, g a = g' a) : l.findSome? g = l.findSome? g' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem findSome?_ite_eq_bind {α β : Type*} (l : List α) (p : α → Bool)
    (g : α → Option β) (hg : ∀ a ∈ l, p a = true → (g a).isSome) :
    (l.findSome? fun a => if p a then g a else none) = (l.find? p).bind g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hp : p a = true
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hg a List.mem_cons_self hp)
      simp [hp, hb]
    · simp [hp, ih fun b hb => hg b (List.mem_cons_of_mem _ hb)]

private theorem find?_map_eq_findSome? {α β : Type*} (l : List α) (p : α → Bool) (g : α → β) :
    (l.find? p).map g = l.findSome? fun a => if p a then some (g a) else none := by
  rw [findSome?_ite_eq_bind l p (fun a => some (g a)) fun _ _ _ => rfl]
  cases l.find? p <;> rfl

/-- The only child of `x` is the equation `e` iff `x` has degree one and is a term of `e`. -/
private theorem children_eq_singleton_inr {S : State n} {x e : ℕ} (he : e ∈ S.eqns) :
    S.children x = {Sum.inr e} ↔ S.deg x = 1 ∧ x ∈ (S.eqn e).terms := by
  refine ⟨fun hc => ⟨(congrArg Finset.card hc).trans (Finset.card_singleton _),
    ((inr_mem_children _).1 (hc ▸ Finset.mem_singleton_self _)).2⟩, fun ⟨hd, hx⟩ => ?_⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hd
  have hm : Sum.inr e ∈ ({c} : Finset _) := hc ▸ (inr_mem_children _).2 ⟨he, hx⟩
  rw [hc, Finset.mem_singleton.1 hm]

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

private theorem out_div (h : Rep N E P S) : P.out / 2 = argCode S.out.arg := by
  rw [h.out, litCode_div_two]

private theorem testBit_gateMask_rep (h : Rep N E P S) (K i : ℕ) :
    (gateMask P K).testBit i = decide (K ∈ S.gates ∧ (S.gate K).Reads i) := by
  rw [testBit_gateMask, h.testBit_gates]
  by_cases hK : K ∈ S.gates
  · rw [h.gateRow K hK, rowReads_rowOf]
    simp [hK]
  · simp [hK]

private theorem testBit_eqnMask_rep (h : Rep N E P S) {e i : ℕ} (he : e < E) (hi : i < N) :
    (eqnMask N P e).testBit i = decide (e ∈ S.eqns ∧ i ∈ (S.eqn e).terms) := by
  rw [testBit_eqnMask, h.eqnRow_alive e he]
  by_cases hm : e ∈ S.eqns
  · rw [h.eqnRow e hm, testBit_eqnWord]
    simp [hm, hi, show i ≠ N + 1 by omega]
  · simp [hm]

/-- A bit of the gate fold: some gate reads the name. -/
private theorem testBit_read (h : Rep N E P S) (i : ℕ) :
    (pGateDeg N P).1.testBit i = decide (∃ K ∈ S.gates, (S.gate K).Reads i) := by
  rw [pGateDeg, (testBit_degFold _ i).1, List.countP_map, decide_eq_decide, List.countP_pos_iff]
  simp only [Function.comp_apply, h.testBit_gateMask_rep, decide_eq_true_eq, List.mem_range]
  exact ⟨fun ⟨K, _, hK⟩ => ⟨K, hK⟩, fun ⟨K, hK, hr⟩ => ⟨K, h.lt_of_mem_gates hK, hK, hr⟩⟩

/-- A bit of the equation fold below `N`: some equation contains the name. -/
private theorem testBit_inEqn (h : Rep N E P S) {i : ℕ} (hi : i < N) :
    (pEqnDeg N E P).1.testBit i = decide (∃ e ∈ S.eqns, i ∈ (S.eqn e).terms) := by
  rw [pEqnDeg, (testBit_degFold _ i).1, List.countP_map, decide_eq_decide, List.countP_pos_iff]
  exact ⟨fun ⟨e, he, hb⟩ =>
      ⟨e, by simpa [h.testBit_eqnMask_rep (List.mem_range.1 he) hi] using hb⟩,
    fun ⟨e, he, ht⟩ => ⟨e, List.mem_range.2 (Finset.mem_range.1 (h.eqns he)),
      by simpa [h.testBit_eqnMask_rep (Finset.mem_range.1 (h.eqns he)) hi] using ⟨he, ht⟩⟩⟩

/-- A bit of `pDegOne` below `N`: the name has degree one. -/
private theorem testBit_degOne (h : Rep N E P S) {p : ℕ} (hp : p < N) :
    (pDegOne N E P).testBit p = decide (S.deg p = 1) := by
  rw [testBit_pDegOne, h.length_pGetChildren hp]

private theorem testBit_paired (h : Rep N E P S) (p : ℕ) :
    (pPairMasks N E P).1.testBit p = decide (S.Paired p) := by
  rw [testBit_pPairMasks_fst, h.pPaired_eq]

/-- Two names below `N` share a gate or an equation on the packed state iff they have a common
child. -/
private theorem shares_iff (h : Rep N E P S) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ((pSharesGate N P a b).isSome || (pSharesEqn N E P a b).isSome) = true ↔
      (S.children a ∩ S.children b).Nonempty := by
  rw [Bool.or_eq_true, pSharesGate, pSharesEqn, List.find?_isSome, List.find?_isSome]
  simp only [List.mem_range, Bool.and_eq_true, h.testBit_gateMask_rep, decide_eq_true_eq,
    Finset.Nonempty, Finset.mem_inter, Sum.exists, inl_mem_children, inr_mem_children]
  refine or_congr
    ⟨fun ⟨J, _, h₁, h₂⟩ => ⟨J, h₁, h₂⟩, fun ⟨J, h₁, h₂⟩ => ⟨J, h.lt_of_mem_gates h₁.1, h₁, h₂⟩⟩
    ⟨fun ⟨e, he, hE⟩ =>
        ⟨e, by simpa [h.testBit_eqnMask_rep he ha, h.testBit_eqnMask_rep he hb] using hE⟩,
      fun ⟨e, h₁, h₂⟩ => ⟨e, Finset.mem_range.1 (h.eqns h₁.1),
        by simp [h.testBit_eqnMask_rep (Finset.mem_range.1 (h.eqns h₁.1)) ha,
          h.testBit_eqnMask_rep (Finset.mem_range.1 (h.eqns h₁.1)) hb, h₁, h₂]⟩⟩

/-- A bit of the share mask: the name is the first member of a pair whose members share a
child. -/
private theorem testBit_share (h : Rep N E P S) (hS : S.Valid f) (p : ℕ) :
    (pPairMasks N E P).2.testBit p = decide (∃ pr ∈ S.pairs, pr.fst = p ∧
      (S.children pr.fst ∩ S.children pr.snd).Nonempty) := by
  obtain ⟨l, -, hl, hP⟩ := h.pairs
  rw [testBit_pPairMasks_snd, hP, List.any_map, Bool.eq_iff_iff, List.any_eq_true,
    decide_eq_true_eq]
  simp only [Function.comp_apply, pairCode_fst_div, pairCode_snd_div, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨pr, hpr, hfst, hsh⟩ => ?_, fun ⟨pr, hpr, hfst, hsh⟩ => ?_⟩
  · have hm : pr ∈ S.pairs := hl ▸ List.mem_toFinset.2 hpr
    exact ⟨pr, hm, hfst, (h.shares_iff (h.pairs_lt hS hm).1 (h.pairs_lt hS hm).2).1 hsh⟩
  · exact ⟨pr, List.mem_toFinset.1 (hl ▸ hpr), hfst,
      (h.shares_iff (h.pairs_lt hS hpr).1 (h.pairs_lt hS hpr).2).2 hsh⟩

/-- `(D2)` on the packed state is `findD2`. -/
theorem pFindD2_eq (h : Rep N E P S) : lowBit? N (pDeadMask N P) = findD2 S := by
  rw [findD2, find?_sort_eq_find?_range (N := N) fun _ => h.lt_of_mem_gates, lowBit?]
  refine List.find?_congr rfl fun J _ => ?_
  rw [pDeadMask, testBit_andNot, Nat.testBit_or, h.testBit_read, testBit_codeBit, h.out_div,
    h.gates, Bool.eq_iff_iff]
  simp [argCode_eq_node]

/-- `(D3)` on the packed state is `findD3`. -/
theorem pFindD3_eq (h : Rep N E P S) (hS : S.Valid f) : pFindD3 N E P = findD3 S := by
  rw [findD3, find?_sort_eq_find?_range (N := E) fun e he => Finset.mem_range.1 (h.eqns he),
    pFindD3]
  refine List.find?_congr rfl fun e he => ?_
  rw [h.eqnRow_alive e (List.mem_range.1 he), testBit_maskOf]
  by_cases hm : e ∈ S.eqns
  · rw [h.eqnRow e hm, eqnWord_mod_terms (fun j hj => h.terms_lt hS hm hj), atMostTwo_maskOf]
  · simp [hm]

/-- A bit of `pUnitMask` below `N`. -/
private theorem testBit_unitMask (h : Rep N E P S) {x : ℕ} (hx : x < N) :
    (pUnitMask N E P).testBit x = decide (x ∈ S.unpaired ∧ S.out.arg ≠ .node x ∧
      S.deg x = 1 ∧ ∃ e ∈ S.eqns, x ∈ (S.eqn e).terms) := by
  rw [pUnitMask, testBit_andNot, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or,
    h.testBit_params, h.testBit_degOne hx, h.testBit_inEqn hx, h.testBit_paired, testBit_codeBit,
    h.out_div, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, State.mem_unpaired, argCode_eq_node]
  tauto

/-- `(D4)` on the packed state is `findD4`. -/
theorem pFindD4_eq (h : Rep N E P S) : pFindD4 N E P = findD4 S := by
  have heq : ∀ e ∈ S.eqns, e < E := fun e he => Finset.mem_range.1 (h.eqns he)
  rw [findD4, findSome?_sort_eq_findSome?_range (fun _ hi =>
      h.lt_of_mem_params (State.mem_unpaired.1 hi).1), pFindD4, lowBit?, ← findSome?_ite_eq_bind]
  · refine findSome?_congr_mem fun x hx => ?_
    have hxN := List.mem_range.1 hx
    rw [h.testBit_unitMask hxN, testBit_maskOf]
    by_cases hxu : x ∈ S.unpaired
    · by_cases hout : S.out.arg = .node x
      · simp [hxu, hout]
      · by_cases hdeg : S.deg x = 1 ∧ ∃ e ∈ S.eqns, x ∈ (S.eqn e).terms
        · rw [ite_eq_left (decide_eq_true ⟨hxu, hout, hdeg⟩), ite_eq_left (decide_eq_true hxu),
            ite_eq_right hout, findSome?_sort_eq_findSome?_range heq, find?_map_eq_findSome?]
          refine findSome?_congr_mem fun e he => ?_
          rw [h.testBit_eqnMask_rep (List.mem_range.1 he) hxN, testBit_maskOf]
          by_cases hm : e ∈ S.eqns
          · by_cases ht : x ∈ (S.eqn e).terms <;>
              simp [hm, ht, children_eq_singleton_inr hm, hdeg.1]
          · simp [hm]
        · rw [ite_eq_right (by simp [hxu, hout, hdeg]), ite_eq_left (decide_eq_true hxu),
            ite_eq_right hout, eq_comm, List.findSome?_eq_none_iff]
          intro e he
          have hm := (Finset.mem_sort _).1 he
          rw [ite_eq_right fun hc => hdeg ⟨((children_eq_singleton_inr hm).1 hc).1,
            e, hm, ((children_eq_singleton_inr hm).1 hc).2⟩]
    · simp [hxu]
  · intro x hx hb
    rw [h.testBit_unitMask (List.mem_range.1 hx), decide_eq_true_eq] at hb
    obtain ⟨-, -, -, e, hm, ht⟩ := hb
    exact Option.isSome_map.trans (List.find?_isSome.2 ⟨e, List.mem_range.2 (heq e hm),
      by simp [h.testBit_eqnMask_rep (heq e hm) (List.mem_range.1 hx), hm, ht]⟩)

private theorem codeIn_gates (h : Rep N E P S) (a : Arg) :
    codeIn P.gates (argCode a) = isGate S a := by
  rw [h.gates, codeIn_maskOf_argCode]
  cases a <;> simp [isGate]

/-- The packed movable-gate search is `findMovable`. -/
theorem pFindMovable_eq (h : Rep N E P S) : pFindMovable N P = findMovable S := by
  rw [findMovable, find?_sort_eq_find?_range (N := N) fun _ => h.lt_of_mem_gates, pFindMovable,
    ← h.gates]
  refine List.find?_congr rfl fun J _ => ?_
  by_cases hJ : J ∈ S.gates
  · rw [h.gateRow J hJ, rowMovable, rowAffine_rowOf]
    simp only [rowOf, h.codeIn_gates]
  · simp [h.testBit_gates, hJ]

/-- Case 2 on the packed state is `findDegeneratePair`. -/
theorem pFindDegeneratePair_eq (h : Rep N E P S) :
    lowBit? N (pDegPairMask N E P) = findDegeneratePair S := by
  rw [findDegeneratePair, find?_sort_eq_find?_range (N := N) fun _ => h.lt_of_mem_params, lowBit?]
  refine List.find?_congr rfl fun p hp => ?_
  rw [pDegPairMask, testBit_andNot, Nat.testBit_and, h.testBit_paired,
    h.testBit_degOne (List.mem_range.1 hp), h.params, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', testBit_maskOf, decide_eq_true_eq,
    decide_eq_false_iff_not, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => by omega

/-- Case 3 on the packed state is `findPartnersShareChild`. -/
theorem pFindPartnersShareChild_eq (h : Rep N E P S) (hS : S.Valid f) :
    lowBit? N (pShareMask N E P) = findPartnersShareChild S := by
  rw [findPartnersShareChild, find?_sort_eq_find?_range (N := N) fun _ => h.lt_of_mem_params,
    lowBit?]
  refine List.find?_congr rfl fun p _ => ?_
  rw [pShareMask, Nat.testBit_and, h.testBit_share hS, h.params]

/-- Case 4 on the packed state is `findPairInSystem`. -/
theorem pFindPairInSystem_eq (h : Rep N E P S) :
    lowBit? N (pInSystemMask N E P) = findPairInSystem S := by
  rw [findPairInSystem, find?_sort_eq_find?_range (N := N) fun _ => h.lt_of_mem_params, lowBit?]
  refine List.find?_congr rfl fun p hp => ?_
  rw [pInSystemMask, Nat.testBit_and, Nat.testBit_and, h.testBit_paired,
    h.testBit_inEqn (List.mem_range.1 hp), h.params, Bool.and_assoc, ← Bool.decide_and]

/-- The body of `findAndOnPair` at the gate `G` is the row test `rowAndOnPair` of the step choice
on its row, with the left argument if that is paired and the right one otherwise. -/
theorem andOnPair_body (h : Rep N E P S) (G : ℕ) :
    (if ¬ IsAffineOp (S.gate G).op then
      match (S.gate G).left, (S.gate G).right with
      | .node p, .node w =>
        if p ≠ w ∧ p ∈ S.params ∧ w ∈ S.params then
          if S.Paired p then some (G, p)
          else if S.Paired w then some (G, w)
          else none
        else none
      | _, _ => none
    else none) =
      if rowAndOnPair P (pPairMasks N E P).1 (rowOf (S.gate G)) = true then
        some (G, if (pPairMasks N E P).1.testBit ((rowOf (S.gate G)).left - 2) = true then
          (rowOf (S.gate G)).left - 2 else (rowOf (S.gate G)).right - 2)
      else none := by
  have hpar (a : Arg) : codeIn P.params (argCode a) = decide (∃ i ∈ S.params, a = .node i) := by
    rw [h.params, codeIn_maskOf_argCode]
  obtain ⟨op, l, r⟩ := S.gate G
  have haffr (a b : ℕ) : rowAffine ⟨ttOf op, a, b⟩ = decide (IsAffineOp op) :=
    rowAffine_rowOf ⟨op, .const false, .const false⟩
  simp only [rowAndOnPair, rowOf, haffr, hpar, h.testBit_paired]
  rcases l with _ | p
  · simp
  rcases r with _ | w
  · simp
  by_cases haff : IsAffineOp op
  · simp [haff]
  by_cases hcond : p ≠ w ∧ p ∈ S.params ∧ w ∈ S.params
  · by_cases hPp : S.Paired p <;> by_cases hPw : S.Paired w <;>
      simp [argCode, haff, hcond, hPp, hPw]
  · dsimp only
    rw [ite_eq_left haff, ite_eq_right hcond, ite_eq_right]
    simp [argCode]
    tauto

/-- Case 5a on the packed state is `findAndOnPair`. -/
theorem pFindAndOnPair_eq (h : Rep N E P S) :
    pFindAndOnPair N P (pPairMasks N E P).1 = findAndOnPair S := by
  rw [findAndOnPair, findSome?_sort_eq_findSome?_range (N := N) fun _ => h.lt_of_mem_gates,
    pFindAndOnPair, find?_map_eq_findSome?]
  refine findSome?_congr_mem fun G _ => ?_
  by_cases hG : G ∈ S.gates
  · rw [← h.gates, h.testBit_gates, decide_eq_true hG, Bool.true_and, ite_eq_left rfl,
      h.gateRow G hG]
    exact (h.andOnPair_body G).symm
  · simp [← h.gates, h.testBit_gates, hG]

private theorem rowAuxIn_eq (h : Rep N E P S) {G : ℕ} (hG : G ∈ S.gates) :
    rowAuxIn P (P.gateRows.getD G ⟨0, 0, 0⟩) = decide (0 < S.auxIn G) := by
  have haux (a : Arg) : codeIn P.aux (argCode a) = decide (0 < S.auxArg a) := by
    rw [h.aux, codeIn_maskOf_argCode]
    rcases a with b | i
    · simp [State.auxArg]
    · by_cases hi : i ∈ S.aux <;> simp [State.auxArg, hi]
  rw [h.gateRow G hG, rowAuxIn, State.auxIn, rowOf, haux, haux, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Case 5b on the packed state is the last branch of `chooseStep?`. -/
private theorem pChooseMin_eq (h : Rep N E P S) (u : ℕ) :
    pChooseMin N P u =
      if hne : S.gates.Nonempty then
        if 0 < S.auxIn (S.gates.min' hne) then some (.swapAuxIn (S.gates.min' hne))
        else if u = S.gates.min' hne then none
        else some (.pairCreation (S.gates.min' hne))
      else none := by
  have hlow : lowBit? N P.gates = (List.range N).find? fun i => decide (i ∈ S.gates) :=
    List.find?_congr rfl fun i _ => by rw [h.gates, testBit_maskOf]
  rw [pChooseMin, hlow]
  by_cases hne : S.gates.Nonempty
  · simp only [find?_range_eq_min' (fun _ => h.lt_of_mem_gates) hne, hne, ↓reduceDIte,
      h.rowAuxIn_eq (S.gates.min'_mem hne)]
    by_cases haux : 0 < S.auxIn (S.gates.min' hne) <;> simp [haux]
  · simp [hne, List.find?_eq_none.2 fun i _ => decide_eq_true_iff.not.2 fun hi => hne ⟨i, hi⟩]

/-- **The packed choice.** On a valid represented state, `pChooseStep?` is the choice of the
refuter. -/
theorem pChooseStep?_eq (h : Rep N E P S) (hS : S.Valid f) :
    pChooseStep? N E P = chooseStep? S := by
  have hdiv := h.out_div
  unfold pChooseStep? chooseStep?
  rcases hout : S.out.arg with b | u
  · exact ite_eq_left (hdiv ▸ hout ▸ b.toNat_lt)
  · rw [hout, argCode] at hdiv
    rw [ite_eq_right (by omega), show P.out / 2 - 2 = u by omega, h.testBit_params]
    by_cases hu : u ∈ S.params
    · simp [hu]
    simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, pChooseD1, pChooseD2, pChooseD3,
      pChooseD4, pChooseMovable, pChooseDegPair, pChooseShare, pChooseInSystem, pChooseAndOnPair,
      h.pFindD1_eq, h.pFindD2_eq, h.pFindD3_eq hS, h.pFindD4_eq, h.pFindMovable_eq,
      h.pFindDegeneratePair_eq, h.pFindPartnersShareChild_eq hS, h.pFindPairInSystem_eq,
      h.pFindAndOnPair_eq, h.pChooseMin_eq]
    cases findD1 S <;> try rfl
    cases findD2 S <;> try rfl
    cases findD3 S <;> try rfl
    cases findD4 S <;> try rfl
    cases findMovable S <;> try rfl
    cases findDegeneratePair S <;> try rfl
    cases findPartnersShareChild S <;> try rfl
    cases findPairInSystem S <;> try rfl
    cases findAndOnPair S <;> rfl

end Rep

end Cslib.Algorithms.WordRAM.Refuter4n
