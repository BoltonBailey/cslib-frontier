/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TSP.HamiltonianCount
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import Mathlib.Data.Nat.Bitwise

/-!
# Karp–Bax inclusion–exclusion Hamiltonian path counting on the word RAM

Checked explicit standard-basis word-RAM (`Cslib.WordRAM.Basis.standard`) implementation of Karp
and Bax's inclusion–exclusion Hamiltonian-path counter
(`CslibFrontier.Algorithms.Lean.TSP.HamiltonianCount`) [Karp1982] [Bax1993]
([FominKratsch2010], Section 4.2.2, Theorem 4.5 and Eq. (4.4)):

* **`program`**: explicit computable `20`-register width-blind `Program .standard countRegs` that,
  given an `n`-vertex directed graph `I : Instance` encoded as `I.n` followed by the `n × n`
  row-major adjacency matrix (`0`/`1` words), computes `#(hamPaths I.adj)` in at most
  `countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)` standard-basis instructions at every width `w`
  with `I.FitsWidth w`.
* **`decideProgram`**: explicit computable `20`-register width-blind `Program .standard decideRegs`
  that decides `(hamPaths I.adj).Nonempty` (returning `1` or `0`) within
  `decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n)` instructions.

For `n = 0`, both programs immediately return `1`. For `n ≥ 1`, subsets `S ⊆ Fin n` are enumerated
by bitmasks `mask ∈ [0, 2 ^ n)`. Using `2 * n` working words (`cur`, `next`) placed immediately
after the encoded input at `n² + 2`, each mask iteration initializes `cur[u] = [u ∈ S]` and its
subset parity `#S % 2`, runs `n - 1` rounds of restricted matrix–vector multiplication maintaining
row addresses and bit powers additively (without using the multiplier instruction), sums `cur` into
`evenSum` or `oddSum` according to `#S % 2 = n % 2`, and subtracts `evenSum - oddSum` at the end.
Neither program reads the machine word size (`¬ReadsWidth`).

## Word-size condition

During every mask `k < 2 ^ n` and round `r < n`, every entry `walkCountFrom I.adj S r u` is at
most `n ^ r`, so `totalWalkCount I.adj S ≤ (n + 1) ^ n` and both partial sums `evenSum` and
`oddSum` stay at most `2 ^ n * (n + 1) ^ n`. The envelope
`I.wordBound = 4 * (2 ^ I.n * (I.n + 1) ^ I.n + (I.n + 1) ^ 2 + 16)` (requiring `O(n log n)`-bit
words, matching [FominKratsch2010], Section 4.2.2) covers the input, all working addresses, and all
accumulated walk counts.

## Main definitions

* `Cslib.Algorithms.WordRAM.HamiltonianCount.Instance`: directed graph instance and flat
  word-RAM encoding (`Instance.encode`, `Instance.wordBound`, `Instance.FitsWidth`).
* `Cslib.Algorithms.WordRAM.HamiltonianCount.countRegs`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.program`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.countTimeFactor`: explicit computable width-blind
  standard-basis Word-RAM program counting Hamiltonian paths, with its register count and
  time-bound constant factor.
* `Cslib.Algorithms.WordRAM.HamiltonianCount.decideRegs`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.decideProgram`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.decideTimeFactor`: explicit computable width-blind
  standard-basis Word-RAM program deciding existence of a Hamiltonian path, with its register count
  and time-bound constant factor.

## Main results

* `Cslib.Algorithms.WordRAM.HamiltonianCount.not_readsWidth_program`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.not_readsWidth_decideProgram`: width-blindness.
* `Cslib.Algorithms.WordRAM.HamiltonianCount.computesInTime_program`,
  `Cslib.Algorithms.WordRAM.HamiltonianCount.computesInTime_decideProgram`:
  `O((I.n ^ 3 + 1) * 2 ^ I.n)` instruction bounds for counting and deciding Hamiltonian paths.

## References

* [E. T. Bax, *Inclusion and exclusion algorithm for the Hamiltonian path problem*][Bax1993]
* [F. V. Fomin and D. Kratsch, *Exact Exponential Algorithms*][FominKratsch2010], Section 4.2.2
* [R. M. Karp, *Dynamic programming meets the principle of inclusion and exclusion*][Karp1982]
-/

public section

namespace Cslib.Algorithms.WordRAM.HamiltonianCount

open Cslib.Algorithms.Lean.TSP
open Cslib.Algorithms.Lean.Yates
open Cslib.WordRAM
open Finset

private def finPrefSum {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if h : i < n then f ⟨i, h⟩ else 0

private theorem finPrefSum_zero {n : ℕ} (f : Fin n → ℕ) : finPrefSum f 0 = 0 :=
  Finset.sum_range_zero _

private theorem finPrefSum_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    finPrefSum f n = ∑ v : Fin n, f v := by
  simp [finPrefSum, Finset.sum_range]

private theorem finPrefSum_mono {n : ℕ} (f : Fin n → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    finPrefSum f k₁ ≤ finPrefSum f k₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem finPrefSum_succ {n : ℕ} (f : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    finPrefSum f (k + 1) = finPrefSum f k + f ⟨k, hk⟩ := by
  simp [finPrefSum, Finset.sum_range_succ, hk]

private theorem totalWalkCount_succ_vertices {n : ℕ} (hn : 0 < n)
    (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    (∑ u : Fin n, walkCountFrom adj S (n - 1) u) = totalWalkCount adj S :=
  match n, hn with | _ + 1, _ => rfl

/-! ## Encoded instances and walk-count bounds -/

/-- A directed graph on `Fin n` given by its boolean adjacency matrix. -/
structure Instance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Adjacency predicate `adj u v = true` when `(u, v)` is an arc. -/
  adj : Fin n → Fin n → Bool

namespace Instance

/-- Flat Word-RAM input `[n] ++ rowMajor adj`. -/
@[expose] def encode (I : Instance) : List ℕ :=
  I.n :: (List.finRange I.n).flatMap fun u =>
    List.ofFn fun v => if I.adj u v then 1 else 0

/-- Word-size envelope covering the input matrix, `O(n²)` working addresses, and `n^n`-scale walk
counts accumulated across `2 ^ n` subsets. -/
@[expose] def wordBound (I : Instance) : ℕ :=
  4 * (2 ^ I.n * (I.n + 1) ^ I.n + (I.n + 1) ^ 2 + 16)

/-- Width admissibility predicate for `Instance`. -/
abbrev FitsWidth (I : Instance) (w : ℕ) : Prop :=
  Fits w I.wordBound

@[simp] theorem length_encode (I : Instance) : I.encode.length = I.n * I.n + 1 := by
  simp [encode, List.length_flatMap]

theorem inputFits (I : Instance) {w : ℕ} (hfit : I.FitsWidth w) : InputFits w I.encode := by
  rw [Instance.encode, ← List.singleton_append]
  simp only [List.ofFn_eq_map]
  exact InputFits.flatMap_finRange [I.n] (fun u v => if I.adj u v then 1 else 0)
    (hfit.of_le (by grind [Instance.wordBound]))
    (fun x hx => hfit.of_le (by rw [List.mem_singleton.1 hx]; grind [Instance.wordBound]))
    (fun _ _ => hfit.of_le (by split_ifs <;> grind [Instance.wordBound]))

private theorem init_mem_zero {r : ℕ} (I : Instance) :
    (Data.init I.encode : Data r).mem 0 = I.n * I.n + 1 := by
  rw [Data.init_mem_zero, length_encode]

private theorem init_mem_n {r : ℕ} (I : Instance) :
    (Data.init I.encode : Data r).mem 1 = I.n := by
  rw [Data.init_mem_succ, encode, List.getD_cons_zero]

private theorem init_mem_adj {r : ℕ} (I : Instance) (u v : Fin I.n) :
    (Data.init I.encode : Data r).mem (2 + u.val * I.n + v.val) = if I.adj u v then 1 else 0 := by
  rw [Instance.encode, ← List.singleton_append]
  simpa [List.ofFn_eq_map, Nat.add_assoc] using
    Data.init_mem_flatMap_finRange (r := r) [I.n] (fun u' v' => if I.adj u' v' then 1 else 0) u v

end Instance

private theorem walkCountFrom_le_pow {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (r : ℕ) (u : Fin n) : walkCountFrom adj S r u ≤ n ^ r := by
  induction r generalizing u with
  | zero =>
    simp only [walkCountFrom, pow_zero]
    split_ifs <;> omega
  | succ r ih =>
    rw [walkCountFrom, pow_succ']
    exact (Finset.sum_le_sum fun v _ => by split_ifs <;> [exact ih v; exact Nat.zero_le _]).trans
      (by simp)

private theorem totalWalkCount_le {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    totalWalkCount adj S ≤ (n + 1) ^ n := by
  cases n with
  | zero => simp [totalWalkCount]
  | succ m =>
    exact (Finset.sum_le_sum fun u _ => walkCountFrom_le_pow adj S m u).trans
      (by simpa [pow_succ'] using Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) (m + 1))

/-! ## Pure inclusion–exclusion lemmas -/

private def evenPart (I : Instance) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m,
    if (maskSet I.n j).card % 2 = I.n % 2 then totalWalkCount I.adj (maskSet I.n j) else 0

private def oddPart (I : Instance) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m,
    if (maskSet I.n j).card % 2 ≠ I.n % 2 then totalWalkCount I.adj (maskSet I.n j) else 0

private theorem evenPart_zero (I : Instance) : evenPart I 0 = 0 :=
  Finset.sum_range_zero _

private theorem oddPart_zero (I : Instance) : oddPart I 0 = 0 :=
  Finset.sum_range_zero _

private theorem evenPart_succ (I : Instance) (k : ℕ) :
    evenPart I (k + 1) = evenPart I k +
      if (maskSet I.n k).card % 2 = I.n % 2 then totalWalkCount I.adj (maskSet I.n k) else 0 :=
  Finset.sum_range_succ _ k

private theorem oddPart_succ (I : Instance) (k : ℕ) :
    oddPart I (k + 1) = oddPart I k +
      if (maskSet I.n k).card % 2 ≠ I.n % 2 then totalWalkCount I.adj (maskSet I.n k) else 0 :=
  Finset.sum_range_succ _ k

private theorem part_le_mul (I : Instance) {m : ℕ} (hm : m ≤ 2 ^ I.n) :
    evenPart I m ≤ 2 ^ I.n * (I.n + 1) ^ I.n ∧ oddPart I m ≤ 2 ^ I.n * (I.n + 1) ^ I.n := by
  have h (p : ℕ → Prop) [DecidablePred p] :
      ∑ j ∈ Finset.range m, (if p j then totalWalkCount I.adj (maskSet I.n j) else 0) ≤
        2 ^ I.n * (I.n + 1) ^ I.n :=
    (Finset.sum_le_sum fun j _ => by
      split_ifs <;> [exact totalWalkCount_le I.adj _; exact Nat.zero_le _]).trans
      (by simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
        Nat.mul_le_mul_right ((I.n + 1) ^ I.n) hm)
  exact ⟨h _, h _⟩

private theorem evenPart_sub_oddPart (I : Instance) :
    (evenPart I (2 ^ I.n) : ℤ) - (oddPart I (2 ^ I.n) : ℤ) = #(hamPaths I.adj) := by
  have hcast : (evenPart I (2 ^ I.n) : ℤ) - (oddPart I (2 ^ I.n) : ℤ) =
      ∑ j ∈ Finset.range (2 ^ I.n),
        (-1 : ℤ) ^ (I.n - (maskSet I.n j).card) * (totalWalkCount I.adj (maskSet I.n j) : ℤ) := by
    simp only [evenPart, oddPart, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : (maskSet I.n j).card ≤ I.n := by simpa using Finset.card_le_univ (maskSet I.n j)
    by_cases hp : (maskSet I.n j).card % 2 = I.n % 2
    · simp [hp, (Nat.even_iff.2 (by omega : (I.n - (maskSet I.n j).card) % 2 = 0)).neg_one_pow]
    · simp [hp, (Nat.odd_iff.2 (by omega : (I.n - (maskSet I.n j).card) % 2 = 1)).neg_one_pow]
  rw [hcast, Finset.sum_range, ← countHamPaths_eq I.adj, countHamPaths, fin_foldl_eq_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [maskCard_eq_card_maskSet, subsetWalks_eq]

private theorem evenPart_sub_oddPart_nat (I : Instance) :
    evenPart I (2 ^ I.n) - oddPart I (2 ^ I.n) = #(hamPaths I.adj) := by
  have := evenPart_sub_oddPart I
  omega

private theorem card_hamPaths_zero (I : Instance) (hn : I.n = 0) : #(hamPaths I.adj) = 1 := by
  rcases I with ⟨n, adj⟩
  subst hn
  have h0 : maskSet 0 0 = ∅ := Finset.eq_empty_of_isEmpty _
  simpa [evenPart, oddPart, totalWalkCount, Finset.filter_singleton, h0] using
    (evenPart_sub_oddPart_nat ⟨0, adj⟩).symm

/-! ## Word-size envelope arithmetic helpers -/

private theorem fits_layout {w : ℕ} {I : Instance} (hfit : I.FitsWidth w) :
    Fits w (I.n * I.n + 2 + 2 * I.n) :=
  hfit.of_le (by grind [Instance.wordBound])

private theorem fits_two_pow {w : ℕ} {I : Instance} (hfit : I.FitsWidth w) :
    Fits w (2 ^ I.n) :=
  hfit.of_le <| (Nat.le_mul_of_pos_right _ (Nat.one_le_pow I.n (I.n + 1) (by omega))).trans
    (by dsimp only [Instance.wordBound]; omega)

private theorem totalWalkCount_le_wordBound (I : Instance) (S : Finset (Fin I.n)) :
    totalWalkCount I.adj S ≤ I.wordBound :=
  ((totalWalkCount_le I.adj S).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow (n := I.n)))).trans
    (by dsimp only [Instance.wordBound]; omega)

private theorem walkCountFrom_le_wordBound (I : Instance) (S : Finset (Fin I.n))
    {r : ℕ} (hr : r ≤ I.n) (u : Fin I.n) :
    walkCountFrom I.adj S r u ≤ I.wordBound :=
  ((walkCountFrom_le_pow I.adj S r u).trans
    ((Nat.pow_le_pow_left (by omega : I.n ≤ I.n + 1) r).trans
    ((Nat.pow_le_pow_right (by omega : 0 < I.n + 1) hr).trans
      (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow (n := I.n)))))).trans
    (by dsimp only [Instance.wordBound]; omega)

/-! ## Explicit structured Word-RAM programs -/

/-- Number of registers used by `program`. -/
abbrev countRegs : ℕ := 20

/-- Number of registers used by `decideProgram`. -/
abbrev decideRegs : ℕ := 20

/-- Constant factor in `computesInTime_program`. -/
abbrev countTimeFactor : ℕ := 72

/-- Constant factor in `computesInTime_decideProgram`. -/
abbrev decideTimeFactor : ℕ := 72

attribute [local wram_arith] countTimeFactor decideTimeFactor

private abbrev rZero : Fin countRegs := 0
private abbrev rOne : Fin countRegs := 1
private abbrev rN : Fin countRegs := 2
private abbrev rNMinus1 : Fin countRegs := 3
private abbrev rNPar : Fin countRegs := 4
private abbrev rCurBase : Fin countRegs := 5
private abbrev rNextBase : Fin countRegs := 6
private abbrev rPowN : Fin countRegs := 7
private abbrev rMask : Fin countRegs := 8
private abbrev rEven : Fin countRegs := 9
private abbrev rOdd : Fin countRegs := 10
private abbrev rPar : Fin countRegs := 11
private abbrev rRound : Fin countRegs := 12
private abbrev rU : Fin countRegs := 13
private abbrev rBit : Fin countRegs := 14
private abbrev rRowAddr : Fin countRegs := 15
private abbrev rV : Fin countRegs := 16
private abbrev rAcc : Fin countRegs := 17
private abbrev rTmp0 : Fin countRegs := 18
private abbrev rTmp1 : Fin countRegs := 19

private def prologueCode : Code .standard countRegs :=
  ram[ rZero ← #0; rOne ← #1; rN ← *rOne ]

private def setupPosInit : Code .standard countRegs :=
  ram[
    rNMinus1 ← rN - rOne;
    rNPar ← rN &&& rOne;
    rCurBase ← *rZero;
    rCurBase ← rCurBase + rOne;
    rNextBase ← rCurBase + rN;
    rPowN ← #1;
    rU ← #0 ]

private def setupPowStep : Code .standard countRegs :=
  ram[ rPowN ← rPowN + rPowN; rU ← rU + rOne ]

private def setupMaskInit : Code .standard countRegs :=
  ram[ rMask ← #0; rEven ← #0; rOdd ← #0 ]

private def setupPosCode : Code .standard countRegs :=
  .seq setupPosInit (.seq (.loop (.lt rU rN) setupPowStep) setupMaskInit)

private def initCurInit : Code .standard countRegs :=
  ram[ rPar ← #0; rU ← #0; rBit ← #1 ]

private def initCurStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rMask &&& rBit;
    rTmp1 ← rCurBase + rU;
    if rZero < rTmp0 then [
      *rTmp1 ← rOne;
      rPar ← rOne - rPar
    ] else [
      *rTmp1 ← rZero
    ];
    rBit ← rBit + rBit;
    rU ← rU + rOne ]

private def initCurCode : Code .standard countRegs :=
  .seq initCurInit (.loop (.lt rU rN) initCurStep)

private def dotStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rRowAddr + rV;
    rTmp0 ← *rTmp0;
    if rZero < rTmp0 then [
      rTmp1 ← rCurBase + rV;
      rTmp1 ← *rTmp1;
      rAcc ← rAcc + rTmp1
    ] else [
      ⟪.skip⟫
    ];
    rV ← rV + rOne ]

private def dotLoopInit : Code .standard countRegs :=
  ram[ rV ← #0 ]

private def dotLoopCode : Code .standard countRegs :=
  .seq dotLoopInit (.loop (.lt rV rN) dotStep)

private def stepCellPre : Code .standard countRegs :=
  ram[ rAcc ← #0; rTmp0 ← rMask &&& rBit ]

private def stepCellPost : Code .standard countRegs :=
  ram[
    rTmp0 ← rNextBase + rU;
    *rTmp0 ← rAcc;
    rBit ← rBit + rBit;
    rRowAddr ← rRowAddr + rN;
    rU ← rU + rOne ]

private def stepCellCode : Code .standard countRegs :=
  .seq stepCellPre (.seq (.branch (.lt rZero rTmp0) dotLoopCode .skip) stepCellPost)

private def copyStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rNextBase + rU;
    rTmp1 ← *rTmp0;
    rTmp0 ← rCurBase + rU;
    *rTmp0 ← rTmp1;
    rU ← rU + rOne ]

private def roundInitU : Code .standard countRegs :=
  ram[ rU ← #0; rBit ← #1; rRowAddr ← #2 ]

private def roundInitCopy : Code .standard countRegs :=
  ram[ rU ← #0 ]

private def roundInc : Code .standard countRegs :=
  ram[ rRound ← rRound + rOne ]

private def roundStep : Code .standard countRegs :=
  .seq roundInitU
    (.seq (.loop (.lt rU rN) stepCellCode)
      (.seq roundInitCopy (.seq (.loop (.lt rU rN) copyStep) roundInc)))

private def roundsInit : Code .standard countRegs :=
  ram[ rRound ← #0 ]

private def roundsCode : Code .standard countRegs :=
  .seq roundsInit (.loop (.lt rRound rNMinus1) roundStep)

private def sumInit : Code .standard countRegs :=
  ram[ rAcc ← #0; rU ← #0 ]

private def sumStep : Code .standard countRegs :=
  ram[
    rTmp0 ← rCurBase + rU;
    rTmp0 ← *rTmp0;
    rAcc ← rAcc + rTmp0;
    rU ← rU + rOne ]

private def sumUpdate : Code .standard countRegs :=
  ram[
    if rPar = rNPar then [
      rEven ← rEven + rAcc
    ] else [
      rOdd ← rOdd + rAcc
    ];
    rMask ← rMask + rOne ]

private def sumAndUpdateCode : Code .standard countRegs :=
  .seq sumInit (.seq (.loop (.lt rU rN) sumStep) sumUpdate)

private def maskStep : Code .standard countRegs :=
  .seq initCurCode (.seq roundsCode sumAndUpdateCode)

private def finalSubCode : Code .standard countRegs :=
  ram[ rAcc ← rEven - rOdd ]

private def countPosCode : Code .standard countRegs :=
  .seq setupPosCode (.seq (.loop (.lt rMask rPowN) maskStep) finalSubCode)

private def countCode : Code .standard countRegs :=
  .seq prologueCode (.branch (.eq rN rZero) (ram[ rAcc ← #1 ]) countPosCode)

private def decidePostCode : Code .standard decideRegs :=
  .branch (.lt rZero rAcc) (ram[ rAcc ← #1 ]) (ram[ rAcc ← #0 ])

private def decideCode : Code .standard decideRegs :=
  .seq countCode decidePostCode

/-- Standard-basis width-blind Word-RAM program computing `#(hamPaths I.adj)` in
`O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions. -/
def program : Program .standard countRegs :=
  countCode.program rAcc

/-- Standard-basis width-blind Word-RAM program deciding `(hamPaths I.adj).Nonempty` (`1` or `0`)
in `O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions. -/
def decideProgram : Program .standard decideRegs :=
  decideCode.program rAcc

/-- `program` never reads the machine word size (`¬ReadsWidth`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) rAcc

/-- `decideProgram` never reads the machine word size (`¬ReadsWidth`). -/
theorem not_readsWidth_decideProgram : ¬ decideProgram.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) rAcc

/-! ## Symbolic execution and loop invariants -/

private structure FixedRegs (I : Instance) (s : Data countRegs) : Prop where
  zero : s.regs rZero = 0
  one : s.regs rOne = 1
  n_eq : s.regs rN = I.n
  nMinus1 : s.regs rNMinus1 = I.n - 1
  nPar : s.regs rNPar = I.n % 2
  curB : s.regs rCurBase = I.n * I.n + 2
  nextB : s.regs rNextBase = I.n * I.n + 2 + I.n
  powN : s.regs rPowN = 2 ^ I.n

private def AdjIntact (I : Instance) (mem : ℕ → ℕ) : Prop :=
  ∀ u v : Fin I.n, mem (2 + u.val * I.n + v.val) = if I.adj u v then 1 else 0

private theorem AdjIntact.update_of_ge {I : Instance} {mem : ℕ → ℕ} (h : AdjIntact I mem)
    {a v : ℕ} (ha : I.n * I.n + 2 ≤ a) : AdjIntact I (Function.update mem a v) := fun x y => by
  have hlt : x.val * I.n + y.val < I.n * I.n := Cslib.Matrix.pairIndex_lt (x, y)
  rw [Function.update_of_ne (by omega)]
  exact h x y

private def VecAt {n : ℕ} (base : ℕ) (vec : Fin n → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u : Fin n, mem (base + u.val) = vec u

private def VecPrefixAt {n : ℕ} (base k : ℕ) (vec : Fin n → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u : Fin n, u.val < k → mem (base + u.val) = vec u

private theorem VecPrefixAt.update_succ {n base k : ℕ} {vec : Fin n → ℕ} {mem : ℕ → ℕ}
    (h : VecPrefixAt base k vec mem) (hk : k < n) :
    VecPrefixAt base (k + 1) vec (Function.update mem (base + k) (vec ⟨k, hk⟩)) := fun u hu => by
  by_cases heq : u.val = k
  · obtain rfl : u = ⟨k, hk⟩ := Fin.ext heq
    simp
  · rw [Function.update_of_ne (by omega)]
    exact h u (by omega)

private theorem VecAt.update_of_disj {n base : ℕ} {vec : Fin n → ℕ} {mem : ℕ → ℕ}
    (h : VecAt base vec mem) {a v : ℕ} (ha : a < base ∨ base + n ≤ a) :
    VecAt base vec (Function.update mem a v) := fun u => by
  rw [Function.update_of_ne (by have := u.isLt; omega)]
  exact h u

private theorem exec_setupPos {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (s₀ : Data countRegs) (h0 : s₀.regs rZero = 0) (h1 : s₀.regs rOne = 1)
    (hn : s₀.regs rN = I.n) (hm0 : s₀.mem 0 = I.n * I.n + 1)
    (hadj : AdjIntact I s₀.mem) :
    ∃ s, ExecWithin w setupPosCode s₀ s (4 * I.n + 12) ∧
      FixedRegs I s ∧
      AdjIntact I s.mem ∧
      s.regs rMask = 0 ∧ s.regs rEven = 0 ∧ s.regs rOdd = 0 := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  wram_exec * [setupPosCode, setupPosInit, h0, h1, hn, hm0, Nat.and_one_is_mod I.n]
  wram_loop_count (fun k y => y.mem = s₀.mem ∧ y.regs rPowN = 2 ^ k)
    limit I.n cost 2 [Nat.pow_zero]
  · intro k hk v m hidx ⟨hm, hp⟩
    have hp_fit : Fits w (2 ^ (k + 1)) := hpow.of_le (Nat.pow_le_pow_right two_pos hk)
    wram_exec * [setupPowStep, hidx, hp,
      show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [← Nat.two_mul, ← Nat.pow_succ']]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp⟩
  · intro v m _ ⟨hm, hp⟩
    wram_exec * [setupMaskInit]
    exact ⟨by regs_frame, by wram_simp [hm, hadj], by regs_frame, by regs_frame, by regs_frame⟩

private theorem exec_initCur {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    {mask : ℕ} (s : Data countRegs) (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hmask : s.regs rMask = mask) :
    ∃ z, ExecWithin w initCurCode s z (10 * I.n + 5) ∧
      AdjIntact I z.mem ∧
      z.regs rPar = (maskSet I.n mask).card % 2 ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) 0) z.mem := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  let w0 : Fin I.n → ℕ := walkCountFrom I.adj (maskSet I.n mask) 0
  wram_exec * [initCurCode, initCurInit]
  wram_loop_count
    (fun k y => AdjIntact I y.mem ∧ y.regs rBit = 2 ^ k ∧
      y.regs rPar = finPrefSum w0 k % 2 ∧ VecPrefixAt (I.n * I.n + 2) k w0 y.mem)
    limit I.n cost 8 [Nat.pow_zero, finPrefSum_zero]
  · exact ⟨hadj, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · intro k hk v m hidx ⟨hadj_k, hbit, hpar, hcur⟩
    have hpow2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [← Nat.two_mul, ← Nat.pow_succ']
    have hpow_fit : Fits w (2 ^ (k + 1)) := hpow.of_le (Nat.pow_le_pow_right two_pos hk)
    have hbit_fit : Fits w (2 ^ k) := hpow.of_le (Nat.pow_le_pow_right two_pos hk.le)
    rcases Bool.eq_false_or_eq_true (mask.testBit k) with htb | htb
    · have hw0 : w0 ⟨k, hk⟩ = 1 := by simp [w0, walkCountFrom, mem_maskSet, htb]
      wram_exec * [initCurStep, hidx, hbit, hpar,
        show mask &&& 2 ^ k = 2 ^ k by simp [Nat.and_two_pow, htb], Nat.two_pow_pos k, hpow2]
      exact ⟨by wram_simp,
        by wram_simp [Data.write_mem, hadj_k.update_of_ge (v := 1) (Nat.le_add_right _ k)],
        by wram_simp, by wram_simp [finPrefSum_succ w0 hk, hw0]; omega,
        by wram_simp [Data.write_mem, hw0 ▸ hcur.update_succ hk]⟩
    · have hw0 : w0 ⟨k, hk⟩ = 0 := by simp [w0, walkCountFrom, mem_maskSet, htb]
      wram_exec * [initCurStep, hidx, hbit, hpar,
        show mask &&& 2 ^ k = 0 by simp [Nat.and_two_pow, htb], hpow2]
      exact ⟨by wram_simp,
        by wram_simp [Data.write_mem, hadj_k.update_of_ge (v := 0) (Nat.le_add_right _ k)],
        by wram_simp, by wram_simp [finPrefSum_succ w0 hk, hw0, hpar],
        by wram_simp [Data.write_mem, hw0 ▸ hcur.update_succ hk]⟩
  · intro v m _ ⟨hadj_n, _, hpar_n, hcur_n⟩
    exact ⟨by omega, hadj_n, by simpa [finPrefSum_eq_sum, w0, walkCountFrom, maskSet] using hpar_n,
      fun u => hcur_n u u.isLt⟩

private theorem exec_dotLoop {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (S : Finset (Fin I.n)) {rd : ℕ} (hrd : rd + 1 ≤ I.n) (u : Fin I.n) (huS : u ∈ S)
    (s : Data countRegs) (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj S rd) s.mem)
    (hrow : s.regs rRowAddr = 2 + u.val * I.n) (hacc0 : s.regs rAcc = 0) :
    ∃ z, ExecWithin w dotLoopCode s z (10 * I.n + 3) ∧
      z.mem = s.mem ∧
      z.regs rAcc = walkCountFrom I.adj S (rd + 1) u := by
  have hlay := fits_layout hfit
  let rowFn : Fin I.n → ℕ := fun v => if I.adj u v then walkCountFrom I.adj S rd v else 0
  have hrow_sum : (∑ v : Fin I.n, rowFn v) = walkCountFrom I.adj S (rd + 1) u := by
    simp [walkCountFrom, rowFn, huS]
  have hsum_fit : Fits w (∑ v : Fin I.n, rowFn v) :=
    hrow_sum ▸ hfit.of_le (walkCountFrom_le_wordBound I S hrd u)
  wram_exec * [dotLoopCode, dotLoopInit]
  wram_loop_count (fun k y => y.mem = s.mem ∧ y.regs rAcc = finPrefSum rowFn k)
    limit I.n cost 8 [hacc0, finPrefSum_zero]
  · intro k hk v m hidx ⟨hm, hacc⟩
    have hidx_lt : u.val * I.n + k < I.n * I.n := Cslib.Matrix.pairIndex_lt (u, ⟨k, hk⟩)
    have hstep := finPrefSum_succ rowFn hk
    rcases Bool.eq_false_or_eq_true (I.adj u ⟨k, hk⟩) with ha | ha
    · have hfit_next : Fits w (finPrefSum rowFn k + walkCountFrom I.adj S rd ⟨k, hk⟩) :=
        hsum_fit.of_le (by
          simpa [hstep, rowFn, ha] using (finPrefSum_eq_sum rowFn ▸ finPrefSum_mono rowFn hk :
            finPrefSum rowFn (k + 1) ≤ _))
      wram_exec * [dotStep, hidx, hacc,
        show m (2 + u.val * I.n + k) = 1 by simpa [ha, hm] using hadj u ⟨k, hk⟩, hm ▸ hcur ⟨k, hk⟩]
      exact ⟨by wram_simp, by wram_simp [hm], by wram_simp [hstep, rowFn, ha]⟩
    · wram_exec * [dotStep, hidx, hacc,
        show m (2 + u.val * I.n + k) = 0 by simpa [ha, hm] using hadj u ⟨k, hk⟩]
      exact ⟨by wram_simp, by wram_simp [hm],
        by wram_simp [hstep, rowFn, ha, hacc, Bool.false_eq_true]⟩
  · intro v m _ ⟨hm, hacc⟩
    exact ⟨by omega, hm, by rw [hacc, finPrefSum_eq_sum, hrow_sum]⟩

private theorem exec_stepCell {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    {mask rd : ℕ} (hrd : rd + 1 ≤ I.n) {u : ℕ} (hu : u < I.n)
    (s : Data countRegs) (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) rd) s.mem)
    (hmask : s.regs rMask = mask) (hu_eq : s.regs rU = u)
    (hbit : s.regs rBit = 2 ^ u) (hrow : s.regs rRowAddr = 2 + u * I.n) :
    ∃ z, ExecWithin w stepCellCode s z (10 * I.n + 12) ∧
      z.mem = Function.update s.mem (I.n * I.n + 2 + I.n + u)
        (walkCountFrom I.adj (maskSet I.n mask) (rd + 1) ⟨u, hu⟩) ∧
      z.regs rBit = 2 ^ (u + 1) ∧
      z.regs rRowAddr = 2 + (u + 1) * I.n ∧
      z.regs rU = u + 1 := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  have hpow2 : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by rw [← Nat.two_mul, ← Nat.pow_succ']
  have hpow_fit : Fits w (2 ^ (u + 1)) := hpow.of_le (Nat.pow_le_pow_right two_pos hu)
  have hbit_fit : Fits w (2 ^ u) := hpow.of_le (Nat.pow_le_pow_right two_pos hu.le)
  have hrow2 : 2 + u * I.n + I.n = 2 + (u + 1) * I.n := by rw [Nat.add_assoc, ← Nat.succ_mul]
  have hrow_fit : Fits w (2 + (u + 1) * I.n) :=
    hlay.of_le (by have := Nat.mul_le_mul_right I.n (show u + 1 ≤ I.n by omega); omega)
  let S := maskSet I.n mask
  rcases Bool.eq_false_or_eq_true (mask.testBit u) with htb | htb
  · wram_exec * [stepCellCode, stepCellPre, hmask, hbit,
      show mask &&& 2 ^ u = 2 ^ u by simp [Nat.and_two_pow, htb], Nat.two_pow_pos u]
    wram_call (exec_dotLoop I hfit S hrd ⟨u, hu⟩ (mem_maskSet.2 htb) _ (by regs_frame) ..) framed
      [hadj, hcur, hrow] with v m ⟨hm, hacc⟩
    wram_exec * [stepCellPost, hu_eq, hbit, hrow, hpow2, hrow2]
    exact ⟨by wram_simp [Data.write_mem, hm, hacc, S], by wram_simp, by wram_simp, by wram_simp⟩
  · wram_exec * [stepCellCode, stepCellPre, stepCellPost, hmask, hu_eq, hbit, hrow,
      show mask &&& 2 ^ u = 0 by simp [Nat.and_two_pow, htb], hpow2, hrow2]
    exact ⟨by wram_simp [Data.write_mem, (show walkCountFrom I.adj S (rd + 1) ⟨u, hu⟩ = 0 by
      simp [walkCountFrom, S, mem_maskSet, htb]), S], by wram_simp, by wram_simp, by wram_simp⟩

private theorem exec_roundStep {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    {mask rd : ℕ} (hrd : rd + 1 ≤ I.n) (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) rd) s.mem)
    (hmask : s.regs rMask = mask) (hrd_eq : s.regs rRound = rd) :
    ∃ z, ExecWithin w roundStep s z (10 * I.n ^ 2 + 21 * I.n + 9) ∧
      AdjIntact I z.mem ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) (rd + 1)) z.mem ∧
      z.regs rRound = rd + 1 := by
  have hlay := fits_layout hfit
  let S := maskSet I.n mask
  let f1 := walkCountFrom I.adj S (rd + 1)
  wram_exec * [roundStep, roundInitU]
  wram_loop_count
    (fun k y => AdjIntact I y.mem ∧ VecAt (I.n * I.n + 2) (walkCountFrom I.adj S rd) y.mem ∧
      y.regs rBit = 2 ^ k ∧ y.regs rRowAddr = 2 + k * I.n ∧
      VecPrefixAt (I.n * I.n + 2 + I.n) k f1 y.mem)
    limit I.n cost (10 * I.n + 12) [Nat.pow_zero, Nat.zero_mul]
  · exact ⟨hadj, hcur, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · intro k hk v m hidx ⟨hadj_k, hcur_k, hbit_k, hrow_k, hnext_k⟩
    wram_call (exec_stepCell I hfit (mask := mask) (rd := rd) hrd hk _ (by regs_frame) ..) framed
      [hadj_k, hcur_k, hmask, hidx, hbit_k, hrow_k] with v' m' ⟨hm', hbit', hrow', hu'⟩
    exact ⟨le_rfl, hu', hm' ▸ hadj_k.update_of_ge (by omega),
      hm' ▸ hcur_k.update_of_disj (Or.inr (by omega)), hbit', hrow', hm' ▸ hnext_k.update_succ hk⟩
  · intro v₁ m₁ _ ⟨hadj₁, _, _, _, hnext₁⟩
    wram_exec * [roundInitCopy]
    wram_loop_count
      (fun k y => AdjIntact I y.mem ∧ VecAt (I.n * I.n + 2 + I.n) f1 y.mem ∧
        VecPrefixAt (I.n * I.n + 2) k f1 y.mem)
      limit I.n cost 5
    · exact ⟨hadj₁, fun j => hnext₁ j j.isLt, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · intro k hk v m hidx ⟨hadj_c, hnext_c, hdone_c⟩
      wram_exec * [copyStep, hidx, hnext_c ⟨k, hk⟩]
      exact ⟨by wram_simp,
        by wram_simp [Data.write_mem, hadj_c.update_of_ge (Nat.le_add_right _ k)],
        by wram_simp [Data.write_mem, hnext_c.update_of_disj (Or.inl (Nat.add_lt_add_left hk _))],
        by wram_simp [Data.write_mem, hdone_c.update_succ hk]⟩
    · intro v₂ m₂ _ ⟨hadj₂, _, hdone₂⟩
      wram_exec * [roundInc, hrd_eq]
      exact ⟨by nlinarith, by wram_simp [hadj₂],
        fun j => by wram_simp [f1, S, hdone₂ j j.isLt], by wram_simp⟩

private theorem exec_rounds {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (hn : 0 < I.n) {mask : ℕ} (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) 0) s.mem)
    (hmask : s.regs rMask = mask) :
    ∃ z, ExecWithin w roundsCode s z ((I.n - 1) * (10 * I.n ^ 2 + 21 * I.n + 11) + 3) ∧
      AdjIntact I z.mem ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) (I.n - 1)) z.mem := by
  wram_exec * [roundsCode, roundsInit]
  wram_loop_count
    (fun k y => AdjIntact I y.mem ∧
      VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) k) y.mem)
    limit (I.n - 1) cost (10 * I.n ^ 2 + 21 * I.n + 9)
  · exact ⟨hadj, hcur⟩
  · intro rd hrd v m hidx ⟨hadj_r, hcur_r⟩
    wram_call (exec_roundStep I hfit (mask := mask) (rd := rd) (by omega) _ (by regs_frame) ..)
      framed [hadj_r, hcur_r, hmask, hidx] with v' m' ⟨hadj', hcur', hrd'⟩
    exact ⟨le_rfl, hrd', hadj', hcur'⟩
  · intro v m _ ⟨hadj_f, hcur_f⟩
    exact ⟨by simp only [Nat.add_assoc]; rfl, hadj_f, hcur_f⟩

private theorem exec_sumAndUpdate {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (hn : 0 < I.n) {mask : ℕ} (hmask_lt : mask < 2 ^ I.n) (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hcur : VecAt (I.n * I.n + 2) (walkCountFrom I.adj (maskSet I.n mask) (I.n - 1)) s.mem)
    (hmask : s.regs rMask = mask) (hpar : s.regs rPar = (maskSet I.n mask).card % 2)
    (heven : s.regs rEven = evenPart I mask) (hodd : s.regs rOdd = oddPart I mask) :
    ∃ z, ExecWithin w sumAndUpdateCode s z (6 * I.n + 8) ∧
      AdjIntact I z.mem ∧
      z.regs rMask = mask + 1 ∧
      z.regs rEven = evenPart I (mask + 1) ∧
      z.regs rOdd = oddPart I (mask + 1) := by
  have hlay := fits_layout hfit
  have hpow := fits_two_pow hfit
  let S := maskSet I.n mask
  let f : Fin I.n → ℕ := walkCountFrom I.adj S (I.n - 1)
  have hsum_fit : Fits w (∑ u : Fin I.n, f u) :=
    (totalWalkCount_succ_vertices hn I.adj S) ▸ hfit.of_le (totalWalkCount_le_wordBound I S)
  have hpart := part_le_mul I hmask_lt
  wram_exec * [sumAndUpdateCode, sumInit]
  wram_loop_count (fun k y => y.mem = s.mem ∧ y.regs rAcc = finPrefSum f k)
    limit I.n cost 4 [finPrefSum_zero]
  · intro k hk v m hidx ⟨hm, hacc⟩
    have hstep := finPrefSum_succ f hk
    have hfit_next : Fits w (finPrefSum f k + f ⟨k, hk⟩) :=
      hsum_fit.of_le (hstep ▸ finPrefSum_eq_sum f ▸ finPrefSum_mono f hk)
    wram_exec * [sumStep, hidx, hacc, hm ▸ hcur ⟨k, hk⟩]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp [hstep, f, S]⟩
  · intro v m _ ⟨hm, hacc⟩
    have hacc_eq : v rAcc = totalWalkCount I.adj S := by
      rw [hacc, finPrefSum_eq_sum, totalWalkCount_succ_vertices hn]
    have hmask_fit : Fits w (mask + 1) := hpow.of_le hmask_lt
    have hbound : 2 ^ I.n * (I.n + 1) ^ I.n ≤ I.wordBound := by
      dsimp only [Instance.wordBound]; omega
    have hev_fit : Fits w (evenPart I (mask + 1)) := hfit.of_le (hpart.1.trans hbound)
    have hodd_fit : Fits w (oddPart I (mask + 1)) := hfit.of_le (hpart.2.trans hbound)
    by_cases hp : (maskSet I.n mask).card % 2 = I.n % 2
    all_goals
      simp only [evenPart_succ, oddPart_succ, ne_eq, ite_not, hp, ↓reduceIte,
        add_zero] at hev_fit hodd_fit
      wram_exec * [sumUpdate, hpar, heven, hodd, hmask, hacc_eq, hp]
      exact ⟨by wram_simp [hm, hadj], by wram_simp,
        by wram_simp [heven, evenPart_succ, hp, S],
        by wram_simp [hodd, oddPart_succ, ne_eq, ite_not, hp, S]⟩

private theorem exec_maskStep {w : ℕ} (I : Instance) (hfit : I.FitsWidth w)
    (hn : 0 < I.n) {mask : ℕ} (hmask_lt : mask < 2 ^ I.n) (s : Data countRegs)
    (hfix : FixedRegs I s) (hadj : AdjIntact I s.mem)
    (hmask : s.regs rMask = mask) (heven : s.regs rEven = evenPart I mask)
    (hodd : s.regs rOdd = oddPart I mask) :
    ∃ z, ExecWithin w maskStep s z (58 * I.n ^ 3 + 16) ∧
      AdjIntact I z.mem ∧
      z.regs rMask = mask + 1 ∧
      z.regs rEven = evenPart I (mask + 1) ∧
      z.regs rOdd = oddPart I (mask + 1) := by
  refine WP.exists_execWithin ?_
  unfold maskStep
  wram_call (exec_initCur I hfit (mask := mask) _ (by regs_frame) ..) framed [hadj, hmask]
    with v₁ m₁ ⟨hadj₁, hpar₁, hcur₁⟩
  wram_call (exec_rounds I hfit hn (mask := mask) _ (by regs_frame) ..) framed [hadj₁, hcur₁, hmask]
    with v₂ m₂ ⟨hadj₂, hcur₂⟩
  wram_call (exec_sumAndUpdate I hfit hn (mask := mask) hmask_lt _ (by regs_frame) ..) framed
    [hadj₂, hcur₂, hmask, hpar₁, heven, hodd] with v₃ m₃ ⟨hadj₃, hmask₃, heven₃, hodd₃⟩
  refine ⟨?_, hadj₃, hmask₃, heven₃, hodd₃⟩
  have := Nat.le_self_pow (by norm_num : 3 ≠ 0) I.n
  have := Nat.pow_le_pow_right hn (by norm_num : 2 ≤ 3)
  have := Nat.mul_le_mul_right (10 * I.n ^ 2 + 21 * I.n + 11) (Nat.sub_le I.n 1)
  nlinarith

private theorem exec_countCode {w : ℕ} (I : Instance) (hfit : I.FitsWidth w) :
    ∃ z, ExecWithin w countCode (.init I.encode) z
        (countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 4) ∧
      z.regs rZero = 0 ∧
      z.regs rAcc = #(hamPaths I.adj) := by
  have hlay := fits_layout hfit
  have hmn := I.init_mem_n (r := countRegs)
  rcases Nat.eq_zero_or_pos I.n with hn0 | hn_pos
  · wram_exec * [countCode, prologueCode, hmn, hn0]
    exact ⟨by wram_simp, by wram_simp [card_hamPaths_zero I hn0]⟩
  · wram_exec * [countCode, prologueCode, hmn, hn_pos.ne']
    unfold countPosCode
    wram_call (exec_setupPos I hfit _ ..) framed
      [I.init_mem_zero (r := countRegs),
        show AdjIntact I (Data.init I.encode : Data countRegs).mem from I.init_mem_adj]
      with v₀ m₀ ⟨hfix₀, hadj₀, hmask₀, heven₀, hodd₀⟩
    wram_loop_count
      (fun k y => AdjIntact I y.mem ∧ y.regs rEven = evenPart I k ∧ y.regs rOdd = oddPart I k)
      limit (2 ^ I.n) cost (58 * I.n ^ 3 + 16) [hmask₀, evenPart_zero, oddPart_zero, Nat.zero_le]
    · exact ⟨hadj₀, heven₀, hodd₀⟩
    · intro mask hlt v m hidx ⟨hadj_m, hev_m, hodd_m⟩
      wram_call (exec_maskStep I hfit hn_pos (mask := mask) hlt _ (by regs_frame) ..) framed
        [hadj_m, hidx, hev_m, hodd_m] with v' m' ⟨hadj', hmask', hev', hodd'⟩
      exact ⟨le_rfl, hmask', hadj', hev', hodd'⟩
    · intro v m _ ⟨_, hev_f, hodd_f⟩
      have hfit_sub : Fits w (evenPart I (2 ^ I.n) - oddPart I (2 ^ I.n)) :=
        hfit.of_le ((Nat.sub_le _ _).trans
          ((part_le_mul I le_rfl).1.trans (by dsimp only [Instance.wordBound]; omega)))
      wram_exec * [finalSubCode, hev_f, hodd_f]
      refine ⟨?_, by regs_frame, by wram_simp [evenPart_sub_oddPart_nat]⟩
      have := Nat.le_self_pow (by norm_num : 3 ≠ 0) I.n
      have : 2 ≤ 2 ^ I.n := by simpa only [pow_one] using Nat.pow_le_pow_right two_pos hn_pos
      have : 1 + (2 ^ I.n * (58 * I.n ^ 3 + 16 + 2) + 2) + (4 * I.n + 12) + 2 + 3 + 4 ≤
          72 * ((I.n ^ 3 + 1) * 2 ^ I.n) := by nlinarith
      wram_omega

private theorem exec_decideCode {w : ℕ} (I : Instance) (hfit : I.FitsWidth w) :
    ∃ z, ExecWithin w decideCode (.init I.encode) z
        (decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 1) ∧
      z.regs rAcc = if (hamPaths I.adj).Nonempty then 1 else 0 := by
  have hlay := fits_layout hfit
  have hpos_t : 1 ≤ (I.n ^ 3 + 1) * 2 ^ I.n := Nat.mul_pos (by omega) Nat.one_le_two_pow
  refine WP.exists_execWithin ?_
  unfold decideCode
  wram_call (exec_countCode I hfit) with z ⟨hz0, hzacc⟩
  by_cases hne : (hamPaths I.adj).Nonempty <;>
    [wram_exec * [decidePostCode, hz0, hzacc, Finset.card_pos.2 hne];
     wram_exec * [decidePostCode, hz0, hzacc,
       Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)]] <;>
    exact ⟨by wram_omega, by wram_simp [hne]⟩

/-! ## Public running-time theorems -/

/-- Standard-basis `Program.ComputesInTime` certificate for `program`: computes
`#(hamPaths I.adj)` on `I.encode` in `O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions at every word
width `w` satisfying `I.FitsWidth w` (`O(n log n)` bits). -/
theorem computesInTime_program :
    program.ComputesInTime (fun _ => Instance.encode)
      (fun I _ => countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n))
      Instance.FitsWidth (fun I => #(hamPaths I.adj)) :=
  (countCode.computesInTime_program rAcc
    (encode := fun _ => Instance.encode)
    (time := fun I _ => countTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 4)
    fun I _ hfit _ => (exec_countCode I hfit).imp fun _ ⟨he, _, ha⟩ => ⟨he, ha⟩).mono
    (fun I _ => by
      have := Nat.mul_pos (by omega : 0 < I.n ^ 3 + 1) (Nat.one_le_two_pow (n := I.n))
      wram_omega)
    (fun _ _ => id)

/-- Standard-basis `Program.ComputesInTime` certificate for `decideProgram`: decides
`(hamPaths I.adj).Nonempty` (`1` iff nonempty, `0` otherwise) on `I.encode` in
`O((I.n ^ 3 + 1) * 2 ^ I.n)` instructions at every word width `w` satisfying `I.FitsWidth w`
(`O(n log n)` bits). -/
theorem computesInTime_decideProgram :
    decideProgram.ComputesInTime (fun _ => Instance.encode)
      (fun I _ => decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n))
      Instance.FitsWidth (fun I => if (hamPaths I.adj).Nonempty then 1 else 0) :=
  (decideCode.computesInTime_program rAcc
    (encode := fun _ => Instance.encode)
    (time := fun I _ => decideTimeFactor * ((I.n ^ 3 + 1) * 2 ^ I.n) - 1)
    fun I _ hfit _ => exec_decideCode I hfit).mono
    (fun I _ => by
      have := Nat.mul_pos (by omega : 0 < I.n ^ 3 + 1) (Nat.one_le_two_pow (n := I.n))
      wram_omega)
    (fun _ _ => id)

end Cslib.Algorithms.WordRAM.HamiltonianCount
